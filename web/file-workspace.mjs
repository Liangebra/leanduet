import {indexLeanProject,moduleDependencies} from './lean-project.mjs';
import {compileMathDocument} from './document-compiler.mjs';
import {narrate} from './typed-narrative.mjs';

const isLean=path=>path.toLowerCase().endsWith('.lean');
const counterpart=path=>path.replace(/\.[^.\/]+$/u,isLean(path)?'.md':'.lean');
const existingPair=(path,paths)=>[counterpart(path),...(isLean(path)?[path.replace(/\.lean$/i,'.markdown')]:[])]
  .find(candidate=>paths.includes(candidate));
const linkSegment=segment=>encodeURIComponent(segment).replace(/[!'()*]/g,char=>
  '%'+char.codePointAt(0).toString(16).toUpperCase());
const editableText=text=>text.replace(/\r\n?/g,'\n');
const inline=text=>{
  const value=String(text??'');
  let longest=0;
  for(const run of value.matchAll(/`+/g))longest=Math.max(longest,run[0].length);
  const ticks='`'.repeat(longest+1);
  return ticks+' '+value+' '+ticks;
};

async function readProofBatch(api,request,declarations,signal){
  try{
    const result=await api('files/proofs',{...request,declarations},{signal});
    return new Map(result.proofs.map(item=>[item.declaration,item]));
  }catch(error){
    if(signal?.aborted)throw error;
    const retryable=/Lean semantic check failed|inspection limit|did not return a proof|exceeded the current inspection/i.test(error.message);
    if(!retryable||declarations.length===1){
      return new Map(declarations.map(name=>[name,{error:error.message}]));
    }
    const middle=Math.floor(declarations.length/2);
    const left=await readProofBatch(api,request,declarations.slice(0,middle),signal);
    const right=await readProofBatch(api,request,declarations.slice(middle),signal);
    return new Map([...left,...right]);
  }
}

export async function readLeanMarkdown(path,revision,api,language='zh',{signal,onProgress=()=>{}}={}){
  const request={path,revision};
  const {declarations:records}=await api('files/declarations',request,{signal});
  const lines=['# '+inline(path),'',language==='zh'?
    '以下按 Lean 证明项生成。公理清单来自 Lean；叙述的数学忠实度尚未审阅。':
    'Derived from Lean proof terms. Axiom lists come from Lean. The prose has not been reviewed for mathematical fidelity.','',
    'SHA-256 '+inline(revision),''];
  if(!records.length)lines.push(language==='zh'?'此文件没有可提取的公开定理或引理。':'No supported public theorems or lemmas were found.');
  const declarations=[],references=new Set();
  let results=new Map();
  for(const [index,{name:declaration,line}] of records.entries()){
    if(index%8===0){
      onProgress(index,records.length);
      results=await readProofBatch(api,request,records.slice(index,index+8).map(record=>record.name),signal);
    }

    const sourceLink=linkSegment(path.split('/').at(-1))+'#L'+line;
    const sourceLabel=language==='zh'?'Lean 源码 · 第 '+line+' 行':'Lean source · line '+line;
    lines.push('## '+inline(declaration),'','['+sourceLabel+']('+sourceLink+')','');
    try{
      const result=results.get(declaration);
      if(result?.error)throw Error(result.error);
      if(!result?.tree||!Array.isArray(result.axioms))throw Error('Lean did not return proof evidence.');
      for(const [label,names] of [
        [language==='zh'?'类型直接引用':'Direct type constants',result.typeConstants],
        [language==='zh'?'证明项直接引用':'Direct proof constants',result.proofConstants]
      ]){
        if(!Array.isArray(names))continue;
        for(const name of names)references.add(name);
        lines.push(label+' · '+inline(names.join(', ')||'[]'),'');
      }
      if(result.axioms.includes('sorryAx')){
        lines.push(language==='zh'?'证明含未完成义务 `sorryAx`。':'Unfinished proof with a `sorryAx` dependency.','');
        continue;
      }
      const rows=narrate(result.tree,language,{style:'argument'});
      if(!rows.length)throw Error('The proof returned no readable occurrences.');
      lines.push((language==='zh'?'传递公理：':'Transitive axioms: ')+inline(result.axioms.join(', ')||'[]'),'');
      for(const row of rows){
        if(row.reference)references.add(row.reference);
        for(const item of row.premises||[])if(item.reference)references.add(item.reference);
        const premise=row.premises?.map(item=>inline(item.label||item.term||item.type)).join(', ');
        const suffix=row.truncated||row.omittedProofArguments?(language==='zh'?'（此处展开有限）':' (bounded expansion)'):'';
        const value=row.bindingValue?' := '+inline(row.bindingValue):'';
        lines.push('  '.repeat(Math.min(row.depth,6))+'- '+(row.stepLabel?row.stepLabel+' ':'')+row.phrase+' '+inline(row.expr)+value+(premise?' · '+premise:'')+suffix);
      }
      lines.push('');
      declarations.push(declaration);
    }catch(error){
      if(signal?.aborted)throw error;
      lines.push((language==='zh'?'此声明未能生成阅读：':'Reading unavailable for this declaration: ')+inline(error.message.replace(/\s+/g,' ').slice(0,750)),'');
    }
  }
  onProgress(records.length,records.length);
  return {content:lines.join('\n')+'\n',covered:declarations.length,total:records.length,declarations,references:[...references]};
}

function relativeLink(from,to){
  const left=from.split('/').slice(0,-1),right=to.split('/');
  let prefix=0;
  while(prefix<left.length&&left[prefix]===right[prefix])prefix++;
  return '../'.repeat(left.length-prefix)+right.slice(prefix).map(linkSegment).join('/');
}

function linkReadings(entries,language){
  const locations=new Map();
  for(const entry of entries){
    for(const name of entry.reading?.declarations||[]){
      locations.set(name,locations.has(name)?null:entry.path);
    }
  }
  return entries.map(({path,content,reading})=>{
    const links=(reading?.references||[]).flatMap(name=>{
      const target=locations.get(name);
      return target&&target!==path?['- ['+inline(name)+']('+relativeLink(path,target)+')']:[];
    });
    return {path,content:content+(links.length?
      '\n## '+(language==='zh'?'同批导出的引用':'References in this export')+'\n\n'+links.join('\n')+'\n':'')};
  });
}

function describeLeanExport(artifact){
  const origin=artifact.edited?'Manually edited Lean':'Generated Lean';
  const verification=artifact.verification;
  if(verification?.status==='passed_with_sorryAx')return origin+' · incomplete (sorryAx)';
  if(!['passed','passed_with_axioms'].includes(verification?.status)){
    return origin+(verification?.status&&verification.status!=='not_checked'
      ?' · Lean check: '+verification.status:' · Lean check pending');
  }
  return origin+' · passed in editor · axioms '+(verification.axioms?.join(', ')||'[]');
}

export function connectFileWorkspace({api,element,editor,activate,showReading,markdownCandidate,captureDocument,restoreDocument,showState,download,language,jumpTo}){
  const byId=id=>document.getElementById(id);
  const files=byId('workspaceFiles'),filter=byId('workspaceFilter'),status=byId('fileWorkspaceStatus');
  const drafts=new Map(),selection=new Set();
  let active=null,paths=[],pending=false,job=null,connected=false;
  const visibleSelected=()=>Array.from(files.selectedOptions,option=>option.value);
  const field=record=>editor(isLean(record.path));
  function capture(){
    if(!active)return;
    active.content=field(active).value;
    if(!isLean(active.path))active.formalization=captureDocument();

  }
  function controls(){
    const busy=pending||!!job;
    byId('workspaceOpen').disabled=busy||visibleSelected().length!==1;
    byId('workspaceSelectVisible').disabled=busy||!files.options.length;
    byId('workspaceClearSelection').disabled=busy||!selection.size;
    const count=byId('workspaceSelectedCount');
    count.textContent=selection.size?String(selection.size):'';
    count.setAttribute('aria-label',selection.size+' selected files');
    for(const item of document.querySelectorAll('[data-workspace-op],#workspaceIndex,#workspaceSnapshot'))item.disabled=busy||!connected;
    byId('workspaceCreate').disabled=busy||!connected;
    byId('workspaceReload').disabled=busy||!active;
    byId('workspaceSave').disabled=busy||!active||active.content===active.saved;
    byId('workspacePair').disabled=busy||!active||
      !existingPair(active.path,paths);
    const convertible=active&&!/\.tex$/i.test(active.path)&&(!isLean(active.path)||active.content===active.saved);
    byId('workspaceSource').disabled=busy||!active;
    byId('workspaceRead').disabled=busy||!convertible||!isLean(active.path);
    byId('workspaceConvert').disabled=busy||!convertible;
    byId('workspaceCreatePair').disabled=busy||!convertible||!!existingPair(active.path,paths);
    byId('workspaceExport').disabled=busy||!selection.size;
    byId('workspaceCancel').hidden=!job;
    byId('workspaceActive').textContent=active?active.path+(active.content!==active.saved?' *':''):'';
    byId('workspaceActive').title=active?.path||'';
    const pair=active&&existingPair(active.path,paths);
    byId('workspacePairPath').textContent=pair?'Counterpart · '+pair:'';
    byId('workspacePairPath').title=pair||'';
    if(active&&!paths.includes(active.path)){
      byId('workspaceSave').disabled=true;
      byId('workspaceReload').disabled=true;
    }
    if(active)showState(isLean(active.path),active.content!==active.saved);
  }
  function render(){
    files.replaceChildren();
    const query=filter.value.trim().toLowerCase();
    for(const path of paths){
      if(!path.toLowerCase().includes(query))continue;
      const option=element('option',path);
      option.value=path;
      option.selected=selection.has(path);
      option.title=path;
      files.append(option);
    }
    controls();
  }
  let index=null,revisions=new Map();
  const results=byId('workspaceMatches'),query=byId('workspaceQuery');
  function invalidateIndex(){
    index=null;revisions.clear();results.replaceChildren();
    byId('workspaceMetadata').textContent='';
  }
  function renderMatches(){
    results.replaceChildren();
    if(!index)return;
    const words=query.value.toLowerCase().trim().split(/\s+/);
    const matches=index.declarations.filter(d=>{
      const label=[d.kind,d.qualifiedName,d.path,d.incomplete?'unfinished':''].join(' ').toLowerCase();
      return words.every(word=>label.includes(word));
    });
    for(const d of matches.slice(0,150)){
      const button=element('button',d.kind+' '+d.qualifiedName+' · '+d.path+':'+d.line+(d.incomplete?' · sorry/admit':''));
      button.onclick=()=>perform(async()=>{
        const disk=await api('files/read',{path:d.path});
        const draft=drafts.get(d.path);
        if(disk.revision!==revisions.get(d.path)||draft&&(draft.content!==draft.saved||draft.revision!==disk.revision)){
          throw Error('Source changed. Save or reload the file and rebuild the index.');
        }
        if(await open(d.path)){
          jumpTo(true,d.line);
          const {direct,indirect}=moduleDependencies(index.imports,d.path);
          status.textContent=d.sourceStatus+' · Direct imports: '+direct.join(', ')+' · Transitive only: '+indirect.join(', ');
        }
      });
      results.append(button);
    }
    status.textContent=matches.length+' source matches · showing up to 150 · use Read Lean for proof evidence';
  }
  query.oninput=renderMatches;
  byId('workspaceIndex').onclick=()=>perform(async()=>{
    invalidateIndex();
    status.textContent='Indexing saved sources…';
    const {sources}=await api('files/sources',{});
    index=await indexLeanProject(sources.map(row=>({
      webkitRelativePath:'project/'+row.path,name:row.path,size:new TextEncoder().encode(row.content).length,
      text:async()=>row.content
    })));
    revisions=new Map(sources.map(row=>[row.path,row.revision]));
    const m=index.metadata;
    byId('workspaceMetadata').textContent=[m.lakefile,m.toolchain,m.manifestWarning,...m.dependencies.map(p=>p.name)].filter(Boolean).join(' · ');
    renderMatches();
  });
  const unsavedDrafts=()=>[...drafts.values()].some(d=>d.content!==d.saved||
    (d.formalization?.loaded&&d.formalization.leanSource!==d.formalization.result?.candidateSource));
  byId('workspaceSnapshot').onclick=()=>perform(async()=>{
    capture();
    if(unsavedDrafts())throw Error('Save your drafts before exporting saved sources.');
    const response=await fetch('/api/files/snapshot',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'});
    if(!response.ok)throw Error((await response.json()).error);
    download(await response.blob(),'leanduet-workspace.zip','application/zip');
    status.textContent='Exported saved sources and Lake configuration. Dependencies and build products excluded.';
  });
  for(const button of document.querySelectorAll('[data-workspace-op]')){
    button.onclick=()=>perform(async()=>{
      capture();
      const op=button.dataset.workspaceOp,folder=op==='mkdir'||byId('workspaceFolder').checked;
      const path=byId('workspaceNewPath').value.trim()||(!folder&&visibleSelected().length===1?visibleSelected()[0]:'');
      if(!path)throw Error('Enter a relative path.');
      const request={path,folder,op};
      if(op==='trash'&&active&&(active.path===path||folder&&active.path.startsWith(path+'/'))){
        throw Error('Open a file outside this selection before moving it to trash.');
      }
      if(op!=='mkdir'){
        if(unsavedDrafts())throw Error('Save your drafts before moving files.');
        const info=await api('files/manage',{...request,op:'inspect'});
        request.revision=info.revision;
        if(op==='move'){
          request.destination=prompt('New relative path for '+path,path)?.trim();
          if(!request.destination)return;
        }
        if(!confirm((op==='trash'?'Move to .leanduet-trash: ':'Move: ')+path+(request.destination?' → '+request.destination:'')+'? Imports will not be rewritten.'))return;
        capture();
        if(unsavedDrafts())throw Error('Save drafts first.');
      }
      const moved=await api('files/manage',request);
      capture();
      const affected=p=>p===path||(folder&&p.startsWith(path+'/'));
      for(const [key,d] of drafts)if(affected(key)&&d!==active&&d.content===d.saved)drafts.delete(key);
      if(active&&affected(active.path)&&op==='move'){
        drafts.delete(active.path);
        active.path=moved.path+active.path.slice(path.length);
        drafts.set(active.path,active);
      }
      byId('workspaceNewPath').value='';
      invalidateSavedProofs('workspace.lean');
      await refresh();
      status.textContent=op+' · '+moved.path+(op==='trash'?' · Reopen another file before editing.':'');
    });
  }
  async function refresh(){
    invalidateIndex();
    const result=await api('files/list',{});
    connected=true;
    paths=result.paths;
    const available=new Set(paths);
    for(const path of selection)if(!available.has(path))selection.delete(path);
    byId('workspaceRoot').textContent=result.root;
    render();
  }
  async function perform(task){
    if(pending||job)return;
    pending=true;controls();
    try{await task();}
    catch(error){status.textContent=error.message;}
    finally{pending=false;controls();}
  }
  async function load(path){
    const result=await api('files/read',{path});
    const content=editableText(result.content);
    const record={...result,saved:content,content};
    drafts.set(path,record);
    return record;
  }
  async function open(path,{reload=false}={}){
    capture();
    let record=drafts.get(path);
    if(reload&&record&&record.content!==record.saved&&
       !confirm('Discard the unsaved edits to this file and reload the disk version?'))return;
    if(record&&!reload){
      const disk=await api('files/read',{path});
      if(disk.revision!==record.revision){
        invalidateSavedProofs(path);
        if(!confirm('Changed on disk: '+path+'. Reload and discard the cached copy and edits?'))return;
        reload=true;
      }
    }
    if(reload)invalidateSavedProofs(path);
    if(reload||!record)record=await load(path);
    const other=existingPair(path,paths);
    let pair=other?drafts.get(other):null,warning='';
    if(other&&pair&&pair.saved===pair.content&&!pair.formalization){
      const disk=await api('files/read',{path:other});
      if(disk.revision!==pair.revision){invalidateSavedProofs(other);pair=null;}
    }
    if(other&&!pair){
      try{pair=await load(other);}
      catch(error){warning=' · Counterpart unavailable: '+error.message;}
    }
    if(!activate(record.path,record.content,pair))return;
    active=record;
    if(record.formalization)restoreDocument(record.formalization);
    if(!pair&&record.reading?.revision===record.revision&&record.reading.language===language()&&record.content===record.saved){
      showReading(record.reading.content);
    }
    status.textContent='Opened '+path+warning;
    return true;
  }
  byId('workspaceConnect').onclick=()=>perform(async()=>{
    await refresh();status.textContent=paths.length+' Lean, Markdown and TeX files';
  });
  byId('workspaceOpen').onclick=()=>perform(()=>open(visibleSelected()[0]));
  files.ondblclick=()=>{if(visibleSelected().length===1)byId('workspaceOpen').click();};
  files.onchange=()=>{
    for(const option of files.options){
      if(option.selected)selection.add(option.value);
      else selection.delete(option.value);
    }
    controls();
  };
  byId('workspaceSelectVisible').onclick=()=>{
    for(const option of files.options){option.selected=true;selection.add(option.value);}
    controls();
  };
  byId('workspaceClearSelection').onclick=()=>{
    selection.clear();
    for(const option of files.options)option.selected=false;
    controls();
  };
  filter.oninput=render;
  byId('workspaceReload').onclick=()=>perform(()=>open(active.path,{reload:true}));
  byId('workspacePair').onclick=()=>perform(()=>open(existingPair(active.path,paths)));
  byId('workspaceCreate').onclick=()=>perform(async()=>{
    const path=byId('workspaceNewPath').value.trim();
    await api('files/save',{path,content:'',revision:null});
    byId('workspaceNewPath').value='';
    await refresh();
    await open(path);
    invalidateSavedProofs(path);
  });
  function invalidateSavedProofs(path){
    invalidateIndex();
    if(!isLean(path))return;
    for(const record of drafts.values()){
      record.reading=null;
      const result=record.formalization?.result;
      if(result)result.verification={status:'not_checked',output:'Lean workspace files changed. Check this candidate again.'};
    }
  }
  async function save(){
    capture();
    const record=active,content=record.content;
    const result=await api('files/save',{path:record.path,content,revision:record.revision});
    record.revision=result.revision;record.saved=content;
    invalidateSavedProofs(record.path);
    status.textContent='Saved '+record.path;
  }
  byId('workspaceSave').onclick=()=>perform(save);
  async function readingFor(record,requestedLanguage,options={}){
    const revision=record.revision;
    const reading=await readLeanMarkdown(record.path,revision,api,requestedLanguage,options);
    if(record.revision===revision)record.reading={...reading,revision,language:requestedLanguage};
    return reading;
  }
  async function leanArtifact(content,formalization,options={}){
    const result=formalization?.result;
    // A previously generated native proof is not an environment certificate.
    // Recheck the candidate before export; retain manually edited source as
    // unverified user text rather than silently replacing it.
    if(result?.nativeDraft){
      if(formalization.loaded&&formalization.leanSource!==result.candidateSource)
        return formalization.leanSource?.trim()?{content:formalization.leanSource,edited:true,verification:null}:null;
      const candidate=await markdownCandidate(content,{...options,prior:result});
      return candidate?{content:candidate,edited:false,verification:null}:null;
    }
    if(result?.readyToLoad){
      const source=formalization.loaded?formalization.leanSource:result.candidateSource;
      if(!source?.trim())return null;
      return {content:source,edited:source!==result.candidateSource,
        verification:formalization.loaded?result.verification:null};
    }
    const candidate=await markdownCandidate(content,options);
    return candidate?{content:candidate,edited:false,verification:null}:null;
  }
  async function derive(){
    capture();
    const record=active,content=record.content;
    if(isLean(record.path)){
      if(content!==record.saved)throw Error('Save the Lean file before extracting its proof.');
      if(!confirm('Run Lean on this trusted file to generate its Markdown reading?'))return null;
      status.textContent='Reading '+record.path;
      const reading=await readingFor(record,language(),{onProgress:(done,total)=>{
        status.textContent='Reading '+record.path+' · '+done+'/'+total+' declarations';
      }});
      if(active!==record||field(record).value!==content)return null;
      showReading(reading.content);
      status.textContent='Reading · '+reading.covered+'/'+reading.total+' declarations';
      return {content:reading.content};
    }
    const artifact=await leanArtifact(content,record.formalization,{path:record.path});
    if(active!==record||field(record).value!==content)return null;
    if(!artifact)throw Error('Compile the Markdown and select any ambiguous proof candidates before exporting Lean.');
    return artifact;
  }
  byId('workspaceSource').onclick=()=>perform(async()=>{
    capture();
    download(active.content,active.path.split('/').at(-1),'text/plain;charset=utf-8');
    status.textContent='Exported editor text · '+active.path;
  });
  byId('workspaceRead').onclick=()=>perform(derive);
  byId('workspaceConvert').onclick=()=>perform(async()=>{
    const record=active,artifact=await derive();
    if(artifact===null)return;
    const path=counterpart(record.path);
    download(artifact.content,path.split('/').at(-1),isLean(path)?'text/plain;charset=utf-8':'text/markdown;charset=utf-8');
    status.textContent=isLean(path)?'Exported '+path+' · '+describeLeanExport(artifact):'Exported '+path;
  });
  byId('workspaceCreatePair').onclick=()=>perform(async()=>{
    const record=active,artifact=await derive();
    if(artifact===null)return;
    const path=counterpart(record.path);
    await api('files/save',{path,content:artifact.content,revision:null});
    await refresh();
    await open(path);
    invalidateSavedProofs(path);
    status.textContent='Created '+path;
  });
  byId('workspaceExport').onclick=async()=>{
    const chosen=[...selection].sort();
    if(pending||job||!chosen.length)return;
    if(chosen.length>256){status.textContent='Select at most 256 files per export.';return;}
    capture();
    if(chosen.some(path=>isLean(path)&&drafts.has(path)&&drafts.get(path).content!==drafts.get(path).saved)){
      status.textContent='Save selected Lean drafts before extracting their proofs.';return;
    }
    if(chosen.some(isLean)&&!confirm('Run Lean on the selected trusted files to generate Markdown readings?'))return;
    job=new AbortController();
    controls();
    const {signal}=job,entries=[],outputs=new Set(),report=['# Conversion results',''];
    let prefix='Sources';
    while(chosen.some(p=>p.toLowerCase().startsWith(prefix.toLowerCase()+'/')))prefix='_'+prefix;
    const originals=[];
    const requestedLanguage=language();
    try{
      for(const [index,path] of chosen.entries()){
        status.textContent=`Converting ${index+1}/${chosen.length} · ${path}`;
        try{
          const record=await api('files/read',{path},{signal});
          const draft=drafts.get(path);
          const content=draft&&draft.content!==draft.saved?draft.content:record.content;
          originals.push({path:prefix+'/'+path,content});
          if(draft&&draft.revision!==record.revision)throw Error('Disk revision changed. Reload and review before conversion.');
          if(/\.tex$/i.test(path))throw Error('Raw TeX preserved. TeX document conversion is unsupported.');
          const output=counterpart(path);
          const key=output.toLowerCase();
          if(outputs.has(key))throw Error('Another selected file already produces '+output);
          if(isLean(path)){
            const matchingDraft=drafts.get(path);
            const reading=await readingFor(matchingDraft?.revision===record.revision?matchingDraft:record,requestedLanguage,{
              signal,onProgress:(done,total)=>{
                status.textContent='Converting '+(index+1)+'/'+chosen.length+' · '+path+' · '+done+'/'+total+' declarations';
              }
            });
            entries.push({path:output,content:reading.content,reading});
            report.push('- '+inline(path)+' → ['+inline(output)+']('+relativeLink('report.md',output)+') · '+reading.covered+'/'+reading.total+' extracted');
          }else{
            const draft=drafts.get(path),content=draft?.content??editableText(record.content);
            const artifact=await leanArtifact(content,draft?.formalization,{signal,path});
            if(!artifact)throw Error('No complete selected proof candidate.');
            entries.push({path:output,content:artifact.content});
            report.push('- '+inline(path)+' → ['+inline(output)+']('+relativeLink('report.md',output)+') · '+describeLeanExport(artifact));
          }
          outputs.add(key);
        }catch(error){
          if(signal.aborted)throw error;
          report.push('- '+inline(path)+' · '+inline(error.message));
        }
      }
      report.push('', 'Original inputs (including edited text) · '+prefix+'/ · '+originals.length+'/'+chosen.length);
      let reportPath='Conversion report.md';
      while(entries.some(entry=>entry.path.toLowerCase()===reportPath.toLowerCase()))reportPath='_'+reportPath;
      entries.push({path:reportPath,content:report.join('\n')+'\n'});
      const response=await fetch('/api/files/archive',{method:'POST',headers:{'Content-Type':'application/json'},
        body:JSON.stringify({entries:[...linkReadings(entries,requestedLanguage),...originals]}),signal});
      if(!response.ok)throw Error((await response.json()).error);
      download(await response.blob(),'leanduet-conversion.zip','application/zip');
      status.textContent='Exported '+(entries.length-1)+' converted files and a conversion report.';
    }catch(error){status.textContent=signal.aborted?'Export cancelled.':error.message;}
    finally{job=null;controls();}
  };
  byId('workspaceCancel').onclick=()=>job?.abort();
  for(const lean of [true,false])editor(lean).addEventListener('input',()=>{
    if(active&&isLean(active.path)===lean){capture();controls();}
  });
  document.addEventListener('keydown',event=>{
    if(active&&(event.ctrlKey||event.metaKey)&&event.key.toLowerCase()==='s'){
      event.preventDefault();
      if(!byId('workspaceSave').disabled)byId('workspaceSave').click();
    }
  });
  window.addEventListener('beforeunload',event=>{
    capture();
    const unsaved=[...drafts.values()].some(record=>{
      if(record.content!==record.saved)return true;
      const proof=record.formalization;
      if(!proof?.loaded||proof.leanSource===proof.result.candidateSource)return false;
      const path=existingPair(record.path,paths);
      return !path||drafts.get(path)?.saved!==proof.leanSource;
    });
    if(unsaved){event.preventDefault();event.returnValue=true;}
  });
  render();
  return {
    detach(){capture();active=null;controls();},
    activePath:()=>active?.path,
    openRelative(raw){
      if(!active)return false;
      perform(async()=>{
        const [location,anchor]=raw.split('#',2);
        const parts=active.path.split('/').slice(0,-1);
        for(const item of location.split('/')){
          const segment=decodeURIComponent(item);
          if(!segment||segment=='.')continue;
          if(segment==='..'){
            if(!parts.length)throw Error('This reference leaves the mounted workspace.');
            parts.pop();
          }else{
            if(/[\\/:\x00]/u.test(segment))throw Error('Invalid workspace link.');
            parts.push(segment);
          }
        }
        const path=parts.join('/');
        if(!paths.includes(path))throw Error('Referenced file is outside the file list: '+path);
        if(path!==active.path&&!(await open(path)))return;
        if(/^L[1-9]\d*$/u.test(anchor||''))jumpTo(isLean(path),Number(anchor.slice(1)));
      });
      return true;
    },
  };
}

export function deterministicExport(source){
  const candidate=compileMathDocument(source);
  return candidate.readyToLoad?candidate.candidateSource:null;
}
