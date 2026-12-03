import {compileMathDocument} from './document-compiler.mjs';
import {narrate} from './typed-narrative.mjs';

const isLean=path=>path.toLowerCase().endsWith('.lean');
const counterpart=path=>path.replace(/\.[^.\/]+$/u,isLean(path)?'.md':'.lean');
const existingPair=(path,paths)=>[counterpart(path),...(isLean(path)?[path.replace(/\.lean$/i,'.markdown')]:[])]
  .find(candidate=>paths.includes(candidate));
const editableText=text=>text.replace(/\r\n?/g,'\n');
const inline=text=>{
  const value=String(text??'');
  let longest=0;
  for(const run of value.matchAll(/`+/g))longest=Math.max(longest,run[0].length);
  const ticks='`'.repeat(longest+1);
  return ticks+' '+value+' '+ticks;
};

export async function readLeanMarkdown(path,revision,api,language='zh',{signal}={}){
  const request={path,revision};
  const {names}=await api('files/declarations',request,{signal});
  const lines=['# '+inline(path),'',language==='zh'?
    '以下按 Lean 证明项生成。公理清单来自 Lean；叙述的数学忠实度尚未审阅。':
    'Derived from Lean proof terms. Axiom lists come from Lean. The prose has not been reviewed for mathematical fidelity.',''];
  if(!names.length)lines.push(language==='zh'?'此文件没有可提取的公开定理或引理。':'No supported public theorems or lemmas were found.');
  let covered=0;
  for(const declaration of names){
    lines.push('## '+inline(declaration),'');
    try{
      const result=await api('files/proof',{...request,declaration},{signal});
      if(result.axioms.includes('sorryAx')){
        lines.push(language==='zh'?'证明含未完成义务 `sorryAx`。':'Unfinished proof with a `sorryAx` dependency.','');
        continue;
      }
      const rows=narrate(result.tree,language,{style:'argument'});
      lines.push((language==='zh'?'传递公理：':'Transitive axioms: ')+inline(result.axioms.join(', ')||'[]'),'');
      for(const row of rows){
        const premise=row.premises?.map(item=>inline(item.label||item.term||item.type)).join(', ');
        const suffix=row.truncated||row.omittedProofArguments?(language==='zh'?'（此处展开有限）':' (bounded expansion)'):'';
        const value=row.bindingValue?' := '+inline(row.bindingValue):'';
        lines.push('  '.repeat(Math.min(row.depth,6))+'- '+row.phrase+' '+inline(row.expr)+value+(premise?' · '+premise:'')+suffix);
      }
      lines.push('');
      covered++;
    }catch(error){
      if(signal?.aborted)throw error;
      lines.push((language==='zh'?'此声明未能生成阅读：':'Reading unavailable for this declaration: ')+inline(error.message.replace(/\s+/g,' ').slice(0,750)),'');
    }
  }
  return {content:lines.join('\n')+'\n',covered,total:names.length};
}

export function connectFileWorkspace({api,element,editor,activate,showReading,markdownCandidate,download,language}){
  const byId=id=>document.getElementById(id);
  const files=byId('workspaceFiles'),filter=byId('workspaceFilter'),status=byId('fileWorkspaceStatus');
  const drafts=new Map();
  let active=null,paths=[],pending=false,job=null,connected=false;
  const selected=()=>Array.from(files.selectedOptions,option=>option.value);
  const field=record=>editor(isLean(record.path));
  function capture(){
    if(active)active.content=field(active).value;
  }
  function controls(){
    const busy=pending||!!job;
    const selection=selected();
    byId('workspaceOpen').disabled=busy||selection.length!==1;
    byId('workspaceCreate').disabled=busy||!connected;
    byId('workspaceReload').disabled=busy||!active;
    byId('workspaceSave').disabled=busy||!active||active.content===active.saved;
    byId('workspacePair').disabled=busy||!active||
      !existingPair(active.path,paths);
    byId('workspaceConvert').disabled=busy||!active||(isLean(active.path)&&active.content!==active.saved);
    byId('workspaceExport').disabled=busy||!selection.length;
    byId('workspaceCancel').hidden=!job;
    byId('workspaceActive').textContent=active?active.path+(active.content!==active.saved?' *':''):'';
    byId('workspaceActive').title=active?.path||'';
  }
  function render(){
    const previous=new Set(selected());
    files.replaceChildren();
    const query=filter.value.trim().toLowerCase();
    for(const path of paths){
      if(!path.toLowerCase().includes(query))continue;
      const option=element('option',path);
      option.value=path;
      option.selected=previous.has(path);
      files.append(option);
    }
    controls();
  }
  async function refresh(){
    const result=await api('files/list',{});
    connected=true;
    paths=result.paths;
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
  async function open(path,{reload=false}={}){
    capture();
    let record=drafts.get(path);
    if(reload&&record&&record.content!==record.saved&&
       !confirm('Discard the unsaved edits to this file and reload the disk version?'))return;
    if(reload||!record){
      const result=await api('files/read',{path});
      const content=editableText(result.content);
      record={...result,saved:content,content};
      drafts.set(path,record);
    }
    if(!activate(record.path,record.content))return;
    active=record;
    status.textContent='Opened '+path;
  }
  byId('workspaceConnect').onclick=()=>perform(async()=>{
    await refresh();status.textContent=paths.length+' Lean and Markdown files';
  });
  byId('workspaceOpen').onclick=()=>perform(()=>open(selected()[0]));
  files.ondblclick=()=>{if(selected().length===1)byId('workspaceOpen').click();};
  files.onchange=controls;
  filter.oninput=render;
  byId('workspaceReload').onclick=()=>perform(()=>open(active.path,{reload:true}));
  byId('workspacePair').onclick=()=>perform(()=>open(existingPair(active.path,paths)));
  byId('workspaceCreate').onclick=()=>perform(async()=>{
    const path=byId('workspaceNewPath').value.trim();
    await api('files/save',{path,content:'',revision:null});
    byId('workspaceNewPath').value='';
    await refresh();
    await open(path);
  });
  async function save(){
    capture();
    const record=active,content=record.content;
    const result=await api('files/save',{path:record.path,content,revision:record.revision});
    record.revision=result.revision;record.saved=content;
    status.textContent='Saved '+record.path;
  }
  byId('workspaceSave').onclick=()=>perform(save);
  byId('workspaceConvert').onclick=()=>perform(async()=>{
    capture();
    const {path,content,revision}=active;
    if(isLean(path)){
      if(content!==active.saved)throw Error('Save the Lean file before extracting its proof.');
      if(!confirm('Run Lean on this trusted file to generate its Markdown reading?'))return;
      const reading=await readLeanMarkdown(path,revision,api,language());
      if(active?.path!==path||field(active).value!==content)return;
      showReading(reading.content);
      download(reading.content,counterpart(path).split('/').at(-1),'text/markdown;charset=utf-8');
      status.textContent='Exported reading · '+reading.covered+'/'+reading.total+' declarations';
    }else{
      const candidate=markdownCandidate(content);
      if(!candidate)throw Error('Compile the Markdown and select any ambiguous proof candidates before exporting Lean.');
      download(candidate,counterpart(path).split('/').at(-1),'text/plain;charset=utf-8');
      status.textContent='Exported Lean candidate · check in Lean before relying on it.';
    }
  });
  byId('workspaceExport').onclick=async()=>{
    const selection=selected();
    if(pending||job||!selection.length)return;
    if(selection.length>256){status.textContent='Select at most 256 files per export.';return;}
    capture();
    if(selection.some(path=>isLean(path)&&drafts.has(path)&&drafts.get(path).content!==drafts.get(path).saved)){
      status.textContent='Save selected Lean drafts before extracting their proofs.';return;
    }
    if(selection.some(isLean)&&!confirm('Run Lean on the selected trusted files to generate Markdown readings?'))return;
    job=new AbortController();
    controls();
    const {signal}=job,entries=[],outputs=new Set(),report=['# Conversion results',''];
    const requestedLanguage=language();
    try{
      for(const [index,path] of selection.entries()){
        status.textContent=`Converting ${index+1}/${selection.length} · ${path}`;
        try{
          const output=counterpart(path);
          const key=output.toLowerCase();
          if(outputs.has(key))throw Error('Another selected file already produces '+output);
          const record=await api('files/read',{path},{signal});
          if(isLean(path)){
            const reading=await readLeanMarkdown(path,record.revision,api,requestedLanguage,{signal});
            entries.push({path:output,content:reading.content});
            report.push('- '+inline(path)+` → ${inline(counterpart(path))} · ${reading.covered}/${reading.total} extracted`);
          }else{
            const draft=drafts.get(path),content=draft?.content??editableText(record.content);
            const candidate=markdownCandidate(content,path);
            if(!candidate)throw Error('No complete selected proof candidate.');
            entries.push({path:output,content:candidate});
            report.push('- '+inline(path)+` → ${inline(counterpart(path))} · Lean candidate, independently check before use`);
          }
          outputs.add(key);
        }catch(error){
          if(signal.aborted)throw error;
          report.push('- '+inline(path)+' · '+inline(error.message));
        }
      }
      let reportPath='Conversion report.md';
      while(entries.some(entry=>entry.path.toLowerCase()===reportPath.toLowerCase()))reportPath='_'+reportPath;
      entries.push({path:reportPath,content:report.join('\n')+'\n'});
      const response=await fetch('/api/files/archive',{method:'POST',headers:{'Content-Type':'application/json'},
        body:JSON.stringify({entries}),signal});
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
  window.addEventListener('beforeunload',event=>{
    capture();
    if([...drafts.values()].some(record=>record.content!==record.saved))event.preventDefault();
  });
  render();
  return {
    detach(){capture();active=null;controls();},
    activePath:()=>active?.path,
  };
}

export function deterministicExport(source){
  const candidate=compileMathDocument(source);
  return candidate.readyToLoad?candidate.candidateSource:null;
}
