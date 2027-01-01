const MAX_FILES=50000,MAX_SOURCE_BYTES=128*1024*1024,MAX_FILE_BYTES=8*1024*1024,MAX_METADATA_BYTES=2*1024*1024;
const ignoredDirectories=new Set(['.git','.lake','node_modules','build','dist']);
const textFilePattern=/\.(?:lean|md|markdown|tex|mdx|toml|json|ya?ml|txt)$/i;
const declarationPattern=/^[\t ]*(?:(?:public|private|protected|noncomputable|unsafe|partial|local|scoped|meta)\s+)*(theorem|lemma|def|abbrev|opaque|structure|inductive|class|axiom|constant)\s+([\p{L}_][\p{L}\p{N}_'.]*)/gmu;
const scopePattern=/^[\t ]*(?:(?:public|private|noncomputable)[\t ]+)*(namespace|section|end)(?:[\t ]+([\p{L}_][\p{L}\p{N}_'.]*))?[\t ]*$/gmu;

function maskedLean(source){
  const out=source.split('');let i=0,block=0,string=false,line=false;
  const blank=(at)=>{if(out[at]!=='\n'&&out[at]!=='\r')out[at]=' ';};
  while(i<source.length){
    const c=source[i],n=source[i+1];
    if(line){blank(i);if(c==='\n')line=false;i++;continue;}
    if(string){blank(i);if(c==='\\'){if(i+1<source.length)blank(i+1);i+=2;continue;}if(c==='"')string=false;i++;continue;}
    if(block){if(c==='/'&&n==='-'){blank(i);blank(i+1);block++;i+=2;continue;}if(c==='-'&&n==='/'){blank(i);blank(i+1);block--;i+=2;continue;}blank(i);i++;continue;}
    if(c==='-'&&n==='-'){blank(i);blank(i+1);line=true;i+=2;continue;}
    if(c==='/'&&n==='-'){blank(i);blank(i+1);block=1;i+=2;continue;}
    if(c==='"'){blank(i);string=true;i++;continue;}
    i++;
  }
  return out.join('');
}

function maskAttributes(masked){
  const output=masked.split('');
  for(const match of masked.matchAll(/^[\t ]*@\[/gmu)){
    let start=match.index,offset=start+match[0].length;
    while(offset<masked.length){
      let depth=1;
      while(offset<masked.length&&depth){
        const char=masked[offset++];
        if(char==='[')depth++;
        if(char===']')depth--;
      }
      if(depth)break;
      for(let at=start;at<offset;at++){
        if(output[at]!=='\r'&&output[at]!=='\n')output[at]=' ';
      }
      const next=/^[\t ]*@\[/.exec(masked.slice(offset));
      if(!next)break;
      start=offset;
      offset+=next[0].length;
    }
  }
  return output.join('');
}

function lineStarts(source){const starts=[0];for(let i=0;i<source.length;i++)if(source[i]==='\n')starts.push(i+1);return starts;}
function lineAt(starts,offset){let low=0,high=starts.length;while(low<high){const mid=(low+high)>>>1;if(starts[mid]<=offset)low=mid+1;else high=mid;}return low;}
function parentDirectories(path){return path.split('/').slice(0,-1).filter(Boolean);}

export function scanLeanFile(source,path){
  const masked=maskAttributes(maskedLean(source)),starts=lineStarts(source),events=[];
  for(const match of masked.matchAll(scopePattern))events.push({kind:match[1],name:match[2],at:match.index});
  for(const match of masked.matchAll(declarationPattern))events.push({kind:'declaration',declarationKind:match[1],name:match[2],at:match.index,nameAt:match.index+match[0].lastIndexOf(match[2])});
  events.sort((a,b)=>a.at-b.at||a.kind.localeCompare(b.kind));
  const imports=[...masked.matchAll(/^[\t ]*(?:(?:public|private|meta|all)[\t ]+)*import[\t ]+([\p{L}_][\p{L}\p{N}_'.]*)/gmu)].map(match=>({module:match[1],line:lineAt(starts,match.index)}));
  let nextDeclarationAt=source.length;for(let i=events.length-1;i>=0;i--){if(events[i].kind==='declaration'){events[i].end=nextDeclarationAt;nextDeclarationAt=events[i].at;}}
  const scopes=[],declarations=[];
  for(let i=0;i<events.length;i++){
    const event=events[i];
    if(event.kind==='namespace'||event.kind==='section'){scopes.push(event);continue;}
    if(event.kind==='end'){
      if(!event.name)scopes.pop();
      else{
        for(let n=scopes.length-1;n>=0;n--){
          const suffix=scopes.slice(n).filter(scope=>scope.kind==='namespace').map(scope=>scope.name).join('.');
          if(scopes[n].name===event.name||suffix===event.name){scopes.length=n;break;}
        }
      }
      continue;
    }
    const end=event.end,body=masked.slice(event.at,end);
    const keyword=event.declarationKind;
    const role=keyword==='axiom'||keyword==='constant'?'assumption':(['theorem','lemma'].includes(keyword)?'theorem':'definition');
    const incomplete=/\b(?:sorry|admit)\b/u.test(body);
    const namespace=scopes.filter(scope=>scope.kind==='namespace'&&scope.name).map(scope=>scope.name);
    const qualifiedName=event.name.startsWith('_root_.')?event.name.slice(7):[...namespace,event.name].join('.');
    declarations.push({name:event.name,qualifiedName,kind:keyword,role,path,
      line:lineAt(starts,event.at),nameOffset:event.nameAt,start:event.at,end,startLine:lineAt(starts,event.at),endLine:lineAt(starts,Math.max(event.at,end-1)),
      incomplete,sourceStatus:incomplete?'contains a visible sorry/admit token':'source only · not Lean-checked'});
  }
  return {path,imports,declarations,sourceBytes:new TextEncoder().encode(source).length};
}

function modulePath(path){return path.replace(/^_root_\./,'').split('.').join('/').replaceAll('\\','/').replace(/\.lean$/,'');}
function makeTree(paths){
  const root={name:'',path:'',type:'directory',children:new Map()};
  for(const path of paths){let node=root;for(const part of path.split('/')){if(!part)continue;const nextPath=node.path?node.path+'/'+part:part;let child=node.children.get(part);if(!child){child={name:part,path:nextPath,type:textFilePattern.test(nextPath)||nextPath==='lean-toolchain'?'file':'directory',children:new Map()};node.children.set(part,child);}node=child;}}
  const flatten=(node,depth=0)=>[...node.children.values()].sort((a,b)=>a.type===b.type?a.name.localeCompare(b.name):a.type==='directory'?-1:1).flatMap(child=>[{name:child.name,path:child.path,type:child.type,depth},...flatten(child,depth+1)]);
  return flatten(root);
}

function rootAndPath(file){
  const raw=file.webkitRelativePath||file.name||'',parts=raw.replaceAll('\\','/').split('/').filter(Boolean);
  if(parts.length>1)return {root:parts[0],path:parts.slice(1).join('/')};
  return {root:'',path:parts[0]||''};
}

async function yieldToBrowser(){await new Promise(resolve=>setTimeout(resolve,0));}

export async function indexLeanProject(fileList,{onProgress=()=>{},signal}={}){
  const files=Array.from(fileList||[]);if(!files.length)throw Error('The selected directory is empty.');
  if(files.length>MAX_FILES)throw Error(`The selected directory contains ${files.length} entries; the limit is ${MAX_FILES}.`);
  const normalized=files.map(file=>({...rootAndPath(file),file})).filter(item=>item.path&&!parentDirectories(item.path).some(part=>ignoredDirectories.has(part)));
  const rootName=normalized.find(item=>item.root)?.root||normalized[0]?.file.name||'Lean project';
  const leanFiles=normalized.filter(item=>item.path.endsWith('.lean'));
  const totalBytes=leanFiles.reduce((sum,item)=>sum+item.file.size,0);
  if(totalBytes>MAX_SOURCE_BYTES)throw Error(`Lean source is ${Math.ceil(totalBytes/1048576)} MiB; the browser index limit is 128 MiB.`);
  const metadataPaths=new Set(['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']);
  const metadata={};
  for(const item of normalized){if(metadataPaths.has(item.path)&&item.file.size<=MAX_METADATA_BYTES)metadata[item.path]=await item.file.text();}
  let dependencies=[];
  try{const manifest=JSON.parse(metadata['lake-manifest.json']||'{}');dependencies=(manifest.packages||[]).map(pkg=>({name:pkg.name,source:pkg.type||pkg.source||'declared dependency',url:pkg.url||'',revision:pkg.rev||''}));}catch{metadata.manifestWarning='lake-manifest.json could not be parsed.';}
  const paths=leanFiles.map(item=>item.path).sort();let scanned=0;const declarations=[],imports=[],fileSummaries=[];
  for(const item of leanFiles){
    if(signal?.aborted)throw new DOMException('Project indexing was cancelled.','AbortError');
    if(item.file.size>MAX_FILE_BYTES){fileSummaries.push({path:item.path,skipped:'file exceeds 8 MiB; opening it remains available'});scanned++;onProgress({scanned,total:leanFiles.length,path:item.path});continue;}
    const source=await item.file.text(),scan=scanLeanFile(source,item.path);declarations.push(...scan.declarations);imports.push(...scan.imports.map(row=>({...row,path:item.path})));fileSummaries.push({path:item.path,declarations:scan.declarations.length,imports:scan.imports.length,size:item.file.size});
    scanned++;onProgress({scanned,total:leanFiles.length,path:item.path});if(scanned%8===0)await yieldToBrowser();
  }
  const pathSet=new Set(paths);
  const resolvedImports=imports.map(item=>{const base=modulePath(item.module)+'.lean',candidates=[base,'src/'+base,'Mathlib/'+base];const resolved=candidates.find(path=>pathSet.has(path));return {...item,resolved:resolved||null};});
  const visibleFiles=normalized.filter(item=>item.path.endsWith('.lean')||textFilePattern.test(item.path)||metadataPaths.has(item.path)).map(item=>item.path);
  return {format:'leanduet.lean-project-index',version:1,rootName,files:normalized.map(item=>item.path),leanPaths:paths,tree:makeTree(visibleFiles),metadata:{toolchain:(metadata['lean-toolchain']||'').trim()||null,lakefile:metadata['lakefile.lean']?'lakefile.lean':metadata['lakefile.toml']?'lakefile.toml':null,dependencies,manifestWarning:metadata.manifestWarning||null},declarations,imports:resolvedImports,fileSummaries,summary:{leanFiles:leanFiles.length,sourceBytes:totalBytes,declarations:declarations.length,theorems:declarations.filter(row=>row.role==='theorem').length,definitions:declarations.filter(row=>row.role==='definition').length,assumptions:declarations.filter(row=>row.role==='assumption').length,visibleIncomplete:declarations.filter(row=>row.incomplete).length},filesByPath:new Map(normalized.map(item=>[item.path,item.file]))};
}

export function findDeclarationRange(source,declaration){
  return {start:declaration.start,end:declaration.end};
}

// Local module graph only. Imported names do not imply proof-term use.
export function moduleDependencies(imports,path){
  const graph=new Map();
  for(const item of imports){
    if(!graph.has(item.path))graph.set(item.path,new Set());
    graph.get(item.path).add(item.resolved||'external: '+item.module);
  }
  const direct=[...(graph.get(path)||[])],seen=new Set([path,...direct]),queue=[...direct];
  for(const node of queue)for(const next of graph.get(node)||[]){
    if(!seen.has(next)){seen.add(next);queue.push(next);}
  }
  return {direct,indirect:queue.slice(direct.length)};
}
