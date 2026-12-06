// A native query depends on its *search domain*, not just the evidence it
// selected. Full ordered visible telescopes (including let values) and
// environment epochs are deliberately conservative dependencies.
const clone=x=>structuredClone(x);
const fail=m=>{throw Error(m);};
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==='object'?
 Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const key=x=>JSON.stringify(canon(x));
const id=x=>typeof x==='string'&&x.length>0&&x.length<=160;
export function nativeDocumentSession({environment,solve}){
 if(!id(environment)||typeof solve!=='function')fail('Explicit environment epoch and solver required.');
 const scopes=new Map(),children=new Map(),queries=new Map(),watchers=new Map(),cache=new Map();
 let revision=0;const counts={started:0,reused:0,invalidated:0};
 const bucket=(map,k)=>{if(!map.has(k))map.set(k,new Set());return map.get(k);};
 function drop(q){
  if(cache.delete(q))counts.invalidated++;
 }
 function invalidateScope(scope){
  const stack=[scope],seen=new Set();
  while(stack.length){const k=stack.pop();if(seen.has(k))continue;seen.add(k);
   for(const q of watchers.get(k)??[])drop(q);
   for(const child of children.get(k)??[])stack.push(child);
  }
 }
 function setEnvironment(next){
  if(!id(next))fail('Explicit environment epoch required.');
  if(environment===next)return;
  environment=next;revision++;for(const q of cache.keys())drop(q);
 }
 function setScope(scope,{parent=null,bindings=[]}={}){
  if(!id(scope)||parent!==null&&!scopes.has(parent)||!Array.isArray(bindings)||bindings.length>32)fail('Invalid scope.');
  for(let p=parent;p!==null;p=scopes.get(p).parent)if(p===scope)fail('Cyclic scope.');
  const names=new Set();
  for(const b of bindings){
   if(!b||!id(b.name)||names.has(b.name)||!['given','assume','instance','define'].includes(b.kind)||
    typeof b.type!=='string'||!b.type.trim()||
    (b.kind==='define'?(typeof b.value!=='string'||!b.value.trim()):Object.hasOwn(b,'value')))
    fail('Invalid local binding.');
   names.add(b.name);
  }
  const next=clone({parent,bindings}),old=scopes.get(scope);
  if(old&&key(old)===key(next))return;
  if(old)children.get(old.parent)?.delete(scope);
  scopes.set(scope,next);bucket(children,parent).add(scope);revision++;invalidateScope(scope);
 }
 function visible(scope){
  const chain=[];for(let p=scope;p!==null;p=scopes.get(p).parent)chain.unshift(scopes.get(p));
  const bindings=chain.flatMap(x=>x.bindings);
  // Native draft currently rejects shadowing. Never silently pick an object.
  if(bindings.length>32||new Set(bindings.map(b=>b.name)).size!==bindings.length)fail('Unsupported shadowing or context length.');
  return bindings;
 }
 function setQuery(query,scope,plan){
  if(!id(query)||!scopes.has(scope)||!plan||typeof plan!=='object'||Object.hasOwn(plan,'bindings'))fail('Expected a native plan without duplicate context.');
  const next=clone({scope,plan}),old=queries.get(query);
  if(old&&key(old)===key(next))return;
  if(old)watchers.get(old.scope)?.delete(query);
  queries.set(query,next);bucket(watchers,scope).add(query);revision++;drop(query);
 }
 async function read(query){
  const q=queries.get(query);if(!q)fail('Unknown native query.');
  const plan=clone({...q.plan,bindings:visible(q.scope)});
  const stamp=key([environment,plan]);
  let entry=cache.get(query);
  if(entry?.stamp===stamp){counts.reused++;const result=await entry.promise;if(cache.get(query)!==entry)fail('Stale native result.');return clone(result);}
  const token={stamp,revision,environment};counts.started++;
  entry={stamp,promise:null};
  entry.promise=Promise.resolve().then(()=>solve(clone(plan),token.environment)).then(result=>{
   // Invalidate before publication: even A -> B -> A is a new revision.
   if(cache.get(query)!==entry)fail('Stale native result.');
   if(result?.schema!==1||result.format!=='leanduet.draft-discourse'||!Array.isArray(result.candidates)||
     !Array.isArray(result.obligations)||typeof result.complete!=='boolean')fail('Invalid native draft response.');
   return clone(result);
  }).catch(error=>{if(cache.get(query)===entry)cache.delete(query);throw error;});
  cache.set(query,entry);
  const result=await entry.promise;
  if(cache.get(query)!==entry)fail('Stale native result.');
  return clone(result);
 }
 return {setScope,setQuery,setEnvironment,read,stats:()=>({...counts,revision})};
}
