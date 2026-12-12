// Structural readiness is a projection of the existing proof graph.
// It is deliberately NOT a Lean verifier or a proof-irrelevance test.
export function auditProofReadiness(graph){
 const nodes=new Map(),duplicateIds=new Set(),seenGraphs=new Set();
 function visit(g){
  if(!g||seenGraphs.has(g))return;
  seenGraphs.add(g);
  for(const n of g.nodes||[]){
   const old=nodes.get(n.id);
   // Child scopes repeat their inherited context. Keep the actual introduction.
   if(!old||(old.kind==='context'&&n.kind!=='context'))nodes.set(n.id,n);
   else if(old.kind!=='context'&&n.kind!=='context'&&old!==n)duplicateIds.add(n.id);
   for(const child of [...(n.branches||[]),...(n.subgoals||[])])visit(child.graph);
  }
 }
 visit(graph);
 const edges=new Map(),reverse=new Map(),missing=[];
 for(const [id,n] of nodes){
  // Do not promote candidate or constraint/invalidation edges to proof edges.
  const deps=[...new Set([...(n.dependencies||[]),
   ...[...(n.branches||[]),...(n.subgoals||[])].map(c=>c.resultId).filter(Boolean)])];
  edges.set(id,deps);
  for(const dep of deps){
   if(!nodes.has(dep)){missing.push({id,dependency:dep});continue;}
   if(!reverse.has(dep))reverse.set(dep,new Set());
   reverse.get(dep).add(id);
  }
 }
 const direct=new Map(),waiting=new Set();
 for(const [id,n] of nodes){
  if(n.kind==='context')continue;
  const reason=n.resolutionStatus||'open-obligation';
  if(n.proofStatus==='depends-on-open'||reason==='depends-on-open'){
   waiting.add(id);continue;
  }
  if(n.proofStatus==='open'||n.status==='unresolved'||n.application==='?'){
   // A parent operation may merely aggregate its unfinished children.
   // Preserve its own failure if there is no located child blocker below.
   direct.set(id,reason);
  }
 }
 const causes=new Map([...nodes.keys()].map(id=>[id,new Set()]));
 function propagate(id){
  const queue=[id],seen=new Set();
  for(let i=0;i<queue.length;i++){
   const current=queue[i];
   if(seen.has(current))continue;
   seen.add(current);causes.get(current).add(id);
   for(const dependent of reverse.get(current)||[])queue.push(dependent);
  }
 }
 for(const id of direct.keys())propagate(id);
 // A child failure can explain the parent's aggregate open status.
 // Suppress only aggregate open-obligation entries, not independent errors.
 const aggregated=[];
 for(const [id,reason] of direct){
  const n=nodes.get(id);
  const children=[...(n.branches||[]),...(n.subgoals||[])];
  if(reason==='open-obligation'&&children.length&&children.every(c=>c.resultId)&&
     children.some(c=>[...(causes.get(c.resultId)||[])].some(root=>root!==id)))aggregated.push(id);
 }
 for(const id of aggregated){
  direct.delete(id);
  for(const set of causes.values())set.delete(id);
 }
 // A compiler-reported open dependency without a visible cause must remain
 // unresolved, e.g. a provisional binding inherited from a caller.
 for(const id of waiting){
  if(!causes.get(id).size){
   direct.set(id,'unlocated-open-dependency');propagate(id);
  }
 }
 const entries=[...nodes].map(([id,n])=>({
  id,kind:n.kind,type:n.type??null,
  state:direct.has(id)?'open':causes.get(id).size?'graph-blocked':
   n.kind==='context'?'context':n.proofStatus==='candidate'?'candidate-unverified':'unclassified',
  blockingIds:[...causes.get(id)],
  reason:direct.get(id)??null
 }));
 const obligations=[...direct].map(([id,reason])=>({
  id,reason,type:nodes.get(id).type??null,
  blockingCount:entries.filter(e=>e.id!==id&&e.blockingIds.includes(id)).length
 }));
 return {schema:1,kind:'structural-proof-readiness',verification:'not-run',
  obligations,entries,missingDependencies:missing,duplicateIds:[...duplicateIds]};
}

// A revision-local surface contract: exact ordered context and target.
// This is stricter than alpha-equivalence and does not assert native type equality.
// Use it to detect accidental edits; native verification remains authoritative.
export function captureDraftTarget(graph){
 return {schema:1,goal:graph?.goal??null,context:(graph?.nodes||[])
  .filter(n=>n.kind==='context').map(n=>({id:n.id,name:n.name??null,type:n.type??null}))};
}
export function sameDraftTarget(a,b){
 return !!a&&!!b&&a.schema===1&&b.schema===1&&a.goal!==null&&b.goal!==null&&
  a.goal===b.goal&&JSON.stringify(a.context)===JSON.stringify(b.context);
}

// A demand-driven projection of an already evaluated draft. Keep the raw
// incremental/cold compiler result identical; do not cache stale diagnostics.
export function projectDraftReadiness(draft){
 return {readiness:auditProofReadiness(draft.graph),targetContract:captureDraftTarget(draft.graph)};
}
