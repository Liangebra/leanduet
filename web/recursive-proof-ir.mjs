import {validateJudgment} from './semantic-ir.mjs';

const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const require=(ok,message)=>{if(!ok)throw Error(message);};
function spine(term){
 const args=[];let head=term;
 while(head[0]==='app'){args.unshift(head[2]);head=head[1];}
 return {head,args};
}
// Close only the newly introduced local. Existing bound indices belong to
// inner binders and are unchanged. This is abstraction, not substitution.
function closeLocal(e,slot,depth=0){
 switch(e[0]){
  case 'local':return e[1]===slot?['bound',depth]:e;
  case 'app':return ['app',closeLocal(e[1],slot,depth),closeLocal(e[2],slot,depth)];
  case 'lambda':case 'pi':
   return [e[0],e[1],e[2],closeLocal(e[3],slot,depth),closeLocal(e[4],slot,depth+1)];
  case 'let':
   return ['let',e[1],closeLocal(e[2],slot,depth),closeLocal(e[3],slot,depth),closeLocal(e[4],slot,depth+1),e[5]];
  case 'projection':return ['projection',e[1],e[2],closeLocal(e[3],slot,depth)];
  default:return e;
 }
}
// The native backend supplies checked judgments. Verify the structural
// relationship between them, without inventing a browser-side type checker.
// A retained opaque node is evidence, not an interpreted mathematical argument.
export function reconstructProofIR(ir){
 require(ir?.schema===1&&ir.format==='leanduet.recursive-proof-ir'&&typeof ir.selectedPath==='string','Invalid proof IR.');
 const paths=new Set(),steps=[];
 let count=0,opaque=0;
 function visit(node,path,context){
  require(node?.path===path&&!paths.has(path)&&++count<=48,'Invalid proof occurrence or exhausted node budget.');
  paths.add(path);
  const j=validateJudgment({schema:1,format:'leanduet.kernel-judgment',declaration:ir.declaration,
   universes:ir.universes,path,judgment:node.judgment}).judgment;
  require(j.kind==='proof'&&j.roundTrip,'Missing native proof evidence.');
  if(context!==undefined)require(equal(j.context,context),'Unexpected local context.');
  require(Array.isArray(node.edges),'Invalid proof edges.');
  const t=j.term;
  let rebuilt=t;
  const child=(edge,p,c)=>visit(edge.node,p,c);
  if(node.kind==='application'){
   require(t[0]==='app'&&node.binderSlot===null,'Invalid application node.');
   const {head,args}=spine(t);let h=head;
   const used=new Set();
   for(const edge of node.edges){
    if(edge.role==='head'){
     require(!used.has('head'),'Duplicate proof head.');used.add('head');
     h=child(edge,path+'/head',j.context);
     require(equal(h,head),'Proof head changed.');
    }else{
     const i=edge.index;
     require(edge.role==='argument'&&Number.isSafeInteger(i)&&i>=0&&i<args.length&&!used.has(i),'Invalid or duplicate proof argument.');
     used.add(i);
     const a=child(edge,path+'/arg'+i,j.context);
     require(equal(a,args[i]),'Proof argument changed.');args[i]=a;
    }
   }
   // Evidence comes from the same Lean invocation as the judgment. Check
   // its positional binding here, without reproducing definitional equality.
   const info=node.applicationInfo;
   if(info!=null){
    const deps=(xs,n)=>Array.isArray(xs)&&xs.every((x,i)=>Number.isSafeInteger(x)&&
     x>=0&&x<n&&(!i||xs[i-1]<x));
    require(info.status==='lean-fun-info'&&Array.isArray(info.roles)&&info.roles.length===args.length&&
     deps(info.resultDeps,args.length),'Invalid native application evidence.');
    for(const [i,r] of info.roles.entries()){
     require(r?.index===i&&deps(r.backDeps,i)&&typeof r.isProof==='boolean'&&
      ['explicit','implicit','strictImplicit','instance'].includes(r.visibility)&&
      (r.visibility==='instance'?r.role==='instance':r.isProof?r.role==='proof':
       ['object','type-or-proposition'].includes(r.role))&&
      r.isProof===used.has(i),'Native role or proof edge mismatch.');
     validateJudgment({schema:1,format:'leanduet.kernel-judgment',declaration:ir.declaration,
      universes:ir.universes,path,judgment:{...j,term:r.domain,type:['sort',['zero']]}});
    }
   }
   rebuilt=args.reduce((f,a)=>['app',f,a],h);
  }else if(node.kind==='lambda'||node.kind==='let'){
   const isLet=node.kind==='let';
   require(t[0]===node.kind,'Wrong binder constructor.');
   require(Number.isSafeInteger(node.binderSlot),'Missing binder identity.');
   const bodies=node.edges.filter(e=>e.role==='body'),values=node.edges.filter(e=>e.role==='value');
   require(bodies.length===1&&values.length<=(isLet?1:0)&&node.edges.length===bodies.length+values.length,'Invalid binder edges.');
   const body=bodies[0].node;
   const extended=body?.judgment?.context;
   require(Array.isArray(extended)&&extended.length===j.context.length+1&&
    equal(extended.slice(0,-1),j.context),'Binder context is not an exact extension.');
   const d=extended.at(-1);
   require(d.slot===node.binderSlot&&equal(d.name,t[1])&&
    equal(d.type,t[isLet?2:3])&&d.binder===(isLet?'explicit':t[2])&&
    equal(d.value,isLet?t[3]:null),'Binder identity or type changed.');
   const b=closeLocal(child(bodies[0],path+'/body',extended),d.slot);
   if(isLet){
    const v=values.length?child(values[0],path+'/value',j.context):t[3];
    require(equal(v,t[3]),'Let value changed.');
    rebuilt=['let',t[1],t[2],v,b,t[5]];
   }else rebuilt=['lambda',t[1],t[2],t[3],b];
  }else{
   require(node.edges.length===0&&node.binderSlot===null&&
    (node.kind==='hypothesis'&&t[0]==='local'||node.kind==='reference'&&t[0]==='const'||node.kind==='opaque'),'Invalid proof leaf.');
   if(node.kind==='opaque')opaque++;
  }
  require(equal(rebuilt,t),'Proof structure did not round trip.');
  steps.push({path,kind:node.kind,type:j.typeDisplay,term:j.termDisplay,children:node.edges.map(e=>e.node.path)});
  return rebuilt;
 }
 const term=visit(ir.root,'proof');
 return {status:'exact-native-structure',term,nodes:count,opaque,steps};
}

// Extract an occurrence as a composable subproof without changing its
// native local context. Internal paths are rebased; provenance is retained.
export function proofSubtree(ir,path){
 reconstructProofIR(ir);
 function find(n){if(n.path===path)return n;for(const e of n.edges){const r=find(e.node);if(r)return r;}}
 const root=find(ir.root);
 if(!root)throw Error('Unknown proof occurrence.');
 function rebase(n){return {...n,path:'proof'+n.path.slice(path.length),
  edges:n.edges.map(e=>({...e,node:rebase(e.node)}))};}
 return {...ir,originOccurrence:path,root:rebase(root)};
}
