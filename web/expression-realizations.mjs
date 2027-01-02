import {compileFormula} from './math-formula.mjs';
import {validateJudgment} from './semantic-ir.mjs';

// Reviewed notation-to-declaration relation. The actual telescope determines
// explicit operand positions; the native expression retains hidden arguments.
const specs=[
 ['Eq','=',2],['And','∧',2],['Or','∨',2],
 ['Inter.inter','∩',2],['Union.union','∪',2],
 ['Set.preimage',"⁻¹'",2],['Set.image',"''",2],['Exists','∃',1]
];
export const expressionDeclarationNames=()=>specs.map(s=>s[0]);
const namePattern=/^[A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z][A-Za-z0-9_']*)*$/;
function nativeName(n){
 if(!Array.isArray(n))throw Error('Malformed native name.');
 if(!n.length)return '';
 if(n.length!==3||n[1]!=='str'||n[2].includes('.'))throw Error('Unsupported native name component.');
 const prefix=nativeName(n[0]);
 return prefix?prefix+'.'+n[2]:n[2];
}
export class MissingExpressionDeclaration extends Error{
 constructor(name){super('Need native declaration signature: '+name);this.declaration=name;}
}
// Discover one frontier of visible operands at a time. An unknown head
// stops descent until Lean supplies its telescope: guessing which of its
// arguments are visible would pull in hidden type and typeclass evidence.
export async function recoverExpressionFormulaFromEnvironment(ir,fetchSignatures,{maxDeclarations=16}={}){
 return recoverFromEnvironment(ir,fetchSignatures,{maxDeclarations});
}

// Select an actual field of the checked judgment; callers cannot supply
// arbitrary untyped expressions or manufacture a synthetic proof goal.
export async function recoverNativeExpressionFromEnvironment(ir,selection,fetchSignatures,{maxDeclarations=16}={}){
 return recoverFromEnvironment(ir,fetchSignatures,{maxDeclarations,selection});
}
async function recoverFromEnvironment(ir,fetchSignatures,{maxDeclarations,selection}){
 if(!Number.isSafeInteger(maxDeclarations)||maxDeclarations<1||maxDeclarations>16)throw Error('Invalid signature budget.');
 const inventory={schema:1,format:'leanduet.declaration-signatures',entries:[]};
 for(;;){
  const missing=new Set();
  const result=projectExpressionFormula(ir,inventory,missing,selection);
  if(!missing.size)return result;
  const names=[...missing];
  if(inventory.entries.length+names.length>maxDeclarations)throw Error('Expression signature budget exhausted.');
  const response=await fetchSignatures(names);
  if(response?.schema!==1||response.format!==inventory.format||
     !Array.isArray(response.entries)||response.entries.length!==names.length||
     names.some((name,i)=>response.entries[i]?.name!==name))
   throw Error('Unexpected declaration inventory response.');
  inventory.entries.push(...response.entries);
 }
}
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function exact(n,parts){
 if(!parts.length)return Array.isArray(n)&&n.length===0;
 return Array.isArray(n)&&n.length===3&&n[1]==='str'&&n[2]===parts.at(-1)&&exact(n[0],parts.slice(0,-1));
}
function checked(ir){
 validateJudgment(ir);
 if(!ir.judgment.roundTrip)throw Error('Native round-trip evidence required.');
 return ir.judgment;
}
function inventoryMap(inventory){
 if(inventory?.schema!==1||inventory.format!=='leanduet.declaration-signatures'||
   !Array.isArray(inventory.entries)||inventory.entries.length>16||
   inventory.entries.some(e=>!e||typeof e.name!=='string'||!namePattern.test(e.name))||
   new Set(inventory.entries.map(e=>e.name)).size!==inventory.entries.length)
  throw Error('Expected a bounded, unique expression declaration inventory.');
 return new Map(inventory.entries.map(entry=>[entry.name,entry]));
}
function visiblePositions(entry,head,args,arity){
 if(entry?.status!=='checked-signature')throw Error('Native declaration is unavailable.');
 const j=checked(entry.signature);
 if(entry.signature.path!=='signature'||j.context.length||j.term[0]!=='const'||
    !equal(j.term[1],head[1])||!equal(entry.signature.declaration,head[1])||
    head[2].length!==entry.signature.universes.length||!Array.isArray(entry.binders)||
    entry.binders.length!==args.length)throw Error('Operator declaration identity or saturation mismatch.');
 let type=j.type;const positions=[];
 for(const [i,b] of entry.binders.entries()){
  if(type[0]!=='pi'||b.index!==i||b.binder!==type[2])throw Error('Malformed operator telescope.');
  if(type[2]==='explicit')positions.push(i);
  type=type[4];
 }
 if(type[0]==='pi'||(arity!==null&&positions.length!==arity))throw Error('Unsupported operator telescope.');
 return positions;
}
function spine(e){
 let head=e;const args=[];
 while(head[0]==='app'){args.unshift(head[2]);head=head[1];}
 return {head,args};
}
function textOf(node){
 if(node.kind==='local'||node.kind==='bound'||node.kind==='literal')return node.display;
 if(node.kind==='named-application')return node.declaration+(node.operands.length?'('+node.operands.map(textOf).join(', ')+')':'');
 if(node.kind==='application')return '('+textOf(node.fn)+')('+node.operands.map(textOf).join(', ')+')';
 if(node.kind==='quantifier')return '('+node.operator+' '+node.display+' : '+textOf(node.domain)+', '+textOf(node.body)+')';
 if(node.kind==='arrow')return '('+textOf(node.domain)+' → '+textOf(node.body)+')';
 if(node.kind!=='operation')throw Error('Unknown expression realization.');
 const [a,b]=node.operands.map(textOf);
 if(node.operator==="⁻¹'")return (node.operands[0].kind==='local'?a:'('+a+')')+'^{-1}('+b+')';
 const symbol={'∩':'\\cap','∪':'\\cup','∧':'\\land','∨':'\\lor'}[node.operator]||node.operator;
 return '('+a+' '+symbol+' '+b+')';
}
export function recoverExpressionFormula(ir,inventory){
 return projectExpressionFormula(ir,inventory,null);
}
function projectExpressionFormula(ir,inventory,missing,selection){
 const j=checked(ir),entries=inventoryMap(inventory);
 let root=j.type;
 if(selection===undefined){
  if(j.kind!=='proof')throw Error('Select a native proof goal.');
 }else if(selection.kind==='term')root=j.term;
 else if(selection.kind==='type')root=j.type;
 else if(selection.kind==='binding-type'){
  const d=j.context.find(d=>d.slot===selection.slot);
  if(!d)throw Error('Unknown binding type selection.');
  root=d.type;
 }else throw Error('Unknown native expression selection.');
 let budget=512,serial=0;
 // Free names are reserved globally; bound names are chosen without capture.
 // The authoritative identity of a bound occurrence is its de Bruijn index.
 const occupied=new Set(j.context.map(d=>d.display));
 const declarationRoots=new Set();
 // Reserve names of all constants before choosing binder spellings.
 // This traverses native structure only; it performs no signature queries.
 function reserve(e){
  if(e[0]==='const'){try{declarationRoots.add(nativeName(e[1]).split('.')[0]);}catch{}return;}
  if(e[0]==='app'){reserve(e[1]);reserve(e[2]);}
  if(e[0]==='pi'||e[0]==='lambda'){reserve(e[3]);reserve(e[4]);}
  if(e[0]==='let'){reserve(e[2]);reserve(e[3]);reserve(e[4]);}
  if(e[0]==='projection')reserve(e[3]);
 }
 reserve(root);
 const identifier=/^[\p{L}][\p{L}\p{N}_']*$/u;
 const reserved=new Set(['by','fun','match','let','in','if','then','else','do','have','show','from','where','theorem','lemma','def','import','namespace','end','section','set_option','sorry','admit','sorryAx','true','false','Type','Prop','Nat','Int','True','False']);
 function chooseName(name,scope){
  const proposed=Array.isArray(name)&&name.length===3&&Array.isArray(name[0])&&name[0].length===0&&name[1]==='str'?name[2]:null;
  if(typeof proposed==='string'&&identifier.test(proposed)&&!reserved.has(proposed)&&!occupied.has(proposed)&&!declarationRoots.has(proposed)&&!scope.some(b=>b.display===proposed))return proposed;
  let generated;
  do{generated='duet_x'+(++serial);}while(occupied.has(generated)||declarationRoots.has(generated)||scope.some(b=>b.display===generated));
  return generated;
 }
 function binder(native,scope,operator,binding){
  if(binding[2]!=='explicit')throw Error('Unsupported implicit mathematical binder.');
  const display=chooseName(binding[1],scope);
  const domain=project(binding[3],scope);
  const body=project(binding[4],[{display,type:binding[3]},...scope]);
  return {kind:'quantifier',operator,display,domain,body,native};
 }
 function project(e,scope=[]){
  if(--budget<0)throw Error('Expression realization exceeds its structural budget.');
  if(e[0]==='bound'){
   const b=scope[e[1]];
   if(!b||b.display===null)throw Error('Out-of-scope or anonymous dependent object.');
   return {kind:'bound',index:e[1],display:b.display,native:e};
  }
  if(e[0]==='local'){
   const d=j.context.find(x=>x.slot===e[1]);
   if(!d||d.internal||d.value!==null||typeof d.display!=='string'||
     !identifier.test(d.display)||reserved.has(d.display)||
     j.context.filter(x=>x.display===d.display).length!==1)
    throw Error('Local name has no unambiguous presentation.');
   return {kind:'local',slot:d.slot,display:d.display,native:e};
  }
  if(e[0]==='sort'){
   if(equal(e[1],['zero']))return {kind:'literal',display:'Prop',native:e};
   if(equal(e[1],['succ',['zero']]))return {kind:'literal',display:'Type',native:e};
   throw Error('Unsupported universe expression.');
  }
  if(e[0]==='pi'){
   // Anonymous nondependent function types use arrows. Bound occurrences
   // still resolve by index; the unused binder cannot escape its scope.
   if(selection!==undefined&&!e[1].length&&e[2]==='explicit'){
    const body=project(e[4],[{display:null,type:e[3]},...scope]);
    return {kind:'arrow',domain:project(e[3],scope),body,native:e};
   }
   return binder(e,scope,'∀',e);
  }
  if(e[0]==='nat')return {kind:'literal',display:e[1],native:e};
  const {head,args}=spine(e);
  if(head[0]==='local'||head[0]==='bound'){
   const type=head[0]==='local'?j.context.find(d=>d.slot===head[1])?.type:scope[head[1]]?.type;
   let tail=type;
   for(const arg of args){
    if(tail?.[0]!=='pi'||tail[2]!=='explicit')throw Error('Unsupported implicit or dynamically returned function argument.');
    tail=tail[4];
   }
   if(!args.length)throw Error('Expected a function application.');
   return {kind:'application',fn:project(head,scope),operands:args.map(arg=>project(arg,scope)),native:e};
  }
  if(head[0]!=='const')throw Error('Unsupported native expression head.');
  if(!args.length&&!head[2].length&&exact(head[1],['Nat']))return {kind:'literal',display:'Nat',native:e};
  const spec=specs.find(s=>exact(head[1],s[0].split('.')));
  const declaration=nativeName(head[1]);
  if(!namePattern.test(declaration)||declaration.length>200||reserved.has(declaration)||
     (!spec&&occupied.has(declaration.split('.')[0])))
   throw Error('No unambiguous printable declaration identity.');
  if(!entries.has(declaration)){
   if(!missing)throw new MissingExpressionDeclaration(declaration);
   missing.add(declaration);
   return null; // Never rendered: another pass runs with the new signatures.
  }
  const positions=visiblePositions(entries.get(declaration),head,args,spec?spec[2]:null);
  // A named application is the general fallback, not a guessed human synonym.
  // All native arguments, even hidden ones, remain available for fidelity checks.
  if(!spec)return {kind:'named-application',declaration,levels:head[2],arguments:args,
   visiblePositions:positions,operands:positions.map(i=>project(args[i],scope)),native:e};
  const operator=spec[1];
  if(declaration==='Exists'){
   const lambda=args[positions[0]];
   if(lambda[0]!=='lambda')throw Error('Existential predicate is not an explicit binder.');
   return {...binder(e,scope,'∃',lambda),declaration,levels:head[2],arguments:args,visiblePositions:positions};
  }
  return {kind:'operation',declaration,operator,levels:head[2],
   arguments:args,visiblePositions:positions,operands:positions.map(i=>project(args[i],scope)),native:e};
 }
 const projection=project(root);
 if(missing?.size)return null;
 const text=textOf(projection);
 const candidate=compileFormula(text,{preimageNotation:true,qualifiedNames:true,allowSorts:selection!==undefined});
 return {text,lean:candidate.lean,scoped:candidate.scoped,projection,status:'requires-native-reelaboration'};
}
// Native binder names are annotations; erase only those annotations, never
// local identities, de Bruijn indices, binder information or hidden arguments.
function alphaShape(e){
 switch(e[0]){
  case 'pi':case 'lambda':return [e[0],[],e[2],alphaShape(e[3]),alphaShape(e[4])];
  case 'let':return [e[0],[],alphaShape(e[2]),alphaShape(e[3]),alphaShape(e[4]),e[5]];
  case 'app':return ['app',alphaShape(e[1]),alphaShape(e[2])];
  case 'projection':return [e[0],e[1],e[2],alphaShape(e[3])];
  default:return e;
 }
}
// Definitional equality does not imply expression-level syntactic fidelity.
export function checkExpressionRealization(original,reelaborated){
 const a=checked(original),b=checked(reelaborated);
 if(!equal(original.declaration,reelaborated.declaration)||original.path!==reelaborated.path||
    !equal(original.universes,reelaborated.universes)||!equal(a.context,b.context)||!equal(a.type,b.type))
  throw Error('Native goal or local context changed.');
 if(!b.formula)throw Error('Expected an elaborated mathematical formula.');
 const structurePreserved=equal(a.type,b.formula.term);
 const alphaStructurePreserved=equal(alphaShape(a.type),alphaShape(b.formula.term));
 return {matchesGoal:b.formula.matchesGoal,structurePreserved,alphaStructurePreserved,
  status:!b.formula.matchesGoal?'different-proposition':structurePreserved?'exact-structure':alphaStructurePreserved?'alpha-equivalent-structure':'definitionally-equal-only'};
}

// Display projection only. Match the native head, never an alias in ppExpr.
// Unknown heads, binders and implicit coercions retain Lean's delaboration.
export function describeClaim(j){
 const name=e=>{
  if(e?.[0]!=='const')return '';
  try{return nativeName(e[1]);}catch{return '';}
 };
 function read(e){
  if(e[0]==='local'){
   const d=j.context.find(x=>x.slot===e[1]);
   return d&&!d.internal&&j.context.filter(x=>x.display===d.display).length===1?d.display:null;
  }
  const args=[];
  while(e[0]==='app'){args.unshift(e[2]);e=e[1];}
  const op=name(e),a=args.at(-1);
  if(!a)return null;
  const unary={IsCompact:'为紧集',Continuous:'连续',IsClosed:'为闭集',IsOpen:'为开集',
   IsOpenMap:'为开映射',IsClosedMap:'为闭映射','Function.Injective':'为单射',
   'Function.Surjective':'为满射','Function.Bijective':'为双射'};
  if(Object.hasOwn(unary,op)){
   const x=read(a);
   return x&&x+' '+unary[op];
  }
  if(args.length<2)return null;
  const binary=new Map([['Function.comp','∘'],['Inter.inter','∩'],['Union.union','∪'],
   ['HAdd.hAdd','+'],['HMul.hMul','·'],['Eq','='],['LE.le','≤'],['LT.lt','<'],
   ['And','且'],['Or','或'],['Iff','当且仅当'],['Membership.mem','∈']]);
  if(!binary.has(op)&&!['Set.image','Set.preimage'].includes(op))return null;
  const l=read(args.at(-2)),r=read(a);
  if(!l||!r)return null;
  if(op==='Set.image'||op==='Set.preimage')return l+(op==='Set.image'?'':'⁻¹')+'('+r+')';
  if(op==='Membership.mem')return '('+r+' ∈ '+l+')';
  return '('+l+' '+binary.get(op)+' '+r+')';
 }
 return read(j.type)||j.typeDisplay;
}
