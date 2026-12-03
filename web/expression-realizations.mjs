import {compileFormula} from './math-formula.mjs';
import {validateJudgment} from './semantic-ir.mjs';

// Reviewed notation-to-declaration relation. The actual telescope determines
// explicit operand positions; the native expression retains hidden arguments.
const specs=[
 ['Eq','=',2],['And','∧',2],['Or','∨',2],
 ['Inter.inter','∩',2],['Union.union','∪',2],
 ['Set.preimage',"⁻¹'",2],['Set.image',"''",2]
];
export const expressionDeclarationNames=()=>specs.map(s=>s[0]);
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
   !Array.isArray(inventory.entries)||!equal(inventory.entries.map(e=>e.name),expressionDeclarationNames()))
  throw Error('Expected the exact expression declaration inventory.');
 return new Map(inventory.entries.map(entry=>[entry.name,entry]));
}
function visiblePositions(entry,head,args,arity){
 if(entry?.status!=='checked-signature')throw Error('Missing operator declaration.');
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
 if(type[0]==='pi'||positions.length!==arity)throw Error('Unsupported operator telescope.');
 return positions;
}
function spine(e){
 let head=e;const args=[];
 while(head[0]==='app'){args.unshift(head[2]);head=head[1];}
 return {head,args};
}
function textOf(node){
 if(node.kind==='local')return node.display;
 if(node.kind!=='operation')throw Error('Unknown expression realization.');
 const [a,b]=node.operands.map(textOf);
 if(node.operator==="⁻¹'")return (node.operands[0].kind==='local'?a:'('+a+')')+'^{-1}('+b+')';
 const symbol={'∩':'\\cap','∪':'\\cup','∧':'\\land','∨':'\\lor'}[node.operator]||node.operator;
 return '('+a+' '+symbol+' '+b+')';
}
export function recoverExpressionFormula(ir,inventory){
 const j=checked(ir),entries=inventoryMap(inventory);
 if(j.kind!=='proof')throw Error('Select a native proof goal.');
 let budget=512;
 function project(e){
  if(--budget<0)throw Error('Expression realization exceeds its structural budget.');
  if(e[0]==='local'){
   const d=j.context.find(x=>x.slot===e[1]);
   if(!d||d.internal||d.value!==null||typeof d.display!=='string'||
     !/^[\p{L}][\p{L}\p{N}_']*$/u.test(d.display)||
     j.context.filter(x=>x.display===d.display).length!==1)
    throw Error('Local name has no unambiguous presentation.');
   return {kind:'local',slot:d.slot,display:d.display,native:e};
  }
  const {head,args}=spine(e);
  if(head[0]!=='const')throw Error('Unsupported native expression head.');
  const spec=specs.find(s=>exact(head[1],s[0].split('.')));
  if(!spec)throw Error('No reviewed notation for this exact declaration.');
  const [declaration,operator,arity]=spec;
  const positions=visiblePositions(entries.get(declaration),head,args,arity);
  return {kind:'operation',declaration,operator,levels:head[2],
   arguments:args,visiblePositions:positions,operands:positions.map(i=>project(args[i])),native:e};
 }
 const projection=project(j.type),text=textOf(projection);
 const candidate=compileFormula(text,{preimageNotation:true});
 return {text,lean:candidate.lean,scoped:candidate.scoped,projection,status:'requires-native-reelaboration'};
}
// Definitional equality does not imply expression-level syntactic fidelity.
export function checkExpressionRealization(original,reelaborated){
 const a=checked(original),b=checked(reelaborated);
 if(!equal(original.declaration,reelaborated.declaration)||original.path!==reelaborated.path||
    !equal(original.universes,reelaborated.universes)||!equal(a.context,b.context)||!equal(a.type,b.type))
  throw Error('Native goal or local context changed.');
 if(!b.formula)throw Error('Expected an elaborated mathematical formula.');
 return {matchesGoal:b.formula.matchesGoal,structurePreserved:equal(a.type,b.formula.term),
  status:!b.formula.matchesGoal?'different-proposition':equal(a.type,b.formula.term)?'exact-structure':'definitionally-equal-only'};
}
