// Inject the separately compiled GF grammar and runtime. GF literals here
// are premise identifiers only. Formula elaboration stays in LeanDuet.
import {planConceptCandidates} from './typed-concept.mjs';

const rules=new Map([
 ['OrLeft',['Or.inl']],
 ['OrRight',['Or.inr']],
 ['Forward',['Iff.mp']],
 ['Backward',['Iff.mpr']],
 ['Contradiction',['False.elim']],
 ['Composition',['Continuous.comp']],
 ['CompactImage',['IsCompact.image']],
 ['CompactUnion',['IsCompact.union']],
 ['LeChain',['le_trans']],

 ['Symmetry',['Eq.symm']],['Transitivity',['Eq.trans']],
 ['LeftPart',['And.left']],['RightPart',['And.right']],
 ['UnspecifiedPart',['And.left','And.right']],['Conjunction',['And.intro']]
]);
const name=/^[A-Za-z_][A-Za-z0-9_']{0,63}$/;
function concrete(grammar,lang){
 const c=grammar.concretes[lang==='zh'?'DuetChi':lang==='en'?'DuetEng':''];
 if(!c)throw Error('Expected a Chinese or English GF grammar.');
 return c;
}
export function parseGFCitations(grammar,lang,text){
 if(typeof text!=='string'||text.length>256||/["\r\n]/.test(text))return [];
 const intents=[];
 for(const tree of concrete(grammar,lang).parseString(text,'Sentence')){
  const choices=rules.get(tree.name);
  if(!choices)continue;
  const required=tree.args.map(arg=>{
   if(arg.name!=='Named'||arg.args.length!==1)return null;
   const literal=arg.args[0].name;
   return /^"[A-Za-z_][A-Za-z0-9_']{0,63}"$/.test(literal)?literal.slice(1,-1):null;
  });
  if(required.every(Boolean))intents.push({rules:[...choices],required});
 }
 return intents;
}
export function renderGFCitation(grammar,lang,step){
 const entry=[...rules].find(([,rs])=>rs.length===1&&rs[0]===step.rule);
 const names=step.premises.map(p=>p.label);
 if(!entry||!names.every(n=>typeof n==='string'&&name.test(n))||
   names.length!==grammar.abstract.types[entry[0]].args.length)throw Error('Unsupported GF step.');
 // The upstream variadic Fun constructor skips argument zero. Its abstract
 // tree reader retains all ordered children, including repeated names.
 const tree=grammar.abstract.parseTree([entry[0],...names.map(n=>'(Named "'+n+'")')].join(' '));
 const text=concrete(grammar,lang).linearize(tree).replaceAll('"','');
 const back=parseGFCitations(grammar,lang,text);
 if(back.length!==1||back[0].rules.length!==1||back[0].rules[0]!==step.rule||
    JSON.stringify(names)!==JSON.stringify(back[0].required))throw Error('GF changed the citation.');
 return text;
}
export async function planGFCitations(grammar,lang,text,ir,fetchSignatures){
 const readings=[];
 for(const intent of parseGFCitations(grammar,lang,text)){
  const inventory=await fetchSignatures(intent.rules);
  readings.push({intent,inventory,plan:planConceptCandidates(intent,inventory,ir)});
 }
 return readings;
}

// Resolve a complete reading or fail closed when parses disagree on slots.
export function readCitation(grammar,lang,text,fallback){
 const readings=grammar?parseGFCitations(grammar,lang,text.trim().replace(/。$/u,'')):[];
 if(!readings.length)return fallback(text);
 const required=readings[0].required;
 if(readings.some(r=>JSON.stringify(r.required)!==JSON.stringify(required)))
  throw Error('Ambiguous premise order. Specify the ordered references.');
 return {rules:[...new Set(readings.flatMap(r=>r.rules))],required};
}
