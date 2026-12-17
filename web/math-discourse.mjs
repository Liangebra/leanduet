import {compileFormula} from './math-formula.mjs';
import {parseLatexPresentation,parseMathDocument} from './math-document.mjs';

const formulaPattern=/\$\$([\s\S]+?)\$\$|\$([^\n$]+?)\$|\\\(([\s\S]+?)\\\)|\\\[([\s\S]+?)\\\]/gu;
const roleLabels={
  heading:'文档标题',
  theorem_statement:'定理陈述',proof_start:'证明开始',
  introduce_object:'引入对象',assume_proposition:'引入假设',define_object:'定义或记号',
  ambiguous_setup:'“设”的语义候选待判定',
  object_description_candidate:'对象类型候选',
  existence_claim:'存在性主张',witness_construction:'见证构造候选',
  arbitrary_case:'任意对象',without_loss:'不妨设',goal_reduction:'目标化归',
  theorem_reference:'引用数学结果',definition_reference:'诉诸定义',
  contradiction:'反证结构',case_split:'分类讨论',inference:'推理连接',
  finite_intersection_property:'有限交性质',choice_principle:'选择公理依赖',
  proof_closure:'证明结束'
};
const obligationsByRole={
  theorem_statement:['将定理陈述与目标 Lean 类型逐项对齐'],
  proof_start:['恢复完整证明依赖及其实际证明项'],
  introduce_object:['恢复对象类型与所在作用域'],
  assume_proposition:['恢复假设的命题类型'],
  ambiguous_setup:['判断“设”是在引入对象、引入对象的性质，还是加入命题假设'],
  object_description_candidate:['确认此对象描述是新对象声明、类型标注还是已有对象的性质断言'],
  existence_claim:['恢复存在对象的定义域、性质及见证依赖'],
  witness_construction:['确定构造对象、目标性质与需由 Lean 关闭的存在性义务'],
  define_object:['恢复定义的类型和值，并保持对象身份'],
  arbitrary_case:['确定量词、对象类型与作用域'],
  without_loss:['确认“不妨设”所依赖的对称性或等价变换'],
  goal_reduction:['恢复当前 Lean 目标及化归后的证明义务'],
  theorem_reference:['解析引用名称并核对定理类型'],
  definition_reference:['解析所用定义并核对其适用对象'],
  contradiction:['恢复反设命题及矛盾来源'],
  case_split:['确定分支命题与各分支目标'],
  finite_intersection_property:['识别所用集合族及其有限子族'],
  choice_principle:['确认选择公理或相应经典逻辑依赖'],
  inference:['识别依赖前提、结论与省略的推导'],
  proof_closure:['确认所有局部证明义务均已关闭']
};

function trimRange(source,start,end){
  while(start<end&&/\s/u.test(source[start]))start++;
  while(end>start&&/\s/u.test(source[end-1]))end--;
  return {start,end};
}

function sentenceRanges(source,start,end){
  const ranges=[];let segmentStart=start,index=start,mathEnd=-1;
  while(index<end){
    if(index>=mathEnd){
      const tail=source.slice(index,end);
      const delimiter=/^(\$\$|\\\[|\\\(|\$)/u.exec(tail);
      if(delimiter){
        const open=delimiter[1],close=open==='$$'?'$$':open==='\\['?'\\]':open==='\\('? '\\)':'$';
        const bodyStart=index+open.length,closeAt=source.indexOf(close,bodyStart);
        if(closeAt>=0&&closeAt<end){mathEnd=closeAt+close.length;index=mathEnd;continue;}
      }
    }
    const char=source[index];
    const terminal=char==='。'||char==='！'||char==='？'||char==='!'||char==='?'||char==='；'||char===';';
    const period=char==='.'&&(index+1===end||/\s/u.test(source[index+1]))&&
      (index===start||!/[\p{N}]/u.test(source[index-1]));
    if(terminal||period){
      const range=trimRange(source,segmentStart,index+1);if(range.end>range.start)ranges.push(range);
      segmentStart=index+1;
    }
    index++;
  }
  const tail=trimRange(source,segmentStart,end);if(tail.end>tail.start)ranges.push(tail);
  return ranges;
}

function cleanWithOffsets(text){
  let clean='';const offsets=[];
  for(let index=0;index<text.length;){
    if(text.startsWith('**',index)||text.startsWith('__',index)){index+=2;continue;}
    if(text[index]==='`'){
      const fence=/^`+/u.exec(text.slice(index))[0],close=text.indexOf(fence,index+fence.length);
      if(close>=0){index=close+fence.length;continue;}
    }
    clean+=text[index];offsets.push(index);index++;
  }
  return {clean,offsets};
}

function classifySetup(tail){
  const clause=tail.split(/[，,。；;！？!?]/u,1)[0].trim();
  if(!clause)return {kind:'ambiguous_setup',interpretations:['introduce_object','assume_proposition']};
  const subject=/^(?:\$[^$\n]+\$|\\\([^\n]*?\\\)|[A-Za-z][A-Za-z0-9_']*)/u.exec(clause)?.[0]||null;
  const remainder=subject?clause.slice(subject.length).trim():clause;
  const declaration=/^(?:为|是)\s*(.{1,48})/u.exec(remainder)?.[1]?.trim()||'';
  if(declaration&&/(?:一族|一组|一类|一个|一张|一项|指标集|空间|集合|子集|开覆盖|子基|函数|映射|关系|群|环|域|模|向量空间|拓扑|滤子|网|点|元素)/u.test(declaration)){
    return {kind:'introduce_object',subjectCandidate:subject,conditionText:declaration,
      interpretations:['introduce_object']};
  }
  if(/^(?:成立|为真|为假|等于|大于|小于|非空)/u.test(remainder)){
    return {kind:'assume_proposition',subjectCandidate:subject,conditionText:remainder,
      interpretations:['assume_proposition']};
  }
  return {kind:'ambiguous_setup',subjectCandidate:subject,
    conditionText:remainder||clause,interpretations:['introduce_object','assume_proposition']};
}

function actsFor(text,absoluteStart){
  const {clean,offsets}=cleanWithOffsets(text);
  const matches=[];
  const add=(kind,regex,{queryGroup=null,priority=0}={})=>{
    for(const match of clean.matchAll(regex)){
      const leading=match[0].length-match[0].trimStart().length;
      const relative=match.index+leading;
      const cleanEnd=match.index+match[0].length;
      const sourceStart=offsets[relative]??0;
      const sourceEnd=(offsets[cleanEnd-1]??sourceStart)+1;
      const marker=match[0].trim();
      const semantics=kind==='setup'?classifySetup(clean.slice(cleanEnd)):
        kind==='object_description_candidate'?{
          subjectCandidate:match[1]?.trim()||null,conditionText:match[2]?.trim()||null,
          interpretations:['new_object','type_ascription','property_assertion']
        }:kind==='witness_construction'?{
          interpretations:['introduce_object','construct_witness']
        }:{};
      matches.push({kind:semantics.kind||kind,marker,query:queryGroup?match[queryGroup]?.trim()||null:null,
        sourceRange:{start:absoluteStart+sourceStart,end:absoluteStart+sourceEnd},priority,...semantics});
    }
  };
  add('theorem_statement',/(?:^|\s)(定理|引理|命题|推论)(?=\s|[,，：:])/gu,{priority:5});
  add('proof_start',/(?:^|\s)(证明)(?=\s|[,，：:])/gu,{priority:5});
  add('contradiction',/(反设|反证法|反证|矛盾地假设)/gu,{priority:10});
  add('goal_reduction',/(只需证明|只要证明|归结为证明|化归为证明|等价于|充分性|必要性)/gu,{priority:9});
  add('case_split',/(分类讨论|分情况讨论|分别讨论|分两种情况)/gu,{priority:9});
  add('without_loss',/(不妨设|不失一般性地|不妨)/gu,{priority:8});
  add('theorem_reference',/(?:根据|由|应用|利用)\s*([^，。；;！？!?]{1,48}?(?:定理|引理|命题|推论|子基引理|性质))/gu,{queryGroup:1,priority:8});
  add('definition_reference',/(?:由|根据)\s*([^，。；;！？!?]{0,24}定义)(?:可知|得到|有|可得)?/gu,{queryGroup:1,priority:8});
  add('finite_intersection_property',/(有限交性质|有限交性)/gu,{priority:8});
  add('choice_principle',/(选择公理|选择公理的使用|依赖选择公理)/gu,{priority:8});
  add('existence_claim',/(存在至少一个|至少存在一个|存在某个|存在一个|存在一|有一个|有某个)/gu,{priority:7});
  add('witness_construction',/(?:可取|取一个|取一组|(?<!的)选取|选出)(?=\s*(?:\$|\\\(|[A-Za-z]|一|某|其中))/gu,{priority:7});
  add('witness_construction',/构造(?:出|一个|一组)?/gu,{priority:7});
  add('arbitrary_case',/(任取|任意给定|对任意|对于任意|对每个|对所有|任意)/gu,{priority:6});
  add('assume_proposition',/(假设|假定)/gu,{priority:5});
  add('setup',/(?:^|\s)(设)(?=\s|[A-Za-z_$\\{])/gu,{priority:5});
  // An unmarked clause after a comma can still describe a newly introduced
  // object, but without discourse context it may also describe an existing one.
  add('object_description_candidate',/(?:^|[,，]\s*)((?:\$[^$\n]+\$|\\\([^\n]*?\\\)|[A-Za-z][A-Za-z0-9_']*))\s*(?:是|为)\s*([^，,。；;！？!?]{1,48}(?:一族|一组|一类|指标集|空间|集合|子集|开覆盖|子基|函数|映射|关系|群|环|域|模|向量空间|拓扑|滤子|网|点|元素))/gu,{priority:4});
  // Match verbal constructions such as “取定 x” and “令 x=…”, but not
  // nominal phrases such as “x 的选取”. A bare 取 is too ambiguous.
  add('introduce_object',/(固定|取定|取一个|取一点|取出|选取|令)(?=\s|[，,:：]|[A-Za-z_$])/gu,{priority:4});
  add('define_object',/(记为|记\s|记作|定义为|令\s)/gu,{priority:6});
  add('inference',/(可知|由此|因此|于是|故|所以|从而|可得|得到|推出|不难看出)/gu,{priority:3});
  add('proof_closure',/(证毕|得证|命题得证|证明完毕)/gu,{priority:7});
  matches.sort((a,b)=>a.sourceRange.start-b.sourceRange.start||b.priority-a.priority);
  const retained=[];
  for(const candidate of matches){
    const overlap=retained.find(item=>candidate.sourceRange.start<item.sourceRange.end&&item.sourceRange.start<candidate.sourceRange.end);
    if(overlap){if(candidate.priority>overlap.priority){retained.splice(retained.indexOf(overlap),1,candidate);}continue;}
    retained.push(candidate);
  }
  return retained.map(({priority,...act})=>act);
}

function formulasFor(source,start,end,displayMath=false){
  const slice=source.slice(start,end),formulas=[];
  if(displayMath){
    const latex=slice;let leanCandidate=null,status='presentation_only',diagnostic='Formula rendering is not a type or Lean elaboration check.';
    try{
      leanCandidate=compileFormula(latex).lean;
      status='expression_candidate';
      diagnostic='The formula parser produced a Lean expression candidate; names and types are unresolved.';
    }catch(error){
      try{parseLatexPresentation(latex);diagnostic='The formula is renderable, but outside the current expression candidate grammar.';}
      catch(renderError){status='unsupported';diagnostic=`Formula candidate unavailable: ${renderError.message}`;}
    }
    formulas.push({latex,leanCandidate,status,diagnostic,sourceRange:{start,end,contentStart:start,contentEnd:end}});
    return formulas;
  }
  for(const match of slice.matchAll(formulaPattern)){
    const delimiter=match[1]!==undefined?'$$':match[2]!==undefined?'$':match[3]!==undefined?'\\(': '\\[';
    const latex=match[1]??match[2]??match[3]??match[4]??'';
    const open=delimiter,close=delimiter==='$$'?'$$':delimiter==='\\('? '\\)':delimiter==='\\['?'\\]':'$';
    let leanCandidate=null,status='presentation_only',diagnostic='Formula rendering is not a type or Lean elaboration check.';
    try{
      leanCandidate=compileFormula(latex).lean;
      status='expression_candidate';
      diagnostic='The formula parser produced a Lean expression candidate; names and types are unresolved.';
    }catch(error){
      try{parseLatexPresentation(latex);diagnostic='The formula is renderable, but outside the current expression candidate grammar.';}
      catch(renderError){status='unsupported';diagnostic=`Formula candidate unavailable: ${renderError.message}`;}
    }
    const contentStart=start+match.index+open.length;
    formulas.push({latex,leanCandidate,status,diagnostic,
      sourceRange:{start:start+match.index,end:start+match.index+match[0].length,
        contentStart,contentEnd:contentStart+latex.length}});
  }
  return formulas;
}

function makeNode(source,start,end,kind='prose'){
  const range=trimRange(source,start,end),text=source.slice(range.start,range.end);
  const acts=actsFor(text,range.start),formulas=formulasFor(source,range.start,range.end,kind==='display-math');
  const obligations=[];
  for(const act of acts)for(const obligation of obligationsByRole[act.kind]||[])
    if(!obligations.includes(obligation))obligations.push(obligation);
  for(const formula of formulas){
    const obligation=formula.status==='expression_candidate'?'为公式候选恢复标识符的数学对象、类型与上下文':
      formula.status!=='presentation_only'?formula.diagnostic:null;
    if(obligation&&!obligations.includes(obligation))obligations.push(obligation);
  }
  const label=kind==='heading'?'文档标题':acts.length?acts.map(act=>roleLabels[act.kind]||act.kind).join(' · '):
    (formulas.length?'含公式的数学陈述':'普通数学叙述');
  return {kind,label,text,sourceRange:range,acts,formulas,obligations,
    formalizationStatus:'not_generated',verificationStatus:'not_checked'};
}

/**
 * Build a lossless, source-ranged discourse candidate graph from ordinary
 * Markdown/Chinese/LaTeX. Cues are heuristic evidence only: this function does
 * not resolve mathematical names, invent missing arguments, or generate proof
 * code. All candidate formulas remain untyped until checked in Lean.
 */
export function analyzeMathDocument(source){
  const document=parseMathDocument(source),nodes=[];
  for(const block of document.blocks){
    if(block.kind==='heading'){
      nodes.push(makeNode(source,block.contentStart,block.contentStart+block.text.length,'heading'));
    }else if(block.kind==='paragraph'){
      for(const range of sentenceRanges(source,block.start,block.end))nodes.push(makeNode(source,range.start,range.end));
    }else if(block.kind==='display-math'){
      if(block.text.trim())nodes.push(makeNode(source,block.contentStart,block.contentStart+block.text.length,'display-math'));
    }else if(block.kind==='code'){
      // Code may contain a meaningful mathematical premise or a prior Lean
      // fragment. Preserve the entire fenced span as opaque source evidence.
      const range={start:block.start,end:block.end};
      nodes.push({kind:'code',label:'代码或原始记号（语义待确认）',text:source.slice(range.start,range.end),sourceRange:range,
        acts:[],formulas:[],obligations:['确认这段代码或原始记号在证明中的数学作用'],
        formalizationStatus:'not_generated',verificationStatus:'not_checked'});
    }else if(block.kind==='list'||block.kind==='ordered-list'){
      for(const item of block.items)for(const range of sentenceRanges(source,item.start,item.end))nodes.push(makeNode(source,range.start,range.end,'list-item'));
    }
  }
  return {format:'leanduet.math-discourse-candidates',version:1,source,
    nodes,summary:{nodes:nodes.length,formulaCount:nodes.reduce((n,node)=>n+node.formulas.length,0),
      cueCount:nodes.reduce((n,node)=>n+node.acts.length,0),unresolvedObligations:nodes.reduce((n,node)=>n+node.obligations.length,0),
      formalized:0,leanChecked:0}};
}


// One compositional clause grammar, independent of the theorem used.
// Predicate lexical realizations name concepts, not inference rules.
// Formula-only clauses require no predicate lexicon entry.
const predicateLexicon=[
 {language:'zh',labels:['紧集'],declaration:'IsCompact'},
 {language:'zh',labels:['开集'],declaration:'IsOpen'},
 {language:'zh',labels:['闭集'],declaration:'IsClosed'},
 {language:'zh',labels:['连续映射','连续函数','连续的'],declaration:'Continuous'},
 {language:'en',labels:['compact','a compact set'],declaration:'IsCompact'},
 {language:'en',labels:['open','an open set'],declaration:'IsOpen'},
 {language:'en',labels:['closed','a closed set'],declaration:'IsClosed'},
 {language:'en',labels:['continuous','a continuous map'],declaration:'Continuous'}
];
function clauseCandidate(formula,tail,language,syntax){
 const math=compileFormula(formula,{qualifiedNames:true,syntax}).lean;
 const text=tail.trim();
 if(!text)return {lean:math,kind:'formula'};
 const copula=language==='zh'?/^(?:是|为)\s*(.+)$/u:/^is\s+(.+)$/iu;
 const label=copula.exec(text)?.[1]?.trim().toLowerCase();
 const entries=predicateLexicon.filter(e=>e.language===language&&e.labels.includes(label));
 if(entries.length!==1)throw Error('Unsupported or ambiguous predicate wording: '+text);
 return {lean:entries[0].declaration+' ('+math+')',kind:'predicate',concept:entries[0].declaration};
}
/**
 * Parse a restricted complete inference, not a keyword classifier. Every
 * word outside formulas must be accounted for. Unknown modifiers, negation,
 * extra conclusions and unmatched delimiters are rejected, not dropped.
 * Native Lean resolves referents by proposition type in the live scope.
 */
export function parseDiscourseInference(source,{previous=null,syntax='math'}={}){
 if(typeof source!=='string'||source.length>3000)throw Error('Expected a bounded mathematical inference.');
 const tokens=new RegExp(formulaPattern.source+'|(上述结论|前一结论|the preceding conclusion)','giu');
 const matches=[...source.matchAll(tokens)];
 if(matches.length<2||matches.length>4)throw Error('Use one to three premises and one conclusion, with explicit mathematical formulas.');
 const prefix=source.slice(0,matches[0].index).trim();
 const language=/^(由|由于|因为)$/u.test(prefix)?'zh':/^since$/iu.test(prefix)?'en':null;
 if(!language)throw Error('Unsupported inference introduction.');
 const connector=language==='zh'?/^(.*?)\s*(?:[,，]\s*)?(?:并且|且|和)\s*$/u:/^(.*?)\s+(?:and)\s*$/iu;
 const conclude=language==='zh'?/^(.*?)\s*[,，]\s*(?:可知|可得|得到|得|则|因此|故|从而)\s*$/u:/^(.*?)\s*,\s*(?:therefore|we obtain|it follows that)\s*$/iu;
 const clauses=[];let boundary=-1;
 for(let i=0;i<matches.length;i++){
  const m=matches[i],end=m.index+m[0].length,next=matches[i+1];
  const body=m[1]??m[2]??m[3]??m[4];
  let tail=source.slice(end,next?.index??source.length);
  if(next){
   const b=conclude.exec(tail);
   if(b){if(boundary!==-1)throw Error('Multiple conclusions.');boundary=i+1;tail=b[1];}
   else{
    const c=connector.exec(tail);
    if(!c||boundary!==-1)throw Error('Unsupported discourse connector: '+tail);
    tail=c[1];
   }
  }else tail=tail.trimEnd().replace(/[。.]\s*$/u,'');
  let clause;
  if(m[5]!==undefined){
   if(!previous||i===matches.length-1||tail.trim())throw Error('Unresolved or misplaced preceding conclusion.');
   clause={lean:previous.lean,kind:'previous-conclusion',antecedent:previous.sourceRange};
  }else clause=clauseCandidate(body,tail,language,syntax);
  clauses.push({...clause,sourceRange:{start:m.index,end:end+tail.length},source:source.slice(m.index,end+tail.length)});
 }
 if(boundary!==matches.length-1)throw Error('Expected one explicit concluding clause.');
 return {schema:1,format:'leanduet.discourse-inference',source,language,
  premises:clauses.slice(0,boundary),conclusion:clauses[boundary],status:'requires-native-check'};
}


/** Ordered straight-line discourse. A reference is a dependency on an earlier
 * conclusion, not permission to introduce a fresh local assumption.
 * Native checking must establish that earlier conclusion before reuse. */
export function parseDiscoursePassage(source,{syntax='math'}={}){
 if(typeof source!=='string'||source.length>6000)throw Error('Expected a bounded mathematical passage.');
 const ranges=sentenceRanges(source,0,source.length);
 if(!ranges.length||ranges.length>3)throw Error('Use one to three consecutive inference sentences.');
 const steps=[];
 for(const range of ranges){
  const previous=steps.at(-1)?.conclusion??null;
  const text=source.slice(range.start,range.end);
  const witness=/^以\s*\$([A-Za-z_][A-Za-z0-9_']*)\$\s*为见证\s*[,，]\s*/u.exec(text);
  const offset=witness?.[0].length??0;
  const frame=parseDiscourseInference(text.slice(offset),{previous,syntax});
  if(witness){frame.rule='Exists.intro';frame.objects=[witness[1]];}
  if(steps.length&&frame.premises.filter(p=>p.kind==='previous-conclusion').length!==1)
   throw Error('Each subsequent step must explicitly reference the preceding conclusion exactly once.');
  const global=c=>({...c,sourceRange:{start:c.sourceRange.start+range.start+offset,end:c.sourceRange.end+range.start+offset}});
  steps.push({...frame,premises:frame.premises.map(global),conclusion:global(frame.conclusion),sourceRange:range});
 }
 return {schema:1,format:'leanduet.discourse-passage',source,steps,status:'requires-native-check'};
}


// Surface realization only: indexing notation identifies the native
// GetElem operation, never its mathematical validity predicate.
// The native telescope, result type and typeclass instance determine that.
export function parseObjectConstructionRequest(source){
 if(typeof source!=='string'||source.length>3000)throw Error('Expected a bounded object construction request.');
 const natural=/^取\s*\$\s*([A-Za-z_][A-Za-z0-9_']*)\s*\[\s*([A-Za-z_][A-Za-z0-9_']*)\s*\]\s*\$\s*[：:]\s*\$([^$\r\n]+)\$\s*。?$/u.exec(source.trim());
 if(natural)return {rule:'GetElem.getElem',expected:natural[3].trim(),objects:[natural[1],natural[2]],proofs:[]};
 const fields=source.split('|').map(s=>s.trim());
 if(fields.length<3||fields.length>4||!fields[0]||!fields[1])throw Error('Expected declaration | type | objects | optional proofs, or 取 $xs[i]$：$Nat$。');
 const list=s=>s?s.split(/[,\s]+/u).filter(Boolean):[];
 return {rule:fields[0],expected:fields[1],objects:list(fields[2]),proofs:list(fields[3])};
}


/** A single scoped existential introduction followed by the existing
 * straight-line proof grammar. The witness is not a new global fact. */
export function parseWitnessDiscourse(source){
 if(typeof source!=='string'||source.length>6000)throw Error('Expected a bounded witness passage.');
 const intro=/^由\s*([A-Za-z_][A-Za-z0-9_']*)\s*[,，]\s*取\s*\$([A-Za-z_][A-Za-z0-9_']*)\$\s*[,，]\s*使\s*\$([^$\r\n]+)\$\s*[,，]\s*记证据为\s*([A-Za-z_][A-Za-z0-9_']*)\s*。/u.exec(source.trim());
 if(!intro)throw Error('Expected 由 h，取 $x$，使 $P$，记证据为 hx。 followed by inference sentences.');
 if(new Set([intro[1],intro[2],intro[4]]).size!==3)throw Error('Distinct local names required.');
 const text=source.trim();
 const passage=parseDiscoursePassage(text.slice(intro[0].length));
 return {source:intro[1],witness:intro[2],propertyName:intro[4],property:compileFormula(intro[3],{qualifiedNames:true}).lean,
  steps:passage.steps.map(s=>({...(s.rule?{rule:s.rule,objects:s.objects}:{}),conclusion:s.conclusion.lean,premises:s.premises.map(p=>p.kind==='previous-conclusion'?{kind:p.kind}:{kind:'formula',text:p.lean})}))};
}


/** Controlled introductions are checked against the actual goal telescope. */
export function parseIntroDiscourse(source){
 if(typeof source!=='string'||source.length>6000)throw Error('Expected a bounded introduction passage.');
 let rest=source.trim();const introductions=[];
 const pattern=/^(任取|假设)\s*\$([A-Za-z_][A-Za-z0-9_']*)\$\s*[：:]\s*\$([^$\r\n]+)\$\s*。/u;
 while(true){
  const m=pattern.exec(rest);if(!m)break;
  if(introductions.length>=3)throw Error('At most three introductions.');
  introductions.push({kind:m[1]==='任取'?'arbitrary':'assume',name:m[2],type:compileFormula(m[3],{qualifiedNames:true}).lean});
  rest=rest.slice(m[0].length).trimStart();
 }
 if(!introductions.length)throw Error('Expected 任取 $x$：$A$。 or 假设 $h$：$P$。');
 const passage=parseDiscoursePassage(rest);
 return {introductions,steps:passage.steps.map(s=>({...(s.rule?{rule:s.rule,objects:s.objects}:{}),conclusion:s.conclusion.lean,premises:s.premises.map(p=>p.kind==='previous-conclusion'?{kind:p.kind}:{kind:'formula',text:p.lean})}))};
}
