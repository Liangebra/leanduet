import {compileFormula} from './math-formula.mjs';
import {parseLatexPresentation,parseMathDocument} from './math-document.mjs';

const formulaPattern=/\$\$([\s\S]+?)\$\$|\$([^\n$]+?)\$|\\\(([\s\S]+?)\\\)|\\\[([\s\S]+?)\\\]/gu;
const roleLabels={
  heading:'文档标题',
  theorem_statement:'定理陈述',proof_start:'证明开始',
  introduce_object:'引入对象',assume_proposition:'引入假设',define_object:'定义或记号',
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
      matches.push({kind,marker,query:queryGroup?match[queryGroup]?.trim()||null:null,
        sourceRange:{start:absoluteStart+sourceStart,end:absoluteStart+sourceEnd},priority});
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
  add('arbitrary_case',/(任取|任意给定|对任意|对于任意|对每个|对所有|任意)/gu,{priority:6});
  add('assume_proposition',/(假设|设|假定)/gu,{priority:5});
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
      nodes.push(makeNode(source,block.contentStart,block.contentStart+block.text.length,'display-math'));
    }else if(block.kind==='list'||block.kind==='ordered-list'){
      for(const item of block.items)for(const range of sentenceRanges(source,item.start,item.end))nodes.push(makeNode(source,range.start,range.end,'list-item'));
    }
  }
  return {format:'leanduet.math-discourse-candidates',version:1,source,
    nodes,summary:{nodes:nodes.length,formulaCount:nodes.reduce((n,node)=>n+node.formulas.length,0),
      cueCount:nodes.reduce((n,node)=>n+node.acts.length,0),unresolvedObligations:nodes.reduce((n,node)=>n+node.obligations.length,0),
      formalized:0,leanChecked:0}};
}
