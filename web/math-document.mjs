import {parseFormula} from './math-formula.mjs';

const latexSymbols={
  alpha:['mi','α'],beta:['mi','β'],gamma:['mi','γ'],delta:['mi','δ'],epsilon:['mi','ε'],varepsilon:['mi','ϵ'],theta:['mi','θ'],lambda:['mi','λ'],mu:['mi','μ'],pi:['mi','π'],rho:['mi','ρ'],sigma:['mi','σ'],phi:['mi','φ'],psi:['mi','ψ'],omega:['mi','ω'],Gamma:['mi','Γ'],Delta:['mi','Δ'],Theta:['mi','Θ'],Lambda:['mi','Λ'],Pi:['mi','Π'],Sigma:['mi','Σ'],Phi:['mi','Φ'],Omega:['mi','Ω'],
  in:['mo','∈'],notin:['mo','∉'],subset:['mo','⊂'],subseteq:['mo','⊆'],supseteq:['mo','⊇'],cup:['mo','∪'],cap:['mo','∩'],setminus:['mo','∖'],times:['mo','×'],cdot:['mo','⋅'],to:['mo','→'],rightarrow:['mo','→'],leftarrow:['mo','←'],leftrightarrow:['mo','↔'],Rightarrow:['mo','⇒'],iff:['mo','⇔'],land:['mo','∧'],lor:['mo','∨'],neg:['mo','¬'],le:['mo','≤'],leq:['mo','≤'],ge:['mo','≥'],geq:['mo','≥'],neq:['mo','≠'],ne:['mo','≠'],infty:['mi','∞'],emptyset:['mi','∅'],varnothing:['mi','∅'],forall:['mo','∀'],exists:['mo','∃'],partial:['mi','∂'],nabla:['mi','∇'],sum:['mo','∑'],prod:['mo','∏'],int:['mo','∫'],lim:['mo','lim'],max:['mo','max'],min:['mo','min'],sup:['mo','sup'],inf:['mo','inf'],ldots:['mo','…'],cdots:['mo','⋯'],
};

// A presentation-only LaTeX reader. It creates a small MathML syntax tree for
// common textbook notation; it never feeds Lean or claims to understand the
// mathematical meaning. Unsupported commands leave their exact source visible.
export function parseLatexPresentation(source){
  if(typeof source!=='string'||source.length>12000)throw Error('Formula exceeds 12,000 characters.');
  const tokens=[];for(let i=0;i<source.length;){const c=source[i];
    if(/\s/.test(c)){let j=i+1;while(j<source.length&&/\s/.test(source[j]))j++;tokens.push({kind:'whitespace',value:source.slice(i,j)});i=j;continue;}
    if(c==='\\'){const m=/^\\([A-Za-z]+|.)/u.exec(source.slice(i));if(!m)throw Error('Incomplete LaTeX command.');tokens.push({kind:'command',value:m[1]});i+=m[0].length;continue;}
    if('{}_^'.includes(c)){tokens.push({kind:c,value:c});i++;continue;}
    if('(['.includes(c)){tokens.push({kind:'open',value:c});i++;continue;}
    if(')]'.includes(c)){tokens.push({kind:'close',value:c});i++;continue;}
    if('+-=<>|,:;!'.includes(c)){tokens.push({kind:'mo',value:c});i++;continue;}
    if(/[0-9]/.test(c)){let j=i+1;while(j<source.length&&/[0-9.]/.test(source[j]))j++;tokens.push({kind:'mn',value:source.slice(i,j)});i=j;continue;}
    if(/[\p{L}]/u.test(c)){let j=i+1;while(j<source.length&&/[\p{L}\p{N}']/u.test(source[j]))j++;tokens.push({kind:'mi',value:source.slice(i,j)});i=j;continue;}
    if('∈∉⊂⊆⊇∪∩∖×⋅→←↔⇒⇔∧∨¬≤≥≠'.includes(c)){tokens.push({kind:'mo',value:c});i++;continue;}
    if('∞∅∂∇∑∏∫∀∃…⋯ℝℕℤℚ'.includes(c)){tokens.push({kind:'mi',value:c});i++;continue;}
    throw Error('Unsupported character in formula: '+c);
  }
  let at=0;
  const token=(tag,text,attrs={})=>({kind:'token',tag,text,attrs});
  function skipSpace(){while(tokens[at]?.kind==='whitespace')at++;}
  function group(){skipSpace();if(tokens[at]?.kind!=='{')throw Error('Expected a braced LaTeX argument.');at++;const body=sequence('}');if(tokens[at]?.kind!=='}')throw Error('Unclosed LaTeX group.');at++;return body;}
  function argument(){skipSpace();return tokens[at]?.kind==='{'?group():atom();}
  function atom(){const t=tokens[at++];if(!t)throw Error('Expected a formula element.');
    if(t.kind==='mi'||t.kind==='mn'||t.kind==='mo')return token(t.kind,t.value);
    if(t.kind==='open'){const close=t.value==='('?')':']',body=sequence(close);if(tokens[at]?.kind!=='close'||tokens[at].value!==close)throw Error('Unclosed formula delimiter.');at++;return {kind:'fenced',open:t.value,close,body};}
    if(t.kind==='command'){
      if(t.value==='{'||t.value==='}'||t.value==='_'||t.value==='%'||t.value==='$')return token('mo',t.value);
      if(['left','right'].includes(t.value))return token('mspace','');
      if(t.value===',')return {kind:'space',width:'0.2em'};
      if(t.value===';')return {kind:'space',width:'0.28em'};
      if(t.value==='quad')return {kind:'space',width:'1em'};
      if(t.value==='qquad')return {kind:'space',width:'2em'};
      if(t.value==='frac')return {kind:'fraction',numerator:argument(),denominator:argument()};
      if(t.value==='sqrt')return {kind:'root',body:argument()};
      if(t.value==='text')return token('mtext',readTextGroup());
      if(t.value==='operatorname')return token('mi',readTextGroup(),{mathvariant:'normal'});
      if(['mathcal','mathbb','mathrm','mathbf','mathsf','mathit'].includes(t.value)){
        const variant=({mathcal:'script',mathbb:'double-struck',mathrm:'normal',mathbf:'bold',mathsf:'sans-serif',mathit:'italic'})[t.value];
        return {kind:'styled',variant,body:argument()};
      }
      if(['overline','bar'].includes(t.value))return {kind:'over',body:argument()};
      if(t.value==='\\')return token('mspace','');
      const found=latexSymbols[t.value];if(found)return token(found[0],found[1],['sum','prod','int','lim','max','min','sup','inf'].includes(t.value)?{largeop:'true',movablelimits:'true'}:{});
      throw Error('Unsupported LaTeX command \\'+t.value+'.');
    }
    if(t.kind==='{'){const body=sequence('}');if(tokens[at]?.kind!=='}')throw Error('Unclosed LaTeX group.');at++;return body;}
    throw Error('Unexpected '+t.kind+' in formula.');
  }
  function readTextGroup(){skipSpace();const t=tokens[at++];if(t?.kind!=='{')throw Error('Expected a braced text argument.');let depth=1,out='';while(at<tokens.length&&depth){const x=tokens[at++];if(x.kind==='{'){depth++;out+='{';}else if(x.kind==='}'){depth--;if(depth)out+='}';}else if(x.kind==='command')out+='\\'+x.value;else out+=x.value;}if(depth)throw Error('Unclosed text argument.');return out;}
  function sequence(stopAtClose){const items=[];while(at<tokens.length&&(!stopAtClose||!(tokens[at].kind===stopAtClose||tokens[at].kind==='close'&&tokens[at].value===stopAtClose))){
      if(tokens[at].kind==='whitespace'){at++;continue;}
      if(tokens[at].kind==='^'||tokens[at].kind==='_')throw Error('A script has no base expression.');
      let base=atom(),sub=null,sup=null;
      while(tokens[at]?.kind==='_'||tokens[at]?.kind==='^'){const script=tokens[at++].kind,value=argument();if(script==='_'?sub!==null:sup!==null)throw Error('Duplicate formula script.');if(script==='_')sub=value;else sup=value;}
      if(sub&&sup)base={kind:'scripts',base,sub,sup};else if(sub)base={kind:'subscript',base,sub};else if(sup)base={kind:'superscript',base,sup};
      items.push(base);
    }
    if(stopAtClose&&at>=tokens.length)throw Error('Unclosed LaTeX or formula group.');
    return items.length===1?items[0]:{kind:'row',children:items};
  }
  const result=sequence(false);if(at!==tokens.length)throw Error('Unexpected closing brace.');return result;
}

// A deliberately small, lossless Markdown document model for mathematical
// writing. Parsing only identifies presentation blocks; unknown prose and TeX
// remain intact and safe to display as text.
export function parseMathDocument(source){
  if(typeof source!=='string'||source.length>262144)throw Error('Math document exceeds 256 KiB.');
  const lines=[];let offset=0;
  for(const text of source.split('\n')){lines.push({text,start:offset,end:offset+text.length});offset+=text.length+1;}
  const blocks=[];let i=0;
  while(i<lines.length){
    const line=lines[i],trim=line.text.trim();
    if(!trim){i++;continue;}
    const heading=/^(#{1,6})\s+(.+?)\s*#*\s*$/.exec(trim);
    if(heading){blocks.push({kind:'heading',level:heading[1].length,text:heading[2],start:line.start,contentStart:line.start+line.text.indexOf(heading[2]),end:line.end});i++;continue;}
    const fence=/^```([^`]*)$/.exec(trim);
    if(fence){const start=line.start,body=[];i++;while(i<lines.length&&!/^\s*```\s*$/.test(lines[i].text)){body.push(lines[i].text);i++;}const end=i<lines.length?lines[i].end:(lines.at(-1)?.end??start);if(i<lines.length)i++;blocks.push({kind:'code',language:fence[1].trim(),text:body.join('\n'),start,end});continue;}
    if(trim==='$'||trim==='\\['){
      const close=trim==='$'?'$':'\\]',start=line.start,contentStart=line.end+1;
      let closing=i+1;while(closing<lines.length&&lines[closing].text.trim()!==close)closing++;
      if(closing<lines.length){
        const end=lines[closing].end,body=lines.slice(i+1,closing).map(item=>item.text).join('\n');
        const contentEnd=contentStart+body.length;
        blocks.push({kind:'display-math',text:body,start,end,contentStart,contentEnd,
          open:source.slice(start,contentStart),close:source.slice(contentEnd,end)});
        i=closing+1;continue;
      }
      // Preserve an unclosed delimiter as ordinary source, not a dropped block.
    }
    if(/^(?:---+|\*\*\*+|___+)$/.test(trim)){blocks.push({kind:'rule',start:line.start,end:line.end});i++;continue;}
    if(/^\s*(?:[-*+]\s+|\d+[.)]\s+)/.test(line.text)){const ordered=/^\s*\d+[.)]\s+/.test(line.text),items=[];const start=line.start;while(i<lines.length&&/^\s*(?:[-*+]\s+|\d+[.)]\s+)/.test(lines[i].text)){const m=/^\s*(?:[-*+]\s+|\d+[.)]\s+)(.*)$/.exec(lines[i].text);items.push({text:m[1],start:lines[i].start+lines[i].text.indexOf(m[1]),end:lines[i].end});i++;}blocks.push({kind:ordered?'ordered-list':'list',items,start,end:lines[i-1].end});continue;}
    const start=i++;while(i<lines.length&&lines[i].text.trim()&&!/^\s*(?:#{1,6}\s|```|[-*+]\s+|\d+[.)]\s+)/.test(lines[i].text)&&!['$','\\['].includes(lines[i].text.trim())){i++;}
    // Every nonempty line that is not a recognized block belongs to prose.
    const picked=lines.slice(start,i);blocks.push({kind:'paragraph',text:picked.map(x=>x.text).join('\n'),start:picked[0].start,end:picked.at(-1).end});
  }
  return {format:'leanduet.math-document',version:1,source,blocks};
}

function presentationElement(ast){
  const ns='http://www.w3.org/1998/Math/MathML';
  const node=(tag,...children)=>{const el=document.createElementNS(ns,tag);for(const child of children)if(child)el.append(child);return el;};
  const token=(tag,text,attrs={})=>{const el=node(tag);el.textContent=text;for(const [name,value] of Object.entries(attrs))el.setAttribute(name,value);return el;};
  switch(ast.kind){
    case 'token':return token(ast.tag,ast.text,ast.attrs);
    case 'row':return node('mrow',...ast.children.map(presentationElement));
    case 'fenced':return node('mrow',token('mo',ast.open),presentationElement(ast.body),token('mo',ast.close));
    case 'fraction':return node('mfrac',presentationElement(ast.numerator),presentationElement(ast.denominator));
    case 'root':return node('msqrt',presentationElement(ast.body));
    case 'subscript':return node('msub',presentationElement(ast.base),presentationElement(ast.sub));
    case 'superscript':return node('msup',presentationElement(ast.base),presentationElement(ast.sup));
    case 'scripts':return node('msubsup',presentationElement(ast.base),presentationElement(ast.sub),presentationElement(ast.sup));
    case 'styled':{const el=presentationElement(ast.body);if(el.tagName.toLowerCase()==='mi')el.setAttribute('mathvariant',ast.variant);else el.setAttribute('mathvariant',ast.variant);return el;}
    case 'over':return node('mover',presentationElement(ast.body),token('mo','¯'));
    case 'space':{const el=node('mspace');el.setAttribute('width',ast.width);return el;}
    default:throw Error('Unsupported presentation node.');
  }
}

function mathElement(ast){
  const ns='http://www.w3.org/1998/Math/MathML';
  const node=(tag,...children)=>{const el=document.createElementNS(ns,tag);for(const child of children)if(child)el.append(child);return el;};
  const token=(tag,text)=>{const el=node(tag);el.textContent=text;return el;};
  switch(ast.kind){
    case 'id':return token('mi',ast.value);
    case 'number':return token('mn',ast.value);
    case 'unary':return node('mrow',token('mo',ast.op),mathElement(ast.body));
    case 'binary':return node('mrow',mathElement(ast.left),token('mo',ast.op),mathElement(ast.right));
    case 'call':return node('mrow',mathElement(ast.fn),token('mo','('),node('mrow',...ast.args.flatMap((arg,index)=>index?[token('mo',','),mathElement(arg)]:[mathElement(arg)])),token('mo',')'));
    case 'binder':return node('mrow',token('mo',ast.op),token('mi',ast.name),...(ast.domain?[token('mo',':'),mathElement(ast.domain)]:[]),token('mo',','),mathElement(ast.body));
    case 'bounded':return node('mrow',token('mo',ast.op),token('mi',ast.name),token('mo',','),mathElement(ast.body));
    default:throw Error('Unsupported MathML node.');
  }
}

function renderFormula(parent,source,range,onSelect,display=false){
  const host=document.createElement(display?'div':'span');host.className=display?'documentDisplayMath':'documentInlineMath';host.dataset.formula='true';host.title='Select to edit this LaTeX source';host.setAttribute('role','button');host.setAttribute('tabindex','0');
  try{let body;try{body=presentationElement(parseLatexPresentation(source));}catch{body=mathElement(parseFormula(source));}const math=document.createElementNS('http://www.w3.org/1998/Math/MathML','math');math.setAttribute('aria-label',source);math.append(body);host.append(math);}catch{const code=document.createElement('code');code.className='mathSourceFallback';code.textContent=source;code.title='LaTeX is preserved; this formula is outside the built-in renderer.';host.append(code);}
  const select=()=>onSelect?.({...range,source});host.addEventListener('click',select);host.addEventListener('keydown',event=>{if(event.key==='Enter'||event.key===' '){event.preventDefault();select();}});parent.append(host);
}

function renderInline(parent,text,sourceOffset,onSelect){
  const pattern=/\$\$([\s\S]+?)\$\$|\\\[([\s\S]+?)\\\]|\\\(([\s\S]+?)\\\)|\$([^$\n]+?)\$|`([^`]+)`|\*\*([^*]+)\*\*|\*([^*]+)\*/g;
  let cursor=0,match;
  while((match=pattern.exec(text))){if(match.index>cursor)parent.append(document.createTextNode(text.slice(cursor,match.index)));const raw=match[0],group=match.findIndex((x,index)=>index>0&&x!==undefined),content=match[group];
    if(group>=1&&group<=4){const before=group===4?'$':raw.slice(0,2),range={start:sourceOffset+match.index,end:sourceOffset+match.index+raw.length,contentStart:sourceOffset+match.index+before.length,contentEnd:sourceOffset+match.index+before.length+content.length,open:before,close:raw.slice(before.length+content.length)};renderFormula(parent,content,range,onSelect);}
    else if(group===5){const code=document.createElement('code');code.textContent=content;parent.append(code);}
    else{const strong=group===6,em=document.createElement(strong?'strong':'em');em.textContent=content;parent.append(em);}
    cursor=match.index+raw.length;
  }
  if(cursor<text.length)parent.append(document.createTextNode(text.slice(cursor)));
}

export function renderMathDocument(target,documentModel,onSelect){
  const parsed=typeof documentModel==='string'?parseMathDocument(documentModel):documentModel;target.replaceChildren();
  for(const block of parsed.blocks){let element;
    if(block.kind==='heading'){element=document.createElement('h'+block.level);renderInline(element,block.text,block.contentStart,onSelect);}
    else if(block.kind==='paragraph'){element=document.createElement('p');renderInline(element,block.text,block.start,onSelect);}
    else if(block.kind==='display-math'){element=document.createElement('div');renderFormula(element,block.text,{start:block.start,end:block.end,contentStart:block.contentStart,contentEnd:block.contentStart+block.text.length,open:block.open,close:block.close},onSelect,true);}
    else if(block.kind==='code'){element=document.createElement('pre');const code=document.createElement('code');code.textContent=block.text;element.append(code);}
    else if(block.kind==='rule')element=document.createElement('hr');
    else{element=document.createElement(block.kind==='ordered-list'?'ol':'ul');for(const item of block.items){const li=document.createElement('li');renderInline(li,item.text,item.start,onSelect);element.append(li);}}
    if(element)target.append(element);
  }
  if(!parsed.blocks.length){const empty=document.createElement('p');empty.className='documentEmpty';empty.textContent='Your mathematical document will appear here.';target.append(empty);}
  return parsed;
}

export const STARTER_DOCUMENT=`# Composition of implications\n\n**Theorem.** Let $P$, $Q$, and $R$ be propositions, with $hPQ$ of type $P \\to Q$ and $hQR$ of type $Q \\to R$. Then $P \\to R$.\n\n**Proof.** Take an arbitrary $p$ of type $P$. Set $q = hPQ(p)$. Then $hQR(q)$ is a proof of $R$, as required.\n`;
:raw.slice(0,2),range={start:sourceOffset+match.index,end:sourceOffset+match.index+raw.length,contentStart:sourceOffset+match.index+before.length,contentEnd:sourceOffset+match.index+before.length+content.length,open:before,close:raw.slice(before.length+content.length)};renderFormula(parent,content,range,onSelect);}
    else if(group===5){const code=document.createElement('code');code.textContent=content;parent.append(code);}
    else{const strong=group===6,em=document.createElement(strong?'strong':'em');em.textContent=content;parent.append(em);}
    cursor=match.index+raw.length;
  }
  if(cursor<text.length)parent.append(document.createTextNode(text.slice(cursor)));
}

export function renderMathDocument(target,documentModel,onSelect){
  const parsed=typeof documentModel==='string'?parseMathDocument(documentModel):documentModel;target.replaceChildren();
  for(const block of parsed.blocks){let element;
    if(block.kind==='heading'){element=document.createElement('h'+block.level);renderInline(element,block.text,block.contentStart,onSelect);}
    else if(block.kind==='paragraph'){element=document.createElement('p');renderInline(element,block.text,block.start,onSelect);}
    else if(block.kind==='display-math'){element=document.createElement('div');renderFormula(element,block.text,{start:block.start,end:block.end,contentStart:block.contentStart,contentEnd:block.contentStart+block.text.length,open:'$$\n',close:'\n$$'},onSelect,true);}
    else if(block.kind==='code'){element=document.createElement('pre');const code=document.createElement('code');code.textContent=block.text;element.append(code);}
    else if(block.kind==='rule')element=document.createElement('hr');
    else{element=document.createElement(block.kind==='ordered-list'?'ol':'ul');for(const item of block.items){const li=document.createElement('li');renderInline(li,item.text,item.start,onSelect);element.append(li);}}
    if(element)target.append(element);
  }
  if(!parsed.blocks.length){const empty=document.createElement('p');empty.className='documentEmpty';empty.textContent='Your mathematical document will appear here.';target.append(empty);}
  return parsed;
}

export const STARTER_DOCUMENT=`# Composition of implications\n\n**Theorem.** Let $P$, $Q$, and $R$ be propositions, with $hPQ$ of type $P \\to Q$ and $hQR$ of type $Q \\to R$. Then $P \\to R$.\n\n**Proof.** Take an arbitrary $p$ of type $P$. Set $q = hPQ(p)$. Then $hQR(q)$ is a proof of $R$, as required.\n`;
