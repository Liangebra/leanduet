import {allAliases,grammarWords} from './languages.mjs';
// Regex is generated only from escaped literal tokens. Community packs cannot
// supply executable patterns. Exact names are resolved by Lean.
const escape=s=>s.replace(/[.*+?^$(){}|[\]\\]/g,'\\$&');
function pattern(s){return /^[A-Za-z]/.test(s)?'\\b'+escape(s)+'\\b':escape(s);}
const group=key=>grammarWords(key).map(pattern).join('|');
const clean=s=>s.trim().replace(/[。.]$/,'').trim();
export const conceptLabels=()=>[...new Set(allAliases().flatMap(x=>[x.label,x.rule]))];
export function resolveIntent(value){
  if(typeof value!=='string')throw Error('Expected a mathematical rule or declaration name.');
  const input=value.trim();
  if(!input||grammarWords('automatic').includes(input))return '';
  const stripped=clean(input).replace(new RegExp('^(?:'+group('prefix')+')\\s*','i'),'');
  const key=stripped.toLowerCase();
  const matches=[...new Set(allAliases().filter(x=>x.label.toLowerCase()===key||x.rule.toLowerCase()===key).map(x=>x.rule))];
  if(matches.length>1)throw Error('Ambiguous concept; enter an exact Lean declaration.');
  if(matches.length)return matches[0];
  if(/^[A-Za-z_][A-Za-z0-9_'.]{0,159}$/.test(stripped))return stripped;
  throw Error('Unsupported phrase. Choose a known mathematical concept, enter an exact Lean declaration, or leave blank for type search.');
}
function splitRuleIntent(value,{ordered=false}={}){
  if(typeof value!=='string')throw Error('Expected a mathematical rule or declaration name.');
  const t=clean(value);
  const sep=new RegExp('(?:[,，;；]\\s*)?(?:'+group('using')+')\\s*','i');
  const split=sep.exec(t);
  const ruleText=split?t.slice(0,split.index).trim():t;
  const premises=split?t.slice(split.index+split[0].length).replace(/^[、，,]\s*/,'').trim():'';
  if(split&&!premises)throw Error('Specify local premise names.');
  const required=premises?premises.split(new RegExp('\\s*(?:,|，|、|'+group('join')+')\\s*','i')).map(x=>x.trim()):[];
  if(required.length>8||required.some(x=>!(ordered&&x==='?')&&!/^[A-Za-z_][A-Za-z0-9_']{0,63}$/.test(x))||(!ordered&&new Set(required).size!==required.length))throw Error('Use up to eight local premise names; ordered typed applications allow ? for an explicit missing premise.');
  return {ruleText,required};
}
export function parseRuleIntent(value,options={}){
  const {ruleText,required}=splitRuleIntent(value,options);
  return {rule:resolveIntent(ruleText),required};
}
// Unlike legacy search, this route preserves competing declaration identities.
export function parseRuleIntentCandidates(value){
  const part=/^(?:取\s*([A-Za-z][A-Za-z0-9_']{0,63})\s*的(一|左合取|右合取)项|由\s*([A-Za-z][A-Za-z0-9_']{0,63})\s*可得其第(一|二)项)$/u.exec(clean(value));
  if(part){
    const rules=part[2]==='一'?['And.left','And.right']:
      [part[2]==='左合取'||part[4]==='一'?'And.left':'And.right'];
    return {rules,required:[part[1]||part[3]],ruleText:value};
  }
  if(clean(value)==='利用连续映射保持紧致性')
   return {rules:['IsCompact.image'],required:['?','?'],ruleText:value};
  const {ruleText,required}=splitRuleIntent(value,{ordered:true});
  const stripped=clean(ruleText).replace(new RegExp('^(?:'+group('prefix')+')\\s*','i'),'');
  if(!stripped||grammarWords('automatic').includes(stripped))throw Error('Name a mathematical concept or declaration.');
  const aliases=allAliases();
  const exact=aliases.filter(x=>x.rule===stripped).map(x=>x.rule);
  const matched=aliases.filter(x=>x.label.trim().toLowerCase()===stripped.toLowerCase()).map(x=>x.rule);
  const rules=[...new Set(exact.length?exact:matched.length?matched:/^[A-Za-z_][A-Za-z0-9_'.]{0,159}$/.test(stripped)?[stripped]:[])];
  if(!rules.length)throw Error('Unsupported mathematical concept.');
  if(rules.length>8)throw Error('Too many declaration identities; narrow the concept.');
  return {rules,required,ruleText:stripped};
}
export function statementMarker(text){
  const s=text.trim();
  if(grammarWords('conclude').some(k=>s.toLowerCase()===k.toLowerCase()))return {kind:'conclude'};
  for(const k of grammarWords('establish')){
    if(s.toLowerCase().startsWith(k.toLowerCase()+' ')){
      const m=/^([A-Za-z_][A-Za-z0-9_']{0,63})(?:\s*:\s*(.+))?$/.exec(s.slice(k.length).trim());
      if(m)return {kind:'establish',name:m[1],type:m[2]??null};
    }
  }
  return null;
}
