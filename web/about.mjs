import {INTERFACE_LANGUAGE_KEY,preferredLanguage} from './interface-language.mjs';
const articles=[...document.querySelectorAll('article[lang]')];
const labels={en:{editor:'Editor',about:'About',community:'Community',github:'GitHub ↗',issues:'Open issues',source:'Source'},zh:{editor:'编辑器',about:'关于',community:'社区',github:'GitHub ↗',issues:'开放议题',source:'源码'},ja:{editor:'エディター',about:'概要',community:'コミュニティ',github:'GitHub ↗',issues:'公開課題',source:'ソース'}};
function update(){
  const requested=location.hash.slice(1);
  let saved;try{saved=localStorage.getItem(INTERFACE_LANGUAGE_KEY);}catch{}
  const lang=preferredLanguage(articles.some(a=>a.id===requested)?requested:saved);
  const selected=articles.find(a=>a.id===lang)||articles[0];
  try{localStorage.setItem(INTERFACE_LANGUAGE_KEY,selected.id);}catch{}
  for(const a of articles)a.hidden=a!==selected;
  document.documentElement.lang=selected.lang;
  document.documentElement.dataset.theme='light';
  try{document.documentElement.dataset.theme=localStorage.getItem('leanduet.theme')==='dark'?'dark':'light';}catch{}
  for(const a of document.querySelectorAll('.about-nav nav a')){
    if(a.hash==='#'+selected.id)a.setAttribute('aria-current','page');
    else a.removeAttribute('aria-current');
  }
  for(const el of document.querySelectorAll('[data-nav-label]'))el.textContent=labels[lang][el.dataset.navLabel];
  document.title='LeanDuet — '+labels[lang][document.body.dataset.page||'about'];
}
window.addEventListener('hashchange',update);update();

const nav=document.querySelector('.about-nav');
function compactNav(){nav?.classList.toggle('compact',window.scrollY>40);}
window.addEventListener('scroll',compactNav,{passive:true});compactNav();
if('IntersectionObserver' in window){
  const observer=new IntersectionObserver(entries=>{
    for(const entry of entries)if(entry.isIntersecting){entry.target.classList.add('entered');observer.unobserve(entry.target);}
  },{threshold:.12});
  for(const el of document.querySelectorAll('.start-section,.feature-grid,.section-index,.language-contributions'))observer.observe(el);
}
for(const button of document.querySelectorAll('[data-copy-command]')){
  button.addEventListener('click',async()=>{
    const code=button.closest('.install').querySelector('code').textContent;
    const original=button.textContent;
    try{await navigator.clipboard.writeText(code);button.textContent=document.documentElement.lang.startsWith('zh')?'已复制':document.documentElement.lang==='ja'?'コピー済み':'Copied';}
    catch{const selection=window.getSelection();const range=document.createRange();range.selectNodeContents(button.closest('.install').querySelector('code'));selection.removeAllRanges();selection.addRange(range);button.textContent='Select / copy';}
    setTimeout(()=>{button.textContent=original;},1800);
  });
}
