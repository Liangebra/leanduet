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

const contentsToggle=document.querySelector('.contents-toggle');
const contentsPanel=document.querySelector('.contents-panel');
if(contentsToggle&&contentsPanel){
  const links=contentsPanel.querySelector('.contents-links');
  const close=contentsPanel.querySelector('.contents-close');
  let sections=[];
  function setContents(open,restore=false){
    contentsPanel.hidden=!open;
    contentsToggle.setAttribute('aria-expanded',String(open));
    if(open)close.focus();else if(restore)contentsToggle.focus();
  }
  function rebuildContents(){
    const article=document.querySelector('.about-main article:not([hidden])');
    if(!article)return;
    const lang=article.id;
    const labels={en:['Contents','Overview','Close'],zh:['目录','概览','关闭'],ja:['目次','概要','閉じる']};
    const [title,overview,closeLabel]=labels[lang]||labels.en;
    contentsToggle.querySelector('span').textContent=title;
    contentsToggle.setAttribute('aria-label',title);
    contentsPanel.setAttribute('aria-label',title);
    contentsPanel.querySelector('strong').textContent=title;
    close.setAttribute('aria-label',closeLabel);
    sections=[{el:article.querySelector('.hero-stage'),title:overview},...Array.from(article.querySelectorAll('.section-index'),el=>({el,title:el.textContent.trim()}))].filter(x=>x.el);
    links.replaceChildren(...sections.map(({el,title})=>{
      const button=document.createElement('button');button.type='button';button.textContent=title;
      button.addEventListener('click',()=>{setContents(false);el.scrollIntoView({behavior:matchMedia('(prefers-reduced-motion: reduce)').matches?'instant':'smooth',block:'start'});});
      return button;
    }));
    highlightContents();
  }
  function highlightContents(){
    let active=0;const offset=(nav?.getBoundingClientRect().bottom||0)+100;
    sections.forEach(({el},i)=>{if(el.getBoundingClientRect().top<=offset)active=i;});
    Array.from(links.children).forEach((button,i)=>{if(i===active)button.setAttribute('aria-current','true');else button.removeAttribute('aria-current');});
  }
  contentsToggle.addEventListener('click',()=>setContents(contentsPanel.hidden));
  close.addEventListener('click',()=>setContents(false,true));
  document.addEventListener('keydown',e=>{if(e.key==='Escape'&&!contentsPanel.hidden)setContents(false,true);});
  document.addEventListener('pointerdown',e=>{if(!contentsPanel.hidden&&!contentsPanel.contains(e.target)&&!contentsToggle.contains(e.target))setContents(false);});
  window.addEventListener('hashchange',()=>{setContents(false);rebuildContents();});
  window.addEventListener('scroll',highlightContents,{passive:true});
  rebuildContents();
}
