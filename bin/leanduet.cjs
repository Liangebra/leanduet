#!/usr/bin/env node
const {spawnSync,spawn}=require('node:child_process');
const path=require('node:path');
const args=process.argv.slice(2);
if(args.length===1 && args[0]==='--version'){
  console.log('leanduet '+require('../package.json').version);
  process.exit(0);
}
const candidates=process.env.LEANDUET_PYTHON?[[process.env.LEANDUET_PYTHON]]:
  process.platform==='win32'?[['python'],['py','-3'],['python3']]:[['python3'],['python']];
for(const [python,...prefix] of candidates){
  const flags=[...prefix,'-E','-s'];
  const probe=spawnSync(python,[...flags,'-c','import sys;sys.exit(sys.version_info < (3,10))'],
    {stdio:'ignore',timeout:5000,cwd:__dirname});
  if(probe.status!==0)continue;
  const child=spawn(python,[...flags,path.join(__dirname,'../cli.py'),...args],{stdio:'inherit'});
  for(const signal of ['SIGTERM','SIGINT'])process.on(signal,()=>child.kill(signal));
  child.on('error',err=>{console.error(err.message);process.exitCode=1;});
  child.on('exit',(code,signal)=>{process.exitCode=code??(signal==='SIGINT'?130:1);});
  return;
}
console.error('Install Python 3.10+ or set LEANDUET_PYTHON to its executable path.');
process.exitCode=1;
