// Local source checkout only. Keep the optional LGPL runtime separate.
import {stripTypeScriptTypes} from 'node:module';
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
const dir=process.argv[2],out=new URL('../../web/local-gf/',import.meta.url);
const ts=readFileSync(join(dir,'src/index.ts'),'utf8').replace(/^import \* as JSON/,'import type * as JSON');
const js=stripTypeScriptTypes(ts,{mode:'transform'});
const grammar=JSON.parse(readFileSync(new URL('Duet.json',import.meta.url)));
mkdirSync(out,{recursive:true});
writeFileSync(new URL('runtime.mjs',out),js);
writeFileSync(new URL('grammar.mjs',out),"import {fromJSON} from './runtime.mjs';\nexport default fromJSON("+JSON.stringify(grammar)+");\n");
