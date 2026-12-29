// Local use only. Compile only trusted Lean source.
import {spawnSync} from 'node:child_process'
import {readFileSync,writeFileSync,mkdtempSync,rmSync,cpSync,existsSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {join} from 'node:path'
import {tmpdir} from 'node:os'
const root=fileURLToPath(new URL('.',import.meta.url))
const path=process.argv[2]
if(!path){console.error('Usage: node check-lean.mjs trusted.lean (or a MathForge lesson JSON)');process.exit(2)}
const raw=readFileSync(path,'utf8')
const source=path.endsWith('.json')?JSON.parse(raw).lesson?.lean:raw
if(!source?.trim()||source.length>120000){console.error('Expected a nonempty proof under 120,000 characters.');process.exit(2)}
const bundled=existsSync(join(root,'runner.js'))
const dir=mkdtempSync(join(tmpdir(),'mathforge-'))
try{
 writeFileSync(join(dir,'Proof.lean'),source)
 if(bundled)for(const name of ['lib','runner.js','lean.wasm'])cpSync(join(root,name),join(dir,name),{recursive:true})
 console.log('Checking locally with '+(bundled?'Lean WebAssembly. A full import can take several minutes.':'your installed Lean toolchain.'))
 const args=['-DwarningAsError=true','Proof.lean']
 const r=spawnSync(bundled?process.execPath:'lean',bundled?['--max-old-space-size=4096','runner.js',...args]:args,{cwd:dir,env:bundled?{...process.env,LEAN_PATH:join(dir,'lib')}:process.env,encoding:'utf8',timeout:600000,maxBuffer:8388608})
 const log=(r.stdout||'')+'\n'+(r.stderr||'')
 const detail=log.split('\n').filter(line=>!line.startsWith('[DEBUG:')&&!line.includes('.olean')&&line.trim()&&!line.includes('mainModule?')).join('\n')
 if(detail)console.log(detail)
 const passed=!r.error&&r.status===0&&(!bundled||log.includes('hasErrors = false'))&&!/\b(sorry|admit|axiom|unsafe)\b/.test(source)
 console.log(passed?'Lean compiled this file. Check the statement and its assumptions separately.':'No pass. Check compiler diagnostics, missing dependencies or excluded words (sorry, admit, axiom, unsafe).')
 if(r.error)console.error(r.error.message)
 process.exitCode=passed?0:1
}finally{rmSync(dir,{recursive:true,force:true})}
