import {DatabaseSync} from 'node:sqlite'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {research} from '../lib/research.ts'
import {cleanNote,rank,compute,kinds,factors} from '../lib/ranks.mjs'
const sql=new DatabaseSync(':memory:')
sql.exec(readFileSync('drizzle/0001_nervous_nick_fury.sql','utf8'))
const db={prepare(q){const s=sql.prepare(q);return {bind(...params){return {async first(){return s.get(...params)||null},async run(){return {meta:s.run(...params)}},async all(){return {results:s.all(...params)}}}}}}}
const p={d:3,w:273,z:1,c:4194304,step:2}
let n=0
async function call(u,op,status=200,extra={}){
 const user=u?{userId:u,email:u+'@example.test'}:null
 const post=typeof op!=='string'
 const url='https://mathforge.example/api/research'+(post?'':'?view='+op)
 const req=new Request(url, post?{method:'POST',headers:{'X-MathForge':'research','Content-Type':'application/json',...extra},body:JSON.stringify(op)}:{})
 const res=await research(req,db,user,'ed@example.test','/signin')
 const out=await res.json()
 assert.equal(res.status,status,JSON.stringify(out));n++
 return out
}
const id=crypto.randomUUID(),author='writer',ed='ed',guest='peer'
const one='one&id='+id
const note={kind:kinds[0],p,claim:'Hypothesis',reason:'Test',gap:'Unresolved',credit:'Guest',tools:'No assistance'}
const submit={id,action:'submit',note,permission:true}
const act=(action,version,feedback='')=>({action,version,id,feedback,checked:true})
assert.equal((await call(null,'me')).signed,false)
assert.equal((await call(ed,'me')).editor,true)
await call(null,'mine',403);await call(guest,'review',403)
await call(null,submit,401)
await call(author,submit,403,{'sec-fetch-site':'cross-site'})
await call(author,{...submit,permission:false},400)
for(const bad of [{kind:'Solved'},{p:{...p,d:99}},{p:{...p,w:512}},{p:{...p,c:77}},{reason:''},{tools:''},{credit:'x'.repeat(100)}])await call(author,{...submit,note:{...note,...bad}},400)
await call(author,submit,201)
await call(author,submit)
await call(guest,'one&id='+id,404)
assert.equal((await call(guest,'mine')).items.length,0)
assert.equal((await call(null,'public')).items.length,0)
assert.equal((await call(author,'mine')).items.length,1)
assert.equal((await call(ed,'review')).items.length,1)
await call(guest,act('publish',1),404);await call(author,act('publish',1),403)
await call(ed,{...act('publish',1),checked:false},400)
await call(ed,act('return',1),400)
await call(ed,act('publish',1,'private feedback'))
await call(ed,act('return',1,'stale version'),409)
for(const v of ['public',one]){
 const row=(await call(null,v)).items[0]
 assert.equal(row.feedback,'');assert(!('author' in row))
 assert.deepEqual(row.note,note)
}
assert.equal((await call(author,'mine')).items[0].feedback,'private feedback')
await call(ed,act('return',2,'check again'))
await call(null,one,404)
await call(author,act('withdraw',3))
assert.equal((await call(author,'mine')).items.length,0)
await call(ed,submit,201);await call(ed,act('publish',1),403)
await call(ed,act('withdraw',1))
console.log(n+' requests passed. Unreviewed work, feedback and identity remain private.')
// Independent comparison with the full arrays, without using partial transposition.
function full({d,step,w,z,c}){
 const side=d**2,size=d**4
 const arr=()=>Array.from({length:size},()=>Array(size).fill(0))
 const B=arr(),D=arr()
 const bit=(mask,k)=>(mask>>k)&1
 let energy=0n
 for(let a=0;a<side;a++)for(let b=0;b<side;b++)
 for(let j=0;j<side;j++)for(let h=0;h<side;h++){
   if(a/d>>0!==h%d || b%d!==(j/d>>0))continue
   const L=(a%d)*d+(h/d>>0),Q=(b/d>>0)*d+j%d
   const t=Number(L===Q)
   const u=(step===0?t*bit(w,L):bit(w,L)*bit(w,Q))+(step<2?0:c*bit(z,L)*bit(z,Q))
   const v=t-u
   B[a*side+h][b*side+j]=u;D[a*side+j][b*side+h]=v
   energy+=BigInt(u)**2n+BigInt(v)**2n
 }
 // GCD elimination discards common factors to limit coefficient growth.
 function exact(a){
  const div=(x,y)=>{while(y)[x,y]=[y,x%y];return x}
  let used=new Map()
  for(const row of a){
   const q=row.map(BigInt)
   for(let k=0;k<size;k++)if(q[k]){
    if(!used.has(k)){used.set(k,q);break}
    const old=used.get(k),x=q[k],y=old[k],g=div(x,y)
    for(let j=k;j<size;j++)q[j]=q[j]*(y/g)-old[j]*(x/g)
   }
  }
  return used.size
 }
 return [exact(B),exact(D),String(energy/BigInt(side))]
}
let trials=0
for(const d of [2,3,4])for(const step of [0,1,2,3])for(let i=0;i<(d===2?16:d===3?5:2);i++){
 const x={step,d,w:d===2?i:[273,1,27,511,79][i],z:d===2?15-i:i+1,c:factors[i%6]}
 const a=compute(x)
 assert.deepEqual([a.r,a.m,a.energy],full(x))
 if(step===0)assert.equal(a.W,d*d)
 trials++
}
assert.equal(compute({...p,step:1}).W,4)
assert.equal(compute(p).W,6)
assert(compute(p).angle&&compute(p).strong)
for(const d of [2,3])for(let w=0;w<2**(d*d);w++)assert.equal(compute({...p,d,w,step:0}).W,d*d)
console.log(trials+' full tensor comparisons and 528 exhaustive counting cases passed.')
const distribution={},mins=[]
for(let w=1;w<512;w++){
 const {W}=compute({...p,w})
 distribution[W]=(distribution[W]||0)+1
 if(W===6)mins.push(w)
}
assert.deepEqual(distribution,{6:6,8:10,9:56,10:145,11:294})
assert.deepEqual(mins,[84,98,140,161,266,273])
console.log('All 511 cases match the starter challenge.')
