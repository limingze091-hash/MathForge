// Run the shipped scripts with isolated storage and event targets. No network or student data.
import {readFileSync} from 'node:fs'
import {runInNewContext} from 'node:vm'
import assert from 'node:assert/strict'
import {compute,cleanNote} from '../workshop/lib/ranks.mjs'
const src=name=>readFileSync(new URL('../site/'+name,import.meta.url),'utf8')
const db=new Map(), downloads=[]
const noteKey='mathforge:patterns:v1'
const bookKey='mathforge:reflection:1'
const current=k=>JSON.parse(db.get(k)||'null')
function boot(){
 const location={protocol:'file:',hash:''}
 const stub=()=>({
   handlers:{},dataset:{},value:'',innerHTML:'',textContent:'',focus(){},scrollIntoView(){},
   append(){},setAttribute(){},querySelectorAll(){return []},getElementById(){return null},querySelector(k){return k==='main'?this:null},matches(){return false},
   addEventListener(k,f){(this.handlers[k]??=[]).push(f)},
   async emit(k,target){for(const f of this.handlers[k]||[])await f({target})}
 })
 const nodes={},el=id=>nodes[id]??={...stub(),id}
 const root=stub(),page=el('mfpage')
 el('openlab').attachShadow=()=>root
 const document={...stub(),body:el('body'),getElementById:el,querySelectorAll:()=>[],createElement:()=>({...stub(),click(){}})}
 const window={scrollTo(){}}
 const ctx={document,window,location,crypto,structuredClone,Blob,URL:{createObjectURL:b=>{downloads.push(b);return 'sample'}},setTimeout(){},confirm:()=>true,innerWidth:1180,
  localStorage:{getItem:k=>db.get(k)??null,setItem:(k,v)=>db.set(k,v)}}
 for(const file of ['openlab.js','journal.js','atlas.js'])runInNewContext(src(file),ctx,{filename:file})
 const go=s=>{
   location.hash='#'+s
   const atlas=window.MFAtlas.show(s)
   const open=window.MFOpen.show(atlas?'home':s)
   assert(atlas||open,s)
   return atlas?page.innerHTML:root.innerHTML
 }
 const click=(name,value,extra={})=>{
  const t={dataset:{[name]:value,...extra},closest:q=>q==='[data-'+name+']'?t:null}
  return (name==='act'?root:page).emit('click',t)
 }
 return {go,el,root,page,location,window,ev:(name,j=0)=>click('ev',name,{j}),p:(p,x)=>click('p',p,{x}),j:(n,extra)=>click('jr',n,extra),act:a=>click('act',a)}
}
const masks=[84,98,140,161,266,273]
const pos=w=>Array.from({length:9},(_,i)=>i).filter(i=>w>>i&1)
const A=boot()
assert.match(A.go('home'),/href="#journal"/)
A.go('patterns')
await A.p('size',4);await A.p('size',3)
assert.equal(A.window.MFOpen.data().arrangements.length,0)
for(const m of masks){
 await A.p('clear')
 for(const i of pos(m))await A.p('cell',i)
}
assert.equal(A.window.MFOpen.data().arrangements.length,6)
assert.match(A.go('research/challenge'),/6 of 6/)
assert.match(A.root.innerHTML,/Draft my argument/)
assert.deepEqual(current('mf:six:v1'),[98,140,266])
A.go('patterns')
A.el('pclaim').value='1'
await A.p('test')
assert.match(A.el('pattach').textContent,/#10 .*#20/)
A.el('ptext').value='Compare two marks. <test>'
await A.p('save')
const first=current(noteKey)[0]
assert.deepEqual(first.search.boards.map(t=>[t.m,t.D,t.ranks,t.W]),[[10,0,'27',9],[20,0,'26',8]])
assert.equal(first.m,10)
assert.equal(first.search.domain.c,4194304)
assert.equal(first.text,'Compare two marks. <test>')
assert.match(A.el('pnotes').innerHTML,/&lt;test&gt;/)
await A.p('inspect',20)
A.el('ptext').value='Checked board 20.'
await A.p('save')
assert.deepEqual(current(noteKey)[0].search,first.search)
await A.p('export')
assert.equal(JSON.parse(await downloads.at(-1).text()).notes[0].search.boards[1].m,20)
await A.p('cell',0)
assert.equal(A.el('panswer').innerHTML,'')
A.el('ptext').value='New board'
await A.p('save')
assert.equal(current(noteKey)[0].search,null)
assert.equal(current(noteKey)[0].m,21)
await A.p('restore',2)
assert.match(A.el('panswer').innerHTML,/#10 .*#20/)
await A.p('draft',2)
assert.equal(A.location.hash,'#research/write')
const draft=A.window.MFOpen.data().draft
assert.equal(cleanNote(draft,false).p.w,10)
assert.match(draft.reason,/Board 10[^\n]*W = 2 \+ 7 = 9\n.*Board 20[^\n]*W = 2 \+ 6 = 8/)
assert.throws(()=>cleanNote(draft)) // Author still needs to fill in their gap and attribution.
await A.p('reflect',2)
assert.equal(A.location.hash,'#journal/write')
assert.match(A.go('journal/write'),/Board 10.*\n.*Board 20/)
assert.equal((A.page.innerHTML.match(/data-jr-field=/g)||[]).length,7)
await A.page.emit('input',{id:'jr-title',value:'My <example>'})
await A.page.emit('input',{dataset:{jrField:'0'},value:'A private guess.'})
assert.equal(current(bookKey).draft.answers[0],'A private guess.')
assert.doesNotMatch(A.go('journal'),/A private guess/)
assert.equal((A.page.innerHTML.match(/class="jr-step"/g)||[]).length,7)
await A.j('equal')
assert.match(A.el('jr-prediction').textContent,/Board 10 scores 9/)
const B=boot()
assert.match(B.go('journal/write'),/A private guess/)
await B.j('save')
assert.equal(current(bookKey).entries.length,1)
assert.match(B.page.innerHTML,/My &lt;example&gt;/)
assert.match(B.go('notebook'),/1 saved entry/)
B.go('journal/write')
await B.j('export',{index:'0'})
assert.match(await downloads.at(-1).text(),/Board 10[\s\S]*Board 20[\s\S]*A private guess/)
assert.equal((B.go('journal/proof').match(/<option value=/g)||[]).length,18)
for(const mask of [10,17,20]){
 await B.j('example',{mask})
 assert.match(B.el('jr-model').innerHTML,mask===20?/3 free choices.*= 8/:/2 free choices.*= 9/)
}
B.go('patterns')
B.el('pclaim').value='3'
await B.p('test')
B.el('ptext').value='All cases'
await B.p('save')
assert.equal(current(noteKey)[0].search.checks,511)
assert.deepEqual(current(noteKey)[0].search.boards,[])
db.clear()
db.set('mf:permutations:1',JSON.stringify([98,7,98,0]))
db.set('mf:six:v1',JSON.stringify([140,512]))
db.set(noteKey,JSON.stringify([{n:3,m:84,cells:3,ranks:'24',W:6,D:0,text:'Old note',claim:'Old rule'}]))
const C=boot()
assert.match(C.go('research/challenge'),/2 of 3/)
for(const i of pos(266))await C.act('pick/'+i)
await C.act('try')
assert.match(C.root.innerHTML,/6 of 6/)
assert.match(C.go('patterns'),/6 \/ 6/)
assert.match(C.page.innerHTML,/Old note/)
await C.p('restore',0)
assert.match(C.el('pdisplay').innerHTML,/Board 84/)
console.log('Journal, two-board evidence, export, replay, research draft and two-way progress tests passed.')

// Cross-check each elimination case against exact integer matrices.
let hit=0,miss=0,solved=0
for(let w=1;w<512;w++){
 const a=pos(w),rows=new Set(a.map(i=>Math.floor(i/3))),cols=new Set(a.map(i=>i%3))
 if(a.length<2||rows.size!==a.length||cols.size!==a.length)continue
 const inside=rows.has(0)&&cols.has(0)
 if(a.length===3)solved++;else if(inside)hit++;else miss++
 const freedom=a.length*(a.length+1)/2-Number(inside)
 for(const c of [-4194304,-2,-1,2,4194304]){
  const {r,b,W}=compute({step:2,d:3,w,z:1,c})
  assert.deepEqual([r,b,W],[2,9-freedom,11-freedom])
 }
}
assert.deepEqual([hit,miss,solved],[8,10,6])
assert.equal(compute({step:2,d:3,w:20,z:1,c:1}).W,7)
console.log('Elementary proof matches 18 pairs and 6 permutations for five weights. Weight 1 illustrates the exception.')

// A paper-based experiment can be attached privately without sending a record.
db.clear()
const reader=boot()
for(const page of ['home','research/home']){
 const view=reader.go(page)
 for(const link of ['journal','voting','chalk'])assert(view.includes('href="#'+link+'"'))
}
assert.match(reader.go('voting'),/Attach to private journal/)
reader.el('eres').dataset.lab='voting'
assert.match(reader.el('eresults').innerHTML,/<details data-answer *>/)
assert.match(reader.el('voteproof').innerHTML,/0.25 → 0.50 → <b>0.75/)
assert.match(reader.el('voteproof').innerHTML,/gain of at least 0.60/)
await reader.ev('profile',1)
assert.match(reader.el('voteproof').innerHTML,/FPTP · minimum 3/)
await reader.ev('replay',3)
reader.el('enote').value='One switch was too few for Borda.'
await reader.ev('save')
await reader.ev('profile',0)
await reader.ev('restore',0)
await reader.ev('journal')
assert.equal(reader.location.hash,'#journal/write')
assert.match(current(bookKey).draft.evidence,/radii = 3, 2, 1/)
assert.match(current(bookKey).draft.evidence,/Switched voters: 1, 2/)
assert.match(current(bookKey).draft.evidence,/One switch was too few/)
assert.match(reader.go('chalk'),/cross terms cancel/)
reader.el('eres').dataset.lab='chalk'
await reader.ev('omit',3)
reader.el('enote').value='Check both endpoints.'
await reader.ev('journal')
assert.match(current(bookKey).draft.evidence,/omitted 3.4 · minimum 2.500/)
assert.match(boot().go('journal/write'),/Check both endpoints/)
assert.match(reader.go('notebook'),/Voting robustness/)
console.log('Research cards, proof panels, replay and private journal attachments passed.')
