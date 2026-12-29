import assert from 'node:assert/strict'
import vm from 'node:vm'
import {readFileSync} from 'node:fs'
const read=p=>readFileSync(p,'utf8')
const kit=read('lab/studio.js')
const source=kit.slice(kit.indexOf('function typeset'),kit.indexOf('function keep('))
const tests=String.raw`
const copy=structuredClone,doc=null,draft={},obj={},el={innerHTML:''},$=()=>el,btn=(k,v)=>v,esc=s=>s,storeStudent=()=>{},say=()=>{}
for(const object of toolsKit){
 const d=draft.lesson={object};kitSelect(d);delete obj.kit
 assert.equal(validateKit(d),'');assert.ok(drawKit(d));assert.ok(kitNote(d))
}
assert.equal(compute('sqrt(9)+2^3^2',{}),515)
assert.equal(compute('-2^2',{}),-4)
assert.throws(()=>compute('globalThis.foo()',{}))
assert.throws(()=>compute('constructor(1)',{}))
assert.match(typeset('$\\frac{1}{2}$'),/mfrac/)
draft.lesson=tree;delete obj.kit;drawKit(tree)
kitChange('node','3');kitChange('add')
let env=kitEnv(obj.kit,'graph');assert.equal(env.V,6);assert.equal(env.E,5);assert.equal(env.L,3)
kitChange('del');kitChange('node','6')
assert.equal(kitEnv(obj.kit,'graph').C,1)
kitChange('node','3')
assert.equal(kitEnv(obj.kit,'graph').C,2)
kitChange('reset');kitChange('node','1');kitChange('node','5')
assert.equal(kitEnv(obj.kit,'graph').E,5)
draft.lesson={object:'model',setup:'n 1 10 3',rule:'n<=6',measures:'Square = n^2',actions:'Double: n = n*2'}
delete obj.kit;drawKit(draft.lesson)
kitChange('action','0');kitChange('action','0')
assert.equal(obj.kit.values.n,6)
assert.match(kitNote(draft.lesson),/Square = 36/)
`
vm.runInNewContext(source+tests,{assert,document:{addEventListener(){}},structuredClone,F:JSON.parse(read('lab/fields.json')),tree:JSON.parse(read('../Tree.json')).lesson})
console.log('Six tools, math, constraints, graph moves and actions passed.')


for(const file of ['lab/studio.js','../site/index.html']){
 const src=read(file)
 const listeners=[],files=[]
 const ctx={window:{},crypto,structuredClone,copy:structuredClone,model5:JSON.parse(read('lab/fields.json')),document:{addEventListener:(type,fn)=>{if(type==='change')listeners.push(fn)}},localStorage:{getItem(){return null},setItem(){}},location:{},$:()=>null,close(){},note(){throw Error('unexpected error')},files,confirm:()=>true}
 const start=src.indexOf('const workshop5=')
 const body=src.slice(start,src.indexOf('return {home,route}',start))
 vm.runInNewContext(body+'download=(name,body)=>files.push(body);return {dispatch,replaceDraft,get:()=>draft.lesson}})();this.api=workshop5',ctx)
 const tree=JSON.parse(read('../Tree.json')).lesson
 ctx.api.replaceDraft(tree)
 await ctx.api.dispatch('export')
 const raw=files[0]
 assert.deepEqual(JSON.parse(raw).lesson,tree)
 ctx.api.replaceDraft({...tree,title:'Temp'})
 for(const fn of listeners)await fn({target:{dataset:{},id:'cwfile',files:[{text:async()=>raw,size:raw.length}]}})
 assert.deepEqual(JSON.parse(JSON.stringify(ctx.api.get())),tree)
 console.log(file+' export and import passed.')
}

