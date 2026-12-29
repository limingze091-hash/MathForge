// The tests use an isolated SQLite database with the D1 prepared statement interface.
import {DatabaseSync} from "node:sqlite";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {handle} from "../lib/lessons.ts";
import vm from "node:vm";
const file=p=>readFileSync(p,"utf8");
const sql=new DatabaseSync(":memory:");
sql.exec(file("drizzle/0000_ambiguous_cable.sql"));
const db={prepare(q){const s=sql.prepare(q);return {bind(...params){return {async first(){return s.get(...params)||null}, async run(){return {meta:s.run(...params)}},async all(){return {results:s.all(...params)}}}}}}};
const data=file("lab/studio.js");
const examples=vm.runInNewContext("("+data.split("const examples=")[1].split("const empty=")[0]+")");
const lesson=examples.board;
const auth=n=>n?{userId:'id'+n,email:n+'@example.test'}:null;
let count=0;
async function call(user,op,status=200){
 const post=typeof op!=='string';
 const req=new Request("https://example.test/api/studio"+(post?"":"?view="+op),post?{method:"POST",headers:{"Content-Type":"application/json","x-mathforge":"studio"},body:JSON.stringify(op)}:{});
 const res=await handle(req,db,auth(user),"owner@example.test","/signin");
 let val=await res.json();assert.equal(res.status,status,[user,op.action||op,val.error].join(' '));count++;return val
}
const alex='alex',guest='guest',owner='owner'
assert.equal((await call(null,'me')).signed,false);
assert.equal((await call(owner,'me')).editor,true);
await call(null,'mine',403);await call(null,'review',403);await call(null,{action:"submit",lesson,permission:true},401);
const r=await call(alex,{action:'save',lesson},201);
const one='one&id='+r.id,change=(action,ver,extra={})=>({action,id:r.id,version:ver,...extra});
await call(guest,one,404);await call(null,one,404);await call(owner,one,404)
assert.equal((await call(alex,one)).row.lesson.proof,lesson.proof)
await call(guest,change('save',1,{lesson}),403)
await call(alex,change('submit',1,{lesson}),400)
await call(alex,change('submit',1,{permission:true,lesson:{...lesson,gap:''}}),400)
await call(alex,change('submit',1,{permission:true,lesson:{...lesson,title:''}}),400)
let submission=await call(alex,change('submit',1,{permission:true,lesson}));
assert.equal(submission.stage,"pending");await call(guest,one,404);await call(null,one,404)
assert.equal((await call(owner,"review")).items.length,1);assert.equal((await call(null,'published')).items.length,0)
await call(guest,'review',403);await call(alex,change('publish',2,{checked:true,feedback:''}),403);
await call(owner,change('publish',2,{checked:false,feedback:''}),400);
await call(owner,change('return',2,{feedback:''}),400);
await call(owner,change('return',2,{feedback:'Rethink the last hint'}));
assert.equal((await call(alex,'mine')).items[0].feedback,'Rethink the last hint')
await call(alex,change('submit',2,{permission:true,lesson}),409)
await call(alex,change('submit',3,{permission:true,lesson:{...lesson,h3:'Compare the endpoints.'}}))
await call(owner,change('publish',4,{checked:true,feedback:'Private review'}));
const out=await call(null,'published');
assert.equal(out.items.length,1);assert.ok(!JSON.stringify(out).includes('Private review'));assert.ok(!JSON.stringify(out).includes('idalex'))
assert.equal((await call(guest,one)).row.feedback,'')
assert.equal((await call(null,one)).row.lesson.h3,'Compare the endpoints.')
await call(guest,change('withdraw',5),403)
await call(alex,change('withdraw',5));await call(null,one,404)
await call(alex,change('delete',6));assert.equal((await call(alex,'mine')).items.length,0)
await call(guest,{action:'submit',permission:true,lesson:examples.square},201);
console.log('Passed '+count+' requests, including both lesson formats and independent reader, author, reviewer, and guest identities.');
const tree=await call(alex,{action:'submit',permission:true,lesson:examples.tree},201);
assert.equal((await call(owner,'one&id='+tree.id)).row.lesson.setup,'5')
await call(null,'one&id='+tree.id,404)
const custom={...examples.tree,object:'model',setup:'n 1 12 3',measures:'Area = n^2',actions:'Grow: n = n+1',rule:'n<10',lean:'example : True := by trivial',builder:'research'}
const saved=await call(alex,{action:'save',lesson:custom},201)
const revised=(await call(alex,'one&id='+saved.id)).row.lesson
for(const k of ['setup','measures','actions','rule','lean','builder'])assert.equal(revised[k],custom[k])
console.log('Custom experiment storage and privacy passed.')
sql.close();
