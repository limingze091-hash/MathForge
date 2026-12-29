import assert from 'node:assert/strict'
import {result} from '../site/math.mjs'
import {act} from '../api/rooms.mjs'
Object.assign(process.env,{ROOM_DB:':memory:',PUBLIC_MATCH:'1',ROOM_ADMIN:'test',ROOM_AI:'0',VERCEL:'',UPSTASH_REDIS_REST_URL:''})
const admin=(action,data)=>act({action,token:'test',...data})
const {secret:mentor}=await admin('mentor',{school:'A'})
const {room:{code}}=await act({action:'create',token:mentor,t:0})
const host=(action,data)=>act({action,token:mentor,code,...data})
await assert.rejects(act({action:'match',t:0}))
await host('list')
const {secret:student,room}=await act({action:'match',t:0})
const pupil=(action,data)=>act({action,code,token:student,rev:0,...data})
assert(room.pending&&!room.notes)
await assert.rejects(pupil('board',{v:5}))
const uid=(await host('sync')).room.people[0].uid
await host('admit',{uid})
await assert.rejects(pupil('delete'))
await pupil('board',{v:98})
await assert.rejects(host('board',{v:84,rev:0}),/changed/)
await host('post',{parent:0,text:'Test',kind:'Observation',rev:1})
await pupil('flag',{index:1})
assert.deepEqual((await host('sync')).room.flags,[1])
await host('hide',{index:1})
const snap=(await pupil('sync')).room
assert(snap.notes[0].hidden&&!snap.people[0].key)
const fork=await admin('create',snap)
assert.notEqual(fork.room.code,code)
assert.equal(fork.room.v,98)
assert.equal((await host('coach',{mode:'Guide',rev:1})).source,'Local prompt')
await host('remove',{uid})
await assert.rejects(pupil('sync'))
await admin('revoke',{uid:(await admin('desk')).mentors[0].id})
await assert.rejects(host('sync'))
assert.deepEqual(Array.from({length:511},(_,i)=>i+1).filter(x=>result(0,x).endsWith('= 6')),[84,98,140,161,266,273])
assert.match(result(1,[0,0,2]),/2 of 3/)
assert.match(result(2,[8,30]),/ = 4 · square/)
assert.throws(()=>result(2,[0,3]))
console.log('Room controls, stale writes, moderation, forks and math passed.')
const memoryFetch=global.fetch
let stored=null
Object.assign(process.env,{UPSTASH_REDIS_REST_URL:'https://storage.invalid',UPSTASH_REDIS_REST_TOKEN:'mock',ROOM_AI:'1',OPENAI_API_KEY:'mock'})
global.fetch=async(url,options)=>{
 if(url.includes('openai.com')){
  assert(!options.body.includes('private note'))
  return Response.json({output:[{type:'message',content:[{text:'What changes when you swap the two values?'}]}]})
 }
 const [cmd,...args]=JSON.parse(options.body)
 if(cmd==='GET')return Response.json({result:stored})
 assert.equal(cmd,'EVAL')
 assert.equal(args[3],stored||'')
 stored=args[4]
 return Response.json({result:1})
}
const remote=(await admin('create',{t:2})).room
await admin('post',{code:remote.code,rev:0,parent:0,kind:'Question',text:'private note'})
assert.match((await admin('coach',{code:remote.code,rev:0,mode:'Review'})).source,/AI question/)
global.fetch=memoryFetch
console.log('Mock REST storage and AI adapter passed.')
