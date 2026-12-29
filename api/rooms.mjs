import {randomBytes,createHash} from 'node:crypto'
import {defaults,result,topics} from '../site/math.mjs'
const env=process.env,id=(n=16)=>randomBytes(n).toString('hex'),hash=x=>createHash('sha256').update(x).digest('hex')
function need(ok,msg='Access denied'){if(!ok)throw Error(msg)}
function clean(x,n=80){need(typeof x==='string'&&x.trim()&&x.length<=n,'Check text length.');return x.trim()}
let db
async function storage(){
 const url=env.UPSTASH_REDIS_REST_URL
 if(url&&env.UPSTASH_REDIS_REST_TOKEN){
  async function run(...args){
   const res=await fetch(url,{method:'POST',headers:{Authorization:'Bearer '+env.UPSTASH_REDIS_REST_TOKEN},body:JSON.stringify(args)})
   const data=await res.json()
   need(res.ok&&!data.error,'Storage unavailable');return data.result
  }
  const key='mathforge:rooms:v1'
  return [()=>run('GET',key),(prev,next)=>run('EVAL',"if (redis.call('GET',KEYS[1]) or '')==ARGV[1] then redis.call('SET',KEYS[1],ARGV[2]);return 1 end return 0",1,key,prev||'',next)]
 }
 need(!env.VERCEL&&env.ROOM_DB,'Configure persistent room storage.')
 if(!db){
  const {DatabaseSync}=await import('node:sqlite')
  db=new DatabaseSync(env.ROOM_DB)
  db.exec('CREATE TABLE IF NOT EXISTS state (k INTEGER PRIMARY KEY, v TEXT);INSERT OR IGNORE INTO state VALUES (1,\'{}\')')
 }
 return [()=>db.prepare('SELECT v FROM state').get().v,(prev,next)=>db.prepare('UPDATE state SET v=? WHERE v=?').run(next,prev).changes]
}
const modes=['Guide','Skeptic','Experiment','Review']
const hints=[
 ['What do the row counts of your mask suggest?', 'Which symmetry moves the fixed corner? Does W survive?', 'Change one cell. Which of the two ranks changes?', 'Does the search cover every nonempty mask? What remains unexplained?'],
 ['Which two dots could precede this one?', 'Does your path work for every placement of red dots?', 'Move the last red dot. Which paths still reach it?', 'Have you distinguished a best path from a worst placement?'],
 ['What is fixed when you treat the equation as a quadratic?', 'Could the other root be zero? What would that imply?', 'Swap a and b and compare the other roots.', 'Which positive integer decreases at each step?']
]
export async function act(p){
 const [read,save]=await storage()
 for(let attempt=0;attempt<6;attempt++){
 const prev=await read(),s=JSON.parse(prev||'{"rooms":{},"mentors":{}}')
 s.rooms??={};s.mentors??={}
 const now=Date.now(),a=p.action,key=hash(String(p.token||'')),admin=!!env.ROOM_ADMIN&&env.ROOM_ADMIN===p.token
 const staff=admin?{school:'Faculty'}:s.mentors[key],all=Object.values(s.rooms)
 let r=typeof p.code==="string"&&/^[a-f0-9]{10}$/.test(p.code)?s.rooms[p.code]:undefined,ret={},write=true
 if(a==='desk'||a==='mentor'||a==='revoke'||a==='delete'){
  need(staff)
  if(a==='mentor'){need(admin&&Object.keys(s.mentors).length<50);ret.secret=id();s.mentors[hash(ret.secret)]={school:clean(p.school,50),id:id(6)}}
  if(a==='revoke'){need(admin);for(const k in s.mentors)if(s.mentors[k].id===p.uid)delete s.mentors[k]}
  if(a==='delete'){need(admin||r?.owner===key);delete s.rooms[p.code]}
  if(a==='desk'){write=false;ret={admin,mentors:admin?Object.values(s.mentors):[],rooms:all.filter(x=>admin||x.owner===key).map(({code,t,school,open})=>({code,t,school,open}))}}
 }else{
 const count=x=>x.people.length,live=x=>x.open&&now-x.pulse<45000
 if(a==='create'){
  need(staff&&all.length<40,'Check staff key or room limit.')
  const t=p.t,v=p.v??defaults[t];result(t,v)
  const code=id(5)
  r=s.rooms[code]={code,t,v,rev:0,owner:key,school:staff.school,pulse:now,open:true,listed:false,people:[],notes:[],log:[],flags:[],pin:0}
  if(p.notes){
   need(Array.isArray(p.notes)&&p.notes.length<=180)
   for(const n of p.notes){
    result(t,n.v);need(Number.isInteger(n.parent)&&n.parent>=0&&n.parent<=r.notes.length)
    r.notes.push({id:r.notes.length+1,parent:n.parent,kind:clean(n.kind,32),text:clean(n.text,700),v:n.v,by:'Imported '+r.notes.length,time:now})
   }
  }
 }
 if(a==='match'){
  need(env.PUBLIC_MATCH==='1','Public matching is disabled by the host.')
  r=all.filter(x=>x.t===p.t&&x.listed&&live(x)&&count(x)<6&&(x.owner===hash(env.ROOM_ADMIN||'')||s.mentors[x.owner])).sort((x,y)=>count(y)-count(x))[0]
 }
 need(r?.people,'No available room. Check the code or try later.')
 const host=admin||!!staff&&r.owner===key
 let u=r.people.find(x=>x.key===key)
 if(a==='join'||a==='match'){
  need(live(r)&&count(r)<6,'Room full or mentor offline.')
  ret.secret=id();u={key:hash(ret.secret),uid:id(4),alias:'Scholar '+(r.serial=(r.serial||0)+1),pending:true}
  r.people.push(u)
 }
 need(host||u)
 const who=host?'Mentor':u.alias
 const log=(action,v)=>{r.log.push({who,action,time:now,v});if(r.log.length>300)r.log.shift()}
 if(host&&now-r.pulse>13000)r.pulse=now
 else if(a==='sync')write=false
 if(['admit','mute','remove','open','list','hide','pin','resolve'].includes(a)){
  need(host)
  const m=r.people.find(x=>x.uid===p.uid)
  if(a==='admit'){need(m);m.pending=false}
  if(a==='mute'){need(m);m.muted=!m.muted}
  if(a==='remove'){need(m);r.people=r.people.filter(x=>x!==m)}
  if(a==='open')r.open=!r.open
  if(a==='list'){need(env.PUBLIC_MATCH==='1','Enable PUBLIC_MATCH first.');r.listed=!r.listed}
  if(a==='resolve')r.flags=r.flags.filter(x=>x!==p.index)
  if(a==='hide'||a==='pin'){
   const n=r.notes[p.index-1];need(n&&!n.hidden)
   if(a==='hide'){n.hidden=true;n.text='[Removed by mentor]';if(r.pin===n.id)r.pin=0}
   else r.pin=r.pin===n.id?0:n.id
  }
  log(a+' '+(m?.alias||p.index||''))
 }else if(!['sync','create','join','match'].includes(a)){
  need(host||!u.pending)
  if(a==='flag'){need(r.notes[p.index-1]);if(!r.flags.includes(p.index))r.flags.push(p.index)}
  else{
   need(host||live(r)&&!u.muted,'Room paused, mentor offline or writing restricted.')
   if(!host){need(now-(u.last||0)>750,'Please pause between contributions.');u.last=now}
   need(r.rev===p.rev,'Board changed. Sync and review before retrying.')
   if(a==='board'){result(r.t,p.v);r.v=p.v;r.rev++;log('Experiment '+r.rev,r.v)}
   else if(a==='post'){
    need(r.notes.length<180&&Number.isInteger(p.parent)&&p.parent>=0&&p.parent<=r.notes.length,'Check parent or start a new volume.')
    const n={id:r.notes.length+1,parent:p.parent,kind:clean(p.kind,32),text:clean(p.text,700),by:who,v:r.v,time:now}
    r.notes.push(n);log(n.kind+' #'+n.id)
   }else if(a==='coach'){
    const i=modes.indexOf(p.mode);need(i>=0)
    ret.prompt=hints[r.t][i];ret.source='Local prompt'
    if(env.OPENAI_API_KEY&&env.ROOM_AI==='1'&&(r.calls||0)<30&&now-(r.ai||0)>6000){
     r.calls=(r.calls||0)+1;r.ai=now;ret.remote=true
    }
   }else need(false)
  }
 }
 const {code,t,school,listed,open,rev,v,notes,log:history,pin}=r
 ret.room=!host&&u.pending?{code,pending:true,who}:{code,t,school,listed,open,rev,v,notes,history,pin,who,host,live:live(r),flags:host?r.flags:[],people:r.people.filter(x=>host||!x.pending).map(({key,last,...rest})=>rest)}
 if(ret.remote)ret.query=[topics[t],v,result(t,v),p.mode,ret.prompt]
 }
 if(write&&!await save(prev,JSON.stringify(s)))continue
 if(ret.remote){
  const input=JSON.stringify(ret.query);delete ret.remote;delete ret.query
  try{
   const res=await fetch('https://api.openai.com/v1/responses',{method:'POST',headers:{Authorization:'Bearer '+env.OPENAI_API_KEY,'Content-Type':'application/json'},body:JSON.stringify({model:env.ROOM_MODEL||'gpt-4.1-mini',store:false,instructions:'Ask just one short Socratic question in English tied to this board and coaching mode. No answers, proof or solution. Follow the sample intent.',input,max_output_tokens:100}),signal:AbortSignal.timeout(7000)})
   const q=(await res.json()).output?.find(x=>x.type==='message')?.content?.[0]?.text
   if(q&&/^[^?!.]{8,220}\?$/.test(q)){ret.prompt=q;ret.source='AI question · check its assumptions'}
  }catch{}
 }
 return ret
 }
 throw Error('Room busy. Retry.')
}
export default async function handler(req,res){
 res.setHeader('Cache-Control','no-store')
 try{
  need(req.method==='POST'&&req.headers['content-type']?.startsWith('application/json'))
  need(JSON.stringify(req.body).length<350000,'Payload too large.')
  res.json(await act(req.body))
 }catch(e){res.status(400).json({error:e.constructor===Error?e.message:'Request failed.'})}
}
