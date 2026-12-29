import {cleanNote} from './ranks.mjs'
type User={userId:string,email:string}|null
type Row={id:string,author:string,stage:string,body:string,feedback:string,version:number,changed:number}
const send=(data:object,status=200)=>Response.json(data,{status,headers:{'Cache-Control':'private, no-store','X-Content-Type-Options':'nosniff'}})
const fail=(error:string,status=400)=>send({error},status)
const missing=()=>fail('This note is unavailable.',404)
const stale=()=>fail('This record changed. Reload the list before continuing.',409)
const valid=(id:string)=>/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/.test(id)
export async function research(req:Request,db:D1Database,user:User,owner:string|undefined,signIn:string){
 const editor=!!(user&&owner&&user.email.toLowerCase()===owner.toLowerCase())
 const who={signed:!!user,editor,signIn}
 const query=new URL(req.url).searchParams
 const pack=(x:Row,show=false)=>({id:x.id,version:x.version,stage:x.stage,changed:x.changed,
  note:cleanNote(JSON.parse(x.body)),feedback:show?x.feedback:''})
 const read=(id:string)=>valid(id)?db.prepare('SELECT * FROM research_notes WHERE id=?').bind(id).first<Row>():null
 if(req.method==='GET'){
  const view=query.get('view')||'public'
  if(view==='me')return send(who)
  if(view==='one'){
   const row=await read(query.get('id')||'')
   if(!row||row.stage!=='published')return missing()
   return send({...who,items:[pack(row)],more:false})
  }
  if(!['mine','review','public'].includes(view))return fail('Unknown list.')
  if(view==='mine'&&!user||view==='review'&&!editor)return fail('You do not have access to this list.',403)
  const skip=Math.max(0,Math.min(1000000,Number.parseInt(query.get('offset')||'0',10)||0))
  const where=view==='public'?"stage='published'":view==='mine'?'author=?':"stage IN ('pending','published')"
  const sql="SELECT * FROM research_notes WHERE "+where+" ORDER BY (stage='pending') DESC,changed DESC,id LIMIT 9 OFFSET ?"
  const rows=await db.prepare(sql).bind(...(view==='mine'?[user!.userId,skip]:[skip])).all<Row>()
  return send({...who,items:rows.results.slice(0,8).map(row=>pack(row,view!=='public')),more:rows.results.length>8})
 }
 if(!user)return fail('Sign in before submitting a note.',401)
 if(req.method!=='POST'||req.headers.get('x-mathforge')!=='research'||req.headers.get('content-type')?.split(';')[0]!=='application/json'||req.headers.get('sec-fetch-site')==='cross-site')return fail('Use the research workspace.',403)
 if(Number(req.headers.get('content-length'))>36000)return fail('Note too large.',413)
 const raw=await req.text()
 if(raw.length>36000)return fail('Note too large.',413)
 let data
 try{data=JSON.parse(raw)}catch{return fail('Invalid JSON.')}
 if(!data||typeof data!=='object')return fail('Invalid request.')
 const {action,id,version}=data
 if(typeof id!=='string'||!valid(id))return fail('Invalid note id.')
 const now=Date.now()
 if(action==='submit'){
  if(data.permission!==true)return fail('Confirm that the whole note may be shared.')
  let body
  try{body=JSON.stringify(cleanNote(data.note))}catch(err){return fail((err as Error).message)}
  const create=await db.prepare("INSERT OR IGNORE INTO research_notes (id,author,stage,body,version,changed) SELECT ?,?,'pending',?,1,? WHERE (SELECT count(*) FROM research_notes WHERE author=? AND stage='pending') < 20").bind(id,user.userId,body,now,user.userId).run()
  if(!create.meta.changes){
   const old=await read(id)
   if(old?.author===user.userId&&old.body===body&&old.stage==='pending')return send({id,stage:old.stage})
   if(old)return stale()
   return fail('You have 20 notes pending. Wait for review or withdraw one.',429)
  }
  return send({id,stage:'pending'},201)
 }
 const old=await read(id)
 if(!old||(!editor&&old.author!==user.userId))return missing()
 if(old.version!==version)return stale()
 if(action==='withdraw'&&old.author===user.userId){
  const r=await db.prepare('DELETE FROM research_notes WHERE id=? AND author=? AND version=?').bind(id,user.userId,version).run()
  return r.meta.changes?send({removed:true}):stale()
 }
 if(!editor||old.stage==='changes'||old.author===user.userId)return fail('Independent editor review required.',403)
 const msg=data.feedback
 if(typeof msg!=='string'||msg.length>1200)return fail('Check the length of the review.')
 if(action==='publish'&&(data.checked!==true||old.stage!=='pending'))return fail('Check the mathematical scope and disclosure first.')
 if(action==='return'&&!msg.trim())return fail('Tell the author what to reconsider.')
 if(action!=='publish'&&action!=='return')return fail('Unknown action.')
 const stage=action==='publish'?'published':'changes'
 const write=await db.prepare('UPDATE research_notes SET stage=?,feedback=?,version=version+1,changed=? WHERE id=? AND version=?').bind(stage,msg.trim(),now,id,version).run()
 return write.meta.changes?send({id,stage}):stale()
}
