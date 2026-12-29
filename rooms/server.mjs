import http from 'node:http'
import {readFile} from 'node:fs/promises'
import {randomBytes} from 'node:crypto'
import handler from '../api/rooms.mjs'
process.env.ROOM_DB||='rooms.sqlite'
if(!process.env.ROOM_ADMIN)console.log('Temporary staff key',process.env.ROOM_ADMIN=randomBytes(20).toString('hex'))
const port=process.env.PORT||3000
http.createServer(async(req,res)=>{
 try{
 const path=new URL(req.url,'http://localhost').pathname
 if(path==='/api/rooms'){
  let s='';req.setEncoding('utf8');for await(const part of req){s+=part;if(s.length>350000)throw Error()}
  req.body=JSON.parse(s);res.status=x=>{res.statusCode=x;return res};res.json=x=>{res.setHeader('content-type','application/json');res.end(JSON.stringify(x))}
  return await handler(req,res)
 }
 const f=path==='/'?'index.html':path.slice(1)
 if(!/^[\w./-]+$/.test(f)||f.includes('..')||f.startsWith('/'))throw Error()
 const data=await readFile(new URL('../site/'+f,import.meta.url))
 res.setHeader('Content-Type',({'html':'text/html','js':'text/javascript','mjs':'text/javascript','css':'text/css','svg':'image/svg+xml','mp4':'video/mp4','json':'application/json'})[f.split('.').pop()]||'application/octet-stream')
 res.end(data)
 }catch{res.writeHead(404);res.end('Unavailable')}
}).listen(port,process.env.HOST||'127.0.0.1',()=>console.log('http://localhost:'+port+'/rooms.html'))
