import {topics,defaults,result} from './math.mjs'
const $=id=>document.getElementById(id),esc=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
let t=0,r,token='',draft,rev,parent=0,busy=false,dirty=false
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i)).join('')
const btn=(a,label,x='')=>'<button data-act="'+a+'" data-x="'+esc(x)+'">'+esc(label)+'</button>'
const art=i=>'<svg viewBox="0 0 180 90" aria-hidden="true">'+[
 arr(9,j=>'<rect rx="3" x="'+(52+j%3*27)+'" y="'+(6+Math.floor(j/3)*27)+'" width="24" height="24" fill="'+(84>>j&1?'#11635a':'#cdded8')+'"/>'),
 arr(5,j=>arr(j+1,k=>'<circle cx="'+(90+(k-j/2)*22)+'" cy="'+(10+17*j)+'" r="6" fill="'+(j%2===k?'#bc4933':'#a0bbb3')+'"/>')),
 '<g text-anchor="middle" font-family="Georgia" font-size="29" fill="#11635a"><text x="90" y="33">a² + b²</text><path d="M30 44H150" stroke="#11635a"/><text x="90" y="74">ab + 1</text></g>'
][i]+'</svg>'
function choose(i){
 t=i;$('choices').innerHTML=topics.map((name,j)=>'<button aria-pressed="'+(i===j)+'" data-act="choose" data-x="'+j+'">'+art(j)+'<small>0'+(j+1)+' / '+['RANK','PATHS','DIVISIBILITY'][j]+'</small><b>'+name+'</b>'+['Explain six exceptional masks.','Find a guarantee for every coloring.','Investigate integer quotients.'][j]+'</button>').join('')
}
choose(0)
$('invite').value=location.hash.slice(1,11)
function warn(e){$('message').textContent=e.message||String(e)}
async function api(action,data={},auth=token){
 const res=await fetch('/api/rooms',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({action,code:r?.code,token:auth,rev,...data})})
 if(res.status===404||!res.headers.get('content-type')?.includes('application/json'))throw Error('Rooms API unavailable. See Hosting this edition.')
 const out=await res.json();if(out.error)throw Error(out.error);return out
}
function reset(v=r.v){draft=structuredClone(v);rev=r.rev;dirty=false;draw()}
function score(){
 try{$('score').textContent=result(r.t,draft)}catch(e){$('score').textContent=e.message}
 $('state').textContent='Shared v'+r.rev+' · '+result(r.t,r.v)+(r.rev!==rev?' · New version available. Reset before sharing.':dirty?' · Private preview':'')
}
function draw(){
 const cell=(i,j,on)=>'<button aria-label="Row '+(i+1)+' column '+(j+1)+'" aria-pressed="'+!!on+'" class="'+(on?'on':'')+'" data-act="cell" data-x="'+i+','+j+'"></button>'
 $('board').innerHTML=[
 '<p>Toggle squares to minimize W, the sum of two matrix ranks. The second mask stays at the top left with weight 2²². <a href="/#research/challenge" target="_blank">Read the rank rules</a>.</p><div class="mask">'+arr(3,i=>'<div>'+arr(3,j=>cell(i,j,draft>>(i*3+j)&1))+'</div>')+'</div>',
 '<p>Place one red dot per row. A path starts at the top and moves to either child. How small can you make the best possible score?</p>'+(r.t===1?draft.map((x,i)=>'<div>'+arr(i+1,j=>cell(i,j,j===x))+'</div>').join('')+btn('less','− row')+btn('more','+ row'):''),
 '<p>If (a² + b²)/(ab + 1) is an integer, must it be a square? Keep b fixed and compare the roots in a.</p>'+['a','b'].map((k,i)=>'<label>'+k+'<input type="number" min="1" max="10000" value="'+Number(draft[i])+'" data-n="'+i+'"></label>').join('')
 ][r.t];score()
}
$('board').oninput=e=>{draft[e.target.dataset.n]=Number(e.target.value);dirty=true;score()}
function render(next){
 const old=r;r=next;$('work').hidden=false;$('lobby').hidden=true;$('leave').hidden=false;$('panels').hidden=!!r.pending
 if(r.pending){$('team').textContent=r.who+' · Waiting for mentor admission. Stay on this page.';return}
 const h=r.host
 $('team').innerHTML='<small>'+esc(r.school)+' / '+r.who+' / '+(r.live?'LIVE':'PAUSED')+'</small><h2>'+topics[r.t]+'</h2>'+ (h?'Invite code <b>'+r.code+'</b> '+btn('open',r.open?'Pause':'Resume')+btn('list',r.listed?'Unlist':'List for matching'):'')+
 r.people.map(x=>'<div>'+x.alias+(x.pending?' · waiting':x.muted?' · read only':'')+(h?(x.pending?btn('admit','Admit',x.uid):btn('mute',x.muted?'Unmute':'Mute',x.uid))+btn('remove','Remove',x.uid):'')+'</div>').join('')+
 r.flags.map(i=>'<div>Reported #'+i+btn('resolve','Reviewed',i)+'</div>').join('')
 if(!old||old.pending||old.rev!==r.rev&&!dirty&&!$('note').value)reset();else score()
 $('fork').innerHTML=h?btn('fork','Fork into a private room'):''
 $('history').innerHTML=r.history.slice().reverse().map(x=>'<div>'+new Date(x.time).toLocaleTimeString()+' · '+x.who+' · '+esc(x.action)+(x.v?' '+esc(JSON.stringify(x.v)):'')+'</div>').join('')
 const branch=(p,d)=>r.notes.filter(n=>n.parent===p).map(n=>'<div class="entry '+(n.id===r.pin?'pin':'')+'" style="margin-left:'+Math.min(5,d)*10+'px"><small>#'+n.id+' '+esc(n.kind)+' · '+n.by+(n.parent?' ↳ #'+n.parent:'')+'</small><p>'+esc(n.text)+'</p>'+esc(result(r.t,n.v))+'<div>'+btn('reply','Reply',n.id)+btn('load','Load snapshot',n.id)+(n.hidden?'':h?btn('pin',n.id===r.pin?'Unpin':'Pin',n.id)+btn('hide','Remove text',n.id):btn('flag','Report',n.id))+'</div></div>'+branch(n.id,d+1)).join('')
 $('tree').innerHTML=(r.pin?'<b>Pinned #'+r.pin+'</b>':'')+branch(0,0)
}
function archive(){return {format:'MathForge.Room.1',t:r.t,v:r.v,notes:r.notes}}
function download(report){
 const data=report?['MathForge | '+topics[r.t],new Date().toISOString(),'Working notes. No proof has been independently verified.','Shared board '+JSON.stringify(r.v)+' · '+result(r.t,r.v),...r.notes.map(n=>'#'+n.id+' '+n.kind+' by '+n.by+' · parent '+(n.parent||'root')+' · '+new Date(n.time).toISOString()+'\n'+n.text+'\n'+JSON.stringify(n.v)+' · '+result(r.t,n.v)),'Activity (latest 300)',...r.history.map(x=>new Date(x.time).toISOString()+' '+x.who+' '+x.action+' '+JSON.stringify(x.v??''))].join('\n\n'):JSON.stringify(archive(),null,2)
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([data],{type:'text/plain'}));a.download='MathForge-'+r.code+(report?'.txt':'.json');a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
async function desk(){
 const d=await api('desk',{},$('staff').value)
 $('faculty').hidden=false
 $('manage').innerHTML=d.rooms.map(x=>'<div>'+esc(x.school)+' · '+topics[x.t]+btn('enter',x.code,x.code)+btn('delete','Delete',x.code)+'</div>').join('')+(d.admin?'<label>School or group<input id="school" maxlength="50"></label>'+btn('mentor','Issue mentor key')+d.mentors.map(m=>'<div>'+esc(m.school)+' '+m.id+btn('revoke','Revoke',m.id)+'</div>').join(''):'')
}
function enter(out,k){
 token=out.secret||k;r=null;parent=0;dirty=false;$('parent').textContent=$('hint').textContent=$('note').value=''
 sessionStorage.setItem('mf-room',JSON.stringify([out.room.code,token]))
 render(out.room);scrollTo(0,0)
}
async function run(a,x){
 if(busy){if(a!=='sync')warn('Wait for synchronization, then try again.');return}
 busy=true
 try{
 if(a!=='sync')warn('')
 const k=$('staff').value,i=Number(x)
 if(a==='leave'){sessionStorage.removeItem('mf-room');location.replace(location.pathname+'?lobby='+Date.now());return}
 if(a==='choose')return choose(i)
 if(a==='desk')return await desk()
 if(a==='delete'||a==='mentor'||a==='revoke'){
  if(a==='delete'&&!confirm('Permanently delete this room and all entries?'))return
  const out=await api(a,{code:x,uid:x,school:$('school')?.value},k)
  $('secret').textContent=out.secret?'Copy once · '+out.secret:'';return await desk()
 }
 if(a==='enter'||a==='create'||a==='match'||a==='join'||a==='fork'||a==='import'){
  const auth=['match','join'].includes(a)?'':a==='fork'?token:k
  let payload={t,code:a==='enter'?x:$('invite').value.trim()}
  if(a==='fork')payload=archive()
  if(a==='import'){
   if(x.size>350000)throw Error('Archive too large')
   const d=JSON.parse(await x.text());if(d.format!=='MathForge.Room.1')throw Error('Invalid archive')
   payload={t:d.t,v:d.v,notes:d.notes}
  }
  return enter(await api(a==='enter'?'sync':['import','fork'].includes(a)?'create':a,payload,auth),auth)
 }
 if(a==='download'||a==='report')return download(a==='report')
 if(a==='reply'){parent=i;$('parent').innerHTML=i?'Reply to #'+i+btn('reply','Cancel',0):'';$('note').focus();return}
 if(a==='symbol'){const el=$('note');el.setRangeText(x,el.selectionStart,el.selectionEnd,'end');el.focus();return}
 if(a==='reset')return reset()
 if(['cell','more','less','load'].includes(a)){
  if(a==='load'){draft=structuredClone(r.notes[i-1].v);rev=r.rev}
  if(a==='cell'){const [j,l]=x.split(',').map(Number);if(r.t===0)draft^=1<<(j*3+l);else draft[j]=l}
  if(a==='more'&&draft.length<12)draft.push(0)
  if(a==='less'&&draft.length>2)draft.pop()
  dirty=true;return draw()
 }
 if(a==='post'&&dirty)throw Error('Share or reset your preview before attaching the board.')
 const out=await api(a==='commit'?'board':a,{uid:x,index:i,mode:x,...(a==='commit'?{v:draft}:a==='post'?{parent,text:$('note').value,kind:$('kind').value}:{})})
 if(a==='post'){parent=0;$('parent').textContent=$('note').value=''}
 if(a==='commit'){dirty=false;rev=out.room.rev;draft=structuredClone(out.room.v);draw()}
 if(a==='flag')warn('Report sent to your mentor.')
 if(a==='coach')$('hint').textContent=out.source+' · '+out.prompt
 if(a==='sync'&&$('message').textContent==='Connection interrupted. Reconnecting…')warn('')
 if(JSON.stringify(out.room)!==JSON.stringify(r))render(out.room)
 }catch(e){
 if(a==='sync'&&e.message==='Access denied'){sessionStorage.removeItem('mf-room');r=null;$('work').hidden=true;$('lobby').hidden=false;warn('Your room access has ended.')}
 else warn(a==='sync'?'Connection interrupted. Reconnecting…':e)
 }finally{busy=false}
}
$('symbols').innerHTML=[...'∀∃∈≤≥≠⇒∑√²³₁₂π'].map(x=>btn('symbol',x,x)).join('')
$('modes').innerHTML=['Guide','Skeptic','Experiment','Review'].map(x=>btn('coach',x,x)).join('')
document.onclick=e=>{const b=e.target.closest('button');if(b)run(b.dataset.act||b.id,b.dataset.x)}
$('file').onchange=e=>{if(e.target.files[0])run('import',e.target.files[0])}
const saved=JSON.parse(sessionStorage.getItem('mf-room')||'null')
if(saved&&!location.hash){token=saved[1];try{enter(await api('sync',{code:saved[0]}),token)}catch{sessionStorage.removeItem('mf-room')}}
setInterval(()=>{if(r&&!busy)run('sync')},2000)
