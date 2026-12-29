// The discovery map, shared navigation and notebook. The labs keep their own state.
;(()=>{
'use strict'
const el=id=>document.getElementById(id), main=el('mfpage'),head=el('mfhead'),end=el('mfend'),context=el('mfcontext')
const live=el('openlab').dataset.mode==='live'
const esc=t=>String(t??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]))
const read=(k,otherwise={})=>{try{return JSON.parse(localStorage.getItem(k))??otherwise}catch{return otherwise}}
const paths={
 book:'M12 6C9 3 4 4 2 4v15c3-1 7-1 10 1 3-2 7-2 10-1V4c-4-1-7 0-10 2v14',
 grid:'M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z',
 shuffle:'M20 10a8 8 0 0 0-14-3L3 10m0-6v6h6m-5 4a8 8 0 0 0 14 3l3-3m0 6v-6h-6',
 pen:'m4 15 12-12q1-1 2 0l3 3q1 1 0 2L9 20l-6 1zM14 5l5 5M13 21h8',
 scope:'M20 12a8 8 0 1 1-16 0 8 8 0 1 1 16 0M3 12h6m6 0h6M12 3v6m0 6v6',
 archive:'M3 4h18v5H3zM5 9v11h14V9M10 13h4',
 layers:'M12 2 1 8l11 6 11-6zM2 13l10 5 10-5M2 17l10 5 10-5',
 lock:'M5 10h14v11H5zM8 10V7a4 4 0 0 1 8 0v3m-4 4v3',
 eye:'M1 12Q12-4 23 12 12 28 1 12Zm14 0a3 3 0 1 1-6 0 3 3 0 1 1 6 0',
 flag:'M5 22V3m0 1c4-4 10 4 15 0v10c-6 4-9-3-15 0'
}
const icon=id=>`<svg class="mi" width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.75" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="${paths[id]}"/></svg>`
const brand=`<a class="mfbrand" href="#home" aria-label="MathForge home"><svg viewBox="0 0 40 38" width="34" aria-hidden="true"><path d="M2 33 18 4h7L9 33zM13 33 27 8l4 7-10 18z" fill="#086552"/><path d="m25 33 8-14 7 14z" fill="#df7941"/></svg>MathForge</a>`
const a=(id,name,css='',active=false)=>`<a href="#${id}" class="${css}"${active?' aria-current="page"':''}>${name}</a>`
const levels=['Foundations','Olympiad','Undergraduate','Research']
const routes=['start','balance','compression','circlecore']
const topics=['Shared labels','Find the minimum','Compress a tensor','CircleCore']
const captions=['Count what two teams need to share.','Find a minimum and prove it holds.','Explore rank through a grid of labels.','Choose a project and explore an open question.']
const palette=['#096450','#ae5025','#4757a6','#126282']
const loop=(n,f)=>Array.from({length:n},(_,i)=>f(i)).join('')
const dot=(x,y,r,c,b='none',w=1.4)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}" stroke="${b}" stroke-width="${w}"/>`
const path=(d,s,w=1.5,fill='none',extra='')=>`<path d="${d}" stroke="${s}" stroke-width="${w}" fill="${fill}" ${extra}/>`
const line=(x,y,u,v,c,s=1,attr='')=>path(`M${x} ${y}L${u} ${v}`,c,s,'none',attr)
const text=(x,y,t,c,size=13)=>`<text x="${x}" y="${y}" fill="${c}" text-anchor="middle" font-size="${size}" font-family="MFS,serif" font-style="italic">${t}</text>`
const svg=(body,view='0 0 276 152')=>`<svg class="figure" viewBox="${view}" aria-hidden="true" fill="none" stroke-linecap="round" stroke-linejoin="round">${body}</svg>`
const dash='stroke-dasharray="4 5"', ink='#15463e'
function drawing(i,n=0){
 const c=palette[i]
 if(i===0){
  const all=n%2
  const p=[[83,29],[193,29],[193,123],[83,123]]
  const green='#13745c',orange='#df703a',blue='#32629a'
  return svg(line(138,6,138,146,'#689b87',1.2,dash)+(all?line(57,76,219,76,'#689b87',1.2,dash):'')+
   loop(4,j=>{const [x,y]=p[j],[u,v]=p[(j+1)%4],shared=all||!(j%2),color=shared?orange:green
    return line(x,y,u,v,color,2.5)+dot((x+u)/2,(y+v)/2,11,'#fff',color,1.4)+text((x+u)/2,(y+v)/2+4,(j+(n>>1))%2,ink,13)})+
   loop(4,j=>{const [x,y]=p[j],col=(all?j%2:j===1||j===2)?blue:green
    return dot(x,y,14,col,'#ffffff',2)+text(x,y+5,'1234'[j],'white',14)}))
 }
 if(i===1){
  const f=k=>32/k+2*k, pt=k=>[28+k*25,125-(f(k)-14)*5.1], chosen=[4,2,6,3][n%4], [x,y]=pt(chosen)
  const gold='#c15b2d'
  return svg(loop(4,j=>line(35,29+j*31,244,29+j*31,'#ddbaa1',.75,dash))+
   line(35,15,35,128,c,1.35)+line(29,125,246,125,c,1.35)+
   loop(8,j=>{const [u,v]=pt(j+1);return line(u,125,u,v,'#ebb68c',9)})+
   path('M'+loop(148,j=>pt(1+j/20).join(' ')+' '),gold,2.6)+
   loop(8,j=>dot(...pt(j+1),2.8,'white',gold))+line(x,125,x,y,c,1.75)+dot(x,y,9,'#ffdbaf',gold,1)+dot(x,y,4,gold)+
   text(x,143,chosen,c)+text(160,38,'32/k + 2k',c,18)+text(252,129,'k',c))
 }
 if(i===2){
  const pt=(x,y,z)=>[138+(x-y)*17,11+(x+y)*8+z*19]
  return svg([2,1,0].map(z=>loop(25,j=>{
    const x=j%5,y=Math.floor(j/5),on=(x-y+5+z)%5<n+1
    return path('M'+[pt(x,y,z),pt(x+1,y,z),pt(x+1,y+1,z),pt(x,y+1,z)].map(t=>t.join(' ')).join('L')+'Z','#666ab0',.85,on?['#666bc9','#6487d6','#6884bf'][z]:'#fbfaff','fill-opacity="'+(on?.98:.74)+'"')
  })+(!z?'':[[0,5],[5,0],[5,5],[0,0]].map(([x,y])=>line(...pt(x,y,z-1),...pt(x,y,z),c,1,dash)).join(''))).join(''))
 }
 let alpha=[.9,.43,1.25,.69][n%4], r=[96,117,78,108][n%4],x=78+Math.cos(alpha)*r,y=130-Math.sin(alpha)*r
 return svg(loop(6,j=>line(49,20+j*22,227,20+j*22,'#b9d5de',.75)+line(78+j*22,10,78+j*22,140,'#b9d5de',.75))+
  path('M78 20 A110 110 0 0 1 188 130H78Z','none',0,'#95c9df65')+
  path('M78 20 A110 110 0 0 1 188 130L78 20Z','none',0,'#79afd580')+
  line(56,130,226,130,c,1.35)+line(78,141,78,9,c,1.35)+
  path('M78 20A110 110 0 0 1 188 130',c,2.3)+line(69,11,199,141,'#c36a29',1.8,dash)+
  line(x,130,x,y,c,1,dash)+line(x,y,78,y,c,1,dash)+line(78,130,x,y,c,1.8)+
  dot(x,y,6.5,'#e4743b','#fff',2)+text(235,135,'u',c,15)+text(87,13,'v',c,14)+text(66,25,'2',c,12)+text(184,144,'2',c,11))
}
const motif=(mask)=>`<span class="mmask">${loop(9,j=>`<i class="${mask>>j&1?'on':''}"></i>`)}</span>`
const caseStudy=()=>`<section class="focuscall"><div><span class="mfeyebrow">Featured project</span><h2>CircleCore <i>·</i> An unfinished proof</h2><p>Six patterns tie for the lowest score. We’ve shown three. Can you find the others and explain why?</p>${a('research/challenge','Try the challenge','mact pale')} ${a('research/home','All research projects','mbare')}</div><div class="mshow" aria-hidden="true">${[84,161,273].map(motif).join('')}</div></section>`
const rankPairs='19282928292929282927282728282928272929262828292929282928282929282726282929282929292828282929292929282928292929292929292929292928292728272828292929282928292929262828282427272728292929272729292628242728282727282927272929292928292729272928292929282928292929282729292628282926282828242727272929292928292929282929292729282926242828282828282828292927282929282829282829292929282929272929292929282928282929282929292727292928292929272928292929292928292929282827282929292928282929292927272829272929272928292929292928282928272628292928292628242728282727262428282828282828282728292929292929282929292929282927292929282928282829292829292928272929292929292928282829292928292727292929292828292927282929282829292929272728292729292928292929282929292929282929272729292829292928292928292929282928292929282927292729282928282928282929292829272929272928282828292928292928292927272929282929292929292929292929282928292929292929292929292929282928292929292829292729292929292929292828292928272929292929292929282929282929292928292829292929292929292929'
const keyP='mathforge:patterns:v1'
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
function measure(n,m){
 const rows=seq(n,()=>0),cols=rows.slice()
 let cells=0
 for(let j=0;j<n*n;j++)if(m>>j&1){rows[Math.floor(j/n)]++;cols[j%n]++;cells++}
 const pairs=v=>v.reduce((s,x)=>s+x*(x-1)/2,0)
 const R=pairs(rows),C=pairs(cols),D=R+C
 const ranks=n===3&&m?rankPairs.slice(2*m-2,2*m):null
 return {n,m,rows,cols,cells,R,C,D,ranks,W:ranks?+ranks[0]+ +ranks[1]:null}
}
const allP=seq(511,i=>measure(3,i+1))
let pn=3,pm=81
const compactP=(m,n)=>'<span class="pmini" style="--n:'+n+'">'+seq(n*n,j=>'<i class="'+(m>>j&1?'on':'')+'"></i>').join('')+'</span>'
function foundView(){
 if(pn!==3)return ''
 const found=window.MFOpen.data().arrangements
 return '<div class="pfound"><div class="pbar"><span>Known arrangements</span><b>'+found.length+' / 6</b></div><div class="pslots">'+seq(6,i=>found[i]?pbutton(compactP(found[i],3)+'<span>Open '+found[i]+'</span>','load',found[i]):'<span>·</span>').join('')+'</div>'+(found.length===6?'<a href="#research/challenge">All six found · Explain the score →</a>':'')+'</div>'
}
const seedP=n=>seq(n,i=>1<<(i*n+n-1-i)).reduce((a,b)=>a+b)
const pbutton=(label,k,x='')=>'<button type="button" data-p="'+k+'" data-x="'+x+'">'+label+'</button>'
function boardP(full){
 const {cells,rows,cols,R,C,D,ranks,W}=measure(pn,pm)
 const dot=(v)=>'<span class="'+(v>1?'dup':'')+'">'+v+'</span>'
 return '<div class="pboard"><div class="pbar"><b>Board '+pm+'</b><span>'+cells+' selected</span></div><div class="pgrid" style="--n:'+pn+'">'+rows.map((count,i)=>cols.map((_,j)=>{
 const k=i*pn+j,on=!!(pm>>k&1)
 return '<button type="button" data-p="cell" data-x="'+k+'" aria-pressed="'+on+'" aria-label="Row '+(i+1)+', column '+(j+1)+'" class="'+(on?'on':'')+'">'+(on&&(count>1||cols[j]>1)?'<i></i>':'')+'</button>'
 }).join('')+dot(count)).join('')+cols.map(dot).join('')+'</div><div class="pbar">'+pbutton('Reset','reset')+pbutton('Shuffle','random')+pbutton('Clear','clear')+'</div></div>'+
 '<div class="pstats">'+[['Row pairs',R],['Column pairs',C],['Total D',D]].map(([l,v])=>'<div>'+l+'<strong>'+v+'</strong></div>').join('')+'</div>'+
 '<div class="pstatus" aria-live="polite">'+(cells===pn&&!D?'One per row and column. A permutation!':D?'Shared rows or columns are marked in gold.':cells?'No collisions. Can you fill every row?':'Select a square to start.')+(ranks&&full?'<br>Rank cost W = '+ranks[0]+' + '+ranks[1]+' = '+W:'')+'</div>'+foundView()
}
function pHero(){
 return `<section class="phero"><div><div class="pkicker">MATHFORGE &nbsp; / &nbsp; EXPERIMENTAL MATHEMATICS</div><h1>Discover mathematics <em>by doing it.</em></h1>
 <p>Move a square, test a conjecture and build a proof. Or bring a question of your own.</p>
 <div class="pchallenge"><b>Try this first</b><p>Toggle squares to leave three selected, one in each row and column. Can you find every arrangement?</p></div>
 <div class="pactions"><a class="pgo" href="#patterns">Investigate the pattern →</a><a href="#contribute">Build a lesson</a></div><a class="jr-home" href="#journal">My Research Journal · Why did two squares score differently? →</a></div>
 <div class="pframe"><div id="pdisplay">${boardP(false)}</div></div></section>`
}
const questions=['Same number of cells ⇒ same rank cost','Same number of cells and same D ⇒ same rank cost','Among three-cell boards, fewer collisions ⇒ strictly lower rank cost','W = 6 exactly when there are three cells and D = 0']
function testP(i){
 const pairs=allP.filter(t=>i!==2||t.cells===3)
 let count=0
 for(const a of pairs){
 if(i===3){count++;if((a.W===6)!==(a.cells===3&&a.D===0))return [a]}
 else for(const b of pairs){
 if(a.cells!==b.cells||(i===2?a.D>=b.D:a.m>=b.m)||(i===1&&a.D!==b.D))continue
 count++
 if(i===2?a.W>=b.W:a.W!==b.W)return [a,b]
 }}
 return count
}
let activeTest=null,patternMemo='',selectedClaim=0
const nonempty3=t=>t.n===3&&Number.isInteger(t.m)&&t.m>0&&t.m<512
const noteBoards=x=>x.search?.boards?.length?x.search.boards:[x]
const noteLabel=t=>t.n+' × '+t.n+' · Board '+t.m+' · '+t.cells+' selected · D = '+t.D+(t.W?' · W = '+t.ranks[0]+' + '+t.ranks[1]+' = '+t.W:'')
const noteCaption=x=>x.search?.boards?.length?'Counterexample · '+x.search.boards.map(t=>'#'+t.m).join(' and '):x.search?'All '+x.search.checks+' checks passed':'Board '+x.m
function evidenceText(x){
 const out=[]
 if(!x.search&&x.claim)out.push('Selected conjecture (no search attached): '+x.claim)
 if(x.search)out.push('Tested claim: '+x.claim, x.search.boards.length?'Counterexample':'All '+x.search.checks+' checks passed in this finite test.')
 if(noteBoards(x).every(nonempty3))out.push('Second mask 1 (upper left), weight 2²².')
 out.push(...noteBoards(x).map(noteLabel))
 return out.join('\n')
}
function observationDraft(x){
 const first=noteBoards(x)[0]
 if(!nonempty3(first))return
 const counter=!!x.search?.boards.length
 window.MFOpen.fromPattern({
  p:{d:3,step:2,w:first.m,z:1,c:4194304},
  kind:counter?'Counterexample to a local claim':'Observation',
  claim:counter?'These boards refute the claim “'+x.claim+'”.':x.search?'In the fixed search over 511 boards, the following held. '+x.claim:'',
  reason:evidenceText(x)+'\n\n'+x.text,gap:'',credit:'',tools:''
 })
}
function newTest(index){
 const result=testP(index)
 return {index,claim:questions[index],domain:{d:3,z:1,c:4194304,nonempty:true},boards:Array.isArray(result)?result:[],checks:typeof result==='number'?result:null}
}
function showSearch(){
 const view=el('panswer')
 if(!view)return
 const a=activeTest
 view.innerHTML=!a?'':(a.boards.length?'<p>Counterexample found. Select either board to inspect it.</p>'+a.boards.map(t=>pbutton(compactP(t.m,3)+'<b>#'+t.m+' · D = '+t.D+' · W = '+t.W+'</b>','inspect',t.m)).join(''):'<p>All '+a.checks+' checks passed in this finite search. Would the same rule survive a different weight?</p>')+
 '<p>'+pbutton('Clear result','dismiss')+(a.index===1?' <a class="jr-link" href="#journal">What did D miss? →</a>':'')+'</p>'
 el('pattach').textContent=a?.boards.length?'Saving the claim and both results · '+a.boards.map(t=>'#'+t.m+' (W = '+t.W+')').join(' and '):a?'Saving the result for all '+a.checks+' boards with example #'+pm+'.':'Saving the current board · #'+pm
}
function pNotes(){
 return read(keyP,[]).map((x,i)=>{
  const boards=noteBoards(x)
  return '<article class="pn-entry"><div><strong>'+esc(noteCaption(x))+'</strong> <small>· '+esc(String(x.date||'').slice(0,10))+'</small>'+
   (x.claim?'<p>'+(x.search?'Tested claim':'Selected conjecture · no search attached')+' · '+esc(x.claim)+'</p>':'')+
   '<div class="pn-samples">'+boards.map(t=>'<div>'+compactP(t.m,t.n)+'<b>'+esc(noteLabel(t))+'</b></div>').join('')+'</div><p>'+esc(x.text)+'</p>'+
   pbutton(x.search?'Replay search':'Restore','restore',i)+pbutton('Journal entry','reflect',i)+
   (boards.every(nonempty3)?pbutton('Use in research note','draft',i):'')+'</div></article>'
 }).join('')||'<p>No observations yet. Save a prediction or a failed idea.</p>'
}
function labP(){
 return `<div class="plab"><div class="pkicker">RESEARCH NOTEBOOK &nbsp; / &nbsp; 01</div><h1>From binary patterns to permutations</h1>
 <p>Can counting pairs predict a matrix rank? Begin with a grid. Follow the argument as far as you can, then leave a question for the next person.</p>
 <div class="pcolumns"><div class="pframe"><div class="psizes">${[2,3,4,5].map(n=>pbutton(n+' × '+n,'size',n)).join('')}</div><div id="pdisplay">${boardP(true)}</div><div id="pdeep"></div></div>
 <div><section><div class="pkicker">01 &nbsp; COUNT</div><h2>When do two squares collide?</h2>
 <p>Count each pair in the same row or column once. Three squares in one row make three pairs. Adding all row and column pairs gives D.</p>
 <div class="peq">D = ∑ rᵢ(rᵢ − 1)/2 + ∑ cⱼ(cⱼ − 1)/2</div>
 <p>Here rᵢ counts selected cells in row i and cⱼ counts them in column j. Try clearing the board. Is D = 0 enough to guarantee a permutation?</p>
 <details><summary>Proof exercise · no matrix theory needed</summary><p>Prove both directions. An n × n board is a permutation matrix exactly when it has n selected cells and D = 0. Then match the boards to permutations and count them. Write your reasoning before opening the hint.</p><details><summary>Hint</summary><p>How many columns remain available after you choose the first row? Repeat for each row. Explain why you never count a board twice.</p></details></details></section>
 <section><div class="pkicker">02 &nbsp; LEARN</div><h2>What does the score measure?</h2><p>The rank of a matrix counts its independent columns. In this model, W adds the ranks of two matrices made from the same board. The rank table covers nonempty 3 × 3 boards only. Larger boards test counting rules.</p>
 <details><summary>See the matrix construction</summary><p>Read the grid row by row into a column x. Let e mark only the top-left cell. Form A = xxᵀ + 2²²eeᵀ. The outer product xxᵀ has entries xᵢxⱼ. Each column is a multiple of x.</p><p>Index rows and columns by pairs. Set V[(i,j),(k,l)] = I[(i,j),(k,l)] − A[(i,l),(k,j)]. Then W = rank(A) + rank(V). The matrix inspector uses exact integer elimination.</p></details>
 <p>${pbutton('Board 84','load',84)} ${pbutton('Board 81','load',81)} Compare the two. Which rank changes?</p></section>
 <section><div class="pkicker">03 &nbsp; TEST</div><h2>Try to break a conjecture</h2><p>Choose a statement about the 511 nonempty 3 × 3 boards. Predict an outcome before running the search. The second mask is the top-left cell with weight 2²².</p>
 <select aria-label="Conjecture" id="pclaim">${questions.map((q,i)=>'<option value="'+i+'">'+q+'</option>').join('')}</select>
 ${pbutton('Search for a counterexample','test')}<div id="panswer" aria-live="polite"></div>
 <details><summary>See the full distribution</summary><div class="phist">${seq(6,i=>{const w=i+6,c=allP.filter(a=>a.W===w).length;return '<div><span>W = '+w+'</span><i style="width:'+c/294*100+'%"></i><b>'+c+'</b></div>'}).join('')}</div><p>Why is 7 missing? The count settles this finite case. A structural explanation remains a separate task.</p><a href="#research/challenge">Find all six minimizers →</a></details></section>
 <section><div class="pkicker">04 &nbsp; RECORD</div><h2>What changed your mind?</h2><p>Record a prediction, an argument or a gap. Notes stay in this browser. Use a saved observation to start a journal entry or a research draft.</p><div id="pattach" role="status"></div><textarea id="ptext" maxlength="1800" rows="4" placeholder="I expected … I tried … I still need to show …" aria-label="Observation"></textarea>
 ${pbutton('Save observation','save')}${pbutton('Export notes','export')}<p class="pn-info">Export notes saves a personal archive. For workshop import, choose Use in research note on a saved 3 × 3 experiment, then Export JSON.</p><div id="pnotice" role="status"></div><div id="pnotes">${pNotes()}</div></section>
 <section><div class="pkicker">FURTHER READING &nbsp; / &nbsp; AI-ASSISTED</div><h2>Where does the proof stop?</h2><p>AI helped design the collision measure, compute the rank table and prepare these questions. The counting exercises do not resolve the general tensor problems. Advanced derivations and Lean files were produced with AI.</p><a href="#journal">My Research Journal · the two-square proof →</a><br><a href="#research/circlecore">CircleCore · remaining case HighOverlapCore</a><br><a href="#frontier">Three-Cut · conditional bound using Directional72</a><br><a href="#participate">Contribute an explanation or lesson →</a></section></div></div></div>`
}
function refreshP(){
 const box=el('pdisplay');if(!box)return
 const focus=document.activeElement
 const full=!!el('pdeep')
 box.innerHTML=boardP(full)
 if(full){
 showSearch()
 document.querySelectorAll('[data-p="size"]').forEach(b=>b.setAttribute('aria-pressed',+b.dataset.x===pn))
 el('pdeep').innerHTML=pn===3&&pm?'<a href="#research/lab/2.3.'+pm+'.1.4194304">Inspect both matrices →</a>':'Rank inspector requires a nonempty 3 × 3 board.'
 }
 if(focus?.dataset.p==='cell')box.querySelector('[data-x="'+focus.dataset.x+'"]')?.focus({preventScroll:true})
}
main.addEventListener('input',e=>{if(e.target.id==='ptext')patternMemo=e.target.value})
main.addEventListener('change',e=>{
 if(e.target.id!=='pclaim')return
 selectedClaim=+e.target.value;activeTest=null;showSearch()
 el('pnotice').textContent=''
})
main.addEventListener('click',e=>{
 const b=e.target.closest('[data-p]');if(!b)return
 const k=b.dataset.p,j=+b.dataset.x
 if(['cell','clear','size','reset','random','load','dismiss'].includes(k))activeTest=null
 if(el('pnotice'))el('pnotice').textContent=''
 if(k==='cell'){
  pm^=1<<j
  const trial=measure(pn,pm)
  if(pn===3&&trial.cells===3&&!trial.D)window.MFOpen.rememberArrangement(pm)
 }
 if(k==='clear')pm=0
 if(k==='size'){pn=j;pm=pn===3?81:seedP(pn)}
 if(k==='reset')pm=pn===3?81:seedP(pn)
 if(k==='random')pm=1+Math.floor(Math.random()*(2**(pn*pn)-1))
 if(k==='load'||k==='inspect'){pn=3;pm=j}
 if(k==='test'){
  if(pn!==3)pm=81
  selectedClaim=+el('pclaim').value
  activeTest=newTest(selectedClaim)
  pn=3;pm=activeTest.boards[0]?.m??(pm>0&&pm<512?pm:81)
 }
 const logs=read(keyP,[])
 if(k==='save'){
  const text=el('ptext').value.trim()
  if(!text){el('pnotice').textContent='Write a note before saving.';return}
  const example=activeTest?.boards[0]||measure(pn,pm)
  const entry={...example,text,date:new Date().toISOString(),claim:activeTest?.claim||(nonempty3(example)?questions[selectedClaim]:''),search:activeTest}
  logs.unshift(entry)
  try{localStorage.setItem(keyP,JSON.stringify(logs))}catch{el('pnotice').textContent='Storage unavailable. Copy your note before leaving.';return}
  el('pnotes').innerHTML=pNotes();el('ptext').value=patternMemo=''
  el('pnotice').textContent='Saved to My Notebook · '+noteCaption(entry);return
 }
 if(k==='draft'){if(logs[j])observationDraft(logs[j]);return}
 if(k==='reflect'){
  const x=logs[j]
  if(x)window.MFJournal.attach(evidenceText(x)+'\nObservation: '+x.text)
  return
 }
 if(k==='restore'){
  const note=logs[j];if(!note)return
  pn=note.n;pm=note.m;selectedClaim=Math.max(0,questions.indexOf(note.claim))
  el('pclaim').value=selectedClaim;activeTest=note.search||null
 }
 if(k==='export'){
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify({format:'MathForge.Patterns.1',notes:logs},null,2)],{type:'application/json'}));a.download='MathForge-Patterns.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);return
 }
 refreshP()
 if(['restore','load','inspect'].includes(k)&&innerWidth<800)el('pdisplay').scrollIntoView({block:'center'})
})

// The two fixed-alternative profiles use integer hundredths.
const voterSets=[
 [[[40,60,80],[60,80,20],[40,60,50]],[[65,60,10],[65,60,10],[65,60,10]]],
 [[[90,60,20],[81,80,10],[81,80,10],[81,80,10]],[[0,100,50],[50,100,10],[0,50,100],[50,10,100]]]]
const ruleNames=['FPTP','Borda','Score'],abc='ABC'
const chalkData=[51.4647,54.9595,53.4484,50.8158,62.1083],areas=[2.5,2.8,3.1,3.4,3.7]
function ballots(pair,mask){
 const vectors=pair[0].map((row,i)=>pair[(mask>>i)&1][i])
 return ruleNames.map((_,r)=>{
 const totals=[0,1,2].map(j=>vectors.reduce((s,u)=>s+(r===2?u[j]:r===1?u.filter(x=>x<u[j]).length:Number(u[j]===Math.max(...u))),0))
 return {totals,w:totals.indexOf(Math.max(...totals))}
 })
}
const sizeOf=m=>m.toString(2).split('1').length-1
function election(pair){
 const base=ballots(pair,0),best=[null,null,null]
 for(let m=1;m<2**pair[0].length;m++)ballots(pair,m).forEach(({w},r)=>{
 if(w!==base[r].w&&(best[r]===null||sizeOf(m)<sizeOf(best[r])))best[r]=m
 })
 return {base,best,radii:best.map(m=>m===null?Infinity:sizeOf(m))}
}
// Proposition 2. Score is stored in hundredths, so tie checks are exact.
function gainProof(pair,r){
 const {totals,w}=ballots(pair,0)[r]
 const rows=totals.flatMap((t,c)=>{
  if(c===w)return []
  const gap=totals[w]-t
  const gains=pair[0].map((_,i)=>{
   const u=ballots(pair,1<<i)[r].totals
   return {i:i+1,g:u[c]-u[w]+gap}
  }).filter(x=>x.g>0).sort((x,y)=>y.g-x.g)
  let total=0,count=Infinity
  const sums=gains.map(({g},j)=>{
   total+=g
   if(!Number.isFinite(count)&&(c<w?total>=gap:total>gap))count=j+1
   return total
  })
  return [{w,c,gap,gains,sums,count}]
 })
 return {rows,radius:Math.min(...rows.map(x=>x.count))}
}
function fitArea(skip){
 // Solve normal equations on centered coordinates t=(area-3.1)/0.3.
 const mat=[0,1,2].map(i=>[0,1,2,3].map(j=>chalkData.reduce((z,y,k)=>k===skip?z:z+(k-2)**i*(j===3?y:(k-2)**j),0)))
 for(let i=0;i<3;i++){
 const q=mat[i][i];mat[i]=mat[i].map(x=>x/q)
 for(let k=0;k<3;k++)if(k!==i){const f=mat[k][i];mat[k]=mat[k].map((x,j)=>x-f*mat[i][j])}
 }
 const [c,b,a]=mat.map(r=>r[3])
 const val=x=>{const t=(x-3.1)/.3;return c+b*t+a*t*t}
 const candidates=[2.5,3.7]
 const vertex=3.1-.3*b/(2*a)
 if(a>0&&vertex>2.5&&vertex<3.7)candidates.push(vertex)
 return {val,min:candidates.sort((x,y)=>val(x)-val(y))[0],a:a/.09}
}
// End of measurement engines
let vs=structuredClone(voterSets[0]),vm=0,omit=-1
const hubURL='https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml'
const vbtn=(t,a,n=0)=>'<button type="button" data-ev="'+a+'" data-j="'+n+'">'+t+'</button>'
const originCards=()=>`<section class="ehub"><div class="pkicker">OPEN INVITATIONS &nbsp; / &nbsp; FROM MY RESEARCH</div><h2>What makes a good measure?</h2>
<p>In a team project, we tried to measure the annoyance of chalk on a board. Later, I asked how many ballots it takes to change an election. Both questions helped shape MathForge. Choose a measure, test it and tell me where it breaks.</p>
<div class="ecards"><a href="#voting"><small>01 &nbsp; / &nbsp; VOTING THEORY</small><svg viewBox="0 0 160 82" aria-hidden="true">${[1,2,3,3,2,1].map((v,i)=>'<rect x="'+(5+i*24+(i>=3?10:0))+'" y="'+(75-22*v)+'" width="18" height="'+22*v+'" rx="3" fill="'+['#086758','#de9040','#546da7'][i%3]+'"/>').join('')}</svg><strong>Can all six orders occur?</strong><span>Two profiles reverse the ranking. Construct a third. →</span></a>
<a href="#chalk"><small>02 &nbsp; / &nbsp; MATHEMATICAL MODELING</small><svg viewBox="0 0 160 82" aria-hidden="true"><path d="M6 52Q79 87 154 8" stroke="#985719" stroke-width="3" fill="none"/>${chalkData.map((y,i)=>'<circle cx="'+(7+36*i)+'" cy="'+(72-(y-50)*5)+'" r="5" fill="#123f38"/>').join('')}</svg><strong>Does the minimum move?</strong><span>Remove one measurement group. Does the best fit move? →</span></a></div></section>`
const evidenceKey='mf:investigations:1'
function storedEvidence(){const a=read(evidenceKey,[]);return Array.isArray(a)?a:[]}
function logEvidence(k){return storedEvidence().map((r,i)=>r.lab===k?'<div class="esaved"><b>'+esc(r.summary)+'</b><p>'+esc(r.note)+'</p>'+vbtn('Restore experiment','restore',i)+vbtn('Download record','download',i)+'</div>':'').join('')}
function invitation(k){
 const vote=k==='voting'
 return `<div class="evidence" id="eres" data-lab="${k}"><div class="pkicker"><a href="#research/home">RESEARCH</a> &nbsp; / &nbsp; ${vote?'VOTING THEORY · 2026':'TEAM RESEARCH · 2025'}</div>
 <h1>${vote?'Can all six orders occur?':'Where is the least annoying point?'}</h1>
 <p class="elead">${vote?'I wanted to know how many people would have to switch ballots to change the winner. My paper gives two elections in which the three rules reverse their order. Can you fill in the missing rankings?':'How much contact should chalk make with a board? Our team modeled wear and measured psychoacoustic annoyance. Now try a smaller question. Does one group of observations determine where a curve reaches its minimum?'}</p>
 <div class="einquiry"><b>${vote?'Conjecture to test':'Prediction to challenge'}</b><p>${vote?'Each of the six strict orders of the FPTP, Borda and Score radii can be realized by some three-candidate election with three or four voters and utilities in hundredths from 0 to 1. Require a common original winner, finite radii, strict preferences and a new top choice for every alternative. Ties in totals favor A, then B, then C.':'After omitting any single contact-area group, the minimum of the refitted quadratic stays inside the measured interval, strictly between 2.5 and 3.7 cm².'}</p>
 <small>New classroom extension developed with AI. This is an invitation to investigate, with no claim of novelty.</small></div>
 ${vote?`<h2>Change the ballots</h2><p>Each voter has a fixed alternative. Toggle a voter to replace their entire ballot. The radius ρ is the fewest switches that change the original winner. Try to find a smallest set before revealing one.</p>
 <div class="etools">${vbtn('Profile 1','profile',0)}${vbtn('Profile 2','profile',1)}${vbtn('Reset switches','clear')}</div>
 <div id="eresults"></div>
 <div id="voteproof"></div>
 <details><summary>Construct your own election</summary><p>One voter per line. Enter three different integers from 0 to 100 on each side of the slash in A, B, C order. Each unit represents 0.01. Change the top choice. Use three or four voters.</p>
 <textarea id="vinput" rows="5" aria-label="Custom election"></textarea>${vbtn('Check all subsets','custom')}<p role="alert" id="verror"></p></details>
 <details><summary>How to check the mathematics</summary><p>FPTP gives one point to the highest entry. Borda gives 2, 1 and 0 in rank order. Score adds the stated utilities. All rules use the same voter switches. The lab checks every subset, including the empty set. ∞ means no subset changes the winner. A witness is a smallest subset, not a prediction about random voters.</p>
 <p>Proposition 2 gives a faster calculation by sorting each challenger’s positive gains. Proposition 3 constructs FPTP &lt; Borda &lt; Score and Score &lt; Borda &lt; FPTP. Try to make Borda the smallest or the largest radius. The four targets are F &lt; S &lt; B, B &lt; F &lt; S, B &lt; S &lt; F and S &lt; F &lt; B. Here F, B and S denote the three radii. A failure to find an example does not prove impossibility.</p></details>`:
 `<h2>Refit the five means</h2><p>Choose one area to omit. The green curve uses equal-weight least squares on the retained means. The dashed curve uses the published coefficients. Leaving out the first or last group makes part of the curve an extrapolation.</p>
 <div id="eresults"></div>
 <details><summary>Could averaging five trials per area move the minimum?</summary>
 <p>At one area, let <i>m</i> be the exact mean of the five observations <i>y</i> and let <i>p</i> be the height of a trial curve there. Expand each square in (y − p)² = ((y − m) + (m − p))². What happens to the cross terms when you add the five squares?</p>
 <details><summary>Check the cancellation</summary>
 <p>The deviations from the mean add to zero, so the cross terms cancel. In each group,</p>
 <p><b>Σ(y − p)² = Σ(y − m)² + 5(m − p)².</b></p>
 <p>The first sum stays fixed as you move the curve. The second gives every group the same factor of five. With the same areas and equal trial weights, fitting all 25 observations or the five exact means therefore picks the same least-squares curve.</p>
 <p>With the areas from Table 3, the 25 trials in Table 2 give 2.851264 cm². Rounding the means to four decimals gives 2.851267 cm². Neither calculation reproduces the printed minimum. What inputs would you want to see next?</p></details></details>
 <details><summary>Why are there two curves?</summary><p>Equation (20) gives P(S) ≈ 6.23452S² − 32.51125S + 94.3618. Its minimum is near 2.607 cm². Fitting the five printed Table 3 pairs gives about 2.851 cm². The printed data alone do not establish the reason for this discrepancy. Which original inputs or weighting choices would you check?</p><p>We restrict comparisons to [2.5, 3.7] cm² and include both endpoints. This exercise concerns instantaneous annoyance and contact area. Predicting an angle also requires the wear model and drawing distance. The data do not represent a universal preference.</p></details>`}
 <section class="ejournal"><div class="pkicker">YOUR TURN</div><h2>Give someone a result to check</h2><p>${vote?'Share a ballot profile, all three radii and a reason fewer switches cannot work. A proof ruling out one order is also welcome.':'Share the omitted group, the new minimum and why you checked the endpoints. Or propose a way to reconcile the two fits.'}</p>
 <textarea id="enote" maxlength="2200" rows="4" aria-label="Investigation note" placeholder="I predicted … I tested … My evidence is … What remains? Credit any help."></textarea>
 ${vbtn('Save to My Notebook','save')}${vbtn('Attach to private journal','journal')}${vbtn('Copy reproducible result','copy')}
 <p id="enotice" role="status"></p><a href="${hubURL}" target="_blank" rel="noopener">Open a public GitHub observation ↗</a>
 <p>Paste the copied settings and result into the experiment field. Include your reasoning. GitHub posts are public. Omit personal details. Saving locally never submits your work.</p><div id="elog">${logEvidence(k)}</div></section>
 <footer>${vote?'Ming Ze Li, <em>Fixed-Alternative Robustness Radii and the Non-Universality of Voting-Rule Robustness</em> (2026), Propositions 2–3, pp. 6–8. Single-author manuscript.':'Maximilian Ng, Ming Ze Li, Joshua Cheung, Haoyang Dong and Jizheng Li, <em>Producing Annoying Sounds with Chalk by Varying Angle of Contact</em>, Hang Lung Mathematics Awards, vol. 11 (2025), pp. 327–353. Equation (20) and Appendix B, Table 3.'}
 <p>Interactive implementation and extension prompts developed with AI.</p><a href="#${vote?'chalk':'voting'}">Try the other investigation →</a> · <a href="#home">All levels</a></footer></div>`
}
function profileText(){return vs[0].map((u,i)=>u.join(' ')+' / '+vs[1][i].join(' ')).join('\n')}
function orderName(r){
 if(!r.every(Number.isFinite)||new Set(r).size!==3)return 'No strict finite ordering'
 return [0,1,2].sort((a,b)=>r[a]-r[b]).map(i=>ruleNames[i]).join(' < ')
}
const radiusText=r=>r.map(n=>Number.isFinite(n)?n:'∞').join(', ')
function voteProof(pair){
 const proof=ruleNames.map((name,r)=>{
  const {rows,radius}=gainProof(pair,r)
  const fmt=x=>r===2?(x/100).toFixed(2):String(x)
  return `<h3>${name} · minimum ${radiusText([radius])}</h3>`+rows.map(({c,w,gap,gains,sums,count})=>{
   const target=abc[c]+' needs a gain '+(c<w?'of at least ':'greater than ')+fmt(gap)+' against '+abc[w]+'.'
   if(!gains.length)return '<p><b>'+target+'</b> No switch improves this margin.</p>'
   const ranked=gains.map(({i,g})=>'voter '+i+' (+'+fmt(g)+')').join(', ')
   const running=sums.map((x,i)=>i+1===count?'<b>'+fmt(x)+'</b>':fmt(x)).join(' → ')
   return `<p><b>${target}</b> In decreasing order we have ${ranked}.<br>Running gains &nbsp; ${running}. ${Number.isFinite(count)?'First crossing at '+count+'.':'Even all positive gains fall short of the required gain.'}</p>`
  }).join('')
 }).join('')
 return `<details><summary>Can you prove a smaller set cannot work?</summary>
 <p>Pick a challenger. How much does each switch improve its score relative to the original winner? Ignore switches that give zero or a loss. If you can switch at most two voters, which two gains would you take?</p>
 <details><summary>Hint · Try swapping one voter</summary><p>Look for a voter you left out whose gain is larger than one you chose. Would exchanging them ever hurt the challenger?</p></details>
 <details><summary>Check the argument on these ballots</summary>
 <p>A switch changes the score difference by a fixed amount. These changes add. If a selection skips a larger gain, exchanging a smaller one for it increases the total. Repeating this gives the largest possible gain with at most <i>k</i> switches, the sum of the first <i>k</i> positive gains, or all of them if there are fewer.</p>
 <p>A tie is enough if the challenger comes first in A, B, C order. Otherwise it must pull ahead. The original winner loses exactly when some challenger beats it under this rule. Take the smaller switch count over the two challengers. The first successful sum for each is in bold. ∞ means no set works.</p>
 ${proof}<p>Compare these counts with the subset check. Does a different set of the same size also work?</p></details></details>`
}
function showVotes(init=false){
 const expanded=!init&&el('eresults').querySelector('details[data-answer]')?.open
 const {base,best,radii}=election(vs),current=ballots(vs,vm),same=base.every(x=>x.w===base[0].w)
 if(init){
  el('vinput').value=profileText()
  el('voteproof').innerHTML=voteProof(vs)
 }
 el('eresults').innerHTML=`<div class="evcols"><div><div class="evrow"><b>Voter</b><b>Original</b><b>Alternative</b></div>${vs[0].map((u,i)=>'<label class="evrow"><span><input type="checkbox" data-switch="'+i+'" '+(vm>>i&1?'checked':'')+'> '+(i+1)+'</span>'+vs.map((v,k)=>'<span class="'+((vm>>i&1)===k?'eactive':'')+'">'+v[i].join(' · ')+'</span>').join('')+'</label>').join('')}<small>A · B · C in hundredths of a utility point</small></div>
 <div>${current.map(({totals,w},r)=>'<div class="evrule"><strong>'+ruleNames[r]+'</strong><span>'+abc[base[r].w]+' → '+abc[w]+(base[r].w!==w?' · changed':'')+'</span>'+totals.map((v,i)=>'<div><b>'+abc[i]+'</b><i style="--pct:'+100*v/(vs[0].length*[1,2,100][r])+'%;--color:'+['#106757','#d68436','#5775ae'][i]+'"></i><span>'+(r===2?(v/100).toFixed(2):v)+'</span></div>').join('')+'</div>').join('')}</div></div>
 <details data-answer ${expanded?'open':''}><summary>Reveal the three radii and replay the smallest sets</summary>
 <div class="esummary"><small>EXACT RADII · ALL ${2**vs[0].length} SUBSETS</small><div>${radii.map((n,i)=>'<span>'+ruleNames[i]+' <b>'+radiusText([n])+'</b></span>').join('')}</div><strong>${same?esc(orderName(radii)):'Different original winners · outside the conjecture'}</strong></div>
 <p>Replay a smallest set of switches</p>${best.map((m,i)=>m===null?'':vbtn(ruleNames[i]+' · '+vs[0].map((_,j)=>m>>j&1?j+1:'').filter(Boolean).join(' + '),'replay',m)).join('')}</details>`
}
function showFit(){
 const f=fitArea(omit),g=x=>6.23452*x*x-32.51125*x+94.3618
 const limits=seq(121,i=>f.val(2.5+i/100)),lo=Math.min(48,Math.floor(Math.min(...limits))-1),hi=Math.max(64,Math.ceil(Math.max(...limits))+1)
 const X=x=>48+(x-2.5)*390,Y=y=>232-(y-lo)*200/(hi-lo)
 const path=fn=>seq(121,i=>(i?'L':'M')+X(2.5+i/100)+' '+Y(fn(2.5+i/100))).join(' ')
 el('eresults').innerHTML=`<div class="etools">${[-1,0,1,2,3,4].map(i=>'<button type="button" data-ev="omit" data-j="'+i+'" aria-pressed="'+(i===omit)+'">'+(i<0?'All means':'Omit '+areas[i].toFixed(1))+'</button>').join('')}</div>
 <div class="eplot"><svg viewBox="0 0 560 294" role="img" aria-label="Annoyance versus contact area. Open the data table for all values.">
 ${seq(5,i=>{const y=lo+(hi-lo)*i/4;return '<path stroke="#cbded8" d="M48 '+Y(y)+'H520"/><text x="38" y="'+(Y(y)+5)+'" text-anchor="end">'+y.toFixed(1)+'</text>'}).join('')}
 <text x="48" y="18">Mean annoyance</text><path d="${path(g)}" stroke="#a9641d" fill="none" stroke-dasharray="7 5" stroke-width="2.6"/><path d="${path(f.val)}" stroke="#116656" stroke-width="3" fill="none"/>
 ${areas.map((x,i)=>'<circle cx="'+X(x)+'" cy="'+Y(chalkData[i])+'" r="6" stroke="#123f38" stroke-width="2" fill="'+(omit===i?'white':'#123f38')+'"/><text x="'+X(x)+'" y="253" text-anchor="middle">'+x.toFixed(1)+'</text>').join('')}
 <circle cx="${X(f.min)}" cy="${Y(f.val(f.min))}" r="6" fill="#95e4bb" stroke="#116656"/><text x="280" y="283" text-anchor="middle">Contact area (cm²)</text></svg>
 <div>● Mean &nbsp; ○ Omitted &nbsp; <b style="color:#116656">━ Refit</b> &nbsp; <b style="color:#975411">┄ Eq. 20</b></div></div>
 <div class="esummary"><small>MINIMUM ON THE MEASURED INTERVAL</small><div><b>${f.min.toFixed(3)} cm²</b><span>${f.min===2.5||f.min===3.7?'Endpoint':'Interior'} · P ≈ ${f.val(f.min).toFixed(2)}</span></div>Quadratic coefficient ${f.a.toFixed(4)} · ${f.a>0?'opens upward':'opens downward'}</div>
 <details><summary>Table 3 · original means and predictions</summary><table><thead><tr><th>cm²</th><th>Mean</th><th>Refit</th><th>Eq. 20</th></tr></thead><tbody>${areas.map((x,i)=>'<tr><td>'+x+(i===omit?' *':'')+'</td><td>'+chalkData[i]+'</td><td>'+f.val(x).toFixed(3)+'</td><td>'+g(x).toFixed(3)+'</td></tr>').join('')}</tbody></table>* omitted from refit</details>`
}
function snapshotE(k){
 const data={lab:k,note:el('enote').value.trim(),date:new Date().toISOString()}
 if(k==='voting'){
 const e=election(vs)
 return {...data,summary:'Voting · FPTP, Borda, Score radii = '+radiusText(e.radii),ballots:profileText(),units:'ABC hundredths, originals / alternatives, ties ABC',switched:vs[0].map((_,i)=>vm>>i&1?i+1:0).filter(Boolean),mask:vm}
 }
 const f=fitArea(omit)
 return {...data,summary:'Chalk · omitted '+(areas[omit]??'none')+' · minimum '+f.min.toFixed(3)+' cm²',omit,areas,means:chalkData,method:'Equal-weight quadratic on retained Table 3 means. Minimum on [2.5,3.7].'}
}
function parseElection(text){
 const lines=text.trim().split(/\r?\n/)
 if(lines.length<3||lines.length>4)throw Error('Use three or four voters.')
 const out=[[],[]]
 for(const l of lines){
 const parts=l.split('/').map(t=>t.trim().split(/\s+/))
 if(parts.length!==2||parts.some(x=>x.length!==3||x.some(v=>!/^\d{1,3}$/.test(v)||+v>100)||new Set(x.map(Number)).size!==3))throw Error('Use three distinct integers from 0 to 100 on each side of one slash.')
 const [a,b]=parts.map(x=>x.map(Number))
 if(a.indexOf(Math.max(...a))===b.indexOf(Math.max(...b)))throw Error('Each voter must change top choice.')
 out[0].push(a);out[1].push(b)
 }
 return out
}
main.addEventListener('change',e=>{
 if(e.target.matches('[data-switch]')){const i=+e.target.dataset.switch;vm^=1<<i;showVotes();main.querySelector('[data-switch="'+i+'"]').focus({preventScroll:true})}
})
main.addEventListener('click',async e=>{
 const b=e.target.closest('[data-ev]');if(!b)return
 const k=el('eres').dataset.lab,act=b.dataset.ev,i=+b.dataset.j
 if(act==='omit'){omit=i;showFit();return}
 if(act==='profile'||act==='custom'){
 try{vs=act==='custom'?parseElection(el('vinput').value):structuredClone(voterSets[i]);vm=0;el('verror').textContent='';showVotes(true)}catch(err){el('verror').textContent=err.message}return
 }
 if(act==='clear'||act==='replay'){vm=i;showVotes();return}
 const records=storedEvidence(),msg=el('enotice')
 if(act==='restore'){
 const rec=records[i];if(!rec||rec.lab!==k)return
 el('enote').value=rec.note||''
 if(k==='voting'){vs=parseElection(rec.ballots);vm=rec.mask;showVotes(true)}else{omit=rec.omit;showFit()}
 el('eresults').scrollIntoView({block:'center'});return
 }
 if(act==='save'||act==='copy'||act==='journal'){
 if(k==='voting'&&el('vinput').value.trim()!==profileText()){msg.textContent='Check your edited election before recording it.';return}
 const rec=snapshotE(k)
 if(act==='journal'){
  const details=k==='voting'?[rec.units,rec.ballots,'Switched voters: '+(rec.switched.join(', ')||'none')]:[rec.method,'Areas (cm²): '+rec.areas.join(', '),'Means: '+rec.means.join(', ')]
  window.MFJournal.attach([rec.summary,...details,rec.note].filter(Boolean).join('\n'))
  return
 }
 if(act==='copy'){
 const text=JSON.stringify(rec,null,2)
 try{await navigator.clipboard.writeText(text);msg.textContent='Copied. Review the text before posting.'}catch{msg.innerHTML='<textarea readonly aria-label="Copy your record">'+esc(text)+'</textarea>';msg.firstChild.select()}
 return
 }
 if(!rec.note){msg.textContent='Add your reasoning first.';return}
 records.unshift(rec)
 try{localStorage.setItem(evidenceKey,JSON.stringify(records));el('elog').innerHTML=logEvidence(k);msg.textContent='Saved locally.';el('enote').value=''}catch{msg.textContent='Storage unavailable. Copy your record.'}
 }
 if(act==='download'){
 const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([JSON.stringify(records[i],null,2)],{type:'application/json'}));a.download=k+'-record.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000)
 }
})

function home(){
 return `${pHero()}
 <div class="mrow mtit"><h2>Choose a level</h2>${a('catalog',icon('grid')+'All investigations','mall')}</div>
 <div class="mlevels">${levels.map((title,i)=>`<article class="mlevel l${i}"><a href="#${i===3?'research/home':routes[i]}"><div class="mcanvas" id="mfcanvas${i}">${drawing(i)}</div>
 <div class="mcaption"><div class="mfeyebrow">Level ${i+1}</div><h2>${title}</h2><p>${captions[i]}</p></div></a>
 <button data-vary="${i}" aria-label="Change the ${title} figure" title="${['Switch teams','Try a different k','Change the number of diagonals','Move the point'][i]}">${icon('shuffle')}</button></article>`).join('')}</div>
 ${originCards()}
 ${caseStudy()}`
}
const gallery=[
 ['voting',1,'Can all six orders occur?','Construct an election and compare robustness radii.','Open invitation'],
 ['chalk',2,'Chalk and sound','Test the stability of a fitted minimum.','Open invitation'],
 ['patterns',0,'From binary patterns to permutations','Count pairs and test conjectures about rank.','Investigation'],
 ['start',0,'Shared labels','Count the messages on the edges of a square.','Introduction'],
 ['cards',0,'The Matching Square','What must two teams share to check their labels?','Counting'],
 ['balance',1,'Find the minimum','Prove an inequality by balancing two costs.','Introduction'],
 ['arrows',1,'Four Arrows','How large can the sum of four unit arrows be?','Geometry'],
 ['triangle',1,'The Japanese Triangle','Collect red dots along a path through a triangle.','IMO 2023 · Problem 5'],
 ['windmill',1,'The Windmill','Which point will become the next pivot?','IMO 2011 · Problem 2'],
 ['quotient',1,'The Square Quotient','Use descent to explain a perfect square.','IMO 1988 · Problem 6'],
 ['compression',2,'Compress a tensor','Use cyclic masks to bound an overlap.','Introduction'],
 ['bracelets',2,'Counting Bracelets','Count bead patterns up to rotation and reflection.','Group actions'],
 ['spikes',2,'The Moving Spike','Can a shrinking spike keep the same area?','Real analysis'],
 ['prices',2,'The Price of a Cut','Move two hubs and compare tensor costs.','Multilinear algebra'],
 ['circlecore',3,'CircleCore','What can a point inside a disk actually tell us?','Scalar experiment'],
 ['research/challenge',3,'Why exactly six?','Find the missing arrangements in a 3 × 3 search.','Open invitation'],
 ['research',3,'The rank experiment','Build a pair of tensors and test cancellation.','HighOverlapCore'],
 ['frontier',3,'The Three-Cut Problem','Explore a necessary condition for the three-cut question.','Three-cut project']
]
const catalog=which=>{
 const group=['all','foundations','olympiad','undergraduate','research'].indexOf(which)
 return `<div class="mheading"><h1>All investigations</h1><p>Begin with a short experiment or jump into a full proof.</p></div>
 <div class="mtabs">${['All',...levels].map((t,i)=>a('catalog'+(i?'/'+t.toLowerCase():''),t,'',i===Math.max(0,group))).join('')}</div>
 <div class="mlist">${gallery.filter(x=>group<=0||x[1]===group-1).map(([id,i,title,q,kind])=>`<a class="mitem l${i}" href="#${id}"><div class="thumbdraw">${window.MFLibraryDrawing?.(id)||drawing(i)}</div><div><div class="mfeyebrow">${kind}</div><h2>${title}</h2><p>${q}</p></div></a>`).join('')}</div>
 <div class="mrow mtip">${a('community',live?'Community proof paths':'Sample proof paths','mall')}${a('guide','How the labs work','mall')}</div>`
}
function cutExamples(){
 const points=[[21,17],[79,17],[79,75],[21,75]]
 return [[0,1],[0,3],[0,2]].map(pair=>svg(
  path('M21 17H79V75H21Z','#648dac',2)+
  (pair[1]===1?line(4,46,96,46,ink,1.5,dash):pair[1]===3?line(50,1,50,91,ink,1.5,dash):
   line(21,17,79,75,'#0a7059',1.7,dash)+line(79,17,21,75,'#b85624',1.7,dash))+
  points.map(([x,y],i)=>dot(x,y,11,pair.includes(i)?'#096650':'#b45329','white',1.6)+text(x,y+4,i+1,'white',12)).join(''),'0 0 100 92')).join('')
}
// Each entry links to its own workspace. CircleCore-specific materials stay inside that project.
const projects=[
 {route:'research/circlecore',title:'CircleCore',label:'Start with a grid',intro:'Why do six patterns tie for the lowest score? Try a 3 × 3 puzzle, then follow the partial proof of a bound involving two tensor ranks.',art:()=>[84,161,273].map(motif).join(''),tone:'l0',action:'Explore CircleCore'},
 {route:'frontier',title:'The Three-Cut Problem',label:'Advanced · AI-assisted',intro:'Can three low-rank pieces approximate a square tensor? Change the averaging parameter to see how much cancellation the pieces would need.',art:cutExamples,tone:'l3',action:'Open the three-cut lab'}
]
function research(){
 return `<div class="mheading projectintro"><h1>Research projects</h1><p>Choose a question in progress or bring one of your own. Each project has its own experiments, partial results and open questions.</p>${a('research/background','Where I paused on CircleCore and Three-Cut →','mall')}</div>
 ${originCards()}
 <div class="mtip"><strong>From binary patterns to permutations</strong><p>Count collisions before learning matrix rank. Test a conjecture on 511 boards.</p><div class="jr-links"><a href="#patterns">Start the counting investigation →</a><a href="#journal">My Research Journal →</a></div></div>
 <h2 class="belowtitle">Two ideas I’d like to take further</h2>
 <p style="max-width:74ch;line-height:1.6">I proposed these approaches and explored them with an OpenAI model. I’m studying the mathematics I need to follow each proof step on my own. I’ll return to both questions once I can do that. I think they’re worth pursuing, and I’d love to see others take them further. <a href="#research/background">Read my research notes →</a></p>
 <div class="projectgrid">${projects.map(p=>`<a class="project ${p.tone}" href="#${p.route}"><div class="projectart mpattern" aria-hidden="true">${p.art()}</div><div class="projectcopy"><span class="mfeyebrow">${p.label}</span><h2>${p.title}</h2><p>${p.intro}</p><span class="projectaction">${p.action}</span></div></a>`).join('')}</div>
 <section class="newtopic"><div><h2>What would you investigate next?</h2><p>Future projects can come from any area of mathematics. Start with an object someone can change and a question you haven’t answered yet.</p></div>${a('contribute','Design an investigation','mact')}</section>`
}
function circleProject(){
 return `<div class="mheading"><span class="mfeyebrow">CircleCore · AI-assisted partial results</span><h1>Where does the proof stop?</h1><p>CircleCore asks what two ranks can tell us about a tensor. Start with a pattern you can draw, then see what a general proof still needs.</p></div>
 <section class="mstart"><div class="mpattern" aria-hidden="true">${[84,161,273].map(motif).join('')}</div><div><span class="mfeyebrow">Start here · No prerequisites</span><h2>Why exactly six?</h2><p>Out of 511 nonempty grids, only six share the lowest score. Can you account for them all? A solution would explain this small experiment. The general inequality needs further work.</p>${a('research/challenge','Find the missing patterns','mact')}</div></section>
 <h2 class="belowtitle">Follow the research</h2>
 <p style="max-width:74ch;line-height:1.6">I suggested trying the disk inequality directly and discussed it with an OpenAI model. I’m studying the rank estimates before I continue. If you see how to handle even one part of HighOverlapCore, <a href="#research/background">I’d love to hear your idea →</a></p>
 <div class="mrows">${[['research','Experiment with rank','Try one pattern, then mix two. Record a trial and test a conjecture.','grid'],['circlecore','Test CircleCore','Move a point to see why a scalar estimate still leaves a gap.','scope'],['research/background','Trace the argument','Read the assumptions, contributions and remaining HighOverlapCore case.','layers'],['proof','Inspect the proof files','Read the research note and download the Lean source and verification record.','archive'],['research/write','Share a step','Contribute a replicable observation, an idea that failed or a partial proof.','pen']].map(row=>rowLink(...row)).join('')}</div>
 <div class="mtip"><strong>Another research project</strong><p>${a('frontier','The Three-Cut Problem')} explores a different rank trade-off.</p></div>`
}
const rowLink=(id,title,desc,ico='book')=>`<a href="#${esc(id)}" class="mline"><span class="mico">${icon(ico)}</span><span><b>${esc(title)}</b><span>${esc(desc)}</span></span></a>`
function contribute(){
 return `<div class="mheading"><h1>What will you explore?</h1><p>Bring your own problem. Build an experiment or share a step toward a proof.</p><button type="button" class="mfilm" data-film><span aria-hidden="true">▶</span> Watch Contribute guide <small>1:17</small></button></div>
 <div class="mtip">Join a research invitation · <a href="#voting">Construct an election</a> or <a href="#chalk">test a quadratic fit</a>.</div><div class="mpair">${[['layers','Teaching','Design a proof path','Create a graph, move points or define your own formulas. Guide students with hints they can open one at a time.','contribute','Build a lesson','community',live?'Community lessons':'See examples'],['pen','Research','Share a research note','Attach a board to a conjecture, a counterexample or a partial proof. Name the step someone else could try next.','research/write','Write a note','research/challenge','See the challenge']].map(([ic,k,h,p,r,t,to,l])=>`<section><span class="mico">${icon(ic)}</span><div class="mfeyebrow">${k}</div><h2>${h}</h2><p>${p}</p><div class="mrow">${a(r,t,'mact')}${a(to,l,'mall')}</div></section>`).join('')}</div>
 <div class="mtip"><strong>${live?'How review works':'Working locally'}</strong><p>${live?'Try the tools without signing in. When you submit, your work is visible to you and the editor until approved. Publication lets others discuss your work. It does not certify a proof.':'Draft and export a JSON file here. You can import it in the online workshop to request review. This edition keeps your work in your browser.'} Credit anyone who helped, including AI tools.</p></div>`
}

function notebook(){
 const branchCount=read('mf:branches:1',[]).length
 const items=[],t=window.MathForgeTour?.data()||read('mathforge.discovery.v1'),r=window.MFOpen?.data()||read('mf:research:1')
 const count=n=>n+' saved trial'+(n===1?'':'s')
 const sentence=(n,txt)=>[n?count(n):'',txt&&String(txt).trim().slice(0,110)].filter(Boolean).join(' · ')
 const push=(target,title,desc,ic)=>{if(desc)items.push(rowLink(target,title,String(desc).length>125?String(desc).slice(0,122)+'…':desc,ic))}
 for(const name of ['voting','chalk']){
 const notes=storedEvidence().filter(x=>x.lab===name)
 if(notes.length)push(name,name==='voting'?'Voting robustness':'Chalk and sound',notes.length+' notes · '+notes[0].note,'book')
 }
 const savedPatterns=read(keyP,[])
 const jr=window.MFJournal.status()
 if(jr)push('journal/write','My Research Journal',jr,'pen')
 if(savedPatterns.length)push("patterns","Binary patterns",savedPatterns.length+(savedPatterns.length===1?" observation · ":" observations · ")+savedPatterns[0].text,"grid")
 routes.forEach((path,i)=>{
  const logs=(t.tries||[]).filter(o=>o.l===i)
  push(path+'/notes',topics[i],sentence(logs.length,t.drafts?.[i]||logs[0]?.note),'book')
 })
 for(const [path,,title] of gallery){
  if(path==="patterns"||routes.includes(path)||path.startsWith('research'))continue
  const obj=window.MFState?.(path)||read(path==='triangle'?'mathforge:triangle:05':'mathforge:five:1:'+path)
  const n=obj.saved?.length||0,txt=obj.text||{}
  const preview=txt.proof||txt.guess||txt.trial||Object.values(txt).find(x=>typeof x==='string'&&x.trim())
  push(path+(path==='triangle'?'':(txt.proof||txt.idea||txt.ext?'/proof':n||txt.guess||txt.revise?'/evidence':'')),title,sentence(n,preview),'layers')
 }
 const solved=window.MFOpen?.data().solved||read('mf:six:v1',[])
 if(solved.length)push('research/challenge','Why exactly six?',solved.length+' of 3 missing patterns found','grid')
 if(r.journal?.length)push('research/journal','Rank trials',sentence(r.journal.length,r.journal[0].text),'grid')
 const d=r.draft||{}
 push('research/write','Research note',d.claim||d.reason||d.gap||d.tools||d.credit,'pen')
 const lesson=read('mf:workshop:v1')
 if(lesson.dirty||lesson.previewed||lesson.id)push('contribute','Proof path draft',lesson.lesson?.title||'Continue editing your lesson.','pen')
 try{
  for(let k=0;k<localStorage.length;k++){
   const name=localStorage.key(k)
   if(!name?.startsWith('mf:student:v1:'))continue
   const obj=read(name), doc=JSON.parse(obj.snapshot||'{}')
   const key=obj.key||''
   const dest=key.startsWith('sample-')?'example/'+key.slice(7):key.startsWith('preview-')?(lesson.uid===key.slice(8)?'preview':'mine'):'path/'+key.slice(0,36)
   push(dest,doc.title||'Community lesson',sentence(obj.trials?.length,Object.values(obj.notes||{}).find(Boolean)),'layers')
  }
 }catch{}
 return `<div class="mheading"><span class="mprivate">${icon('lock')} Private to this browser</span><h1>My Notebook</h1><button type="button" class="dkopen" data-mathdesk="2">Proof tree · ${Number(branchCount)||0} steps ↗</button><p>Reopen a trial or continue a draft. Export notes from the original experiment before switching devices.</p></div>
 ${items.length?`<div class="mrows">${items.join('')}</div>`:`<div class="mempty"><div class="memptyart">${drawing(0)}</div><div><h2>Save your first observation</h2><p>Change a label, choose <b>Record a trial</b> and jot down what surprised you. Return here to pick up where you left off.</p>${a('start','Try shared labels','mact')}</div></div>`}
 <div class="mrow mtip">${a('journal/write','My Research Journal','mall')}${a('research/journal','Rank trials','mall')}${a('mine',live?'My lessons':'Lesson draft','mall')}${live?a('research/mine','My research submissions','mall'):a('research/write','Research draft','mall')}</div>`
}
function chrome(id){
 const [k,w]=id.split('/')
 const writing=['participate','contribute','mine','create','review','assess','preview'].includes(k)||k==='research'&&['write','mine','review'].includes(w)
 const researchPage=!writing&&['research','proof','circlecore','frontier','journal'].includes(k)
 const notebookPage=k==='notebook'||w==='journal'||id==='journal/write'
 const slot=notebookPage?3:writing?2:researchPage?1:0
 head.innerHTML=`<div class="mbox mtop">${brand}<div class="mlinks" role="navigation" aria-label="Main">${['Explore','Research','Contribute'].map((x,i)=>a(['home','research/home','participate'][i],x,'',i===slot)).join('')}</div><div class="dktools"><button type="button" class="dkopen" data-mathdesk="0">Tools</button>${a('notebook',icon('book')+'My Notebook','mnote',slot===3)}</div></div>`
 const sub=links=>`<div class="mbox msub" role="navigation" aria-label="Research sections">${links.map(([p,label])=>a(p,label,'',id===p||p==='research'&&w==='lab'||p==='research/notes'&&w==='read')).join('')}</div>`
 context.innerHTML=k==='frontier'||k==='circlecore'?sub([['research/home','All projects'],...(k==='circlecore'?[['research/circlecore','CircleCore'],['circlecore','Scalar experiment']]:[['frontier','The Three-Cut Problem'],['research/background','Contributions']])]):(k==='research'||k==='proof')&&w!=='home'?sub([['research/home','All projects'],['research/circlecore','CircleCore'],['research/challenge','Challenge'],['research','Experiment'],['research/background','Research record'],['proof','Proof files'],...(live?[['research/notes','Community']]:[]),...(writing?[['research/write','Write a note']]:[])]):''
 context.hidden=!context.innerHTML
 if(!context.hidden){
  const mobile=document.createElement('label')
  mobile.className='mselect mbox'
  mobile.textContent=writing?'Contribution':'Research'
  const select=document.createElement('select')
  select.setAttribute('aria-label','Research sections')
  for(const ln of context.querySelectorAll('a')){
    const item=new Option(ln.textContent,ln.hash)
    select.add(item)
    if(ln.hasAttribute('aria-current'))item.selected=true
  }
  if(['journal','mine','review','read'].includes(w)){
   select.add(new Option(({journal:'Rank trials',mine:'My submissions',review:'Review queue',read:'Community note'})[w],'#'+id))
   select.value='#'+id
  }
  mobile.append(select);context.append(mobile)
  select.addEventListener('change',()=>{location.hash=select.value})
 }
 end.innerHTML=`<div class="mbox mrow"><span>MathForge <i>·</i> A proof lab for curious minds</span><div>${a('catalog','All investigations')}${a('guide','Field guide')}${a('research/background','Project credits')}</div></div>`
 end.hidden=['triangle','guided','olympiad'].includes(k)
 document.body.dataset.mview=k||'home'
}
function show(raw){
 const id=raw||'home',[k,w]=id.split('/')
 chrome(id)
 if(k==='home'&&pn!==3){pn=3;pm=81;activeTest=null}
 const entry=({voting:['Voting robustness',()=>invitation('voting')],chalk:['Chalk and sound',()=>invitation('chalk')],journal:['My Research Journal',()=>window.MFJournal.readEntry(allP)],'journal/proof':['The corner proof',()=>window.MFJournal.proof(allP)],'journal/write':['My Research Journal',window.MFJournal.writeEntry],patterns:['Pattern lab',labP],'archive':['Early experiments',()=>'<div class="mheading"><h1>Early experiments</h1></div><iframe id="earlylabs" title="Early MathForge activities"></iframe>'],'home':['Explore',home],catalog:['All investigations',()=>catalog(w)],'research/home':['Research projects',research],'research/circlecore':['CircleCore',circleProject],participate:['Contribute',contribute],notebook:['My Notebook',notebook],guide:['Field guide',()=>`<div class="mheading"><h1>Field guide</h1></div><div class="mhelp">${window.MFGuide()}<h3>Archive</h3><p><a href="#archive">Early experiments</a>Explore the first four short exercises in the original proof lab.</p></div>`]})[k==='catalog'?k:id]
 main.hidden=!Array.isArray(entry)
 if(main.hidden){main.innerHTML='';return false}
 const [title,render]=entry
 document.title=title+' · MathForge'
 main.innerHTML=render()
 if(id==='voting')showVotes(true)
 if(id==='chalk')showFit()
 if(id==='patterns'){
  el('pclaim').value=selectedClaim;el('ptext').value=patternMemo
  refreshP()
 }
 if(id==='archive'){
  const frame=el('earlylabs')
  if(window.MFArchive)frame.srcdoc=window.MFArchive
  else frame.src='./classics.html'
 }
 return true
}
main.addEventListener('click',e=>{
 const b=e.target.closest('[data-vary]')
 if(!b){
  const card=e.target.closest('.mlevel')
  if(card&&!e.metaKey&&!e.ctrlKey&&!e.shiftKey){
   const op=card.querySelector('button')
   if(op.dataset.version!=null)window.MathForgeTour?.usePreview(+op.dataset.vary,+op.dataset.version)
  }
  return
 }
 const i=+b.dataset.vary,n=(+(b.dataset.version||0)+1)%4
 b.dataset.version=n
 el('mfcanvas'+i).innerHTML=drawing(i,n)
 const changes=[n%2?'Four edges cross teams.':'Two edges cross teams.','k = '+[4,2,6,3][n],'Cyclic pattern '+(n+1),'Sample point '+(n+1)]
 el('mfannounce').textContent=changes[i]
})
window.MFAtlas={show}
})()

document.addEventListener('click',event=>{
 const trigger=event.target.closest('[data-film]')
 if(!trigger)return
 const square=trigger.dataset.film==='square'
 const title=square?'The next odd layer':'Contribute · Build a lesson'
 const transcript="Open Contribute and choose Build a lesson. Start with your own question. Here's one about trees. A tree is connected and has no cycles. How many edges does it have? Choose Graph as your experiment tool. Under Experiment, start with five vertices in a path. Give the student a first move. Click on point three and attach a leaf. Ask what changed, and what stayed the same. Under Reasoning, write hints that reveal one idea at a time. Save the full argument for the reference proof. Now choose Try as student. Click on point three, then attach a leaf. Five vertices became six. Four edges became five. Save the trial. What happens if you remove a leaf instead? Back in the editor, credit your sources. Export the lesson file. In the online workshop, sign in to submit it for review."
 document.querySelector('dialog.mplayer')?.close()
 const box=document.createElement('dialog')
 box.className='mplayer'
 box.setAttribute('aria-label',title)
 box.innerHTML='<header>Design a proof path<button type="button" aria-label="Close video">×</button></header><video controls playsinline aria-label="The next odd layer walkthrough"></video><details><summary>Transcript · AI narration</summary><p>Under Contribute, open the lesson editor. Start with a question your students can explore. What happens when you add consecutive odd numbers, starting with one? In Experiment, give students one thing to change. Under Reasoning, offer a hint. Which corner belongs to both edges? Now choose Try as student. Set the side length to three. Grow it to four. How many orange tiles did you add? Show the numbers. Four across and three more up the side make seven. Back in the editor, check your sources before you export.</p></details>'
 const video=box.querySelector('video')
 box.querySelector('header').firstChild.textContent=title
 video.setAttribute('aria-label',title)
 if(!square)box.querySelector('details p').textContent=transcript
 const alternate=document.createElement('button')
 alternate.type='button'
 alternate.dataset.film=square?'guide':'square'
 alternate.className='dkopen'
 alternate.textContent=square?'Watch the Contribute guide · 1:17':'Watch the square example · 0:50'
 alternate.style.cssText='font-size:14px;padding:6px 20px 18px'
 box.append(alternate)
 video.src=square?(window.MFFilm||'./contribute.mp4'):(window.MFContributeMovie||'./guide.mp4')
 const close=()=>box.close()
 box.querySelector('header button').onclick=close
 box.onclick=e=>{if(e.target===box)close()}
 box.onclose=()=>{video.pause();box.remove();window.removeEventListener('hashchange',close)}
 window.addEventListener('hashchange',close)
 document.body.append(box)
 box.showModal()
 video.play().catch(()=>{})
})


;(()=>{
'use strict'
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]))
const names=['Algebra','Matrices','Proof tree']
const kinds=['Question','Observation','Conjecture','Counterexample','Lemma','Proof attempt','Open step']
let worker,timer,session
function matrices(A,B,op){
 function parse(text){
  const rows=text.trim().split(/[;\n]/).map(r=>r.trim().split(/[,\s]+/))
  if(rows.length>8||rows[0].length>8||rows.some(r=>r.length!==rows[0].length||r.some(x=>!/^[-+]?\d{1,10}$/.test(x))))throw Error('Use a rectangular grid of integers, up to 8 × 8 and 10 digits per entry.')
  return rows.map(r=>r.map(BigInt))
 }
 const transpose=a=>a[0].map((_,i)=>a.map(r=>r[i]))
 const show=a=>a.map(r=>r.join('   ')).join('\n')
 const a=parse(A),m=a.length,n=a[0].length
 if(op==='Transpose')return show(transpose(a))
 if(op==='Multiply'){
  const b=parse(B)
  if(b.length!==n)throw Error('The number of columns in A must equal the number of rows in B.')
  return show(a.map(row=>transpose(b).map(col=>col.reduce((s,x,j)=>s+x*row[j],0n))))
 }
 if(op==='Determinant'&&m!==n)throw Error('A determinant needs a square matrix.')
 let rank=0,sign=1n,prev=1n
 for(let c=0;c<n&&rank<m;c++){
  let p=rank;while(p<m&&!a[p][c])p++
  if(p===m)continue
  if(p!==rank){[a[p],a[rank]]=[a[rank],a[p]];sign=-sign}
  const pivot=a[rank][c]
  for(let i=rank+1;i<m;i++)for(let j=n-1;j>=c;j--)a[i][j]=(pivot*a[i][j]-a[rank][j]*a[i][c])/prev
  prev=pivot;rank++
 }
 return op==='Rank'?String(rank):String(rank<n?0n:sign*prev)
}
function validTree(list){
 return Array.isArray(list)&&list.length<=150&&list.every((n,i)=>n&&kinds.includes(n.kind)&&typeof n.text==='string'&&n.text.trim()&&n.text.length<=2000&&Number.isInteger(n.parent)&&n.parent>=-1&&n.parent<i)
}
function stop(){clearTimeout(timer);worker?.terminate();worker=null}
function openDesk(start,seed){
 const dlg=document.createElement('dialog')
 dlg.className='mfdesk';dlg.setAttribute('aria-label','Math tools')
 document.body.append(dlg)
 const get=k=>dlg.querySelector('#dk'+k)
 const close=()=>dlg.close()
 dlg.onclose=()=>{stop();window.removeEventListener('hashchange',close);dlg.remove()}
 window.addEventListener('hashchange',close)
 let data=[]
 const key='mf:branches:1'
 try{data=JSON.parse(localStorage.getItem(key)||'[]');if(!validTree(data))data=[]}catch{data=[]}
 let current=-1,tab=0
 function commit(next){
  if(!validTree(next))throw Error('Check the file or the limit of 150 steps.')
  try{localStorage.setItem(key,JSON.stringify(next))}catch{throw Error('Browser storage is full. Export your current tree first.')}
  data=next
 }
 function draw(i){
  stop();tab=i
  const input=(label,key,value,rows=2)=>'<label>'+label+'<textarea id="dk'+key+'" rows="'+rows+'" maxlength="2000" spellcheck="false">'+esc(value)+'</textarea></label>'
  const buttons=ops=>'<div class="dkrow">'+ops.map(o=>'<button data-op="'+o+'">'+o+'</button>').join('')+'</div>'
  let content=''
  if(i===0)content=input('Expression','expr',session.expr||'(x+1)^3')+'<label>Variable<input id="dkvar" maxlength="1" value="'+esc(session.variable||'x')+'"></label>'+buttons(['Expand','Factor','Simplify','Differentiate','Integrate','Solve'])+'<small>Use * for products. Solve sets the expression equal to zero. Check domains and candidate roots. Integrals omit the constant.</small>'
  if(i===1)content='<div class="dkpair">'+input('A','a',session.a||'1 2\n3 4',4)+input('B · for A × B','b',session.b||'1 0\n0 1',4)+'</div>'+buttons(['Rank','Determinant','Transpose','Multiply'])+'<small>Exact integer arithmetic up to 8 × 8. Separate rows with new lines. Only Multiply uses B.</small>'
  if(i===2){
   let rows=''
   function visit(p,depth){
    data.forEach((n,j)=>{if(n.parent===p){
     rows+='<button data-node="'+j+'" aria-pressed="'+(j===current)+'" style="margin-left:'+Math.min(depth,6)*12+'px"><strong>'+(j+1)+' · '+n.kind+(p<0?'':' ↳ '+(p+1))+'</strong>'+esc(n.text)+'</button>'
     visit(j,depth+1)
    }})
   }
   visit(-1,0)
   content='<small>Private to this browser. Select a step to branch from it. A proof attempt is not a verification.</small><div class="dkbranches">'+rows+'</div><div class="dkrow"><b>'+(current<0?'New root':'Branch from step '+(current+1))+'</b>'+(current<0?'':'<button data-node="-1">New root</button>')+'</div><label>Step type<select id="dkkind">'+kinds.map((k,j)=>'<option '+(j===(current<0?0:1)?'selected':'')+'>'+k+'</option>').join('')+'</select></label>'+input('Idea or evidence','idea',session.idea||'',3)+buttons(['Add step','Export tree','Import tree'])+'<input id="dkfile" type="file" accept=".json" hidden>'
  }
  dlg.innerHTML='<header><strong>Math tools</strong><button data-close aria-label="Close tools">×</button></header><nav>'+names.map((n,j)=>'<button data-tab="'+j+'" aria-pressed="'+(i===j)+'">'+n+'</button>').join('')+'</nav><section>'+content+'<output id="dkout" aria-live="polite"></output><button id="dkkeep" hidden data-op="Save to proof tree">Save to proof tree</button></section>'
  if(current>=0)dlg.querySelector('[data-node="'+current+'"]')?.scrollIntoView({block:'nearest'})
 }
 function result(text,record=''){
  get('out').textContent=text;session.record=record;get('keep').hidden=!record
 }
 dlg.oninput=e=>{const k=e.target.id.slice(2);if(['expr','var','a','b','idea'].includes(k))session[k==='var'?'variable':k]=e.target.value}
 dlg.onchange=async e=>{
  if(e.target.id!=='dkfile')return
  const f=e.target.files[0];if(!f)return
  try{
   if(f.size>1300000)throw Error()
   const r=JSON.parse(await f.text())
   if(r.format!=='mathforge-tree-1'||!validTree(r.nodes))throw Error()
   const offset=data.length
   commit(data.concat(r.nodes.map(n=>({kind:n.kind,text:n.text,parent:n.parent<0?-1:n.parent+offset}))))
   draw(2);result('Imported '+r.nodes.length+' steps as independent branches.')
  }catch{result('Choose a MathForge tree file. The combined limit is 150 steps.')}
 }
 dlg.onclick=e=>{
  const b=e.target.closest('button');if(!b)return
  const {op,node,tab:t}=b.dataset
  if(b.hasAttribute('data-close'))return close()
  if(t!=null)return draw(+t)
  if(node!=null){current=+node;return draw(2)}
  try{
   if(op==='Save to proof tree'){session.idea=session.record.slice(0,2000);draw(2);get('kind').value='Observation';return}
   if(op==='Add step'){
    const text=get('idea').value.trim()
    if(!text)return result('Write a step first.')
    commit([...data,{kind:get('kind').value,text,parent:current}])
    session.idea='';current=data.length-1;draw(2);return result('Step saved.')
   }
   if(op==='Import tree')return get('file').click()
   if(op==='Export tree'){
    const a=document.createElement('a')
    a.href=URL.createObjectURL(new Blob([JSON.stringify({format:'mathforge-tree-1',nodes:data},null,2)],{type:'application/json'}))
    a.download='MathForge-Tree.json';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000);return
   }
   if(tab===1){
    const a=get('a').value,b=get('b').value,v=matrices(a,b,op)
    return result(v,op+' of\n'+a+(op==='Multiply'?'\nby\n'+b:'')+'\nResult\n'+v)
   }
   if(tab!==0)return
   stop()
   const expr=get('expr').value.trim(),variable=get('var').value
   if(!/^[a-z]$/.test(variable)||!expr||expr.length>160||/[^a-zA-Z0-9.+*/^()\s-]/.test(expr)||((expr.match(/[a-zA-Z]+/g)||[]).some(k=>k.length>1&&!['sin','cos','tan','sqrt','log','exp','abs','pi'].includes(k))))throw Error('Use single-letter variables, numbers, parentheses, + - * / ^ or standard functions such as sin(x).')
   result('Calculating locally…')
   const url=window.MFCAS?URL.createObjectURL(new Blob([Uint8Array.from(atob(window.MFCAS),c=>c.charCodeAt(0))],{type:'text/javascript'})):'./algebra.js'
   worker=new Worker(url)
   if(window.MFCAS)URL.revokeObjectURL(url)
   worker.onmessage=({data:r})=>{stop();result(r.error||r.value,r.error?'':op+' ['+variable+'] '+expr+'\n'+r.value)}
   worker.onerror=()=>{stop();result('Could not open the algebra engine. Use the standalone HTML or the hosted lab.')}
   timer=setTimeout(()=>{stop();result('Time limit reached. Try a smaller expression.')},6000)
   worker.postMessage({op,expr,variable})
  }catch(err){result(err.message)}
 }
 session??={}
 if(seed)session.idea=seed.slice(0,2000)
 draw(start);dlg.showModal()
}
document.addEventListener('click',e=>{
 const t=e.target.closest('[data-mathdesk]')
 if(t)openDesk(+t.dataset.mathdesk,t.hasAttribute('data-evidence')?window.mfEvidence?.():'')
})
})()


if(!document.getElementById('openlab')?.matches('[data-mode=live]')&&location.protocol.startsWith('http')) {
 fetch('/rooms.html',{method:'HEAD'}).then(res=>{
  if(!res.ok)return
  const add=()=>{
   const links=document.querySelector('.mlinks')
   if(links&&!links.querySelector('[data-rooms]')){
    const link=document.createElement('a')
    link.href='/rooms.html';link.dataset.rooms='';link.textContent='Rooms';links.append(link)
   }
  }
  add();new MutationObserver(add).observe(document.body,{childList:true,subtree:true})
 }).catch(()=>{})
}
