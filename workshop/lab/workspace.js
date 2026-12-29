'use strict'
const online=document.getElementById('openlab').dataset.mode==='live'
const root=document.getElementById('openlab').attachShadow({mode:'open'})
const $=id=>root.getElementById(id),esc=x=>String(x).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const btn=(action,txt,css='',opts='')=>`<button type="button" class="${css}" data-act="${action}" ${opts}>${txt}</button>`
const link=(href,txt,css='')=>`<a href="${esc(href)}" class="${css}">${txt}</a>`
const fold=(title,html)=>`<details><summary>${title}</summary>${html}</details>`
const sub=(title,html)=>`<section class="chunk"><h2>${title}</h2>${html}</section>`
const start=()=>({step:0,d:3,w:11,z:1,c:4194304})
const blank=p=>({p:cleanCase(p),kind:kinds[0],claim:'',reason:'',gap:'',credit:'',tools:''})
const key='mf:research:1'
let P=start(),pen='w',draft=blank(P),journal=[],uid=crypto.randomUUID(),saved=true,tab='',epoch=0,who={},list=[],skip=0,highlights='',busy=false
const pack=p=>[p.step,p.d,p.w,p.z,p.c].join('.')
const path=p=>'#research/lab/'+pack(cleanCase(p))
const unpack=code=>{const [step,d,w,z,c]=(code||'').split('.').map(Number);const r={step,d,w,z,c};return validCase(r)?r:null}
const encode=n=>JSON.stringify({format:'MathForge.OpenLab.1',note:cleanNote(n,false)},null,2)
function storeLocal(){
 try{localStorage.setItem(key,JSON.stringify({P,draft,journal,uid}));saved=true}catch{saved=false}
 if($('local'))$('local').textContent=saved?'Saved on this device':'Storage unavailable. Export your work before leaving.'
}
try{
 const s=JSON.parse(localStorage.getItem(key)||'{}')
 if(validCase(s.P))P=s.P
 if(s.draft)draft=cleanNote(s.draft,false)
 if(typeof s.uid==='string'&&/^[a-f0-9-]{36}$/.test(s.uid))uid=s.uid
 if(Array.isArray(s.journal))journal=s.journal.slice(0,200).map(t=>({time:String(t.time),text:String(t.text),p:cleanCase(t.p)}))
}catch{saved=false}
const base=()=>location.protocol==='file:'?'https://mathforge-proof-lab.vercel.app/':location.origin+location.pathname
const diag=d=>Array.from({length:d},(_,i)=>1<<(i*d+i)).reduce((a,b)=>a+b,0)
function noteMsg(msg){
 const tag=$('alert')
 if(!tag)return
 tag.textContent=msg
 clearTimeout(noteMsg.clock);noteMsg.clock=setTimeout(()=>{tag.textContent=''},5800)
}
async function copyText(text){
 try{await navigator.clipboard.writeText(text);noteMsg('Copied. Nothing was sent.')}
 catch{modal('Copy this text',`<textarea rows="8" readonly id="copy">${esc(text)}</textarea>`);$('copy').select()}
}
function download(name,data,type='text/plain'){
 const a=document.createElement('a')
 a.href=URL.createObjectURL(new Blob([data],{type}));a.download='MathForge-'+name;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
function modal(title,content){
 const d=$('dialog')
 d.innerHTML=`<div class="spread"><h2 id="dtitle">${esc(title)}</h2>${btn('close','Close')}</div>${content}`
 if(!d.open)d.showModal()
 d.scrollTop=0
}
async function api(q,data){
 if(!online)throw Error('This edition works locally.')
 const response=await fetch('/api/research?'+q,{cache:'no-store',...(data?{method:'POST',headers:{'Content-Type':'application/json','X-MathForge':'research'},body:JSON.stringify(data)}:{})})
 const o=await response.json()
 if(!response.ok)throw Error(o.error||'Try again later.')
 return o
}
function share(p,six=false){
 const url=base()+(six?"#research/challenge":path(p))
 const invitation=six?`Six out of 511 patterns tied for the lowest rank cost. We are showing three. Can you find the others and explain why they work? A partial proof or a failed idea is welcome. ${url}`:`Can you find a pattern that breaks our rank rule? Try the square in MathForge. A failed approach with a clear explanation is welcome. ${url}`
 modal('Invite a collaborator',`<p>${six?"Share the starter puzzle. Your discoveries and private notes stay here.":"Share this exact pattern with a classmate. The link includes only the board settings."}</p>
 <textarea id="invitation" rows="5" readonly>${esc(invitation)}</textarea>
 <div class="row">${btn('copyinvite','Copy invitation','solid')}${btn('copyurl','Copy link')}</div>
 <p class="small">${online?'Anyone can try the experiment. Sign in to send a contribution for review.':'This link opens the public experiment. Use the separate online workshop to submit a saved JSON note.'}</p>`)
 $('invitation').dataset.link=url
}
function story(){
 return `<span class="kicker">A note from the founder</span><h2>Two ideas I’d like to take further</h2>
 <p>I proposed the approaches below and talked them through with an OpenAI model. Both investigations began outside MathForge. I asked which steps needed extra assumptions and whether the Lean statements matched the original questions. I haven’t independently checked every step.</p>
 <div class="story"><div><span class="kicker">01 · Direct bounds</span><h2>CircleCore</h2>
 <p><b>My contribution.</b> I proposed attacking CircleCore directly. If we could prove the disk inequality on its own, we could avoid rebuilding the full theory of arithmetic tensor geometry. I asked for the remaining gap to be stated explicitly.</p><p><b>AI’s contribution.</b> AI derived the advanced bounds using the one-vertex compression estimate of Zhu, Ren and Liu, then formalized the covered cases and the reduction to HighOverlapCore in Lean. The general case remains open in this work.</p>
 <div class="row">${link('#proof','Inspect the proof files','btn')}</div></div>
 <div><span class="kicker">02 · Cancellation</span><h2>The Three-Cut Problem</h2>
 <p><b>My contribution.</b> I suggested exploring arithmetic tensor geometry and questioned whether the argument actually settled the original problem. In reviewing revisions, I asked which steps Lean checked and which still required an external result.</p><p><b>AI’s contribution.</b> AI developed the advanced averaging and rank estimates and wrote the Lean formalization. The three-to-two reduction stands on its own. The cancellation bound still assumes Directional72. Whether the approximation exists at (1, 1, 3.6) remains unresolved here.</p>
 <div class="row">${link('#frontier','Explore the three-cut question','btn')}</div></div></div>
 <p><b>Where I paused.</b> I’m still learning the mathematics behind tensor ranks and the estimates used here. I’ll return to these proofs when I can work through the arguments on my own. I think both ideas are worth pursuing, and I’d love to see where others can take them.</p>
 <p>Could you rule out a case of HighOverlapCore, or prove a cancellation bound without assuming Directional72? Even a special case would help. <a href="https://github.com/limingze091-hash/MathForge/issues/new?template=observation.yml" target="_blank" rel="noopener">Share a public observation on GitHub →</a></p>
 <p><b>How this became a lab.</b> I designed the learning sequence and directed the iterations. AI designed the interface and implemented the website. I chose to bring the unfinished steps into the lab so other students could test ideas and contribute.</p>
 <p><b>The pattern investigation.</b> I chose a counting problem as the starting point and asked for an elementary proof. AI proposed the collision count, found the counterexample and the corner rule, and drafted the explanation. ${link('#journal','Read My Research Journal →')}</p>
 <p>The interactive three-cut derivation uses a different averaging argument from the Lean reduction. The formal check applies to the statements in the Lean files. The classroom questions invite further work, and some may already have known solutions.</p>`
}
const historical=()=>`<div class="track">
 <article><small>Published input</small><h3>Compression</h3><p>A one-vertex estimate from Zhu, Ren and Liu, Lemma 6.3, motivates the bound on squared overlap. The project implements a two-term specialization.</p>${link('https://arxiv.org/pdf/2612.31998v1','Read the source')}</article>
 <article><small>Lean checked</small><h3>Direct cases</h3><p>Under the original placement and gap hypotheses, the bound holds up to 2⁸⁷ and in additional rank ranges.</p><code>directional72_covered</code></article>
 <article><small>Lean checked</small><h3>Reduction</h3><p>A failure would yield one with squared overlap above 12/13. The tensors may change. The equivalence does not establish either side.</p><code>circleCore_iff_high</code></article>
 <article><small>Work to do</small><h3>HighOverlapCore</h3><p>Can a constraint on actual tensors rule out the remaining points inside the disk? Even a lemma under additional hypotheses could help.</p>${link('#research/lab/3.3.11.1.4194304','Explore this question')}</article></div>`
const formulas=()=>`<p><b>Define the target.</b> Around a square, vertex labels are (i,j), (j′,k), (k′,l′), (l,i′). Each index ranges over d choices. All arrays in this experiment vanish unless i = i′ and k = k′. On that support, set p = (j,l), q = (j′,l′) and n = d². The four-cycle T has entry 1 exactly when p = q.</p>
<p><b>Make the pieces.</b> Pick a real n × n matrix A. Put U = A[p,q], V = I[p,q] − A[p,q] on this support. Then Y = U + V = T, so the squared cosine γ² equals 1.</p>
<p><b>Recover the two ranks.</b> In cut 14 | 23, deleting zero rows and columns leaves repeated rows and columns of A. Thus r = rank(A). In cut 13 | 24, grouping by (i,k) gives n identical blocks of I − A<sup>Γ</sup>. The reshuffling is A<sup>Γ</sup>[(j,l′),(j′,l)] = A[(j,l),(j′,l′)]. Therefore m = n rank(I − A<sup>Γ</sup>).</p>
<p>The workshop score W = r + m/n is a counting experiment. It is distinct from the disk expression. All rank computations use integer row elimination with arbitrary precision. Rank over the rationals agrees with real rank here.</p>`
const frontier=()=>`<p>For general tensors over the real or complex numbers, let Y = U + V. Define γ = |⟨T,Y⟩| / (‖T‖ ‖Y‖), R = 1/γ², x = log<sub>d</sub> r, y = log<sub>d</sub> m and s = 4√(log<sub>d</sub>(2R)). The goal is</p>
 <p class="eq">(x + s)² + max(0, y + s − 2)² ≥ 4.</p>
 <p>Under the reduction, use nonzero U, V and Y, positive overlap and all these conditions together.</p>
 <ul><li>d &gt; (2R)⁸⁷ ≥ 2⁸⁷ and 1 ≤ R &lt; 13/12.</li><li>r &gt; (2R)⁷⁰ and m &gt; d²(2R)⁷⁰.</li><li>s &lt; 3/7 and x + y + 5s²/32 &gt; 4.</li><li>3d⁴ ≤ 16R²rm.</li><li>‖U‖² + ‖V‖² &gt; (2R)³⁶‖Y‖².</li><li>Re⟨U,V⟩ &lt; −(1 − 2⁻³⁶)‖U‖‖V‖.</li></ul>
 <p>The board has d ≤ 4 and γ² = 1. It can illustrate cancellation, but every board misses the dimension requirement. A general proof must address tensors beyond this family.</p>`
function background(){
 return '<h1 style="margin-top:26px">Research record</h1>'+story()+sub('A new observation in the lab',`<p>An AI-assisted search in the development preview checked 511 patterns under one fixed second mask and weight. Six attained the smallest score. The experiment can be repeated here. A general explanation is left to contributors.</p>${link('#research/challenge','Try Why exactly six?')}`)+sub('Where the direct proof stops',historical())+sub('Check the reasoning',fold('From the square to the matrices',formulas())+fold('The remaining hypotheses and target',frontier())+
 fold('Why the scalar example matters',`<p>At x = 1, y = 3.6, s = 0.05 the disk value is 3.825. The scalar estimate alone permits the example. No tensor pair has been supplied for this point. Can you extract an additional restriction from the two different ways of grouping a square?</p>${link('#circlecore','Replay the scalar example')}`))+
 sub('Inspect the imported Lean record',`<p>The original standalone Lean 4.24.0 run checks the imported results. Online review of a new note does not run Lean. Use the packaged project for a fresh local verification.</p>
 <div class="row">${link('#proof','PDF, source and transcript','btn')}${btn('verify','Check archived files')}${btn('lean','Download Lean companion')}</div><div id="audit" role="status"></div>`)
}
const gridInfo=[
 ['Can you lower the total?','Each cell is one label pair. Green cells belong to U. The others belong to V. Tap cells to move them between pieces. Try a row, then scatter the same number of cells.','If one cost increases by one, what happens to the other? Explain it for any board size.'],
 ['Can mixing beat counting?','Selected cells now interact in pairs. Two green cells create two extra links between them. Watch how the two ranks respond.','Compare a full row with a diagonal. Write down what changed and which earlier assumption you dropped.'],
 ['What survives cancellation?','Use two patterns. The second carries a large weight. The two pieces still add to the original square. Can the total stay below d² while both cancellation tests pass?','Try a diagonal in the first grid and a single cell in the second. Compare weight 1 with 2²².'],
 ['What would scale to every d?','Propose a lower bound on one rank in terms of the other for a family you can describe. Try to break it here before claiming a proof.','Try a family with one marked position in each row and column. Which reshuffled coordinates are fixed? Which come in pairs?']
]
const levels=['Count','Mix','Cancellation','Generalize']
function chart(a){
 const {r,b,n,W}=a,den=Math.max(n,W)
 return `<div class="spread"><div class="tag">Rank cost · W</div><b class="outcome">${W<n?'Below':W===n?'At':'Above'} the counting mark</b></div>
 <div class="number">${W}<span> / ${n}</span></div>
 <div class="meter" aria-label="Two costs ${r} and ${b}. Counting mark ${n}"><i style="width:${100*r/den}%"></i><i style="width:${100*b/den}%"></i><em style="left:${100*n/den}%"></em></div>
 <div class="spread costs"><span><i></i>U costs ${r}</span><span><i></i>V costs ${b}</span></div>
 <p class="eq">W = r + m/d² = ${a.r} + ${a.m}/${n}</p>
 ${P.step>=2?`<div class="tests"><div>Energy above 2³⁶ <b>${a.strong?'Yes':'No'}</b></div><div>Nearly opposite <b>${a.angle?'Yes':'No'}</b></div><div>Required d &gt; 2⁸⁷ <b>No</b></div></div>`:''}
 <div class="row">${btn('pin','Record trial','solid')}${btn('inspect','Inspect ranks')}</div>`
}
function grid(id){
 const d=P.d
 return `<div class="board ${id}" style="--d:${d}"><div class="tag">${P.step<2?'Label pairs':id==='w'?'Pattern A':'Pattern B'}</div><div class="cells">${Array.from({length:d*d},(_,i)=>btn('tile/'+id+'/'+i,`${1+Math.floor(i/d)},${1+i%d}`,'tile',`aria-pressed="${!!(P[id]&(1<<i))}" aria-label="${id==='w'?'First':'Second'} pattern row ${1+Math.floor(i/d)} column ${1+i%d}"`)).join('')}</div></div>`
}
function summaryBar(){
 return `<div class="spread"><span class="tag">Board size</span><div class="row smallgap">${[2,3,4].map(d=>btn('d/'+d,d+' × '+d,'mini',`aria-pressed="${P.d===d}"`)).join('')}</div></div>
 <div class="grids ${P.step>=2?'two':''}">${grid('w')}${P.step>=2?grid('z'):''}</div>
 <div class="row center">${btn('clear','Clear','mini')}${btn('line','Row','mini')}${btn('diag','Diagonal','mini')}${P.step>1?btn('single','One B cell','mini'):btn('full','Fill','mini')}</div>
 ${P.step>1?`<label class="row center">B weight<select id="factor">${factors.map(c=>`<option value="${c}" ${c===P.c?'selected':''}>${Math.abs(c)>2?(c<0?'−':'')+'2²²':c}</option>`).join('')}</select></label>`:''}`
}
function explanation(){
 const s=P.step
 return `<p>${s===0?'In this round, each cell counts once. Look at both costs while changing a label.':'Rank counts independent rows. Each cut arranges the same entries into a different matrix. Use Inspect ranks to see the pivots.'}</p>
 <p>${s===0?'If w lists the green cells with 1 and the others with 0, then A = diag(w).':s===1?'Write the pattern as a column w of zeros and ones in row order. A = wwᵀ. The (p,q) entry is 1 if both cells are selected.':'Write the two patterns as columns w and z in row order. A = wwᵀ + czzᵀ, where c is the B weight. The energy ratio is (‖A‖² + ‖I − A‖²)/d² using Frobenius norms. The angle test uses the real cosine below −(1 − 2⁻³⁶), with zero vectors excluded.'}</p>`+formulas()
}
function experiment(){
 const s=P.step,t=gridInfo[s]
 return `<div class="spread heads"><div><span class="kicker">CircleCore · Rank experiment</span><h1>${t[0]}</h1></div>${btn('invite','Invite a collaborator')}</div>
 <div class="steps" role="group" aria-label="Investigation steps">${levels.map((name,i)=>btn('step/'+i,name,'',`aria-pressed="${s===i}"`)).join('')}</div>
 <div class="bench"><section id="controls">${summaryBar()}</section><section class="readout"><p>${t[1]}</p><div id="chart" aria-live="polite">${chart(compute(P))}</div></section></div>
 <div class="spread strip"><span>${link("#research/challenge","Why exactly six?")}</span><div class="row">${btn('reset','Reset board','link')}${s<3?btn('step/'+(s+1),'Next · '+levels[s+1],'mini'):link('#research/background','Check the target','btn mini')}</div></div>
 <div class="columns"><section><span class="kicker">Your move</span><h2>${tasks[s]}</h2><p>${prompts[s]}</p>
 ${fold('A hint if you get stuck',`<p>${t[2]}</p>`)}${fold('What exactly is being counted?',explanation())}
 ${s>0?fold('Search a finite family',`<p>Enumerate every nonempty first pattern for a 2 × 2 or 3 × 3 board. Keep the current second pattern and weight fixed. The result covers this family only.</p>${btn('sweep','Run exact search','mini',P.d===4?'disabled':'')}${P.d===4?'<p>Choose d = 2 or 3 to use the search.</p>':''}<div id="results"></div>`):''}
 ${s===3?fold('Full research target',frontier()):''}
 </section><section><span class="kicker">Join the investigation</span><h2>Leave a trail someone can test</h2><p>Attach the current board to an observation, a failed idea or a proof. Identify what you did and any help you used. A complete theorem is optional.</p>
 <div class="row">${btn('write','Start a note','solid')}${link('#research/journal','Rank trials','btn')}</div><p class="small">${online?'Public reading · Sign in to submit · Editor review before publication':'Local edition · Export a note for the online workshop'}</p>
 </section></div>
 ${sub('What has already been proved?',`<p>The original CircleCore partial results came from research outside MathForge. This lab invites the next step. Breaking the counting rule here would give a counterexample to that rule only.</p><div class="row">${link('#research/background','Read the research record')}${link('#circlecore','Try the disk experiment')}</div>`)}`
}
function pinBoard(p,text){
 if(journal.length>=200){noteMsg('Journal full. Export and remove a trial first.');return false}
 journal.unshift({time:new Date().toISOString(),p:cleanCase(p),text:text.trim().slice(0,1400)})
 storeLocal()
 return true
}
function record(){
 modal('Record a trial',`<p>${summary(P)}</p><label>What did you predict? What surprised you?<textarea id="memo" rows="5" maxlength="1400" placeholder="I changed one cell and noticed…"></textarea></label><div class="row">${btn('save','Save privately','solid')}${btn('close','Keep exploring')}</div><p class="small">Private to this browser. Only a separately submitted research note reaches the editor.</p>`)
}
function journalView(){
 return `<div class="spread heads"><div><span class="kicker">Private to this browser</span><h1>Rank trials</h1></div><div class="row">${btn('savebook','Export journal','',journal.length?'':'disabled')}${link('#research','Run a trial','btn solid')}</div></div>
 <p>Reopen a pattern to reproduce it. A note can cite a result or explain a dead end. These trials stay private. ${link('#journal','Read the founder’s journal')} or ${link('#journal/write','write a reflection')}.</p>
 ${!journal.length?`<div class="empty"><h2>No recorded trials yet</h2><p>Start by comparing a row and a diagonal. Use Record trial before changing the pattern.</p>${link('#research','Open experiment')}</div>`:''}
 ${journal.map((j,i)=>`<article class="entry"><span class="tag">${tasks[j.p.step]} · ${esc(new Date(j.time).toLocaleString('en-GB'))}</span><h3>${summary(j.p)}</h3><p class="lines">${esc(j.text)}</p>
 <div class="row">${link(path(j.p),'Replay','btn mini')}${btn('cite/'+i,'Use in note','mini')}${btn('remove/'+i,'Remove','link')}</div></article>`).join('')}`
}
function inspect(){
 const a=compute(P)
 const table=(mat,r,title)=>`<h3>${title} · Rank ${r.count}</h3><p class="small">Pivot columns ${r.pivots.join(', ')||'none'}</p><div class="scroll"><table aria-label="${title}">${mat.map(row=>'<tr>'+row.map(v=>`<td class="${v?'on':''}">${v}</td>`).join('')+'</tr>').join('')}</table></div>`
 modal('Inspect the two cuts',`<p>We eliminate rows using exact integers. Each pivot counts one independent column. Both matrices are shown in row order.</p>
 ${table(a.A,a.R,'A')}${table(a.V,a.B,'I − A^Γ')}
 <p>Cut B has rank ${a.r}. Cut D repeats the second block ${a.n} times, so its rank is ${a.m}. The energy ratio is ${a.energy}/${a.n}.</p>${btn('matrix','Export matrices')}`)
}
function sweep(){
 if(P.step===0||P.d===4)return
 let low=Infinity,total=0,winners=0,example=0,passes=0
 const limit=2**(P.d*P.d)
 for(let w=1;w<limit;w++){
  const a=compute({...P,w})
  total++
  if(a.strong&&a.angle&&a.W<a.n)passes++
  if(a.W<low){low=a.W;winners=0;example=w}
  if(a.W===low)winners++
 }
 const result=`Tested ${total} nonempty first patterns. Minimum W = ${low}, attained by ${winners}. ${passes} beat d² and met both cancellation tests.`
 $('results').innerHTML=`<p>${result}</p><div class="row">${btn('use/'+example,'Load a minimizer','mini')}${btn('logrun','Save search','mini')}</div>`
 highlights=result+' '+(P.step>=2?'Second mask '+P.z+', weight '+P.c+'. ':'')+'Attached board is one minimizer.'
 $('results').dataset.min=example
}
function draftChange(p,text=''){
 if((draft.claim||draft.reason||draft.gap||draft.tools||draft.credit)&&!confirm('Start a new draft with this board? The current draft will be replaced.'))return
 draft=blank(p);draft.reason=text.slice(0,fields.reason);uid=crypto.randomUUID();storeLocal();go('write')
}
function formField(name,title,ph,rows){
 return `<label>${title}<textarea data-field="${name}" placeholder="${ph}" rows="${rows}" maxlength="${fields[name]}">${esc(draft[name])}</textarea></label>`
}
function miniBoard(p){
 const show=(mask,desc)=>`<div><span class="tag">${desc}</span><div class="miniBoard" style="--side:${p.d}" role="img" aria-label="${desc} selected cells ${Array.from({length:p.d**2},(_,i)=>mask>>i&1?[(i/p.d|0)+1,(i%p.d)+1].join(','):'').filter(Boolean).join(' and ')||'none'}">${Array.from({length:p.d**2},(_,i)=>'<i class="'+(mask>>i&1?'lit':'')+'"></i>').join('')}</div></div>`
 return `<div class="attachments">${show(p.w,p.step>1?'Pattern A':'Pattern')}${p.step>1?show(p.z,'Pattern B')+'<span>Weight '+({4194304:'2²²','-4194304':'−2²²'}[p.c]||p.c)+'</span>':''}</div>`
}
const isSeed=p=>p.step===2&&p.d===3&&p.z===1&&p.c===4194304&&p.w!==0
const ask=p=>isSeed(p)?'Which arrangements reach a cost of 6? Explain one case or propose a way to rule out others.':prompts[p.step]
function writeView(){
 return `<div class="spread heads"><div><span class="kicker">Contribution · One reproducible step</span><h1>Write a research note</h1></div>
 <details class="filetools"><summary>Draft options</summary><div class="row">${btn('import','Import JSON')}${btn('export','Export JSON')}${btn('fresh','New draft')}</div></details></div>
 <div class="columns writing"><section>
 <label>Type of contribution<select id="kind">${kinds.map(k=>`<option ${draft.kind===k?'selected':''}>${k}</option>`).join('')}</select></label>
 ${formField('claim','What did you notice or try?','Name the precise rule, question or obstruction.',2)}
 ${formField('reason','How can someone check it?','Describe the setup, prediction and reasoning. Include a comparison or a proof step.',6)}
 ${formField('gap','What remains to be done?','Which assumption did you need? What could another person try?',3)}
 ${formField('tools','Your contribution and any assistance','What was yours? Credit collaborators, sources and AI help, or say what you did without them.',3)}
 ${formField('credit','Public byline · optional','Use a pen name or leave blank.',1)}
 <div class="row">${btn('preview','Preview note','solid')}${btn('export','Export JSON')}</div>
 <p id="local" class="small">${saved?'Saved on this device':'Storage unavailable. Export your work.'}</p></section>
 <aside><h2>Attached experiment</h2>${miniBoard(draft.p)}<p><b>${isSeed(draft.p)?'Why exactly six?':tasks[draft.p.step]}</b></p><p>${ask(draft.p)}</p><p class="eq">${summary(draft.p)}</p>
 <div class="row">${link(path(draft.p),'Replay','btn mini')}${btn('attach','Attach current board','mini')}</div>
 <p class="small">Editing a board keeps the previous attachment until you replace it. The journal stays private.</p>
 ${fold('Ask an AI tool to challenge this',`<p>Copy a mathematical brief for an external tool. It includes only the settings and question. Review any suggested reasoning yourself and describe that help in your note.</p>${btn('brief','Copy research brief','mini')}`)}
 <h3>Before you share</h3><p>Omit personal details, contact information and school names. This is a small-dimension experiment. State exactly which claim it tests.</p>
 <div id="join">${join()}</div></aside></div>`
}
function join(){
 if(!online)return '<p class="small">This edition saves drafts locally. Export the JSON file. In the online workshop, choose Write a note, then Import JSON.</p>'
 if(who.signed)return `<p class="small">Signed in. Preview the note to send it for review.</p>${link('#research/mine','Check submissions')}`
 return who.signIn?`<a class="btn" href="${esc(who.signIn)}" target="_top">Sign in to submit</a><p class="small">Your draft stays in this browser through sign-in.</p>`:'<p class="small">Checking workshop access…</p>'
}
function display(n){
 return `<span class="tag">${esc(n.kind)} · ${tasks[n.p.step]}</span><h3 class="lines">${esc(n.claim||'Untitled observation')}</h3>
 <p class="small">By ${esc(n.credit||'Anonymous')} · ${esc(summary(n.p))}</p>
 ${miniBoard(n.p)}<p class="lines">${esc(n.reason)}</p><h4>Next question</h4><p class="lines">${esc(n.gap)}</p><h4>Contribution and assistance</h4><p class="lines">${esc(n.tools)}</p>
 ${link(path(n.p),'Replay pattern','btn mini')}`
}
function preview(){
 let ready=true
 try{cleanNote(draft)}catch{ready=false}
 modal('Review your note',display(draft)+`<hr><p>${ready?'The editor will see the text above and the board settings. After approval, these become public.':'Fill in every field except the optional byline before submitting.'}</p>
 ${ready&&online&&who.signed?`<label class="tick"><input type="checkbox" id="permission">I have permission to share this work and agree to publication after review.</label>${btn('submit','Send for review','solid')}`:join()}
 ${btn('export','Export JSON')}<p role="status" id="postStatus"></p>`)
}
async function loadFile(file){
 if(!file)return
 try{
  if(file.size>36000)throw Error()
  const raw=JSON.parse(await file.text())
  if(raw.format!=='MathForge.OpenLab.1')throw Error()
  const n=cleanNote(raw.note,false)
  if((draft.claim||draft.reason||draft.gap||draft.tools||draft.credit)&&!confirm('Replace the current draft with this file?'))return
  draft=n;uid=crypto.randomUUID();storeLocal();go('write');noteMsg('Draft imported. No submission has been sent.')
 }catch{noteMsg('Choose a valid MathForge research note in JSON format.')}
}
function edition(){
 return `<div class="spread heads"><div><span class="kicker">Open notebook · Human review</span><h1>${tab==='review'?'Review queue':tab==='mine'?'My submissions':'Community notes'}</h1></div>
 <div class="row">${link('#research/write','Write a note','btn solid')}<span id="access"></span></div></div>
 <p>Each note is a contribution to the discussion. Approval means an editor has reviewed it for sharing. Formal verification is recorded separately.</p>
 <div id="feed">${online?'Loading notes…':'<div class="empty"><h2>Local edition</h2><p>Use the signed-in workshop to read or send community notes. You can prepare a draft here, then export it for review.</p></div>'}</div>`
}
function feedItem(o,i){
 const editor=tab==='review',mine=tab==='mine',pub=o.stage==='published'
 return `<article class="entry"><div class="spread"><b>${({pending:'Awaiting review',changes:'Revision requested',published:'Published for discussion'})[o.stage]}</b>
 <span class="small">${new Date(o.changed).toLocaleDateString('en-GB')}</span></div>
 ${display(o.note)} ${pub?link('#research/read/'+o.id,'Permalink','btn mini'):''}
 ${o.feedback?`<p class="lines feedback"><b>Private feedback</b><br>${esc(o.feedback)}</p>`:''}
 ${mine?`<div class="row">${btn('revise/'+i,'Copy into editor','mini')}${btn('withdraw/'+i,'Withdraw','link')}</div>`:''}
 ${editor?`<label>Private feedback<textarea rows="3" id="remarks${i}" maxlength="1200"></textarea></label>
 ${!pub?`<label class="tick"><input type="checkbox" id="checked${i}">I have checked the claim’s scope, reproducibility, attribution and privacy.</label>${btn('publish/'+i,'Publish for discussion','solid')}`:''}
 ${btn('return/'+i,pub?'Unpublish and return':'Request changes')}`:''}</article>`
}
async function sync(view,id){
 if(!online)return
 const e=epoch
 try{
  const q=({mine:'mine',review:'review',read:'one',notes:'public'})[view]||'me'
  const a=await api('view='+q+'&offset='+skip+(q==='one'?'&id='+encodeURIComponent(id||''):''))
  if(e!==epoch)return
  who={signed:a.signed,editor:a.editor,signIn:a.signIn}
  if($('join'))$('join').innerHTML=join()
  if($('access'))$('access').innerHTML=(who.signed?link('#research/mine','My submissions','btn mini'):'')+(who.editor?link('#research/review','Review','btn mini'):'')
  if($('feed')){
   list=a.items
   $('feed').innerHTML=(list.length?list.map(feedItem).join(''):`<div class="empty"><h2>${tab==='notes'?'Be the first to share a note.':'No notes on this page.'}</h2><p>${tab==='notes'?'Try Why six? Describe one arrangement and leave the next question for another student.':'Try another experiment or check back after review.'}</p>${link('#research','Open experiment')}</div>`)+`<div class="row">${skip?btn('prev','Previous'):''}${a.more?btn('next','Next'):''}</div>`
  }
 }catch(err){
  if(e!==epoch)return
  const dest=$('feed')||$('join')
  if(dest)dest.innerHTML=`<p>Could not load this view. Check your sign-in or connection. Local notes are still available.</p>${btn('retry','Retry','mini')} ${link('#research/write','Open draft')}`
 }
}
async function send(action,i,button){
 if(busy)return
 const e=epoch,o=list[i]
 let data
 if(action==='submit'){
  if(!$('permission')?.checked){$('postStatus').textContent='Confirm permission before sending.';return}
  data={id:uid,action,permission:true,note:cleanNote(draft)}
 }else{
  if(!o)return
  if(action==='withdraw'&&!confirm('Withdraw this note and remove the submitted copy? Export a copy first if you need it.'))return
  if(action==='publish'&&!$('checked'+i)?.checked)return noteMsg('Please check the review criteria first.')
  data={action,id:o.id,version:o.version,checked:!!$('checked'+i)?.checked,feedback:$('remarks'+i)?.value||''}
 }
 button.disabled=true;busy=true
 try{
  await api('',data)
  if(action==='submit'&&uid===data.id&&JSON.stringify(data.note)===JSON.stringify(cleanNote(draft,false))){
    uid=crypto.randomUUID();draft=blank(P);storeLocal()
  }
  if(e!==epoch)return
  if(action==='submit'){go('mine');return}
  await sync(tab);noteMsg(action==='withdraw'?'Note withdrawn.':'Review saved.')
 }catch(error){
  if(e!==epoch)return
  if($('postStatus'))$('postStatus').textContent=error.message
  else noteMsg(error.message)
 }finally{button.disabled=false;busy=false}
}
const seed=w=>({step:2,d:3,w,z:1,c:4194304})
const revealed=[84,161,273]
// One collection for both entry points. Read both previous keys before writing either.
let attempt=0,solved=[],challengeFeedback='',checked=false
const arrangements=new Set()
const arrangementKey='mf:permutations:1',challengeKey='mf:six:v1'
function collect(w){
 if(Number.isInteger(w)&&w>0&&w<512&&!arrangements.has(w)&&compute(seed(w)).W===6){
  arrangements.add(w)
  if(!revealed.includes(w))solved.push(w)
 }
}
function mergeDiscoveries(){
 for(const k of [arrangementKey,challengeKey]){
  try{
   const list=JSON.parse(localStorage.getItem(k)||'[]')
   if(Array.isArray(list))list.forEach(collect)
  }catch{}
 }
}
function rememberArrangement(w){
 mergeDiscoveries()
 collect(w)
 if(solved.length===3&&tab==='challenge')revealed.forEach(collect)
 try{
  localStorage.setItem(arrangementKey,JSON.stringify([...arrangements]))
  localStorage.setItem(challengeKey,JSON.stringify(solved))
 }catch{} // The shared in-memory collection still works for this visit.
}
mergeDiscoveries()
function fromPattern(note){
 const next=cleanNote(note,false)
 if((draft.claim||draft.reason||draft.gap||draft.tools||draft.credit)&&!confirm('Replace the current research draft? Your saved pattern observations will stay in My Notebook.'))return
 draft=next;uid=crypto.randomUUID();storeLocal();go('write')
}
function mini(w){
 return `<a class="thumb" href="${path(seed(w))}" aria-label="Inspect pattern ${w}">${Array.from({length:9},(_,i)=>`<i class="${w&(1<<i)?'lit':''}"></i>`).join('')}</a>`
}
function puzzle(){
 mergeDiscoveries()
 const done=solved.length===3
 if(done&&arrangements.size<6)rememberArrangement(solved[0])
 return `<div class="spread heads"><div><span class="kicker">CircleCore · Grid challenge</span><h1>Why exactly six?</h1></div>${btn('inviteSix','Invite a classmate')}</div>
 <p class="lede">${done?'All six minimum patterns are here. <b>Why does every one score 6?</b>':'Six of 511 patterns share the lowest score. We’ve shown three. <b>Can you find the rest?</b>'}</p>
 ${done?'<section class="chunk"><div class="tag">6 of 6 · Explanation</div><h2>What forces the score?</h2><p>First count the arrangements. Next explain the two ranks. Finally, ask what you would still need to exclude a board with a collision.</p><div class="row">'+btn('proofNote','Draft my argument','solid')+link('#journal/proof','Compare with the elementary proof','btn')+'</div></section>':''}
 <div class="bench puzzle"><section class="build"><div class="tag">Your pattern</div>
 <div class="board"><div class="cells" style="--d:3">${Array.from({length:9},(_,i)=>btn('pick/'+i,`${1+Math.floor(i/3)},${1+i%3}`,'tile',`aria-pressed="${!!(attempt&(1<<i))}" aria-label="Mark row ${1+Math.floor(i/3)} column ${1+i%3}"`)).join('')}</div></div>
 <div class="row center">${btn('wipe','Clear','mini')}${btn('try','Check pattern','solid')}</div></section>
 <section class="readout"><div class="tag">Three examples · Score 6</div><div class="samples">${revealed.map(mini).join('')}</div>
 <div class="spread"><b>Additional patterns found</b><span>${solved.length} of 3</span></div>
 <div class="samples">${solved.map(mini).join('')}${Array.from({length:3-solved.length},()=>'<span class="thumb unknown">?</span>').join('')}</div>
 <p class="status" role="status">${challengeFeedback||(done?'Your pattern lab and challenge discoveries are combined. Try a board outside this group.':'Color the cells to match the rule you see. Try to reach a score of 6.')}</p>
 <div class="row">${link(path(seed(attempt||84)),'Inspect this case','btn mini')}${btn('explain','Write an explanation','mini')}</div></section></div>
 <div class="spread strip"><span>Project observation · AI-assisted run in the MathForge development preview</span>${link('#patterns','Back to the pattern lab')}</div>
 <div class="columns"><section><span class="kicker">Reproduce the observation</span><h2>What did we actually check?</h2>
 <p>We varied pattern A, fixed just the top-left cell of pattern B and set its weight to 2²². The total W adds one rank to a scaled second rank. The smaller W is, the better the two pieces score.</p>
 ${btn('rerun','Recompute all 511 cases','mini')}<div id="dist">${checked?distribution():''}</div>
 ${fold('Exact experiment and scoring rule','<p>Read pattern A as a column w in row order, with 1 for green and 0 otherwise. The second pattern is z = (1,0,…,0)ᵀ. Use A = wwᵀ + 2²²zzᵀ and W = rank(A) + rank(I − A<sup>Γ</sup>).</p>'+formulas())}
 </section><section><span class="kicker">Left for contributors</span><h2>Can you explain the pattern?</h2>
 <p>Start with a rule for where the green cells go. Count how many arrangements fit your rule. Does counting them also prove that no other pattern can do as well?</p>
 <p>Try to prove one direction. If it fails, show exactly where. For a harder project, replace 3 by d and state which choices of weight your argument needs.</p>
 <div class="row">${link('#research/background','Proof dependencies')}</div>
 <p class="small">This finite puzzle is a new teaching example. The link to a general rank bound is unfinished. A solution here would not prove HighOverlapCore.</p>
 <p class="small">${online?'Anyone may experiment. Sign in to submit a note. An editor checks it before publication.':'This is the local edition. Export JSON to take your work to the online workshop.'}</p></section></div>`
}
function distribution(){
 const freq={};let min=Infinity
 for(let w=1;w<=511;w++){
  const {W}=compute(seed(w))
  freq[W]=(freq[W]||0)+1
  min=Math.min(min,W)
 }
 return `<p>All 511 cases checked. The minimum is ${min}, attained ${freq[min]} times.</p>${Object.entries(freq).map(([n,count])=>`<div class="dist"><b>W = ${n}</b><i style="width:${100*count/Math.max(...Object.values(freq))}%"></i><span>${count}</span></div>`).join('')}<p class="small">Each bar counts patterns. This calculation uses integer elimination, with no random sampling.</p>`
}
function puzzleChange(k,i){
 const was=window.scrollY
 if(k==='pick'){attempt^=1<<i;challengeFeedback=''}
 if(k==='wipe'){attempt=0;challengeFeedback=''}
 if(k==='try'){
  const a=compute(seed(attempt))
  if(!attempt)challengeFeedback='Select at least one cell. The empty pattern is outside this search.'
  else if(a.W!==6)challengeFeedback='Cost '+a.W+' = '+a.r+' + '+a.b+'. Which rows or columns look different from the examples?'
  else if(revealed.includes(attempt)||solved.includes(attempt))challengeFeedback='Cost 6. This pattern is already on the page. Try a different arrangement.'
  else{
   rememberArrangement(attempt)
   challengeFeedback=solved.length===3?'You found all three. What property do all six share? Explain why it matters for rank.':'A new minimum-cost pattern! It is saved below. Change the grid to look for the next one.'
  }
 }
 const main=root.querySelector('main')
 main.innerHTML=puzzle()
 root.querySelector('[data-act="'+k+(k==='pick'?'/'+i:'')+'"]')?.focus({preventScroll:true})
 window.scrollTo(0,was)
}
const assets=[
 ['CircleCoreDirect.lean','5c35506c3e612f5efafb27d6246dec413b39e7a0c3f899339052eea035964f8e'],
 ['standalone.txt','498c7f525670e218d83c147730e598fc1fc2c2789c34f331baa52990f4c73e05']
]
async function audit(){
 const elem=$('audit')
 elem.textContent='Comparing source and transcript with their recorded SHA-256 checksums…'
 try{
  for(const [file,hash] of assets){
   const response=await fetch(window.mfPacked?window.mfPacked(file):'proof/'+file,{cache:'no-store'})
   const bytes=await response.arrayBuffer()
   const actual=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),n=>n.toString(16).padStart(2,'0')).join('')
   if(!response.ok||actual!==hash)throw Error()
  }
  elem.textContent='Both files match the imported archive. This checks file identity only. To run Lean, use the project download.'
 }catch{elem.textContent='Could not confirm both files. Download the project and follow the local verification steps.'}
}
function companion(){
 download('OpenQuestion.lean',`/- Place this file at the root of the extracted Lean project.
   Run lake build CircleCoreDirect, then lake env lean MathForge-OpenQuestion.lean
   This file inspects imported statements. It makes no additional proof claim.
   Keep experiments with untrusted code in an isolated environment. -/
import CircleCoreDirect
open FourCycle
#print FourCycle.HighOverlapCore
#print FourCycle.Remainder
#check FourCycle.covers_disk
#check FourCycle.scalar_limits
#print axioms FourCycle.circleCore_iff_high

-- Add a precisely scoped lemma and its proof below.
-- Record any extra hypotheses and the missing step to HighOverlapCore.
`)
}
function brief(){
 return `Critique the following research question. Try to find a flaw before suggesting a proof. Separate numerical evidence, conjecture and established reasoning. Do not infer the full disk inequality from a small board.
${ask(draft.p)}
${summary(draft.p)}
The two pieces sum to the equal four-cycle. n = d². W = rank(A) + rank(I - A^Γ). A^Γ[(j,l'),(j',l)] = A[(j,l),(j',l')]. A is ${JSON.stringify(compute(draft.p).A)}. The remaining problem has d > 2^87.`
}
function go(view){
 const hash='#research'+(view?'/'+view:'')
 if(location.hash===hash)show(hash.slice(1))
 else location.hash=hash
}
function redraw(){
 const t=root.activeElement?.dataset.act
 $('controls').innerHTML=summaryBar()
 $('chart').innerHTML=chart(compute(P))
 if($('results'))$('results').innerHTML=''
 if(t)root.querySelector('[data-act="'+t+'"]')?.focus({preventScroll:true})
 if(location.hash.startsWith('#research/lab/')){try{history.replaceState(null,'',path(P))}catch{}}
 storeLocal()
}
let lastSurface=''
function show(hash){
 epoch++;$('dialog')?.close()
 if(hash!=='research'&&!hash.startsWith('research/')){lastSurface='';return false}
 const [,which,id]=hash.split('/')
 tab=['challenge','journal','write','background','notes','review','mine','read'].includes(which)?which:'lab'
 skip=0;list=[]
 if(which==='lab'&&id){
  const p=unpack(id)
  if(p){P=p;storeLocal()}
 }
 if(tab==='challenge'&&lastSurface!=='challenge')challengeFeedback=''
 if(tab==='write'&&lastSurface==='challenge'&&!Object.values({...draft,kind:'',p:''}).some(Boolean))draft=blank(seed(attempt||solved[0]||84))
 lastSurface=tab
 const content=tab==='challenge'?puzzle():tab==='journal'?journalView():tab==='write'?writeView():tab==='lab'?experiment():tab==='background'?background():edition()
 document.title=({challenge:'Why exactly six?',write:'Research note',background:'Research record',journal:'Rank trials',lab:'Rank experiment'}[tab]||'Community research')+' · MathForge'
 root.innerHTML=`<style>${css}</style><main class="wrap" data-panel="${tab}">${content}</main>
 <dialog aria-labelledby="dtitle" id="dialog"></dialog><div role="status" id="alert"></div><input hidden type="file" id="importer" accept=".json,application/json">`
 if(tab==='write'||$('feed'))sync(tab,id)
 if(which==='lab'&&id&&!unpack(id))noteMsg('Invalid pattern link. The previous pattern is still here.')
 if(tab==='lab'&&which!=='lab'&&P.step===0&&P.z===0)P.z=1
 return true
}
root.addEventListener('input',e=>{
 const k=e.target.dataset.field
 if(k){draft[k]=e.target.value;storeLocal()}
})
root.addEventListener('change',e=>{
 const el=e.target
 if(el.id==='factor'){P.c=+el.value;redraw();$('factor').focus({preventScroll:true})}
 if(el.id==='kind'){draft.kind=el.value;storeLocal()}
 if(el.id==='importer'){loadFile(el.files[0]);el.value=''}
})
root.addEventListener('click',async e=>{
 const b=e.target.closest('[data-act]')
 if(!b||b.disabled)return
 const [k,a,v]=b.dataset.act.split('/'),i=+a
 switch(k){
 case 'pick':case 'wipe':case 'try':puzzleChange(k,i);break
 case 'rerun':checked=true;$('dist').innerHTML=distribution();break
 case 'proofNote':draftChange(seed(solved[0]||84));break
 case 'explain':{
  const chosen=seed(attempt||solved[0]||84)
  if(pack(cleanCase(chosen))===pack(cleanCase(draft.p)))go('write')
  else draftChange(chosen,'')
  break
 }
 case 'inviteSix':share(seed(84),true);break
 case 'step':
  if(i>=2&&P.step<2){P.z=1;P.c=4194304}
  P.step=i;storeLocal();go('lab/'+pack(cleanCase(P)));break
 case 'tile':P[a]^=1<<(+v);redraw();break
 case 'd':if(i!==P.d){P.d=i;P.w=(1<<i)-1;P.z=1;go('lab/'+pack(cleanCase(P)))}break
 case 'clear':P.w=0;P.z=0;redraw();break
 case 'line':P.w=(1<<P.d)-1;redraw();break
 case 'diag':P.w=diag(P.d);redraw();break
 case 'single':P.z=1;redraw();break
 case 'full':P.w=(1<<(P.d**2))-1;redraw();break
 case 'reset':P={...start(),step:P.step};go('lab/'+pack(cleanCase(P)));break
 case 'inspect':inspect();break
 case 'matrix':download('RankData.json',JSON.stringify(compute(P),null,2),'application/json');break
 case 'sweep':sweep();break
 case 'use':P.w=i;redraw();break
 case 'logrun':if(pinBoard({...P,w:+$('results').dataset.min},highlights))noteMsg('Search and a minimizing pattern saved to the journal.');break
 case 'pin':record();break
 case 'save':if(pinBoard(P,$('memo').value)){$('dialog').close();noteMsg(saved?'Saved to Rank trials.':'Only saved in memory. Export your journal.')}break
 case 'remove':if(confirm('Remove this trial from your local journal?')){journal.splice(i,1);storeLocal();go('journal')}break
 case 'savebook':download('Journal.txt',journal.map(t=>[t.time,summary(t.p),t.text,base()+path(t.p)].join('\n')).join('\n\n'));break
 case 'write':draftChange(P);break
 case 'fresh':draftChange(P);break
 case 'attach':draft.p=cleanCase(P);storeLocal();go('write');break
 case 'cite':draftChange(journal[i].p,journal[i].text);break
 case 'close':$('dialog').close();break
 case 'invite':share(P);break
 case 'copyinvite':await copyText($('invitation').value);if($('invitation'))b.textContent='Copied';break
 case 'copyurl':await copyText($('invitation').dataset.link);if($('invitation'))b.textContent='Copied';break
 case 'brief':await copyText(brief());break
 case 'verify':await audit();break
 case 'lean':companion();break
 case 'preview':preview();break
 case 'export':download('ResearchNote.json',encode(draft),'application/json');break
 case 'import':$('importer').click();break
 case 'retry':show(location.hash.slice(1));break
 case 'next':case 'prev':skip=Math.max(0,skip+(k==='next'?8:-8));await sync(tab);window.scrollTo(0,0);break
 case 'revise':if(!(draft.claim||draft.reason||draft.gap||draft.tools||draft.credit)||confirm('Replace the current draft with this submitted note?')){draft=structuredClone(list[i].note);uid=crypto.randomUUID();storeLocal();go('write')}break
 case 'submit':case 'publish':case 'return':case 'withdraw':await send(k,i,b);break
 }
})
window.MFOpen={show,rememberArrangement,fromPattern,data:()=>{
 mergeDiscoveries()
 return {journal,draft,solved:[...solved],arrangements:[...arrangements]}
}}
