// The founder's account is public. Reader entries and attached evidence stay local.
;(()=>{
'use strict'
const el=id=>document.getElementById(id)
const main=el('mfpage')
const esc=value=>String(value??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]))
const prompts=[
 ['What was my first conjecture?', 'State a rule and say which objects it covers.'],
 ['Why did it seem plausible?', 'What did the first few cases have in common?'],
 ['Which experiment challenged it?', 'Give the settings, a prediction and what happened. If it survived, describe the strongest test.'],
 ['How did I revise the conjecture?', 'What condition did I add, remove or keep?'],
 ['What help did I get from AI or others?', 'Distinguish suggestions, computation, writing and proof. Credit any source you used.'],
 ['Which step did I prove myself?', 'Give an argument in your own words. If you have no independent proof yet, say where you stopped.'],
 ['What can I still not explain?', 'Name one precise step someone else could test.']
]
const statusText='Founder’s account · AI-assisted writing'
const list=t=>t.map((x,i)=>x?i+1:0).filter(Boolean).join(', ')
const openLab=m=>'#research/lab/2.3.'+m+'.1.4194304'
const two=t=>t.cells===2&&t.D===0
const corner=t=>Boolean(t.rows[0]&&t.cols[0])
function grid(t,overlay=false){
 const labels=[]
 const cells=Array.from({length:9},(_,k)=>{
  const r=Math.floor(k/3),c=k%3,on=t.m>>k&1
  const active=overlay&&t.rows[r]&&t.cols[c]
  const name=active?(on?(r===t.rows.indexOf(1)?'a':'b'):'u'):''
  if(on)labels.push('row '+(r+1)+' column '+(c+1))
  const fixed=overlay&&k===0&&active
  const forced=overlay&&corner(t)&&name==='u'&&!(t.m&1)
  return '<i class="'+[on?'fill':'',active?'active':'',k===0?'corner':'',fixed||forced?'zero':''].join(' ')+'">'+(fixed||forced?'0':name)+'</i>'
 })
 return '<span class="jr-grid" role="img" aria-label="Board '+t.m+'. Marks at '+labels.join(' and ')+'. Gold outline at top left.">'+cells.join('')+'</span>'
}
const boardCard=t=>`<figure><b>Board ${t.m}</b>${grid(t)}<figcaption>2 marks · D = 0</figcaption></figure>`
const section=(i,body)=>`<section class="jr-step"><span aria-hidden="true">0${i+1}</span><div><h2>${prompts[i][0]}</h2>${body}</div></section>`
const score=t=>'W = '+t.ranks[0]+' + '+t.ranks[1]+' = '+t.W
const trail=(here,next,url)=>`<div class="jr-top"><a href="${here==='Journal'?'#research/home':'#journal'}">← ${here==='Journal'?'Research projects':'My Research Journal'}</a><a href="${url}">${next} →</a></div>`
let boards=[]
function readEntry(all){
 boards=all
 const samples=all.filter(two)
 const count=samples.filter(corner).length
 return `<article class="jr">
 ${trail('Journal','Write your own entry','#journal/write')}
 <div class="jr-intro">
 <div><div class="mfeyebrow">Entry 01 &nbsp; / &nbsp; December 2026</div>
 <h1>My Research Journal</h1>
 <p class="jr-lede">Two squares, no collisions. Why did the score change?</p>
 <p>I wanted someone who had never studied matrices to be able to question a result about rank. So I started with a question you can answer by looking at a board. Do any two marks share a row or a column?</p>
 <small>${statusText}</small><div class="jr-links"><a download="My-Research-Journal.pdf" href="${window.MFJournalPDF||'./My-Research-Journal.pdf'}">Download the illustrated PDF ↓</a></div></div>
 <div class="jr-card"><div class="jr-pair">${boardCard(all[9])}${boardCard(all[19])}</div>
 <p>The gold outline marks the fixed corner. Will these two boards have the same score?</p>
 <div class="jr-links" id="jr-choices"><button data-jr="equal">Same score</button><button data-jr="unequal">Different scores</button></div>
 <div role="status" id="jr-prediction"></div></div></div>
 <div class="jr-article">
 ${section(0,`<p>My starting question was whether counting could predict the score. The first rule to test was simple. If two boards have the same number of marks and the same number of colliding pairs <i>D</i>, they should have the same score <i>W</i>.</p>
 <p>Here <i>W</i> adds two matrix ranks. Throughout this entry the board is 3 × 3, the second mask marks only the top-left square, and its weight is 2²².</p>`)}
 ${section(1,`<p>Move the top mark on board 84 from right to left. On board 81 the first column now has two marks. The collision count rises from 0 to 1, and the score rises from 6 to 10. That gave a reason to try counting pairs. It also left a question. What else did that move change?</p>`)}
 ${section(2,`<p>The search returned <a href="${openLab(10)}">board 10</a> and <a href="${openLab(20)}">board 20</a>. Both have two marks and no collisions. The first rank stays at 2. The second drops from 7 to 6. One pair of boards is enough to disprove the rule.</p>
 <div class="jr-equation">Board 10 &nbsp; 2 + 7 = 9 &emsp; Board 20 &nbsp; 2 + 6 = 8</div>
 <p>There is an even smaller change to try. Keep the upper mark on board 10 in place. Move only the lower mark all the way to the right. That gives <a href="${openLab(34)}">board 34</a>. The score falls to 8. Which column just became empty?</p>`)}
 ${section(3,`<p>The revised rule applies to two marks in different rows and different columns. Draw the rectangle determined by those rows and columns. Does it contain the fixed corner? The corner can be empty and still be inside the rectangle.</p>
 <div class="jr-counts"><div><strong>${count}</strong> boards include the corner <b>W = 9</b></div><div><strong>${samples.length-count}</strong> boards miss the corner <b>W = 8</b></div></div>
 <p>There are three ways to choose two rows, three ways to choose two columns and two ways to pair them. That gives 3 × 3 × 2 = 18 boards. To include the corner, keep the first row and column. Each leaves two choices for its partner. That gives 2 × 2 × 2 = 8, leaving 10.</p>
 <p>This counts the boards in each group. The difference of one point still needs an explanation.</p>
 <a class="mact" href="#journal/proof">Follow the elementary proof →</a>`)}
 ${section(4,`<p>AI wrote the search code that found boards 10 and 20 and checked the scores of all 18 boards. It helped draft the matrix-rank proof below. I have not independently proved the rank step.</p>`)}
 ${section(5,`<p>Before sharing my notes with AI, I counted the 511 nonempty boards and the six permutation boards. I defined the collision count and proved that, with exactly n marks on an n × n board, zero collisions characterize permutation matrices.</p><p>I counted the 18 two-mark boards without collisions and identified the corner condition. Eight rectangles contain the top-left corner and ten exclude it. This count alone cannot explain why their scores differ.</p>`)}
 ${section(6,`<p>The same argument explains why each of the six permutation boards scores 6. It uses the fact that no two marks share a row or column. What replaces that step when two marks collide? Can I show without searching all 511 boards that every other nonempty board scores at least 8?</p>
 <p>That question belongs to this small experiment. The general CircleCore and Three-Cut problems remain unresolved here.</p>`)}
 <div class="jr-links jr-end"><a class="mact" href="#patterns">Test a conjecture</a><a href="#journal/write">Write your own entry →</a><a href="#research/background">Research credits</a></div>
 </div></article>`
}
function inspect(t){
 const hit=corner(t)
 const cases=hit?(t.m&1?'The fixed corner is marked. Its own variable is forced to zero.':'The corner is unmarked. Its variable and the opposite one must both be zero.'):'The corner is outside the rectangle. All three choices remain free.'
 return `<div class="jr-model">${grid(t,true)}
 <div><b>Rows ${list(t.rows)} &nbsp; · &nbsp; Columns ${list(t.cols)}</b><p>${cases}</p>
 <p class="jr-stat">${hit?2:3} free choices &nbsp; · &nbsp; ${score(t)}</p>
 <a href="${openLab(t.m)}">Inspect both matrices →</a></div></div>`
}
function proof(all){
 boards=all
 const options=all.filter(two).map(t=>'<option value="'+t.m+'">Board '+t.m+'</option>').join('')
 return `<article class="jr jr-proof">${trail('Proof','Write your own proof','#journal/write')}
 <div class="jr-article">
 <div class="mfeyebrow">Entry 01 &nbsp; / &nbsp; Worked proof · AI-assisted</div>
 <h1>Why the corner costs one point</h1>
 <p class="jr-lede">Four squares in a rectangle give three free choices. The fixed corner can take one away.</p>
 <p>Take a 3 × 3 board with two marks in different rows and different columns. The other mask has just the top-left cell, with weight <i>c</i> = 2²². We will prove that the score is 9 if the two chosen rows and columns include the top-left corner, and 8 otherwise.</p>
 <div class="jr-widget"><div class="jr-links"><label for="jr-board">Try any of the 18 boards</label><select id="jr-board">${options}</select></div>
 <div id="jr-model" aria-live="polite">${inspect(all[9])}</div>
 <p>Dark green cells are marked. Pale green cells complete the rectangle. The same letter means the same number. A zero marks a choice lost inside the rectangle. All cells outside it are zero.</p>
 <div class="jr-links"><button data-jr="example" data-mask="10">10 · inside</button><button data-jr="example" data-mask="17">17 · marked</button><button data-jr="example" data-mask="20">20 · outside</button></div></div>
 <h2>1. Count the boards</h2>
 <p>Omit one row and one column, then choose a diagonal of the remaining four squares. Every allowed board arises exactly once because the two marks determine both omitted lines and the diagonal. There are 3 × 3 × 2 = 18 boards.</p>
 <p>To keep the corner, omit a row other than the first and a column other than the first. That leaves 2 × 2 × 2 = 8 boards. The other 10 miss it.</p>
 <h2>2. Turn rank into a question about choices</h2>
 <p>In a system of linear equations with zero on the right, a pivot fixes one unknown once the free ones have been chosen. Rank counts the pivots. With nine unknowns, this gives a useful rule.</p>
 <div class="jr-equation">rank = 9 − number of free choices</div>
 <p>For example, <i>u = v</i> leaves one free number. Adding <i>u = 0</i> leaves none. That is the only kind of elimination we need.</p>
 <p>Write the marks as a column <i>x</i> of nine zeros and ones, in row order. Let <i>e</i> mark only the fixed corner. The first matrix is <i>A = xxᵀ + c eeᵀ</i>. A column of <i>xxᵀ</i> is either zero or a copy of <i>x</i>. Adding <i>c eeᵀ</i> changes only the first column. Every column is therefore a combination of <i>x</i> and <i>e</i>. A marked square away from the corner gives the column <i>x</i>. The corner column gives either <i>ce</i> or <i>x + ce</i>. We can therefore recover both <i>x</i> and <i>e</i>. They are independent because <i>x</i> has a mark away from the corner. The first rank is <b>2</b>.</p>
 <h2>3. Match opposite squares</h2>
 <p>Put the nine unknowns of the second system <i>Vy = 0</i> back on the board. For a square in row <i>i</i> and column <i>j</i>, find the mark in row <i>i</i> and the mark in column <i>j</i>. Take the row of the second mark and the column of the first. Copy the number at that intersection. If either mark is missing, copy zero. At the fixed corner alone, also add <i>c</i> times the corner number.</p>
 <details><summary>Why does the matrix give this copying rule?</summary>
 <p>Number rows and columns from 1. Let <i>P</i> be the grid of zeros and ones and let <i>h = y₁₁</i>. The lab defines <i>V</i> by subtracting the reshuffled entries of <i>A</i> from the identity matrix (ones on the diagonal, zeros elsewhere). In its row for square <i>(i,j)</i>, the equation becomes</p>
 <div class="jr-equation">y<sub>ij</sub> = ∑<sub>k,l</sub> P<sub>il</sub> P<sub>kj</sub> y<sub>kl</sub> + corner term.</div>
 <p>The corner term is <i>ch</i> at (1,1) and zero elsewhere. Only a mark in row <i>i</i> can give the first factor 1, and only a mark in column <i>j</i> can give the second factor 1. Each is unique if present. That leaves exactly the copying rule.</p></details>
 <p>Temporarily leave out the extra corner term. Outside the rectangle everything is zero. Each marked square copies itself, so choose its value freely. Call them <i>a</i> and <i>b</i>. The two unmarked squares copy each other, so together they contribute one more number, <i>u</i>. That makes three free choices. Every such choice satisfies all nine equations so far.</p>
 <h2>4. Restore the corner term</h2>
 <p><b>Outside the rectangle.</b> The corner equation reads <i>h = ch</i>. Since <i>c ≠ 1</i>, the corner stays zero. We keep all three free numbers.</p>
 <p><b>Inside, on a mark.</b> The equation becomes <i>h = h + ch</i>. Since <i>c ≠ 0</i>, the marked number there must be zero. The other two choices remain free.</p>
 <p><b>Inside, off a mark.</b> Call the opposite number <i>v</i>. It copies the corner, so <i>v = h</i>. The corner equation is <i>h = v + ch</i>. Substituting gives <i>ch = 0</i>, so <i>v = h = 0</i>. This removes just their one shared choice. The two marked numbers remain free.</p>
 <div class="jr-equation">Outside &nbsp; W = 2 + (9 − 3) = 8<br>Inside &nbsp; W = 2 + (9 − 2) = 9</div>
 <p>This explains the one-point difference even when the corner itself is empty. The argument works for every real weight except 0 and 1.</p>
 <details><summary>What if the weight is 1?</summary><p>On board 20 the corner is outside the rectangle. Its equation becomes <i>h = h</i>. That gives one extra choice. The first rank stays 2, so the score drops to 2 + (9 − 4) = 7. The original 511-board search used a different weight.</p><a href="#research/lab/2.3.20.1.1">Test board 20 at weight 1 →</a></details>
 <h2>5. Why do six permutations score 6?</h2>
 <p>Now put one mark in each row and column. There are 3 choices in the first row, 2 in the next and 1 in the last, giving 6 arrangements. Each has three free marked values. Each pair of marks determines two unmarked squares that copy each other. The three pairs account for all six unmarked squares exactly once, giving three more free numbers.</p>
 <p>The fixed corner always lies inside the occupied rows and columns. As before, it removes exactly one choice, leaving 3 + 3 − 1 = 5. The first rank is still 2 by the same column argument.</p>
 <div class="jr-equation">W = 2 + (9 − 5) = 6</div>
 <p><b>What remains.</b> This proves that all six permutations score 6. The claim that every other nonempty board scores at least 8 still rests on enumeration here. With a collision, a square may have to add several numbers instead of copying just one.</p>
 <div class="jr-links jr-end"><a class="mact" href="#research/challenge">Explore the six boards</a><a href="#journal/write">Write a proof step →</a><a href="#journal">Back to the entry</a></div>
 </div></article>`
}

// A separate editor keeps the example out of a reader's own proof record.
const key='mathforge:reflection:1'
const blank=()=>({title:'',answers:prompts.map(()=>''),evidence:'',updated:''})
function load(){
 try{
  const data=JSON.parse(localStorage.getItem(key))
  if(data&&[data.draft,...data.entries].every(e=>typeof e.title==='string'&&typeof e.updated==='string'&&typeof e.evidence==='string'&&Array.isArray(e.answers)&&e.answers.length===prompts.length&&e.answers.every(x=>typeof x==='string')))return data
 }catch{}
 return {draft:blank(),entries:[]}
}
const book=load()
let durable=true
const hasWork=d=>Boolean(d.title.trim()||d.evidence||d.answers.some(x=>x.trim()))
const title=d=>d.title.trim()||d.answers.find(x=>x.trim())?.trim().slice(0,80)||'Untitled investigation'
function status(){
 const parts=[]
 if(hasWork(book.draft))parts.push('Draft · '+title(book.draft))
 if(book.entries.length)parts.push(book.entries.length+' saved '+(book.entries.length===1?'entry':'entries'))
 return parts.join(' · ')
}
function persist(){
 try{localStorage.setItem(key,JSON.stringify(book));durable=true}catch{durable=false}
 const msg=el('jr-status')
 if(msg)msg.textContent=durable?'Saved on this device.':'Storage unavailable. Export before leaving this page.'
 return durable
}
function attach(evidence){
 const d=book.draft
 if(d.evidence&&d.evidence!==evidence&&!confirm('Replace the evidence in your private draft? Your writing will stay.'))return
 d.evidence=evidence;d.updated=new Date().toISOString()
 persist();location.hash='#journal/write'
}
function archive(){
 if(!book.entries.length)return ''
 return '<section class="jr-archive"><h2>Saved entries</h2>'+book.entries.map((d,i)=>`<details>
 <summary>${esc(d.updated.slice(0,10))} · ${esc(title(d))}</summary>
 ${d.evidence?'<p class="jr-source">'+esc(d.evidence)+'</p>':''}
 ${d.answers.map((x,j)=>x.trim()?'<h3>'+prompts[j][0]+'</h3><p>'+esc(x)+'</p>':'').join('')}
 <div class="jr-links"><button data-jr="continue" data-index="${i}">Continue as a new draft</button><button data-jr="export" data-index="${i}">Export Markdown</button></div></details>`).join('')+'</section>'
}
function writeEntry(){
 const d=book.draft
 return `<div class="jr jr-editor">${trail('Write','My Notebook','#notebook')}
 <div class="jr-article"><div class="mfeyebrow">Private to this browser</div>
 <h1>My Research Journal</h1>
 <p>Start with any question. Leave a prompt blank if you are still working on it. Your words stay separate from the founder’s <a href="#journal">example entry</a>.</p>
 <div class="jr-fields">
 <label>Investigation title<input type="text" maxlength="130" id="jr-title" placeholder="A problem I want to understand" value="${esc(d.title)}"></label>
 ${d.evidence?'<div class="jr-source"><b>Attached experiment</b><p>'+esc(d.evidence)+'</p><button data-jr="detach">Remove attachment</button></div>':'<p>Attach a saved <a href="#patterns">pattern observation</a> or choose Attach to private journal in <a href="#voting">Voting</a> or <a href="#chalk">Chalk and sound</a>.</p>'}
 ${prompts.map(([label,help],i)=>`<label><span>0${i+1}</span> ${label}<textarea data-jr-field="${i}" maxlength="4000" rows="${i===5?6:3}" placeholder="${esc(help)}">${esc(d.answers[i])}</textarea></label>`).join('')}
 </div><div class="jr-links"><button class="solid" data-jr="save">Save entry</button><button data-jr="export">Export draft as Markdown</button></div>
 <p id="jr-status" role="status">${!durable?'Storage unavailable. Export before leaving this page.':'Drafts autosave here. Saving an entry starts a fresh draft. Nothing is submitted.'}</p>
 ${archive()}</div></div>`
}
function download(d){
 const body=['# '+title(d),d.updated,'## Evidence',d.evidence||'No experiment attached.',...d.answers.flatMap((a,i)=>['## '+prompts[i][0],a.trim()||'—'])].join('\n\n')+'\n'
 const a=document.createElement('a')
 a.href=URL.createObjectURL(new Blob([body],{type:'text/markdown;charset=utf-8'}))
 a.download='MathForge-Journal-'+d.updated.slice(0,10)+'.md'
 a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1500)
}
main.addEventListener('input',e=>{
 const t=e.target,d=book.draft
 if(t.id==='jr-title')d.title=t.value
 else if(t.dataset.jrField!==undefined)d.answers[+t.dataset.jrField]=t.value
 else return
 d.updated=new Date().toISOString();persist()
})
function changeBoard(m){
 const t=boards[m-1]
 if(!t||!two(t))return
 el('jr-board').value=String(m)
 el('jr-model').innerHTML=inspect(t)
}
main.addEventListener('change',e=>{if(e.target.id==='jr-board')changeBoard(+e.target.value)})
main.addEventListener('click',e=>{
 const button=e.target.closest('[data-jr]')
 if(!button)return
 const {jr:action,index,mask}=button.dataset
 if(action==='example'){changeBoard(+mask);return}
 if(action==='equal'||action==='unequal'){
  el('jr-prediction').textContent=(action==='equal'?'The scores differ by one. ':'Yes, they differ. ')+'Board 10 scores 9 and board 20 scores 8. Which column did the second board leave empty?'
  el('jr-choices').hidden=true
  return
 }
 const d=book.draft
 if(action==='export'){
  const entry=index===undefined?d:book.entries[+index]
  if(!entry||!hasWork(entry)){el('jr-status').textContent='Write a prediction or attach an experiment first.';return}
  download(entry);return
 }
 if(action==='detach'){
  d.evidence='';persist()
  button.closest('.jr-source').remove()
  return
 }
 if(action==='save'){
  if(!d.answers.some(x=>x.trim())){el('jr-status').textContent='Write something under at least one prompt.';return}
  d.updated=new Date().toISOString()
  book.entries.unshift(d)
  book.draft=blank()
  if(!persist()){book.entries.shift();book.draft=d;return}
  main.innerHTML=writeEntry()
  el('jr-status').textContent='Entry saved. Open it below or start a fresh draft above.'
  el('jr-status').scrollIntoView({block:'center'})
 }
 if(action==='continue'){
  if(hasWork(d)&&!confirm('Replace your current draft with this entry? Save or export it first if you want to keep it.'))return
  book.draft=structuredClone(book.entries[+index]);persist()
  main.innerHTML=writeEntry()
  el('jr-title').focus()
 }
})
window.MFJournal={readEntry,proof,writeEntry,status,attach}
})()
