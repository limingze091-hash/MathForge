(()=>{
'use strict'
const host=document.getElementById('journey'),root=host.attachShadow({mode:'open'})
const paths=['start','balance','compression','circlecore'],levels=['Foundations','Olympiad','Undergraduate','Research']
const topics=['Shared labels','Find the minimum','Compress a tensor','CircleCore']
const deep=['cards','arrows','prices','frontier'],full=['The Matching Square','Four Arrows','The Price of a Cut','The Three-Cut Problem']
const defaults={d:2,cut:0,edges:[1,0,0,1],k:2,r:2,m:32,h:2,x:1,y:3.6,s:.05}
const A=structuredClone(defaults),$=id=>root.getElementById(id)
const fmt=(x,n=2)=>String(+x.toFixed(n))
const safe=s=>String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
let level=0,choice=null,tries=[],inMemory=false,drafts=['','','',''],moving=false
const key='mathforge.discovery.v1'
try{
 const saved=JSON.parse(localStorage.getItem(key)||'{}')
 if(Array.isArray(saved.tries))tries=saved.tries
 if(Array.isArray(saved.drafts)&&saved.drafts.length===4)drafts=saved.drafts
}catch{inMemory=true}
const persist=()=>{try{localStorage.setItem(key,JSON.stringify({tries,drafts}));inMemory=false}catch{inMemory=true}}
const range=(id,title,min,max,step=1)=>`<label class="range">${title}<input type="range" id="${id}" data-var="${id}" min="${min}" max="${max}" step="${step}" value="${A[id]}"><output id="v${id}" for="${id}">${A[id]}</output></label>`
const block=(q,p)=>`<details><summary>${q}</summary><p>${p}</p></details>`
const link=(url,text,cls='')=>`<a href="${url}" ${cls?'class="'+cls+'"':''}>${text}</a>`
const file=(name,title,download=false)=>`<a class="btn" href="proof/${name}" ${download?'download':'target="_blank" rel="noopener"'}>${title}</a>`
const evidence=()=>`<section class="evidence" id="record"><div class="overline">Research record &nbsp; / &nbsp; Partial result</div>
<h2>What did the proof establish?</h2><p>The square is a tensor called the equal four-cycle. The project asks how well a sum of two low-rank tensors can reproduce it. The sliders test candidate numbers. The Lean files prove statements about tensors over the real or complex numbers.</p>
<p><a href="#research/background">What I proposed, what the AI derived and where I paused →</a></p>
<div class="files">${file('CircleCore-Note.pdf','Read the 4-page note')}${file('CircleCoreDirect.lean','Lean source',true)}${file('standalone.txt','Verification log')}${file('MathForge-CircleCore.zip','Reproducible project',true)}</div>
<div class="notesgrid"><div><h3>Checked in Lean 4.24.0</h3>
<p>With the original unit directions, positive gap, both rank constraints and nonzero sum, the directional bound holds if <b>2 ≤ d ≤ 2⁸⁷</b>, or for any d ≥ 2 if <b>r ≤ 2⁷⁰</b> or <b>m ≤ d² · 2⁷⁰</b>. The proof covers whole ranges symbolically, including extreme cancellation.</p>
<p style="margin-top:12px"><code>directional72_upto_pow87</code><br><code>directional72_rank70</code></p></div>
<div><h3>Where the direct proof stops</h3>
<p>Lean proves <b>CircleCore ↔ HighOverlapCore</b>. Any directional failure would lead to one with γ² &gt; 12/13 in the same dimension and placement. That step may change the tensors, their ranks and the gap. A proof for all remaining pairs is still missing here.</p>
<p style="margin-top:12px"><code>circleCore_iff_high</code> &nbsp; · &nbsp; ${link('#frontier','Separate three-cut question')}</p></div></div>
${block('Read the precise hypotheses',`Let T be the equal four-cycle and Y = U + V. Flatten U with rows 14 and columns 23 to get rank r. Flatten V with rows 13 and columns 24 to get rank m. Write γ = |⟨T,Y⟩| / (‖T‖ ‖Y‖), using Frobenius norms, and R = 1/γ². Put x = log<sub>d</sub> r, y = log<sub>d</sub> m, s = 4√(log<sub>d</sub>(2R)). The disk inequality is (x + s)² + max(0, y + s − 2)² ≥ 4.</p><p><b>CircleCore</b> quantifies over d &gt; 16 and nonzero U, V, Y with positive absolute overlap. It assumes Re⟨U,V⟩ &lt; −(127/128)‖U‖‖V‖ and (2R)⁷‖Y‖² &lt; ‖U‖² + ‖V‖². The declaration <code>covers_disk</code> proves the inequality under any of nine sufficient alternatives with d ≥ 2 and the nonzero conditions.</p><p><b>Directional72</b> uses unit vectors a, b, c, e in the plane and t &gt; 0. For positive ranks, the constraints are x + t ≤ ‖b − e‖ and y + t ≤ ‖a + b + c + e‖. A zero rank skips its constraint. The target for nonzero Y is γ² ≤ 2 / d<sup>t²/16</sup>.</p><p>${file('Result.lean','Result declarations',true)} ${file('Residual.lean','Remaining conditions',true)}`)}
${block('How to reproduce and interpret the result',`Extract the project, install Lean and mathlib v4.24.0 and follow the README. Run <code>lake update</code>, <code>lake exe cache get</code>, then <code>lake env bash verify.sh</code>. The script compares the frozen base and 14 extension files with the combined source. Inspect the printed hypotheses and axiom reports, then check that the log ends with “PASS standalone”.</p><p>The one-vertex compression estimate follows Zhu, Ren and Liu, <a href="https://arxiv.org/pdf/2612.31998v1" target="_blank" rel="noopener">Sharp Two-Cut Trade-offs and Three-Cut Separations for Restricted Partition Rank</a>, Lemma 6.3 with the third rank zero. Corollary 7.2 motivates the directional target. The separate three-cut question appears in §8.4. The project explores a direct proof that avoids invoking the full arithmetic tensor geometry framework.</p><p>The founder proposed the direct CircleCore approach and most later revisions across the two projects. The founder reports handling the mathematics through the second undergraduate year. AI developed the more advanced arguments and wrote the Lean code. The work predates these exercises. <a href="#research/background">Read the history and join the next investigation</a>. The proof archive documents the scope of the checked results. No claim of research priority is made.`)}
</section>`
function controls(){
 return [
 ()=>`<div class="between"><b>Teams</b><div class="row"><button data-cut="0">14 | 23</button><button data-cut="1">13 | 24</button></div></div>${range('d','Label choices',2,6)}`,
 ()=>range('k','Value of k',1,8),
 ()=>range('h','Masks k',1,8)+range('r','Rank r',1,8)+range('m','Rank m',8,64,8),
 ()=>`<div class="row"><button data-preset="0">Test point</button><button data-preset="1">Ruled out</button><button data-preset="2">Outside</button></div>`+range('x','Rank rate x',0,2,.01)+range('y','Rank rate y',2,4,.01)+range('s','Toll s',.01,.5,.01)
 ][level]()
}
function guide(){
 const response='<div role="status" id="result" class="result" hidden></div>'
 const quiz='<div><div id="q" class="question"></div><div id="answers" class="row"></div></div>'
 return [
 ()=>`<h2>What must both teams know?</h2><p>Neighbors must agree on each shared label. Tap a boxed number, then switch teams. <b>Orange edges cross between teams.</b></p>${quiz}${response}
 ${block('Give me a hint','Ignore edges inside one team. List every possible string of labels on the orange edges. Can two of those strings ever describe the same agreement?')}
 ${block('Why does the rule work?',`Each crossing edge can carry any of d labels, independently. With c crossing edges, the multiplication rule gives d<sup>c</sup> messages. One team can send that string and the other can check it. If two strings had the same message, a matching input for one would fool the check for the other.</p><p>In the matrix of compatible assignments, each shared string gives a separate nonzero all-ones block after grouping rows and columns and ignoring invalid assignments. Each block has rank one, so the rank is d<sup>c</sup>.`)}
`,
 ()=>`<h2>Can you beat 16?</h2><p>Choose an integer k from 1 to 8. As k grows, one cost falls and the other rises. <b>Try to minimize 32/k + 2k.</b> Drag the slider or pick a bar.</p>${quiz}${response}
 ${block('Give me a hint','The product of the two costs is always 64. What happens when they are equal?')}
 ${block('Turn the pattern into a proof','For k &gt; 0, subtract 16 and put the terms over a common denominator.</p><p><b>32/k + 2k − 16 = 2(k − 4)²/k ≥ 0.</b></p><p>Equality occurs exactly at k = 4. This works for every positive real k. For general positive m and r, the same square gives m/k + kr ≥ 2√(mr), with equality at k = √(m/r). If k must be an integer, test the neighboring allowed values.')}
 <p class="small">Olympiad training · Try the full ${link('#quotient','IMO 1988 Problem 6')} investigation for a harder proof.</p>`,
 ()=>`<h2>How close can a sum get?</h2><p>Let T mark valid labelings by 1 and all others by 0. Try to approximate T by Y = U + V ≠ 0. Their absolute cosine γ is 1 for a perfect match up to scale and 0 for orthogonal arrays. Grouping corners as 14 | 23 for U and 13 | 24 for V gives ranks r and m.</p><p><b>Try to force γ ≤ ½</b> with d = 8, r = 2 and m = 32. Each green diagonal wraps around the grid. Change k to balance the two costs from level 2.</p>${response}
 ${block('Where do the two costs come from?',`Use the 14 | 23 cut for U and the 13 | 24 cut for V. At one vertex, select k cyclic diagonals, each with one cell per row and column. The diagram shows their union. After compression, one rank contribution costs m, the other k²r. Averaging the squared overlap over signed versions and normalizing gives <b>γ² ≤ (m/k + kr)/d²</b>.</p><p>The Lean theorem <code>finite_compression</code> proves this for k = j or k = jd, 1 ≤ j ≤ d. The slider explores the cyclic family k = j. Changing r and m tests the bound without constructing U and V.`)}
 ${block('Why try another approach?','The best upper bound from these masks can still be greater than 1, which gives no information beyond the cosine inequality. The research question asks what else the square forces when U and V almost cancel.')}`,
 ()=>`<h2>Is this a counterexample?</h2><p>CircleCore predicts that certain tensor pairs land <b>on or outside</b> the circle of radius 2. Drag the point or adjust the rates. Try to stay inside the circle and above the dashed line.</p>${response}
 ${block('What do the axes mean?',`The coordinates are u = x + s and v = max(0, y + s − 2). The log ranks x and y measure the two cuts. The toll s increases as the match gets worse at fixed dimension. This plot explores y ≥ 2. The orange part of the disk passes one necessary test, x + y + 5s²/32 &gt; 4. Other tests still apply, including s &lt; 3/7.`)}
 ${block('Why the test point matters',`At x = 1, y = 18/5, s = 1/20, the squared distance is 153/40 = 3.825. Take d = 2⁶⁴⁰⁰ and R = 1 at the scalar level. Even for every real k, kd² ≤ d³ + k²d ≤ d<sup>18/5</sup> + k²d, since d² − kd + k² ≥ 0. Thus every positive compression size allows γ = 1 in this numerical test.</p><p>The theorem <code>scalar_limits</code> checks the obstruction. A genuine counterexample would require actual tensors with those ranks, overlap and cancellation. The point alone gives none of them.`)}
 <p class="small"><a href="#research/challenge">Join the open lab</a> to test the ranks of actual small tensor pairs and contribute your next question.</p>`
 ][level]()
}
const styles=`
:host{display:block;--paper:#fbfaf5;--ink:#152f32;--muted:#516661;--green:#096454;--line:#d5dfd9;--orange:#b74c23;--serif:MFS,Georgia,serif;background:var(--paper);min-height:100vh;font:16px/1.55 MF,system-ui,sans-serif;color:var(--ink);overflow-wrap:anywhere}
*{box-sizing:border-box}
[hidden]{display:none!important}
a,button,input,summary{touch-action:manipulation}
button,textarea,input{font:inherit;color:inherit}
button,a,summary{cursor:pointer}
:focus-visible{outline:3px solid #be561e;outline-offset:4px}
a{color:var(--green);font-weight:700;text-underline-offset:4px}
a:hover{color:#9d3e19}
button,.btn{display:inline-flex;justify-content:center;align-items:center;gap:8px;padding:10px 16px;border:1px solid #c9d6cf;background:#fff;color:var(--ink);border-radius:8px;font-size:.92rem;line-height:1.35;font-weight:700;text-decoration:none}
button:hover,.btn:hover{border-color:var(--green);color:var(--green);background:#eef6f1}
.solid,button[aria-pressed=true]{background:var(--green);border-color:var(--green);color:white}
.solid:hover,button[aria-pressed=true]:hover{background:#104b40;color:white}
.plain{padding:6px 0;background:none;border:none;color:var(--green)}
.wrap{width:min(1160px,91%);margin:auto}
header{border-bottom:1px solid var(--line);background:#fffefb}
nav,.row,.between,.brand,.files,.tabs a,footer{display:flex;gap:12px;align-items:center;flex-wrap:wrap}
nav,.between,footer{justify-content:space-between}
nav{min-height:74px}
nav a,.brand{text-decoration:none;color:var(--ink)}
.brand{font:700 1.48rem var(--serif);letter-spacing:-1px;gap:9px}
.brand svg{width:33px}
.navlinks{gap:28px;font-size:.93rem}
.navlinks button{color:var(--ink)}
.navlinks .btn{background:none;border-color:#93a9a1}
.navlinks .btn:hover{background:#fff}
h1,h2,h3,p{margin:0}
h1,h2,h3{font-family:var(--serif);letter-spacing:-.04em;line-height:1.18}
h1{font-size:clamp(2.25rem,3.88vw,3.75rem);font-weight:400;letter-spacing:-.053em;margin:9px 0 12px}
h1 em{font-style:normal;color:var(--green)}
.lead{display:flex;justify-content:space-between;align-items:center;gap:20px;padding:28px 0 19px}
.lead p{font-size:1.06rem;color:var(--muted)}
.overline{font-size:.78rem;font-weight:700;letter-spacing:.14em;text-transform:uppercase;color:var(--green)}
.overline:before{content:"";display:inline-block;width:8px;height:8px;margin-right:9px;background:#dd7641;transform:rotate(45deg);vertical-align:1px}
.tabs{display:grid;grid-template-columns:repeat(4,1fr);gap:0;border-bottom:1px solid #c6d5ce}
.tabs a{color:var(--muted);gap:13px;text-decoration:none;position:relative;padding:14px 10px 17px;flex-wrap:nowrap;line-height:1.35}
.tabs a:first-child{padding-left:0}
.tabs b{display:grid;place-items:center;border-radius:50%;width:35px;height:35px;border:1px solid #c1d3c9;flex-shrink:0;font-weight:400}
.tabs strong{display:block;font-size:1.03rem;letter-spacing:-.015em}
.tabs small{font-size:.875rem;font-weight:400}
.tabs a[aria-current],.tabs a:hover{color:var(--green)}
.tabs a[aria-current] b{background:var(--green);color:white;border-color:var(--green)}
.tabs a[aria-current]:after,.tabs a:hover:after{content:"";position:absolute;bottom:-1px;left:0;right:0;height:3px;background:var(--green)}
.lab{display:grid;grid-template-columns:1.13fr 1fr;background:white;border:1px solid var(--line);border-radius:16px;overflow:hidden;margin:20px 0 14px;box-shadow:0 7px 18px #173f3105}
.work{background:#eef5ef;display:flex;flex-direction:column;position:relative;border-right:1px solid var(--line);min-width:0}
.plot{display:flex;flex-direction:column;justify-content:center;flex:1;background:radial-gradient(#b9ccc1a1 .85px,transparent 1px) center center / 17px 17px;min-height:305px;padding:6px 10px 8px}
.plot svg{width:100%;height:auto;max-height:335px;display:block;overflow:visible;font-family:MF,sans-serif;font-size:16px;fill:var(--ink)}
.plot [data-edge],.plot [data-bar]{cursor:pointer}
.plot [data-edge]:hover rect,.plot [data-edge]:focus rect{stroke-width:3px;stroke:var(--green)}
.plot [data-bar]:hover{opacity:.74}
.plothead{padding:16px 22px 0;color:#355d52;font-weight:700;font-size:.9rem}
.plothead .plain{font-weight:400}
.controls{background:#f6f9f5;padding:16px 22px;display:grid;gap:9px;border-top:1px solid var(--line)}
.controls .row{gap:6px}
.controls button{padding:8px 13px}
label.range{display:grid;grid-template-columns:minmax(94px,auto) 1fr 46px;align-items:center;gap:12px;font-size:.93rem;font-weight:700}
input[type=range]{width:100%;min-width:0;accent-color:var(--green);margin:0;cursor:pointer;height:26px;touch-action:pan-y}
output{font-variant-numeric:tabular-nums;text-align:right;font-size:1rem}
.guide{padding:clamp(21px,2.2vw,32px);display:flex;flex-direction:column;align-items:stretch;gap:13px;min-width:0}
h2{font-size:clamp(1.65rem,2.25vw,2.2rem);font-weight:400}
.guide p,.explain p,details p,.evidence p,.more p{color:var(--muted)}
.guide b{color:var(--ink)}
.guide .row{gap:8px}
.question{font-weight:700;margin:2px 0 10px}
.guide .answer{min-width:64px}
.result{font:400 1.15rem/1.45 var(--serif);color:var(--green);padding:12px 16px;background:#f0f6f2;border-left:3px solid #88b29e;border-radius:0 7px 7px 0}
.result.warn{color:#893915;background:#fff3e7;border-color:#d46835}
.result small{font:400 .94rem/1.5 MF,sans-serif;display:block;margin-top:6px}
details{border-top:1px solid var(--line);padding:13px 0 0}
summary{font-weight:700;color:var(--green)}
details p{margin:10px 0 0}
.go{margin-top:auto;padding-top:6px}
.small{font-size:.9rem;color:var(--muted)}
.openCall{display:flex;align-items:center;justify-content:space-between;gap:22px;padding:23px 26px;margin:0 0 26px;border-radius:13px;background:#ebf2ea;border:1px solid var(--line)}.openCall h2{font-size:1.65rem;margin:8px 0}.openCall .btn{flex-shrink:0}.openCall p{color:#47655d}.openCall+p{display:none}
@media(max-width:740px){.openCall{display:block;padding:20px}.openCall .btn{margin-top:14px}.navlinks{flex-wrap:wrap}}
.under{padding:0 2px 20px}
.under a{text-decoration:none}
.evidence,.more{padding:32px 0 30px;border-top:1px solid var(--line)}
.evidence h2,.more h2{margin:8px 0 12px}
.evidence p,.more p{max-width:84ch}
.files{margin-top:20px;gap:9px}
.notesgrid{display:grid;grid-template-columns:1fr 1fr;gap:24px;margin:26px 0}
h3{font-size:1.32rem;margin:0 0 8px;letter-spacing:-.027em}
.notesgrid>div{padding:24px;border:1px solid var(--line);background:#fff;border-radius:12px}
.notesgrid>div:last-child{background:#faf2e5;border-color:#efdfc9}
code{font-size:.9em;color:var(--green);overflow-wrap:anywhere;white-space:normal}
.more .row{gap:16px;margin-top:14px}
footer{border-top:1px solid var(--line);padding:24px 0 40px}
dialog{padding:26px;border:1px solid var(--line);border-radius:16px;max-height:90dvh;width:min(94%,610px);color:inherit;box-shadow:0 12px 90px #102c2b29}
dialog::backdrop{background:#15323063}
dialog p{margin:12px 0}
dialog article{margin:16px 0;border-top:1px solid var(--line);padding-top:14px}
dialog textarea{display:block;width:100%;resize:vertical;min-height:120px;padding:12px;border:1px solid #aec7ba;border-radius:8px;margin:8px 0 16px}
dialog article p{white-space:pre-wrap}
dialog h2{font-size:1.68rem}
dialog .danger{color:#973e19}
@media(max-width:890px){
 .wrap{width:94%}.tabs a{gap:7px;padding:12px 4px}.tabs strong{font-size:.95rem}.tabs small{font-size:.8rem}
 .lab{grid-template-columns:1fr 1fr}.guide{padding:20px}.navlinks{gap:15px}.plot{min-height:255px}
 .under{gap:8px}.controls{padding:12px}.plothead{padding:10px 13px 0}
}
@media(max-width:740px){
 .wrap{width:91%}nav{gap:8px;padding:12px 0}.brand{font-size:1.3rem}.brand svg{width:28px}
 .navlinks{width:100%;justify-content:space-between;gap:6px;font-size:.85rem}.navlinks .btn{position:absolute;top:12px;right:4.5%;font-size:.82rem;padding:7px 12px}.navlinks button{font-size:.85rem}
 .lead{padding:22px 0 12px}.lead p{font-size:.96rem}h1{font-size:clamp(2.1rem,8vw,3rem);line-height:1.11;margin:8px 0 12px}
 .tabs a{display:block;padding:12px 0;text-align:center}.tabs small{display:none}.tabs b{margin:0 auto 6px;width:29px;height:29px}
 .tabs strong{font-size:clamp(.74rem,3.15vw,.92rem);letter-spacing:-.03em}
 .lab{grid-template-columns:1fr;margin-top:16px}.work{border-right:0;border-bottom:1px solid var(--line)}
 .plot{min-height:0;padding:3px 4px}.plot svg{max-height:296px}.plothead,.plothead button,.controls button{font-size:.85rem}
 .controls .between{gap:9px}.guide{padding:20px;gap:13px}.notesgrid{grid-template-columns:1fr;gap:12px}
 .under{align-items:start;flex-direction:column}.files{align-items:stretch}
 .files .btn{flex:auto}.more,.evidence{padding:25px 0}
}
@media(max-width:380px){.tabs a:nth-child(3) strong{font-size:0}.tabs a:nth-child(3) strong:after{content:"University";font-size:.74rem}.guide{padding:16px}.controls button{padding:7px 10px}}
@media(prefers-reduced-motion:no-preference){button,a{transition:background-color .15s,color .15s}}
:host{min-height:0;background:none;--green:#076650;--line:#d8e3df}
.study{padding:24px 0 30px}.labtitle,.trailnav,.trailnav a{display:flex;align-items:center}
.labtitle{justify-content:space-between;gap:12px;flex-wrap:wrap}
.labtitle h1,.proofpage h1{font-size:clamp(2rem,3.2vw,2.75rem);letter-spacing:-.045em;margin:4px 0 0}
.labtitle .row{gap:22px}
.labtitle a,.go a,.trailnav a{font-size:.93rem;text-decoration:none}
.labtitle a:hover,.go a:not(.btn):hover{text-decoration:underline}
.labtitle .record{background:var(--green);color:white;font-size:.94rem;padding:10px 16px}
.labtitle .record:hover{background:#104b40}
.overline:before{display:none}.overline{letter-spacing:.095em}
.lab{margin:19px 0 20px;box-shadow:none;background:#fff;align-items:start;overflow:visible}
.work{position:sticky;top:10px;overflow:hidden;border-radius:15px 0 0 15px;align-self:start}
.plothead{padding:11px 20px 0}
.plot{padding:4px 9px;min-height:clamp(230px,37vh,340px)}
.plot svg{max-height:clamp(245px,40vh,345px)}
.controls{padding:13px 20px;gap:7px}
.s3 .plot svg{max-height:clamp(220px,33vh,290px)}
.s3 .plot{min-height:220px}
.guide{align-self:stretch;padding:24px 28px;gap:12px}
.guide h2{font-size:clamp(1.54rem,2.08vw,1.94rem)}
.guide .small{font-size:.92rem}
.guide .go{margin-top:auto;padding-top:10px}
details{padding-top:11px}
.go .btn{padding:9px 15px}
.trailnav{gap:10px;flex-wrap:wrap;justify-content:space-between;padding:6px 0 17px}
.trailnav a{gap:9px;color:#536864;font-weight:400}
.trailnav span{display:grid;place-items:center;border:1px solid var(--line);border-radius:50%;width:29px;height:29px;font-size:.875rem}
.trailnav [aria-current],.trailnav a:hover{color:var(--green);font-weight:700}
.trailnav [aria-current] span{color:white;background:var(--green);border-color:var(--green)}
.proofpage{max-width:1020px;padding:32px 0 50px}.proofpage h1{margin:10px 0 15px}.proofpage .evidence{border:none;padding:0 0 28px}
@media(min-width:741px){.lab{grid-template-columns:minmax(0,1.12fr) minmax(0,1fr);background:linear-gradient(to right,#f2f8f3 50%,white 50%)}.guide{background:white;border-radius:0 15px 15px 0}.work{box-shadow:inset -1px 0 var(--line)}}
@media(max-width:920px){.guide{padding:18px}.go{gap:10px}.trailnav{gap:9px}.guide .answer{min-width:50px;padding:8px}}
@media(max-width:740px){.study{padding-top:17px}.labtitle{gap:11px}.labtitle .row{width:100%;justify-content:space-between}.labtitle .record{padding:7px 12px;font-size:.91rem}.lab{margin-top:13px}.work{position:relative;top:auto;border-radius:15px 15px 0 0}.plot,.s3 .plot{min-height:0}.plot svg,.s3 .plot svg{max-height:285px}.controls{padding:12px 14px}.plothead{padding:9px 13px 0}.trailnav{display:grid;grid-template-columns:1fr 1fr;gap:13px}.trailnav a{font-size:.875rem}.guide .go{flex-wrap:wrap}.go .btn{font-size:.88rem}.guide .answer{min-width:51px}.proofpage{padding-top:20px}}


`;
const green='#126957',orange='#bd5324',ink='#183a38',slate='#4966a0',muted='#537069'
const rect=(x,y,w,h,fill,r=0,attr='')=>`<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${r}" fill="${fill}" ${attr}/>`
const txt=(x,y,t,size=16,color=ink,anchor='middle',attr='')=>`<text x="${x}" y="${y}" font-size="${size}" fill="${color}" text-anchor="${anchor}" ${attr}>${t}</text>`
const line=(x,y,X,Y,color='#b4c9c0',width=1,other='')=>`<line x1="${x}" x2="${X}" y1="${y}" y2="${Y}" stroke="${color}" stroke-width="${width}" ${other}/>`
const svg=(desc,inner,attr='')=>`<svg role="group" aria-label="${desc}" viewBox="0 0 520 320" ${attr}>${inner}</svg>`
const repeat=(n,f)=>Array.from({length:n},(_,i)=>f(i)).join('')
const bold='font-weight="700"'
const act=(attr,label)=>`role="button" tabindex="0" aria-label="${label}" ${attr}`
function square(){
 const {d,cut,edges}=A, all=cut===1
 const positions=[[132,67],[388,67],[388,242],[132,242]]
 const cross=all?[0,1,2,3]:[0,2]
 let p=all?'':line(260,6,260,301,'#839d8e',1.8,'stroke-dasharray="6 5"')
 p+=positions.map(([x,y],i)=>{
   const [xx,yy]=positions[(i+1)%4],active=cross.includes(i)
   const a=(x+xx)/2,b=(y+yy)/2,c=active?orange:'#556c66'
   return line(x,y,xx,yy,active?'#e08250':'#9aada6',active?5:3)+
    `<g ${act(`data-edge="${i}"`,`Change edge ${i+1}, currently ${edges[i]}`)}>${rect(a-27,b-22,54,44,'#fffefb',9,`stroke="${c}" stroke-width="1.6"`)}${txt(a,b+8,edges[i],23,c,'middle',bold)}</g>`
 }).join('')
 p+=positions.map(([x,y],i)=>{
   const a=i===0||i===(all?2:3),c=a?green:slate
   return `<circle cx="${x}" cy="${y}" r="36" fill="${c}" stroke="#fff" stroke-width="3"/>`+
     txt(x,y+1,i+1,25,'white','middle',bold)+txt(x,y+20,a?'A':'B',14,'white')+
     txt(x+(x<260?-45:45),y+6,`(${edges[(i+3)%4]}, ${edges[i]})`,16,c,x<260?'end':'start',bold)
 }).join('')
 p+=line(132,303,159,303,'#e08250',5)+txt(169,308,'Shared labels',15,ink,'start')+line(303,303,330,303,'#9aada6',3)+txt(340,308,'Internal',15,ink,'start')
 return svg(`Teams ${all?'13 vs 24':'14 vs 23'}. Each label has ${d} choices.`,p)
}
function bars(){
 const {k}=A
 let p=rect(82,12,14,14,green,3)+txt(104,25,'32 / k',17,ink,'start')+rect(194,12,14,14,'#e88c54',3)+txt(216,25,'2k',17,ink,'start')+txt(442,25,'Sum = '+fmt(32/k+2*k),18,ink,'end',bold)
 p+=repeat(5,i=>line(52,265-50*i,485,265-50*i,'#b0c8bc',1,'stroke-dasharray="3 4"')+txt(41,270-50*i,i*8,15,muted,'end'))
 p+=repeat(8,i=>{
   const n=i+1,x=78+54*i,f=200/n,g=12.5*n
   return `<g ${act(`data-bar="${n}"`,`Try k equal to ${n}`)}>${rect(x-24,40,48,260,'transparent')}${rect(x-18,265-f,36,f,green,3)}${rect(x-18,265-f-g,36,g,'#e88c54',3)}
   ${n===k?rect(x-22,261-f-g,44,f+g+8,'none',5,`stroke="${ink}" stroke-width="2"`)+txt(x,250-f-g,fmt(32/n+2*n,1),17,ink,'middle',bold)+rect(x-16,276,32,31,green,7):''}${txt(x,298,n,17,k===n?'white':ink)}</g>`
 })
 return svg('Stacked costs from k equal to 1 through 8',p+txt(38,298,'k',17,green,'end',bold))
}
function matrix(){
 const {r,m,h}=A
 let p=txt(142,27,'8 × 8 row mask',18,ink,'middle',bold)
 p+=repeat(64,i=>{
  const row=i>>3,col=i%8,on=(col-row+8)%8<h
  return rect(25+30*col,43+row*30,26,26,on?green:'#d7e4db',4)
 })
 const f=m/h,g=h*r
 p+=txt(142,307,`${8*h} cells selected`,16,green)+txt(298,69,'First cost',16,muted,'start')+
  txt(298,103,`${m} / ${h} = ${fmt(f)}`,22,ink,'start',bold)+txt(298,148,'Second cost',16,muted,'start')+
  txt(298,182,`${h} × ${r} = ${g}`,22,ink,'start',bold)+line(298,204,492,204)+
  txt(298,239,'Divide by 8²',16,muted,'start')+txt(298,275,`γ² ≤ ${fmt((f+g)/64,4)}`,23,green,'start',bold)
 return svg('Cyclic row mask with '+h+' selected entries in each row and column',p)
}
function diskData(){
 const {x,y,s}=A,u=x+s,v=Math.max(0,y+s-2),z=u*u+v*v,trade=x+y+5*s*s/32
 return {u,v,z,trade,ok:z>=4-1e-10,excluded:trade<=4+1e-10||s>=3/7}
}
function disk(){
 const {u,v}=diskData(),{s}=A
 const X=u=>62+105*u,Y=v=>276-105*v,b=2+2*s-5*s*s/32
 let p=`<defs><clipPath id="quarter"><path d="M62 276V66 A210 210 0 0 1 272 276Z"/></clipPath></defs>`
 p+=`<path d="M62 276V66 A210 210 0 0 1 272 276Z" fill="#d6e8df"/><path d="M62 ${Y(b)}V-70H410V276H${X(b)}Z" fill="#fac79e" clip-path="url(#quarter)"/>`
 p+=repeat(6,i=>line(X(i/2),13,X(i/2),276,'#b8ccc1',1,'stroke-dasharray="3 4"')+line(62,Y(i/2),328,Y(i/2),'#b8ccc1',1,'stroke-dasharray="3 4"'))
 p+=line(62,276,332,276,ink,1.6)+line(62,276,62,7,ink,1.6)+txt(337,296,'u',18,ink)+txt(42,20,'v',18,ink)
 p+=repeat(5,i=>txt(X(i/2),300,i/2,15)+ (i?txt(48,Y(i/2)+5,i/2,15,ink,'end'):''))
 p+=`<path d="M62 66 A210 210 0 0 1 272 276" stroke="${green}" stroke-width="3" fill="none"/>`
 p+=line(X(Math.max(0,b-2.5)),Y(Math.min(2.5,b)),X(Math.min(b,2.5)),Y(Math.max(0,b-2.5)),orange,2,'stroke-dasharray="6 4"')
 p+=line(62,276,X(u),Y(v),ink,1.7)+`<circle cx="${X(u)}" cy="${Y(v)}" r="11" fill="#fff" stroke="${ink}" stroke-width="2"/><circle cx="${X(u)}" cy="${Y(v)}" r="6.5" fill="${orange}"/>`
 p+=txt(360,57,'Your point',17,ink,'start',bold)+txt(360,83,`(${fmt(u)}, ${fmt(v)})`,19,ink,'start')+
 line(360,119,390,119,green,3)+txt(360,143,'Radius 2',16,green,'start')+line(360,172,395,172,orange,2,'stroke-dasharray="6 4"')+txt(360,197,'Trade bound',16,orange,'start')+
 rect(360,221,26,16,'#fac79e',3)+txt(360,259,'Needs another',15,ink,'start')+txt(360,279,'test',15,ink,'start')
 return svg('Scalar disk test, with point at '+fmt(u)+', '+fmt(v)+'. Use sliders below to move it.',p,'data-disk="true" style="touch-action:none;cursor:crosshair"')
}
function feedback(){
 const el=$('result')
 let msg='',warn=false
 if(level===0){
  const c=A.cut?4:2,n=A.d**c
  $('q').textContent=`With ${A.d} choices per edge, how many different strings of shared labels are possible?`
  if(!$('answers').children.length)$('answers').innerHTML=[A.d,A.d**2,A.d**3,A.d**4].map(a=>`<button class="answer" data-ans="${a}">${a}</button>`).join('')
  if(choice!==null){
   warn=choice!==n
   msg=warn?`Try counting only the ${c} orange edges.<small>Each has ${A.d} choices. Write down a string, then change just one position.</small>`:`Yes, ${repeat(c,()=>A.d).split('').join(' × ')} = ${n}.<small>Switch teams and check which labels now matter.</small>`
  }
  root.querySelectorAll('[data-cut]').forEach(el=>el.setAttribute('aria-pressed',+el.dataset.cut===A.cut))
 }else if(level===1){
  $('q').textContent='Which k makes the sum smallest?'
  if(!$('answers').children.length)$('answers').innerHTML=[2,3,4,5].map(a=>`<button class="answer" data-ans="${a}">${a}</button>`).join('')
  if(choice!==null){
   warn=choice!==4
   msg=warn?`At k = ${choice}, the sum is ${fmt(32/choice+2*choice)}.<small>Can you bring the two costs closer together?</small>`:`Yes. Both costs are 8.<small>Can you prove the sum never drops below 16, even between the bars?</small>`
  }
 }else if(level===2){
  let value=(A.m/A.h+A.h*A.r)/64
  msg=`γ ≤ ${fmt(Math.sqrt(Math.min(value,1)),4)}<small>${value>1?'The estimate is weaker than γ ≤ 1.':value<=.25?'This bound forces γ ≤ ½. Change one rank and try again.':'This estimate still allows γ above ½. Can you lower the sum?'}</small>`
 }else{
  const {z,trade,ok,excluded}=diskData()
  warn=!ok&&!excluded
  msg=`u² + v² = ${fmt(z,4)} ${ok?'≥':'&lt;'} 4<small>${ok?'The point meets the disk inequality.':excluded?(A.s>=3/7?'A failure requires s < 3/7. This point is ruled out.':'The trade bound rules out a tensor failure here.'): 'Inside the disk. These numbers pass two tests, but no tensor pair has been constructed.'} Trade expression ≈ ${fmt(trade,5)}.</small>`
 }
 root.querySelectorAll('[data-ans]').forEach(el=>el.setAttribute('aria-pressed',+el.dataset.ans===choice))
 el.hidden=!msg
 el.innerHTML=msg
 el.classList.toggle('warn',warn)
}
function refresh(){
 root.querySelectorAll('[data-var]').forEach(el=>{el.value=A[el.id];$('v'+el.id).textContent=A[el.id]})
 $('plot').innerHTML=[square,bars,matrix,disk][level]()
 feedback()
}
function snapshot(){
 const {d,cut,edges,k,r,m,h,x,y,s}=A
 if(level===0)return `d = ${d}, teams ${cut?'13 | 24':'14 | 23'}, clockwise labels ${edges.join(', ')}. ${cut?4:2} crossing edges.`
 if(level===1)return `k = ${k}. Sum = 32/${k} + 2 × ${k} ≈ ${fmt(32/k+2*k,5)}.`
 if(level===2)return `d = 8, r = ${r}, m = ${m}, k = ${h}. Upper bound for γ² ≈ ${fmt((m/h+h*r)/64,5)}.`
 const D=diskData()
 return `x = ${x}, y = ${y}, s = ${s}. Disk value ${fmt(D.z,5)}, trade expression ${fmt(D.trade,6)}. Scalar trial only.`
}
const prompts=['Which changes affect the number of messages? Explain why.','How would you prove your minimum for every k?','Which choice of k worked best? Predict what happens if r doubles.','What extra tensor condition could rule out this point? How would you test it?']
function notebook(){
 $('book').innerHTML=`<div class="between"><h2>My field notes</h2><button data-do="close">Close</button></div>
 <p class="small">${inMemory?'Storage unavailable. Export before leaving.':'Private to this browser. Export a copy to keep your work.'}</p>
 <p><b>${topics[level]}</b><br>${safe(snapshot())}</p><label for="idea">${prompts[level]}</label>
 <textarea id="idea" placeholder="I noticed…" maxlength="5000">${safe(drafts[level])}</textarea>
 <div class="row"><button data-do="save" class="solid">Save trial</button><button data-do="export">Export notes</button></div>
 <p role="status" class="small">${tries.length} saved ${tries.length===1?'trial':'trials'}</p>
 ${tries.map((t,i)=>`<article><b>${safe(topics[t.l])}</b><p class="small">${safe(t.obs)}</p><p>${safe(t.note)}</p><div class="between"><button data-load="${i}">Reopen trial</button><button class="plain danger" data-remove="${i}">Remove</button></div></article>`).join('')}`
 if(!$('book').open)$('book').showModal()
 $('book').scrollTop=0
 $('count').textContent=tries.length?' ('+tries.length+')':''
}
function download(){
 const list=tries.map(t=>`${topics[t.l]}\n${t.obs}\n${t.note}`)
 drafts.forEach((v,i)=>{if(v.trim())list.push(`${topics[i]} · Draft\n${v}`)})
 if(!list.length)list.push(snapshot())
 const a=document.createElement('a')
 a.href=URL.createObjectURL(new Blob([['MathForge · My field notes',...list].join('\n\n')],{type:'text/plain;charset=utf-8'}))
 a.download='MathForge-Field-Notes.txt';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
function show(hash){
 const [part,view]=hash.split('/')
 const z=paths.indexOf(part)
 $('book')?.close()
 moving=false
 if(part==='proof'){
  document.title='Proof files · MathForge'
  root.innerHTML=`<style>${styles}</style><main class="wrap proofpage">${evidence().replace('<h2>What did the proof establish?</h2>','<h1>What did the proof establish?</h1>')}<div class="row"><a class="btn" href="#circlecore">Test CircleCore</a><a class="btn" href="#research/background">See the remaining case</a></div></main>`
  return true
 }
 if(z<0)return false
 level=z;choice=null
 document.title=topics[z]+' · MathForge'
 const primary=['Find the minimum','Compress a tensor','Test CircleCore','Read the proof record']
 const next=['balance','compression','circlecore','proof']
 root.innerHTML=`<style>${styles}</style>
 <main class="wrap study s${z}">
 <div class="labtitle"><div><div class="overline">${levels[z]} · Level ${z+1} of 4</div><h1>${topics[z]}</h1></div>
 <div class="row"><a href="#catalog/${levels[z].toLowerCase()}">${levels[z]} labs</a><button class="record" data-do="book">Record a trial<span id="count">${tries.length?' ('+tries.length+')':''}</span></button></div></div>
 <section class="lab"><div class="work"><div class="plothead between"><span>${['Change any boxed label','Pick a bar to test its cost','Cyclic masks at one vertex','Drag the point or use the sliders'][level]}</span><button class="plain" data-do="reset">Reset</button></div>
 <div id="plot" class="plot"></div><div class="controls">${controls()}</div></div>
 <div class="guide">${guide()}<div class="between go"><a href="#${z===3?'research/challenge':deep[z]}">${z===3?'Try the grid challenge':'Full lab · '+full[z]}</a><a class="btn solid" href="#${next[z]}">${z===3?primary[z]:'Next level'}</a></div></div></section>
 <div class="trailnav" role="navigation" aria-label="Levels">${paths.map((id,i)=>`<a href="#${id}" ${i===level?'aria-current="step"':''}><span>${i+1}</span>${levels[i]}</a>`).join('')}</div>
 </main><dialog id="book" aria-label="My field notes"></dialog>`
 refresh()
 if(view==='notes'){
  try{history.replaceState(null,'','#'+part)}catch{}
  requestAnimationFrame(()=>{if($('book')&&!host.hidden)notebook()})
 }
 return true
}

function usePreview(i,n){
 if(i===0){A.cut=n%2;A.d=2;A.edges=[0,1,0,1].map(x=>x^(n>>1))}
 if(i===1)A.k=[4,2,6,3][n]
 if(i===2){A.h=n+1;A.r=2;A.m=32}
 if(i===3){
  const a=[.9,.43,1.25,.69][n],r=[96,117,78,108][n]/55
  A.s=.05;A.x=+(Math.cos(a)*r-.05).toFixed(2);A.y=+(2+Math.sin(a)*r-.05).toFixed(2)
 }
}

function change(v){
 if(v==='d'){A.edges=A.edges.map(n=>n%A.d);$('answers').innerHTML='';choice=null}
 if(v==='k')choice=null
 refresh()
}
root.addEventListener('input',e=>{
 const el=e.target
 if(el.id==='idea'){drafts[level]=el.value;persist()}
 if(el.dataset.var){A[el.id]=+el.value;change(el.id)}
})
root.addEventListener('keydown',e=>{
 if(e.target.matches('g[role=button]')&&(e.key==='Enter'||e.key===' ')){
  e.preventDefault();e.target.dispatchEvent(new MouseEvent('click',{bubbles:true}))
 }
})
root.addEventListener('click',e=>{
 const el=e.target.closest('button,g[role=button],a')
 if(!el)return
 if(el.getAttribute('href')==='#proof'&&location.hash==='#proof')$('record').scrollIntoView()
 const q=el.dataset
 if(q.do==='reset'){
  for(const id of [['d','edges','cut'],['k'],['r','h','m'],['x','y','s']][level])A[id]=structuredClone(defaults[id])
  choice=null;if(level<2)$('answers').innerHTML=''
  refresh()
 }
 if(q.do==='book')notebook()
 if(q.do==='close')$('book').close()
 if(q.do==='save'){
  tries.unshift({l:level,obs:snapshot(),note:drafts[level],state:structuredClone(A)})
  drafts[level]='';persist();notebook()
 }
 if(q.do==='export')download()
 if(q.remove!=null){tries.splice(+q.remove,1);persist();notebook()}
 if(q.load!=null){
  const t=tries[+q.load]
  for(const id of [['d','edges','cut'],['k'],['r','h','m'],['x','y','s']][t.l])A[id]=structuredClone(t.state[id])
  $('book').close()
  if(location.hash==='#'+paths[t.l])show(paths[t.l]);else location.hash=paths[t.l]
 }
 if(q.edge!=null||q.bar!=null){
  const key=q.edge!=null?'edge':'bar'
  if(q.edge!=null)A.edges[+q.edge]=(A.edges[+q.edge]+1)%A.d
  else{A.k=+q.bar;choice=null}
  refresh();root.querySelector(`[data-${key}="${q[key]}"]`)?.focus({preventScroll:true})
 }
 if(q.cut!=null){A.cut=+q.cut;choice=null;refresh()}
 if(q.ans!=null){choice=+q.ans;if(level===1)A.k=choice;refresh()}
 if(q.preset!=null){[A.x,A.y,A.s]=[[1,3.6,.05],[.8,3,.05],[1.4,3.6,.05]][+q.preset];refresh()}
})
function move(e){
 const g=$('plot').querySelector('[data-disk]')
 if(!g)return
 const pt=new DOMPoint(e.clientX,e.clientY).matrixTransform(g.getScreenCTM().inverse())
 const limit=x=>Math.max(0,Math.min(2,Math.round(x*100)/100))
 A.x=limit((pt.x-62)/105-A.s);A.y=+(2+limit((276-pt.y)/105-A.s)).toFixed(2)
 refresh()
}
root.addEventListener('pointerdown',e=>{
 if(e.target.closest('[data-disk]')&&e.isPrimary&&e.button===0){
  moving=true;$('plot').setPointerCapture(e.pointerId);move(e)
 }
})
root.addEventListener('pointermove',e=>{if(moving&&e.isPrimary)move(e)})
for(const name of ['pointerup','pointercancel','lostpointercapture'])root.addEventListener(name,()=>{moving=false})
window.MathForgeTour={show,usePreview,data:()=>({tries,drafts})}
})();
