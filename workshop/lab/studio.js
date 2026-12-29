// Community proof workshop
function communityHome5(){workshop5.home()}
function studioRoute5(id){return workshop5.route(id)}
const workshop5=(()=>{
const F=model5, stages={draft:'Private draft',pending:'In review',changes:'Revision requested',published:'Published'}
const examples={
 tree:{"title": "What changes when a leaf falls?", "question": "A tree is a connected graph with no cycles. How many edges can a tree with $n$ vertices have? Prove your answer for every positive integer $n$.", "level": "start", "kind": "known", "status": "complete", "object": "graph", "needs": "Two vertices are neighbors if an edge joins them. A leaf has just one neighbor.", "move": "Select vertex 3 and attach a leaf. Save a trial. Switch to remove and delete a leaf. Compare with deleting an interior vertex.", "notice": "Record the vertices, edges and components. Which moves keep a tree connected?", "stress": "Add an edge between the ends of the original path. What fails? Can a disconnected graph have the same edge count as a tree?", "bridge": "Can every tree with at least two vertices be reduced to a smaller tree?", "h1": "Look at a longest simple path in a finite tree.", "h2": "If an endpoint had a second neighbor, would it lie on this path or outside it?", "h3": "Delete one leaf. Can a path between two remaining vertices have needed the leaf?", "proof": "A one-vertex tree has no edges. In any larger finite tree choose a longest simple path. An endpoint has no neighbor outside the path, since that would extend it. An additional neighbor on the path would create a cycle. So the endpoint is a leaf. Removing it and its incident edge preserves acyclicity and connectivity, because a leaf cannot be internal to a simple path. By induction the remaining tree has $n-2$ edges. Restoring one gives $n-1$.", "extension": "What happens in a forest of k connected components?", "gap": "", "credit": "", "source": "Classical edge count for finite trees. This activity uses induction by deleting a leaf.", "setup": "5", "builder": "guided", "measures": "", "actions": "", "rule": "", "lean": ""},
 square:{kind:'known',status:'complete',object:'square',level:'start',credit:'',needs:'Counting unit squares and the meaning of n².',title:'The next odd layer',question:'What is 1 + 3 + 5 + … + (2n − 1)? Can you justify your rule for every positive integer n?',
 move:'Set the side to 3, then grow it to 4. Only the orange tiles are new. Count those tiles before you turn on the numbers. Repeat at a different size.',
 notice:'Record the side length and the size of its newest layer. Which sum gives the area inside all the layers?',
 stress:'Try the smallest square. Now count a row and a column of length n. Where would that count one tile twice?',
 bridge:'Can you describe one layer for an arbitrary side n, then use all the layers to account for every tile exactly once?',
 h1:'Use the bottom row and right column. Mark their shared corner.',h2:'Count n in the bottom row. How many more tiles are in the right column?',h3:'Remove one layer at a time until nothing remains. Which odd number appears last?',
 proof:'For each k from 1 to n, the new bottom row of the k by k square contributes k tiles. The right column above that row contributes k − 1 more. This makes 2k − 1 in layer k, including just one tile at k = 1.\n\nEach tile belongs to exactly one layer, determined by the larger of its row and column indices. Counting the same n by n square by layers and by area gives 1 + 3 + … + (2n − 1) = n².',
 extension:'Can you cut a rectangle into layers to explain the sum of the first n even numbers?',gap:'',source:'Classical square-number identity. Adapted from the standard proof by counting L-shaped layers.'},
 dots:{kind:'new',status:'complete',object:'dots',level:'start',credit:'',needs:'Counting rows and columns. Try this even if you already know the square-layer argument.',title:'A second proof with two staircases',question:'What is 1 + 3 + 5 + … + (2n − 1)? Can you justify your rule for every positive integer n?',
 move:'Set Rows to 4. Count the dots in each row, then press Double. Imagine laying the second, identical staircase on the first without rotating it. How many dots would each pair of rows contain?',
 notice:'The two copies give 2, 4, 6, … dots in matching rows. What single change turns those counts into the odd numbers? On screen, one copy is rotated to make counting the total easier.',
 stress:'Do not subtract one dot from the whole picture. Test that guess for 2 rows and 5 rows. How many dots must disappear altogether?',
 bridge:'Compare the doubled count before and after turning one staircase around. Can you justify both the dimensions of the rectangle and the number of dots to remove?',
 h1:'With two upright copies, row k has 2k dots. You want 2k − 1.',h2:'Rotate one copy. Across row k, the two colors now contribute k and n + 1 − k dots.',h3:'Removing one dot from each original row pair subtracts n dots in total. Remove one full column after rearranging instead.',
 proof:'Take two copies of the triangular array with rows 1 through n. In the unturned copies together, the kth pair of rows contains 2k dots. Subtracting one per pair gives precisely the odd numbers from 1 through 2n − 1. This operation removes n dots in total.\n\nTo count the original two copies, turn one upside down and fit it beside the other. Row k now contains k + (n + 1 − k) = n + 1 dots. Hence the required count is n(n + 1) − n = n². Rearranging the dots never changes how many there are.',
 extension:'Replace the odd numbers by 3, 5, 7, … . What would you add to the doubled staircase instead?',gap:'',source:'An alternative derivation of the classical sum of odd numbers using the doubled triangular array. Compare The next odd layer in this workshop.'},
 board:{kind:'new',status:'partial',object:'board',level:'start',credit:'',needs:'The rules of domino tiling and the idea of an even number.',title:'When two squares disappear',question:'Remove two cells from an 8 × 8 board. Can you predict when 31 dominoes can cover every remaining cell exactly once? Each domino covers two cells that share an edge.',
 move:'Remove the two opposite corners A1 and H8. Switch to Place and try a few dominoes. Turn on the two colors. Start again with A1 and B1 removed.',
 notice:'Compare the numbers of cells of each color left uncovered after every move. What does a domino always use up?',
 stress:'Both boards have 62 available cells. Is an even area enough? Try removing two cells far apart that have different colors.',
 bridge:'Explain why equal color counts are necessary. Then look for a single arrangement that could help with every opposite-color pair, even if the cells are far apart.',
 h1:'Every step along an edge changes color.',h2:'Imagine a loop of neighboring squares that visits every cell once and comes back to its start.',h3:'Deleting two cells from such a loop leaves two stretches, possibly empty. What can you say about the lengths if the missing colors differ?',
 proof:'Each domino covers one cell of each color. A complete tiling would use 31 cells of each color. Removing A1 and H8 leaves 30 of one color and 32 of the other, so an even area alone does not suffice. More generally, the two missing squares must have different colors.',
 gap:'That proves necessity only. To complete this route, construct a loop through every cell exactly once, return to the start, and prove that deleting any opposite-color pair leaves stretches that can be tiled. This is a gap in this lesson, not a claim that the puzzle is unsolved.',
 extension:'Can you adapt the loop to every rectangle with both sides at least 2 and one even side?',source:'Adapted from the classical mutilated chessboard problem and the opposite-color criterion often called Gomory’s theorem.'}
}
const empty=()=>({...Object.fromEntries(Object.keys(F.limits).map(k=>[k,''])),builder:'guided',object:'paper',level:'start',kind:'known',status:'complete'})
const labels={setup:'Experiment settings',title:'Path title',question:'Opening question',credit:'Public byline',needs:'What should students already know?',move:'First move',notice:'What should they compare?',stress:'Challenge a tempting guess',bridge:'The step from examples to a proof',h1:'Hint 1 · Where to look',h2:'Hint 2 · What to connect',h3:'Hint 3 · The key step',proof:'Reference argument',gap:'Unresolved step',extension:'Leave a question for the next student',source:'Sources and attribution'}
const steps=[['title','question','needs'],['move','notice','stress','bridge'],['h1','h2','h3','proof','gap','extension'],['source','credit']]
const local='mf:workshop:v1',pref='mf:student:v1:',get=(k,fallback)=>{try{return JSON.parse(localStorage.getItem(k))||fallback}catch{return fallback}},put=(k,v)=>{try{localStorage.setItem(k,JSON.stringify(v));return true}catch{return false}}
const firstDraft=lesson=>({lesson:copy(lesson),id:null,version:0,stage:'draft',dirty:false,previewed:false,uid:crypto.randomUUID()})
let draft=get(local,null),authorStep=0,mode='',student=null,doc=null,rev=null,obj=null,offset=0,seq=0,locked=false
let who={signed:false,editor:false,signIn:'',offline:false}
const pathLink=id=>'#path/'+id,plain=x=>'<span class="cwlines">'+typeset(x)+'</span>',btn=(id,name,css='',icon='',attrs='')=>'<button type="button" data-cmd="'+id+'" class="'+css+'" '+attrs+'>'+ic(icon)+name+'</button>'
const login=()=>who.offline?'<p class="small">The online library is unavailable. Save a file or retry your connection.</p>':'<a class="mfjoin" href="'+esc(who.signIn)+'" target="_top">Sign in</a>'
const scroll=()=>window.scrollTo(0,0)

// Experiments are data. No author-supplied code runs in a reader's browser.
function typeset(value){
 return String(value??'').split(/(\$[^$\n]{1,300}\$)/g).map((part,i)=>{
 if(i%2===0)return esc(part)
 const tokens=part.slice(1,-1).match(/\\[a-zA-Z]+|\d+|[^\s]/g)||[]
 let pos=0
 const names={pi:'π',alpha:'α',beta:'β',theta:'θ',Delta:'Δ',infty:'∞',sum:'∑',prod:'∏',le:'≤',ge:'≥',leq:'≤',geq:'≥',ne:'≠',neq:'≠',in:'∈',times:'×',cdot:'·',to:'→',ldots:'…',dots:'…',pm:'±',forall:'∀',exists:'∃'}
 function atom(){
  const a=tokens[pos++]
  if(!a||a==='}')throw Error()
  if(a==='{'){const inside=row();if(tokens[pos++]!=='}')throw Error();return inside}
  if(a==='\\frac')return '<mfrac>'+atom()+atom()+'</mfrac>'
  if(a==='\\sqrt')return '<msqrt>'+atom()+'</msqrt>'
  const t=a.startsWith('\\')?names[a.slice(1)]:a
  if(typeof t!=='string')throw Error()
  const k=/^\d/.test(t)?'mn':/^[a-zA-Zα-ωΔ]$/.test(t)?'mi':'mo'
  return '<'+k+'>'+esc(t)+'</'+k+'>'
 }
 function row(){
  let s=''
  while(pos<tokens.length&&tokens[pos]!=='}'){
   let x=atom()
   while(['^','_'].includes(tokens[pos])){let k=tokens[pos++]==='^'?'msup':'msub';x='<'+k+'>'+x+atom()+'</'+k+'>'}
   s+=x
  }
  return '<mrow>'+s+'</mrow>'
 }
 try{const body=row();if(pos!==tokens.length)throw Error();return '<math>'+body+'</math>'}catch{return esc(part)}
 }).join('')
}
const toolsKit=['graph','plane','seq','matrix','function','model']
const custom=d=>toolsKit.includes(d.object)
const linesOf=s=>(s||'').split('\n').map(x=>x.trim()).filter(Boolean)
const defaults={
 graph:['5','Balance = V-E'],plane:['0,0; 4,0; 2,3','Area = abs((x2-x1)*(y3-y1)-(x3-x1)*(y2-y1))/2'],
 seq:['1, 3, 5','Average = S/N'],matrix:['1,2; 3,4','Determinant = a*d-b*c'],
 function:['a -5 5 1; b -5 5 0','Curve = a*x^2+b'],model:['n 1 20 3','Value = n*(n+1)/2']
}
const guideKit={
 graph:'Enter 1–16 vertices for a path, or list edges as 4: 1-2, 1-3, 1-4. Use 4: for four isolated vertices. V = vertices, E = edges, C = components, L = leaves.',
 plane:'Enter 1–8 points as x,y pairs separated by semicolons. Coordinates range from −8 to 8. Use x1, y1, x2, y2, …',
 seq:'Enter up to 30 numbers separated by commas. N = length, S = sum, t = last term. Use t1, t2, … for individual terms.',
 matrix:'Enter a 2 × 2 matrix as a,b; c,d. Students can change any entry.',
 function:'Each slider uses name minimum maximum start. Separate sliders with semicolons. The first formula plots y against x on [−8, 8].',
 model:'Create up to six sliders. Write name minimum maximum start for each, separated by semicolons.'
}
function compute(source,env){
 const s=source.replace(/\s+/g,'')
 const a=s.match(/\d+\.?\d*|\.\d+|[A-Za-z]\w*|<=|>=|==|!=|[()+*/%^,<>-]/g)||[]
 if(!s||a.length>100||a.join('')!==s)throw Error('Check the expression '+source.slice(0,65))
 let i=0
 const prec={'<':1,'>':1,'<=':1,'>=':1,'==':1,'!=':1,'+':2,'-':2,'*':3,'/':3,'%':3,'^':4}
 function read(min=1){
  const k=a[i++];let v
  if(k==='-')v=-read(4)
  else if(k==='('){v=read();if(a[i++]!==')')throw Error('Missing closing parenthesis.')}
  else if(/^[.\d]/.test(k))v=Number(k)
  else if(Object.hasOwn(env,k))v=env[k]
  else if(k==='pi')v=Math.PI
  else if(['abs','sqrt','floor','ceil','sin','cos','min','max','round','log','exp'].includes(k)&&a[i++]==='('){
   const args=[read()];while(a[i]===','){i++;args.push(read())}
   if(a[i++]!==')'||(args.length>1&&!['min','max'].includes(k)))throw Error('Check the arguments of '+k)
   v=Math[k](...args)
  }else throw Error('Unknown variable or incomplete formula near '+(k||'the end'))
  while((prec[a[i]]||0)>=min){
   const op=a[i++],b=read(prec[op]+(op==='^'?0:1))
   switch(op){
    case '+':v+=b;break;case '-':v-=b;break;case '*':v*=b;break;case '/':v/=b;break;case '%':v%=b;break;case '^':v=v**b;break
    case '>':v=+(v>b);break;case '<':v=+(v<b);break;case '>=':v=+(v>=b);break;case '<=':v=+(v<=b);break;case '==':v=+(v===b);break;case '!=':v=+(v!==b)
   }
  }
  return v
 }
 const v=read();if(i!==a.length)throw Error('Use * for multiplication.');return v
}
function kitSetup(d){
 const [init,formula]=defaults[d.object]
 const raw=(d.setup??init).trim(),eq=linesOf(d.measures??formula),actions=linesOf(d.actions)
 if(!raw||eq.length>8||actions.length>6)throw Error('Provide a start, up to eight measurements and up to six actions.')
 const state={values:{},edges:[],nodes:[],selected:null,remove:false}
 const sliders=[]
 const num=x=>{if(x==null||!String(x).trim()||!Number.isFinite(+x)||Math.abs(+x)>1000000)throw Error('Use finite numbers within ±1,000,000.');return +x}
 if(d.object==='graph'){
  const [count,connections,...rest]=raw.split(':');if(rest.length)throw Error('Use one colon before the edges.');const n=num(count);if(!Number.isInteger(n)||n<1||n>16)throw Error('Choose 1 to 16 vertices.')
  for(let j=1;j<=n;j++){state.nodes.push(j);if(j>1&&connections==null)state.edges.push([j-1,j])}
  if(connections?.trim())for(const pair of connections.split(',')){
   const [a,b,...left]=pair.split('-').map(num)
   if(left.length||!state.nodes.includes(a)||!state.nodes.includes(b)||a===b||state.edges.some(arr=>arr.includes(a)&&arr.includes(b)))throw Error('Use distinct pairs of different vertices.')
   state.edges.push([a,b])
  }
 }else if(d.object==='plane'||d.object==='matrix'){
  const parts=d.object==='plane'?raw.split('|'):[raw]
  if(parts.length>2||parts.length===2&&!['mid','med','circle'].includes(parts[1].trim()))throw Error('Choose a construction below.')
  const rows=parts[0].split(';').map(r=>r.split(',').map(num))
  if(parts.length===2&&parts[1].trim()!=='mid'&&rows.length<3)throw Error('Three points are needed for this construction.')
  if(rows.some(r=>r.length!==2)||rows.length>8||(d.object==='matrix'&&rows.length!==2))throw Error('Check the number of rows and columns.')
  rows.flat().forEach((v,i)=>{if(d.object==='plane'&&Math.abs(v)>8)throw Error('Keep coordinates within ±8.');state.values[d.object==='plane'?'xy'[i%2]+(1+Math.floor(i/2)):'abcd'[i]]=v})
 }else if(d.object==='seq'){
  const terms=raw.split(',').map(num);if(terms.length>30)throw Error('Use at most 30 terms.')
  terms.forEach((v,i)=>state.values['t'+(i+1)]=v)
 }else{
  for(const row of raw.split(';')){
   const [k,lo,hi,start,...extra]=row.trim().split(/\s+/)
   if(!/^[a-zA-Z]\w{0,11}$/.test(k)||['x','pi','constructor'].includes(k)||Object.hasOwn(state.values,k)||extra.length||sliders.length>=6)throw Error('Give each slider a unique name. Reserve x for the plot.')
   if(num(lo)>=num(hi)||num(start)<+lo||+start>+hi)throw Error('Keep each start between its minimum and maximum.')
   sliders.push([k,+lo,+hi]);state.values[k]=+start
  }
  if(d.object==='function')state.values.x=0
 }
 if(d.object==='function'&&!eq.length)throw Error('Give the curve a formula.')
 const measurements=eq.map(row=>{const j=row.indexOf('=');if(j<1)throw Error('Use Label = formula.');return [row.slice(0,j).trim(),row.slice(j+1)]})
 const moves=actions.map(row=>{
  const m=row.match(/^([^:]+):\s*([A-Za-z]\w*)\s*=(.+)$/)
  if(!m||!Object.hasOwn(state.values,m[2]))throw Error('Use Button name: variable = expression.')
  return m.slice(1)
 })
 return {state,sliders,measurements,moves}
}
function kitEnv(st,id){
 let e={...st.values}
 if(id==='graph'){
  const visited=new Set();let C=0,L=0
  const adjacent=n=>st.edges.filter(p=>p.includes(n)).map(p=>p[0]===n?p[1]:p[0])
  function visit(n){if(!visited.has(n)){visited.add(n);adjacent(n).forEach(visit)}}
  for(const n of st.nodes){if(!visited.has(n)){C++;visit(n)}if(adjacent(n).length===1)L++}
  Object.assign(e,{V:st.nodes.length,E:st.edges.length,C,L})
 }
 if(id==='seq'){const a=Object.values(e);Object.assign(e,{N:a.length,S:a.reduce((a,b)=>a+b,0),t:a.at(-1)})}
 return e
}
function validateKit(d){
 if(!custom(d))return ''
 try{
  const {state,measurements,moves}=kitSetup(d),env=kitEnv(state,d.object)
  measurements.forEach(([,f])=>compute(f,env));moves.forEach(([,k,f])=>compute(f,env))
  if(d.rule&&(!Number.isFinite(compute(d.rule,env))||!compute(d.rule,env)))throw Error('The starting state must satisfy your constraint.')
  return ''
 }catch(err){return err.message}
}
const fmt=v=>Number.isFinite(v)?String(+v.toPrecision(7)):'undefined'
function kitNote(d){
 const st=obj.kit,e=kitEnv(st,d.object)
 const measures=kitSetup(d).measurements.map(([label,f])=>label+' = '+fmt(compute(f,e)))
 return Object.entries(e).map(([k,v])=>k+' = '+fmt(v)).concat(measures,d.object==='graph'?['Edges '+(st.edges.map(a=>a.join('–')).join(', ')||'none')]:[]).join(' · ')
}
function graphMove(st,key,v){
 const n=+v
 if(key==='add'){
  if(st.nodes.length>=16)throw Error('Maximum 16 vertices.')
  let next=1;while(st.nodes.includes(next))next++
  if(st.selected!=null)st.edges.push([st.selected,next])
  st.nodes.push(next);st.selected=null
 }
 if(key==='del'){st.remove=!st.remove;st.selected=null}
 if(key==='node'){
  if(st.remove){
   if(st.nodes.length===1)throw Error('Keep at least one vertex.')
   st.nodes=st.nodes.filter(j=>j!==n);st.edges=st.edges.filter(p=>!p.includes(n));st.selected=null
  }else if(st.selected==null)st.selected=n
  else{
   const a=st.selected;st.selected=null
   if(n!==a){
    const i=st.edges.findIndex(p=>p.includes(n)&&p.includes(a))
    if(i<0)st.edges.push([a,n]);else st.edges.splice(i,1)
   }
  }
 }
}


function drawKit(d){
 const error=validateKit(d)
 if(error)return '<div class="tipbox">'+esc(error)+'</div>'
 const {state,measurements,sliders,moves}=kitSetup(d)
 const st=obj.kit??=state,id=d.object,e=kitEnv(st,id)
 const button=(k,t,active=false)=>btn('kit:'+k,t,active?'solid mini':'soft mini')
 let view=''
 const input=(k,range=false,lo=-1000000,hi=1000000)=>'<label class="kbcontrol">'+esc(k)+'<input aria-label="'+esc(k)+'" type="'+(range?'range':'number')+'" min="'+lo+'" max="'+hi+'" step="'+(range&&[lo,hi,e[k]].every(Number.isInteger)?1:'any')+'" data-param="'+k+'" value="'+e[k]+'">'+(range?'<output>'+fmt(e[k])+'</output>':'')+'</label>'
 if(id==='graph'){
  const pos=n=>{const a=2*Math.PI*st.nodes.indexOf(n)/st.nodes.length;return [180+132*Math.sin(a),137-110*Math.cos(a)]}
  view='<div class="kbgraph"><svg viewBox="0 0 360 274" aria-hidden="true">'+st.edges.map(([a,b])=>'<line x1="'+pos(a)[0]+'" y1="'+pos(a)[1]+'" x2="'+pos(b)[0]+'" y2="'+pos(b)[1]+'" stroke="#377d73" stroke-width="2.5"/>').join('')+'</svg>'+st.nodes.map(n=>'<button type="button" aria-label="Vertex '+n+'" aria-pressed="'+(n===st.selected)+'" data-cmd="kit:node:'+n+'" style="left:'+pos(n)[0]/3.6+'%;top:'+pos(n)[1]/2.74+'%">'+n+'</button>').join('')+'</div><div class="row">'+button('del',st.remove?'Switch to connect':'Switch to remove')+(!st.remove?button('add',st.selected?'Attach leaf':'Add vertex'):'')+'</div><p class="small">'+(st.remove?'Choose a vertex to delete it and its edges.':'Choose two vertices to add or remove an edge. Select one before adding a leaf.')+'</p>'
 }else if(id==='function'||id==='plane'){
  let marks=''
  for(let n=0;n<=320;n+=20)marks+='<path d="M0 '+n+'H320M'+n+' 0V320" stroke="'+(n===160?'#688e87':'#dce8e3')+'"/>'
  if(id==='plane'){
   const pts=Object.keys(e).filter(k=>k[0]==='x').map(k=>[160+20*e[k],160-20*e['y'+k.slice(1)]])
   marks+=geometry(pts,d.setup?.split('|')[1]?.trim())
   marks+='<polygon points="'+pts.join(' ')+'" fill="#438c7522" stroke="#347564" stroke-width="2"/>'+pts.map(([x,y],i)=>'<circle data-point="'+(i+1)+'" cx="'+x+'" cy="'+y+'" r="8" fill="#bc5e22"/><text x="'+x+'" y="'+(y+4)+'" fill="white" font-size="11" text-anchor="middle" pointer-events="none">'+(i+1)+'</text>').join('')
  }else{
   let path='',last
   for(let i=0;i<=320;i++){
    const y=160-20*compute(measurements[0][1],{...e,x:(i-160)/20})
    if(Math.abs(y)<2000)path+=(Math.abs(y-last)<200?'L':'M')+i+' '+y
    last=y
   }
   const y=160-20*compute(measurements[0][1],e)
   marks+='<path d="'+path+'" fill="none" stroke="#156154" stroke-width="2.5"/>'+(Math.abs(y)<=160?'<circle cx="'+(160+20*e.x)+'" cy="'+y+'" r="5" fill="#cd6626"/>':'')
  }
  view='<svg class="kbplot" viewBox="-12 -12 344 344">'+marks+'</svg><p class="small">'+(id==='plane'?'Drag a point or edit its coordinates. ':'')+'Both axes run from −8 to 8.</p>'
 }
 if(sliders.length)view+=sliders.map(([k,l,h])=>input(k,true,l,h)).join('')+(id==='function'?input('x',true,-8,8):'')
 else if(id!=='graph')view+='<div class="kbgrid">'+Object.keys(st.values).map(k=>id==='plane'?input(k,false,-8,8):input(k)).join('')+'</div>'
 if(id==='seq')view+='<div class="row">'+button('append','Add term')+button('pop','Remove last')+'</div>'
 const stats=id==='graph'?[['Vertices',e.V],['Edges',e.E],['Components',e.C],['Leaves',e.L]]:id==='seq'?[['Length',e.N],['Sum',e.S]]:[]
 for(const [label,f] of measurements)stats.push([label,compute(f,e)])
 return '<div class="kbbox"><div class="apart"><strong>'+esc(F.objects[id])+'</strong>'+button('reset','Reset')+'</div>'+view+'<div class="row">'+moves.map(([title],i)=>button('action:'+i,esc(title))).join('')+'</div><div class="kbstats" aria-live="polite">'+stats.map(([label,v])=>'<div>'+esc(label)+'<b>'+fmt(v)+'</b></div>').join('')+'</div>'+(d.rule?'<small>Constraint · '+esc(d.rule)+'</small>':'')+'</div>'
}
function kitChange(key,v,value){
 const d=doc||draft.lesson,st=copy(obj.kit),{state,sliders,moves,measurements}=kitSetup(d)
 if(key==='reset')obj.kit=state
 else{
  try{
   if(d.object==='graph')graphMove(st,key,v)
   if(key==='param')st.values[v]=value
   if(key==='point')Object.assign(st.values,value)
   if(key==='append'&&Object.keys(st.values).length<30)st.values['t'+(Object.keys(st.values).length+1)]=0
   if(key==='pop'&&Object.keys(st.values).length>1)delete st.values['t'+Object.keys(st.values).length]
   if(key==='action'){
    const [,k,f]=moves[+v]
    st.values[k]=compute(f,kitEnv(st,d.object))
   }
   const e=kitEnv(st,d.object)
   if(Object.values(st.values).some(x=>!Number.isFinite(x)||Math.abs(x)>(d.object==='plane'?8:1000000))||sliders.some(([k,l,h])=>e[k]<l||e[k]>h)||Math.abs(e.x)>8)throw Error('Outside the allowed range.')
   if(d.rule&&(!Number.isFinite(compute(d.rule,e))||!compute(d.rule,e)))throw Error('This change would break the constraint.')
   measurements.forEach(([,f])=>compute(f,e))
   obj.kit=st
  }catch(err){say(err.message)}
 }
 const focus=document.activeElement?.dataset
 $('cwobject').innerHTML=drawKit(d)
 const target=focus?.param?'param':focus?.cmd?'cmd':''
 if(target)Array.from($('cwobject').querySelectorAll('[data-'+target+']')).find(a=>a.dataset[target]===focus[target])?.focus({preventScroll:true})
 storeStudent()
}
document.addEventListener('change',e=>{
 const a=e.target
 if(a.dataset.param)kitChange('param',a.dataset.param,a.valueAsNumber)
})
document.addEventListener('input',e=>{
 const a=e.target
 if(a.dataset.param&&a.type==='range')a.nextElementSibling.textContent=a.value
})
document.addEventListener('pointerdown',event=>{
 const dot=event.target.closest('[data-point]')
 if(!dot)return
 const svg=dot.ownerSVGElement,idx=dot.dataset.point
 dot.setPointerCapture(event.pointerId)
 let point
 dot.onpointermove=e=>{
  const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(svg.getScreenCTM().inverse())
  const clamp=n=>Math.min(8,Math.max(-8,Math.round(n/2)/10))
  const x=clamp(p.x-160),y=clamp(160-p.y)
  point={['x'+idx]:x,['y'+idx]:y}
  dot.setAttribute('cx',160+x*20);dot.setAttribute('cy',160-y*20)
 }
 dot.onpointerup=()=>{if(point)kitChange('point',idx,point)}
 dot.onpointercancel=()=>{$('cwobject').innerHTML=drawKit(doc||draft.lesson)}
})

function visualForm(d){
 const id=d.object
 if(id==='plane')return '<div class="row">'+[['point','Add point'],['mid','Midpoints'],['med','Medians'],['circle','Circumcircle'],['clear','Clear lines']].map(([k,t])=>btn('visual:'+k,t,'mini soft')).join('')+'</div><small>Drag points in the preview, then keep the new positions. Medians and the circle use points 1–3.</small>'
 if(id==='model'||id==='function')return '<details><summary>Add a slider</summary><div class="kbgrid">'+['Name','Minimum','Maximum','Start'].map((label,i)=>'<label class="cwfield">'+label+'<input id="vis'+i+'" value="'+['k','1','10','3'][i]+'" maxlength="16"></label>').join('')+'</div>'+btn('visual:slider','Add slider','mini soft')+'</details>'
 return ''
}
function geometry(pts,style){
 const mid=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2]
 const dot=([x,y])=>'<circle cx="'+x+'" cy="'+y+'" r="5" fill="#165a95"/>'
 const seg=([x,y],[u,v])=>'<line x1="'+x+'" y1="'+y+'" x2="'+u+'" y2="'+v+'" stroke="#2874a1" stroke-width="1.8"/>'
 if(style==='mid')return pts.map((p,i)=>dot(mid(p,pts[(i+1)%pts.length]))).join('')
 if(pts.length<3)return ''
 const tri=pts.slice(0,3)
 if(style==='med')return tri.map((p,i)=>{const q=mid(tri[(i+1)%3],tri[(i+2)%3]);return seg(p,q)+dot(q)}).join('')+dot([0,1].map(k=>tri.reduce((a,p)=>a+p[k],0)/3))
 if(style==='circle'){
  const [[a,b],[c,d],[e,f]]=tri,D=2*(a*(d-f)+c*(f-b)+e*(b-d))
  if(Math.abs(D)<1e-8)return '<text x="8" y="16" fill="#953c1d">Collinear points</text>'
  const h=a*a+b*b,j=c*c+d*d,k=e*e+f*f
  const x=(h*(d-f)+j*(f-b)+k*(b-d))/D,y=(h*(e-c)+j*(a-e)+k*(c-a))/D
  return '<circle cx="'+x+'" cy="'+y+'" r="'+Math.hypot(a-x,b-y)+'" fill="none" stroke="#2874a1" stroke-width="2"/>'+dot([x,y])
 }
 return ''
}
function visualEdit(k){
 const d=draft.lesson,id=d.object,raw=d.setup||'',st=obj.kit
 if(!st||validateKit(d))return say('Check the starting values first.')
 const v=st.values
 let next=raw
 if(k==='slider'){
  const row=[0,1,2,3].map(i=>$('vis'+i).value.trim()).join(' ')
  next=raw+'; '+row
 }else if(id==='plane'){
  const pts=Object.keys(v).filter(key=>key.startsWith('x')).map(key=>v[key]+','+v['y'+key.slice(1)])
  if(k==='point'){
   if(pts.length>=8)return say('Eight points fit on this board.')
   let x=-5;while(pts.includes(x+',-3'))x++
   pts.push(x+',-3')
  }
  const style=k==='point'||k==='keep'?raw.split('|')[1]?.trim():k==='clear'?'':k
  if(['med','circle'].includes(style)&&pts.length<3)return say('Add a third point first.')
  next=pts.join('; ')+(style?' | '+style:'')
 }else if(id==='matrix')next=[v.a,v.b].join(',')+'; '+[v.c,v.d].join(',')
 else if(id==='seq')next=Object.values(v).join(', ')
 else next=kitSetup(d).sliders.map(([key,l,h])=>[key,l,h,v[key]].join(' ')).join('; ')
 const error=validateKit({...d,setup:next})
 if(error||next.length>F.limits.setup)return say(error||'Use fewer values.')
 d.setup=next;obj=initialObj();keep(true);editor()
}


function kitForm(d){
 const rich=custom(d),mode=d.builder||'guided'
 let out='<div class="kbbox"><div class="kicker">Build your experiment</div><div class="row">'+['guided','mathematical','research'].map((name,i)=>btn('builder:'+name,['Guided','Mathematical','Research'][i],mode===name?'mini solid':'mini soft','','aria-pressed="'+(mode===name)+'"')).join('')+'</div><p class="small">'+({guided:'Choose a tool and set its starting values. No code needed.',mathematical:'Define measurements, sliders and rules for valid moves.',research:'Add custom actions and attach Lean source for readers to inspect.'})[mode]+'</p>'+selectC('object','Experiment tool',F.objects)
 if(rich){
  out+=visualForm(d)+fieldC('setup',2,'Starting values',defaults[d.object][0])+'<small>'+guideKit[d.object]+'</small>'
  if(mode!=='guided'||d.object==='function'||d.object==='model'||d.rule)out+=fieldC('measures',3,'Live measurements · one per line','Label = expression')+fieldC('rule',0,'Constraint (optional)','V-E == 1')+'<details><summary>Formula guide</summary><p>Use + − * / % ^, parentheses, pi, sqrt, abs, sin, cos, log, exp, floor, ceil, round, min and max. Type a plain hyphen for subtraction. Compare with ==, !=, &lt;, &gt;, &lt;= or &gt;=. A nonzero value allows a move. Values are numerical approximations.</p></details>'
  if(mode==='research'&&d.object!=='graph')out+=fieldC('actions',3,'Custom buttons (optional)','Double: n = n*2')+'<small>One button per line. Use a variable from your setup as the target.</small>'
 }
 if(mode==='research')out+=fieldC('lean',5,'Lean source · optional, unverified')+'<label class="cwfield">Load a .lean file (up to 12,000 characters)<input type="file" accept=".lean" id="kbLean"></label><small>Only include public source. Export the lesson and use the separate local Lean checker. The website does not execute Lean.</small>'
 if(rich&&d.object!=='graph')out+=btn('visual:keep','Use preview values','mini soft')
 if(d.object==='graph')out+=btn('capture','Use this graph as the starting graph','soft mini')+'<small>Edit the preview first. Vertices will be numbered in circular order.</small>'
 if(mode!=='research'&&(d.lean||d.actions))out+='<small>This lesson includes research settings. Open Research to review them before sharing.</small>'
 return out+'</div>'
}
function kitSelect(d){
 if(custom(d)){[d.setup,d.measures]=defaults[d.object]}
 else d.setup=d.measures=''
 d.rule=d.actions=''
}
document.addEventListener('change',async e=>{
 if(e.target.id!=='kbLean')return
 const file=e.target.files[0],old=draft
 if(!file)return
 if(!file.name.toLowerCase().endsWith('.lean')||file.size>48000)return say('Choose a small .lean file.')
 const s=await file.text()
 if(old!==draft||mode!=='contribute')return
 if(s.length>12000)return say('Limit the source to 12,000 characters.')
 draft.lesson.lean=s;keep(true);editor()
})


function keep(dirty=false){
 if(dirty){draft.dirty=true;draft.previewed=false}
 const ok=put(local,draft)
 if($('cwsaved'))$('cwsaved').textContent=ok?(draft.dirty?'Saved in this browser':draft.id?'Saved to My work':'Local copy'):'Browser storage unavailable. Export a copy.'
}
async function api(q='',data=null){
 const res=await fetch('/api/studio'+q,{cache:'no-store',...(data?{method:'POST',headers:{'Content-Type':'application/json','X-MathForge':'studio'},body:JSON.stringify(data)}:{})})
 const v=await res.json();if(!res.ok)throw Error(v.error||'Please try again.');return v
}
function links(){
 const a=(id,name,m)=>'<a href="#'+id+'" '+(m?'aria-current="page"':'')+'>'+name+'</a>'
 $('header').innerHTML='<a class="mback" href="#participate">'+ic('layers')+'Contribute</a><div class="cwlinks">'+a('contribute','Lesson editor',mode==='contribute')+a('community','Community',mode==='community')+a('mine','My work',mode==='mine')+(who.editor?a('review','Review',mode==='review'):'')+'</div><div class="row end">'+btn('guide','How it works','plain','book')+'</div>'
}
const heading=(tag,title,desc,side='')=>{$('intro').innerHTML='<div><div class="kicker">'+tag+'</div><h1>'+esc(title)+'</h1><p>'+desc+'</p></div>'+side;document.title=title+' · MathForge'}
function route(id){
 const [view,key,extra]=id.split('/'),active=['contribute','create','community','mine','review','path','preview','assess','example'].includes(view)
 const tick=++seq
 document.body.classList.toggle('workshop',active)
 if(!active)return false
 mode=view;rev=null;student=null;doc=null;offset=0
 $('intro').innerHTML='';$('stage').innerHTML='<p>Opening the workshop…</p>'
 $('foot').innerHTML='<a href="#catalog">All investigations</a><span class="small">MathForge · Contributor workshop</span>'
 links();scroll()
 ;(async()=>{
 try{who=await api('?view=me')}catch{who={signed:false,editor:false,offline:true}}
 if(seq!==tick)return
 links()
 if(view==='create'){
  if(courses.some(c=>c.id===key)){const c=courses.find(t=>t.id===key);replaceDraft({...empty(),object:key,title:'Another route to '+c.title,question:c.question,kind:'new',status:'partial',level:key==='frontier'?'research':['prices','bracelets','spikes'].includes(key)?'uni':['triangle','windmill','quotient','arrows'].includes(key)?'oly':'start',source:'MathForge · '+c.title+' '+c.level})}
  location.replace('#contribute');return
 }
 if(view==='contribute'){
  if(!draft||(!draft.id&&!draft.dirty&&!draft.imported&&!draft.previewed&&JSON.stringify(draft.lesson)===JSON.stringify(examples.square)))draft=firstDraft(empty())
  mode='contribute';obj=initialObj();editor();return
 }
 if(view==='example'||view==='preview'){
  if(view==='preview'&&draft){draft.previewed=true;keep();openPath(draft.lesson,'preview-'+draft.uid,null)}
  else openPath(examples[['tree','board','dots'].includes(key)?key:'square'],'sample-'+key,null)
  return
 }
 if(view==='path'||view==='assess'){
  const {row}=await api('?view=one&id='+encodeURIComponent(key||''))
  if(tick!==seq)return
  if(view==='assess'&&!who.editor)throw Error('Only the site editor can review submissions.')
  rev=row;openPath(row.lesson,row.id+'-'+row.version,row);return
 }
 await shelf()
 })().catch(err=>{if(seq===tick)errorCard(err.message)})
 return true
}
function errorCard(t){$('stage').innerHTML=card('<h2>Could not open this page</h2><p>'+esc(t)+'</p><div class="row">'+btn('retry','Retry')+'<a href="#contribute">Back to the workshop</a></div>')}
function home(){
 $('stage').insertAdjacentHTML('beforeend','<div class="apart more4"><h2>Community proof paths</h2><a href="#community">Browse all</a></div><div id="cwfeatured"></div><section class="cwcall"><div><div class="kicker">Contributor workshop</div><h2>How would you help a student find a proof?</h2><p>Choose an object, plan the first move and let the student find the key step.</p></div><a class="mfjoin" href="#contribute">'+ic('pencil')+'Design a proof path</a></section>')
 const el=$('cwfeatured')
 if(location.protocol!=='file:')api('?view=published').then(x=>{if(el.isConnected)el.innerHTML='<div class="cwfeatured">'+x.items.slice(0,3).map(r=>pathCard(r,'published')).join('')+'</div>'}).catch(()=>{})
}
function replaceDraft(lesson,row=null){
 if((draft?.dirty||(!draft?.id&&draft?.imported))&&!confirm('Replace this browser draft? Export it first if you need a copy.'))return false
 draft={...firstDraft(lesson),...(row?{id:row.id,version:row.version,feedback:row.feedback,stage:row.stage}:{})};authorStep=0;obj=initialObj();keep()
 if(mode==='contribute'){editor();scroll()}else location.hash='contribute'
 return true
}
function initialObj(){return {n:5,numbers:false,trim:false,arrange:false,holes:[],tiles:[],pending:null,color:false,tool:'remove',log:''}}
function fieldC(k,rows=2,label=labels[k],ph=''){
 let v=esc(draft.lesson[k]??''),attrs=' data-field="'+k+'" id="cwf-'+k+'" maxlength="'+F.limits[k]+'" placeholder="'+esc(ph)+'"'
 return '<label class="cwfield">'+esc(label)+(k==='credit'?' <span class="small">(optional)</span>':'')+(rows?'<textarea rows="'+rows+'"'+attrs+'>'+v+'</textarea>':'<input type="text" value="'+v+'"'+attrs+'>')+'</label>'
}
function selectC(k,title,opts){
 return '<label class="cwfield">'+title+'<select data-field="'+k+'">'+Object.entries(opts).map(([id,t])=>'<option value="'+id+'" '+(draft.lesson[k]===id?'selected':'')+'>'+t+'</option>').join('')+'</select></label>'
}
function missing(){
 const d=draft.lesson
 return (validateKit(d)?['setup']:[]).concat(steps.flat().filter(k=>k!=='credit'&&(k!=='gap'||d.status==='partial')&&!d[k].trim()))
}
function editor(){
 mode='contribute';links()
 const d=draft.lesson,i=authorStep
 heading('Teaching','Design a proof path','Bring your own problem. Choose a tool, then design the first experiment.', '<div class="row"><button type="button" class="mfilm" data-film><span aria-hidden="true">▶</span> Watch Contribute guide <small>1:17</small></button>'+btn('templates','Examples & files','','layers')+btn('empty','Start blank','soft','pencil')+'</div>')
 let kind=Object.entries(F.kinds).map(([v,name])=>btn('kind:'+v,'<b>'+name+'</b><span>'+(v==='known'?'Guide a student to a known result.':'Test a different idea or leave a gap.')+'</span>','cwkind','','aria-pressed="'+(v===d.kind)+'"')).join('')
 const tabs='<div class="cwsteps">'+['Question','Experiment','Reasoning','Submit'].map((v,n)=>btn('step:'+n,v,'','',i===n?'aria-current="step"':'')).join('')+'</div>'
 let edit=''
 if(!i)edit='<div class="cwgrid2">'+kind+'</div>'+fieldC('title',0,labels.title,'A short title without the answer')+fieldC('question',3,labels.question,'Write your own question. Use $n^2$ for inline math.')+'<div class="cwgrid2">'+selectC('object','Experiment tool',F.objects)+selectC('level','Starting level',F.levels)+'</div>'+fieldC('needs',2,labels.needs,'Keep the first move within reach.')
 if(!i)edit+='<p class="small">Use $...$ for basic LaTeX, including powers, fractions and roots. Open Experiment to choose Guided, Mathematical or Research mode.</p>'
 if(i===1)edit=kitForm(d)+'<h2>Give the student a reason to experiment</h2><p>Choose two cases that behave differently. Ask a question that survives a failed guess.</p>'+fieldC('move',4,labels.move,'Specify a setup, one change and a second trial.')+fieldC('notice',3,labels.notice,'Ask what changes or stays fixed.')+fieldC('stress',3,labels.stress,'Suggest a boundary case or a counterexample.')+fieldC('bridge',3,labels.bridge,'What would have to hold in every case?')
 if(i===2)edit='<h2>Leave the discovery to the student</h2><p>Hints open one at a time. The student decides when to compare arguments.</p>'+fieldC('h1')+fieldC('h2')+fieldC('h3')+(d.kind==='new'?selectC('status','How far does your route go?',F.statuses):'')+fieldC('proof',7,d.status==='partial'?'What can you prove so far?':'Complete reference proof','Give a checkable argument. Include assumptions, all cases and the conclusion.')+(d.status==='partial'?fieldC('gap',4,labels.gap,'State the missing lemma or the point where your reasoning fails.'):'')+fieldC('extension')
 if(i===3)edit='<h2>Prepare for review</h2><p>Credit the problem and any borrowed ideas. Describe what you changed. Use a pen name or leave the byline blank. Omit contact details and student information.</p>'+fieldC('source',4,labels.source,'Book, problem number, paper or original question')+fieldC('credit',0)+reviewStatus()
 $('stage').innerHTML=tabs+'<div class="cwlayout"><div class="stack">'+(draft.feedback?'<div class="tipbox"><b>Editor feedback</b><p>'+plain(draft.feedback)+'</p></div>':'')+card(edit+'<div class="apart divider">'+(i?btn('step:'+(i-1),'Back','plain'):btn('templates','Change example','link'))+(i<3?btn('step:'+(i+1),['Plan the experiment','Write the hints','Prepare for review'][i],'solid'):'' )+'</div>','cwform')+'<div class="apart"><span id="cwsaved" class="small"></span><div class="row">'+btn('export','Export file','plain mini','download')+(who.signed?btn('save','Save to My work','','save'):i===3?'':login())+'</div></div></div><aside class="stack cwsticky">'+editorPreview()+'</aside></div>'
 keep()
}
function reviewStatus(){
 return '<div id="cwcheck">'+checkHtml()+'</div><label class="check"><input type="checkbox" id="cwpermit">I can share this work and agree to publication under my chosen byline after review.</label><p class="small">Only you and the editor can see a submitted path until approval. Your students’ notebooks stay in their browsers.</p>'+(who.signed?btn('submit','Submit for review','solid') :login())
}
function checkHtml(){
 const a=missing()
 return a.length?'<div class="tipbox">Finish '+a.map(k=>btn('fix:'+k,labels[k],'link mini')).join(' ')+'</div>':draft.previewed?'<div class="box">All fields complete. Student preview opened.</div>':'<div class="tipbox">Open the student preview once after your last change. Check that each hint leaves room to think.</div>'
}
function editorPreview(){
 let d=draft.lesson
 return '<section class="panel cwtest"><div class="apart cwtesthead"><div class="kicker">Student view</div>'+btn('preview','Try as student','mini','eye')+'</div><div class="cwtestintro"><h2 id="cwttl">'+esc(d.title||'Untitled path')+'</h2><p id="cwq">'+plain(d.question||'Your opening question appears here.')+'</p></div><div id="cwobject">'+play(d.object)+'</div><div class="cwcaption"><b>'+(authorStep===2?'First hint':'First move')+'</b><p id="cwmove">'+plain(authorStep===2?d.h1||'Write the first hint.':d.move||'Tell the student what to change.')+'</p></div></section>'
}
function templates(){
 note('Examples and files','<p>Start with any question or adapt an example. The guide builds a tree experiment from a blank lesson. Keep the mathematics accurate and credit any source you reuse.</p>'+Object.entries(examples).map(([k,v])=>'<div class="divider stack"><h3>'+v.title+'</h3><p>'+v.question+'</p><div class="row">'+btn('load:'+k,'Edit this example','soft')+'<a href="#example/'+k+'">Try as student</a></div></div>').join('')+'<div class="divider row">'+btn('export','Export current path','','download')+'<label class="cwfile">Import a JSON path<input type="file" id="cwfile" accept=".json,application/json"></label></div><p class="small">A file contains lesson text and object settings. Student notes and private feedback are excluded.</p>')
}
const cell=i=>'ABCDEFGH'[i%8]+(1+Math.floor(i/8)),parity=i=>(i%8+Math.floor(i/8))%2
function boardCount(){
 const used=new Set([...obj.holes,...obj.tiles.flat()])
 let a=0,b=0;for(let i=0;i<64;i++)if(!used.has(i)){if(parity(i))b++;else a++}
 return [a,b]
}
const switchBtn=(id,name,on)=>btn(id,name,'mini','','aria-pressed="'+!!on+'"')
function play(id){
 if(toolsKit.includes(id))return drawKit(doc||draft.lesson)
 let w=obj,n=w.n
 if(id==='board'){
  let [a,b]=boardCount()
  let keys='<span></span>'+[...'ABCDEFGH'].map(x=>'<b>'+x+'</b>').join('')
  for(let i=0;i<64;i++){
   if(i%8===0)keys+='<b>'+(i/8+1)+'</b>'
   let tile=w.tiles.findIndex(t=>t.includes(i)),hole=w.holes.includes(i),sel=w.pending===i
   let c=hole?'cut':tile>=0?'tile':sel?'chosen':w.color&&parity(i)?'blue':''
   keys+=btn('cell:'+i,hole?'×':tile>=0?tile+1:sel?'•':'','cwsq '+c,'','aria-label="'+cell(i)+(hole?' removed':tile>=0?' domino '+(tile+1):sel?' selected':' free')+'"')
  }
  return '<div class="paper cwcanvas"><div class="cwboard">'+keys+'</div><div class="cwnum">'+(w.color?'Uncovered &nbsp; Green '+a+' · Blue '+b:'Removed '+w.holes.length+' · Dominoes '+w.tiles.length+' · Uncovered '+(a+b))+'</div></div><div class="cwcontrols"><div class="row">'+switchBtn('tool:remove','Remove',w.tool==='remove')+switchBtn('tool:place','Place',w.tool==='place')+switchBtn('colors',w.color?'Hide colors':'Two colors',w.color)+btn('reset','Reset','plain mini','reset')+'</div><p class="small">'+(w.tool==='remove'?'Choose two cells to remove. Tap a hole to restore it.':'Tap two neighbors to place a domino. Tap a tile to lift it.')+'</p></div>'
 }
 if(id==='square'||id==='dots'){
  let v='',dots=id==='dots',extended=dots&&w.arrange
  const side=Math.min(39,221/n,350/(n+1)),originX=215-(n+(extended?1:0))*side/2,originY=125-side*n/2
  for(let y=0;y<n;y++)for(let x=0;x<(extended?n+1:n);x++){
   const X=originX+x*side,Y=originY+y*side
   if(dots){
    if(x>y&&!extended)continue
    if(extended&&w.trim&&x===n){v+=dot4([X+side/2,Y+side/2],side*.33,'none','#b8a89c',1);continue}
    v+=dot4([X+side/2,Y+side/2],side*.354,x>y?'#e88746':'#138072','#fff',1)
   }else{
    const k=Math.max(x,y)
    v+='<rect x="'+(X+1.3)+'" y="'+(Y+1.3)+'" width="'+(side-2.6)+'" height="'+(side-2.6)+'" rx="'+Math.min(5,side/6)+'" fill="'+(k===n-1?'#ed9256':['#aad8cb','#6cbaac','#269480','#137967'][k%4])+'"/>'
   }
  }
  for(let y=0;y<n;y++)v+=text4([originX-17,originY+side*(y+.5)+5],y+1,'#426764',14)
  const msg=dots?(extended?(w.trim?'One column removed · '+n*n+' dots':'Two copies · '+n*(n+1)+' dots'):'One copy · '+n*(n+1)/2+' dots'):'Outer layer · '+(2*n-1)+' tiles &nbsp; / &nbsp; Total · '+n*n+' tiles'
  return '<div class="paper cwcanvas"><svg role="img" aria-label="'+(dots?n+' rows of dots'+(extended?(w.trim?' doubled, minus one column':' doubled'):''):n+' by '+n+' square with the newest layer highlighted')+'" viewBox="0 0 430 250">'+v+'</svg><div class="cwnum">'+(w.numbers?msg:(dots?'Count the dots in each row':'Count the orange tiles'))+'</div></div><div class="cwcontrols"><div class="apart"><div class="row">'+btn('down','−','mini','','aria-label="Decrease size" '+(n<=1?'disabled':''))+'<b>'+(dots?'Rows':'Side')+' '+n+'</b>'+btn('up','+','mini','','aria-label="Increase size" '+(n>=14?'disabled':''))+'</div><div class="row">'+(dots?switchBtn('arrange',extended?'One copy':'Double',extended)+(extended?switchBtn('trim',w.trim?'Restore column':'Remove column',w.trim):''):'')+switchBtn('numbers',w.numbers?'Hide numbers':'Show numbers',w.numbers)+'</div></div></div>'
 }
 return '<div class="paper cwmanual stack">'+(id==='paper'?'<h3>Hands-on experiment</h3><p>Gather the materials listed in the first move. Make a change and describe the result below.</p>':'<h3>'+esc(F.objects[id])+'</h3><p>Keep this notebook open while you use the original lab in a second tab. Return here to record what changed.</p><a class="mfjoin" target="_blank" rel="noopener" href="#'+id+'">Open the experiment</a>')+'<label class="cwfield">Setup and measurements<textarea rows="3" id="cwsetup">'+esc(w.log)+'</textarea></label></div>'
}
function snapshot(id){
 if(toolsKit.includes(id))return kitNote(doc||draft.lesson)
 if(id==='board')return 'Removed '+(obj.holes.map(cell).join(', ')||'none')+' · Dominoes '+obj.tiles.length+' · Uncovered by color '+boardCount().join(' / ')
 if(id==='square')return 'Side '+obj.n+(obj.numbers?' · Layer '+(2*obj.n-1)+' · Total '+obj.n**2:'')
 if(id==='dots')return obj.n+' rows · '+(obj.arrange?(obj.trim?'doubled, minus one column':'doubled'):'one triangle')+(obj.numbers?' · '+(obj.arrange&&obj.trim?obj.n**2:obj.n*(obj.n+1)*(obj.arrange?1:.5))+' dots':'')
 return obj.log.trim()
}
function manipulate(k,v){
 let w=obj
 if(k==='up'||k==='down')w.n=Math.min(14,Math.max(1,w.n+(k==='up'?1:-1)))
 if(k==='arrange')w.trim=false
 if(k==='numbers'||k==='arrange'||k==='trim')w[k]=!w[k]
 if(k==='colors')w.color=!w.color
 if(k==='tool'){w.pending=null;w.tool=v}
 if(k==='reset')obj=initialObj()
 if(k==='cell'){
   const x=Number(v),z=w.tiles.findIndex(t=>t.includes(x))
   if(w.tool==='remove'){
    if(z>=0)return say('Lift the domino in Place mode first.')
    if(w.holes.includes(x))w.holes=w.holes.filter(i=>i!==x)
    else if(w.holes.length<2)w.holes.push(x)
    else return say('Restore a missing cell first.')
   }else{
    if(z>=0){w.tiles.splice(z,1);w.pending=null}
    else if(w.holes.includes(x))return say('This cell has been removed.')
    else if(w.pending===x)w.pending=null
    else if(w.pending===null)w.pending=x
    else if(Math.abs(x%8-w.pending%8)+Math.abs(Math.floor(x/8)-Math.floor(w.pending/8))===1){w.tiles.push([w.pending,x]);w.pending=null}
    else return say('Choose a cell sharing an edge with '+cell(w.pending)+'.')
   }
 }
 const el=$('cwobject'),focus=document.activeElement?.dataset?.cmd
 el.innerHTML=play(doc?doc.object:draft.lesson.object)
 if(focus)el.querySelector('[data-cmd="'+focus+'"]')?.focus({preventScroll:true})
 storeStudent()
}
function storeStudent(){if(student){student.obj=obj;const ok=put(pref+student.key,student);if($('cwlocal'))$('cwlocal').textContent=ok?'Notebook saved in this browser':'Storage unavailable. Export notes before leaving.'}}
function openPath(lesson,key,row){
 doc=lesson
 student=get(pref+key,null)
 if(!student||student.snapshot!==JSON.stringify(doc))student={key,snapshot:JSON.stringify(doc),obj:initialObj(),step:0,trials:[],hints:0,seen:false,notes:{}}
 obj=student.obj;learn()
}
function studentField(k,title,rows=3){return '<label class="cwfield">'+title+'<textarea rows="'+rows+'" data-jot="'+k+'">'+esc(student.notes[k]||'')+'</textarea></label>'}
const qblock=(title,v)=>'<div class="stack tight"><div class="kicker">'+title+'</div><p>'+plain(v)+'</p></div>'
window.mfEvidence=()=>{if(!doc||!student)return ''
 const summary=student.step===0?snapshot(doc.object):[student.notes.guess,student.notes.counter,student.notes.proof].filter(Boolean).join('\n')
 return [doc.title,summary,student.step===0?student.notes.trial:''].filter(Boolean).join('\n')}
function learn(){
 const d=doc,t=student,i=t.step,part=d.status==='partial',preview=mode==='preview'
 heading((preview?'Student preview':mode==='example'?'Workshop example':rev?.stage==='published'?'Community path':stages[rev?.stage])+' · '+F.levels[d.level],d.title||'Untitled path',plain(d.question),preview?btn('backedit','Back to editor','soft','pencil'):mode==='example'?btn('copy','Edit example','soft','pencil'):mode==='assess'?'<a href="#review">Review queue</a>':'<a href="#community">Community paths</a>')
 const steps=['Experiment','Conjecture','Build a proof','Compare']
 let body=''
 if(i===0)body=qblock('First move',d.move)+qblock('Look closer',d.notice)+studentField('trial','What did you notice?',3)+btn('trial','Save trial','soft','save')
 if(i===1)body=qblock('Try to break your guess',d.stress)+studentField('guess','My conjecture')+studentField('counter','A case that changed my mind')
 if(i===2)body=qblock('Make it general',d.bridge)+[d.h1,d.h2,d.h3].slice(0,t.hints).map(h=>'<div class="tipbox">'+plain(h)+'</div>').join('')+(t.hints<3?btn('hint','Reveal one hint · '+t.hints+'/3','link','light'):'')+studentField('proof','My argument',7)
 if(i===3)body='<h2>'+(part?'Where does the proof stop?':'Compare two arguments')+'</h2>'+(t.notes.proof?'<details><summary>My argument</summary><p>'+plain(t.notes.proof)+'</p></details>':'<p>Try writing an argument on the previous tab before you compare.</p>')+(t.seen?qblock(part?'What has been proved':'Reference proof',d.proof)+(part?'<div class="tipbox"><b>Unresolved step</b><p>'+plain(d.gap)+'</p></div>':'')+qblock('Go further',d.extension)+qblock('Sources',d.source)+(d.lean?'<details><summary>Lean source · unverified</summary><pre class="kblean">'+esc(d.lean)+'</pre>'+btn('leanfile','Download .lean','mini')+'</details>':''):btn('show',part?'Reveal the partial argument':'Reveal the reference proof','','eye'))+studentField('follow','My next step')+(mode==='example'&&t.seen&&['square','dots'].includes(d.object)?'<a href="#example/'+(d.object==='dots'?'square':'dots')+'">Try the same question with '+(d.object==='dots'?'square layers':'two staircases')+'</a>':'')+((rev?.stage==='published'&&mode==='path')||mode==='example'?btn('branch','Develop a different proof','soft','pencil'):'')
 const saved=t.trials.map((trial,j)=>'<div class="divider stack tight"><div class="apart"><b>Trial '+(t.trials.length-j)+'</b>'+btn('restore:'+j,'Reopen','mini')+'</div><p>'+plain(trial.description)+'</p><p>'+plain(trial.note)+'</p></div>').join('')
 let bar='<div class="cwsteps">'+steps.map((step,n)=>btn('learn:'+n,step,'','',i===n?'aria-current="step"':'')).join('')+'</div>'
 const toNext='<div class="apart divider">'+(i?btn('learn:'+(i-1),'Back','plain'):'<span></span>')+(i<3?btn('learn:'+(i+1),steps[i+1],'solid'):btn('exportnotes','Export notes','soft','download'))+'</div>'
 let panel=card(body+'<button type="button" class="dkopen" data-mathdesk="2" data-evidence>Continue in proof tree ↗</button>'+toNext,'cwform')
 let meta='<div class="apart"><span>'+esc(d.credit||'Anonymous')+' · '+F.kinds[d.kind]+'</span><b class="cwtag '+(part?'warn':'')+'">'+F.statuses[d.status]+'</b></div><p class="small"><b>Before you start</b> &nbsp;'+plain(d.needs)+'</p>'+(part?'<p class="small">This path has a gap. The underlying problem may have a known solution.</p>':'')
 $('stage').innerHTML=bar+'<div class="cwlayout"><div class="stack">'+card(meta,'cwmini')+'<div class="panel" id="cwobject">'+play(d.object)+'</div>'+(saved?card('<h3>Saved trials</h3>'+saved):'')+'</div><div class="stack">'+panel+'<div class="apart"><span class="small" id="cwlocal"></span>'+btn('exportnotes','Export notes','plain mini','download')+'</div></div></div>'+(mode==='assess'?reviewPanel():'')
 storeStudent()
}
function reviewPanel(){
 const d=doc
 return '<div class="spaced">'+card('<div class="kicker">Editor only · '+stages[rev.stage]+'</div><h2>Review the discovery path</h2><details class="stack"><summary>Read all prompts, proof and attribution</summary>'+steps.flat().filter(k=>d[k]).map(k=>'<h3 class="spaced">'+labels[k]+'</h3><p>'+plain(d[k])+'</p>').join('')+'</details>'+(rev.stage==='changes'?qblock('Sent to author',rev.feedback):'<label class="cwfield">Private feedback to the author<textarea id="cwfeedback" maxlength="1600">'+esc(rev.feedback)+'</textarea></label>'+(rev.stage==='pending'?'<label class="check"><input id="cwchecked" type="checkbox">I tested the student steps and checked the mathematics, proof status, attribution and privacy.</label>':'')+'<div class="row">'+btn('return',rev.stage==='pending'?'Request changes':'Unpublish and request changes')+(rev.stage==='pending'?btn('publish','Approve and publish','solid'):'')+'</div>'))+'</div>'
}
function pathCard(r,view){
 const d=r.lesson,auth=view==='mine',revw=view==='review',pub=view==='published',editable=auth&&['draft','changes'].includes(r.stage)
 const a='<a href="#'+(revw?'assess':'path')+'/'+r.id+'">'+(revw?'Review path':pub?'Try this path':'View')+'</a>'
 return card('<div class="apart"><span class="kicker">'+(pub?F.levels[d.level]:stages[r.stage])+'</span><span class="cwtag '+(d.status==='partial'?'warn':'')+'">'+F.statuses[d.status]+'</span></div><h2>'+esc(d.title||'Untitled path')+'</h2><p>'+plain(d.question)+'</p><div class="small">'+esc(d.credit||'Anonymous')+' · '+esc(F.objects[d.object])+'</div>'+(auth&&r.feedback?'<p class="tipbox">Editor feedback · '+plain(r.feedback)+'</p>':'')+'<div class="row divider">'+a+(editable?btn('edit:'+r.id,'Edit','mini'):'')+(auth?btn((r.stage==='draft'?'delete:':'withdraw:')+r.id+':'+r.version,r.stage==='draft'?'Delete draft':r.stage==='published'?'Unpublish':'Withdraw','plain mini'):'')+'</div>','cwitem')
}
async function shelf(){
 const tick=seq,view=mode==='community'?'published':mode,pub=view==='published',review=view==='review'
 heading('Contributor workshop',pub?'Community proof paths':review?'Review submissions':'My work',pub?'Choose a path and try the mathematics before you open the proof.':review?'Check each path as a student before you publish. Only the author sees your feedback.':'Revisit your drafts, check review decisions and revise your work.','<a href="#contribute" class="mfjoin">Open editor</a>')
 const localCopy=view==='mine'&&draft?'<div class="cwcall"><div><div class="kicker">This browser</div><h2>'+esc(draft.lesson.title||'Untitled draft')+'</h2></div><a href="#contribute">Resume editing</a></div>':''
 const sample=pub?'<div class="apart more4"><h2>Workshop examples</h2></div><div class="cwfeatured">'+Object.entries(examples).map(([k,d])=>card('<div class="kicker">'+F.statuses[d.status]+'</div><h2>'+d.title+'</h2><p>'+d.question+'</p><a href="#example/'+k+'">Try example</a>')).join('')+'</div>':''
 if(who.offline||(!pub&&!who.signed)){
 $('stage').innerHTML=localCopy+card('<h2>'+(who.offline?'Working offline':'Sign in to open your shelf')+'</h2>'+login())+sample;return
 }
 const r=await api('?view='+view+'&offset='+offset);if(tick!==seq)return
 $('stage').innerHTML=localCopy+(r.items.length?'<div class="cwfeatured">'+r.items.map(x=>pathCard(x,view)).join('')+'</div>':card('<h3>'+(pub?'No community paths have been published yet.':review?'The queue is empty.':'No online drafts or submissions yet.')+'</h3><p>'+(pub?'Try a workshop example below, or contribute the first path.':review?'New submissions will appear here.':'In the editor, choose Save to My work to keep a private copy online.')+'</p>'))+'<div class="row spaced">'+(offset?btn('prev','Previous page'):'')+(r.more?btn('next','Next page'):'')+'</div>'+sample
}
function download(name,content,mime='text/plain'){
 let url=URL.createObjectURL(new Blob([content],{type:mime+';charset=utf-8'})),a=document.createElement('a')
 a.href=url;a.download='MathForge-'+name;a.click();setTimeout(()=>URL.revokeObjectURL(url),1800)
}
function studyNotes(){
 const t=student
 download('proof-notes.txt',[doc.title,doc.question,...t.trials.map(r=>r.description+'\n'+r.note),...Object.entries(t.notes).map(([k,v])=>({guess:'Conjecture',trial:'Observation',counter:'Counterexample',proof:'Argument',follow:'Further work'})[k]+'\n'+v),'Hints opened '+t.hints,'Reference argument '+(t.seen?'opened':'unopened')].join('\n\n'))
}
async function persist(k){
 if(k==='submit'){
  const m=missing()
  if(m.length)return say('Finish the highlighted fields first.')
  if(!draft.previewed)return say('Try the student preview after your last edit.')
  if(!$('cwpermit').checked)return say('Confirm your sharing permission first.')
 }
 let previous=draft,raw=JSON.stringify(previous.lesson),old=previous.uid
 const out=await api('',{action:k,id:draft.id,version:draft.version,lesson:draft.lesson,permission:k==='submit'})
 if(!draft||old!==draft.uid)return
 if(JSON.stringify(draft.lesson)!==raw){
  if(k==='submit'){draft=firstDraft(draft.lesson);draft.dirty=true;keep();say('Earlier version submitted. New edits kept as a local draft.')}
  else{Object.assign(draft,out);keep(true);say('Earlier version saved. Save the latest edits again.')}
  return
 }
 if(k==='save'){Object.assign(draft,out,{dirty:false,imported:false});keep();say('Private draft saved to My work.');return}
 draft=null;put(local,null);authorStep=0;location.hash='mine'
 note('Path submitted','<p>The editor can now try your path. You can track feedback and withdraw it in My work.</p>'+btn('ok','Got it','solid'))
}
async function dispatch(name){
 let [k,v,num]=name.split(':')
 if(k==='visual')return visualEdit(v)
 if(k==='capture'){
  const g=obj.kit
  if(!g||validateKit(draft.lesson))return say('Check the starting graph first.')
  const setup=g.nodes.length+': '+g.edges.map(p=>p.map(n=>g.nodes.indexOf(n)+1).join('-')).join(', ')
  if(setup.length>F.limits.setup)return say('Use fewer edges for this starting graph.')
  draft.lesson.setup=setup;obj=initialObj();keep(true);editor();return
 }
 if(k==='kit')return kitChange(v,num)
 if(k==='builder'){draft.lesson.builder=v;keep(true);editor();return}
 if(['down','up','arrange','trim','numbers','reset','colors','cell','tool'].includes(k))return manipulate(k,v)
 switch(k){
 case 'retry':route(location.hash.slice(1));return
 case 'guide':note('What makes a good proof path?','<h3>Give students a decision</h3><p>Choose something they can change. Describe two trials and a way to record the difference. For a custom object, include the materials and construction in First move.</p><h3>Let a guess fail</h3><p>Ask for a prediction, test a boundary case, then give three optional hints that move from observation to a reason.</p><h3>Make the proof checkable</h3><p>Separate evidence from a general argument. For a new approach, give the proven steps and name any gap. An unfinished route does not establish a new theorem.</p><h3>Try it before submitting</h3><p>Preview the student path. Submit with sources and permission to share. The editor checks the mathematics and can return a path for revisions. Students can build a different route from a published path.</p>');return
 case 'ok':return close()
 case 'templates':return templates()
 case 'empty':return replaceDraft(empty())
 case 'load':close();return replaceDraft(examples[v])
 case 'step':authorStep=Number(v);editor();scroll();return
 case 'kind':draft.lesson.kind=v;if(v==='known')draft.lesson.status='complete';keep(true);editor();return
 case 'fix':authorStep=v==='setup'?1:steps.findIndex(a=>a.includes(v));editor();$('cwf-'+v)?.focus();return
 case 'save':case 'submit':return persist(k)
 case 'export':if(validateKit(draft.lesson))return say(validateKit(draft.lesson));download('path.json',JSON.stringify({format:'mathforge-path-1',lesson:draft.lesson},null,2),'application/json');return
 case 'preview':if(validateKit(draft.lesson))return say(validateKit(draft.lesson));location.hash='preview';return
 case 'backedit':location.hash='contribute';return
 case 'copy':return replaceDraft(doc)
 case 'learn':student.step=Number(v);learn();scroll();return
 case 'hint':student.hints=Math.min(student.hints+1,3);learn();return
 case 'show':student.seen=true;learn();return
 case 'trial':{
  const description=snapshot(doc.object),note=student.notes.trial||''
  if(!description&&!note.trim())return say('Record the setup or an observation first.')
  student.trials.unshift({description,note,obj:copy(obj)});student.notes.trial='';learn();say('Trial saved. Change one thing and try again.');return
 }
 case 'restore':obj=copy(student.trials[+v].obj);student.notes.trial=student.trials[+v].note;student.step=0;learn();scroll();return
 case 'leanfile':return download('Argument.lean',doc.lean)
 case 'exportnotes':return studyNotes()
 case 'branch':return replaceDraft({...empty(),setup:doc.setup,measures:doc.measures,builder:doc.builder,rule:doc.rule,actions:doc.actions,object:doc.object,level:doc.level,question:doc.question,needs:doc.needs,title:('Another route · '+doc.title).slice(0,95),source:('Based on '+doc.title+' by '+(doc.credit||'Anonymous')+(rev?' · MathForge path '+rev.id:' · MathForge workshop example')).slice(0,650),kind:'new',status:'partial'})
 case 'prev':case 'next':offset=Math.max(0,offset+(k==='prev'?-12:12));await shelf();scroll();return
 case 'edit':{
 const {row}=await api('?view=one&id='+v);return replaceDraft(row.lesson,row)
 }
 case 'delete':case 'withdraw':{
 if(!confirm(k==='delete'?'Permanently delete this online draft?':'Move this path back to a private draft? It will leave review or publication.'))return
 const r=await api('',{action:k,id:v,version:+num})
 if(draft?.id===v){if(k==='delete'){draft.id=null;draft.version=0;draft.stage='draft'}else Object.assign(draft,r);keep()}
 offset=0;await shelf();return
 }
 case 'publish':case 'return':{
 const checked=$('cwchecked')?.checked,feedback=$('cwfeedback').value
 if(k==='publish'&&!checked)return say('Complete the review check first.')
 if(k==='return'&&!feedback.trim())return say('Describe the changes you would like.')
 if(k==='publish'&&!confirm('Publish this path for everyone with access to MathForge?'))return
 await api('',{action:k,id:rev.id,version:rev.version,feedback,checked});location.hash='review';return
 }
 }
}
document.addEventListener('input',e=>{
 let a=e.target,k=a.dataset.field,j=a.dataset.jot
 if(k&&draft){
  draft.lesson[k]=a.value;keep(true)
  if(['object','status'].includes(k)){if(k==='object'){kitSelect(draft.lesson);obj=initialObj()}editor();return}
  const id={title:'cwttl',question:'cwq',move:'cwmove',h1:'cwmove'}[k]
  if(id&&$(id))$(id).innerHTML=typeset(a.value)
  if(['setup','rule','actions','measures'].includes(k)){obj=initialObj();$('cwobject').innerHTML=play(draft.lesson.object)}
  if($('cwcheck'))$('cwcheck').innerHTML=checkHtml()
 }
 if(j&&student){student.notes[j]=a.value;storeStudent()}
 if(a.id==='cwsetup'){obj.log=a.value;storeStudent()}
})
document.addEventListener('click',async e=>{
 const el=e.target.closest('[data-cmd]')
 if(!el||el.disabled||locked)return
 const cmd=el.dataset.cmd
 try{locked=true;await dispatch(cmd)}
 catch(err){note('Could not finish',plain(err.message)+btn('ok','Close'))}
 finally{locked=false}
})
document.addEventListener('change',async e=>{
 if(e.target.id!=='cwfile')return
 const file=e.target.files?.[0];if(!file)return
 try{
 if(file.size>90000)throw Error()
 const v=JSON.parse(await file.text()),input=v.lesson,d=empty()
 if(v.format!=='mathforge-path-1')throw Error()
 for(const [k,values] of Object.entries({kind:F.kinds,object:F.objects,level:F.levels,status:F.statuses})){
 if(!Object.hasOwn(values,input[k])||typeof input[k]!=='string')throw Error();d[k]=input[k]
 }
 for(const [k,n] of Object.entries(F.limits)){if(input[k]==null&&["builder", "setup", "measures", "actions", "rule", "lean"].includes(k)){d[k]=k==='builder'?'guided':'';continue}if(typeof input[k]!=='string'||input[k].length>n)throw Error();d[k]=input[k]}
 if(d.kind==='known'&&d.status!=='complete'||!['','guided','mathematical','research'].includes(d.builder)||validateKit(d))throw Error()
 close();if(replaceDraft(d)){draft.imported=true;keep(true)}
 }catch{note('Invalid path file','<p>Choose an unmodified MathForge path JSON export under 90 KB.</p>')}
})
return {home,route}
})()
