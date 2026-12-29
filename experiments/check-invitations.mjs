import {readFileSync} from 'node:fs'
import {runInNewContext} from 'node:vm'
import assert from 'node:assert/strict'
const src=readFileSync(new URL('../site/atlas.js',import.meta.url),'utf8')
const part=(a,b)=>src.slice(src.indexOf(a),src.indexOf(b,src.indexOf(a)))
const {election,voterSets,fitArea,parseElection}=runInNewContext(part('const voterSets=','// End of measurement engines')+part('function parseElection','main.addEventListener')+';({election,voterSets,fitArea,parseElection})')
for(let i=0;i<2;i++){
 const p=voterSets[i],s=p[0].map((v,j)=>v.join(' ')+' / '+p[1][j].join(' ')).join('\n')
 assert.equal(JSON.stringify(parseElection(s)),JSON.stringify(p))
 const r=election(p)
 assert.equal(r.radii.join(','),i?'3,2,1':'1,2,3')
 assert.equal(new Set(r.base.map(b=>b.w)).size,1)
}
assert.throws(()=>parseElection('1 1 1 / 2 2 2\n'.repeat(3)))
assert.throws(()=>parseElection('1 2 3 / 1 2 4\n'.repeat(3)))
const expected=[2.851267,3.161835,2.861225,2.902132,2.5,3.7]
expected.forEach((x,i)=>assert(Math.abs(fitArea(i-1).min-x)<.000001))
console.log('Both ballot profiles, invalid inputs and six constrained quadratic minima passed.')

// Use the sorted-gain method independently of the exhaustive subset search.
const {gainProof,ballots}=runInNewContext(part('const voterSets=','// End of measurement engines')+';({gainProof,ballots})')
let seed=7, ties=0, unreachable=0
function pick(bound){
 seed=(Math.imul(1664525,seed)+1013904223)>>>0
 return Math.floor(seed*bound/2**32)
}
function prefs(top){
 const a=[]
 while(a.length<3){
  const x=pick(9)*12
  if(!a.includes(x))a.push(x)
 }
 if(a.indexOf(Math.max(...a))===top)return prefs(top)
 return a
}
function checkProfile(pair){
 const exact=election(pair)
 for(let r=0;r<3;r++){
  const {rows,radius}=gainProof(pair,r)
  assert.equal(radius,exact.radii[r])
  if(!Number.isFinite(radius))unreachable++
  for(const {c,w,gap,count,gains,sums} of rows){
   for(let j=0;j<gains.length;j++){
    const m=gains.slice(0,j+1).reduce((mask,x)=>mask|(1<<(x.i-1)),0)
    const t=ballots(pair,m)[r].totals
    assert.equal(t[c]-t[w]+gap,sums[j])
    if(t[c]===t[w])ties++
    assert.equal(j+1>=count,t[c]>t[w]||(c<w&&t[c]===t[w]))
   }
  }
 }
}
voterSets.forEach(checkProfile)
for(let trial=0;trial<1000;trial++){
 const original=Array.from({length:3+trial%2},()=>prefs())
 const alt=original.map(a=>prefs(a.indexOf(Math.max(...a))))
 checkProfile([original,alt])
}
assert(ties>0&&unreachable>0)
console.log('Sorted gains agree with all subsets on both examples and 1,000 generated profiles, including ties and unreachable thresholds.')

// Table 2, Appendix B (p. 350). Each row is one area group in the printed order.
const trials=[
 [43.477883,49.966365,48.468418,64.566874,50.843819],
 [52.462276,58.760585,65.372949,46.188738,52.013032],
 [59.225396,52.448773,55.688646,51.137875,48.741530],
 [54.984278,44.605429,49.132122,56.677614,48.679626],
 [62.838206,61.382593,62.217433,61.551081,62.552385]
]
const means=trials.map(row=>row.reduce((a,b)=>a+b)/row.length)
assert.deepEqual(means.map(x=>Number(x.toFixed(4))),[51.4647,54.9595,53.4484,50.8158,62.1083])
// Center the equally spaced groups at t=0, using t=(area−3.1)/0.3.
// 1, t and t²−2 are pairwise orthogonal on the five groups.
function minimizer(data){
 let linear=0,quadratic=0
 data.forEach((group,j)=>group.forEach(y=>{
  const t=j-2
  linear+=y*t
  quadratic+=y*(t*t-2)
 }))
 assert(quadratic>0)
 return 3.1-.3*(linear/10)/(2*quadratic/14)
}
const all=minimizer(trials)
assert(Math.abs(minimizer(means.map(m=>[m]))-all)<1e-12)
assert.equal(all.toFixed(6),'2.851264')
assert.equal(minimizer(means.map(m=>[+m.toFixed(4)])).toFixed(6),'2.851267')
assert.equal((32.51125/(2*6.23452)).toFixed(3),'2.607')
console.log('Chalk replication passed for the 25 Table 2 trials, five exact means, five rounded means and printed equation.')
