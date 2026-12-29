(()=>{
"use strict"
// Only integer inputs. All row operations and comparisons use arbitrary precision.
const factors=[1,-1,2,-2,4194304,-4194304]
const kinds=['Observation','Conjecture','Failed approach','Counterexample to a local claim','Partial proof','Proof of a subproblem']
const tasks=['Separate the labels','Mix the labels','Test cancellation','Beyond small cases']
const prompts=[
 'How small can W be when each square goes to just one piece? Explain why.',
 'Does the same lower bound on W survive when selected labels can interact?',
 'Can W fall below d² during extreme cancellation? Find a pair or explain the obstruction.',
 'What additional inequality for two cut ranks might help force the disk bound? Give a precise domain, argument and remaining gap.'
]
function validCase(p){
 return !!p && ['step','d','w','z','c'].every(k=>Number.isSafeInteger(p[k])) &&
  p.d>=2&&p.d<=4&&p.step>=0&&p.step<4&&p.w>=0&&p.w<2**(p.d*p.d)&&p.z>=0&&p.z<2**(p.d*p.d)&&factors.includes(p.c)
}
function cleanCase(p){
 if(!validCase(p))throw Error('Invalid experiment settings.')
 return {step:p.step,d:p.d,w:p.w,z:p.step>1?p.z:0,c:p.step>1?p.c:1}
}
function rank(input){
 const a=input.map(row=>row.map(x=>BigInt(x)))
 let k=0
 const pivots=[]
 for(let j=0;j<a.length;j++){
  let p=k
  while(p<a.length && !a[p][j])p++
  if(p===a.length)continue
  ;[a[k],a[p]]=[a[p],a[k]]
  for(let i=k+1;i<a.length;i++){
   if(!a[i][j])continue
   let left=a[k][j],right=a[i][j]
   for(let col=j;col<a.length;col++)a[i][col]=left*a[i][col]-right*a[k][col]
  }
  pivots.push(j+1);k++
 }
 return {count:k,pivots}
}
function compute(raw){
 const p=cleanCase(raw),{step,d,w,z,c}=p,n=d*d
 const create=fn=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>fn(i,j)))
 const bit=(mask,k)=>(mask>>k)&1
 const A=create((i,j)=>step===0?Number(i===j)*bit(w,i):bit(w,i)*bit(w,j)+c*bit(z,i)*bit(z,j))
 const V=create((i,j)=>Number(i===j)-A[i-i%d+j%d][j-j%d+i%d])
 const R=rank(A),B=rank(V)
 const r=R.count,b=B.count
 let a2=0n,tr=0n
 for(let i=0;i<n;i++){
   tr+=BigInt(A[i][i])
   for(const x of A[i])a2+=BigInt(x)**2n
 }
 const v2=BigInt(n)-2n*tr+a2,inner=tr-a2,q=2n**36n
 const energy=a2+v2
 const strong=energy>BigInt(n)*q,angle=inner<0n && inner**2n*q**2n>(q-1n)**2n*a2*v2
 return {p,n,r,b,m:n*b,W:r+b,A,V,R,B,energy:String(energy),strong,angle}
}
const trials=Array.from({length:511},(_,i)=>{
 const w=i+1
 const {r,b,W}=compute({step:2,d:3,w,z:1,c:4194304})
 return {w,r,b,W}
})
const counts = new Map()
for (const {W} of trials) counts.set(W, (counts.get(W) ?? 0) + 1)
const min=Math.min(...trials.map(t=>t.W))
const best=trials.filter(t=>t.W===min).map(t=>t.w)
console.log('Boards tested',trials.length,'Minimum',min,'Masks',best)
const max = Math.max(...counts.keys())
console.table(Array.from({length:max-min+1},(_,i)=>({W:min+i,boards:counts.get(min+i)??0})))
console.table([trials[83],trials[80]])
if(min!==6||best.join(',')!=='84,98,140,161,266,273'||trials[80].W!==10)throw Error('Unexpected result')
})()
