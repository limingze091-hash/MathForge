// Only integer inputs. All row operations and comparisons use arbitrary precision.
export const factors=[1,-1,2,-2,4194304,-4194304]
export const kinds=['Observation','Conjecture','Failed approach','Counterexample to a local claim','Partial proof','Proof of a subproblem']
export const tasks=['Separate the labels','Mix the labels','Test cancellation','Beyond small cases']
export const prompts=[
 'How small can W be when each square goes to just one piece? Explain why.',
 'Does the same lower bound on W survive when selected labels can interact?',
 'Can W fall below d² during extreme cancellation? Find a pair or explain the obstruction.',
 'What additional inequality for two cut ranks might help force the disk bound? Give a precise domain, argument and remaining gap.'
]
export function validCase(p){
 return !!p && ['step','d','w','z','c'].every(k=>Number.isSafeInteger(p[k])) &&
  p.d>=2&&p.d<=4&&p.step>=0&&p.step<4&&p.w>=0&&p.w<2**(p.d*p.d)&&p.z>=0&&p.z<2**(p.d*p.d)&&factors.includes(p.c)
}
export function cleanCase(p){
 if(!validCase(p))throw Error('Invalid experiment settings.')
 return {step:p.step,d:p.d,w:p.w,z:p.step>1?p.z:0,c:p.step>1?p.c:1}
}
export function rank(input){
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
export function compute(raw){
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
export function summary(p){
 const a=compute(p)
 return 'd = '+p.d+', r = '+a.r+', m = '+a.m+', W = '+a.W+' of '+a.n+'. Energy ratio = '+a.energy+'/'+a.n+'.'
}
export const fields={claim:420,reason:3500,gap:900,credit:65,tools:600}
export function cleanNote(o,full=true){
 if(!o||typeof o!=='object'||!kinds.includes(o.kind))throw Error('Choose a contribution type.')
 const v={kind:o.kind,p:cleanCase(o.p)}
 for(const [k,size] of Object.entries(fields)){
  if(typeof o[k]!=='string'||o[k].length>size)throw Error('Check the length of '+k+'.')
  v[k]=o[k].trim()
  if(full&&k!=='credit'&&!v[k])throw Error('Complete your claim, reasoning, next question and contribution statement.')
 }
 return v
}
