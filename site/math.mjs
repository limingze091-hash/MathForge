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
const factors=[4194304]
export const topics=['Why exactly six?', 'The Japanese Triangle','Square Quotient']
export const defaults=[84,[0,1,0,3,1,4], [8,30]]
export function result(t,v){
 const int=(x,a,b)=>Number.isInteger(x)&&x>=a&&x<=b
 if(t===0&&int(v,1,511)){
  const {r,b,W}=compute({step:2,d:3,w:v,z:1,c:4194304})
  return 'Mask '+v+' · W = '+r+' + '+b+' = '+W
 }
 if(t===1&&Array.isArray(v)&&int(v.length,2,12)&&v.every((x,i)=>int(x,0,i))){
  let dp=[1]
  for(let i=1;i<v.length;i++)dp=Array.from({length:i+1},(_,j)=>Math.max(dp[j]??0,dp[j-1]??0)+Number(v[i]===j))
  return 'Best path collects '+Math.max(...dp)+' of '+v.length+' red dots'
 }
 if(t===2&&Array.isArray(v)&&v.length===2&&v.every(x=>int(x,1,10000))){
  let [a,b]=v,n=a*a+b*b,d=a*b+1,k=n/d
  return n+' / '+d+(n%d?' · not integral':' = '+k+' · '+(Number.isInteger(Math.sqrt(k))?'square':'non-square')+' · other root '+(k*b-a))
 }
 throw Error('Check your experiment inputs.')
}
