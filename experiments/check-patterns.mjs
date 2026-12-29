import {readFileSync} from 'node:fs'
import {runInNewContext} from 'node:vm'
import {strict as assert} from 'node:assert'
import {result} from '../site/math.mjs'
const source=readFileSync(new URL('../site/atlas.js',import.meta.url),'utf8')
const model=source.slice(source.indexOf('const rankPairs='),source.indexOf('const allP='))
const measure=runInNewContext(model+'\nmeasure',{read:(k,f)=>f})
const minimum=[]
for(let m=1;m<512;m++){
 const t=measure(3,m)
 const [_,r,b,w]=result(0,m).match(/W = (\d) \+ (\d) = (\d+)/)
 assert.equal(t.ranks,r+b)
 assert.equal(t.W,+w)
 let pairs=0
 for(let i=0;i<9;i++)for(let j=0;j<i;j++){
  if((m>>i&1)&&(m>>j&1)&&(i%3===j%3||Math.floor(i/3)===Math.floor(j/3)))pairs++
 }
 assert.equal(t.D,pairs)
 assert.equal(t.cells===3&&pairs===0,t.W===6)
 if(t.W===6)minimum.push(m)
}
assert.equal(minimum.length,6)
for(let n=2;n<=5;n++)assert.equal(measure(n,2**(n*n)-1).D,n*n*(n-1))
console.log('All 511 rank pairs, collision counts, six minimizers and full grids passed.')
