import vm from 'node:vm'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const src=readFileSync('public/atlas.js','utf8')
const ctx={};vm.runInNewContext(src.slice(src.lastIndexOf('const kinds='),src.indexOf('function stop(){clearTimeout(timer)')),ctx)
const M=ctx.matrices
assert.equal(M('1 2\n3 4','','Determinant'),'-2')
assert.equal(M('1 2 3; 2 4 6','','Rank'),'1')
assert.equal(M('0 1;1 0','','Determinant'),'-1')
assert.equal(M('1 2 3','3;4;5','Multiply'),'26')
assert.equal(M('1 2;3 4','','Transpose'),'1   3\n2   4')
assert.equal(M('0 0;0 0','','Rank'),'0')
assert.equal(ctx.validTree([{parent:0,kind:'Question',text:'x'}]),false)
assert.equal(ctx.validTree([{parent:-1,kind:'Question',text:'x'},{parent:0,kind:'Lemma',text:'y'}]),true)
const cas=readFileSync('public/algebra.js','utf8')
for(const [op,expr,answer] of [['Expand','(x+1)^2','1+2*x+x^2'],['Differentiate','sin(x)','cos(x)'],['Factor','x^2-1','(1+x)*(-1+x)'],['Solve','x^2-4','{2, -2}'],['Integrate','x^2','(1/3)*x^3'],['Simplify','(x^2-1)/(x-1)','1+x']]){
 const w={postMessage:r=>assert.equal(r.value,answer)}
 w.self=w;vm.runInNewContext(cas,w,{timeout:3000})
 w.onmessage({data:{op,expr,variable:'x'}})
}
console.log('Local algebra, matrices and tree tests passed.')
