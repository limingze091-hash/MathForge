import assert from 'node:assert/strict'
import {createRouter} from '../router.mjs'
const withUser = u=>createRouter({db:{},getVerifiedUser:async()=>u,editorEmail:'owner@example.test',signInPath:p=>'/signin?to='+encodeURIComponent(p)})
const guest=withUser(null)
const editor=withUser({userId:'ed',email:'owner@example.test'})
for(const [path,redirect] of [['research','/#research/write'],['studio','/#contribute']]) {
  const q=new Request('https://example.test/api/'+path+'?view=me')
  const body=await (await guest(q)).json()
  assert.equal(body.signed,false)
  assert.equal(body.signIn,'/signin?to='+encodeURIComponent(redirect))
  assert.equal((await (await editor(q)).json()).editor,true)
  assert.equal((await withUser({email:'owner@example.test'})(q)).status,503)
  assert.equal((await guest(new Request(q.url,{method:'PUT'}))).status,405)
}
console.log('Portable API routes passed.')
