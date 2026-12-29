// Host-independent equivalent of the two API route adapters.
// Configure on the server. Never construct a user from a submission.
import {research} from './lib/research.ts'
import {handle} from './lib/lessons.ts'
export function createRouter({db, getVerifiedUser, editorEmail, signInPath}) {
  if (!db || typeof getVerifiedUser!=='function' || typeof signInPath!=='function') {
    throw new Error('Provide a database, verified server identity and a sign-in route.')
  }
  return async function route(req) {
    const path=new URL(req.url).pathname
    if (!['/api/research','/api/studio'].includes(path)) return new Response(null,{status:404})
    if (!['GET','POST'].includes(req.method)) return new Response(null,{status:405,headers:{Allow:'GET, POST'}})
    const open=path==='/api/research'
    try {
      const user=await getVerifiedUser(req)
      if (user!==null && (!user?.userId || typeof user.userId!=='string' || !user.email || typeof user.email!=='string')) throw new Error('Invalid identity')
      const returnTo=open?'/#research/write':'/#contribute'
      return await (open?research:handle)(req,db,user,editorEmail,signInPath(returnTo))
    } catch {
      return Response.json({error:'The review service could not connect. Your draft stays in this browser.'},{status:503,headers:{'Cache-Control':'no-store'}})
    }
  }
}
