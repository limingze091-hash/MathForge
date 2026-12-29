import fields from "../lab/fields.json" with {type:"json"};
type Identity = {userId:string, email:string}|null;
type Row = { id:string, author:string, stage:string, lesson:string, feedback:string, version:number, changed:number };
const response=(data:object,status=200)=>Response.json(data,{status,headers:{"Cache-Control":"private, no-store","X-Content-Type-Options":"nosniff"}});
const fail=(error:string,status=400)=>response({error},status);
const conflict=()=>fail("This version changed. Reopen the latest version from My work.",409);
const publicView=(row:Row)=>({id:row.id,stage:row.stage,version:row.version,changed:row.changed,lesson:JSON.parse(row.lesson)});
function validate(input:unknown,submit:boolean){
 if(!input||typeof input!=="object")return;
 const data=input as Record<string,unknown>, result:Record<string,string>={};
 for(const [k,opts] of Object.entries({object:fields.objects,level:fields.levels,kind:fields.kinds,status:fields.statuses})){
   const value=data[k];
   if(typeof value!=="string"||!Object.hasOwn(opts,value))return;
   result[k]=value;
 }
 if(result.kind==="known"&&result.status!=="complete")return;
 for(const [k,max] of Object.entries(fields.limits)){
   const value=data[k]??"";
   if(typeof value!=="string"||value.length>max)return;
   result[k]=value.trim();
   if(submit&&!["builder", "setup", "measures", "actions", "rule", "lean"].includes(k)&&!result[k]&&k!=="credit"&&!(k==="gap"&&result.status==="complete"))return;
 }
 if(!['','guided','mathematical','research'].includes(result.builder))return;
 if(submit&&['graph','plane','seq','matrix','function','model'].includes(result.object)&&!result.setup)return;
 if(result.status==="complete")result.gap="";
 return JSON.stringify(result);
}
const validId=(id:unknown):id is string=>typeof id==="string"&&/^[0-9a-f]{8}-[0-9a-f-]{27}$/.test(id);
export async function handle(req:Request,db:D1Database,u:Identity,ownerEmail:string|undefined,signIn:string){
 const url=new URL(req.url),editor=!!(ownerEmail&&u&&ownerEmail.toLowerCase()===u.email.toLowerCase());
 const who={signed:!!u,editor,signIn};
 const read=(id:string)=>db.prepare("SELECT * FROM lessons WHERE id=?").bind(id).first<Row>();
 if(req.method==="GET"){
  const view=url.searchParams.get("view")||"me";
  if(view==="me")return response(who);
  if(view==="one"){
   const id=url.searchParams.get("id");
   const row=validId(id)?await read(id):null;
   if(!row)return fail("This path is unavailable.",404);
   const mine=u?.userId===row.author,reviewable=editor&&row.stage!=="draft";
   if(!mine&&!reviewable&&row.stage!=="published")return fail("This path is unavailable.",404);
   return response({...who,row:{...publicView(row),mine,feedback:(mine||reviewable)?row.feedback:""}});
  }
  if(view!=="published"&&view!=="mine"&&view!=="review")return fail("Unknown shelf.");
  if(view==="review"&&!editor || view==="mine"&&!u)return fail("Sign in with the right account.",403);
  const offset=Math.max(0,Math.min(1000000,parseInt(url.searchParams.get("offset")||"0")||0));
  const clause=view==="mine"?"author=?":view==="review"?"stage IN ('pending','published','changes')":"stage='published'";
  const order=view==="review"?"(stage='pending') DESC, ":"";
  const rows=await db.prepare("SELECT * FROM lessons WHERE "+clause+" ORDER BY "+order+"changed DESC, id LIMIT 13 OFFSET ?").bind(...(view==="mine"?[u!.userId,offset]:[offset])).all<Row>();
  return response({...who,more:rows.results.length>12,items:rows.results.slice(0,12).map(r=>({...publicView(r),feedback:view==="published"?"":r.feedback}))});
 }
 if(!u)return fail("Sign in before sending this path.",401);
 if(req.method!=="POST"||req.headers.get("x-mathforge")!=="studio"||req.headers.get("content-type")?.split(";")[0]!=="application/json"||req.headers.get("sec-fetch-site")==="cross-site")return fail("Use the MathForge editor.",403);
 if(Number(req.headers.get("content-length"))>90000)return fail("File too large.",413);
 const raw=await req.text();
 if(raw.length>90000)return fail("File too large.",413);
 let body;try{body=JSON.parse(raw)}catch{return fail("Invalid request.")}
 if(!body||typeof body!=="object")return fail("Missing fields.");
 const {action,id,version}=body;
 const row=validId(id)?await read(id):null;
 if(id!=null&&!row)return fail("Path not found.",404);
 if(row&&row.version!==version)return conflict();
 let state="",feedback=row?.feedback||"",lesson=row?.lesson||"";
 const now=Date.now(),key=row?.id||crypto.randomUUID();
 if(action==="save"||action==="submit"){
   if(row&&(row.author!==u.userId||!["draft","changes"].includes(row.stage)))return fail("This path cannot be edited.",403);
   if(action==="submit"&&body.permission!==true)return fail("Confirm permission to share.");
   const clean=validate(body.lesson,action==="submit");
   if(!clean)return fail("Check all required fields and length limits.");
   lesson=clean;state=action==="submit"?"pending":row?.stage||"draft";
   if(!row){
     const create=await db.prepare("INSERT INTO lessons (id,author,stage,lesson,version,changed) SELECT ?,?,?,?,1,? WHERE (SELECT count(*) FROM lessons WHERE author=? AND stage!='published') < 50").bind(key,u.userId,state,lesson,now,u.userId).run();
     if(!create.meta.changes)return fail("You have 50 active drafts or submissions. Delete an unused draft first.",429);
     return response({id:key,version:1,stage:state},201);
   }
 }else if(action==="withdraw"&&row?.author===u.userId&&["pending","published","changes"].includes(row.stage)){
   state="draft";
 }else if(action==="delete"&&row?.author===u.userId&&row.stage==="draft"){
   const del=await db.prepare("DELETE FROM lessons WHERE id=? AND version=?").bind(key,version).run();
   return del.meta.changes?response({deleted:true}):conflict();
 }else if(editor&&row&&((row.stage==="pending"&&(action==="publish"||action==="return"))||(row.stage==="published"&&action==="return"))){
   if(typeof body.feedback!=="string"||body.feedback.length>1600)return fail("Check the review note.");
   feedback=body.feedback.trim();
   if(action==="return"&&!feedback)return fail("Explain what the author should revise.");
   if(action==="publish"&&body.checked!==true)return fail("Check the path and the mathematical status first.");
   state=action==="publish"?"published":"changes";
 }else return fail("This action is unavailable.",403);
 const res=await db.prepare("UPDATE lessons SET lesson=?,feedback=?,stage=?,version=version+1,changed=? WHERE id=? AND version=?").bind(lesson,feedback,state,now,key,version).run();
 return res.meta.changes?response({id:key,stage:state,version:version+1}):conflict();
}
