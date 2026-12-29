import base from "../lab/index.html?raw";
import css from "../lab/studio-style.txt?raw";
import studio from "../lab/studio.js?raw";
import fields from "../lab/fields.json";
export const dynamic="force-dynamic";
const html=base.replace("/* STUDIO_STYLE */",()=>css).replace("/* STUDIO_SCRIPT */",()=> "const model5="+JSON.stringify(fields)+";\n"+studio);
export function GET(){
  return new Response(html,{headers:{"Content-Type":"text/html; charset=utf-8","Cache-Control":"no-cache","X-Content-Type-Options":"nosniff","Referrer-Policy":"same-origin"}});
}
