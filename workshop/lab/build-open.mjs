import {readFileSync as read,writeFileSync as write} from 'node:fs'
const text=f=>read(f,'utf8')
const script=['(()=>{','"use strict"',text('lib/ranks.mjs').replace(/^export /gm,''),'const css='+JSON.stringify(text('lab/workspace.css')),text('lab/workspace.js'), '})();'].join('\n')
write('public/openlab.js',script)
