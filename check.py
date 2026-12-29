from pathlib import Path
from fractions import Fraction as Q
from zipfile import ZipFile
from subprocess import run
import base64, json, re, os
from offline import build
os.chdir(Path(__file__).resolve().parent)
site=Path('site')
proof=site/'proof'
with ZipFile(proof/'MathForge-CircleCore.zip') as z:
    assert z.testzip() is None
    for p in Path('research').rglob('*'):
        if p.is_file():assert z.read('MathForge-CircleCore/'+str(p.relative_to('research')))==p.read_bytes()
assert (proof/'CircleCoreDirect.lean').read_bytes()==Path('research/CircleCoreDirect.lean').read_bytes()
assert (proof/'standalone.txt').read_bytes()==Path('research/verification/standalone.txt').read_bytes()
assert (proof/'standalone.txt').read_text().rstrip().endswith('PASS standalone')
assert (proof/'CircleCore-Note.pdf').read_bytes().startswith(b'%PDF')
for name in ['Result.lean','Residual.lean']:
    assert (proof/name).read_bytes()==(Path('research/extensions')/name).read_bytes()
run(['python3','research/assemble.py','--check'],check=True)
run(['node','--check','site/journey.js'],check=True)
offline=build()
assert '<script src="./openlab.js">' not in offline
assert 'window.mfPacked=embedded' in offline and 'Why exactly six?' in offline
for name in ['algebra.js','openlab.js','atlas.js','journal.js','atlas.css','journey.js','classics.html']:
    assert (site/name).read_bytes()==(Path('workshop/public')/name).read_bytes()
assert '<script src=' not in offline and 'href="./atlas.css"' not in offline
assert 'data-mode="local"' in offline and 'data-mode="live"' in Path('workshop/lab/index.html').read_text()
assert 'window.MFArchive=' in offline
journal_pdf=Path('docs/My-Research-Journal.pdf').read_bytes()
for f in (site/'My-Research-Journal.pdf',Path('workshop/public/My-Research-Journal.pdf')):
    assert f.read_bytes()==journal_pdf
assert 'data:application/pdf;base64,'+base64.b64encode(journal_pdf).decode() in offline
assert all(r in offline for r in ('#home','research/home','participate','notebook','catalog','research/challenge'))
assert all(x in offline for x in ('#journal/write','#journal/proof','My Research Journal'))
for name in ('atlas.js','openlab.js','journal.js'):
    run(['node','--check',str(site/name)],check=True)
assert 'qatest.html' not in Path('workshop/app/route.ts').read_text()
packed=json.loads(re.search('const packed=(.*)',offline)[1])
for asset in proof.iterdir():assert base64.b64decode(packed[asset.name])==asset.read_bytes()
for html in [offline,(site/'index.html').read_text(),(site/'classics.html').read_text()]:
    for js in re.findall('<script>(.*?)</script>',html,flags=re.S):
        run(['node','--check','-'],input=js.encode(),check=True)
for team in [{1,4},{1,3}]:
    c=sum((i in team)!=((i%4+1) in team) for i in range(1,5))
    assert 2**c==(4 if 4 in team else 16)
for k in range(1,9):
    val=Q(32,k)+2*k
    assert val-16==Q(2*(k-4)**2,k)
    assert (val/64<=Q(1,4))==(k==4)
s=Q(1,20)
assert (1+s)**2+(Q(18,5)+s-2)**2==Q(153,40)<4
assert 1+Q(18,5)+5*s*s/32>4
run(['node','experiments/check-patterns.mjs'],check=True)
run(['node','experiments/check-journal.mjs'],check=True)
run(['node','experiments/check-invitations.mjs'],check=True)
assert all(x in offline for x in ('#voting','#chalk','Attach to private journal','voteProof(vs)'))
run(['node','tests/community.mjs'],cwd='workshop',check=True)
run(['node','tests/openlab.mjs'],cwd='workshop',check=True)
run(['node','tests/router.mjs'],cwd='workshop',check=True)
print('Source, resources and example checks passed.')
for suite in ['builder','tools']:
    run(['node','tests/'+suite+'.mjs'],cwd='workshop',check=True)
assert base64.b64encode((site/'algebra.js').read_bytes()).decode() in offline
