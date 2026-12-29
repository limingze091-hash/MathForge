"""Build a portable HTML file with six embedded research resources."""
from pathlib import Path
import json,base64,sys
site=Path(__file__).parent/'site'
def enc(p):return base64.b64encode(p.read_bytes()).decode('ascii')
def build():
    html=(site/'index.html').read_text()
    assets={p.name:enc(p) for p in sorted((site/'proof').iterdir()) if p.is_file()}
    load="""const packed=ASSETS
    const handles={}
    function embedded(n) {
      if (!handles[n]) {
        const type=n.endsWith('.pdf')?'application/pdf':n.endsWith('.zip')?'application/zip':'text/plain;charset=utf-8'
        const bytes=Uint8Array.from(atob(packed[n]),c=>c.charCodeAt(0))
        handles[n]=URL.createObjectURL(new Blob([bytes],{type}))
      }
      return handles[n]
    }
    window.mfPacked=embedded
    """.replace('ASSETS',json.dumps(assets,separators=(',',':')))
    js=(site/'journey.js').read_text().replace('const host=',load+'const host=',1)
    js=js.replace('href="proof/${name}"','href="${embedded(name)}"').replace("download?'download':","download?'download=\"'+name+'\"':")
    js=js.replace("'proof/CircleCore-Note.pdf'","embedded('CircleCore-Note.pdf')")
    js=js.replace('<a href="./classics.html">Early experiments</a>', '<a href="#catalog">All investigations</a>')
    assert 'href="proof/' not in js and '</script' not in js.lower()
    html=html.replace('<script src="./journey.js"></script>','<script>'+js+'</script>')
    lab=(site/'openlab.js').read_text()
    assert '</script' not in lab.lower()
    html=html.replace('<script src="./openlab.js"></script>','<script>'+lab+'</script>')
    html=html.replace('<link rel="stylesheet" href="./atlas.css">','<style>'+(site/'atlas.css').read_text()+'</style>')
    journal=(site/'journal.js').read_text()
    assert '</script' not in journal.lower()
    pdf='data:application/pdf;base64,'+enc(site/'My-Research-Journal.pdf')
    html=html.replace('<script src="./journal.js"></script>','<script>window.MFJournalPDF="'+pdf+'";'+journal+'</script>')
    archive=json.dumps((site/'classics.html').read_text()).replace('<',chr(92)+'u003c')
    html=html.replace('<script src="./atlas.js"></script>','<script>window.MFCAS="'+enc(site/'algebra.js')+'";window.MFContributeMovie="data:video/mp4;base64,'+enc(site/'guide.mp4')+'";window.MFFilm="data:video/mp4;base64,'+enc(site/'contribute.mp4')+'";window.MFArchive='+archive+';'+(site/'atlas.js').read_text()+'</script>')
    return html.replace('href="favicon.svg"','href="data:image/svg+xml;base64,'+enc(site/'favicon.svg')+'"')
if __name__=='__main__':
    dest=Path(sys.argv[1]) if len(sys.argv)>1 else Path('MathForge-Projects.html')
    dest.write_text(build(),encoding='utf-8')
    print(dest.name, dest.stat().st_size)
