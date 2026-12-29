"""Recreate the table with ReportLab. Pass the Lean source directory to audit each entry."""
import sys
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

entries = [
    ("Short",949,236875434315206868493847451297767),
    ("Products",122,477330268414594981759181209),
    ("Relay A to J",123,37849767700034196428505857484),
    ("Layers",9,1349554332168239430321111318),
    ("Tiles",57,133337306334156336532003179),
    ("Nested",3,118953581133072176408220352),
]
rows=sum(v[1] for v in entries)
total=sum(v[2] for v in entries)
if (rows,total)!=(1263,236915363258394952753200977671309):
    raise ValueError("total")
if len(sys.argv)>1:
    base=Path(sys.argv[1])
    refs=iter((int(a),int(b)) for a,b in (r.split() for r in (base/'review/references.txt').read_text().splitlines()))
    for name,count,expected in entries:
        files=['Relay'+t for t in 'ABCDEFGHIJ'] if name.startswith('Relay') else [name]
        prices=[]
        for tag in files:
            data=(base/'direct'/('Direct'+tag+'.lean')).read_text()
            prices.extend(map(int,data.split('def prices : List ℕ := [')[1].split(']')[0].split(',')))
        gain=0
        for c in prices:
            w,r=next(refs)
            gain+=w*(10**40//r+1-c)
        if (len(prices),gain)!=(count,expected):
            raise ValueError(name)
    if next(refs,None) is not None:
        raise ValueError("unused input")
    print("PASS all six groups match the receipt and 1263 prices")
p=canvas.Canvas('totals.pdf',pagesize=(452,144),invariant=1)
p.setTitle("Weighted reduction by certificate group")
p.setAuthor("Cody Mitchell")
pine=HexColor("#115648")
ink=HexColor("#162F2C")
p.setFillColor(HexColor("#EEF5F1"))
p.rect(0,0,452,22,fill=1,stroke=0)
p.setFillColor(pine)
p.setFont("Helvetica-Bold",9)
p.drawString(8,132,"CERTIFICATE GROUP")
p.drawRightString(159,132,"ROWS")
p.drawRightString(444,132,"WEIGHTED REDUCTION IN DEBIT")
p.setLineWidth(.45)
p.setStrokeColor(pine)
p.line(0,126,452,126)
p.line(0,22,452,22)
for i,(name,count,value) in enumerate(entries+[("Total",rows,total)]):
    y=113-i*17-(4 if i==6 else 0)
    p.setFillColor(ink if i<6 else pine)
    p.setFont("Helvetica" if i<6 else "Helvetica-Bold",10.7)
    p.drawString(8,y,name)
    p.drawRightString(159,y,f"{count:,}")
    p.setFont("Courier" if i<6 else "Courier-Bold",10.5)
    p.drawRightString(444,y,str(value))
p.showPage()
p.save()
