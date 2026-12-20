"""Real Dear ImGui runs. All predictions are constructed before compiling the driver."""
from record import here,finish
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import csv, os, math
gui=here.parent/'gui/imgui-1.91.9b'
def mask(v):
    return '%016x'%sum(int(b)<<i for i,b in enumerate(v))
def predict(p,h):
    return [((p+h*t)%64 in (15,16,46,47)) for t in range(64)]
design={(h,p,m):predict(p,h) if not m else [False]*64
        for h in (1,2,4,5,8,16,32,64) for p in range(64) for m in (0,4096)}
finish('predictions',[[*k,mask(v)] for k,v in design.items()])
summary={}
records=[]
with TemporaryDirectory() as temp:
    w=Path(temp)
    exe=w/('trace.exe' if os.name=='nt' else 'trace')
    run([os.environ.get('CXX','c++'),'-O2','-std=c++17','-ffp-contract=off','-fno-fast-math',
         '-I'+str(gui),str(here/'phase.cpp'),str(here/'clipper.cpp')]+[str(gui/('imgui'+s+'.cpp'))
         for s in ('','_draw','_widgets','_tables')]+['-o',str(exe)],check=True,cwd=w)
    run([str(exe)],check=True,cwd=w)
    with (w/'clipper.csv').open() as src:
        clips=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(src)]
    assert len(clips)==40
    finish('clipper',clips)
    for (h,p,m),pred in design.items():
        f=w/f'{h}_{p}_{m}.csv'
        with f.open() as src:
            data=list(csv.DictReader(src))
        assert len(data)==64
        for t,row in enumerate(data):
            s=43529000+(p+h*t)/8
            assert int(row['t'])==t and float(row['scroll_input'])==s and float(row['item_input'])==s+128.25
            assert float(row['page'])==(math.floor(s/m)*m if m else 0)
            assert float(row['mouse'])==129
        miss=[int(r['hover'])==0 for r in data]
        alarm=[int(r['detach'])==1 for r in data]
        wrong_y=[float(r['y']) != (128.25 if m else (132 if pred[i] else 128)) for i,r in enumerate(data)]
        records.append([h,p,m,mask(miss),mask(alarm),mask(wrong_y)])
        s=summary.setdefault(str(m),dict(frames=0,miss=0,alarm=0,diff_miss=0,diff_alarm=0,diff_y=0))
        s['frames']+=64
        s['miss']+=sum(miss)
        s['alarm']+=sum(alarm)
        s['diff_miss']+=sum(x!=y for x,y in zip(miss,pred))
        s['diff_alarm']+=sum(x!=y for x,y in zip(alarm,pred))
        s['diff_y']+=sum(wrong_y)
print(summary)
for h,p,m,a,b,c in records:
    if p in [0,16] and m==0:
        print(h,p,int(a,16).bit_count(),int(b,16).bit_count(),int(c,16).bit_count())
finish('phase',dict(summary=summary,columns='stride_eighths phase_eighths page miss_bits alarm_bits y_error_bits',runs=records))
