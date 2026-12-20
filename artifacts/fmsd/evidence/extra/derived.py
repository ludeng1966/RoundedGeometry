"""Recompute supplement table rows and check the quantities quoted in the text."""
from record import here
import sys,json
from collections import Counter
target=here.parent.parent/'supplement'
def read(name):return json.loads((here/'records'/(name+'.json')).read_text(encoding='utf8'))
def fmt(x):return f'{x:,}' if isinstance(x,int) else x
def save(name,rows):
    s='% Generated from evidence/extra/records by derived.py\n'
    s+=''.join(' & '.join(map(fmt,row))+r' \\'+'\n' for row in rows)
    file=target/(name+'.tex')
    if '--write' in sys.argv:
        target.mkdir(exist_ok=True)
        file.write_text(s,encoding='utf8',newline='\n')
    assert file.read_text(encoding='utf8')==s,name
    print('PASS',name)

p=read('endpoints')
totals=list(map(sum,zip(*(d['counts'] for d in p))))
assert totals==[231100,54624,36944,67176] and sum(totals)==389844
assert len(p)==4 and all(len(d['events'])==65 for d in p)
assert sum(q['total'] for d in p for q in d['events'])==84836
save('endpoints',[[d['halfwidth'],*d['counts']] for d in p]+[['All',*totals]])
cases=read('inject')
assert all(x['exit']==int(x['group'] not in ('control','rename')) for x in cases)
assert Counter(c['result'] for c in cases)=={'ACCEPT':15,'REJECT quotient':270,'REJECT certificate':28}
names=[('control','Unmodified witnesses'),('rename','Permute two positive labels throughout one partition'),
       ('claim','Increment a count or flip a reachability bit'),('depth','Toggle zero versus positive proof depth'),
       ('drop','Erase one active label'),('endpoint','Exchange the paired inputs or move the test radius'),
       ('side','Exchange the two sides of a barrier leaf'),('rank','Replace a forbidden tuple of ranks at a leaf')]
save('inject',[[name]+[sum(c['group']==g and c['exit']==i for c in cases) for i in (0,1)] for g,name in names])
m=read('phase')
P={(h,p,b):v for h,p,b,v in read('predictions')}
assert all(P[h,p,b]==u==v and not int(w,16) for h,p,b,u,v,w in m['runs'])
assert len(P)==len(m['runs'])==1024 and sum(int(q,16).bit_count() for q in P.values())==2048
assert not any(int(q,16) for (h,p,b),q in P.items() if b)
def misses(h,p):return int(P[h,p,0],16).bit_count()
assert [misses(32,0),misses(32,16),misses(5,0)]==[0,32,4]
save('rates',[[label,misses(h,0),misses(h,16),sum(misses(h,p)>0 for p in range(64)),max(misses(h,p) for p in range(64))]
              for h,label in [(1,'1/8'),(2,'1/4'),(4,'1/2'),(5,'5/8'),(8,1),(16,2),(32,4),(64,8)]])
C=read('clipper')
def row(s,e,t):return next(d for d in C if (d['scroll'],d['explicit'],d['two_items'])==(s,e,t))
def interval(q):return (q['start'],q['end'])
for c in C:
    x=c['scroll']
    ref=row(x,1,0)
    wrong=bool(c['two_items'] and not c['explicit'] and x>=2**24)
    assert (c['height']==9)==wrong and c['height'] in (17,9)
    assert (interval(c)!=interval(ref))==wrong
assert sum(c['height']!=17 for c in C)==7
seq=[row(43529000,a,b) for a,b in [(0,0),(0,1),(1,1)]]
save('clipper',[[label,'Given' if q['explicit'] else 'Inferred',q['height'],q['start'],q['end']]
               for label,q in zip(('One item','Two items','Two items'),seq)])
cloud=read('tiles')
ts=cloud['tiles'][1:]
assert [s['fail'] for s in cloud['residues']]==[0,0,0,0,0,254]*2
rows=[]
for t,lab in zip(ts,['Iowa','Louisiana','Minnesota (river)','Minnesota (Goodhue)','Washington']):
    measured=[j['global_late_early'] for j in t['results']]
    assert all(a==b and c==0 for a,b,c in measured[:5])
    rows.append([lab,'cm' if t['D']==100 else 'mm',t['n'],*[v[0] for v in measured[:5]],measured[5][2]])
sums=list(map(sum,zip(*(s[2:] for s in rows))))
assert sum(sums[1:6])==311252 and sums[-1]==7605 and sums[0]==74500
assert sum(t['n'] for t in ts if t['D']==100)==65941
assert sum(sum(m['global_late_early'][0] for m in t['results'][:5]) for t in ts if t['D']==100)==275212
assert [(m['zero_area'],m['distinct']) for m in cloud['stl']]==[(9488,561),(0,10200)]
save('tiles',rows+[['All','',*sums]])
save('stl',[[s,t['distinct'],t['zero_area']] for s,t in
     zip(['After reading global coordinates','Before writing, on integer ticks'],cloud['stl'])])
assert all(int(P[h,p,0],16)==a for h,p,a in [(32,0,0),(32,16,0x5555555555555555),
           (5,0,sum(1<<i for i in (3,16,22,35)))])
assert all(misses(5,p)==4 for p in range(64))
assert all(misses(64,p) in (0,64) for p in range(64))
assert row(43529000,0,0)['delta']==16
