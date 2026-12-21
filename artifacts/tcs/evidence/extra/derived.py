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

D=read('flood')
labels=['All units','All signed subsets','Full triples','Opening pair']
rows=[]
for r,label in enumerate(labels,1):
    cases=[c for c in D if c['r']==r]
    tests=[v for c in cases for v in c['tests']]
    for c in cases:
        for j,v in enumerate(c['tests']):
            assert v['flood']==v['sweep']
            assert all(n==c['expected'][j] and (j!=2 or t==bool(c['K'])) for n,t in v['flood'])
    rows.append([r,label,len(cases),sum(c['K']==0 for c in cases),len(tests),
                sum(t['boxes'] for t in tests),sum(t['bricks'] for t in tests)])
sums=list(map(sum,zip(*(r[2:] for r in rows))))
assert sums==[134,6,536,67880,302304]
save('flood',rows+[['','Total',*sums]])
A=read('wiring')
assert sum(a['instances'] for a in A['totals'].values())==496 and A['boxes']==35562464
Q=A['records']
assert len(Q)==32 and sum(t['truth'] for t in Q)==22
assert all(t['raw']==t['inside'] for d in Q for t in d['measurements'].values())
rows=[]
for code,label in [('base','Unmodified'),('no_filter','Remove odd-child filter'),
                   ('even','Move stations to even ranks'),('bypass','Remove fourth-row deletion'),
                   ('link','Remove inter-clause links'),('swap','Swap universal selectors')]:
    data=[(d['truth'],d['measurements'][code]['raw'],d['measurements']['base']['raw']) for d in Q if code in d['measurements']]
    rows.append([label,len(data),sum(a[1] and not b for b,a,_ in data),sum(b and not a[1] for b,a,_ in data),
                sum(a[0]!=ref[0] for _,a,ref in data)])
save('wires',rows)
def obs(p,mask,tag):
    return next(d['measurements'][tag]['raw'] for d in Q if d['prefix']==p and d['mask']==mask)
examples=[]
for name,k in zip(('Unmodified','Remove odd-child filter','Move stations to even ranks','Remove fourth-row deletion','Remove inter-clause links','Swap universal selectors'),
                  ('base','no_filter','even','bypass','link','swap')):
    def entry(a):
        c,t=obs('EA',a,k)
        return [c,'Connected' if t else 'Apart']
    examples.append([name,*entry(6),*entry(12)])
save('matched',examples)
rows=[]
for gap in (34,33,4,3,2,1,0,-1,-2):
    k='gap'+str(gap)
    t=A['totals'][k]
    assert (t['raw_changed_count'],t['raw_wrong_truth'],t['raw_wrong_parity'])==((0,0,0) if gap>=2 else (32,5,27))
    for a in (0,6):
        count,reach=obs('EA',a,k)
        assert [count,reach]==({0:[623,False],6:[595,False]} if gap>=2 else {0:[468,False],6:[451,True]})[a]
    rows.append([f'\x24{gap}\x24',t['raw_changed_count'],t['raw_wrong_truth'],t['raw_wrong_parity'],
                 obs('EA',0,k)[0],obs('EA',6,k)[0]])
assert all(r[1:]==rows[0][1:] for r in rows[:5]) and all(r[1:]==rows[5][1:] for r in rows[5:])
save('gaps',[[r'$34,33,4,3,2$',*rows[0][1:]],[r'$1,0,-1,-2$',*rows[5][1:]]])
# The two failures are disjoint here, not just complementary totals.
for g in ('gap1','gap0','gap-1','gap-2'):
    for d in Q:
        cnt,probe=d['measurements'][g]['raw']
        bad_probe=(probe!=d['truth'])
        bad_parity=(cnt%2==d['truth'])
        assert bad_probe!=bad_parity
        assert bad_probe==(d['prefix']=='EA' and d['mask'] in (2,6,8,9,10))
assert obs('EA',6,'filled')==[297,True] and obs('EA',0,'filled')==[311,True]
assert obs('EA',6,'base')==[298,False] and obs('EA',0,'base')==[312,False]
print('PASS individual failure modes')
