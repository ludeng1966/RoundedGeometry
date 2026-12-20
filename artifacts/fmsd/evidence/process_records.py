"""Recompute the v1/v2 timing comparison. Check 2.3 outputs separately."""
from pathlib import Path
from statistics import median
from hashlib import sha256
from math import isclose
import json
import sys

here=Path(__file__).resolve().parent
data=here/'checks/benchmark.json'
tests=here.parents[2]
labels={'reference':'Shared endpoint solver','specialized':'Specialized endpoint solver',
        'certificates':'Margin certificates','words':'Word generation','rounding':'Rounding comparisons'}

def signature(row):
    return row['transcript'], [{k:v for k,v in c.items() if k!='seconds'} for c in row['calls']]

def main():
    assert __debug__
    assert sha256(data.read_bytes()).hexdigest()=='ba29838823a33c45931f7163423dcbb1f1ec88f4b93321d0c024153c7b70f9e1'
    a=json.loads(data.read_text(encoding='utf8'))
    assert a['passed'] and a['repetitions']==3 and len(a['rows'])==30
    left,right=a['sources']['before'],a['sources']['after']
    assert left['test_sha256']==right['test_sha256']
    assert right['revision'].startswith('624eea99d7c8')
    for path,digest in left['test_sha256'].items():
        assert sha256((tests/path).read_bytes()).hexdigest()==digest
    count=0
    table=[]
    for name,title in labels.items():
        rows=[r for r in a['rows'] if r['suite']==name]
        assert [(r['run'],r['variant']) for r in rows]==[
            (1,'before'),(1,'after'),(2,'after'),(2,'before'),(3,'before'),(3,'after')]
        transcript=(here/'checks'/'transcripts'/(name+'.log')).read_text(encoding='utf8').strip()
        for r in rows:
            assert signature(r)==signature(rows[0]) and r['transcript']==transcript
            assert isclose(sum(c['seconds'] for c in r['calls']),r['seconds'])
            count+=len(r['calls'])
        x,y=(median(r['seconds'] for r in rows if r['variant']==v) for v in ('before','after'))
        summary=a['summary'][name]
        assert x==summary['before']['seconds'] and y==summary['after']['seconds']
        assert isclose(x/y,summary['speedup'])
        line=f'{title} & {len(rows[0]["calls"])} & {x:.3f} & {y:.3f} & $' + f'{x/y:.2f}' + r'\times$ \\'
        print(line)
        if name in ('reference','specialized','certificates'):
            table.append(line)
        if name=='words':
            assert (f'{x:.3f}',f'{y:.3f}',f'{x/y:.2f}')==('0.397','0.179','2.21')
    assert count==246
    if (here/'stability.py').exists():
        path=here.parent/'supplement/process.tex'
        table='\n'.join(table)+'\n'
        if '--write' in sys.argv:
            path.write_text(table,encoding='utf8',newline='\n')
        assert table==path.read_text(encoding='utf8')
    print('PASS 246 archived calls, 5 paired suites, identical test files and matching 2.3 transcripts')

if __name__=='__main__':
    main()
