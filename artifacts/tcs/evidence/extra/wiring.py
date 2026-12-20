"""One-change controls on a fixed two-variable guard compiler."""
from pathlib import Path
import sys, json, os, collections
from concurrent.futures import ProcessPoolExecutor
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
import eight, perturbed
from geometry import scan

def one(task):
    q,mask=task
    _,rows=eight.normalize(q,eight.canonical(2,mask))
    expected=eight.truth(q,rows)
    assert expected == (bool(mask) if q=='EE' else (mask&3==3 or mask&12==12))
    out=dict(prefix=q,mask=mask,clauses=rows,truth=expected,measurements={})
    def measure(label,**kw):
        g=perturbed.build(q,rows,**kw)
        if not kw.get('fault') and kw.get('gap',34)==34:
            original=eight.build(q,rows,merge=kw.get('merge',False),translated=kw.get('translated',False))
            assert (g.output_words,g.probes,g.f)==(original.output_words,original.probes,original.f)
        tracks,n=scan(g)
        out['measurements'][label]=dict(raw=tracks[0],inside=tracks[1],boxes=n,words=len(g.words))
    measure('base')
    measure('filled',merge=True)
    for key in ('no_filter','even','link','bypass','swap'):
        if key=='swap' and q=='EE': continue
        measure(key,fault=key)
    for gap in (34,33,4,3,2,1,0,-1,-2):
        measure('gap'+str(gap),translated=True,gap=gap)
    for rail in ('raw','inside'):
        m=out['measurements']
        (c,r),(d,f),(u,t)=[m[a][rail] for a in ('base','filled','gap34')]
        assert expected==r==t and f and c-d==int(not expected) and u==c+d and u%2==int(not expected)
    return out

def main():
    tasks=[(q,m) for q in ('EE','EA') for m in range(16)]
    with ProcessPoolExecutor(max_workers=int(os.getenv('JOBS','4'))) as pool:
        records=list(pool.map(one,tasks))
    totals=collections.defaultdict(collections.Counter)
    nodes=0
    for d in records:
        m=d['measurements']
        for k,s in m.items():
            nodes+=s['boxes']
            b=totals[k]
            b['instances']+=1
            b['track_disagreement']+=s['raw']!=s['inside']
            for rail in ('raw','inside'):
                c,r=s[rail];c0=m['base'][rail][0];c1=m['filled'][rail][0]
                b[rail+'_wrong_truth']+=r!=(True if k=='filled' else d['truth'])
                b[rail+'_changed_count']+=c!=(c0+c1 if k.startswith('gap') else c1 if k=='filled' else c0)
                if k.startswith('gap'):
                    b[rail+'_wrong_parity']+=(c%2)!=int(not d['truth'])
    print('T2',sum(v['instances'] for v in totals.values()),'layouts',nodes,'boxes')
    for key,s in totals.items():
        print(key,*(s[k] for k in ('instances','raw_wrong_truth','raw_changed_count','raw_wrong_parity','track_disagreement')))
    return dict(boxes=nodes,totals=totals,records=records)

if __name__=='__main__':
    from record import finish
    finish('wiring',main())
