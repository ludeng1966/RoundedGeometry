"""Read back C1-C4 from the recorded programs and grids; no imports from the solver."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from math import comb
from functools import lru_cache
import json,sys

if not __debug__: sys.exit('Run without Python optimization.')
root=Path(__file__).resolve().parent.parent
release=root.parents[1]/'critical_layers'/'CriticalLayers'
records=release/'records'
data=records/'tests'
def read(p): return p.read_text(encoding='utf-8-sig')
def load(name): return json.loads(read(data/(name+'.json')))
def emit(name,rows):
    text='\n'.join(rows)+'\n'
    dest=root/'supplement'/(name+'.tex')
    if '--refresh' in sys.argv:
        dest.write_text(text,encoding='utf8',newline='\n')
    assert text==read(dest),dest
def row(*cells): return ' & '.join(map(str,cells))+r'\\'
def joins(g):
    a,b=g['queries']
    return a is not None and a==b

def marked(g):
    # Attach two leaves or isolate them, then join via a fresh vertex.
    n=g['components']
    roots=list(range(n+3))
    def find(i):
        while roots[i]!=i: i=roots[i]
        return i
    def merge(i,j): roots[find(i)]=find(j)
    for i,c in enumerate(g['queries']):
        if c is not None:
            assert 0<=c<n
            merge(c,n+i)
    before=len(set(find(i) for i in range(n+2)))
    merge(n,n+2)
    merge(n+2,n+1)
    after=len(set(find(i) for i in range(n+3)))
    assert before-after==1-int(joins(g))
    return before,after

def physical():
    groups={}
    words=gates=0
    for line in read(records/'fixtures.tsv').splitlines():
        kind,*fields=line.split('\t')
        if kind=='C': continue
        if kind=='P':
            name=fields[0]
            assert name not in groups
            groups[name]={'input':fields[1:],'Q':[],'F':[],'W':[]}
        else:
            groups[name][kind].append(fields)
            if kind=='W':
                words+=1
                gates+=len(fields)
    assert (len(groups),words,gates)==(48,900,6146)
    assert all(len(v['W'])==int(v['input'][1]) for v in groups.values())
    return groups

def flags(fixture):
    # Read the two switches directly from signed rank endpoints, not the file name.
    assert fixture['input'][:2]==['8','36']
    assert fixture['F']==[['24,-126,127']*8]
    assert fixture['Q']==[[','.join(map(str,[-67108896]+[50331648+16*(k==i) for k in range(6)]+[33554435]))] for i in (0,4)]
    roofs,edges={},{}
    for word in fixture['W']:
        gates=[list(map(int,g.split(','))) for g in word]
        assert len(gates)==7 and all(g[:2]==[0,i+1] and g[4:]==[24,-126,127] for i,g in enumerate(gates))
        xs=[tuple(g[2:4]) for g in gates[:-1]]
        high,free,low=(-1266679818,-1266679808),(-1266679832,-1266679808),(-1266679832,-1266679822)
        assert xs.count(high)==1 and xs.count(free)<=1 and xs.count(low)+xs.count(free)==5
        i=xs.index(high)
        a,b=gates[-1][2:4]
        if free in xs:
            assert b==-1275068424 and a in (-1275068425,-1275068424)
            edges[i,xs.index(free)]=a==-1275068425
        else:
            assert a==-1275068426 and b in (-1275068423,-1275068420)
            roofs[i]=b==-1275068420
    assert len(roofs)==6 and len(edges)==30 and all(e==edges[j,i] for (i,j),e in edges.items())
    return roofs,edges

def valid(T):
    I=range(len(T))
    return all(T[i][j][0]>=0 and T[i][j]==T[j][i] and T[i][k]>=min(T[i][j],T[j][k])
               for i,j,k in product(I,repeat=3))

def swaps():
    examples=physical()
    radii=list(map(Q,load('summary')['radii']))
    tracks=['strict','closed','limit']
    runs=list(map(json.loads,read(data/'grid.jsonl').splitlines()))
    grid={(r['name'],Q(r['r']),r['track']):r for r in runs}
    assert set(grid)==set(product(examples,radii,tracks)) and len(runs)==len(grid)==1872
    adaptive={row['name']:row for row in load('adaptive')['roof']}
    reports=[]
    rows=[]
    off=Q(5,2)
    def lookup(t,r,q): return grid['roof-'+str(t),r,q]
    def counts(r):
        return ((1,1,1) if r<off else (6,2,1) if r==off else
                (6,6,6) if r<3 else (0,6,6) if r==3 else (0,0,0))
    for t in range(8):
        name='roof-'+str(t)
        case=examples[name]
        assert case['input']==examples['roof-0']['input']
        roofs,edges=flags(case)
        for r in radii:
            assert tuple(lookup(t,r,q)['components'] for q in tracks)==counts(r)
            for q in tracks:
                g=lookup(t,r,q)
                marked(g)
                expected=[r<3 or (r==3 and (q=='limit' or (q=='closed' and roofs[i]))) for i in (0,4)]
                assert [k is not None for k in g['queries']]==expected
                joint=r<off or (r==off and (q=='limit' or q=='closed' and edges[0,4]))
                assert joins(g)==joint
        gate=lookup(t,off,'closed')
        L=gate['labels']
        assert sorted(Counter(L).values())==[2,4]
        assert all(edges[i,j]==(L[i]==L[j]) for i,j in edges)
        j=int(joins(gate))
        a,b=[int(k is not None) for k in lookup(t,3,'closed')['queries']]
        assert a+2*b+4*j==t
        assert valid((((3,a),(off,j)),((off,j),(3,b))))
        reports.append((a,b,j))
        m=adaptive[name]
        assert (m['active_0'],m['active_1'],m['joined'])==(bool(a),bool(b),bool(j))
        assert (m['universal'],m['local'])==(4*(1-j)+2*b+a,7-a-2*j-4*b)
        n0,m0=marked(gate)
        rows.append(row(r'\texttt{'+name+'}',a,b,j,r'$%d\to %d$'%(n0,m0),m['universal'],m['local']))
    emit('layer-roofs',rows)
    for t in (3,7):
        assert [marked(lookup(t,off,q)) for q in tracks]==[(6,5),(2,1 if t==3 else 2),(1,1)]
    differences=[]
    for r,q in product(radii,tracks):
        x,y=lookup(3,r,q),lookup(7,r,q)
        assert x['components']==y['components']
        assert [s is None for s in x['queries']]==[s is None for s in y['queries']]
        if joins(x)!=joins(y): differences.append((r,q))
    assert differences==[(off,'closed')]
    assert len(set(reports))==8
    diff=Counter()
    tiles=[]
    for i,x in enumerate(reports):
        for k,y in enumerate(reports):
            diag=x[:2]!=y[:2]
            pair=x[2]!=y[2]
            code=('=','P','D','B')[2*diag+pair]
            diff[code]+=1
            tiles.append('\\swapcell{%d}{%d}{%s}'%(i,k,code))
    assert diff=={'=':8,'P':8,'D':24,'B':24}
    emit('layer-swaps',tiles)
    good=diff['=']
    emit('layer-totals',[row(title,good,wrong,len(tiles)-good-wrong) for title,wrong in (
        ('Heights alone',len(tiles)-good),
        ('Heights and both self-queries',diff['P']),
        ('Heights and the pair query',diff['D']),
        ('Heights and all three bits',0))])
    print('PASS 48 programs, 900 modes, 6146 guards, 1872 rows. roof-3/7 differ on 1/39 rows.')
    print('PASS 64 ordered comparisons:',dict(diff))

def profile():
    H=[list(map(int,line.split(','))) for line in read(release/'examples/heights.csv').splitlines()]
    assert len(H)==5
    I=range(5)
    loc=set()
    for i,j in product(I,repeat=2):
        r=H[i][j]
        u=min(k for k in I if k==i or H[i][k]>=r)
        U=[k for k in I if k==u or H[u][k]>=r]
        L=tuple(k for k in U if H[k][k]>=r and not any(H[k][l]>r for l in range(k)))
        O=tuple(k for k in L if H[k][k]==r)
        loc.add((r,u,L,O))
    B=(1,1,2,5,15,52)
    f=g=1
    rows=[]
    def tex(t): return '$'+','.join(map(str,t))+'$'
    for r,u,L,O in sorted(loc):
        k,d=len(L),len(O)
        x,y=B[k],sum(comb(d,j)*B[k-j] for j in range(d+1))
        f*=x
        g*=y
        rows.append(row(r,u,tex(L),tex(O),x,y))
    emit('layer-choices',rows)
    # Independent enumeration of every symmetric endpoint mask; indices may repeat.
    base=list(combinations_with_replacement(I,2))
    full=0
    off=set()
    for bits in product((0,1),repeat=len(base)):
        T=[[None]*5 for _ in I]
        for (i,j),bit in zip(base,bits): T[i][j]=T[j][i]=(H[i][j],bit)
        if valid(T):
            full+=1
            off.add(tuple(bit for (i,j),bit in zip(base,bits) if i!=j))
    assert (len(off),full)==(f,g)==(20,180)
    print('PASS five pins: 32768 masks,',full,'full,',len(off),'distinct-pair reports')
    T=[[(int(c[:-1]),c[-1]=='+') for c in l.split(',')] for l in read(release/'examples/nested.csv').splitlines()]
    assert valid(T)
    I=range(3)
    def rep(i,r,strict):
        return min(k for k in I if k==i or T[i][k][0]>r or (not strict and T[i][k][0]==r))
    E=set()
    for i,j in product(I,repeat=2):
        h,b=T[i][j]
        a,c=sorted((rep(i,h,True),rep(j,h,True)))
        if b and a<c: E.add((a,c))
    assert E=={(0,2)}
    Z=[0,1,0]
    assert Z==load('hierarchy')['incorrect_merging']['message']
    for i,j in product(I,repeat=2):
        if i==j: continue
        h,b=T[i][j]
        for r in map(Q,('0','1/2','1','3/2','2','5/2','3','4')):
            ok=rep(i,r,False)==rep(j,r,False) and Z[rep(i,r,True)]==Z[rep(j,r,True)]
            assert ok==(r<h or (r==h and b))
    assert rep(0,2,False)==rep(1,2,False) and not T[0][1][1]
    print('PASS three-pin representative test; raw union would connect 0 and 1 at 2.')

def flow():
    # Units of one quarter. S = [0,32]^2 minus the open north-east corner x,y>16.
    # S' omits (16,16) as well.  Use the common field but test S and S' separately.
    def norm(x,y): return max(abs(x[0]-y[0]),abs(x[1]-y[1]))
    @lru_cache(None)
    def clearance(p):
        x,y=p
        return max(0,min(x,y,32-x,32-y,max(16-x,16-y)))
    def fits(p,r,hole):
        x,y=p
        return (min(x,y)>=r and max(x,y)<=32-r and min(x,y)+r<=16
                and (not hole or norm(p,(16,16))>r))
    def distcore(p):
        # Min of the distances to [8,24] x {8} and {8} x [8,24].
        x,y=p
        return min(max(8-x,x-24,abs(y-8)),max(8-y,y-24,abs(x-8)))
    @lru_cache(None)
    def point(x,s,t):
        a=[w+sign*s for w in (0,16,32) for sign in (-1,1)]
        b=[w+sign*t for w in (0,16,32) for sign in (-1,1)]
        for i in range(5):
            if a[i]<=x<=a[i+1]:
                return b[i]+Q(x-a[i],a[i+1]-a[i])*(b[i+1]-b[i])
        raise ValueError(x)
    @lru_cache(None)
    def R(p,t):
        s=clearance(p)
        if s>=t: return p
        assert 0<s<t<=8
        return tuple(point(z,s,t) for z in p)
    coords=list(product(range(33),repeat=2))
    V=range(9)
    count=0
    sums=[[0]*4 for _ in V]
    for p in coords:
        c=clearance(p)
        for t in V:
            weak=c>=t and t>0
            strict=c>t
            base=fits(p,t,False)
            cut=fits(p,t,True)
            assert not t or (weak==base==(distcore(p)<=8-t))
            assert strict==(distcore(p)<8-t)
            assert int(strict)<=int(cut)<=int(base)
            for k,v in enumerate((strict,cut,base,weak)): sums[t][k]+=int(v)
        if not c: continue
        assert norm(R(p,8),p)==distcore(p)
        for u,v in combinations_with_replacement(V,2):
            y,z=R(p,u),R(p,v)
            assert clearance(y)==max(c,u) and clearance(z)==max(c,v)
            assert R(y,v)==R(z,u)==z
            assert norm(y,z)==max(c,v)-max(c,u)
            count+=1
        for t in V:
            if fits(p,t,True) and t<8:
                assert all(fits(R(p,v),t,True) for v in V)
    assert count==31725 and sums[8]==[0,0,33,33] and sums[0][0]==705
    emit('layer-flow',[row('$'+str(Q(t,4))+'$',a,b,c,d if t else '---') for t,(a,b,c,d) in enumerate(sums)])
    print('PASS L-grid 1089 points, 9 targets, 705 starts and',count,'motion comparisons')

if __name__=='__main__':
    swaps()
    profile()
    flow()
