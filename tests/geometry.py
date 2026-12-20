"""Rank inversion and the two contact tests on the negative targets used here.
Adapted from verify_3d_qbf.py. All operands are integer ticks of 2**(-f).
No Boolean truth data, intended connections or component counts enter scan().
"""
from array import array
from functools import lru_cache
from itertools import product
def check(ok, msg):
    if not ok:
        raise AssertionError(msg)

class Geometry:
    def __init__(self, f, start, N, width):
        self.f=f
        self.L=L=1<<f
        self.emax=max(6,width.bit_length()+2)
        self.start=start
        self.probe_slice=2
        self.N=N
        self.box=[(-2*width*L,-6*L),(-19*L//4,-17*L//4)]
        self.words=[]
        self.wallcache={}
        self.output_words=[]
        self.xs=set()
        self.zs=set()
        self.lim=[(self.rk(a),self.rk(b)) for a,b in self.box]
        self.probes=[]
    def strip(self, left, right, row, deleted=(), shift=0):
        z=-7*self.L//2+4*(row+shift)+2
        for d in sorted(set(deleted)):
            check(left<=d<right,("deletion",left,d,right))
            if left<=self.prev(d):
                self.add(left,self.prev(d),z,z)
            left=self.next(d)
        if left<=right:
            self.add(left,right,z,z)
    def rk(self,x):
        i=abs(x).bit_length()-1-self.f
        check(i>=0 and i<=self.emax and abs(x)%(1<<i)==0,('grid',x,i))
        return (1 if x>0 else -1)*(i*self.L+(abs(x)>>i))

    def prev(self,x):
        # All used guards are negative. Magnitude increases to the left.
        return x-(1<<((-x).bit_length()-1-self.f))

    def next(self,x):
        return x+(1<<((-x-1).bit_length()-1-self.f))

    def wall(self,x,lower):
        # Turn a rounded closed threshold into an inclusive INTEGER bound
        # on the exact sum, with midpoint ownership fixed by rank parity.
        if (x,lower) not in self.wallcache:
            s=x+(self.prev(x) if lower else self.next(x))
            check(x<0 and s%2==0,('midpoint',x))
            self.wallcache[x,lower]=s//2+ (self.rk(x)&1)*(1 if lower else -1)
        return self.wallcache[x,lower]

    def add(self,a,b,c,d,label=None):
        check(a<=b and c<=d,(a,b,c,d))
        self.output_words.append((a,b,c,d))
        x=(self.wall(a,True),self.wall(b,False))
        z=(self.wall(c,True),self.wall(d,False))
        self.xs.add(x); self.zs.add(z)
        self.words.append((x,z,label))

    def inverse(self,seg,limits,y):
        # a <= x+y <= b. For negative operands take magnitude floor
        # at the left endpoint, magnitude ceil at the right endpoint.
        a,b=seg
        u=y-a
        v=y-b
        p=u.bit_length()-1-self.f
        q=v.bit_length()-1-self.f
        left=max(limits[0],-p*self.L-(u>>p))
        right=min(limits[1],-q*self.L-((v+(1<<q)-1)>>q))
        return (left,right) if left<=right else None

    def slices(self,k):
        y=self.L+self.start+k
        zt={seg:self.inverse(seg,self.lim[1],y) for seg in self.zs}
        xt={}
        for x,z,tag in self.words:
            zr=zt[z]
            if not zr:
                continue
            if x not in xt:
                xt[x]=self.inverse(x,self.lim[0],y)
            if xt[x]:
                yield (*xt[x],*zr,tag)


class DSU:
    def __init__(self):
        self.p=array('i')
        self.count=0

    def take(self):
        self.p.append(-1)
        self.count+=1

    def root(self,a):
        p=self.p
        while p[a]>=0:
            if p[p[a]]>=0:
                p[a]=p[p[a]]
            a=p[a]
        return a

    def join(self,i,j):
        p=self.p
        i=self.root(i); j=self.root(j)
        if i!=j:
            if p[i]>p[j]:
                i,j=j,i
            p[i]+=p[j]; p[j]=i
            self.count-=1


def scan(g):
    """Compare the raw, directed-closure contacts to facet adjacency.
    Slices include clipped endpoint ranks. Every rank has positive width.
    """
    raw=DSU()
    inside=DSU()
    A=B=None
    last=[]
    nodes=0
    for k in range(g.N):
        now=[]
        for a,b,c,d,t in g.slices(k):
            i=nodes
            raw.take(); inside.take()
            nodes+=1
            if k==g.probe_slice:
                for j,(x,z) in enumerate(g.probes):
                    if a<=x<=b and c<=z<=d:
                        if j==0:
                            A=i
                        else:
                            B=i
            for cross,front in ((False,now),(True,last)):
                for l,r,u,v,j in front:
                    if l>b+1 or a>r+1 or c>v+1 or u>d+1:
                        continue
                    # Owner = side containing the even endpoint rank.
                    # +1 denotes current vertex i, -1 denotes other vertex j.
                    owner=(1 if k%2==0 else -1) if cross else 0
                    gaps=int(cross)
                    if l>b or a>r:
                        ox=1 if (b if l>b else a)%2==0 else -1
                        if owner and owner!=ox:
                            continue
                        owner=ox; gaps+=1
                    if c>v or u>d:
                        oz=1 if (c if c>v else d)%2==0 else -1
                        if owner and owner!=oz:
                            continue
                        gaps+=1
                    raw.join(i,j)
                    if gaps<=1:
                        inside.join(i,j)
            now.append((a,b,c,d,i))
        last=now
    check(A is not None and B is not None,'missing probe')
    return [(ds.count,ds.root(A)==ds.root(B)) for ds in (raw,inside)], nodes
