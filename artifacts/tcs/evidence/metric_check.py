"""Small exact checks for the single-query reduction of Theorem 4.3."""
from functools import lru_cache
from itertools import product
import sys

def graph(r, clauses):
    adj = []
    def join(i,j):
        adj[i] |= 1<<j
        adj[j] |= 1<<i
    def group(m):
        base = len(adj)
        adj.extend([0]*m)
        for i in range(base,base+m):
            for j in range(base,i):
                join(i,j)
        return base
    for _ in range(r):
        group(2)
    def true_value(lit):
        return (abs(lit)-1)*2+int(lit>0)
    for row in clauses:
        base = group(len(row))
        for j,lit in enumerate(row):
            join(base+j,true_value(lit)^1)
            for prev in row[:j]:
                join(base+j,true_value(prev))
    return adj

def expand(adj):
    m = len(adj)+1
    out = []
    for mask in adj:
        neighbors = sum(((1<<m)-1)<<(j*m) for j in range(len(adj)) if mask>>j&1)
        out.extend([neighbors]*m)
    return out

def count(adj):
    # Deletion recurrence on actual vertices of the expanded graph.
    @lru_cache(None)
    def recur(mask):
        if not mask:
            return 1
        j = mask.bit_length()-1
        rem = mask^(1<<j)
        return recur(rem)+recur(rem & ~adj[j])
    result = recur((1<<len(adj))-1)
    recur.cache_clear()
    return result

def check():
    tested = 0
    for r in (1,2):
        lits = tuple(t for i in range(1,r+1) for t in (i,-i))
        rows = [x for n in (1,2,3) for x in product(lits,repeat=n)]
        for m in (1,2):
            for clauses in product(rows,repeat=m):
                k = r+m
                sat = sum(all(any(bits[abs(t)-1]==(t>0) for t in row) for row in clauses)
                          for bits in product((False,True),repeat=r))
                adj = graph(r,clauses)
                v = len(adj)
                base = (1<<(v+1))-1
                digits = [0]*(v+1)
                for mask in range(1<<v):
                    if all(not (a & mask) for j,a in enumerate(adj) if mask>>j&1):
                        digits[mask.bit_count()] += 1
                assert digits[k]==sat and sum(digits[k+1:])==0 and max(digits)<base
                total = count(expand(adj))
                assert total==sum(c*base**i for i,c in enumerate(digits))
                assert (total//(base**k))%base==sat
                tested += 1
    print('PASS first-true graph, independent-set expansion and metric digit:',tested,'CNFs')

if __name__=='__main__':
    if not __debug__:
        sys.exit('Use Python without -O.')
    check()
