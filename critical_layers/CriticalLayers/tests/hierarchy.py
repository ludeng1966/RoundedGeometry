"""Exhaustive check of the simultaneous code on complete chains of cuts."""
from itertools import combinations, product
from grid import Union, canonical


def all_tables():
    results = []
    first_wrong = None
    for n in range(1,6):
        ids = range(n)
        pairs = tuple(combinations(ids,2))
        parts = sorted({canonical(x) for x in product(ids,repeat=n)})
        masks = {p: sum(1<<k for k,(i,j) in enumerate(pairs) if p[i]==p[j]) for p in parts}
        lo = (0,)*n
        hi = tuple(ids)
        def finer(a,b):
            return masks[a] & masks[b] == masks[a]
        def chains(p):
            if p==hi:
                yield (p,)
                return
            for q in parts:
                if q!=p and finer(q,p):
                    for tail in chains(q):
                        yield (p,)+tail
        count = encodes = reads = best = 0
        for chain in chains(lo):
            count += 1
            jumps = tuple(zip(chain,chain[1:]))
            slots = [[m for m in parts if finer(a,m) and finer(m,b)] for b,a in jumps]
            reps = [[a.index(a[i]) for i in ids] for b,a in jumps]
            catalogue = set()
            for mid in product(*slots):
                encodes += 1
                u = Union(n)
                naive = Union(n) if first_wrong is None else None
                for rep,m in zip(reps,mid):
                    for i,j in pairs:
                        if m[i]==m[j]:
                            u.join(rep[i],rep[j])
                            if naive is not None:
                                naive.join(i,j)
                msg = canonical(u.root(i) for i in ids)
                assert msg not in catalogue
                catalogue.add(msg)
                for (weak,strong),rep,m in zip(jumps,reps,mid):
                    for i,j in pairs:
                        ans = weak[i]==weak[j] and msg[rep[i]]==msg[rep[j]]
                        assert ans == (m[i]==m[j]), (chain,mid,msg,i,j)
                        reads += 1
                        if naive is not None and first_wrong is None:
                            wrong = weak[i]==weak[j] and naive.root(rep[i])==naive.root(rep[j])
                            if wrong != ans:
                                first_wrong = dict(n=n,chain=chain,selected=mid,message=msg,
                                    weak=weak,strong=strong,pair=[i,j],expected=ans,
                                    naive=wrong,naive_message=canonical(naive.root(k) for k in ids))
            best = max(best,len(catalogue))
            assert len(catalogue) <= len(parts)
        assert best == len(parts)
        results.append(dict(n=n,complete_chains=count,matrices=encodes,
            off_diagonal_reads=reads,peak_messages=best,with_flags=best*2**n))
    assert first_wrong
    return dict(cases=results,incorrect_merging=first_wrong)
