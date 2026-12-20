"""Read the threshold answer from the normalized union count.
This consumes the zero-radius scan. The shift and transfer to positive
radii are analytic, by Theorem 7.2 and Corollary 7.3.
"""
from pathlib import Path
import sys
from collections import Counter
from fractions import Fraction
import json
from eight import normalize, truth, build

def main():
    assert __debug__
    src=Path(__file__).resolve().parent/'eight_row.json'
    data=json.loads(src.read_text(encoding='utf-8'))
    rows=Counter()
    for i,(prefix,clauses,q_stored,b,scan) in enumerate(data):
        q,cs=normalize(prefix,clauses)
        assert q_stored==q and truth(q,cs)==b
        f=build(q,cs).f
        shift=f+1
        s=Fraction(2**shift,2**(f+1))
        assert s==1 and 2*Fraction(1,4)<s
        (old,path,_),(new,filled,_),(total,_,_)=scan
        prediction=(s,True) if total%2==0 else None
        assert total==old+new and old-new==total%2
        assert filled and (prediction is not None)==path==b
        rows[len(q),int(total%2)] += 1
        if i in (72,73):
            assert (prefix,shift,old,new,total)=={72:('EA',35,298,297,595),73:('AE',39,2372,2372,4744)}[i]
            print(prefix,shift,old,new,total,prediction)
    assert sum(rows.values())==75 and sum(v for (_,odd),v in rows.items() if odd)==38
    print('Depth, even, odd')
    table = ''
    for d in sorted({n for n,_ in rows}):
        print(d,rows[d,0],rows[d,1])
        table += f'{d} & {rows[d,0]} & {rows[d,1]} & {rows[d,0]+rows[d,1]}' + r' \\' + '\n'
    path = src.parent.parent / 'supplement/parity.tex'
    if '--write' in sys.argv:
        path.write_text(table,encoding='utf-8',newline='\n')
    assert table==path.read_text(encoding='utf-8')
    print('PASS 75 parity predictions versus Boolean truth and the independently scanned root pair')

if __name__=='__main__':
    main()
