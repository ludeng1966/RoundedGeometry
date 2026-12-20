"""Recover each radius spectrum from component counts before and after a join.
All inputs are the component partitions of the endpoint experiment. This checks
the readout layer only. Rebuild the underlying geometry with --experiments.
"""
from collections import Counter
from itertools import combinations_with_replacement
import sys
from pathlib import Path
import json

root = Path(__file__).resolve().parent

def two_counts(record, i, j):
    # Each existing component is contracted to one vertex. Two fresh leaves
    # attach to present pins. Absent pins retain isolated marked vertices.
    c = record['components']
    x, y = record['pins'][i], record['pins'][j]
    n = c + int(not x) + int(not y)
    # After joining, contract both marks and all incident components.
    m = c + 1 - len({x,y} - {0})
    return n,m

def read(record, i, j):
    n,m = two_counts(record,i,j)
    assert n-m in (0,1)
    return (n+m) % 2

def main():
    assert __debug__
    data = json.loads((root/'extra/records/endpoints.json').read_text(encoding='utf-8'))
    cases = positive = 0
    freq = Counter()
    for group in data:
        events = {(item['r2'],item['mode']):item for item in group['events']}
        assert len(events) == 65 and len(group['events']) == 65
        hist = Counter()
        all_r = [(events[r,-1],events[r,0],events[r,1]) for r in range(1,22)]
        for i,j in combinations_with_replacement(range(441),2):
            cases += 1
            zero = read(events[0,0],i,j)
            strict = read(events[0,-1],i,j)
            result = 'empty' if zero else ('[0,0]' if strict else None)
            for r2,(a,b,c) in enumerate(all_r,1):
                code = (read(a,i,j),read(b,i,j),read(c,i,j))
                assert code in ((0,0,0),(1,0,0),(1,1,0),(1,1,1))
                freq[code] += 1
                if code in ((1,0,0),(1,1,0)):
                    assert result is None and r2%2==0
                    result = f'[0,{r2//2}' + (']' if code[1]==0 else ')')
                    positive += 1
                elif code == (0,0,0):
                    assert result is None
                else:
                    assert result is not None
            assert result is not None
            hist[result] += 1
        assert hist == group['spectra']
        if group['halfwidth'] in (4,8):
            # Pin coordinates start at -2 and use lexicographic order.
            i, j = 2*21+2, 18*21+18
            row = [two_counts(events[4,k],i,j) for k in (-1,0,1)]
            expected = [(6,5),(3,2),(1,1)] if group['halfwidth']==4 else [(3,2),(1,1),(1,1)]
            assert row == expected
            print('Half-width',group['halfwidth'],'(before, after)',row)
    assert cases==389844 and positive==104120 and sum(freq.values())==21*cases
    meanings = [r'Feasible above $r$', r'Spectrum $[0,r]$', r'Spectrum $[0,r)$',
                r'Empty or bounded strictly below $r$']
    assert sorted(freq)==[(0,0,0),(1,0,0),(1,1,0),(1,1,1)]
    table = ''.join(' & '.join([*(str(i) for i in code),desc,f'{freq[code]:,}']) + r' \\' + '\n'
                    for code,desc in zip(sorted(freq), meanings))
    path = root.parent / 'supplement/marked.tex'
    if '--write' in sys.argv:
        path.write_text(table,encoding='utf-8',newline='\n')
    assert table==path.read_text(encoding='utf-8')
    print('PASS',cases,'spectra,',sum(freq.values()),'positive-radius triples')
    for code in sorted(freq):
        print(''.join(map(str,code)),freq[code])

if __name__=='__main__':
    main()
