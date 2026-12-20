"""Check the two rows of Figure 8 against all recorded component counts."""
from pathlib import Path
from collections import Counter
import json
import re
from eight import truth

here = Path(__file__).resolve().parent
source = (here.parent / 'figures' / 'parity.tex').read_text(encoding='utf8')
rows = re.findall(r'/([01])/(\d+)/(\d+)/(odd|even)', source)
assert len(rows) == 2
terms = {int(b): (int(original), int(total), word)
         for b, original, total, word in rows}
assert terms == {0: (2, 3, 'odd'), 1: (1, 2, 'even')}

counts = Counter()
records = json.loads((here / 'eight_row.json').read_text(encoding='utf8'))
for prefix, clauses, _, bit, details in records:
    assert truth(prefix, clauses) == bit
    (c, connected, _), (filled, joined, _), (total, probe, _) = details
    assert connected == bit == probe and joined
    original, extra, parity = terms[bit]
    k = filled - 1
    assert k >= 0 and c == k + original and total == 2*k + extra == c + filled
    assert parity == ('odd' if total % 2 else 'even')
    counts[parity] += 1
assert counts == {'odd': 38, 'even': 37}
print('PASS Figure 8: 75 stored triples, 38 false/odd and 37 true/even')
