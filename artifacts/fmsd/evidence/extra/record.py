"""Compare a recomputation with the supplied records or write an explicit working copy."""
import json,sys
from pathlib import Path
if not __debug__:
    raise RuntimeError("Reproduction requires assertions")
here=Path(__file__).resolve().parent
def finish(name,data):
    s=json.dumps(data,sort_keys=True,ensure_ascii=True,separators=(',',':'))+'\n'
    if '--write' in sys.argv:
        (here/'records').mkdir(exist_ok=True)
        (here/'records'/(name+'.json')).write_text(s,encoding='utf8',newline='\n')
    assert (here/'records'/(name+'.json')).read_text(encoding='utf8')==s,name
    print('PASS',name,flush=True)
