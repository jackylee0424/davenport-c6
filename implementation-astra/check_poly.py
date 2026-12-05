"""Verify a degree obstruction without Gaussian elimination or a solver."""
from itertools import combinations
from pathlib import Path
import sys
from time import monotonic

def verify(text):
    header,terms,certificate=text.splitlines()
    p,q,length=map(int,header.split())
    seq=list(map(int,terms.split()))
    rows=list(map(int,certificate.split()))
    if len(seq)!=length or len(rows)%2!=1 or len(set(rows))!=len(rows):return False
    if any(x<0 or x>=3**q for x in seq):return False
    incidence=[0]*length
    for i,m in enumerate(rows):
        if not 0<m<1<<length:return False
        chosen=[k for k in range(length) if m>>k&1]
        if any(sum(seq[k]//3**j%3 for k in chosen)%3 for j in range(q)):return False
        for j in chosen:incidence[j]|=1<<i
    bitmask=(1<<len(rows))-1
    for degree in range(1,p+1):
        for positions in combinations(range(length),degree):
            active=bitmask
            for j in positions:active&=incidence[j]
            if active.bit_count()%2:return False
    return True

if __name__=='__main__':
    for name in sys.argv[1:]:
        start=monotonic()
        data=Path(name).read_text()
        assert verify(data)
        head,terms,rows=data.splitlines()
        assert not verify('\n'.join((head,terms,' '.join(rows.split()[1:]))))
        print(name,'PASS rank2/rank3/length',head,'nonempty_zero_masks',len(rows.split()),'deleted-mask control rejected','seconds',round(monotonic()-start,4))
