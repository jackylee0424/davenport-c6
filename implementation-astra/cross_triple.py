"""Direct incidence truth tables for every binary height labeling."""
from pathlib import Path
from time import monotonic
import numpy as np
start=monotonic()
totals=[0,0,0]
for line in Path('core-all.reps').read_text().splitlines():
    ints=list(map(int,line.split()))
    _,q,L=ints[:3]
    coords=np.array([[b]+[t//3**i%3 for i in range(q)] for b,t in zip(ints[3::2],ints[4::2])])
    mods=np.array([2]+[3]*q)
    weights=np.array([1]+[2*3**i for i in range(q)])
    n=2*3**q
    idx=np.arange(1<<L)
    incidence=(idx[:,None]>>np.arange(L))&1
    groups=((incidence@coords)%mods)@weights
    assert np.bincount(groups,minlength=n)[0]==1 and set(groups)==set(range(n))
    xyz=np.array([[x%2]+[(x//2)//3**i%3 for i in range(q)] for x in range(n)])
    neg=(-xyz%mods)@weights
    parity=np.fromiter((int(x).bit_count()%2 for x in idx),dtype=np.uint8)
    allrows=(1<<(1<<L))-1
    one=[allrows]*n;zero=[allrows]*n
    for x,g in enumerate(groups):
        high=int.from_bytes(np.packbits(parity[idx&x],bitorder='little').tobytes(),'little')
        one[g]&=high;zero[g]&=allrows^high
    legal=[one[x]&zero[neg[x]] for x in range(n)]
    signs=[(x,1,mask) for x,mask in enumerate(legal) if mask]
    signs.extend((int(neg[x]),0,mask) for x,_,mask in list(signs))
    feasible=0
    for x,b,mask in signs:
        for y,c,other in signs:
            z=int(((-(xyz[x]+xyz[y]))%mods)@weights)
            label=1^b^c
            h=legal[z if label else neg[z]]
            if mask&other&h:feasible+=1
    assert feasible==0
    totals[0]+=1;totals[1]+=sum(bool(m) for m in legal);totals[2]+=feasible
print('saturated_classes',totals[0],'feasible_oriented_directions_without_gauge',totals[1],'three_term_lifts',totals[2],'seconds',monotonic()-start)
