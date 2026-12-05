"""Maximal sizes of pointed caps with at most three ternary dimensions."""
from itertools import product
from time import monotonic
def run(q):
    start=monotonic();vec=list(product(range(3),repeat=q));N=len(vec)
    add=[[vec.index(tuple((2*(a+b))%3 for a,b in zip(i,j))) for j in vec] for i in vec]
    e=[vec.index(tuple(int(i==j) for i in range(q))) for j in range(q)]
    base=[0]+e
    banned=set(base)|{add[i][j] for j in base for i in base if i!=j}
    opt=0;vis=0
    def go(s,free):
        nonlocal opt,vis
        vis+=1;opt=max(opt,len(s))
        for i,x in enumerate(free):
            if len(s)+len(free)-i<=opt:break
            forbidden={add[x][v] for v in s}
            go(s+[x],[y for y in free[i+1:] if y not in forbidden])
    go(base,[v for v in range(N) if v not in banned])
    print('dimension',q,'max_points_including_origin',opt,'nodes',vis,'seconds',monotonic()-start)
if __name__=='__main__':
    for q in range(1,4):run(q)
