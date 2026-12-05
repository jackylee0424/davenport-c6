"""Count 12-term zero-sum-free sequences in H(1,4) = C_2 + C_3^4 up to
Aut = GL_4(F_3), from the 13-atom ternary catalogue (Opus referee).

Every 12-term zero-sum-free S gives the 13-atom S.(-sigma(S)); its ternary part
is one of the catalogue forms (K13_1).  Conversely a stock is an atom labeling
minus one term.  Orbits of stocks = orbits of Stab(T) on (labeling, deletion).
Input: cat/K13_1.bin.survivors.txt (lines "ATOM t_1 .. t_13 | labels ...").
"""
import itertools

def dig(x):
    return [(x // 3 ** k) % 3 for k in range(4)]

def enc(v):
    return sum((v[k] % 3) * 3 ** k for k in range(4))

def add(x, y):
    a, b = dig(x), dig(y)
    return enc([a[k] + b[k] for k in range(4)])

def scal(c, x):
    return enc([c * d for d in dig(x)])

def lin(basis_imgs, coords):
    acc = 0
    for c, b in zip(coords, basis_imgs):
        acc = add(acc, scal(c, b))
    return acc

def solve_coords(basis, x):
    # brute force coordinates of x in basis (81 tries)
    for c in itertools.product(range(3), repeat=4):
        if lin(basis, c) == x:
            return c
    return None

def rank(pts):
    span = {0}
    r = 0
    for x in pts:
        if x not in span:
            span = {add(y, scal(c, x)) for y in span for c in range(3)}
            r += 1
    return r

forms = []
for line in open("cat/K13_1.bin.survivors.txt"):
    if line.startswith("ATOM"):
        forms.append(sorted(int(t) for t in line.split("|")[0].split()[1:]))

total_orbits = 0
for T in forms:
    n = len(T)
    supp = sorted(set(T))
    mult = {x: T.count(x) for x in supp}
    # stabiliser
    basis = None
    for B in itertools.combinations(supp, 4):
        if rank(B) == 4:
            basis = B; break
    coords = {x: solve_coords(basis, x) for x in supp}
    stab = []
    for imgs in itertools.permutations(supp, 4):
        if any(mult[imgs[i]] != mult[basis[i]] for i in range(4)) or rank(imgs) < 4:
            continue
        g = {x: lin(imgs, coords[x]) for x in supp}
        if all(g[x] in mult and mult[g[x]] == mult[x] for x in supp):
            stab.append(g)
    # zero subsets (as index sets) of T
    zs = []
    for k in range(1, n):
        for c in itertools.combinations(range(n), k):
            s = 0
            for i in c:
                s = add(s, T[i])
            if s == 0:
                zs.append(c)
    labelings = []
    for f in itertools.product((0, 1), repeat=n):
        if sum(f) % 2:
            continue
        if all(sum(f[i] for i in z) % 2 == 1 for z in zs):
            labelings.append(f)
    stocks = set()
    for f in labelings:
        for i in range(n):
            stocks.add(tuple(sorted((T[j], f[j]) for j in range(n) if j != i)))
    canon = set()
    for st in stocks:
        canon.add(min(tuple(sorted((g[t], b) for t, b in st)) for g in stab))
    print(f"atom type {T}: |Stab|={len(stab)}, proper zero subsets={len(zs)}, labelings={len(labelings)}, "
          f"distinct 12-term stocks={len(stocks)}, orbits={len(canon)}")
    total_orbits += len(canon)
print("total orbits of 12-term zero-sum-free sequences in C2+C3^4 under GL4(F3):", total_orbits)
