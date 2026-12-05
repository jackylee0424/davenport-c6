// Atom classification for H(p,4) = C_2^p + C_3^4 (Opus referee, blind to Astra code).
//
// An L-atom is a minimal zero-sum sequence of length L.  For a ternary
// multiset T (length L, total zero) we decide whether binary labels in F_2^p
// exist making it an atom.  Equivalently: T minus one term admits labels that
// make it zero-sum-free.  Tests, all sound (a "fail" is a proof of non-atom):
//   p = 0 : T has no proper nonempty zero-sum sub-multiset (exact).
//   CONTRACTION: for every 4-term ternary-zero block A of T, T\A must be an
//         (L-4)-atom of H(p-1,4); checked by exact lookup of the GL_4(F_3)
//         canonical form in a lower catalogue (which contains every true atom).
//   POLY  : a degree <= p multilinear polynomial over F_2 with P(0)=1 and
//         P(z)=0 on every nonempty ternary-zero selection z of the deletion
//         (the kernel indicator prod_j (1 + f_j.x) is one).  Exact for p=1.
//   EXACT : depth-first search for actual labels with GL_p(F_2) normal form
//         and subset-sum reachability; positives are re-verified by brute force.
// Modes:
//   cap    L p maxrank capsdir outcat [lowcat|-] [nodelimit]
//   triple L=16 p=2 : C-catalogue (13-term H(1,4) atoms) + every 3-term zero block
//   list   L p file [lowcat|-] [nodelimit]   (one multiset per line)
//   blocks L p file kmin kmax [nodelimit]    (every zero block's contraction decided exactly)
// Environment: NOGUIDE=1 plain DFS (default for p>=2 is the polynomial-guided DFS),
//   AUDIT=1 re-test screened exclusions by exact search, STOCK=1 zero-sum-free stocks
//   (any total, packing screen, no deletion), NOSURV=1, SMAX=s, NOSORT=1 (list mode).
#include "wcanon.h"
#include <omp.h>
#include <unordered_set>
#include <atomic>
#include <chrono>
#include <string>
#include <mutex>
#include <array>
#include <functional>

// ---------------------------------------------------------------- zero subsets
static void zeroSubsets(const int* u, int n, std::vector<uint32_t>& out) {
    out.clear();
    int n1 = n / 2, n2 = n - n1;
    int N1 = 1 << n1, N2 = 1 << n2;
    std::vector<uint8_t> s1(N1), s2(N2);
    s1[0] = 0;
    for (int m = 1; m < N1; m++) s1[m] = ADD[s1[m & (m - 1)]][u[__builtin_ctz(m)]];
    s2[0] = 0;
    for (int m = 1; m < N2; m++) s2[m] = ADD[s2[m & (m - 1)]][u[n1 + __builtin_ctz(m)]];
    int start[82] = {0};
    for (int m = 0; m < N1; m++) start[s1[m] + 1]++;
    for (int i = 0; i < 81; i++) start[i + 1] += start[i];
    std::vector<int> order(N1);
    int pos[81]; memcpy(pos, start, sizeof pos);
    for (int m = 0; m < N1; m++) order[pos[s1[m]]++] = m;
    for (int m2 = 0; m2 < N2; m2++) {
        int t = NEG[s2[m2]];
        for (int i = start[t]; i < start[t + 1]; i++) {
            uint32_t m1 = order[i];
            if (m1 == 0 && m2 == 0) continue;
            out.push_back(m1 | ((uint32_t)m2 << n1));
        }
    }
}

// ---------------------------------------------------------------- polynomial test
struct Poly {
    std::vector<uint64_t> piv;   // pivot rows, N x W
    std::vector<int> pivAt;
    std::vector<uint64_t> row;
    long long binom[32][6];
    Poly() {
        for (int a = 0; a < 32; a++) for (int b = 0; b < 6; b++) {
            long long v = 1;
            if (b > a) v = 0; else for (int i = 0; i < b; i++) v = v * (a - i) / (i + 1);
            binom[a][b] = v;
        }
    }
    // true iff a polynomial of degree <= p exists with P(0)=1, P(z)=0 for z in Z.
    bool test(const std::vector<uint32_t>& Z, int n, int p) {
        long long off[6]; off[1] = 0;
        for (int k = 1; k <= p; k++) off[k + 1] = off[k] + binom[n][k];
        int N = off[p + 1];
        int W = N / 64 + 1;            // RHS at bit N
        piv.assign((size_t)N * W, 0);
        pivAt.assign(N, -1);
        row.assign(W, 0);
        int npiv = 0;
        for (uint32_t z : Z) {
            std::fill(row.begin(), row.end(), 0);
            int e[32], w = 0;
            for (uint32_t m = z; m; m &= m - 1) e[w++] = __builtin_ctz(m);
            auto setb = [&](long long c) { row[c >> 6] ^= 1ULL << (c & 63); };
            setb(N);
            for (int a = 0; a < w; a++) {
                setb(off[1] + e[a]);
                if (p < 2) continue;
                for (int b = a + 1; b < w; b++) {
                    long long cb = binom[e[b]][2] + e[a];
                    setb(off[2] + cb);
                    if (p < 3) continue;
                    for (int c = b + 1; c < w; c++) {
                        long long cc = binom[e[c]][3] + cb;
                        setb(off[3] + cc);
                        if (p < 4) continue;
                        for (int d = c + 1; d < w; d++) setb(off[4] + binom[e[d]][4] + cc);
                    }
                }
            }
            // reduce
            int wd = 0;
            while (true) {
                int col = -1;
                for (; wd < W; wd++) {
                    uint64_t x = row[wd];
                    if (wd == N / 64) x &= (N % 64) ? ((1ULL << (N % 64)) - 1) : 0;
                    if (x) { col = wd * 64 + __builtin_ctzll(x); break; }
                }
                if (col < 0) {
                    if ((row[N >> 6] >> (N & 63)) & 1) return false;   // 0 = 1
                    break;
                }
                if (pivAt[col] >= 0) {
                    const uint64_t* pr = &piv[(size_t)pivAt[col] * W];
                    for (int k = wd; k < W; k++) row[k] ^= pr[k];
                } else {
                    pivAt[col] = npiv;
                    memcpy(&piv[(size_t)npiv * W], row.data(), W * 8);
                    npiv++;
                    break;
                }
            }
        }
        return true;
    }
};

// ---------------------------------------------------------------- exact search
struct Exact {
    int n, p, B;
    int u[32];
    M81 R[33][16];
    int lab[32], prevSame[32];
    long long nodes, limit;
    // ---- polynomial guidance (p >= 2): every node must keep the partial kernel
    // indicator's monomial coefficients (Moebius values on subsets of the
    // labelled prefix, degree <= p) consistent with the affine space of degree-<=p
    // polynomials P with P(0)=1, P(z)=0 on all nonempty ternary zeros.
    bool guided = false;
    int N = 0, W = 0;
    std::vector<int> colTab;                 // monomial (sorted, max = block) -> column
    std::vector<std::vector<std::pair<int, std::array<int,4>>>> blockCols;  // per block: (col, elements)
    std::vector<uint64_t> c0, vb, rho;       // particular solution, basis vectors by pivot, residual per depth
    std::vector<int> vbAt;                   // column -> index of basis vector with that lowest bit, or -1
    int key(int a, int b, int c, int d) const { return ((a * 32 + b) * 32 + c) * 32 + d; }
    bool setupPoly() {
        colTab.assign(32 * 32 * 32 * 32, -1);
        blockCols.assign(n, {});
        N = 0;
        for (int d = 0; d < n; d++) {
            blockCols[d].push_back({N, {d, -1, -1, -1}}); colTab[key(31, 31, 31, d)] = N++;
            if (p >= 2) for (int a = 0; a < d; a++) { blockCols[d].push_back({N, {a, d, -1, -1}}); colTab[key(31, 31, a, d)] = N++; }
            if (p >= 3) for (int b = 0; b < d; b++) for (int a = 0; a < b; a++) { blockCols[d].push_back({N, {a, b, d, -1}}); colTab[key(31, a, b, d)] = N++; }
            if (p >= 4) for (int c = 0; c < d; c++) for (int b = 0; b < c; b++) for (int a = 0; a < b; a++) { blockCols[d].push_back({N, {a, b, c, d}}); colTab[key(a, b, c, d)] = N++; }
        }
        W = N / 64 + 1;
        std::vector<uint32_t> Z;
        zeroSubsets(u, n, Z);
        std::vector<uint64_t> piv((size_t)N * W, 0);
        std::vector<int> pivAt(N, -1);
        std::vector<uint64_t> row(W);
        int np = 0;
        auto setb = [&](int c) { row[c >> 6] ^= 1ULL << (c & 63); };
        auto highest = [&](const uint64_t* r) -> int {   // highest set column < N, or -1
            for (int w = W - 1; w >= 0; w--) {
                uint64_t x = r[w];
                if (w == N / 64) x &= (N % 64) ? ((1ULL << (N % 64)) - 1) : 0;
                if (x) return w * 64 + 63 - __builtin_clzll(x);
            }
            return -1;
        };
        for (uint32_t z : Z) {
            std::fill(row.begin(), row.end(), 0);
            int e[32], w = 0;
            for (uint32_t m = z; m; m &= m - 1) e[w++] = __builtin_ctz(m);
            setb(N);
            for (int i = 0; i < w; i++) {
                setb(colTab[key(31, 31, 31, e[i])]);
                for (int j = 0; j < i && p >= 2; j++) {
                    setb(colTab[key(31, 31, e[j], e[i])]);
                    for (int k = 0; k < j && p >= 3; k++) {
                        setb(colTab[key(31, e[k], e[j], e[i])]);
                        for (int l = 0; l < k && p >= 4; l++) setb(colTab[key(e[l], e[k], e[j], e[i])]);
                    }
                }
            }
            while (true) {
                int h = highest(row.data());
                if (h < 0) { if ((row[N >> 6] >> (N & 63)) & 1) return false; break; }
                if (pivAt[h] >= 0) { const uint64_t* pr = &piv[(size_t)pivAt[h] * W]; for (int k = 0; k < W; k++) row[k] ^= pr[k]; }
                else { pivAt[h] = np; memcpy(&piv[(size_t)np * W], row.data(), W * 8); np++; break; }
            }
        }
        // back-substitution: pivot rows in increasing pivot order become reduced
        for (int h = 0; h < N; h++) if (pivAt[h] >= 0) {
            uint64_t* r = &piv[(size_t)pivAt[h] * W];
            for (int c = h - 1; c >= 0; c--) {
                if (((r[c >> 6] >> (c & 63)) & 1) && pivAt[c] >= 0) {
                    const uint64_t* q = &piv[(size_t)pivAt[c] * W];
                    for (int k = 0; k < W; k++) r[k] ^= q[k];
                }
            }
        }
        c0.assign(W, 0);
        vbAt.assign(N, -1);
        int nf = 0;
        for (int c = 0; c < N; c++) if (pivAt[c] < 0) vbAt[c] = nf++;
        vb.assign((size_t)nf * W, 0);
        for (int c = 0; c < N; c++) if (vbAt[c] >= 0) vb[(size_t)vbAt[c] * W + (c >> 6)] |= 1ULL << (c & 63);
        for (int h = 0; h < N; h++) if (pivAt[h] >= 0) {
            const uint64_t* r = &piv[(size_t)pivAt[h] * W];
            if ((r[N >> 6] >> (N & 63)) & 1) c0[h >> 6] |= 1ULL << (h & 63);
            for (int c = 0; c < h; c++) if ((r[c >> 6] >> (c & 63)) & 1) {
                if (vbAt[c] < 0) { fprintf(stderr, "back-substitution error\n"); exit(2); }
                vb[(size_t)vbAt[c] * W + (h >> 6)] |= 1ULL << (h & 63);
            }
        }
        rho.assign((size_t)(n + 1) * W, 0);
        return true;
    }
    // after labelling position d: check block-d coefficients; rho[d] -> rho[d+1]
    bool polyStep(int d) {
        uint64_t* rn = &rho[(size_t)(d + 1) * W];
        memcpy(rn, &rho[(size_t)d * W], W * 8);
        for (auto& pc : blockCols[d]) {
            int col = pc.first;
            const auto& el = pc.second;
            int k = 0, L[4];
            for (int i = 0; i < 4; i++) if (el[i] >= 0) L[k++] = lab[el[i]];
            int cS = 0;
            for (int m = 0; m < (1 << k); m++) {
                int x = 0;
                for (int i = 0; i < k; i++) if ((m >> i) & 1) x ^= L[i];
                cS ^= (x == 0);
            }
            int bit = cS ^ (int)((c0[col >> 6] >> (col & 63)) & 1) ^ (int)((rn[col >> 6] >> (col & 63)) & 1);
            if (bit) {
                if (vbAt[col] < 0) return false;
                const uint64_t* v = &vb[(size_t)vbAt[col] * W];
                for (int w = col >> 6; w < W; w++) rn[w] ^= v[w];
            }
        }
        return true;
    }
    static void translateOr(const M81& src, int t, M81& dst) {
        uint64_t lo = src.lo, hi = src.hi;
        while (lo) { int i = __builtin_ctzll(lo); lo &= lo - 1; dst.set(ADD[i][t]); }
        while (hi) { int i = 64 + __builtin_ctzll(hi); hi &= hi - 1; dst.set(ADD[i][t]); }
    }
    int dfs(int d, int r) {
        if (++nodes > limit) return -1;
        if (d == n) return 1;
        int t = u[d], nt = NEG[t];
        int maxb = (r < p) ? (1 << r) : (1 << r) - 1;
        int minb = prevSame[d] >= 0 ? lab[prevSame[d]] : 0;
        for (int b = minb; b <= maxb; b++) {
            if (R[d][b].get(nt)) continue;
            M81* Rn = R[d + 1];
            for (int c = 0; c < B; c++) Rn[c] = R[d][c];
            Rn[b].set(t);
            for (int c = 0; c < B; c++) translateOr(R[d][c], t, Rn[c ^ b]);
            bool ok = true;
            for (int j = d + 1; j < n && ok; j++) {
                int ntj = NEG[u[j]];
                bool any = false;
                for (int c = 0; c < B; c++) if (!Rn[c].get(ntj)) { any = true; break; }
                if (!any) ok = false;
            }
            if (!ok) continue;
            lab[d] = b;
            if (guided && !polyStep(d)) continue;
            int res = dfs(d + 1, (r < p && b == (1 << r)) ? r + 1 : r);
            if (res != 0) return res;
        }
        return 0;
    }
    // returns 1 found (labels in lab, positions in order u), 0 none, -1 limit.
    // Term order: greedy, each next term closes as many ternary-zero selections
    // as possible.  Symmetry breaking (valid for the lexicographically least
    // labeling under GL_p(F_2) x permutations of equal ternary terms, in this
    // order): a label outside the span of earlier labels is the next basis
    // vector 2^r, and equal ternary terms get non-decreasing labels.
    int run(const int* seq, int len, int pp, long long lim) {
        n = len; p = pp; B = 1 << p; limit = lim; nodes = 0;
        static const bool noguide = getenv("NOGUIDE") && atoi(getenv("NOGUIDE"));
        guided = (pp >= 2) && !noguide;
        int v[32];
        for (int i = 0; i < n; i++) v[i] = seq[i];
        std::vector<uint32_t> Z;
        zeroSubsets(v, n, Z);
        uint32_t chosen = 0;
        for (int d = 0; d < n; d++) {
            long long best = -1; int bi = -1;
            for (int i = 0; i < n; i++) if (!((chosen >> i) & 1)) {
                long long done = 0, near = 0;
                uint32_t c2 = chosen | (1u << i);
                for (uint32_t z : Z) if ((z >> i) & 1) {
                    if ((z & ~c2) == 0) done++;
                    near += __builtin_popcount(z & chosen);
                }
                long long sc = done * 1000000 + near;
                if (sc > best) { best = sc; bi = i; }
            }
            chosen |= 1u << bi;
            u[d] = v[bi];
        }
        for (int d = 0; d < n; d++) {
            prevSame[d] = -1;
            for (int e = d - 1; e >= 0; e--) if (u[e] == u[d]) { prevSame[d] = e; break; }
        }
        for (int c = 0; c < B; c++) R[0][c] = M81();
        if (guided) { if (!setupPoly()) return 0; }
        return dfs(0, 0);
    }
};

// brute-force recheck that labels make seq zero-sum-free
static bool checkZeroFree(const int* u, const int* lab, int n) {
    std::vector<uint32_t> Z;
    zeroSubsets(u, n, Z);
    for (uint32_t z : Z) {
        int x = 0;
        for (uint32_t m = z; m; m &= m - 1) x ^= lab[__builtin_ctz(m)];
        if (x == 0) return false;
    }
    return true;
}

// ---------------------------------------------------------------- catalogue io
static std::unordered_set<WForm, WFormHash> loadCat(const char* fn) {
    std::unordered_set<WForm, WFormHash> S;
    if (!fn || std::string(fn) == "-") return S;
    FILE* f = fopen(fn, "rb");
    if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(1); }
    WForm w;
    while (fread(&w, sizeof w, 1, f) == 1) S.insert(w);
    fclose(f);
    return S;
}
static std::vector<int> decodeForm(const WForm& w) {
    std::vector<int> v;
    for (int i = 0; i < 81; i++) if (w.s.get(i)) { v.push_back(i); if (w.d.get(i)) v.push_back(i); }
    return v;
}

// ---------------------------------------------------------------- classifier
enum { ST_P0EX, ST_CONTR, ST_POLY, ST_EXACT, ST_ATOM, ST_UNRES, ST_PACK, ST_NCAT };
static const char* STN[] = {"excluded(p=0 exact)", "excluded(contraction)", "excluded(poly)",
                            "excluded(exact search)", "ATOM", "UNRESOLVED", "excluded(packing)"};

struct Ctx {
    int L, p;
    const std::unordered_set<WForm, WFormHash>* low;   // (L-4)-atoms of H(p-1,4), may be empty => skip
    bool useLow;
    long long nodelimit;
    bool stock = false;   // STOCK=1: test T itself for zero-sum-freeness (any total)
};

struct Worker {
    Poly poly; Exact ex; WCanonizer wc;
    std::vector<uint32_t> Z;
    long long exactNodes = 0;
    // classify sorted multiset T (len L). lab_out gets labels (sorted order) on ATOM for p>=1
    long long audited = 0, auditUnres = 0;
    // AUDIT=1 (env): every exclusion by CONTRACTION or POLY is re-tested by the
    // exact search; a solution there would prove a screen unsound (abort).
    int classify(const Ctx& C, const int* T, int L, int* lab_out = nullptr) {
        static const bool audit = getenv("AUDIT") && atoi(getenv("AUDIT"));
        int res = classifyInner(C, T, L, lab_out);
        if (audit && C.p >= 1 && (res == ST_CONTR || res == ST_POLY)) {
            int r2 = ex.run(T, C.stock ? L : L - 1, C.p, C.nodelimit);
            audited++;
            if (r2 == 1) { fprintf(stderr, "AUDIT FAILURE: screen excluded a completable sequence\n"); exit(3); }
            if (r2 < 0) auditUnres++;
        }
        return res;
    }
    int classifyInner(const Ctx& C, const int* T, int L, int* lab_out = nullptr) {
        int p = C.p;
        if (p == 0) {
            zeroSubsets(T, L, Z);
            uint32_t full = (L == 32) ? ~0u : ((1u << L) - 1);
            for (uint32_t z : Z) if (z != full) return ST_P0EX;
            return ST_ATOM;
        }
        int nd = C.stock ? L : L - 1;   // length of the sequence that must be zero-sum-free
        if (C.stock) {
            // p+1 pairwise disjoint nonempty ternary zeros are impossible in a zero-sum-free sequence
            zeroSubsets(T, L, Z);
            // Search for p+1 pairwise disjoint zero blocks (each has >= 4 terms here,
            // since smaller zeros are absent in caps; sizes are not assumed below).
            // Branch on the lowest undecided position: either it is left out of
            // every block, or it is the lowest element of the next block.
            int need = p + 1;
            std::vector<std::vector<uint32_t>> byLow(L);
            for (uint32_t z : Z) byLow[__builtin_ctz(z)].push_back(z);
            int minBlock = L;
            for (uint32_t z : Z) minBlock = std::min(minBlock, __builtin_popcount(z));
            std::function<bool(uint32_t, int)> pack = [&](uint32_t freeM, int k) -> bool {
                if (k == need) return true;
                if (__builtin_popcount(freeM) < minBlock * (need - k)) return false;
                int i = __builtin_ctz(freeM);
                for (uint32_t z : byLow[i]) if ((z & ~freeM) == 0)
                    if (pack(freeM & ~z, k + 1)) return true;
                return pack(freeM & ~(1u << i), k);
            };
            if (!Z.empty() && pack((L == 32) ? ~0u : ((1u << L) - 1), 0)) return ST_PACK;
        }
        if (C.useLow) {
            zeroSubsets(T, L, Z);
            std::vector<uint32_t> Z4;
            for (uint32_t z : Z) if (__builtin_popcount(z) == 4) Z4.push_back(z);
            int R[32];
            for (uint32_t z : Z4) {
                int k = 0;
                for (int i = 0; i < L; i++) if (!((z >> i) & 1)) R[k++] = T[i];
                WForm f = wc.run(R, k);
                if (!C.low->count(f)) return ST_CONTR;
            }
        }
        // poly on deletion of last term
        zeroSubsets(T, nd, Z);
        if (!poly.test(Z, nd, p)) return ST_POLY;
        int res = ex.run(T, nd, p, C.nodelimit);
        exactNodes += ex.nodes;
        if (res == 1) {
            if (!checkZeroFree(ex.u, ex.lab, nd)) { fprintf(stderr, "EXACT SEARCH POSITIVE FAILED RECHECK\n"); exit(2); }
            if (lab_out) for (int i = 0; i < nd; i++) lab_out[i] = ex.lab[i];
            return ST_ATOM;
        }
        if (res == 0) {
            if (p == 1) { fprintf(stderr, "INCONSISTENCY: poly1 passed but exact search found nothing\n"); exit(2); }
            return ST_EXACT;
        }
        return ST_UNRES;
    }
};

static void writeCat(const char* fn, std::vector<WForm>& v) {
    std::sort(v.begin(), v.end());
    v.erase(std::unique(v.begin(), v.end()), v.end());
    if (!fn || std::string(fn) == "-") return;
    FILE* f = fopen(fn, "wb");
    for (auto& w : v) fwrite(&w, sizeof w, 1, f);
    fclose(f);
}

int main(int argc, char** argv) {
    f3_init();
    if (argc < 2) { fprintf(stderr, "usage: see header\n"); return 1; }
    std::string mode = argv[1];
    auto t0 = std::chrono::steady_clock::now();
    if (mode == "cap") {
        int L = atoi(argv[2]), p = atoi(argv[3]), maxrank = atoi(argv[4]);
        const char* capsdir = argv[5];
        const char* outcat = argv[6];
        const char* lowfn = argc > 7 ? argv[7] : "-";
        long long lim = argc > 8 ? atoll(argv[8]) : 2000000000LL;
        auto low = loadCat(lowfn);
        Ctx C{L, p, &low, std::string(lowfn) != "-", lim};
        C.stock = getenv("STOCK") && atoi(getenv("STOCK"));
        if (C.stock) printf("STOCK mode: every presentation (any total) tested for a zero-sum-free completion of all L terms\n");
        printf("mode cap L=%d p=%d maxrank=%d lowcat=%s (%zu forms) nodelimit=%lld\n", L, p, maxrank, lowfn, low.size(), lim);
        long long tot[21] = {0}, zt[21] = {0}, st[21][ST_NCAT];
        memset(st, 0, sizeof st);
        std::vector<WForm> cat;
        std::mutex mu;
        long long exNodes = 0, audTot = 0, audUn = 0;
        FILE* surv = nullptr;
        { std::string sf = std::string(outcat) + ".survivors.txt"; if (std::string(outcat) != "-" && !(getenv("NOSURV") && atoi(getenv("NOSURV")))) surv = fopen(sf.c_str(), "w"); }
        int smaxEnv = getenv("SMAX") ? atoi(getenv("SMAX")) : 19;   // SMAX: largest support size processed
        for (int s = (L + 1) / 2; s <= std::min(std::min(L, 19), smaxEnv); s++) {
            char fn[512]; snprintf(fn, sizeof fn, "%s/caps-%d.bin", capsdir, s);
            FILE* f = fopen(fn, "rb"); if (!f) continue;
            std::vector<M81> reps; M81 m; int32_t r, sb;
            while (fread(&m.lo, 8, 1, f) == 1) {
                fread(&m.hi, 8, 1, f); fread(&r, 4, 1, f); fread(&sb, 4, 1, f);
                if (r <= maxrank) reps.push_back(m);
            }
            fclose(f);
            int d = L - s;
#pragma omp parallel
            {
                Worker W;
                long long ltot = 0, lzt = 0, lst[ST_NCAT] = {0};
                std::vector<WForm> lcat;
#pragma omp for schedule(dynamic, 1)
                for (size_t i = 0; i < reps.size(); i++) {
                    std::vector<int> P = reps[i].pts();
                    int sum = 0; for (int x : P) sum = ADD[sum][x];
                    // all d-subsets of the s points (Gosper)
                    if (d > s) continue;
                    uint32_t lim = 1u << s;
                    uint32_t mk = d == 0 ? 0 : (1u << d) - 1;
                    while (true) {
                        ltot++;
                        int t = sum;
                        for (uint32_t q = mk; q; q &= q - 1) t = ADD[t][P[__builtin_ctz(q)]];
                        if (t == 0 || C.stock) {
                            lzt++;
                            int T[32], k = 0;
                            for (int j = 0; j < s; j++) { T[k++] = P[j]; if ((mk >> j) & 1) T[k++] = P[j]; }
                            int lab[32];
                            int res = W.classify(C, T, L, lab);
                            lst[res]++;
                            if (res == ST_ATOM || res == ST_UNRES) {
                                lcat.push_back(W.wc.run(T, L));
                                if (surv && (res == ST_UNRES || p >= 1)) {
                                    std::lock_guard<std::mutex> g(mu);
                                    fprintf(surv, "%s", res == ST_ATOM ? "ATOM" : "UNRESOLVED");
                                    for (int j = 0; j < L; j++) fprintf(surv, " %d", T[j]);
                                    if (res == ST_ATOM && p >= 1) {   // deletion (sorted) with labels
                                        const int* u = W.ex.u;
                                        fprintf(surv, " | labels");
                                        for (int j = 0; j < (C.stock ? L : L - 1); j++) fprintf(surv, " %d:%d", u[j], lab[j]);
                                    }
                                    fprintf(surv, "\n");
                                }
                            }
                        }
                        if (d == 0) break;
                        uint32_t c = mk & -mk, rr = mk + c;
                        mk = (((rr ^ mk) >> 2) / c) | rr;
                        if (mk >= lim) break;
                    }
                }
                std::lock_guard<std::mutex> g(mu);
                tot[s] += ltot; zt[s] += lzt;
                for (int k = 0; k < ST_NCAT; k++) st[s][k] += lst[k];
                cat.insert(cat.end(), lcat.begin(), lcat.end());
                exNodes += W.exactNodes; audTot += W.audited; audUn += W.auditUnres;
            }
            printf("support %2d: presentations %12lld  zero-total %10lld |", s, tot[s], zt[s]);
            for (int k = 0; k < ST_NCAT; k++) printf(" %s=%lld", STN[k], st[s][k]);
            printf("\n"); fflush(stdout);
        }
        long long T1 = 0, T2 = 0, TS[ST_NCAT] = {0};
        for (int s = 0; s < 21; s++) { T1 += tot[s]; T2 += zt[s]; for (int k = 0; k < ST_NCAT; k++) TS[k] += st[s][k]; }
        printf("TOTAL: presentations %lld  zero-total %lld |", T1, T2);
        for (int k = 0; k < ST_NCAT; k++) printf(" %s=%lld", STN[k], TS[k]);
        printf("\n");
        writeCat(outcat, cat);
        if (surv) fclose(surv);
        printf("catalogue: %zu distinct canonical forms (ATOM or UNRESOLVED); exact-search nodes %lld\n", cat.size(), exNodes);
        if (audTot) printf("audit: %lld screened exclusions re-tested by exact search, none completable (%lld hit the node limit)\n", audTot, audUn);
    } else if (mode == "triple") {
        // H(2,4), L=16: M = C + A with C a 13-term H(1,4) atom (cap) and A a 3-term ternary zero.
        const char* ccat = argv[2];
        const char* outcat = argv[3];
        long long lim = argc > 4 ? atoll(argv[4]) : 2000000000LL;
        auto CC = loadCat(ccat);
        std::vector<WForm> Cs(CC.begin(), CC.end());
        std::sort(Cs.begin(), Cs.end());
        std::unordered_set<WForm, WFormHash> empty;
        Ctx C{16, 2, &empty, false, lim};
        printf("mode triple: %zu C forms\n", Cs.size());
        std::vector<std::array<int, 3>> As;
        for (int a = 1; a < 81; a++) for (int b = a; b < 81; b++) {
            int c = NEG[ADD[a][b]];
            if (c == 0 || c < b) continue;
            As.push_back({a, b, c});
        }
        printf("3-term zero multisets A: %zu\n", As.size());
        long long cnt[ST_NCAT] = {0}, built = 0, shortzero = 0, notcap13 = 0;
        std::mutex mu;
#pragma omp parallel
        {
            Worker W; long long lc[ST_NCAT] = {0}, lb = 0, lsz = 0, lnc = 0;
            std::vector<uint32_t> Z;
#pragma omp for schedule(dynamic, 1)
            for (size_t i = 0; i < Cs.size(); i++) {
                std::vector<int> cv = decodeForm(Cs[i]);
                for (auto& A : As) {
                    int M[32], k = 0;
                    for (int x : cv) M[k++] = x;
                    for (int x : A) M[k++] = x;
                    std::sort(M, M + 16);
                    // no zero sub-multiset of size 1 or 2
                    bool bad = false;
                    for (int a = 0; a < 16 && !bad; a++) for (int b = a + 1; b < 16; b++) if (ADD[M[a]][M[b]] == 0) { bad = true; break; }
                    if (bad) { lsz++; continue; }
                    lb++;
                    // every 3-term zero block must leave a 13-term cap that is a C-form
                    zeroSubsets(M, 16, Z);
                    int res = -1;
                    for (uint32_t z : Z) if (__builtin_popcount(z) == 3) {
                        int R[16], kk = 0; int mult[81] = {0};
                        for (int j = 0; j < 16; j++) if (!((z >> j) & 1)) { R[kk++] = M[j]; mult[M[j]]++; }
                        // cap & mult<=2 test: no zero subset of size <=3 in R
                        bool capok = true;
                        for (int j = 0; j < 81; j++) if (mult[j] > 2) capok = false;
                        std::vector<uint32_t> Z2; zeroSubsets(R, 13, Z2);
                        for (uint32_t y : Z2) if (__builtin_popcount(y) <= 3) capok = false;
                        if (!capok) { res = ST_CONTR; lnc++; break; }
                        WForm f = W.wc.run(R, 13);
                        if (!CC.count(f)) { res = ST_CONTR; break; }
                    }
                    if (res < 0) res = W.classify(C, M, 16);
                    lc[res]++;
                    if (res == ST_ATOM || res == ST_UNRES) {
                        std::lock_guard<std::mutex> g(mu);
                        printf("%s:", STN[res]); for (int j = 0; j < 16; j++) printf(" %d", M[j]); printf("\n");
                    }
                }
            }
            std::lock_guard<std::mutex> g(mu);
            for (int k = 0; k < ST_NCAT; k++) cnt[k] += lc[k];
            built += lb; shortzero += lsz; notcap13 += lnc;
        }
        printf("built %lld (skipped %lld with 1/2-term zero); 3-block remainders not a cap: %lld\n", built, shortzero, notcap13);
        for (int k = 0; k < ST_NCAT; k++) printf("  %s = %lld\n", STN[k], cnt[k]);
        (void)outcat;
    } else if (mode == "blocks") {
        // blocks L p file kmin kmax: for each multiset T (one line), every ternary-zero
        // block A with kmin <= |A| <= kmax gives the contraction T\A, which must be an
        // (L-|A|)-atom of H(p-1,4).  Each remainder is decided exactly (no catalogue).
        int L = atoi(argv[2]), p = atoi(argv[3]);
        FILE* f = fopen(argv[4], "r");
        int kmin = atoi(argv[5]), kmax = atoi(argv[6]);
        long long lim = argc > 7 ? atoll(argv[7]) : 2000000000LL;
        std::unordered_set<WForm, WFormHash> empty;
        int T[32];
        while (true) {
            int k = 0;
            for (; k < L; k++) if (fscanf(f, "%d", &T[k]) != 1) break;
            if (k < L) break;
            std::sort(T, T + L);
            std::vector<uint32_t> Z;
            zeroSubsets(T, L, Z);
            printf("multiset:"); for (int j = 0; j < L; j++) printf(" %d", T[j]); printf("  (%zu nonempty ternary-zero selections)\n", Z.size());
            for (int sz = kmin; sz <= kmax; sz++) {
                std::vector<uint32_t> Zk;
                for (uint32_t z : Z) if (__builtin_popcount(z) == sz) Zk.push_back(z);
                long long cnt[ST_NCAT] = {0};
                std::vector<std::string> nonatoms;
                std::mutex mu;
#pragma omp parallel
                {
                    Worker W;
                    Ctx C{L - sz, p - 1, &empty, false, lim};
#pragma omp for schedule(dynamic, 1)
                    for (size_t i = 0; i < Zk.size(); i++) {
                        int R[32], kk = 0;
                        for (int j = 0; j < L; j++) if (!((Zk[i] >> j) & 1)) R[kk++] = T[j];
                        int res = W.classify(C, R, kk);
                        std::lock_guard<std::mutex> g(mu);
                        cnt[res]++;
                        if (res != ST_ATOM && nonatoms.size() < 3) {
                            std::string sres = STN[res]; sres += " block";
                            for (int j = 0; j < L; j++) if ((Zk[i] >> j) & 1) sres += " " + std::to_string(T[j]);
                            nonatoms.push_back(sres);
                        }
                    }
                }
                printf("  blocks of size %d: %zu |", sz, Zk.size());
                for (int q = 0; q < ST_NCAT; q++) if (cnt[q]) printf(" %s=%lld", STN[q], cnt[q]);
                printf("\n");
                for (auto& x : nonatoms) printf("    e.g. %s\n", x.c_str());
                fflush(stdout);
            }
        }
    } else if (mode == "list") {
        int L = atoi(argv[2]), p = atoi(argv[3]);
        const char* fn = argv[4];
        const char* lowfn = argc > 5 ? argv[5] : "-";
        long long lim = argc > 6 ? atoll(argv[6]) : 2000000000LL;
        auto low = loadCat(lowfn);
        Ctx C{L, p, &low, std::string(lowfn) != "-", lim};
        FILE* f = fopen(fn, "r");
        Worker W;
        int T[32];
        while (true) {
            int k = 0;
            for (; k < L; k++) if (fscanf(f, "%d", &T[k]) != 1) break;
            if (k < L) break;
            if (!(getenv("NOSORT") && atoi(getenv("NOSORT")))) std::sort(T, T + L);   // NOSORT=1: delete the last listed term
            int lab[32];
            auto a = std::chrono::steady_clock::now();
            int res = W.classify(C, T, L, lab);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - a).count();
            printf("%s (%.3fs, exact nodes so far %lld):", STN[res], dt, W.exactNodes);
            for (int j = 0; j < L; j++) printf(" %d", T[j]);
            printf("\n");
        }
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("wall %.2f s\n", dt);
}
