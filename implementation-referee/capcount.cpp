// Independent completeness check of the pointed-cap orbit census.
// (1) From the census: for every orbit representative S of rank r, compute
//     nb(S) = number of ordered r-tuples from S that are bases of span(S),
//     and accumulate nb(S)/|Stab(S)|  (= number of sets in the orbit, inside
//     F_3^r, that contain e_1..e_r).
// (2) By brute-force DFS (no symmetry): count sets S in F_3^r \ {0} with
//     S >= {e_1..e_r} and S u {0} a cap, by size.
// The two tables must agree for every (r, size).
#include "f3.h"
#include <omp.h>
#include <functional>

static int SPANPTS[5];
int main(int argc, char** argv) {
    f3_init();
    const char* dir = argc > 1 ? argv[1] : "data";
    int maxs = 19;
    static long long fromcensus[5][21];
    memset(fromcensus, 0, sizeof fromcensus);
    for (int s = 0; s <= maxs; s++) {
        char fn[512]; snprintf(fn, sizeof fn, "%s/caps-%d.bin", dir, s);
        FILE* f = fopen(fn, "rb"); if (!f) continue;
        M81 m; int32_t r, st;
        while (fread(&m.lo, 8, 1, f) == 1) {
            if (fread(&m.hi, 8, 1, f) != 1 || fread(&r, 4, 1, f) != 1 || fread(&st, 4, 1, f) != 1) { fprintf(stderr, "bad file\n"); exit(1); }
            std::vector<int> P = m.pts();
            // count ordered bases of span (dimension r) from P
            long long nb = 0;
            int k = P.size();
            // ordered bases: recursive with fixed arrays; last level counts points outside span
            std::function<void(int, const char*)> rec = [&](int d, const char* span) {
                if (d == r - 1) { for (int i = 0; i < k; i++) if (!span[P[i]]) nb++; return; }
                for (int i = 0; i < k; i++) if (!span[P[i]]) {
                    char ns[81]; memset(ns, 0, 81);
                    for (int y = 0; y < 81; y++) if (span[y]) { ns[y] = 1; ns[ADD[y][P[i]]] = 1; ns[ADD[ADD[y][P[i]]][P[i]]] = 1; }
                    rec(d + 1, ns);
                }
            };
            char sp[81]; memset(sp, 0, 81); sp[0] = 1;
            if (r == 0) nb = 1; else rec(0, sp);
            if (nb % st != 0) { printf("NONINTEGER nb=%lld stab=%d size=%d\n", nb, st, s); }
            fromcensus[r][s] += nb / st;
        }
        fclose(f);
    }
    // DFS counts
    static long long dfs[5][21];
    memset(dfs, 0, sizeof dfs);
    for (int r = 1; r <= 4; r++) {
        int npts = 1; for (int i = 0; i < r; i++) npts *= 3;  // points of F_3^r are 0..3^r-1
        int E[4] = {1, 3, 9, 27};
        std::vector<int> base(E, E + r);
        // initial S0 = {0} u basis ; check cap
        M81 forb; forb.set(0);
        std::vector<int> S0 = {0};
        bool ok = true;
        for (int b : base) {
            if (forb.get(b)) ok = false;
            for (int y : S0) forb.set(NEG[ADD[b][y]]);
            forb.set(b); S0.push_back(b);
        }
        if (!ok) { printf("basis not cap?\n"); continue; }
        // other points: 1..npts-1 excluding basis
        std::vector<int> others;
        for (int x = 1; x < npts; x++) if (std::find(base.begin(), base.end(), x) == base.end()) others.push_back(x);
        int no = others.size();
        long long tot[21] = {0};
        tot[r]++;  // the basis itself
#pragma omp parallel
        {
            long long loc[21] = {0};
#pragma omp for schedule(dynamic, 1)
            for (int first = 0; first < no; first++) {
                if (forb.get(others[first])) continue;
                // iterative DFS
                struct Fr { M81 forb; int next; };
                std::vector<int> S = S0;
                std::vector<Fr> st;
                M81 f2 = forb;
                int x = others[first];
                for (int y : S) f2.set(NEG[ADD[x][y]]);
                f2.set(x); S.push_back(x);
                loc[S.size() - 1]++;
                st.push_back({f2, first + 1});
                while (!st.empty()) {
                    Fr& top = st.back();
                    int i = top.next;
                    while (i < no && top.forb.get(others[i])) i++;
                    if (i >= no) { st.pop_back(); S.pop_back(); continue; }
                    top.next = i + 1;
                    int z = others[i];
                    M81 nf = top.forb;
                    for (int y : S) nf.set(NEG[ADD[z][y]]);
                    nf.set(z); S.push_back(z);
                    loc[S.size() - 1]++;
                    st.push_back({nf, i + 1});
                }
            }
#pragma omp critical
            for (int i = 0; i < 21; i++) tot[i] += loc[i];
        }
        for (int s = 0; s <= 20; s++) dfs[r][s] = tot[s];
    }
    int bad = 0;
    for (int r = 1; r <= 4; r++)
        for (int s = 0; s <= 20; s++) {
            if (fromcensus[r][s] == 0 && dfs[r][s] == 0) continue;
            printf("rank %d size %2d: census-sum %14lld  dfs %14lld  %s\n", r, s, fromcensus[r][s], dfs[r][s],
                   fromcensus[r][s] == dfs[r][s] ? "OK" : "MISMATCH");
            if (fromcensus[r][s] != dfs[r][s]) bad++;
        }
    printf(bad ? "CENSUS CHECK FAILED\n" : "CENSUS CHECK PASSED\n");
}
