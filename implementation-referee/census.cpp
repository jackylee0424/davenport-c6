// Orbit census of pointed caps in F_3^4 under GL_4(F_3).
// A pointed cap is a set S of nonzero points such that S u {0} has no three
// distinct collinear points.  All ranks are included.
// Canonical form: minimum, over an equivariant family of ordered bases
// (b_1..b_r) of span(S) drawn from S, of the image of S under the linear map
// b_i -> e_i, as an 81-bit mask.  |Stab(S)| = number of minimising bases.
// Output: caps-<s>.bin, records {uint64 lo, uint64 hi, int32 rank, int32 stab}.
#include "f3.h"
#include <unordered_set>
#include <omp.h>
#include <chrono>

struct Canon { M81 form; int rank; int stab; };

struct Canonizer {
    bool inS[81];
    std::vector<int> P;
    uint64_t inv[81];
    int r;
    M81 best; int ties; bool have;
    int chosen[4];

    uint64_t code(int x, int b) {
        return (uint64_t)inS[ADD[x][b]] + 2 * inS[SUB[x][b]] + 4 * inS[SUB[b][x]];
    }
    void evaluate(int k) {
        // coordinates: pos[sum c_i b_i] = sum c_i 3^i
        int pos[81];
        int n = 1;
        static thread_local int vals[81], coef[81];
        vals[0] = 0; coef[0] = 0;
        int pw = 1;
        for (int i = 0; i < k; i++) {
            for (int j = 0; j < n; j++) {
                vals[n + j] = ADD[vals[j]][chosen[i]];
                coef[n + j] = coef[j] + pw;
                vals[2 * n + j] = ADD[vals[n + j]][chosen[i]];
                coef[2 * n + j] = coef[j] + 2 * pw;
            }
            n *= 3; pw *= 3;
        }
        for (int i = 0; i < 81; i++) pos[i] = -1;
        for (int j = 0; j < n; j++) pos[vals[j]] = coef[j];
        M81 m;
        for (int x : P) { if (pos[x] < 0) { fprintf(stderr, "span error\n"); exit(1); } m.set(pos[x]); }
        if (!have || m < best) { best = m; ties = 1; have = true; }
        else if (m == best) ties++;
    }
    void rec(int k, const bool* span) {
        if (k == r) { evaluate(k); return; }
        // candidates outside span with minimal key
        uint64_t bestkey = ~0ULL;
        int cand[81], nc = 0;
        for (int x : P) {
            if (span[x]) continue;
            uint64_t key = inv[x] * 4096;
            for (int j = 0; j < k; j++) key += code(x, chosen[j]) << (3 * j);
            if (key < bestkey) { bestkey = key; nc = 0; }
            if (key == bestkey) cand[nc++] = x;
        }
        for (int c = 0; c < nc; c++) {
            int b = cand[c];
            chosen[k] = b;
            bool ns[81];
            memset(ns, 0, sizeof ns);
            for (int y = 0; y < 81; y++) if (span[y]) { ns[y] = 1; ns[ADD[y][b]] = 1; ns[ADD[ADD[y][b]][b]] = 1; }
            rec(k + 1, ns);
        }
    }
    Canon run(const std::vector<int>& pts) {
        P = pts;
        memset(inS, 0, sizeof inS);
        for (int x : P) inS[x] = 1;
        // rank
        bool span[81]; memset(span, 0, sizeof span); span[0] = 1;
        r = 0;
        for (int x : P) if (!span[x]) {
            bool ns[81]; memset(ns, 0, sizeof ns);
            for (int y = 0; y < 81; y++) if (span[y]) { ns[y] = 1; ns[ADD[y][x]] = 1; ns[ADD[ADD[y][x]][x]] = 1; }
            memcpy(span, ns, sizeof span); r++;
        }
        // invariants
        int s = P.size();
        for (int a = 0; a < s; a++) {
            int x = P[a];
            uint64_t c1 = 0, c2 = 0, c3 = 0;
            for (int b = 0; b < s; b++) if (b != a) {
                int y = P[b];
                c1 += inS[ADD[x][y]];
                c2 += inS[SUB[x][y]];
            }
            for (int b = 0; b < s; b++) if (b != a)
                for (int c = b + 1; c < s; c++) if (c != a) {
                    int w = NEG[ADD[ADD[x][P[b]]][P[c]]];
                    if (inS[w] && w != x && w != P[b] && w != P[c]) c3++;
                }
            inv[x] = c1 + 64 * c2 + 4096 * c3;
        }
        have = false; ties = 0;
        bool sp0[81]; memset(sp0, 0, sizeof sp0); sp0[0] = 1;
        rec(0, sp0);
        return Canon{best, r, ties};
    }
};

int main(int argc, char** argv) {
    f3_init();
    int maxs = argc > 1 ? atoi(argv[1]) : 19;
    int maxrank = argc > 2 ? atoi(argv[2]) : 4;  // restrict to rank <= maxrank
    const char* outdir = argc > 3 ? argv[3] : ".";
    std::vector<M81> level = {M81()};
    for (int s = 0; s <= maxs; s++) {
        auto t0 = std::chrono::steady_clock::now();
        // compute stabilisers/ranks of this level and write
        int n = level.size();
        std::vector<Canon> info(n);
        std::vector<std::vector<M81>> next(omp_get_max_threads());
#pragma omp parallel
        {
            Canonizer C;
            int tid = omp_get_thread_num();
#pragma omp for schedule(dynamic, 16)
            for (int i = 0; i < n; i++) {
                std::vector<int> pts = level[i].pts();
                info[i] = C.run(pts);
                if (!(info[i].form == level[i])) { fprintf(stderr, "non-idempotent canon\n"); exit(1); }
                if (s == maxs) continue;
                bool bad[81]; memset(bad, 0, sizeof bad);
                std::vector<int> S0 = pts; S0.push_back(0);
                for (int y : S0) bad[y] = 1;
                for (size_t a = 0; a < S0.size(); a++)
                    for (size_t b = a + 1; b < S0.size(); b++) bad[NEG[ADD[S0[a]][S0[b]]]] = 1;
                for (int x = 1; x < 81; x++) if (!bad[x]) {
                    std::vector<int> q = pts; q.push_back(x);
                    Canon c = C.run(q);
                    if (c.rank <= maxrank) next[tid].push_back(c.form);
                }
            }
        }
        char fn[512]; snprintf(fn, sizeof fn, "%s/caps-%d.bin", outdir, s);
        FILE* f = fopen(fn, "wb");
        long long byrank[5] = {0}; double orbsum = 0;
        for (int i = 0; i < n; i++) {
            fwrite(&level[i].lo, 8, 1, f); fwrite(&level[i].hi, 8, 1, f);
            int32_t rr = info[i].rank, st = info[i].stab;
            fwrite(&rr, 4, 1, f); fwrite(&st, 4, 1, f);
            byrank[rr]++;
        }
        fclose(f);
        std::vector<M81> all;
        for (auto& v : next) { all.insert(all.end(), v.begin(), v.end()); v.clear(); v.shrink_to_fit(); }
        std::sort(all.begin(), all.end());
        all.erase(std::unique(all.begin(), all.end()), all.end());
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("size %2d: %8d orbits (rank0..4: %lld %lld %lld %lld %lld)  %.2fs\n", s, n,
               byrank[0], byrank[1], byrank[2], byrank[3], byrank[4], dt);
        fflush(stdout);
        level.swap(all);
        if (level.empty()) break;
    }
}
