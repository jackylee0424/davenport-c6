// Canonical form of a weighted pointed cap (support S, doubled subset D)
// under GL_4(F_3).  Same principle as census.cpp: minimum over an
// equivariant family of ordered bases (drawn from S) of the image pair
// (image of S, image of D).  Multiplicity enters the point invariant.
#pragma once
#include "f3.h"

struct WForm {
    M81 s, d;
    bool operator<(const WForm& o) const { return s == o.s ? d < o.d : s < o.s; }
    bool operator==(const WForm& o) const { return s == o.s && d == o.d; }
};
struct WFormHash {
    size_t operator()(const WForm& w) const {
        M81Hash h;
        return h(w.s) * 31 + h(w.d) * 0x9E3779B97F4A7C15ULL;
    }
};

struct WCanonizer {
    int mult[81];
    std::vector<int> P;
    uint64_t inv[81];
    int r;
    WForm best; int ties; bool have;
    int chosen[4];

    uint64_t code(int x, int b) {
        return (uint64_t)mult[ADD[x][b]] + 3 * mult[SUB[x][b]] + 9 * mult[SUB[b][x]];
    }
    void evaluate(int k) {
        int pos[81];
        int n = 1, vals[81], coef[81];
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
        WForm m;
        for (int x : P) {
            if (pos[x] < 0) { fprintf(stderr, "span error\n"); exit(1); }
            m.s.set(pos[x]);
            if (mult[x] == 2) m.d.set(pos[x]);
        }
        if (!have || m < best) { best = m; ties = 1; have = true; }
        else if (m == best) ties++;
    }
    void rec(int k, const bool* span) {
        if (k == r) { evaluate(k); return; }
        uint64_t bestkey = ~0ULL;
        int cand[81], nc = 0;
        for (int x : P) {
            if (span[x]) continue;
            uint64_t key = inv[x] * 8192;
            for (int j = 0; j < k; j++) key += code(x, chosen[j]) << (5 * j);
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
    // seq: multiset of nonzero points, each multiplicity <= 2
    WForm run(const int* seq, int len, int* rank_out = nullptr, int* stab_out = nullptr) {
        memset(mult, 0, sizeof mult);
        P.clear();
        for (int i = 0; i < len; i++) { if (mult[seq[i]]++ == 0) P.push_back(seq[i]); }
        for (int x : P) if (mult[x] > 2 || x == 0) { fprintf(stderr, "wcanon: multiplicity >2 or zero\n"); exit(1); }
        std::sort(P.begin(), P.end());
        bool span[81]; memset(span, 0, sizeof span); span[0] = 1;
        r = 0;
        for (int x : P) if (!span[x]) {
            bool ns[81]; memset(ns, 0, sizeof ns);
            for (int y = 0; y < 81; y++) if (span[y]) { ns[y] = 1; ns[ADD[y][x]] = 1; ns[ADD[ADD[y][x]][x]] = 1; }
            memcpy(span, ns, sizeof span); r++;
        }
        int s = P.size();
        for (int a = 0; a < s; a++) {
            int x = P[a];
            uint64_t c1 = 0, c2 = 0, c3 = 0;
            for (int b = 0; b < s; b++) if (b != a) {
                int y = P[b];
                c1 += mult[ADD[x][y]] * mult[y];
                c2 += mult[SUB[x][y]] * mult[y];
            }
            for (int b = 0; b < s; b++) if (b != a)
                for (int c = b + 1; c < s; c++) if (c != a) {
                    int w = NEG[ADD[ADD[x][P[b]]][P[c]]];
                    if (mult[w] && w != x && w != P[b] && w != P[c]) c3 += mult[w] * mult[P[b]] * mult[P[c]];
                }
            inv[x] = mult[x] + 4 * (c1 + 128 * c2 + 16384 * c3);
        }
        have = false; ties = 0;
        bool sp0[81]; memset(sp0, 0, sizeof sp0); sp0[0] = 1;
        rec(0, sp0);
        if (rank_out) *rank_out = r;
        if (stab_out) *stab_out = ties;
        return best;
    }
};
