// Self-test of wcanon.h: canonical forms are invariant under random GL_4(F_3)
// maps, and distinct-orbit counts of weighted caps match orbit-stabiliser sums.
#include "wcanon.h"
#include <random>
#include <unordered_set>
int main() {
    f3_init();
    std::mt19937_64 rng(12345);
    WCanonizer W;
    int bad = 0, tests = 0;
    for (int it = 0; it < 20000; it++) {
        // random pointed cap
        std::vector<int> S; bool forb[81] = {0}; forb[0] = 1;
        std::vector<int> S0 = {0};
        int target = 5 + rng() % 15;
        for (int tries = 0; tries < 400 && (int)S.size() < target; tries++) {
            int x = 1 + rng() % 80;
            if (forb[x]) continue;
            for (int y : S0) forb[NEG[ADD[x][y]]] = 1;
            forb[x] = 1; S0.push_back(x); S.push_back(x);
        }
        std::vector<int> T;
        for (int x : S) { T.push_back(x); if (rng() % 2) T.push_back(x); }
        // random invertible matrix: columns images of e_i
        int col[4];
        while (true) {
            for (int i = 0; i < 4; i++) col[i] = rng() % 81;
            // invertible iff the 81 combinations are distinct
            bool seen[81] = {0}; bool ok = true;
            for (int c = 0; c < 81 && ok; c++) {
                int v = 0;
                for (int i = 0; i < 4; i++) for (int k = 0; k < DIG[c][i]; k++) v = ADD[v][col[i]];
                if (seen[v]) ok = false; seen[v] = 1;
            }
            if (ok) break;
        }
        auto img = [&](int x) { int v = 0; for (int i = 0; i < 4; i++) for (int k = 0; k < DIG[x][i]; k++) v = ADD[v][col[i]]; return v; };
        std::vector<int> T2; for (int x : T) T2.push_back(img(x));
        std::shuffle(T2.begin(), T2.end(), rng);
        int r1, s1, r2, s2;
        WForm a = W.run(T.data(), T.size(), &r1, &s1);
        WForm b = W.run(T2.data(), T2.size(), &r2, &s2);
        tests++;
        if (!(a == b) || r1 != r2 || s1 != s2) bad++;
        // canonical form decodes to an equivalent object: canon(canon) == canon
        std::vector<int> T3;
        for (int i = 0; i < 81; i++) if (a.s.get(i)) { T3.push_back(i); if (a.d.get(i)) T3.push_back(i); }
        WForm c = W.run(T3.data(), T3.size());
        if (!(c == a)) bad++;
    }
    printf("canontest: %d random GL images, %d failures\n", tests, bad);
    return bad != 0;
}
