// Shared F_3^4 arithmetic for the Opus referee programs.
// A point of F_3^4 is an integer 0..80 = d0 + 3 d1 + 9 d2 + 27 d3 (d0 least significant).
// Written from the mathematics only (blind to the Astra sources).
#pragma once
#include <cstdint>
#include <cstring>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <algorithm>

static int ADD[81][81], NEG[81], SUB[81][81], DIG[81][4];

static void f3_init() {
    for (int x = 0; x < 81; x++) {
        int t = x;
        for (int k = 0; k < 4; k++) { DIG[x][k] = t % 3; t /= 3; }
    }
    for (int x = 0; x < 81; x++) {
        int n = 0, m = 1;
        for (int k = 0; k < 4; k++) { n += ((3 - DIG[x][k]) % 3) * m; m *= 3; }
        NEG[x] = n;
    }
    for (int x = 0; x < 81; x++)
        for (int y = 0; y < 81; y++) {
            int s = 0, m = 1;
            for (int k = 0; k < 4; k++) { s += ((DIG[x][k] + DIG[y][k]) % 3) * m; m *= 3; }
            ADD[x][y] = s;
        }
    for (int x = 0; x < 81; x++)
        for (int y = 0; y < 81; y++) SUB[x][y] = ADD[x][NEG[y]];
}

struct M81 {
    uint64_t lo = 0, hi = 0;
    void set(int i) { if (i < 64) lo |= 1ULL << i; else hi |= 1ULL << (i - 64); }
    bool get(int i) const { return i < 64 ? (lo >> i) & 1 : (hi >> (i - 64)) & 1; }
    bool operator<(const M81& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
    bool operator==(const M81& o) const { return hi == o.hi && lo == o.lo; }
    int count() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    std::vector<int> pts() const {
        std::vector<int> v;
        for (int i = 0; i < 81; i++) if (get(i)) v.push_back(i);
        return v;
    }
};
struct M81Hash {
    size_t operator()(const M81& m) const {
        uint64_t h = m.lo * 0x9E3779B97F4A7C15ULL ^ (m.hi + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL;
        return (size_t)(h ^ (h >> 31));
    }
};
