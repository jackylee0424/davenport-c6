#!/usr/bin/env bash
# Replay of the referee implementation: D(C3^2+C6^2)=15, D(C3+C6^3)=18, D(C6^4)=21.
# Needs g++ (C++17, OpenMP) and python3 (standard library). About 10-15 min on 8 cores.
# Usage: ./run.sh [THREADS]
set -euo pipefail
cd -- "$(dirname -- "$0")"
export OMP_NUM_THREADS=${1:-8}
mkdir -p bin data cat logs
for p in census capcount canontest atoms; do
    g++ -std=c++17 -O3 -march=native -fopenmp "$p.cpp" -o "bin/$p"
done
t() { echo "+ $*"; /usr/bin/env time -f 'elapsed %e s' "$@"; }

# 1. Pointed caps in F_3^4 up to GL_4(F_3), and a symmetry-free completeness check.
t bin/census 19 4 data > logs/census.log
t bin/capcount data > logs/capcount.log
grep -q 'CENSUS CHECK PASSED' logs/capcount.log
t bin/canontest > logs/canontest.log

# 2. Minimal zero-sum sequences (atoms) level by level, H(p,4) = C2^p + C3^4.
#    No atom of length L in G  <=>  D(G) <= L - 1.
t bin/atoms cap 10 0 4 data cat/K10_0.bin > logs/L10_p0.log            # D(C3^4) = 9
for L in 10 11 12 13 14; do t bin/atoms cap $L 1 4 data cat/K${L}_1.bin > logs/L${L}_p1.log; done
t bin/atoms cap 14 2 4 data cat/K14_2.bin cat/K10_1.bin > logs/L14_p2.log
t bin/atoms cap 15 2 4 data cat/K15_2.bin cat/K11_1.bin > logs/L15_p2.log
t bin/atoms cap 16 2 4 data cat/K16_2.bin cat/K12_1.bin > logs/L16_p2.log   # H(2,4): no 16-atom
t bin/atoms triple cat/K13_1.bin - > logs/L16_p2_triple.log
t bin/atoms cap 19 3 4 data cat/K19_3.bin cat/K15_2.bin > logs/L19_p3.log   # H(3,4): no 19-atom
t bin/atoms cap 18 3 4 data cat/K18_3.bin cat/K14_2.bin 200000000 > logs/L18_p3.log
t bin/atoms cap 22 4 4 data cat/K22_4.bin cat/K18_3.bin 200000000 > logs/L22_p4.log  # C6^4: no 22-atom

# 3. The one 22-term ternary pattern that survives contractions, excluded two more ways.
t bin/atoms list 22 4 final_atom_deletions.txt cat/K18_3.bin 1 > logs/final-atom-poly4.log
t bin/atoms blocks 22 4 final_atom.txt 4 6 > logs/final-atom-blocks.log
NOGUIDE=1 t bin/atoms list 17 3 final_atom_rem5.txt - > logs/final-atom-rem5.log
t python3 -I paritycheck.py ../certificate/12-2794-2043.cert 1 1 3 3 4 9 9 10 10 12 12 13 13 27 27 28 28 30 30 31 31 40 > logs/paritycheck.log
grep -q 'CERTIFICATE VALID' logs/paritycheck.log

# 4. Assertions.
for f in L10_p0 L16_p2 L19_p3 L22_p4; do
    grep -q '^TOTAL:.* ATOM=0 UNRESOLVED=0' logs/$f.log || grep -q 'catalogue: 0 distinct' logs/$f.log || { echo "FAIL $f"; exit 1; }
done
grep -q '^TOTAL: presentations 174180816  zero-total 2203688 ' logs/L22_p4.log
grep -q 'UNRESOLVED = 0' logs/L16_p2_triple.log
echo "PASS: no minimal zero-sum sequence of length 16 in C3^2+C6^2, 19 in C3+C6^3, 22 in C6^4."
echo "      With the witnesses in ../witnesses: D(C3^2+C6^2)=15, D(C3+C6^3)=18, D(C6^4)=21."
