#!/usr/bin/env bash
# Astra implementation (Codex, gpt-6.2-astra). Needs g++ (C++17), python3 with numpy.
# Sequential, isolated replay. Supplied routing hints only choose which
# concrete remainder to check and cannot cause a candidate to be rejected.
set -euo pipefail
lane_dir=$(cd -- "$(dirname -- "$0")" && pwd)
out_dir=${1:-"$lane_dir/replay-rank4"}
mkdir -p -- "$out_dir"
cd -- "$out_dir"
py=python3
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for name in capsweep caporbits verify_caps crosscore prime_orbits atom16_low atomcaps atomsieve xorwalsh cover_witnesses core_walsh fast_cores polycover; do
    g++ -O3 -std=c++17 -march=native "$lane_dir/$name.cpp" -o "$name"
done
./caporbits 20 > caporbits.log
./verify_caps > verify-caps.log
test "$(tail -1 verify-caps.log)" = PASS
"$py" "$lane_dir/small_caps.py" > small-caps.log
grep -Eq 'dimension 3 max_points_including_origin 9 ' small-caps.log
# The compact H(2,4) route classifies short ternary zeros first.
./crosscore crosscore.dat > crosscore.log
./prime_orbits 4 < crosscore.dat > core-all.reps 2> core-orbits.log
test "$(wc -l < core-all.reps)" -eq 21
"$py" "$lane_dir/cross_triple.py" > cross-triple.log
grep -Eq 'saturated_classes 21 .* three_term_lifts 0 ' cross-triple.log
for t in {8..16}; do
    ./atomcaps 16 "$t" > "atomcap-16-$t.log"
    ./atomsieve 16 "$t" 1 unused > "atomtest-16-$t.log"
    grep -Eq '^length 16 .* retained 0 ' "atomtest-16-$t.log"
done
./atom16_low > atom16-low.log
grep -Eq 'total_zero_atoms 18 genuine_atoms 0' atom16-low.log
# This optional extra sweep avoids the short-zero classification completely.
if test "${UNPRUNED_H2:-0}" = 1; then
    ./capsweep 0 86400 cross24.dat > cross24.log
    grep -Eq '^done profiles 84 .* leaves 0 ' cross24.log
fi

# H(3,4): total-zero 19-term atoms. Lower-dimensional 15-term
# contractions are kept by atomsieve and therefore need no classification.
for t in {8..15}; do
    ./atomcaps 15 "$t" > "atomcap-15-$t.log"
    ./atomsieve 15 "$t" 1 unused > "atomtest-15-$t.log"
done
cat atomtest-15-*.sig > atom15-full.sig
for t in {10..19}; do
    ./atomcaps 19 "$t" > "atomcap-19-$t.log"
    ./atomsieve 19 "$t" 0 atom15-full.sig > "atomtest-19-$t.log"
    "$py" "$lane_dir/atom_xor_input.py" 19 "$t" atomtest-19 > "alternate19-$t.input"
    ./fast_cores 18 "alternate19-$t.input" 0 "fast19-$t.positive" > "fast19-$t.log"
    test ! -s "fast19-$t.positive"
    if test "${FULL_WALSH:-0}" = 1; then
        ./xorwalsh 3 1000000000 "alternate19-$t.input" > "alternate19-$t.log"
        grep -Eq '^done [0-9]+ positive 0 capped 0 ' "alternate19-$t.log"
    fi
done

# H(4,4): enumerate actual four-term deletions and explicitly transform
# the chosen 18-point remainders. Check every selected remainder anew.
./cover_witnesses "$lane_dir/cover-routing.sig" > cover-witnesses.log
./fast_cores 17 cover-core18.bin 0 cover-fast.positive > cover-fast.log
test ! -s cover-fast.positive
if test "${FULL_WALSH:-0}" = 1; then
    ./core_walsh 0 1 1000000000 > cover-walsh.log
    test ! -s cover-walsh-0.dat
fi
"$py" "$lane_dir/atom_poly.py" cover-exception > cover-final.log
test ! -s cover-exception-poly-survivors.dat
"$py" - <<'PY'
from pathlib import Path
import re
def records(name):
    return Path(name).read_text().splitlines()
counts=[]
for row in records('cover-witnesses.log'):
    if row.startswith('pass 2 '):
        a=row.split();counts.append((int(a[a.index('total_zero')+1]),int(a[a.index('assigned')+1])))
assert len(counts)==9
total=sum(n for n,_ in counts);assigned=sum(k for _,k in counts)
assert total==2203688 and total-assigned==1
cores=Path('cover-core18.bin').stat().st_size//18
assert cores==236453
line=records('cover-fast.log')[-1].split()
assert int(line[line.index('tested')+1])==cores and int(line[line.index('positive')+1])==0
assert re.match(r'done 1 certified 1 unresolved 0 ',records('cover-final.log')[-1])
assert sum(int(records('fast19-'+str(t)+'.log')[-1].split()[3]) for t in range(10,20))==37218
assert sum(int(records('atomtest-16-'+str(t)+'.log')[-1].split()[5]) for t in range(8,17))==407938
print('Upper computation passed for the 22-term atom in C6^4.')
PY
"$py" "$lane_dir/../witnesses/check_zero_sum_free.py" "$lane_dir/../witnesses/C6^4-length20.json" | tee basis.log
grep -q '^ZERO_SUM_FREE' basis.log
echo 'Upper bound and lower witness passed. D(C6^4) = 21.'
