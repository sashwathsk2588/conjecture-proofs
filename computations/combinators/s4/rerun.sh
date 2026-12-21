#!/bin/sh
# Rebuild and rerun everything (about 15 minutes, peak RSS about 11 GB for the max-tier evals). Run from this directory.
set -e
clang++ -O2 -std=c++17 -o s4 s4.cpp
mkdir -p logs
# 1. cross-check against the Python script (sizes <= 13): compare per-size 'distinct normal forms' and 'largest nf'
./s4 enum 13 200000 logs/enum13 100000000 30000000 > logs/enum13.log
python3 ../nf_search.py 13 200000 | grep '^  S4' > python_check13.log
# 2. exhaustive enumeration to 16 leaves, per-pair budget 200000 steps; over-budget pairs go to logs/enum16_b200k_over.log
./s4 enum 16 200000 logs/enum16_b200k 500000000 120000000 > logs/enum16_b200k.log
# 3. the six 14/15-leaf over-budget sources at the max tier (600M nodes, 170M memo entries)
grep -o 'src=.*' logs/enum16_b200k_over.log | sed 's/^src=//' | head -6 > over_sources.txt   # same six as enum15
for k in 1 2 3 4 5 6; do S4_VERBOSE=1 ./s4 eval "$(sed -n ${k}p over_sources.txt | tr -d ' ')" 40000000000 1100 600000000 170000000 > logs/eval_src${k}_max.log; done
# 4. all 53 over-budget sources (14, 15, 16 leaves) at the 134M-node tier
python3 run_over.py logs/enum16_b200k_over.log 134000000 40000000 120 4 > logs/over16_tier134M.log
# 5. growth diagnostics for source 1 (stack series: S4_SERIES samples of the in-progress stack)
S4_SERIES=3000 ./s4 eval "$(sed -n 1p over_sources.txt | tr -d ' ')" 40000000000 600 80000000 24000000 > logs/eval_src1_80M_series.log; mv stack_series.tsv logs/stack_series_80Mnodes.tsv
# 6. independent plain-rewriting check of the normalising prefixes (12 and 13 leaves; expect 79 and 2264 leaves)
python3 check_plain.py "XXX(XXX)XXXXXX"; python3 check_plain.py "XXX(XXX)XXXXXXX"
