#!/bin/zsh
# Feasibility measurement: elaboration and kernel cost of a generated certificate.
#   measure.sh RULE "N1 N2 ..." SCRATCHDIR
# Runs the Lean binary directly (not through lake) so /usr/bin/time reports the Lean process itself.
# For each N: the data file without the check (elaboration only), then with `decide +kernel`.
# Kernel cost = difference of the two CPU times. Run from the package root after
# `lake build ConjectureProofs.Combinators.Min.Cert`.
RULE=$1; NS=$2; OUT=$3
HERE=${0:A:h}
export LEAN_PATH=$(lake env printenv LEAN_PATH)
LEAN=$(lake env which lean)
for n in ${=NS}; do
  python3 $HERE/gen_wn.py $RULE $n $OUT/S${RULE}N$n.lean > $OUT/S${RULE}N$n.stats
  python3 $HERE/gen_wn.py $RULE $n $OUT/S${RULE}N${n}_nc.lean SoleCombinator.Min.Data.S${RULE}N$n --no-check > /dev/null
  echo "== S$RULE N=$n $(cat $OUT/S${RULE}N$n.stats) bytes=$(wc -c < $OUT/S${RULE}N$n.lean)"
  for f in S${RULE}N${n}_nc S${RULE}N$n; do
    /usr/bin/time -l $LEAN $OUT/$f.lean > $OUT/$f.out 2> $OUT/$f.time
    echo "  [$f] exit=$? $(egrep 'error' $OUT/$f.out | head -2) $(egrep 'real|maximum resident|peak memory' $OUT/$f.time | tr -s ' ' | tr '\n' ' ')"
  done
done
