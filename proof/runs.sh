#!/bin/sh
# Reproduces proof/data/*.txt. 8 threads; each run < ~1 min.
cd "$(dirname "$0")"
export OMP_NUM_THREADS=8
for n in $(seq 1 17); do ./mc.exe exact $n; done > data/exact.txt
for n in 20 21 30 31 50 51 100 101 200 201 500 501 1000 1001 2000 2001 5000 5001 10000; do
  M=$(( 16000000000 / n )); ./mc.exe sample $n $M $n
done > data/sample.txt
