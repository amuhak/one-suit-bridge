#!/bin/bash
# n=21, n=22 whole; n=23 in the same 32 slices as the cluster job (for slice-by-slice cross-checks).
# Usage: ./run_gpu.sh | tee ../results/gpu_n21-23.txt
cd "$(dirname "$0")"
./whist_gpu.exe part 21 0 1
./whist_gpu.exe part 22 0 1
for i in $(seq 0 31); do ./whist_gpu.exe part 23 $i 32; done
echo DONE
