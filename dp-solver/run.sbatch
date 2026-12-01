#!/bin/bash
#SBATCH -J bridge-bench-h200
#SBATCH -p ice-gpu
#SBATCH -N 1 --gres=gpu:h200:8 -c 64 --mem=0
#SBATCH -t 0:30:00
#SBATCH -o %x-%j.out
#SBATCH --exclude=atl1-1-03-014-9-0,atl1-1-03-015-23-0,atl1-1-03-014-16-0
# Benchmarks Stages 1-5 on the 8x H200 cluster node and saves results in results/<job id>/.
# Submit after build.sbatch finishes:
#   cd ~/bridge_bench && sbatch run.sbatch
set -euo pipefail
unset NVIDIA_VISIBLE_DEVICES
export PATH="/usr/bin:/usr/local/bin:/usr/sbin:/sbin:$PATH"
export XDG_RUNTIME_DIR="/tmp/run-$(id -u)"; mkdir -p "$XDG_RUNTIME_DIR"; chmod 700 "$XDG_RUNTIME_DIR"

TAR=${TAR:-$HOME/scratch/bridge/bridge_bench.tar}
OUT=$SLURM_SUBMIT_DIR/results/$SLURM_JOB_ID
mkdir -p "$OUT"

echo "node $(hostname -s) job $SLURM_JOB_ID start $(date -Is)" | tee "$OUT/job.txt"
lscpu | grep -E 'Model name|CPU\(s\)|Thread|Core' | tee -a "$OUT/job.txt" || true
nvidia-smi --query-gpu=index,name,memory.total,temperature.gpu,clocks.max.sm --format=csv | tee -a "$OUT/job.txt"
free -g | tee -a "$OUT/job.txt"

IMG=$(podman load -q -i "$TAR" | sed -n 's/^Loaded image[^:]*: //p' | tail -1)

run_step() {
  local name="$1"; shift
  local t0; t0=$(date +%s)
  podman run --rm --gpus all --security-opt=label=disable "$IMG" "$@" 2>&1 | tee "$OUT/$name.txt"
  echo "wall $(( $(date +%s) - t0 )) s" | tee -a "$OUT/$name.txt"
}

run_step stage1 cluster_bench_cpu 1 11 120
run_step stage2 cluster_tensor_cuda
run_step stage3 cluster_bench_cpu 3 12 120
run_step stage4 cluster_bench_cpu 4 18 120
run_step stage5_n10 canonical_cuda 10

echo "done $(date -Is)" | tee -a "$OUT/job.txt"
