#!/bin/bash
#SBATCH -J whist-enum
#SBATCH -p ice-cpu,ice-bw-cpu
#SBATCH -c 24 --mem=4G -t 10:00:00
#SBATCH --array=1-43
#SBATCH -o logs/%x-%A_%a.out
# Exact enumeration of all deals for n = 17..23 via Wästlund's formula (whist.cpp).
# Each array task runs one line of tasks.txt. Submit from a directory holding the
# compiled ./whist, tasks.txt and logs/.
set -euo pipefail
cd "$SLURM_SUBMIT_DIR"
ARGS=$(sed -n "${SLURM_ARRAY_TASK_ID}p" tasks.txt)
export OMP_NUM_THREADS=$SLURM_CPUS_PER_TASK
echo "task $SLURM_ARRAY_TASK_ID on $(hostname): $ARGS"
./whist $ARGS
