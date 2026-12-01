#!/bin/bash
#SBATCH -J bridge-bench-build
#SBATCH -p ice-cpu
#SBATCH -c 8 --mem=16G -t 0:30:00
#SBATCH -o %x-%j.out
# Builds the benchmark container on a CPU node and saves it as a tar in scratch.
# Submit from the directory containing Dockerfile and source files:
#   cd ~/bridge_bench && sbatch build.sbatch
set -euo pipefail
unset NVIDIA_VISIBLE_DEVICES
export PATH="/usr/bin:/usr/local/bin:/usr/sbin:/sbin:$PATH"
export XDG_RUNTIME_DIR="/tmp/run-$(id -u)"; mkdir -p "$XDG_RUNTIME_DIR"; chmod 700 "$XDG_RUNTIME_DIR"

cd "$SLURM_SUBMIT_DIR"
TAR=${TAR:-$HOME/scratch/bridge/bridge_bench.tar}
TAG=localhost/bridge-bench:latest

echo "build on $(hostname) $(date -Is)"
podman build --pull=missing -f Dockerfile -t "$TAG" .
mkdir -p "$(dirname "$TAR")"
podman save -o "$TAR.tmp" "$TAG"
mv "$TAR.tmp" "$TAR"
ls -lh "$TAR"
echo "done $(date -Is)"
