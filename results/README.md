# Enumeration results

Every total matches the DP solver in `../dp-solver/` exactly. S̄ₙ = sumS / C(2n, n).

| n | deals | sumS | S̄ₙ | Source |
|---|---|---|---|---|
| 1–20 | | | | `cluster_cpu_n1-20_n21half.txt` (`enumerate/whist.cpp`, PACE CPU) |
| 21 | 538,257,874,440 | −226,186,736,860 | −0.420220… | `gpu_n21-23.txt` (RTX 3090, 158 s) |
| 22 | 2,104,098,963,720 | −911,443,374,172 | −0.433175… | `gpu_n21-23.txt` (RTX 3090, 640 s) |
| 23 | 8,233,430,727,600 | −3,497,108,971,980 | −109353001/257455620 = −0.424745… | `gpu_n21-23.txt`, 32 slices (RTX 3090, about 50 min) |

`cluster_amd_n23_slices0-4.txt` reruns n = 23 slices 0–4 on the cluster's AMD-hosted GPUs. Every field matches the 3090 slice for slice.

In every full enumeration, sumS = −cost, where cost counts the deals in which the lead costs a trick (`lean/Whist/Averaging.lean`).
