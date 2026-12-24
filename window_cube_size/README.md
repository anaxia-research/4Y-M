# Cube size needed by the zero-flux window criterion

Supports Remark 30.24 ("the size of the cube that the criterion needs") of
*The Yang–Mills Mass Gap at One Physical Scale*.

Bhattacharjee's zero-flux window criterion (Theorem `yi:thm:global`) closes the SU(2) window
0.47387 < β_W < 2/3 on [0, b] if, for one cube size T, the zero-flux excitation sum satisfies
sup X⁰(T; β) ≤ c − δ_σ(T; b), with c = 1/4160 below the fixed point x_c.

`tmin.py` finds, in 40-digit arithmetic, the smallest T with δ_σ(T; b) ≤ c/2.

| b | α = 3b/2 | T_min | T_min⁴ | bound needed on X⁰ |
|---|---|---|---|---|
| 0.47388 | 0.711 | 93 | 7.5e7 | 1.51e-4 |
| 0.5 | 0.75 | 114 | 1.7e8 | 1.48e-4 |
| 0.6 | 0.90 | 371 | 1.9e10 | 1.31e-4 |
| 0.65 | 0.975 | 1902 | 1.3e13 | 1.23e-4 |
| 0.666 | 0.999 | 68532 | 2.2e19 | 1.20e-4 |

**What this shows.** This proves nothing new about the gap. It measures the remaining condition:

1. At the left end of the window, the criterion needs a certified bound on the zero-flux spectrum of
   the SU(2) transfer matrix on a periodic box of side 93. No certified method for this is known.
2. T_min → ∞ as b → 2/3, because the vortex estimate decays like α^T with α = 3β/2 → 1. The endpoint
   2/3 is a limit of that estimate, not of the model.
3. A flux estimate with a smaller decay parameter would shrink T_min on the whole window. The bound on
   X⁰ would remain the open condition.

Run: `python3 tmin.py` (needs `mpmath`).
