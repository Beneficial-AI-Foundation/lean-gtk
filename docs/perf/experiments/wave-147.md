# All scenes before and after wave 147 (tasks 19.3b, 19.13 to 19.16)

Date: 2026-12-24. Reference `db9339a` (after wave 146), candidate `e2cb7c0`. 16 rounds, fixed in advance, with
alternating order, at a load of 2 to 5. Same method and table as [wave-146.md](wave-146.md). Do not compare the absolute times
of the two files: the machine was much busier then. Task 19.4b was merged afterwards; it changes no code that these scenes run.

```
load before (3.19677734375, 5.1767578125, 4.6240234375)
S1          wall     3.35 ->     1.58 ms (best    1.53, p95    2.14) ratio 0.469 [0.449, 0.480] | cpu 0.786 [0.756, 0.804]
S1.bgrx     wall     3.92 ->     2.20 ms (best    2.00, p95    2.80) ratio 0.555 [0.526, 0.576] | cpu 0.802 [0.773, 0.871]
S1.4k       wall     5.92 ->     2.32 ms (best    2.20, p95    3.95) ratio 0.399 [0.351, 0.423] | cpu 0.771 [0.756, 0.813]
S1.4k.bgrx  wall    10.98 ->     9.04 ms (best    8.31, p95   10.01) ratio 0.831 [0.723, 0.905] | cpu 0.917 [0.850, 1.012]
S2          wall     1.36 ->     0.78 ms (best    0.75, p95    0.83) ratio 0.576 [0.562, 0.585] | cpu 0.810 [0.790, 0.877]
S3          wall     0.38 ->     0.38 ms (best    0.33, p95    0.47) ratio 1.011 [0.943, 1.045] | cpu 0.994 [0.974, 1.015]
S3.bgrx     wall     0.63 ->     0.63 ms (best    0.59, p95    0.71) ratio 0.989 [0.968, 1.013] | cpu 0.999 [0.925, 1.071]
S4          wall     0.77 ->     0.76 ms (best    0.75, p95    0.81) ratio 0.991 [0.972, 1.000] | cpu 0.999 [0.977, 1.014]
S4.bgrx     wall     1.37 ->     1.36 ms (best    1.34, p95    1.41) ratio 0.991 [0.973, 1.000] | cpu 0.990 [0.962, 1.010]
S5          wall     3.54 ->     3.42 ms (best    3.32, p95    3.89) ratio 0.954 [0.939, 0.997] | cpu 0.983 [0.955, 1.000]
S6          wall     0.93 ->     0.67 ms (best    0.66, p95    0.77) ratio 0.719 [0.713, 0.724] | cpu 0.580 [0.554, 0.602]
S6.bgrx     wall     0.94 ->     0.68 ms (best    0.66, p95    0.78) ratio 0.723 [0.707, 0.732] | cpu 0.588 [0.570, 0.597]
S7          wall     4.05 ->     2.15 ms (best    2.01, p95    2.33) ratio 0.536 [0.497, 0.579] | cpu 0.814 [0.778, 0.925]
load after (1.890625, 3.72705078125, 4.15771484375)
```

No scene became slower. S3 and S4 are unchanged.
