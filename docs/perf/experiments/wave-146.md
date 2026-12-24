# All scenes before and after wave 146 (tasks 19.10, 19.11, 19.12)

Date: 2026-12-23. Reference `06bbce2`, candidate `db9339a`. 16 rounds, fixed in advance, with alternating
order. No build of this project ran, but another project kept the machine partly busy (load 9 to 20), so
absolute times are indicative. Each run gives the median and the 95th percentile of its frames; the table shows
the median over the runs. The ratio is the median of the paired ratios. Its brackets are the 4th smallest and
4th largest of the 16 ratios, which cover the median with a probability of about 98 %. CPU is the process
time, including start-up.

```
load before (9.3447265625, 16.791015625, 24.18408203125)
S1          wall    25.22 ->     7.28 ms (best    6.14, p95    8.22) ratio 0.290 [0.284, 0.301] | cpu 0.479 [0.473, 0.493]
S1.bgrx     wall    26.26 ->     8.36 ms (best    7.11, p95    9.66) ratio 0.327 [0.314, 0.333] | cpu 0.503 [0.497, 0.528]
S1.4k       wall    28.06 ->    10.75 ms (best    9.19, p95   11.88) ratio 0.381 [0.355, 0.433] | cpu 0.579 [0.556, 0.615]
S1.4k.bgrx  wall    37.18 ->    20.50 ms (best   18.48, p95   22.64) ratio 0.540 [0.518, 0.606] | cpu 0.715 [0.690, 0.755]
S2          wall     8.67 ->     2.77 ms (best    2.35, p95    3.07) ratio 0.324 [0.312, 0.340] | cpu 0.585 [0.576, 0.608]
S3          wall     0.79 ->     0.78 ms (best    0.66, p95    0.91) ratio 0.999 [0.989, 1.019] | cpu 1.013 [0.976, 1.055]
S3.bgrx     wall     1.33 ->     1.32 ms (best    1.08, p95    1.50) ratio 0.986 [0.975, 1.001] | cpu 0.986 [0.962, 0.997]
S4          wall    14.22 ->     1.48 ms (best    1.29, p95    1.77) ratio 0.108 [0.102, 0.116] | cpu 0.207 [0.204, 0.215]
S4.bgrx     wall    15.73 ->     2.93 ms (best    2.39, p95    3.22) ratio 0.188 [0.180, 0.191] | cpu 0.272 [0.268, 0.284]
S5          wall     9.72 ->     7.23 ms (best    5.99, p95    8.60) ratio 0.749 [0.723, 0.767] | cpu 0.860 [0.850, 0.876]
S6          wall     4.57 ->     2.02 ms (best    1.64, p95    2.47) ratio 0.437 [0.427, 0.442] | cpu 0.395 [0.388, 0.404]
S6.bgrx     wall     4.64 ->     2.05 ms (best    1.66, p95    2.44) ratio 0.442 [0.437, 0.454] | cpu 0.401 [0.390, 0.413]
S7          wall    26.34 ->     8.27 ms (best    6.61, p95    8.53) ratio 0.310 [0.299, 0.342] | cpu 0.561 [0.549, 0.588]
load after (9.10205078125, 11.84912109375, 20.1982421875)
```

No scene became slower. S3 is unchanged, as expected: it neither converts paths nor uses the new rows. Jitter,
idle, memory, S8 and S9 were not measured here; the final run of phase 19 covers them.
