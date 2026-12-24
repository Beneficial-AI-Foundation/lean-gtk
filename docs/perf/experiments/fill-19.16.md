# Experiment 19.16: small arrays in the path filler

Follow the [experiment protocol](../protocol.md). Data: [one row per process](fill-19.16.csv).

**Provisional verdict: admit.** S1 takes half the time per frame (ratio 0.50), S2 and S7 a little over half. S3 and S4 do not
change. The machine was shared with other builds, so the final trial has to be repeated on a quiet one.

## What changed

The [profile of 19.15](outline-19.15.md) put 39 % of S1 into sorting tiny arrays and 11.5 % into mask bytes.

1. **Dense rows for narrow masks** (`Fast/DenseRow.lean`). Masks of at most 192 columns use a row of counters and no sort.
   One accumulator serves all rows: the loop that reads a counter also resets it.
2. **Insertion instead of merge sort** (`Fast/SmallSort.lean`), in place, for arrays of at most 64 entries. It sorts the
   crossings of a sample line and the edges of a path. Longer arrays keep the merge sort, so the work stays bounded.
3. **Bytes in place.** Dense rows store into a cleared buffer of the final size and skip uncovered pixels. Sparse rows
   append to a buffer with room for the whole mask and copy uncovered or full runs of 16 bytes or more from a constant block.

`Sparse.fill` uses all three by default. The references in `Graphics/Fill.lean` are untouched. The opt-in `Scratch.lean` gets
the new crossings through `Sparse.sampleLoop`. It keeps its own rows, because its buffer holds stale bytes and zeros must be written.

## Prediction, written before any timing of a candidate

- S1: −13 % from step 1, −9 % from step 2, −4 % from step 3, −25 % (−18 to −30) in all.
- S1.bgrx −22 %, S1.4k −20 %, S2 −10 %, S5 −10 %, S7 −15 %. S3 and S4 unchanged.
- Dense and sparse rows cross between 30 and 100 pixels.
- 16 rounds, arms alternating, first scene rotating. Frames per process: S1 20, S1.bgrx 20, S1.4k 12, S2 20, S3 120, S4 40, S5 20, S7 4.

The gains were underestimated by about half, and the crossing point is higher than guessed.

## Thresholds

A temporary program timed masks of 16 rows and 4 sample lines, best of 15. Nanoseconds per row, dense / sparse, after step 3:

| Shape | w 16 | w 64 | w 128 | w 192 | w 256 | w 512 | w 1024 |
|---|---:|---:|---:|---:|---:|---:|---:|
| rectangle on the grid | 358 / 740 | 469 / 764 | 610 / 767 | 750 / 737 | 892 / 736 | 1452 / 748 | 2540 / 777 |
| rectangle off the grid | 374 / 1331 | 492 / 1270 | 633 / 1223 | 776 / 1308 | 919 / 1257 | 1480 / 1234 | 2598 / 1212 |
| one slanted stem | 382 / 1341 | 472 / 1333 | 603 / 1349 | 723 / 1341 | 846 / 1357 | 1319 / 1360 | 2261 / 1367 |
| four slanted stems | 1311 / 6264 | 1414 / 6432 | 1527 / 6144 | 1732 / 5722 | 1861 / 6412 | 2423 / 5943 | 3104 / 5738 |

192 is where the cheapest shape breaks even (2 % slower there). The others gain from dense rows up to 400 columns or more.

Sorting edges by insertion / merge, in nanoseconds: 4 edges 25 / 247, 16 edges 168 / 1677, 32 edges 604 / 3314, 64 edges
2789 / 8093, 128 edges 8020 / 15131. At 64 insertion would still win if it cost twice as much, as for a reversed array (estimated, not timed).

## Correctness

- `Proofs.small_sort`, `small_sort_filler`, `dense_rows` and `sparse_rows` (P-1, R-7): equal to the reference for all inputs,
  ties included. `sparse_fill_mask` and `sparse_fill_coverage` keep their wording.
- `graphics.fillSmall` compares sorts, crossings, dense rows, sparse rows and whole masks with the references: ties, empty rows,
  both fill rules, 0 to 18 requested samples, sizes and widths on both sides of each threshold. It passed with the default seed and with 1 to 5
  and 20261223.
- All 378 suites passed. No golden changed.
- Generated C: the dense row loops contain no closure call and no retain of a buffer before a store. Each row still allocates
  the filtered list of active edges and one pair, and each sample line its array of crossings.

## Measurements

Control: built from `21828d9`. Linux 7.0.14 aarch64 sandbox, 8 cores, 15 GB, Lean 4.36.0. Times are the median over rounds of
the median frame. CPU is the whole process, start-up included. Brackets hold the 4th smallest and 4th largest of 16 paired ratios.

Session `trial2`, the final binary:

| Scene | Frame, control → candidate | Paired ratio | CPU, paired ratio |
|---|---:|---:|---:|
| S1 | 2.907 → 1.461 ms | 0.501 [0.496, 0.507] | 0.636 [0.620, 0.657] |
| S1.bgrx | 3.418 → 1.951 ms | 0.576 [0.567, 0.580] | 0.698 [0.688, 0.718] |
| S1.4k | 3.467 → 1.997 ms | 0.577 [0.565, 0.591] | 0.697 [0.653, 0.718] |
| S2 | 1.271 → 0.725 ms | 0.566 [0.562, 0.575] | 0.746 [0.717, 0.763] |
| S5 | 3.836 → 3.651 ms | 0.950 [0.944, 0.975] | 0.965 [0.943, 0.978] |
| S7 | 3.203 → 1.680 ms | 0.523 [0.512, 0.543] | 0.818 [0.786, 0.846] |
| S4 | 0.727 → 0.725 ms | 1.004 [0.996, 1.016] | 1.021 [0.799, 1.301] |
| S3, control scene | 0.877 → 0.802 ms | 0.971 [0.604, 1.039] | 1.030 [0.923, 1.055] |

- Session `trial1` ran the same schedule with the same code before helpers were made private. S1 went from 5.044 to 2.601 ms, ratio
  0.520 [0.510, 0.524]; the other gains agree within 0.04. The machine was about 1.7 times slower then, for both arms. **Only the
  ratios can be compared between sessions**, and neither session shows that a target of Plan.md §8.3 holds.
- The host clock jumped by about 35 minutes around `trial2`. The S3 frames of that session fall into several speed groups in both arms.
- Session `controls`, S3 and S4 only, 40 rounds, was added after `trial1` because S4 read 1.009 [0.995, 1.075] there. It gave S4 1.000
  [0.989, 1.012] and S3 0.999 [0.965, 1.020] per frame (10th smallest and largest). S4's CPU read 1.019 [0.994, 1.032]. A further check
  of its CPU, 24 pairs that are not in the csv, gave 1.003 with 2 frames and 1.004 with 120. No slowdown was established.

Steps, 8 rounds each, against the step before, ratio of the S1 frame: step 1 0.712 [0.701, 0.726], step 2 0.801 [0.790, 0.814], step 3
0.966 [0.945, 0.979]. The steps ran with provisional thresholds of 256 columns and 16 entries. The final 192 and 64 were measured only in the trials.

## What is left

In a profile of S1 taken after step 3 with 192 columns, before insertion covered 64 entries: `Sparse.fill` 36 % of the samples, of which
dense rows 21 %, sparse rows 7 % and the merge sort of edges 5 %. Path flattening was 14 %.

## To repeat it

Build `bench` at `21828d9` and on this branch, then

```sh
scripts/bench.sh --reference /tmp/bench-control --candidate /tmp/bench-candidate --rounds 16 --out .lake/fill-19.16
```

The data here came from a small driver that also records the CPU time of each process.
