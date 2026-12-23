# Phase 18 resident memory and Counter startup

## Protocol fixed before collection

Run `scripts/mem-test.sh --out .lake/memory-18` on Linux with the pinned toolchain,
private Xvfb and readable `/proc/<pid>/smaps_rollup`. Run S3, S6 and S8 in that order,
one process at a time after the build. This is a single-arm check of the shipped
runtime. It makes no adoption or timing comparison.

For each of S3 and S6 discard **400** numbered warm-up frames, then record all
**10,000** consecutive frame boundaries, including the last. Four hundred frames
cover ten complete S6 forward and reverse animation cycles and 200 S3 source
pairs. S3 also retains its usual unnumbered first changed frame before warm-up.
Do not trim, restart or filter outliers. The maximum minus minimum whole-process
RSS must be **at most 1,048,576 bytes in each scene**. Missing or repeated frames,
failed correctness checks and unreadable samples invalidate the run.

The probe links the same native scene objects as `bench`. It retains the runtime,
current frame, application data, reference sources, allocator pages and ordinary
process mappings. After checking each changed presentation the child flushes a
frame number and waits for a newline before advancing. The parent reads the
child's `Rss:` from `smaps_rollup` in KiB and multiplies by 1,024 before acknowledging.
Only the external collector records the history. In particular, the S3 loop omits
the accumulating array of timing tuples in this mode. Its usual 60.0988 Hz
deadlines and per-frame pixel comparison remain in force. S6 still checks all
50 animated layers at each step. These are boundary observations. They do not
capture transient peaks during rendering or measure throughput.

For S8 run `scripts/bench-counter.py` ten times with the default `bench` binary.
Each fresh process uses its own private Xvfb. Measure process creation to first
completed socket upload, excluding Xvfb startup. Keep all ten starts without
warming the child or flushing the OS page cache. Use the [protocol](protocol.md)
median and central 95% interval (ordered observations 2 and 9). Check median
startup at most 100 ms, median Counter RSS at most 40 MiB and no idle frames
or wake-ups in any five-second sample. No result is inferred from an incomplete
run. Exit codes are 0 for pass, 1 for a missed target and 2 for an invalid run.

## Measurement on 2026-12-23

All three checks passed on clean commit
`088ced579a26bdddb64ded4be18149bbe1c40334`. Collection started at
14:39:24 UTC on Linux 7.0.14-sailor.8-arm64-16k, aarch64, eight logical CPUs,
16 KiB pages, 16,584,160 KiB RAM and Lean 4.36.0. Load averages at launch
were 3.36, 3.49 and 6.19. The host power policy was unavailable.
The command above built `bench` and `LeanGtk:static` and wrote `rss.csv`,
`counter.csv` and `manifest.json` under `.lake/memory-18/`.
The observations below preserve both CSVs in compact form.

| Scene | Counted frames | Minimum bytes | Maximum bytes | Spread bytes | Limit bytes |
|---|---:|---:|---:|---:|---:|
| S3 | 10,000 | 21,086,208 | 21,086,208 | 0 | 1,048,576 |
| S6 | 10,000 | 10,993,664 | 11,010,048 | 16,384 | 1,048,576 |

S3 frames 1–47 used 21,151,744 bytes and frames 48–10,400 used 21,086,208.
S6 frames 1–355 used 11,026,432 bytes. All later S6 frames used 11,010,048
bytes except the following frames, which used 10,993,664 bytes each.
The first 400 numbered frames of each series were excluded as planned.

```text
356 753 1161 1579 1580 1982 2775 3169 3561 3942 4327 4724 5128
5533 5934 6347 6705 7072 7456 7838 8232 8627 9018 9407 9803 10211
```

S8 took **29.939500 ms** [29.128083, 30.858209] to first upload. Resident
memory was **24.421875 MiB** [24.421875, 24.437500]. Both intervals are
central 95% intervals for the respective medians. All idle counts were zero.

```csv
start,elapsed_ns,idle_frames,idle_wakes,rss_bytes
1,31530292,0,0,25608192
2,29868208,0,0,25608192
3,29701459,0,0,25608192
4,30858209,0,0,25608192
5,30233958,0,0,25624576
6,29044583,0,0,25608192
7,29128083,0,0,25591808
8,30480667,0,0,25624576
9,30010792,0,0,25608192
10,29370417,0,0,25608192
```

| Artifact | SHA-256 |
|---|---|
| bench | `b4e4cbfeea42d213b0ff112b578d5755e7a606f560f5aba45cbed17342d4ddd4` |
| memory probe | `2e5ff4509437eabb8faedb8dd468b981a5fd4ebc8fc9d9149cc4040c0cb65a50` |
| rss.csv | `cc484175112b607f858c1995ed005375e0e430a84d8ce26688704579cb964e20` |
| counter.csv | `1c9b668f82f2a909857b5c384a5c9e457a9f4dd11b325ccac285a9dd2c497168` |

## Exit measurement on 2026-12-23

The same protocol passed on the integrated commit
`29ab0366e95fba7ce792009681cd7d756b7ed2b4` (wave 142), started at 17:20:11 UTC
on the same machine with load averages 2.26, 7.91 and 10.88. Command:
`scripts/mem-test.sh --out .lake/memory-18-exit`.

| Scene | Counted frames | Minimum bytes | Maximum bytes | Spread bytes | Limit bytes |
|---|---:|---:|---:|---:|---:|
| S3 | 10,000 | 21,086,208 | 21,086,208 | 0 | 1,048,576 |
| S6 | 10,000 | 10,993,664 | 11,010,048 | 16,384 | 1,048,576 |

S8 took **36.913042 ms** [34.248458, 37.917208] and the resident set was
**24.421875 MiB** [24.406250, 24.437500], with no idle frames or wake-ups.
The `bench` binary has the same hash as in the first measurement, because the
scratch storage and the parallel bands of wave 142 are opt-in and not linked
into it. The 7 ms between the two medians therefore come from the machine and
not from the code. This run does not measure the opt-in modules.

```csv
start,elapsed_ns,idle_frames,idle_wakes,rss_bytes
1,37498833,0,0,25591808
2,33660625,0,0,25608192
3,35837708,0,0,25608192
4,39003708,0,0,25608192
5,36734458,0,0,25591808
6,37917208,0,0,25608192
7,34248458,0,0,25640960
8,36060958,0,0,25624576
9,37624041,0,0,25591808
10,37091625,0,0,25575424
```

| Artifact | SHA-256 |
|---|---|
| bench | `b4e4cbfeea42d213b0ff112b578d5755e7a606f560f5aba45cbed17342d4ddd4` |
| memory probe | `b2cb4b9e34346cdb2b04979f2c4a94979e5b0ff1998be3b59d0504384eedb6de` |
| rss.csv | `9100dc6c0420ce6d14ace663f3acccc4dce81af49adce5c14043f69dcbb034a8` |
| counter.csv | `8521e36f6fea625bc30aff79ad2ab3799b8bda872a81ac425fdc1cd209638980` |
