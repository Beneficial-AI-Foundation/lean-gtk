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
