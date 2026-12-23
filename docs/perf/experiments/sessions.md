# Opt-in layout, snapshot and input sessions

## Prediction before collection

On 2026-12-23 expect lower placement time for a stable measured tree alternating between two sizes, lower snapshot time with repeated model keys and lower cost when many consecutive mouse moves may be reduced to their last position. These cases deliberately exercise reuse. Reordering all siblings on every update, changing the tree between resizes or requiring every pointer sample can eliminate those gains.

## Reproduction

From this report's commit run `python3 -I scripts/session-bench.py .lake/session-report`. Use the eight-core Apple aarch64 Linux sandbox, Lean 4.36.0 and bundled fonts. No sound server or display is needed. One native executable contains both arms. Exclude font loading and initial placement. Rotate the first case and reverse arm order over twenty pairs. Use the [same quiet-host rule](png-16.9c.md) and central sign intervals as the main comparisons. Profile all threads with GDB in separate processes. Longer profile runs for the faster cases provide enough samples.

* Placement alternates 1920×1080 and 1280×800 for a measured settings form. Each iteration consumes the recorded layout call count. The reference places the same measured tree afresh.
* Each snapshot cycle runs ten frames of a four-button view including repeated models, reorders, deletion, insertion and new handlers. Compare with full keyed snapshot construction.
* Each motion batch has 64 moves on a single button after entry. Both arms dispatch a host budget, update the accessibility bridge and replay the change. Check the number of delivered events, final position and accessible tree. The caller explicitly accepts intermediate motion loss. Use every sample for path-sensitive clients.

The compiler previously evaluated full routing before checking whether motion reduction succeeded. Delay it until fallback. No change to the public dispatch contract. These are headless component timings and do not replace the end-to-end S1–S9 controls.

## Verdict

Keep the opt-in sessions. Times are total milliseconds for the indicated number of iterations. Brackets give the central 95% interval on the median. A negative change means less time.

| Case | Iterations | Reference | Session | Change |
|---|---:|---:|---:|---:|
| placement | 1000 | 113.282500 [111.929292, 115.958292] | 0.163770 [0.161084, 0.166333] | -99.86% |
| snapshot | 40 | 123.981583 [123.057291, 125.292833] | 25.206792 [25.031333, 25.616750] | -79.67% |
| motion | 1500 | 142.548084 [141.747834, 143.581750] | 8.502417 [8.371625, 8.582375] | -94.04% |

See the [pairs](sessions.csv) and [all-thread profiles](sessions-profiles.md). Placement hits return a complete previously computed result. Snapshot hits require the same program and layout context, a lawful model key and no unreported external edits. Motion results concern final position, barriers and accessibility, with no guarantee about omitted custom callbacks.

Import `LeanGtk.Tree.Fast.LayoutSession`, `LeanGtk.App.Fast.Update` or `LeanGtk.App.Fast.Input` explicitly. The [probe](../../../scripts/session-probe.lean) and [keyed example](../../../Tests/Tree/UpdateSession.lean) show how to initialize and thread the caches.
