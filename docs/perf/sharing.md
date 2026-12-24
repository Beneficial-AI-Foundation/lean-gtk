# In-place update audit

Plan.md §8.4, §11 and R-NES-4, tasks 18.2a and 18.2c. Audit baseline
`1e4ac979837f015bcb083ad078e5035b8bb04343`, Lean 4.36.0 release on
aarch64 Linux. Generated C locations below are relative to
`.lake/build/ir/LeanGtk/`. Use the function names to find them after a rebuild.

**The ordinary and accessible batch paths now both hand off a unique model
in the native test.** Task 18.2c fixed the alias observed during the initial
audit. The deployed keyed reconciler still starts its child map with a shared
array. This audit checks ownership at specific calls. It makes no timing
or long-run resident-memory claim.

## Reproduce

```sh
lake build && lake build tests
scripts/with-pulse.sh lake exe tests
scripts/check-codegen.sh
.lake/build/bin/tests --ownership-probe
.lake/build/bin/tests --sharing-probe
```

The audit ran the 354 existing suites and linked the new suite separately
before registry integration. Both passed. With the new module compiled the
guard reported `8 self-tests passed` and
`1316 modules, 35 hot functions, 0 violations`. It checks oversized literals
across all modules. Only the exact workers listed in
`scripts/codegen-hot.txt` get the arithmetic, boxing, copy and
retain-before-update checks. Such checks cannot see aliases passed by a
caller. The runtime in `$(lean --print-prefix)/include/lean/lean.h` calls
`lean_ensure_exclusive_array` from `lean_array_uset` and
`lean_sarray_ensure_exclusive` from `lean_byte_array_uset`. A store may
therefore copy a shared input even without an explicit copy in generated C.

`Tests/Core/Sharing.lean` checks a presized packet builder, PCM sample
append, two consecutive blend passes, server conversion, changed 3× rows,
arena packing, line breaks and model updates. It keeps the old front alive
across a write and checks both versions' bytes. Its subprocess must emit
`shared RC SHARING_CONTROL_FRONT` and no `SHARING_BAD` marker.
There are ten calls to `lean_dbg_trace_if_shared` in the compiled suite.
A quiet handoff establishes uniqueness there only. Array growth and
intermediate copies can still allocate.

## Deployed path

| Stage | Generated C evidence and interpretation |
| --- | --- |
| Model | `App/Runtime.c` calls `Runtime_detach` at 3216 before `Snapshot_fold` at 3271. The existing ownership probe covers six updates and two continuations. The new probe also observes unique model and pixel storage on a raw key. |
| Reconcile | `App/Snapshot.c` 398 calls `Reconcile_withResolver`. In `Tree/Reconcile.c` 237–238, `lean_inc_ref_n(v_children_76_, 2)` precedes passing the same array as sibling context and map destination. The first `lean_array_uset` at 202 requires an exclusive copy for a nonempty block. The updated array flows into the second store at 220 and the next iteration. The resolver still needs the original sibling declarations. |
| Layout and paint | `App/Snapshot.c` 603, 662, 721 calls `Retained_toLayout`, `MeasuredTree_place`, then `LaidOut_paint`. `App/Frame.c` 651 and 730 call `Spans_renderGrid`. In `Tree/Fast/Spans.c` 286 and 313, solid fill and blend receive the destination. The four stores in `Graphics/Fast/BlendRows.c` 753–762 thread each returned byte array directly into the next store. |
| Text | `Text/Buffer.c` 151 calls `Grapheme_clustersFast`. `Text/Measure.c` 385 calls `LineBreak_boundariesFast`. In `Text/Fast/Boundaries.c` 595–641 the increment of the flags at 606 occurs only in the shared-pair branch. The exclusive branch moves the field directly to the update. The probe includes an interior newline to exercise the flag write. |
| Presentation | `App/Runtime.c` 6860 and 6985 select `layerPresent` with `dispatchPresent` as fallback. `Graphics/Fast/Layers.c` 1683–1689 captures the image in a source closure and supplies the destination separately to `Blend_rows`. `App/Fast/Frame.c` 74 calls `FastSolid_fillRect` on the prior surface. A retained snapshot can force a first copy. |
| Scrolling and fill | `Graphics/Fast/Scroll.c` 144–145 increments the source bytes and passes them as both operands of one `lean_byte_array_copy_slice`. `Graphics/Fast/Solid.c` 162–163 similarly doubles a solid prefix. These are deliberate self-copies. Do not count them as proven zero-copy operations. |
| Indexed and scaled images | `Tree/PixelStore.c` 2931–2934 chains four byte pushes. `App/Fast/Reuse.c` 62 selects `scaleNearestBlocks`. `Graphics/Fast/RowBlocks.c` 119–120 calls `Surface_row` twice per compared row, each using `l_ByteArray_extract` in `Graphics/Surface.c` 1817. Changed rows thread the destination through three slice copies at 141–147. The probe checks an unchanged old front and the new row. |
| Upload and wire | `App/Frame.c` 852 calls `Transfer_rectBytes`. BGRX pushes in `Graphics/Fast/Transfer.c` 328–332 feed their results forward. `Core/Bytes/Writer.c` 169–179 similarly chains four pushes for a word. |
| Audio | `Audio/Stream.c` 4035, 4174 and 4269 call `Audio_renderFast`. `Audio/Fast/Gain.c` 374–378 chains two sample bytes. The probe checks the handoff from the protocol writer to `pushScaled` and the resulting signed little-endian bytes. No audio device is needed. |

## Isolated candidates

* **Accessible batches, original audit.** In `App/Fast/Input.c` 1112–1118
  the regular selector and update consumed the two references to the state.
  In `stepAccessible` at 1405, `lean_inc_ref_n(v_s_455_, 2)` provided a third
  reference. It survived `Runtime_update` at 1414 until release at 1424 or
  `Accessibility_publication` at 1437. The native probe emitted both
  `shared RC SHARING_BAD_MODEL` and `shared RC SHARING_BAD_PIXELS`.
* **Arena.** `Tree/Fast/Arena.c` 545–573 moves the forest accumulator's
  fields on the exclusive branch. In `pack` at 701–707 the increment of the
  row array is balanced by releasing the result pair before pushing.
  `checked` still expands the table, calls `Keyed_run` at 1649 and repacks
  through `replace` at 1673. Measure direct reads separately from publication.
* **Resize and regions.** `Layout/Fast/Boundaries.c` 196, 242 and 244
  pushes boxes, children and hit flags separately. `Core/Fast/Region.c`
  2141–2148 builds edges and strips and runs a list filter-map. These
  operations materialize new results even if prior inputs remain shared.
* **Text.** `Text/Fast/Rope.c` 450–457 cuts twice in a splice. Retaining
  source pieces across edits is deliberate. In `Text/Fast/AtlasRender.c`
  459–467 the old cache retains the page across `GlyphAtlas_pack` so it can
  return the previous cache on failure. The blit at `Text/Fast/Atlas.c`
  106 copies a row into the page. Check page ownership on successful
  insertions before considering this cache for default use.

### Accessible batch fix and regression test

After 18.2c, `App/Fast/Input.c` 1409–1413 loads the old host, route and
focus, incrementing only the focus. `stepAccessible` calls that helper at
1447, then increments the state once at 1448 for selection and update.
The last use of the old state is `Runtime_update` at 1457. The publication
call at 1480 receives the extracted focus. Keep `priorFocus` out of line.
With an inline projection the compiler delayed reading the focus until
after publication and kept the old host alive.

For a deferred or clean publication, the previous layout and policy are
provably equal to the current ones. The bridge therefore reads them from
the current state. A proof ties the saved focus to the prior table. The
existing `incremental_accessibility` proof still checks the entire host
result, retained table and applied patch.

The registered `core.sharing` suite runs both ordinary and accessible paths
through a reduced batch (enter, two moves and a key) and an every-sample
batch (two moves and a key). It checks the transcripts, model count and
pixel update and rejects any unexpected sharing marker. To isolate just
the bridge variant, link a separate entry point against the freshly built
test objects. The first response-file entry is the existing test main.

```sh
cat >.lake/BridgeSharing.lean <<'LEAN'
import Tests.Core.Sharing
def main : IO UInt32 := Tests.Core.Sharing.bridgeProbe
LEAN
lake env lean -c .lake/BridgeSharing.c .lake/BridgeSharing.lean
lake env leanc -O2 -c .lake/BridgeSharing.c -o .lake/BridgeSharing.o
tail -n +2 .lake/build/bin/tests.rsp >.lake/BridgeSharing.rsp
lake env leanc .lake/BridgeSharing.o @.lake/BridgeSharing.rsp -o .lake/BridgeSharing
.lake/BridgeSharing
```

The combined and bridge-only probes both emitted only
`shared RC SHARING_CONTROL_FRONT` after the fix.

## Follow-ups

1. **For wide keyed trees**, evaluate a fresh presized result array against
   the shared child map in `Tree/Reconcile.lean`. Preserve resolver access to
   the entire original block. Compare wide keyed updates, duplicate keys and changed
   callbacks before adoption.
2. **For sparse 3× updates**, evaluate an offset-based source row comparison
   in `Graphics/Fast/RowBlocks.lean` against the paired extracts. Keep the
   existing equality theorem and compare equal, sparse and fully dirty frames.
