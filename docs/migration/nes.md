# Migrating an emulator session

## R-NES-4 · Keep one owner across updates

Use `Runtime.startOwned` when embedding the single-window runtime. Give
`Program.init` a small inert seed and pass the live, freshly allocated
session and its initial commands directly to `startOwned`. This entry point
ignores `Program.init`. Ordinary `Runtime.start` reads that field, so a
reusable program containing a live initial session can keep the first
model shared.

```lean
let (state, first) := Runtime.startOwned program cfg session initialCommands
-- After handling first and checking Runtime.continuation, consume state once.
let (state, out) := Runtime.step program state input first.retryCommands
```

Thread the returned state through subsequent inputs. Drain continuations
before taking fresh input, forwarding the latest command suffix each time.
Drop the previous state before the next step. In particular, a debugger
history of whole states or a closure capturing the session keeps a reference
alive. Store compact summaries for diagnostics. Keep the model out of
messages, scene callbacks, subscriptions and pending effects. Copy just the
audio samples needed by the PCM handler.

The runtime separates the model from its dispatch metadata before folding
messages. This lets Lean reuse a uniquely owned model even while a frame
is waiting for the rest of a batch. It cannot remove aliases retained by
the host or the application.

## R-NES-1 · Hand off a pixel frame

`PixelView (.indexed session.frame nesPalette 256 240)` checks each byte
against the palette and snapshots the colours into an owned image. Use
a 64-entry `Array Rgba` for six-bit indices. Choose `.integerNearest` for the
largest whole zoom that fits, or `.letterboxNearest` for fractional fits.
For an unchanged frame, cache the result of `PixelStore.decode` separately
and use `PixelView.ofStore` to reuse that immutable snapshot. Keep writable
emulator bytes separate from the stored image.

## Checking ownership

Run `lake exe tests`. The `runtime.ownership` suite runs a compiled child
probe using `dbgTraceIfShared`. Three frame messages per tick and a budget
of two exercise both the batch fold and the continuation. A deliberately
shared font buffer must emit `OWNERSHIP_CONTROL`. Any
`OWNERSHIP_SHARED_MODEL` or `OWNERSHIP_SHARED_PIXELS` diagnostic fails the
suite. Run `.lake/build/bin/tests --ownership-probe` to inspect the trace
directly. This checks the compiled reference counts for the exercised
path. It does not establish uniqueness for arbitrary application callbacks.
