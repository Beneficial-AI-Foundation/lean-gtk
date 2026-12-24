# Constructing an editor control after 0.9

The optional `EditorControl.route` field carries a reflow function and a proof
that it gives the reference result at the installed layout. This makes four
fields in the constructor. Existing calls to `TextEditor.editable`, record
literals with named fields, and `EditorControl.mk bidi layout paint` continue
to use ordinary routing.

If you constructed `⟨bidi, layout, paint⟩`, switch to
`{ bidi, layout, paint : EditorControl }` or the three-argument `EditorControl.mk`.
Use that same ordinary constructor in place of explicit `@EditorControl.mk`
to receive the default. Match a fourth wildcard in positional patterns, or
use field projections. When changing the layout on an existing control,
rebuild the control to obtain the matching default route.

# Runtime cache records

The phase 17 presenter retains opacity layers with the last published frame.
Code constructing `Runtime.Cache` directly should use named fields to accept
the empty `layerCache` default. The positional constructor now takes
`⟨front, bounded, layerCache, capture⟩`. In `Runtime.Rendered`, supply the
layer cache immediately after the presentation output. An empty list is
valid and forces a cold start. Ordinary application code using
`Runtime.start` and `Runtime.step` needs no changes.

# Preparing a controlled editor

Import `LeanGtk.Widgets.Fast.Editor` to opt into retained shaping and
wrapping. Use `IncrementalEditor.ofString` with an empty cache for the first
value and the preceding model's cache in each update. On success, pass the
prepared result to `TextEditor.editablePrepared` with the same label and
change handler. See the [measured editor](../../Tests/Bench/Motion.lean)
for an example. The controls check geometry and text before reuse.
