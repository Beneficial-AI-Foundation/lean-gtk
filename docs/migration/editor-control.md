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
