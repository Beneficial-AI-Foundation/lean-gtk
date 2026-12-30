# Handover: row 6d.ink

What the row adds: a protected button counts as free only if the picture that is really drawn shows all of it.

## State

* Step 1, done. Everything that is painted into a window: the views in document order (own drawing, then the children),
  the views that are just coming (one drawing with a map and an opacity), the views that are just leaving (last, over all),
  the bars of a full screen (over the views that leave). There is no drag preview in a window. Each picture goes through
  `Runtime.installFrame`, so each one also goes through `Route.present`. A failed frame keeps the old picture and the old tree.
* Step 2, done. `LeanGtk/Graphics/Spares.lean`: `DisplayList.spares`, does a drawing leave an area alone, command by command
  (`spares_sound`). `LeanGtk/Tree/Composition.lean`: `Composition`, the parts of a picture, with `tree` (what is drawn),
  `shows` (is all of a view to be seen) and `shows_bare` (then nothing lies over it, pixel by pixel).
* Step 3: `LaidOut.composition` carries the parts at the root of each published tree, so no signature of the router changes.
  `SecureAction.Pictured` is in `Uncovered` (press and hold) and in `rests` (the rest). `Runtime.Carries` ties the tree to the
  drawing, `guardPaint_bare` does so in full screen. `Spec.secure_unpainted` is the claim about the screen.
* Step 4, open: tests, documents, all checks.

## Decisions

* A button inside a view that is just coming does not count as shown until the transition is over, also if it only slides.
  Under a map that moves by part of a pixel the clips cut at other places, so the claim about pixels would be false.
* A drawing under such a map is judged by the box around each command, so it can be refused without need, never accepted.
* `DragDrop.front` uses `SecureAction.candidate`, which is unchanged: a drop on a translucent view works as before.
* A tree without a composition was not drawn by a window (tests build such trees). For it only the frames count.
  `secure_unpainted` says that every published tree has one.

## Not proved

* That the screen keeps the pixels between two publications is not in `secure_unpainted`. It speaks of each publication.
