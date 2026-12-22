# LeanGtk 0.9 public API

This is the phase 14 name freeze for [Plan §5](../Plan.md#5-api-design).
Use `import LeanGtk` for the common interface. The examples below assume
`open LeanGtk`. Search the [inventory](#export-inventory) by fully qualified
name or defining module. A declaration's namespace can differ from its
module. For example, `LeanGtk.View.Primitives` defines `LeanGtk.Button`.

## Consumer review

| Task | Entry points and conventions |
|---|---|
| Describe an application | `App.simple` handles state transformers. Use `Program` for typed messages, subscriptions, effect requests and replies. A scene can contain a `Window` built from a `View`. |
| Build and test views | Use ordinary Lean blocks, `bind%`, `stateful%` and `#preview`. Use `ViewM.id` for stable identity. `Headless.start`, `Headless.send` and `UITest.run` support display-free tests. |
| Present a document | `TiledCanvas.start` returns a viewport and initial jobs. Dispatch jobs from `TiledCanvas.State.update` and `TiledCanvas.State.receive` too. Include the entire job in each reply so a stale tile cannot replace a newer one. |
| Annotate and navigate | Use `ViewM.overlay` with `ContentOverlay` and the same viewport. Use `ContentOverlay.placement` for hit tests. `ContextMenu` returns a layer for `Layer.stack`. Use `LazyVStack` or `LazyGrid` for known-size items. |
| Keep authority with the host | A `Grant` reports a choice. The host checks file access. `Cmd.clipboardWrite` takes a `UserActivation`. Keep domain actions as `Cmd.app` values. `Embed.start` and `Embed.Session.step` preserve the ordered operation stream. See [Embedding](embedding.md). |
| Present an emulator | `PixelView` accepts `PixelBuffer.indexed` with palette and dimensions. Select `PixelScaling.letterboxNearest` to preserve aspect ratio. A tap handler makes the custom view eligible for the default focus policy. |
| Drive a simulation | `GameLoop.subscriptions` combines frame, raw key and window events. Use `GameLoop.Clock.advance` and `GameLoop.Batch.run`. Feed key events to `KeyState.update` and window events to `KeyState.window` so focus loss clears held keys. |
| Keep model ownership | Supply a fresh session to `Runtime.startOwned`. Avoid capturing the live model in `Program.init`, views or callbacks. The application handles PCM output through its own effect type. |

The two [executable consumer examples](../Tests/Api/PlanExamples.lean)
compile against the umbrella import. They exercise the 0.9 spellings of
the §5.8 sketches, including controlled tile requests, selection bands,
menu layers, the indexed screen and PCM messages. The [migration
guides](migration/) track the individual requirements. The name freeze
makes no frame-rate or latency claim.

Use `LeanGtk.View.Image` for the view constructor and `LeanGtk.Image`
for the decoded image type when an exported alias would be ambiguous.
Likewise, qualify `LeanGtk.Sub` and `LeanGtk.Task` where core names overlap.
Import `LeanGtk.Driver.Mac` or `LeanGtk.Driver.Wayland` explicitly in a
native executable root for the corresponding platform worker. Those two
modules are listed separately by name in the inventory and require their
platform's native linkage.

## Scope and reproduction

The freeze records public declaration names, their defining modules and
the targets of `export` aliases under `LeanGtk`. It covers the umbrella's
transitive project modules and the two native worker modules. This includes
constructors, fields, named instances, theorems, specification statements,
proofs, backend interfaces, examples in the library and the test harness.
It excludes executable roots, the external test tree and dependency modules.

[The extractor](../scripts/api-inventory.lean) uses the pinned Lean environment.
For each project module it lists declarations with a recorded source range
that pass `Lean.Meta.allowCompletion` and are outside `Name.isInternalDetail`.
This excludes private names and compiler machinery such as auxiliary
recursors and generated equation lemmas. Source-associated derived names
are included. The check compares names and module placement. Type changes,
syntax expansions, instance selection, semantics and native ABI changes
require separate review. Keep the consumer examples compiling through
those reviews.

From the repository root, run the following commands with the pinned toolchain.

```sh
lake build
scripts/check-api.sh
lake env lean Tests/Api/PlanExamples.lean
lake build tests
lake exe tests
```

[The checker](../scripts/check-api.sh) rejects stale build artifacts and
shows a unified diff on drift. Use `scripts/check-api.sh --print` to inspect
the generated section independently. Review additions as well as removals.
For a renamed consumer entry point, preserve the old spelling or document
a migration at the next API revision. Keep this 0.9 snapshot available
when recording later versions.

The [reviewed additions](api-additions.tsv) list the exact module and name
for each public declaration introduced after the freeze, one pair per line.
The checker requires all of these alongside the original inventory,
including its aliases. The first additions, of phase 16, support the
[measured image path](perf/experiments/image-16.4h.md). The sound names of phase 20
belong to these groups, which give the reason each is public:

| Modules | Why the names are public |
|---|---|
| `App.Audio` | commands, answers and handlers for an application with sound |
| `App.NesShell` | the sound, the mute key and the sound state of the emulator example |
| `Audio.Request` | what an application can ask, and the status it gets back |
| `Audio.Format`, `Audio.Time`, `Audio.Pcm`, `Audio.Convert` | formats, exact time and sample buffers for the bytes of a `write` |
| `Audio.Gain`, `Audio.Mix`, `Audio.Resample` | the signal chain, also usable by an application |
| `Audio.Wav`, `Audio.Clip`, `Audio.Voices` | sounds decoded from bytes, and a bounded pool that plays them |
| `Audio.Queue`, `Audio.Stream`, `Audio.Session` | the pure sound machine, for a host that brings its own device |
| `Audio.Fast.*` | faster equals of the reference kernels with their proofs |
| `Backend.Audio.*`, `Test.Audio` | the silent, recording and macOS devices, and tests without a device |
| `Backend.Pulse.*` | the sound-server client, public like the other wire clients |
| `Driver.Audio`, `Driver.Posix` | the native sound session and the two scoped sockets it uses |
| `Core.Limits` | the seven limits of sound and their kinds |
| `Spec.*`, `Proofs.*` | the statements about sound and one proof of each |

## Export inventory

13039 declarations in 626 modules and 3 export aliases.

### Aliases

```text
LeanGtk.Grid → LeanGtk.View.Grid
LeanGtk.Image → LeanGtk.View.Image
LeanGtk.Spacer → LeanGtk.View.Spacer
```

### `LeanGtk.A11y.Actions`

```text
LeanGtk.A11y.Action
LeanGtk.A11y.Action.activate
LeanGtk.A11y.Action.adjustment
LeanGtk.A11y.Action.decrement
LeanGtk.A11y.Action.focus
LeanGtk.A11y.Action.increment
LeanGtk.A11y.Action.kind
LeanGtk.A11y.Action.maximum
LeanGtk.A11y.Action.minimum
LeanGtk.A11y.Action.pageDown
LeanGtk.A11y.Action.pageUp
LeanGtk.A11y.Action.point
LeanGtk.A11y.Action.setValue
LeanGtk.A11y.Action.wheel
LeanGtk.A11y.Available
LeanGtk.A11y.Available.activate
LeanGtk.A11y.Available.adjust
LeanGtk.A11y.Available.edit
LeanGtk.A11y.Available.enabled
LeanGtk.A11y.Available.mk
LeanGtk.A11y.Available.ordinary
LeanGtk.A11y.Available.shown
LeanGtk.A11y.Available.unique
LeanGtk.A11y.Reply
LeanGtk.A11y.Reply.focus
LeanGtk.A11y.Reply.message
LeanGtk.A11y.advertised
LeanGtk.A11y.instDecidableEqAction
LeanGtk.A11y.instDecidableEqAction.decEq
LeanGtk.A11y.instDecidableEqReply
LeanGtk.A11y.instDecidableEqReply.decEq
LeanGtk.A11y.instReprAction
LeanGtk.A11y.instReprAction.repr
LeanGtk.A11y.instReprReply
LeanGtk.A11y.instReprReply.repr
LeanGtk.A11y.perform
LeanGtk.A11y.performTransaction
LeanGtk.A11y.perform_ok
LeanGtk.A11y.transaction_reply
```

### `LeanGtk.A11y.Roles`

```text
LeanGtk.A11y.ActionKind
LeanGtk.A11y.ActionKind.activate
LeanGtk.A11y.ActionKind.decrement
LeanGtk.A11y.ActionKind.focus
LeanGtk.A11y.ActionKind.increment
LeanGtk.A11y.ActionKind.maximum
LeanGtk.A11y.ActionKind.minimum
LeanGtk.A11y.ActionKind.pageDown
LeanGtk.A11y.ActionKind.pageUp
LeanGtk.A11y.ActionKind.point
LeanGtk.A11y.ActionKind.setValue
LeanGtk.A11y.ActionKind.wheel
LeanGtk.A11y.Policy
LeanGtk.A11y.Policy.focusable
LeanGtk.A11y.Policy.mk
LeanGtk.A11y.Policy.secure
LeanGtk.A11y.Role.interactive
LeanGtk.A11y.instDecidableEqActionKind
LeanGtk.A11y.instReprActionKind
LeanGtk.A11y.instReprActionKind.repr
LeanGtk.A11y.masked
LeanGtk.A11y.nameOf
LeanGtk.A11y.name_nonblank
LeanGtk.A11y.nonblank
LeanGtk.A11y.roleOf
LeanGtk.A11y.secure_value
LeanGtk.A11y.valueOf
```

### `LeanGtk.A11y.Tree`

```text
LeanGtk.A11y.Entry
LeanGtk.A11y.Entry.actions
LeanGtk.A11y.Entry.bounds
LeanGtk.A11y.Entry.checked
LeanGtk.A11y.Entry.children
LeanGtk.A11y.Entry.disabled
LeanGtk.A11y.Entry.expanded
LeanGtk.A11y.Entry.focused
LeanGtk.A11y.Entry.hidden
LeanGtk.A11y.Entry.id
LeanGtk.A11y.Entry.mk
LeanGtk.A11y.Entry.name
LeanGtk.A11y.Entry.role
LeanGtk.A11y.Entry.value
LeanGtk.A11y.Entry.visibleBounds
LeanGtk.A11y.Tree
LeanGtk.A11y.Tree.entries
LeanGtk.A11y.Tree.lookup
LeanGtk.A11y.Tree.mk
LeanGtk.A11y.Tree.root
LeanGtk.A11y.derive
LeanGtk.A11y.describe
LeanGtk.A11y.disabled
LeanGtk.A11y.hidden
LeanGtk.A11y.instDecidableEqEntry
LeanGtk.A11y.instDecidableEqEntry.decEq
LeanGtk.A11y.instDecidableEqTree
LeanGtk.A11y.instDecidableEqTree.decEq
LeanGtk.A11y.instReprEntry
LeanGtk.A11y.instReprEntry.repr
LeanGtk.A11y.instReprTree
LeanGtk.A11y.instReprTree.repr
LeanGtk.A11y.nodes
LeanGtk.A11y.nodes_eq
LeanGtk.A11y.order
LeanGtk.A11y.preorder
LeanGtk.A11y.supports
```

### `LeanGtk.Anim.Animatable`

```text
LeanGtk.Anim.channel
LeanGtk.Anim.channel_value
LeanGtk.Anim.color
LeanGtk.Anim.extrapolate
LeanGtk.Anim.extrapolate_progress
LeanGtk.Anim.lerp_mono
LeanGtk.Anim.saturate
LeanGtk.Anim.saturate_end
LeanGtk.Anim.saturate_progress
LeanGtk.Anim.saturate_start
LeanGtk.Animatable
LeanGtk.Animatable.Between
LeanGtk.Animatable.clamped
LeanGtk.Animatable.clamped_interpolate
LeanGtk.Animatable.components
LeanGtk.Animatable.interpolate
LeanGtk.Animatable.interpolate_bounds
LeanGtk.Animatable.interpolate_one
LeanGtk.Animatable.interpolate_self
LeanGtk.Animatable.interpolate_zero
LeanGtk.Animatable.lawful_clamped
LeanGtk.Animatable.mk
LeanGtk.Animatable.sample
LeanGtk.Animatable.sample_bounds
LeanGtk.LawfulAnimatable
LeanGtk.LawfulAnimatable.bounds
LeanGtk.LawfulAnimatable.mk
LeanGtk.LawfulAnimatable.sample_one
LeanGtk.LawfulAnimatable.sample_self
LeanGtk.LawfulAnimatable.sample_zero
LeanGtk.instAnimatableLen
LeanGtk.instAnimatablePoint
LeanGtk.instAnimatableRect
LeanGtk.instAnimatableRgba
LeanGtk.instAnimatableSize
LeanGtk.instAnimatableUInt8
LeanGtk.instDecidableBetween
LeanGtk.instLawfulAnimatableLen
LeanGtk.instLawfulAnimatablePoint
LeanGtk.instLawfulAnimatableRect
LeanGtk.instLawfulAnimatableRgba
LeanGtk.instLawfulAnimatableSize
LeanGtk.instLawfulAnimatableUInt8
```

### `LeanGtk.Anim.Curve`

```text
LeanGtk.Anim.Curve
LeanGtk.Anim.Curve.coordinate
LeanGtk.Anim.Curve.coordinate_bound
LeanGtk.Anim.Curve.cubic
LeanGtk.Anim.Curve.easeIn
LeanGtk.Anim.Curve.easeInOut
LeanGtk.Anim.Curve.easeOut
LeanGtk.Anim.Curve.eval
LeanGtk.Anim.Curve.eval_one
LeanGtk.Anim.Curve.eval_zero
LeanGtk.Anim.Curve.linear
LeanGtk.Anim.Curve.parameter
LeanGtk.Anim.Curve.parameter_bracket
LeanGtk.Anim.Progress
LeanGtk.Anim.Progress.bound
LeanGtk.Anim.Progress.mk
LeanGtk.Anim.Progress.ofUnits
LeanGtk.Anim.Progress.one
LeanGtk.Anim.Progress.ratio
LeanGtk.Anim.Progress.ratio_end
LeanGtk.Anim.Progress.ratio_zero
LeanGtk.Anim.Progress.units
LeanGtk.Anim.Progress.zero
LeanGtk.Anim.instDecidableEqCurve
LeanGtk.Anim.instDecidableEqCurve.decEq
LeanGtk.Anim.instDecidableEqProgress
LeanGtk.Anim.instDecidableEqProgress.decEq
LeanGtk.Anim.instReprCurve
LeanGtk.Anim.instReprCurve.repr
LeanGtk.Anim.instReprProgress
LeanGtk.Anim.instReprProgress.repr
LeanGtk.Anim.lerp
LeanGtk.Anim.lerp_bounds
LeanGtk.Anim.lerp_one
LeanGtk.Anim.lerp_self
LeanGtk.Anim.lerp_zero
```

### `LeanGtk.Anim.Presentation`

```text
LeanGtk.Anim.Tracks
LeanGtk.Anim.Tracks.active
LeanGtk.Anim.Tracks.background
LeanGtk.Anim.Tracks.continue_frame
LeanGtk.Anim.Tracks.deadlines
LeanGtk.Anim.Tracks.diagnostic
LeanGtk.Anim.Tracks.foreground
LeanGtk.Anim.Tracks.frame
LeanGtk.Anim.Tracks.get
LeanGtk.Anim.Tracks.get_update
LeanGtk.Anim.Tracks.keys
LeanGtk.Anim.Tracks.live
LeanGtk.Anim.Tracks.live_prune
LeanGtk.Anim.Tracks.mk
LeanGtk.Anim.Tracks.opacity
LeanGtk.Anim.Tracks.prior
LeanGtk.Anim.Tracks.prior_iff
LeanGtk.Anim.Tracks.prune
LeanGtk.Anim.Tracks.replace
LeanGtk.Anim.Tracks.sample
LeanGtk.Anim.Tracks.sample_get
LeanGtk.Anim.Tracks.target
LeanGtk.Anim.Tracks.target_update
LeanGtk.Anim.Tracks.textOrigin
LeanGtk.Anim.Tracks.update
LeanGtk.Anim.Tracks.value
LeanGtk.Anim.instAnimatableValue
LeanGtk.Anim.instDecidableEqTracks
LeanGtk.Anim.instDecidableEqTracks.decEq
LeanGtk.Anim.instReprTracks
LeanGtk.Anim.instReprTracks.repr
LeanGtk.Anim.instSpringSpaceValue
```

### `LeanGtk.Anim.ReduceMotion`

```text
LeanGtk.Anim.ReduceMotion.duration
LeanGtk.Anim.ReduceMotion.instant
LeanGtk.Anim.ReduceMotion.resolve
LeanGtk.Anim.ReduceMotion.resolve_off
LeanGtk.Anim.ReduceMotion.retarget
LeanGtk.Anim.ReduceMotion.settle
LeanGtk.Anim.ReduceMotion.settle_frame
LeanGtk.Anim.ReduceMotion.settle_off
LeanGtk.Anim.ReduceMotion.settled
LeanGtk.Anim.ReduceMotion.start
```

### `LeanGtk.Anim.ScrollPhysics`

```text
LeanGtk.Anim.ScrollPhysics.Bounds
LeanGtk.Anim.ScrollPhysics.Bounds.clamp
LeanGtk.Anim.ScrollPhysics.Bounds.content
LeanGtk.Anim.ScrollPhysics.Bounds.mk
LeanGtk.Anim.ScrollPhysics.Bounds.viewport
LeanGtk.Anim.ScrollPhysics.Flight
LeanGtk.Anim.ScrollPhysics.Flight.deadline
LeanGtk.Anim.ScrollPhysics.Flight.duration
LeanGtk.Anim.ScrollPhysics.Flight.finished
LeanGtk.Anim.ScrollPhysics.Flight.mk
LeanGtk.Anim.ScrollPhysics.Flight.origin
LeanGtk.Anim.ScrollPhysics.Flight.position
LeanGtk.Anim.ScrollPhysics.Flight.speed
LeanGtk.Anim.ScrollPhysics.Flight.start
LeanGtk.Anim.ScrollPhysics.Flight.velocity
LeanGtk.Anim.ScrollPhysics.Motion
LeanGtk.Anim.ScrollPhysics.Motion.momentum
LeanGtk.Anim.ScrollPhysics.Motion.rest
LeanGtk.Anim.ScrollPhysics.Motion.seek
LeanGtk.Anim.ScrollPhysics.State
LeanGtk.Anim.ScrollPhysics.State.active
LeanGtk.Anim.ScrollPhysics.State.bounds
LeanGtk.Anim.ScrollPhysics.State.deadline
LeanGtk.Anim.ScrollPhysics.State.diagnostic
LeanGtk.Anim.ScrollPhysics.State.finished
LeanGtk.Anim.ScrollPhysics.State.fling
LeanGtk.Anim.ScrollPhysics.State.fling_start
LeanGtk.Anim.ScrollPhysics.State.mk
LeanGtk.Anim.ScrollPhysics.State.motion
LeanGtk.Anim.ScrollPhysics.State.overscroll
LeanGtk.Anim.ScrollPhysics.State.requested
LeanGtk.Anim.ScrollPhysics.State.resize
LeanGtk.Anim.ScrollPhysics.State.resize_sample
LeanGtk.Anim.ScrollPhysics.State.sample
LeanGtk.Anim.ScrollPhysics.State.scrollTo
LeanGtk.Anim.ScrollPhysics.State.scrollTo_end
LeanGtk.Anim.ScrollPhysics.State.settle
LeanGtk.Anim.ScrollPhysics.State.start
LeanGtk.Anim.ScrollPhysics.State.stop
LeanGtk.Anim.ScrollPhysics.State.wake
LeanGtk.Anim.ScrollPhysics.State.wheel
LeanGtk.Anim.ScrollPhysics.State.wheel_start
LeanGtk.Anim.ScrollPhysics.instDecidableEqBounds
LeanGtk.Anim.ScrollPhysics.instDecidableEqBounds.decEq
LeanGtk.Anim.ScrollPhysics.instDecidableEqFlight
LeanGtk.Anim.ScrollPhysics.instDecidableEqFlight.decEq
LeanGtk.Anim.ScrollPhysics.instDecidableEqMotion
LeanGtk.Anim.ScrollPhysics.instDecidableEqMotion.decEq
LeanGtk.Anim.ScrollPhysics.instReprBounds
LeanGtk.Anim.ScrollPhysics.instReprBounds.repr
LeanGtk.Anim.ScrollPhysics.instReprFlight
LeanGtk.Anim.ScrollPhysics.instReprFlight.repr
LeanGtk.Anim.ScrollPhysics.instReprMotion
LeanGtk.Anim.ScrollPhysics.instReprMotion.repr
LeanGtk.Anim.ScrollPhysics.instReprState
LeanGtk.Anim.ScrollPhysics.instReprState.repr
```

### `LeanGtk.Anim.Spring`

```text
LeanGtk.Anim.Spring
LeanGtk.Anim.Spring.Config
LeanGtk.Anim.Spring.Config.damping
LeanGtk.Anim.Spring.Config.diagnostic
LeanGtk.Anim.Spring.Config.duration
LeanGtk.Anim.Spring.Config.duration_pos
LeanGtk.Anim.Spring.Config.mk
LeanGtk.Anim.Spring.Config.requested
LeanGtk.Anim.Spring.Config.response
LeanGtk.Anim.Spring.Config.weights
LeanGtk.Anim.Spring.State
LeanGtk.Anim.Spring.State.mk
LeanGtk.Anim.Spring.State.ofUnits
LeanGtk.Anim.Spring.State.position
LeanGtk.Anim.Spring.State.positionTicks
LeanGtk.Anim.Spring.State.position_ofUnits
LeanGtk.Anim.Spring.State.velocity
LeanGtk.Anim.Spring.State.velocityTicks
LeanGtk.Anim.Spring.State.velocity_ofUnits
LeanGtk.Anim.Spring.Weights
LeanGtk.Anim.Spring.Weights.divisor
LeanGtk.Anim.Spring.Weights.integrate
LeanGtk.Anim.Spring.Weights.integrate_add
LeanGtk.Anim.Spring.Weights.mk
LeanGtk.Anim.Spring.Weights.momentum
LeanGtk.Anim.Spring.Weights.positive
LeanGtk.Anim.Spring.Weights.pull
LeanGtk.Anim.Spring.Weights.step
LeanGtk.Anim.Spring.Weights.step_rest
LeanGtk.Anim.Spring.deadline
LeanGtk.Anim.Spring.diagnostic
LeanGtk.Anim.Spring.duration
LeanGtk.Anim.Spring.duration_bounds
LeanGtk.Anim.Spring.initial
LeanGtk.Anim.Spring.instDecidableEqConfig
LeanGtk.Anim.Spring.instDecidableEqConfig.decEq
LeanGtk.Anim.Spring.instDecidableEqState
LeanGtk.Anim.Spring.instDecidableEqState.decEq
LeanGtk.Anim.Spring.instDecidableEqWeights
LeanGtk.Anim.Spring.instDecidableEqWeights.decEq
LeanGtk.Anim.Spring.instReprConfig
LeanGtk.Anim.Spring.instReprConfig.repr
LeanGtk.Anim.Spring.instReprState
LeanGtk.Anim.Spring.instReprState.repr
LeanGtk.Anim.Spring.instReprWeights
LeanGtk.Anim.Spring.instReprWeights.repr
LeanGtk.Anim.Spring.mk
LeanGtk.Anim.Spring.progress
LeanGtk.Anim.Spring.retarget
LeanGtk.Anim.Spring.sample
LeanGtk.Anim.Spring.sample_end
LeanGtk.Anim.Spring.sample_initial
LeanGtk.Anim.Spring.sample_retarget
LeanGtk.Anim.Spring.sample_start
LeanGtk.Anim.Spring.start
LeanGtk.Anim.Spring.startTime
LeanGtk.Anim.Spring.stepNs
LeanGtk.Anim.Spring.steps_bound
LeanGtk.Anim.Spring.target
LeanGtk.Anim.Spring.weights
LeanGtk.Anim.instDecidableEqSpring
LeanGtk.Anim.instDecidableEqSpring.decEq
LeanGtk.Anim.instReprSpring
LeanGtk.Anim.instReprSpring.repr
```

### `LeanGtk.Anim.Timeline`

```text
LeanGtk.Anim.Frame
LeanGtk.Anim.Frame.axes
LeanGtk.Anim.Frame.mk
LeanGtk.Anim.Frame.rest
LeanGtk.Anim.Frame.value
LeanGtk.Anim.Motion
LeanGtk.Anim.Motion.curve
LeanGtk.Anim.Motion.spring
LeanGtk.Anim.SpringSpace
LeanGtk.Anim.SpringSpace.assemble
LeanGtk.Anim.SpringSpace.mk
LeanGtk.Anim.Timeline
LeanGtk.Anim.Timeline.active
LeanGtk.Anim.Timeline.deadline
LeanGtk.Anim.Timeline.diagnostic
LeanGtk.Anim.Timeline.duration
LeanGtk.Anim.Timeline.frame
LeanGtk.Anim.Timeline.frame_end
LeanGtk.Anim.Timeline.frame_initial
LeanGtk.Anim.Timeline.frame_retarget
LeanGtk.Anim.Timeline.frame_start
LeanGtk.Anim.Timeline.initial
LeanGtk.Anim.Timeline.mk
LeanGtk.Anim.Timeline.motion
LeanGtk.Anim.Timeline.retarget
LeanGtk.Anim.Timeline.retarget_axes
LeanGtk.Anim.Timeline.sample
LeanGtk.Anim.Timeline.schedule
LeanGtk.Anim.Timeline.start
LeanGtk.Anim.Timeline.startTime
LeanGtk.Anim.Timeline.target
LeanGtk.Anim.instDecidableEqFrame
LeanGtk.Anim.instDecidableEqFrame.decEq
LeanGtk.Anim.instDecidableEqMotion
LeanGtk.Anim.instDecidableEqMotion.decEq
LeanGtk.Anim.instDecidableEqTimeline
LeanGtk.Anim.instDecidableEqTimeline.decEq
LeanGtk.Anim.instReprFrame
LeanGtk.Anim.instReprFrame.repr
LeanGtk.Anim.instReprMotion
LeanGtk.Anim.instReprMotion.repr
LeanGtk.Anim.instReprTimeline
LeanGtk.Anim.instReprTimeline.repr
LeanGtk.Anim.instSpringSpaceLen
LeanGtk.Anim.instSpringSpacePoint
LeanGtk.Anim.instSpringSpaceRect
LeanGtk.Anim.instSpringSpaceRgba
LeanGtk.Anim.instSpringSpaceSize
LeanGtk.Anim.instSpringSpaceUInt8
LeanGtk.Animation
LeanGtk.Animation.curve
LeanGtk.Animation.diagnostic
LeanGtk.Animation.duration
LeanGtk.Animation.duration_le
LeanGtk.Animation.easeIn
LeanGtk.Animation.easeInOut
LeanGtk.Animation.easeOut
LeanGtk.Animation.immediate
LeanGtk.Animation.linear
LeanGtk.Animation.oscillator
LeanGtk.Animation.spring
LeanGtk.instDecidableEqAnimation
LeanGtk.instDecidableEqAnimation.decEq
LeanGtk.instReprAnimation
LeanGtk.instReprAnimation.repr
```

### `LeanGtk.Anim.Transaction`

```text
LeanGtk.Anim.Attribute
LeanGtk.Anim.Attribute.Value
LeanGtk.Anim.Attribute.background
LeanGtk.Anim.Attribute.foreground
LeanGtk.Anim.Attribute.frame
LeanGtk.Anim.Attribute.opacity
LeanGtk.Anim.Attribute.textOrigin
LeanGtk.Anim.Attributes
LeanGtk.Anim.Attributes.background
LeanGtk.Anim.Attributes.foreground
LeanGtk.Anim.Attributes.frame
LeanGtk.Anim.Attributes.get
LeanGtk.Anim.Attributes.mk
LeanGtk.Anim.Attributes.opacity
LeanGtk.Anim.Attributes.textOrigin
LeanGtk.Anim.Transaction
LeanGtk.Anim.Transaction.after
LeanGtk.Anim.Transaction.animation
LeanGtk.Anim.Transaction.animation_iff
LeanGtk.Anim.Transaction.before
LeanGtk.Anim.Transaction.changed
LeanGtk.Anim.Transaction.channels
LeanGtk.Anim.Transaction.latest
LeanGtk.Anim.Transaction.mem_channels
LeanGtk.Anim.Transaction.mk
LeanGtk.Anim.Transaction.reduceMotion
LeanGtk.Anim.Transaction.request
LeanGtk.Anim.instDecidableEqAttribute
LeanGtk.Anim.instDecidableEqAttributes
LeanGtk.Anim.instDecidableEqAttributes.decEq
LeanGtk.Anim.instDecidableEqTransaction
LeanGtk.Anim.instDecidableEqTransaction.decEq
LeanGtk.Anim.instDecidableEqValue
LeanGtk.Anim.instReprAttribute
LeanGtk.Anim.instReprAttribute.repr
LeanGtk.Anim.instReprAttributes
LeanGtk.Anim.instReprAttributes.repr
LeanGtk.Anim.instReprTransaction
LeanGtk.Anim.instReprTransaction.repr
```

### `LeanGtk.Anim.Transition`

```text
LeanGtk.Transition
LeanGtk.Transition.Edge
LeanGtk.Transition.Edge.bottom
LeanGtk.Transition.Edge.leading
LeanGtk.Transition.Edge.top
LeanGtk.Transition.Edge.trailing
LeanGtk.Transition.Phase
LeanGtk.Transition.Phase.insertion
LeanGtk.Transition.Phase.removal
LeanGtk.Transition.Pose
LeanGtk.Transition.Pose.descendant
LeanGtk.Transition.Pose.deviceMap
LeanGtk.Transition.Pose.mk
LeanGtk.Transition.Pose.opacity
LeanGtk.Transition.Pose.point
LeanGtk.Transition.Pose.rect
LeanGtk.Transition.Pose.root
LeanGtk.Transition.Pose.transform
LeanGtk.Transition.away
LeanGtk.Transition.combined
LeanGtk.Transition.enterX
LeanGtk.Transition.exitX
LeanGtk.Transition.factor
LeanGtk.Transition.fade
LeanGtk.Transition.identity
LeanGtk.Transition.inserted
LeanGtk.Transition.instDecidableEqEdge
LeanGtk.Transition.instDecidableEqPhase
LeanGtk.Transition.instDecidableEqPose
LeanGtk.Transition.instDecidableEqPose.decEq
LeanGtk.Transition.instReprEdge
LeanGtk.Transition.instReprEdge.repr
LeanGtk.Transition.instReprPhase
LeanGtk.Transition.instReprPhase.repr
LeanGtk.Transition.instReprPose
LeanGtk.Transition.instReprPose.repr
LeanGtk.Transition.move
LeanGtk.Transition.opacity
LeanGtk.Transition.opacity_le
LeanGtk.Transition.pose
LeanGtk.Transition.pose_clamp
LeanGtk.Transition.removing
LeanGtk.Transition.sample
LeanGtk.Transition.scale
LeanGtk.Transition.slide
LeanGtk.Transition.transaction
LeanGtk.Transition.y
LeanGtk.instDecidableEqTransition
LeanGtk.instDecidableEqTransition.decEq
LeanGtk.instReprTransition
LeanGtk.instReprTransition.repr
```

### `LeanGtk.App.Activation`

```text
LeanGtk.Activation.State
LeanGtk.Activation.State.Recorded
LeanGtk.Activation.State.accepts
LeanGtk.Activation.State.accepts_iff
LeanGtk.Activation.State.deadline?
LeanGtk.Activation.State.deadline_isSome
LeanGtk.Activation.State.deadline_recorded
LeanGtk.Activation.State.initial
LeanGtk.Activation.State.initial_empty
LeanGtk.Activation.State.issued
LeanGtk.Activation.State.minted
LeanGtk.Activation.State.now
LeanGtk.Activation.State.observe
LeanGtk.Activation.State.observe_recorded
LeanGtk.Activation.State.reserve
LeanGtk.Activation.State.reserve_accepts
LeanGtk.Activation.State.tick
LeanGtk.Activation.State.tick_recorded
LeanGtk.Activation.genuine
LeanGtk.Duration
LeanGtk.Instant
LeanGtk.UserActivation
LeanGtk.UserActivation.serial
LeanGtk.instDecidableEqUserActivation
LeanGtk.instDecidableEqUserActivation.decEq
LeanGtk.instReprUserActivation
LeanGtk.instReprUserActivation.repr
```

### `LeanGtk.App.Animation`

```text
LeanGtk.WindowAnimation.Bindings
LeanGtk.WindowAnimation.ControlFrame
LeanGtk.WindowAnimation.ControlFrame.errors
LeanGtk.WindowAnimation.ControlFrame.mk
LeanGtk.WindowAnimation.ControlFrame.painted
LeanGtk.WindowAnimation.ControlFrame.state
LeanGtk.WindowAnimation.Controls
LeanGtk.WindowAnimation.Controls.deadlines
LeanGtk.WindowAnimation.Controls.live
LeanGtk.WindowAnimation.Controls.mk
LeanGtk.WindowAnimation.Controls.publish
LeanGtk.WindowAnimation.Controls.publish_ok
LeanGtk.WindowAnimation.Controls.running
LeanGtk.WindowAnimation.Controls.stage
LeanGtk.WindowAnimation.Controls.targets
LeanGtk.WindowAnimation.Output
LeanGtk.WindowAnimation.Output.errors
LeanGtk.WindowAnimation.Output.frame
LeanGtk.WindowAnimation.Output.mk
LeanGtk.WindowAnimation.Output.state
LeanGtk.WindowAnimation.State
LeanGtk.WindowAnimation.State.accept
LeanGtk.WindowAnimation.State.accept_append
LeanGtk.WindowAnimation.State.advance
LeanGtk.WindowAnimation.State.allDeadlines
LeanGtk.WindowAnimation.State.armAll
LeanGtk.WindowAnimation.State.clock
LeanGtk.WindowAnimation.State.controls
LeanGtk.WindowAnimation.State.forceReduce
LeanGtk.WindowAnimation.State.mem_updates
LeanGtk.WindowAnimation.State.mk
LeanGtk.WindowAnimation.State.pending
LeanGtk.WindowAnimation.State.plan
LeanGtk.WindowAnimation.State.planAll
LeanGtk.WindowAnimation.State.planAll_frame
LeanGtk.WindowAnimation.State.plan_frame
LeanGtk.WindowAnimation.State.project
LeanGtk.WindowAnimation.State.project_ok
LeanGtk.WindowAnimation.State.publish
LeanGtk.WindowAnimation.State.publish_ok
LeanGtk.WindowAnimation.State.samples
LeanGtk.WindowAnimation.State.samples_eq
LeanGtk.WindowAnimation.State.scroll
LeanGtk.WindowAnimation.State.stage
LeanGtk.WindowAnimation.State.targets
LeanGtk.WindowAnimation.State.tracks
LeanGtk.WindowAnimation.State.updates
LeanGtk.WindowAnimation.deadlines
LeanGtk.WindowAnimation.instHashableOwner
LeanGtk.WindowAnimation.transitionDeadlines
```

### `LeanGtk.App.Appearance`

```text
LeanGtk.Appearance.install
LeanGtk.Appearance.resolve
```

### `LeanGtk.App.Clipboard`

```text
LeanGtk.Clipboard.Channel
LeanGtk.Clipboard.Channel.clipboard
LeanGtk.Clipboard.Channel.primary
LeanGtk.Clipboard.Payload
LeanGtk.Clipboard.Payload.bounded
LeanGtk.Clipboard.Payload.bytes
LeanGtk.Clipboard.Payload.exact
LeanGtk.Clipboard.Payload.mk
LeanGtk.Clipboard.Payload.text
LeanGtk.Clipboard.Payload.valid
LeanGtk.Clipboard.Request
LeanGtk.Clipboard.Request.copy
LeanGtk.Clipboard.Request.paste
LeanGtk.Clipboard.accepted
LeanGtk.Clipboard.command
LeanGtk.Clipboard.decode
LeanGtk.Clipboard.decode_bytes
LeanGtk.Clipboard.instDecidableEqChannel
LeanGtk.Clipboard.instReprChannel
LeanGtk.Clipboard.instReprChannel.repr
LeanGtk.Clipboard.request
LeanGtk.Clipboard.write
LeanGtk.Clipboard.write_ok
```

### `LeanGtk.App.Cmd`

```text
LeanGtk.Activation.Action
LeanGtk.Activation.Action.clock
LeanGtk.Activation.Action.command
LeanGtk.Activation.Action.input
LeanGtk.Activation.Issued
LeanGtk.Activation.advance
LeanGtk.Activation.clock_le
LeanGtk.Activation.dispatch_recent
LeanGtk.Activation.now_mono
LeanGtk.Activation.recorded_issued
LeanGtk.Activation.replay
LeanGtk.Builtin
LeanGtk.Builtin.after
LeanGtk.Builtin.announce
LeanGtk.Builtin.clipboardRead
LeanGtk.Builtin.closeWindow
LeanGtk.Builtin.focus
LeanGtk.Builtin.quit
LeanGtk.Builtin.scrollTo
LeanGtk.Builtin.task
LeanGtk.Cmd
LeanGtk.Cmd.after
LeanGtk.Cmd.announce
LeanGtk.Cmd.app
LeanGtk.Cmd.clipboardRead
LeanGtk.Cmd.clipboardWrite
LeanGtk.Cmd.closeWindow
LeanGtk.Cmd.denied
LeanGtk.Cmd.execute
LeanGtk.Cmd.execute_app
LeanGtk.Cmd.execute_checked
LeanGtk.Cmd.execute_guarded
LeanGtk.Cmd.focus
LeanGtk.Cmd.guarded
LeanGtk.Cmd.notify
LeanGtk.Cmd.openDialog
LeanGtk.Cmd.openURI
LeanGtk.Cmd.quit
LeanGtk.Cmd.removeNotification
LeanGtk.Cmd.scrollTo
LeanGtk.Cmd.startDrag
LeanGtk.Cmd.task
LeanGtk.DialogMode
LeanGtk.DialogMode.directory
LeanGtk.DialogMode.openFile
LeanGtk.DialogMode.saveFile
LeanGtk.DialogRequest
LeanGtk.DialogRequest.id
LeanGtk.DialogRequest.mk
LeanGtk.DialogRequest.mode
LeanGtk.DialogRequest.title
LeanGtk.Dispatch
LeanGtk.Dispatch.app
LeanGtk.Dispatch.builtin
LeanGtk.Dispatch.privileged
LeanGtk.EffectId
LeanGtk.NotificationPriority
LeanGtk.NotificationPriority.high
LeanGtk.NotificationPriority.low
LeanGtk.NotificationPriority.normal
LeanGtk.NotificationPriority.urgent
LeanGtk.NotificationRequest
LeanGtk.NotificationRequest.body
LeanGtk.NotificationRequest.id
LeanGtk.NotificationRequest.mk
LeanGtk.NotificationRequest.priority
LeanGtk.NotificationRequest.title
LeanGtk.Privileged
LeanGtk.Privileged.clipboardWrite
LeanGtk.Privileged.notify
LeanGtk.Privileged.openDialog
LeanGtk.Privileged.openURI
LeanGtk.Privileged.removeNotification
LeanGtk.Privileged.startDrag
LeanGtk.Task
LeanGtk.Task.mk
LeanGtk.Task.run
LeanGtk.TaskId
LeanGtk.instDecidableEqDialogMode
LeanGtk.instDecidableEqDialogRequest
LeanGtk.instDecidableEqDialogRequest.decEq
LeanGtk.instDecidableEqNotificationPriority
LeanGtk.instDecidableEqNotificationRequest
LeanGtk.instDecidableEqNotificationRequest.decEq
LeanGtk.instDecidableEqPrivileged
LeanGtk.instDecidableEqPrivileged.decEq
LeanGtk.instReprDialogMode
LeanGtk.instReprDialogMode.repr
LeanGtk.instReprDialogRequest
LeanGtk.instReprDialogRequest.repr
LeanGtk.instReprNotificationPriority
LeanGtk.instReprNotificationPriority.repr
LeanGtk.instReprNotificationRequest
LeanGtk.instReprNotificationRequest.repr
LeanGtk.instReprPrivileged
LeanGtk.instReprPrivileged.repr
```

### `LeanGtk.App.Commands`

```text
LeanGtk.Commands.Advances
LeanGtk.Commands.Assigned
LeanGtk.Commands.Job
LeanGtk.Commands.Job.id
LeanGtk.Commands.Job.mk
LeanGtk.Commands.Job.owner
LeanGtk.Commands.Numbered
LeanGtk.Commands.Output
LeanGtk.Commands.Output.closeWindow
LeanGtk.Commands.Output.commands
LeanGtk.Commands.Output.effects
LeanGtk.Commands.Output.errors
LeanGtk.Commands.Output.focusRequests
LeanGtk.Commands.Output.guarded
LeanGtk.Commands.Output.mk
LeanGtk.Commands.Output.owner
LeanGtk.Commands.Output.quit
LeanGtk.Commands.Output.records
LeanGtk.Commands.Output.retry
LeanGtk.Commands.Output.scrollRequests
LeanGtk.Commands.Output.state
LeanGtk.Commands.Output.tasks
LeanGtk.Commands.Receipt
LeanGtk.Commands.Receipt.command
LeanGtk.Commands.Receipt.mk
LeanGtk.Commands.Receipt.request
LeanGtk.Commands.Request
LeanGtk.Commands.Request.announce
LeanGtk.Commands.Request.app
LeanGtk.Commands.Request.clipboardRead
LeanGtk.Commands.Request.closeWindow
LeanGtk.Commands.Request.denied
LeanGtk.Commands.Request.focus
LeanGtk.Commands.Request.privileged
LeanGtk.Commands.Request.quit
LeanGtk.Commands.Request.scheduled
LeanGtk.Commands.Request.scrollTo
LeanGtk.Commands.Request.task
LeanGtk.Commands.State
LeanGtk.Commands.State.effects
LeanGtk.Commands.State.effectsBound
LeanGtk.Commands.State.jobs
LeanGtk.Commands.State.jobsBound
LeanGtk.Commands.State.mk
LeanGtk.Commands.State.nextEffect
LeanGtk.Commands.State.nextTask
LeanGtk.Commands.State.timers
LeanGtk.Commands.acknowledge
LeanGtk.Commands.acknowledged
LeanGtk.Commands.appEffect
LeanGtk.Commands.cancelAll
LeanGtk.Commands.cancelDead
LeanGtk.Commands.cancelled
LeanGtk.Commands.commandScroll
LeanGtk.Commands.effect?
LeanGtk.Commands.effectDone
LeanGtk.Commands.guarded_source
LeanGtk.Commands.host_order
LeanGtk.Commands.instDecidableEqJob
LeanGtk.Commands.instDecidableEqJob.decEq
LeanGtk.Commands.instReprJob
LeanGtk.Commands.instReprJob.repr
LeanGtk.Commands.issue
LeanGtk.Commands.issued
LeanGtk.Commands.issued_guard
LeanGtk.Commands.live
LeanGtk.Commands.run
LeanGtk.Commands.run_cons
LeanGtk.Commands.scroll_order
LeanGtk.Commands.task?
LeanGtk.Commands.taskDone
LeanGtk.Commands.task_live
LeanGtk.Commands.task_payload
LeanGtk.Commands.transcript
```

### `LeanGtk.App.ControlState`

```text
LeanGtk.LaidOut.buttonColors
LeanGtk.LaidOut.controlState
LeanGtk.LaidOut.control_disabled
LeanGtk.LaidOut.control_focused
LeanGtk.LaidOut.control_pressed
```

### `LeanGtk.App.Embed`

```text
LeanGtk.Embed.Batch
LeanGtk.Embed.Batch.blockedSlots
LeanGtk.Embed.Batch.cancelTasks
LeanGtk.Embed.Batch.errors
LeanGtk.Embed.Batch.exit
LeanGtk.Embed.Batch.frame
LeanGtk.Embed.Batch.mk
LeanGtk.Embed.Batch.ops
LeanGtk.Embed.Batch.present
LeanGtk.Embed.Batch.published
LeanGtk.Embed.Batch.wakeAt
LeanGtk.Embed.Input
LeanGtk.Embed.Input.acknowledge
LeanGtk.Embed.Input.appearance
LeanGtk.Embed.Input.clipboardReply
LeanGtk.Embed.Input.clock
LeanGtk.Embed.Input.effectDone
LeanGtk.Embed.Input.native
LeanGtk.Embed.Input.resume
LeanGtk.Embed.Input.scale
LeanGtk.Embed.Input.taskDone
LeanGtk.Embed.Op
LeanGtk.Embed.Op.announce
LeanGtk.Embed.Op.app
LeanGtk.Embed.Op.clipboardRead
LeanGtk.Embed.Op.privileged
LeanGtk.Embed.Op.task
LeanGtk.Embed.Session
LeanGtk.Embed.Session.deferred
LeanGtk.Embed.Session.more
LeanGtk.Embed.Session.pending
LeanGtk.Embed.Session.program
LeanGtk.Embed.Session.select
LeanGtk.Embed.Session.state
LeanGtk.Embed.Session.step
LeanGtk.Embed.batch
LeanGtk.Embed.operation
LeanGtk.Embed.start
```

### `LeanGtk.App.Field`

```text
LeanGtk.TextField.copyCmd
LeanGtk.TextField.copy_denied
LeanGtk.TextField.cutCmd
LeanGtk.TextField.pasteCmd
```

### `LeanGtk.App.Frame`

```text
LeanGtk.PresentOp
LeanGtk.PresentOp.bytes
LeanGtk.PresentOp.format
LeanGtk.PresentOp.mk
LeanGtk.PresentOp.rect
LeanGtk.Presentation.Front
LeanGtk.Presentation.Front.correct
LeanGtk.Presentation.Front.displayList
LeanGtk.Presentation.Front.mk
LeanGtk.Presentation.Front.surface
LeanGtk.Presentation.Front.target
LeanGtk.Presentation.Output
LeanGtk.Presentation.Output.delta
LeanGtk.Presentation.Output.front
LeanGtk.Presentation.Output.mk
LeanGtk.Presentation.Output.ops
LeanGtk.Presentation.Output.snapshot
LeanGtk.Presentation.Target
LeanGtk.Presentation.Target.background
LeanGtk.Presentation.Target.force
LeanGtk.Presentation.Target.format
LeanGtk.Presentation.Target.h
LeanGtk.Presentation.Target.mk
LeanGtk.Presentation.Target.w
LeanGtk.Presentation.changed_dirty
LeanGtk.Presentation.dirty
LeanGtk.Presentation.fresh
LeanGtk.Presentation.instDecidableReusable
LeanGtk.Presentation.present
LeanGtk.Presentation.present_ok
LeanGtk.Presentation.reusable
LeanGtk.Presentation.run
LeanGtk.Presentation.runLocal
LeanGtk.Presentation.upload
LeanGtk.Presentation.uploadRect
LeanGtk.Presentation.upload_covers
```

### `LeanGtk.App.Fs`

```text
LeanGtk.FileChooser.Input
LeanGtk.FileChooser.Input.reply
LeanGtk.FileChooser.Input.user
LeanGtk.FileChooser.Output
LeanGtk.FileChooser.Output.active
LeanGtk.FileChooser.Output.finished
LeanGtk.FileChooser.State
LeanGtk.FileChooser.State.candidate
LeanGtk.FileChooser.State.candidate_path
LeanGtk.FileChooser.State.limits
LeanGtk.FileChooser.State.listing
LeanGtk.FileChooser.State.mk
LeanGtk.FileChooser.State.name
LeanGtk.FileChooser.State.parents
LeanGtk.FileChooser.State.ticket
LeanGtk.FileChooser.State.view
LeanGtk.FileChooser.Ticket
LeanGtk.FileChooser.Ticket.dialog
LeanGtk.FileChooser.Ticket.directory
LeanGtk.FileChooser.Ticket.generation
LeanGtk.FileChooser.Ticket.mk
LeanGtk.FileChooser.basename
LeanGtk.FileChooser.child
LeanGtk.FileChooser.instDecidableEqInput
LeanGtk.FileChooser.instDecidableEqInput.decEq
LeanGtk.FileChooser.instDecidableEqTicket
LeanGtk.FileChooser.instDecidableEqTicket.decEq
LeanGtk.FileChooser.instReprInput
LeanGtk.FileChooser.instReprInput.repr
LeanGtk.FileChooser.instReprTicket
LeanGtk.FileChooser.instReprTicket.repr
LeanGtk.FileChooser.start
LeanGtk.FileChooser.step
LeanGtk.FsRequest
LeanGtk.FsRequest.list
LeanGtk.Grant
LeanGtk.Grant.dialog
LeanGtk.Grant.mk
LeanGtk.Grant.path
LeanGtk.instDecidableEqFsRequest
LeanGtk.instDecidableEqFsRequest.decEq
LeanGtk.instDecidableEqGrant
LeanGtk.instDecidableEqGrant.decEq
LeanGtk.instReprFsRequest
LeanGtk.instReprFsRequest.repr
LeanGtk.instReprGrant
LeanGtk.instReprGrant.repr
```

### `LeanGtk.App.GameLoop`

```text
LeanGtk.GameLoop.Batch
LeanGtk.GameLoop.Batch.clock
LeanGtk.GameLoop.Batch.dropped
LeanGtk.GameLoop.Batch.mk
LeanGtk.GameLoop.Batch.run
LeanGtk.GameLoop.Batch.steps
LeanGtk.GameLoop.Clock
LeanGtk.GameLoop.Clock.advance
LeanGtk.GameLoop.Clock.bounded
LeanGtk.GameLoop.Clock.fraction
LeanGtk.GameLoop.Clock.last
LeanGtk.GameLoop.Clock.mk
LeanGtk.GameLoop.Rate
LeanGtk.GameLoop.Rate.cap
LeanGtk.GameLoop.Rate.hz
LeanGtk.GameLoop.Rate.mk
LeanGtk.GameLoop.Rate.positive
LeanGtk.GameLoop.instDecidableEqBatch
LeanGtk.GameLoop.instDecidableEqBatch.decEq
LeanGtk.GameLoop.instDecidableEqClock
LeanGtk.GameLoop.instDecidableEqClock.decEq
LeanGtk.GameLoop.instReprBatch
LeanGtk.GameLoop.instReprBatch.repr
LeanGtk.GameLoop.instReprClock
LeanGtk.GameLoop.instReprClock.repr
LeanGtk.GameLoop.subscriptions
```

### `LeanGtk.App.Host`

```text
LeanGtk.Host.Config
LeanGtk.Host.Config.frameCap
LeanGtk.Host.Config.interval
LeanGtk.Host.Config.mk
LeanGtk.Host.Config.routing
LeanGtk.Host.Output
LeanGtk.Host.Output.blockedSlots
LeanGtk.Host.Output.cancelTasks
LeanGtk.Host.Output.errors
LeanGtk.Host.Output.events
LeanGtk.Host.Output.mk
LeanGtk.Host.Output.retry
LeanGtk.Host.Output.settled
LeanGtk.Host.Output.state
LeanGtk.Host.Output.take
LeanGtk.Host.Pending
LeanGtk.Host.Pending.animation
LeanGtk.Host.Pending.deliver
LeanGtk.Host.Pending.message
LeanGtk.Host.Pending.mk
LeanGtk.Host.Pending.owner
LeanGtk.Host.Portion
LeanGtk.Host.Portion.items
LeanGtk.Host.Portion.messages
LeanGtk.Host.Portion.mk
LeanGtk.Host.Portion.state
LeanGtk.Host.Portion.transaction_messages
LeanGtk.Host.Portion.transactions
LeanGtk.Host.State
LeanGtk.Host.State.clock
LeanGtk.Host.State.commands
LeanGtk.Host.State.frameAnchor
LeanGtk.Host.State.mk
LeanGtk.Host.State.queue
LeanGtk.Host.State.route
LeanGtk.Host.actions
LeanGtk.Host.animation
LeanGtk.Host.clock
LeanGtk.Host.clock_activation
LeanGtk.Host.close
LeanGtk.Host.drain
LeanGtk.Host.drain_order
LeanGtk.Host.due
LeanGtk.Host.due_limit
LeanGtk.Host.effectDone
LeanGtk.Host.enqueue
LeanGtk.Host.enqueueTransactions
LeanGtk.Host.idle
LeanGtk.Host.input
LeanGtk.Host.input_activation
LeanGtk.Host.message_live
LeanGtk.Host.native
LeanGtk.Host.native_state
LeanGtk.Host.offer
LeanGtk.Host.offer_order
LeanGtk.Host.partition
LeanGtk.Host.plan
LeanGtk.Host.present
LeanGtk.Host.present_activation
LeanGtk.Host.present_registration
LeanGtk.Host.present_root
LeanGtk.Host.present_tasks
LeanGtk.Host.reconcile
LeanGtk.Host.replay_input
LeanGtk.Host.rescale
LeanGtk.Host.rescale_preserves
LeanGtk.Host.retain
LeanGtk.Host.retry_preserves
LeanGtk.Host.routing
LeanGtk.Host.taskDone
LeanGtk.HostInput
LeanGtk.HostInput.acknowledge
LeanGtk.HostInput.appearance
LeanGtk.HostInput.clock
LeanGtk.HostInput.display
LeanGtk.HostInput.effectDone
LeanGtk.HostInput.native
LeanGtk.HostInput.pump
LeanGtk.HostInput.retry
LeanGtk.HostInput.scale
LeanGtk.HostInput.taskDone
```

### `LeanGtk.App.MenuCommands`

```text
LeanGtk.MenuCommands.Command
LeanGtk.MenuCommands.Command.allowRepeat
LeanGtk.MenuCommands.Command.enabled
LeanGtk.MenuCommands.Command.group
LeanGtk.MenuCommands.Command.key
LeanGtk.MenuCommands.Command.message
LeanGtk.MenuCommands.Command.mk
LeanGtk.MenuCommands.Command.row
LeanGtk.MenuCommands.Command.scope
LeanGtk.MenuCommands.Command.shortcut
LeanGtk.MenuCommands.Command.title
LeanGtk.MenuCommands.Row
LeanGtk.MenuCommands.Row.allowRepeat
LeanGtk.MenuCommands.Row.binding
LeanGtk.MenuCommands.Row.group
LeanGtk.MenuCommands.Row.item
LeanGtk.MenuCommands.Row.mk
LeanGtk.MenuCommands.Row.scope
LeanGtk.MenuCommands.Table
LeanGtk.MenuCommands.Table.groups
LeanGtk.MenuCommands.Table.install
LeanGtk.MenuCommands.Table.items
LeanGtk.MenuCommands.Table.route
LeanGtk.MenuCommands.Table.rows
LeanGtk.MenuCommands.Table.shortcuts
LeanGtk.MenuCommands.build
```

### `LeanGtk.App.NesShell`

```text
LeanGtk.NesShell.Core
LeanGtk.NesShell.Core.mk
LeanGtk.NesShell.Core.signal
LeanGtk.NesShell.Core.tick
LeanGtk.NesShell.Core.x
LeanGtk.NesShell.Fx
LeanGtk.NesShell.Fx.pcm
LeanGtk.NesShell.Model
LeanGtk.NesShell.Model.clock
LeanGtk.NesShell.Model.core
LeanGtk.NesShell.Model.dialog
LeanGtk.NesShell.Model.dropped
LeanGtk.NesShell.Model.drops
LeanGtk.NesShell.Model.error
LeanGtk.NesShell.Model.frame
LeanGtk.NesShell.Model.keys
LeanGtk.NesShell.Model.lastEdge
LeanGtk.NesShell.Model.mk
LeanGtk.NesShell.Model.nextDialog
LeanGtk.NesShell.Model.opened
LeanGtk.NesShell.Msg
LeanGtk.NesShell.Msg.choose
LeanGtk.NesShell.Msg.dropped
LeanGtk.NesShell.Msg.frame
LeanGtk.NesShell.Msg.gesture
LeanGtk.NesShell.Msg.key
LeanGtk.NesShell.Msg.window
LeanGtk.NesShell.Pad
LeanGtk.NesShell.Pad.left
LeanGtk.NesShell.Pad.mk
LeanGtk.NesShell.Pad.right
LeanGtk.NesShell.Pad.signal
LeanGtk.NesShell.advance
LeanGtk.NesShell.consume
LeanGtk.NesShell.framebuffer
LeanGtk.NesShell.initial
LeanGtk.NesShell.instDecidableEqCore
LeanGtk.NesShell.instDecidableEqCore.decEq
LeanGtk.NesShell.instReprCore
LeanGtk.NesShell.instReprCore.repr
LeanGtk.NesShell.palette
LeanGtk.NesShell.program
LeanGtk.NesShell.tickTime
LeanGtk.NesShell.title
LeanGtk.NesShell.update
```

### `LeanGtk.App.PdfShell`

```text
LeanGtk.PdfShell.Fx
LeanGtk.PdfShell.Fx.render
LeanGtk.PdfShell.Model
LeanGtk.PdfShell.Model.canvas
LeanGtk.PdfShell.Model.context
LeanGtk.PdfShell.Model.dialog
LeanGtk.PdfShell.Model.error
LeanGtk.PdfShell.Model.full
LeanGtk.PdfShell.Model.grant
LeanGtk.PdfShell.Model.mac
LeanGtk.PdfShell.Model.marked
LeanGtk.PdfShell.Model.menu
LeanGtk.PdfShell.Model.mk
LeanGtk.PdfShell.Model.nextDialog
LeanGtk.PdfShell.Model.note
LeanGtk.PdfShell.Model.outline
LeanGtk.PdfShell.Model.overflow
LeanGtk.PdfShell.Model.panel
LeanGtk.PdfShell.Model.query
LeanGtk.PdfShell.Model.redo
LeanGtk.PdfShell.Model.sidebarOffset
LeanGtk.PdfShell.Model.status
LeanGtk.PdfShell.Model.undo
LeanGtk.PdfShell.Model.window
LeanGtk.PdfShell.Model.zoom
LeanGtk.PdfShell.Msg
LeanGtk.PdfShell.Msg.choose
LeanGtk.PdfShell.Msg.edit
LeanGtk.PdfShell.Msg.file
LeanGtk.PdfShell.Msg.full
LeanGtk.PdfShell.Msg.gesture
LeanGtk.PdfShell.Msg.jump
LeanGtk.PdfShell.Msg.marks
LeanGtk.PdfShell.Msg.menu
LeanGtk.PdfShell.Msg.outline
LeanGtk.PdfShell.Msg.overflow
LeanGtk.PdfShell.Msg.pan
LeanGtk.PdfShell.Msg.panel
LeanGtk.PdfShell.Msg.query
LeanGtk.PdfShell.Msg.quit
LeanGtk.PdfShell.Msg.redo
LeanGtk.PdfShell.Msg.scale
LeanGtk.PdfShell.Msg.sidebar
LeanGtk.PdfShell.Msg.submit
LeanGtk.PdfShell.Msg.tile
LeanGtk.PdfShell.Msg.undo
LeanGtk.PdfShell.Msg.window
LeanGtk.PdfShell.Msg.zoom
LeanGtk.PdfShell.Panel
LeanGtk.PdfShell.Panel.confirm
LeanGtk.PdfShell.Panel.find
LeanGtk.PdfShell.Panel.go
LeanGtk.PdfShell.Panel.hint
LeanGtk.PdfShell.Panel.link
LeanGtk.PdfShell.Panel.note
LeanGtk.PdfShell.Reply
LeanGtk.PdfShell.Reply.image
LeanGtk.PdfShell.Reply.job
LeanGtk.PdfShell.Reply.mk
LeanGtk.PdfShell.Zoom
LeanGtk.PdfShell.Zoom.factor
LeanGtk.PdfShell.Zoom.page
LeanGtk.PdfShell.Zoom.width
LeanGtk.PdfShell.annotations
LeanGtk.PdfShell.background
LeanGtk.PdfShell.budget
LeanGtk.PdfShell.commands
LeanGtk.PdfShell.destination
LeanGtk.PdfShell.instDecidableEqPanel
LeanGtk.PdfShell.instDecidableEqZoom
LeanGtk.PdfShell.instDecidableEqZoom.decEq
LeanGtk.PdfShell.instReprZoom
LeanGtk.PdfShell.instReprZoom.repr
LeanGtk.PdfShell.opening
LeanGtk.PdfShell.pageCount
LeanGtk.PdfShell.pages
LeanGtk.PdfShell.program
LeanGtk.PdfShell.render
LeanGtk.PdfShell.sidebar
LeanGtk.PdfShell.tools
LeanGtk.PdfShell.update
LeanGtk.PdfShell.view
LeanGtk.PdfShell.workspace
```

### `LeanGtk.App.Program`

```text
LeanGtk.App.simple
LeanGtk.Program
LeanGtk.Program.init
LeanGtk.Program.mk
LeanGtk.Program.onEffect
LeanGtk.Program.scene
LeanGtk.Program.subscriptions
LeanGtk.Program.update
LeanGtk.Program.windows
```

### `LeanGtk.App.Queue`

```text
LeanGtk.BoundedQueue
LeanGtk.BoundedQueue.bounded
LeanGtk.BoundedQueue.drain
LeanGtk.BoundedQueue.drainFrame
LeanGtk.BoundedQueue.drain_spec
LeanGtk.BoundedQueue.items
LeanGtk.BoundedQueue.mk
LeanGtk.BoundedQueue.offer
LeanGtk.BoundedQueue.offerRaw
LeanGtk.EventQueue
LeanGtk.EventQueue.Coalesces
LeanGtk.EventQueue.compact
LeanGtk.EventQueue.compact_spec
LeanGtk.EventQueue.motion
LeanGtk.MsgQueue
```

### `LeanGtk.App.Route`

```text
LeanGtk.ControlInput.ofRoute
LeanGtk.Route.Config
LeanGtk.Route.Config.accept
LeanGtk.Route.Config.focusable
LeanGtk.Route.Config.handler
LeanGtk.Route.Config.mk
LeanGtk.Route.Config.observe
LeanGtk.Route.Config.onGesture
LeanGtk.Route.Config.permit
LeanGtk.Route.Config.recognizers
LeanGtk.Route.Config.secure
LeanGtk.Route.Config.shortcuts
LeanGtk.Route.Config.subscriptions
LeanGtk.Route.Contest
LeanGtk.Route.Contest.arena
LeanGtk.Route.Contest.drag
LeanGtk.Route.Contest.mk
LeanGtk.Route.Contest.recipient
LeanGtk.Route.DragSlot
LeanGtk.Route.DragSlot.mk
LeanGtk.Route.DragSlot.origin
LeanGtk.Route.DragSlot.owner
LeanGtk.Route.DragSlot.slot
LeanGtk.Route.Editor
LeanGtk.Route.Editor.commit_once
LeanGtk.Route.Editor.compose
LeanGtk.Route.Editor.composition
LeanGtk.Route.Editor.input
LeanGtk.Route.Editor.mk
LeanGtk.Route.Editor.owner
LeanGtk.Route.FileTargets
LeanGtk.Route.FileTargets.accepts
LeanGtk.Route.FileTargets.deliver
LeanGtk.Route.FileTargets.deliver_some
LeanGtk.Route.FileTargets.handler
LeanGtk.Route.FileTargets.tree
LeanGtk.Route.Output
LeanGtk.Route.Output.emissions
LeanGtk.Route.Output.errors
LeanGtk.Route.Output.events
LeanGtk.Route.Output.messages
LeanGtk.Route.Output.mk
LeanGtk.Route.Output.state
LeanGtk.Route.State
LeanGtk.Route.State.activation
LeanGtk.Route.State.approved
LeanGtk.Route.State.arm
LeanGtk.Route.State.barDrag
LeanGtk.Route.State.contest
LeanGtk.Route.State.dragClaim
LeanGtk.Route.State.editor
LeanGtk.Route.State.empty
LeanGtk.Route.State.focus
LeanGtk.Route.State.gate
LeanGtk.Route.State.grab
LeanGtk.Route.State.hover
LeanGtk.Route.State.hoverArena
LeanGtk.Route.State.initial
LeanGtk.Route.State.keyboard
LeanGtk.Route.State.mk
LeanGtk.Route.State.multiline
LeanGtk.Route.State.pointer
LeanGtk.Route.State.root
LeanGtk.Route.State.scope
LeanGtk.Route.State.scrollTo
LeanGtk.Route.State.session
LeanGtk.Route.State.stream
LeanGtk.Route.State.transfer
LeanGtk.Route.acceptsDrop
LeanGtk.Route.activeEditor
LeanGtk.Route.allowed
LeanGtk.Route.allowed_press
LeanGtk.Route.appearance
LeanGtk.Route.batch
LeanGtk.Route.batch_eq
LeanGtk.Route.batch_state
LeanGtk.Route.cancelPointer
LeanGtk.Route.clock
LeanGtk.Route.close
LeanGtk.Route.context
LeanGtk.Route.deadline
LeanGtk.Route.dropHandler
LeanGtk.Route.fileTargets
LeanGtk.Route.focused
LeanGtk.Route.frames
LeanGtk.Route.native
LeanGtk.Route.periodic
LeanGtk.Route.present
LeanGtk.Route.present_focus
LeanGtk.Route.present_keeps
LeanGtk.Route.present_lost
LeanGtk.Route.reference
LeanGtk.Route.requestFocus
LeanGtk.Route.requestFocus_registration
LeanGtk.Route.requestFocus_root
LeanGtk.Route.rescale
LeanGtk.Route.scopes
LeanGtk.Route.subscribed
LeanGtk.Route.transferEvent
LeanGtk.Route.transferEvent_delivered
LeanGtk.Route.visual
```

### `LeanGtk.App.Runtime`

```text
LeanGtk.HostOutput
LeanGtk.HostOutput.blockedSlots
LeanGtk.HostOutput.cancelTasks
LeanGtk.HostOutput.display
LeanGtk.HostOutput.effects
LeanGtk.HostOutput.errors
LeanGtk.HostOutput.events
LeanGtk.HostOutput.exit
LeanGtk.HostOutput.frame
LeanGtk.HostOutput.mk
LeanGtk.HostOutput.present
LeanGtk.HostOutput.processed
LeanGtk.HostOutput.published
LeanGtk.HostOutput.records
LeanGtk.HostOutput.retry
LeanGtk.HostOutput.retryCommands
LeanGtk.HostOutput.tasks
LeanGtk.HostOutput.wakeAt
LeanGtk.Runtime.Cache
LeanGtk.Runtime.Cache.bounded
LeanGtk.Runtime.Cache.capture
LeanGtk.Runtime.Cache.mk
LeanGtk.Runtime.Cache.toFront
LeanGtk.Runtime.Config
LeanGtk.Runtime.Config.applicationName
LeanGtk.Runtime.Config.context
LeanGtk.Runtime.Config.controlMotion
LeanGtk.Runtime.Config.host
LeanGtk.Runtime.Config.mk
LeanGtk.Runtime.Config.target
LeanGtk.Runtime.Mode
LeanGtk.Runtime.Mode.application
LeanGtk.Runtime.Mode.edit
LeanGtk.Runtime.Mode.localState
LeanGtk.Runtime.Mode.ordinary
LeanGtk.Runtime.Mode.prepare
LeanGtk.Runtime.Prepared
LeanGtk.Runtime.Prepared.animation
LeanGtk.Runtime.Prepared.base
LeanGtk.Runtime.Prepared.capture
LeanGtk.Runtime.Prepared.controls
LeanGtk.Runtime.Prepared.frame
LeanGtk.Runtime.Prepared.layers
LeanGtk.Runtime.Prepared.mk
LeanGtk.Runtime.Prepared.painted
LeanGtk.Runtime.Prepared.scroll
LeanGtk.Runtime.Prepared.snapshot
LeanGtk.Runtime.Prepared.source
LeanGtk.Runtime.Publication
LeanGtk.Runtime.Publication.blockedSlots
LeanGtk.Runtime.Publication.cancelTasks
LeanGtk.Runtime.Publication.errors
LeanGtk.Runtime.Publication.mk
LeanGtk.Runtime.Publication.ops
LeanGtk.Runtime.Publication.published
LeanGtk.Runtime.Publication.retry
LeanGtk.Runtime.Publication.state
LeanGtk.Runtime.Rendered
LeanGtk.Runtime.Rendered.animation
LeanGtk.Runtime.Rendered.capture
LeanGtk.Runtime.Rendered.errors
LeanGtk.Runtime.Rendered.mk
LeanGtk.Runtime.Rendered.scrollFix
LeanGtk.Runtime.Rendered.toOutput
LeanGtk.Runtime.Rendered.transitions
LeanGtk.Runtime.State
LeanGtk.Runtime.State.accessibility
LeanGtk.Runtime.State.accessibilityPolicy
LeanGtk.Runtime.State.animation
LeanGtk.Runtime.State.beforeScale
LeanGtk.Runtime.State.cfg
LeanGtk.Runtime.State.closed
LeanGtk.Runtime.State.closing
LeanGtk.Runtime.State.dirty
LeanGtk.Runtime.State.dispatchHost
LeanGtk.Runtime.State.focus
LeanGtk.Runtime.State.front
LeanGtk.Runtime.State.host
LeanGtk.Runtime.State.mk
LeanGtk.Runtime.State.model
LeanGtk.Runtime.State.prepare
LeanGtk.Runtime.State.prepare_ok
LeanGtk.Runtime.State.repairScroll
LeanGtk.Runtime.State.rollbackScale
LeanGtk.Runtime.State.sampled
LeanGtk.Runtime.State.scrollFix
LeanGtk.Runtime.State.stageTransitions
LeanGtk.Runtime.State.stageTransitions_ok
LeanGtk.Runtime.State.stagedDrag
LeanGtk.Runtime.State.subscriptions
LeanGtk.Runtime.State.title
LeanGtk.Runtime.State.transitions
LeanGtk.Runtime.State.tree
LeanGtk.Runtime.State.viewport
LeanGtk.Runtime.TransitionSource
LeanGtk.Runtime.TransitionSource.clip
LeanGtk.Runtime.TransitionSource.insertion
LeanGtk.Runtime.TransitionSource.mk
LeanGtk.Runtime.TransitionSource.painted
LeanGtk.Runtime.TransitionSource.scale
LeanGtk.Runtime.Work
LeanGtk.Runtime.Work.errors
LeanGtk.Runtime.Work.issued
LeanGtk.Runtime.Work.mk
LeanGtk.Runtime.Work.processed
LeanGtk.Runtime.Work.state
LeanGtk.Runtime.animate
LeanGtk.Runtime.continuation
LeanGtk.Runtime.dragRequests
LeanGtk.Runtime.dragRequests_guarded
LeanGtk.Runtime.finish
LeanGtk.Runtime.guardPaint
LeanGtk.Runtime.guardPaint_strip
LeanGtk.Runtime.guardRoot
LeanGtk.Runtime.guardRoot_strip
LeanGtk.Runtime.prospective
LeanGtk.Runtime.publish
LeanGtk.Runtime.publishWindow
LeanGtk.Runtime.publish_model
LeanGtk.Runtime.receiveInput
LeanGtk.Runtime.render
LeanGtk.Runtime.render_ok
LeanGtk.Runtime.schedule
LeanGtk.Runtime.shutdown
LeanGtk.Runtime.start
LeanGtk.Runtime.startLocal
LeanGtk.Runtime.startOwned
LeanGtk.Runtime.startWith
LeanGtk.Runtime.step
LeanGtk.Runtime.stepLocal
LeanGtk.Runtime.stepWith
LeanGtk.Runtime.step_bounds
LeanGtk.Runtime.step_budget
LeanGtk.Runtime.step_defer
LeanGtk.Runtime.step_order
LeanGtk.Runtime.step_pending
LeanGtk.Runtime.step_progress
LeanGtk.Runtime.step_schedule
LeanGtk.Runtime.step_snapshot
LeanGtk.Runtime.update
LeanGtk.Runtime.window
```

### `LeanGtk.App.Scene`

```text
LeanGtk.Scene
LeanGtk.Scene.addWindow
LeanGtk.Scene.additional
LeanGtk.Scene.checked
LeanGtk.Scene.mk
LeanGtk.Scene.toWindowSpec
LeanGtk.Scene.windows
LeanGtk.Window
LeanGtk.WindowKey
LeanGtk.WindowKey.main
LeanGtk.WindowKey.named
LeanGtk.WindowKey.number
LeanGtk.WindowOptions
LeanGtk.WindowOptions.constrain
LeanGtk.WindowOptions.fullScreen
LeanGtk.WindowOptions.initial
LeanGtk.WindowOptions.maximum
LeanGtk.WindowOptions.minimum
LeanGtk.WindowOptions.mk
LeanGtk.WindowOptions.openingSize
LeanGtk.WindowOptions.validate
LeanGtk.WindowSet
LeanGtk.WindowSet.lookup
LeanGtk.WindowSet.lookup_mem
LeanGtk.WindowSet.nonempty
LeanGtk.WindowSet.unique
LeanGtk.WindowSet.windows
LeanGtk.WindowSpec
LeanGtk.WindowSpec.content
LeanGtk.WindowSpec.key
LeanGtk.WindowSpec.mk
LeanGtk.WindowSpec.options
LeanGtk.WindowSpec.title
LeanGtk.instDecidableEqWindowKey
LeanGtk.instDecidableEqWindowKey.decEq
LeanGtk.instDecidableEqWindowOptions
LeanGtk.instDecidableEqWindowOptions.decEq
LeanGtk.instHashableWindowKey
LeanGtk.instHashableWindowKey.hash
LeanGtk.instInhabitedWindowKey
LeanGtk.instInhabitedWindowOptions
LeanGtk.instReprWindowKey
LeanGtk.instReprWindowKey.repr
LeanGtk.instReprWindowOptions
LeanGtk.instReprWindowOptions.repr
```

### `LeanGtk.App.Scheduler`

```text
LeanGtk.Scheduler.Clock
LeanGtk.Scheduler.Clock.advance
LeanGtk.Scheduler.Clock.animation
LeanGtk.Scheduler.Clock.arm
LeanGtk.Scheduler.Clock.armTracks
LeanGtk.Scheduler.Clock.frame
LeanGtk.Scheduler.Clock.lastFrame
LeanGtk.Scheduler.Clock.mk
LeanGtk.Scheduler.Clock.now
LeanGtk.Scheduler.Clock.replay
LeanGtk.Scheduler.Clock.tick
LeanGtk.Scheduler.Demand
LeanGtk.Scheduler.Demand.animating
LeanGtk.Scheduler.Demand.dirty
LeanGtk.Scheduler.Demand.mk
LeanGtk.Scheduler.Demand.pending
LeanGtk.Scheduler.Plan
LeanGtk.Scheduler.Plan.frame
LeanGtk.Scheduler.Plan.mk
LeanGtk.Scheduler.Plan.wakeAt
LeanGtk.Scheduler.Timer
LeanGtk.Scheduler.Timer.due
LeanGtk.Scheduler.Timer.message
LeanGtk.Scheduler.Timer.mk
LeanGtk.Scheduler.Timer.recurring
LeanGtk.Scheduler.Timers
LeanGtk.Scheduler.Timers.after
LeanGtk.Scheduler.Timers.bounded
LeanGtk.Scheduler.Timers.cancel
LeanGtk.Scheduler.Timers.deadline
LeanGtk.Scheduler.Timers.entries
LeanGtk.Scheduler.Timers.every
LeanGtk.Scheduler.Timers.fire
LeanGtk.Scheduler.Timers.mk
LeanGtk.Scheduler.Timers.offer
LeanGtk.Scheduler.instDecidableEqClock
LeanGtk.Scheduler.instDecidableEqClock.decEq
LeanGtk.Scheduler.instDecidableEqDemand
LeanGtk.Scheduler.instDecidableEqDemand.decEq
LeanGtk.Scheduler.instDecidableEqPlan
LeanGtk.Scheduler.instDecidableEqPlan.decEq
LeanGtk.Scheduler.instReprClock
LeanGtk.Scheduler.instReprClock.repr
LeanGtk.Scheduler.instReprDemand
LeanGtk.Scheduler.instReprDemand.repr
LeanGtk.Scheduler.instReprPlan
LeanGtk.Scheduler.instReprPlan.repr
LeanGtk.Scheduler.plan
LeanGtk.Scheduler.planTracks
LeanGtk.Scheduler.running
LeanGtk.Scheduler.track
```

### `LeanGtk.App.ScrollMotion`

```text
LeanGtk.ScrollMotion.Output
LeanGtk.ScrollMotion.Output.applyTo
LeanGtk.ScrollMotion.Output.dirty
LeanGtk.ScrollMotion.Output.errors
LeanGtk.ScrollMotion.Output.live
LeanGtk.ScrollMotion.Output.mk
LeanGtk.ScrollMotion.Output.offset
LeanGtk.ScrollMotion.Output.state
LeanGtk.ScrollMotion.Output.writes
LeanGtk.ScrollMotion.Request
LeanGtk.ScrollMotion.Request.animation
LeanGtk.ScrollMotion.Request.id
LeanGtk.ScrollMotion.Request.mk
LeanGtk.ScrollMotion.Request.offset
LeanGtk.ScrollMotion.State
LeanGtk.ScrollMotion.State.deadlines
LeanGtk.ScrollMotion.State.mk
LeanGtk.ScrollMotion.State.repair
LeanGtk.ScrollMotion.State.sample
LeanGtk.ScrollMotion.State.tracks
LeanGtk.ScrollMotion.State.update
LeanGtk.ScrollMotion.instDecidableEqRequest
LeanGtk.ScrollMotion.instDecidableEqRequest.decEq
LeanGtk.ScrollMotion.instReprRequest
LeanGtk.ScrollMotion.instReprRequest.repr
```

### `LeanGtk.App.Snapshot`

```text
LeanGtk.Snapshot.Batch
LeanGtk.Snapshot.Batch.commands
LeanGtk.Snapshot.Batch.mk
LeanGtk.Snapshot.Batch.model
LeanGtk.Snapshot.Context
LeanGtk.Snapshot.Context.clip
LeanGtk.Snapshot.Context.constraints
LeanGtk.Snapshot.Context.controls
LeanGtk.Snapshot.Context.env
LeanGtk.Snapshot.Context.fonts
LeanGtk.Snapshot.Context.mk
LeanGtk.Snapshot.Context.origin
LeanGtk.Snapshot.Context.scale
LeanGtk.Snapshot.Frame
LeanGtk.Snapshot.Frame.displayList
LeanGtk.Snapshot.Frame.displayList_eq
LeanGtk.Snapshot.Frame.layout
LeanGtk.Snapshot.Frame.mk
LeanGtk.Snapshot.Frame.painted
LeanGtk.Snapshot.Frame.title
LeanGtk.Snapshot.Frame.toBatch
LeanGtk.Snapshot.Frame.tree
LeanGtk.Snapshot.Frame.warnings
LeanGtk.Snapshot.Prepare
LeanGtk.Snapshot.application
LeanGtk.Snapshot.buildWith
LeanGtk.Snapshot.buildWith_ok
LeanGtk.Snapshot.edits
LeanGtk.Snapshot.fold
LeanGtk.Snapshot.fold_eq
LeanGtk.Snapshot.keyed
LeanGtk.Snapshot.run
LeanGtk.Snapshot.runLocal
LeanGtk.Snapshot.stateful
LeanGtk.Snapshot.update
```

### `LeanGtk.App.Storage`

```text
LeanGtk.Storage.Address
LeanGtk.Storage.Address.mk
LeanGtk.Storage.Address.name
LeanGtk.Storage.Address.scope
LeanGtk.Storage.Key
LeanGtk.Storage.Key.address
LeanGtk.Storage.Key.decode
LeanGtk.Storage.Key.dispatch_write
LeanGtk.Storage.Key.encode
LeanGtk.Storage.Key.mk
LeanGtk.Storage.Key.read
LeanGtk.Storage.Key.remove
LeanGtk.Storage.Key.version
LeanGtk.Storage.Key.write
LeanGtk.Storage.Memory
LeanGtk.Storage.Memory.entries
LeanGtk.Storage.Memory.isolated
LeanGtk.Storage.Memory.mk
LeanGtk.Storage.Memory.read
LeanGtk.Storage.Memory.read_remove
LeanGtk.Storage.Memory.read_write
LeanGtk.Storage.Memory.run
LeanGtk.Storage.Request
LeanGtk.Storage.Request.read
LeanGtk.Storage.Request.remove
LeanGtk.Storage.Request.write
LeanGtk.Storage.Response
LeanGtk.Storage.Response.read
LeanGtk.Storage.Response.remove
LeanGtk.Storage.Response.write
LeanGtk.Storage.Stored
LeanGtk.Storage.Stored.mk
LeanGtk.Storage.Stored.value
LeanGtk.Storage.Stored.version
LeanGtk.Storage.instDecidableEqAddress
LeanGtk.Storage.instDecidableEqAddress.decEq
LeanGtk.Storage.instDecidableEqKey
LeanGtk.Storage.instDecidableEqKey.decEq
LeanGtk.Storage.instDecidableEqRequest
LeanGtk.Storage.instDecidableEqRequest.decEq
LeanGtk.Storage.instDecidableEqStored
LeanGtk.Storage.instDecidableEqStored.decEq
LeanGtk.Storage.instHashableAddress
LeanGtk.Storage.instHashableAddress.hash
LeanGtk.Storage.instReprAddress
LeanGtk.Storage.instReprAddress.repr
LeanGtk.Storage.instReprKey
LeanGtk.Storage.instReprKey.repr
LeanGtk.Storage.instReprRequest
LeanGtk.Storage.instReprRequest.repr
LeanGtk.Storage.instReprStored
LeanGtk.Storage.instReprStored.repr
```

### `LeanGtk.App.Sub`

```text
LeanGtk.Appearance
LeanGtk.Appearance.dark
LeanGtk.Appearance.highContrast
LeanGtk.Appearance.mk
LeanGtk.Appearance.reduceMotion
LeanGtk.Appearance.textScale
LeanGtk.FrameInfo
LeanGtk.FrameInfo.delta
LeanGtk.FrameInfo.mk
LeanGtk.FrameInfo.time
LeanGtk.Sub
LeanGtk.Sub.activated
LeanGtk.Sub.appearance
LeanGtk.Sub.every
LeanGtk.Sub.frames
LeanGtk.Sub.rawKeys
LeanGtk.Sub.windowEvents
LeanGtk.instDecidableEqAppearance
LeanGtk.instDecidableEqAppearance.decEq
LeanGtk.instDecidableEqFrameInfo
LeanGtk.instDecidableEqFrameInfo.decEq
LeanGtk.instInhabitedAppearance
LeanGtk.instInhabitedFrameInfo
LeanGtk.instReprAppearance
LeanGtk.instReprAppearance.repr
LeanGtk.instReprFrameInfo
LeanGtk.instReprFrameInfo.repr
```

### `LeanGtk.App.WindowRoster`

```text
LeanGtk.WindowRoster.Changes
LeanGtk.WindowRoster.Changes.close
LeanGtk.WindowRoster.Changes.mk
LeanGtk.WindowRoster.Changes.reopen
LeanGtk.WindowRoster.Delta
LeanGtk.WindowRoster.Delta.added
LeanGtk.WindowRoster.Delta.attach
LeanGtk.WindowRoster.Delta.mk
LeanGtk.WindowRoster.Delta.removed
LeanGtk.WindowRoster.Delta.slots
LeanGtk.WindowRoster.Delta.state
LeanGtk.WindowRoster.Owner
LeanGtk.WindowRoster.Owner.birth
LeanGtk.WindowRoster.Owner.key
LeanGtk.WindowRoster.Owner.mk
LeanGtk.WindowRoster.Slot
LeanGtk.WindowRoster.Slot.mk
LeanGtk.WindowRoster.Slot.owner
LeanGtk.WindowRoster.Slot.window
LeanGtk.WindowRoster.State
LeanGtk.WindowRoster.State.deliver
LeanGtk.WindowRoster.State.generation
LeanGtk.WindowRoster.State.live
LeanGtk.WindowRoster.State.live_birth
LeanGtk.WindowRoster.State.order
LeanGtk.WindowRoster.State.owner?
LeanGtk.WindowRoster.State.owners
LeanGtk.WindowRoster.State.project?
LeanGtk.WindowRoster.State.select
LeanGtk.WindowRoster.advance
LeanGtk.WindowRoster.advance_close
LeanGtk.WindowRoster.advance_owner
LeanGtk.WindowRoster.advance_retired
LeanGtk.WindowRoster.advance_stale
LeanGtk.WindowRoster.advance_unique
LeanGtk.WindowRoster.empty
LeanGtk.WindowRoster.instDecidableEqOwner
LeanGtk.WindowRoster.instDecidableEqOwner.decEq
LeanGtk.WindowRoster.instHashableOwner
LeanGtk.WindowRoster.instHashableOwner.hash
LeanGtk.WindowRoster.instReprOwner
LeanGtk.WindowRoster.instReprOwner.repr
LeanGtk.WindowRoster.prepare
LeanGtk.WindowRoster.project_missing
LeanGtk.WindowRoster.project_selected
LeanGtk.WindowRoster.reconcile
```

### `LeanGtk.App.Windows`

```text
LeanGtk.Windows.Assist
LeanGtk.Windows.Assist.birth
LeanGtk.Windows.Assist.expected
LeanGtk.Windows.Assist.mk
LeanGtk.Windows.Assist.request
LeanGtk.Windows.Frame
LeanGtk.Windows.Frame.focus
LeanGtk.Windows.Frame.mk
LeanGtk.Windows.Frame.options
LeanGtk.Windows.Frame.owner
LeanGtk.Windows.Frame.present
LeanGtk.Windows.Frame.title
LeanGtk.Windows.Input
LeanGtk.Windows.Input.acknowledge
LeanGtk.Windows.Input.appearance
LeanGtk.Windows.Input.assist
LeanGtk.Windows.Input.clock
LeanGtk.Windows.Input.effectDone
LeanGtk.Windows.Input.native
LeanGtk.Windows.Input.pump
LeanGtk.Windows.Input.quit
LeanGtk.Windows.Input.reopen
LeanGtk.Windows.Input.scale
LeanGtk.Windows.Input.service
LeanGtk.Windows.Input.taskDone
LeanGtk.Windows.Machine
LeanGtk.Windows.Machine.added
LeanGtk.Windows.Machine.busy
LeanGtk.Windows.Machine.changed
LeanGtk.Windows.Machine.clipboard
LeanGtk.Windows.Machine.completeClipboard
LeanGtk.Windows.Machine.fileDrop
LeanGtk.Windows.Machine.fileDrop_queued
LeanGtk.Windows.Machine.fileTargets
LeanGtk.Windows.Machine.mk
LeanGtk.Windows.Machine.pending
LeanGtk.Windows.Machine.reopen
LeanGtk.Windows.Machine.serializeClipboard
LeanGtk.Windows.Machine.staged
LeanGtk.Windows.Machine.state
LeanGtk.Windows.Machine.todo
LeanGtk.Windows.Output
LeanGtk.Windows.Output.added
LeanGtk.Windows.Output.cancelTasks
LeanGtk.Windows.Output.effects
LeanGtk.Windows.Output.errors
LeanGtk.Windows.Output.events
LeanGtk.Windows.Output.exit
LeanGtk.Windows.Output.frames
LeanGtk.Windows.Output.mk
LeanGtk.Windows.Output.plan
LeanGtk.Windows.Output.processed
LeanGtk.Windows.Output.records
LeanGtk.Windows.Output.removed
LeanGtk.Windows.Output.tasks
LeanGtk.Windows.State
LeanGtk.Windows.State.appearance
LeanGtk.Windows.State.cfg
LeanGtk.Windows.State.declared
LeanGtk.Windows.State.global
LeanGtk.Windows.State.lookup
LeanGtk.Windows.State.mk
LeanGtk.Windows.State.model
LeanGtk.Windows.State.nextEffect
LeanGtk.Windows.State.nextTask
LeanGtk.Windows.State.roster
LeanGtk.Windows.State.serial
LeanGtk.Windows.State.stopping
LeanGtk.Windows.State.subscriptions
LeanGtk.Windows.State.windows
LeanGtk.Windows.WindowState
LeanGtk.Windows.plan
LeanGtk.Windows.resume
LeanGtk.Windows.start
LeanGtk.Windows.step
```

### `LeanGtk.Backend.AtSpi.Accessible`

```text
LeanGtk.AtSpi.Interface
LeanGtk.AtSpi.Interface.methods
LeanGtk.AtSpi.Interface.mk
LeanGtk.AtSpi.Interface.name
LeanGtk.AtSpi.Interface.props
LeanGtk.AtSpi.Object
LeanGtk.AtSpi.Object.accessibleId
LeanGtk.AtSpi.Object.children
LeanGtk.AtSpi.Object.index
LeanGtk.AtSpi.Object.mk
LeanGtk.AtSpi.Object.name
LeanGtk.AtSpi.Object.parent
LeanGtk.AtSpi.Object.path
LeanGtk.AtSpi.Object.target
LeanGtk.AtSpi.Property
LeanGtk.AtSpi.Property.mk
LeanGtk.AtSpi.Property.name
LeanGtk.AtSpi.Property.signature
LeanGtk.AtSpi.Property.value
LeanGtk.AtSpi.Property.write
LeanGtk.AtSpi.Snapshot
LeanGtk.AtSpi.Snapshot.birth?
LeanGtk.AtSpi.Snapshot.bus
LeanGtk.AtSpi.Snapshot.methods
LeanGtk.AtSpi.Snapshot.methodsWithParent
LeanGtk.AtSpi.Snapshot.objects
LeanGtk.AtSpi.Snapshot.path?
LeanGtk.AtSpi.accessible
LeanGtk.AtSpi.build
LeanGtk.AtSpi.buildWithBirth
LeanGtk.AtSpi.instHashableNodeId
LeanGtk.AtSpi.parityId
LeanGtk.AtSpi.properties
LeanGtk.AtSpi.reference
LeanGtk.AtSpi.role
LeanGtk.AtSpi.root
LeanGtk.AtSpi.states
```

### `LeanGtk.Backend.AtSpi.Bridge`

```text
LeanGtk.AtSpi.Bridge.Config
LeanGtk.AtSpi.Bridge.Config.address
LeanGtk.AtSpi.Bridge.Config.mk
LeanGtk.AtSpi.Bridge.Config.mode
LeanGtk.AtSpi.Bridge.Config.name
LeanGtk.AtSpi.Bridge.Config.options
LeanGtk.AtSpi.Bridge.Decision
LeanGtk.AtSpi.Bridge.Mode
LeanGtk.AtSpi.Bridge.Mode.privateBus
LeanGtk.AtSpi.Bridge.Mode.registry
LeanGtk.AtSpi.Bridge.State
LeanGtk.AtSpi.Bridge.State.appId
LeanGtk.AtSpi.Bridge.State.desktop
LeanGtk.AtSpi.Bridge.State.issued
LeanGtk.AtSpi.Bridge.State.methods
LeanGtk.AtSpi.Bridge.State.peer
LeanGtk.AtSpi.Bridge.State.publish
LeanGtk.AtSpi.Bridge.State.receive
LeanGtk.AtSpi.Bridge.State.snapshot
LeanGtk.AtSpi.Bridge.application
LeanGtk.AtSpi.Bridge.bus
LeanGtk.AtSpi.Bridge.events
LeanGtk.AtSpi.Bridge.instDecidableEqMode
LeanGtk.AtSpi.Bridge.instDecidableEqMode.decEq
LeanGtk.AtSpi.Bridge.instReprMode
LeanGtk.AtSpi.Bridge.instReprMode.repr
LeanGtk.AtSpi.Bridge.objectEvents
LeanGtk.AtSpi.Bridge.pump
LeanGtk.AtSpi.Bridge.registry
LeanGtk.AtSpi.Bridge.start
```

### `LeanGtk.Backend.AtSpi.Interfaces`

```text
LeanGtk.AtSpi.Intent
LeanGtk.AtSpi.Intent.id
LeanGtk.AtSpi.Intent.mk
LeanGtk.AtSpi.Intent.owner
LeanGtk.AtSpi.Intent.path
LeanGtk.AtSpi.Intent.perform
LeanGtk.AtSpi.Intent.request
LeanGtk.AtSpi.Numeric
LeanGtk.AtSpi.Numeric.current
LeanGtk.AtSpi.Numeric.increment
LeanGtk.AtSpi.Numeric.maximum
LeanGtk.AtSpi.Numeric.minimum
LeanGtk.AtSpi.Numeric.mk
LeanGtk.AtSpi.Numeric.set
LeanGtk.AtSpi.Options
LeanGtk.AtSpi.Options.alpha
LeanGtk.AtSpi.Options.authorizeAction
LeanGtk.AtSpi.Options.editor
LeanGtk.AtSpi.Options.mk
LeanGtk.AtSpi.Options.numeric
LeanGtk.AtSpi.Options.origin
LeanGtk.AtSpi.Snapshot.intent
LeanGtk.AtSpi.Snapshot.interfaces
LeanGtk.AtSpi.TextInfo
LeanGtk.AtSpi.TextInfo.bounds
LeanGtk.AtSpi.TextInfo.caret
LeanGtk.AtSpi.TextInfo.mk
LeanGtk.AtSpi.TextInfo.offset
LeanGtk.AtSpi.TextInfo.selections
LeanGtk.AtSpi.TextInfo.span
LeanGtk.AtSpi.action
LeanGtk.AtSpi.actionName
LeanGtk.AtSpi.component
LeanGtk.AtSpi.currentValueBits
LeanGtk.AtSpi.doubleBits
LeanGtk.AtSpi.editable
LeanGtk.AtSpi.instDecidableEqIntent
LeanGtk.AtSpi.instDecidableEqIntent.decEq
LeanGtk.AtSpi.instReprIntent
LeanGtk.AtSpi.instReprIntent.repr
LeanGtk.AtSpi.number
LeanGtk.AtSpi.text
LeanGtk.AtSpi.value
LeanGtk.AtSpi.windowExtents
```

### `LeanGtk.Backend.DBus.Address`

```text
LeanGtk.DBus.Address
LeanGtk.DBus.Address.endpoint
LeanGtk.DBus.Address.guid
LeanGtk.DBus.Address.guid?
LeanGtk.DBus.Address.mk
LeanGtk.DBus.Address.parse
LeanGtk.DBus.Endpoint
LeanGtk.DBus.Endpoint.abstractName
LeanGtk.DBus.Endpoint.path
LeanGtk.DBus.instDecidableEqAddress
LeanGtk.DBus.instDecidableEqAddress.decEq
LeanGtk.DBus.instDecidableEqEndpoint
LeanGtk.DBus.instDecidableEqEndpoint.decEq
```

### `LeanGtk.Backend.DBus.Auth`

```text
LeanGtk.DBus.Auth.Step
LeanGtk.DBus.Auth.Step.more
LeanGtk.DBus.Auth.Step.ready
LeanGtk.DBus.Auth.Waiting
LeanGtk.DBus.Auth.Waiting.expected
LeanGtk.DBus.Auth.Waiting.pending
LeanGtk.DBus.Auth.eof
LeanGtk.DBus.Auth.feed
LeanGtk.DBus.Auth.instDecidableEqStep
LeanGtk.DBus.Auth.instDecidableEqStep.decEq
LeanGtk.DBus.Auth.instDecidableEqWaiting
LeanGtk.DBus.Auth.instDecidableEqWaiting.decEq
LeanGtk.DBus.Auth.start
```

### `LeanGtk.Backend.DBus.Client`

```text
LeanGtk.DBus.Client.Call
LeanGtk.DBus.Client.Call.body
LeanGtk.DBus.Client.Call.destination
LeanGtk.DBus.Client.Call.interface
LeanGtk.DBus.Client.Call.member
LeanGtk.DBus.Client.Call.mk
LeanGtk.DBus.Client.Call.noReply
LeanGtk.DBus.Client.Call.owner
LeanGtk.DBus.Client.Call.path
LeanGtk.DBus.Client.Call.signature
LeanGtk.DBus.Client.Correlated
LeanGtk.DBus.Client.Event
LeanGtk.DBus.Client.Event.failed
LeanGtk.DBus.Client.Event.ignored
LeanGtk.DBus.Client.Event.method
LeanGtk.DBus.Client.Event.registered
LeanGtk.DBus.Client.Event.returned
LeanGtk.DBus.Client.Event.signal
LeanGtk.DBus.Client.Matched
LeanGtk.DBus.Client.Phase
LeanGtk.DBus.Client.Phase.closed
LeanGtk.DBus.Client.Phase.greeting
LeanGtk.DBus.Client.Phase.live
LeanGtk.DBus.Client.Progress
LeanGtk.DBus.Client.Progress.done
LeanGtk.DBus.Client.Progress.need
LeanGtk.DBus.Client.State
LeanGtk.DBus.Client.State.bounded
LeanGtk.DBus.Client.State.call
LeanGtk.DBus.Client.State.cancel
LeanGtk.DBus.Client.State.close
LeanGtk.DBus.Client.State.emit
LeanGtk.DBus.Client.State.expected
LeanGtk.DBus.Client.State.next
LeanGtk.DBus.Client.State.outstanding
LeanGtk.DBus.Client.State.outstanding_lt
LeanGtk.DBus.Client.State.phase
LeanGtk.DBus.Client.State.receive
LeanGtk.DBus.Client.State.receive_correlated
LeanGtk.DBus.Client.Write
LeanGtk.DBus.Client.Write.bytes
LeanGtk.DBus.Client.Write.mk
LeanGtk.DBus.Client.Write.serial
LeanGtk.DBus.Client.Write.state
LeanGtk.DBus.Client.bus
LeanGtk.DBus.Client.hello
LeanGtk.DBus.Client.instDecidableEqPhase
LeanGtk.DBus.Client.instDecidableEqPhase.decEq
LeanGtk.DBus.Client.instReprPhase
LeanGtk.DBus.Client.instReprPhase.repr
LeanGtk.DBus.Client.successor
```

### `LeanGtk.Backend.DBus.Export`

```text
LeanGtk.DBus.Export.Answer
LeanGtk.DBus.Export.Answer.failed
LeanGtk.DBus.Export.Answer.returned
LeanGtk.DBus.Export.Method
LeanGtk.DBus.Export.Method.handle
LeanGtk.DBus.Export.Method.input
LeanGtk.DBus.Export.Method.interface
LeanGtk.DBus.Export.Method.member
LeanGtk.DBus.Export.Method.mk
LeanGtk.DBus.Export.Method.output
LeanGtk.DBus.Export.Method.path
LeanGtk.DBus.Export.Response
LeanGtk.DBus.Export.Response.action
LeanGtk.DBus.Export.Response.mk
LeanGtk.DBus.Export.Response.reply
LeanGtk.DBus.Export.Table
LeanGtk.DBus.Export.Table.route
LeanGtk.DBus.Export.build
LeanGtk.DBus.Export.empty
LeanGtk.DBus.Export.text
LeanGtk.DBus.Export.withSignature
```

### `LeanGtk.Backend.DBus.Pump`

```text
LeanGtk.DBus.Pump.Command
LeanGtk.DBus.Pump.Command.cancel
LeanGtk.DBus.Pump.Command.expose
LeanGtk.DBus.Pump.Command.send
LeanGtk.DBus.Pump.Config
LeanGtk.DBus.Pump.Config.address
LeanGtk.DBus.Pump.Config.application
LeanGtk.DBus.Pump.Config.disconnected
LeanGtk.DBus.Pump.Config.initial
LeanGtk.DBus.Pump.Config.issued
LeanGtk.DBus.Pump.Config.mk
LeanGtk.DBus.Pump.Config.receive
LeanGtk.DBus.Pump.Config.startup
LeanGtk.DBus.Pump.Decision
LeanGtk.DBus.Pump.Decision.commands
LeanGtk.DBus.Pump.Decision.messages
LeanGtk.DBus.Pump.Decision.mk
LeanGtk.DBus.Pump.Decision.model
LeanGtk.DBus.Pump.Input
LeanGtk.DBus.Pump.Input.application
LeanGtk.DBus.Pump.Input.eof
LeanGtk.DBus.Pump.Input.pump
LeanGtk.DBus.Pump.Input.read
LeanGtk.DBus.Pump.Input.written
LeanGtk.DBus.Pump.Output
LeanGtk.DBus.Pump.Output.messages
LeanGtk.DBus.Pump.Output.mk
LeanGtk.DBus.Pump.Output.state
LeanGtk.DBus.Pump.Request
LeanGtk.DBus.Pump.Request.call
LeanGtk.DBus.Pump.Request.resolve
LeanGtk.DBus.Pump.Request.signal
LeanGtk.DBus.Pump.Request.subscribe
LeanGtk.DBus.Pump.Request.unsubscribe
LeanGtk.DBus.Pump.State
LeanGtk.DBus.Pump.State.buffered
LeanGtk.DBus.Pump.State.canSubmit
LeanGtk.DBus.Pump.State.closed
LeanGtk.DBus.Pump.State.model
LeanGtk.DBus.Pump.State.more
LeanGtk.DBus.Pump.State.readLimit
LeanGtk.DBus.Pump.State.uniqueName
LeanGtk.DBus.Pump.State.write?
LeanGtk.DBus.Pump.start
LeanGtk.DBus.Pump.step
```

### `LeanGtk.Backend.DBus.Session`

```text
LeanGtk.DBus.Session.Event
LeanGtk.DBus.Session.Event.action
LeanGtk.DBus.Session.Event.authenticated
LeanGtk.DBus.Session.Event.changed
LeanGtk.DBus.Session.Event.failed
LeanGtk.DBus.Session.Event.ignored
LeanGtk.DBus.Session.Event.need
LeanGtk.DBus.Session.Event.owner
LeanGtk.DBus.Session.Event.registered
LeanGtk.DBus.Session.Event.returned
LeanGtk.DBus.Session.Event.signal
LeanGtk.DBus.Session.Rule
LeanGtk.DBus.Session.Rule.accepts
LeanGtk.DBus.Session.Rule.interface
LeanGtk.DBus.Session.Rule.member
LeanGtk.DBus.Session.Rule.mk
LeanGtk.DBus.Session.Rule.path
LeanGtk.DBus.Session.Rule.render
LeanGtk.DBus.Session.Rule.sender
LeanGtk.DBus.Session.Rule.signature
LeanGtk.DBus.Session.State
LeanGtk.DBus.Session.State.buffered
LeanGtk.DBus.Session.State.call
LeanGtk.DBus.Session.State.cancel
LeanGtk.DBus.Session.State.capacity
LeanGtk.DBus.Session.State.emit
LeanGtk.DBus.Session.State.eof
LeanGtk.DBus.Session.State.expose
LeanGtk.DBus.Session.State.feed
LeanGtk.DBus.Session.State.resolve
LeanGtk.DBus.Session.State.subscribe
LeanGtk.DBus.Session.State.uniqueName
LeanGtk.DBus.Session.State.unsubscribe
LeanGtk.DBus.Session.Step
LeanGtk.DBus.Session.Step.event
LeanGtk.DBus.Session.Step.mk
LeanGtk.DBus.Session.Step.send
LeanGtk.DBus.Session.Step.state
LeanGtk.DBus.Session.Write
LeanGtk.DBus.Session.Write.bytes
LeanGtk.DBus.Session.Write.mk
LeanGtk.DBus.Session.Write.serial
LeanGtk.DBus.Session.Write.state
LeanGtk.DBus.Session.instDecidableEqRule
LeanGtk.DBus.Session.instDecidableEqRule.decEq
LeanGtk.DBus.Session.instReprRule
LeanGtk.DBus.Session.instReprRule.repr
LeanGtk.DBus.Session.start
```

### `LeanGtk.Backend.DBus.Wire.Frame`

```text
LeanGtk.DBus.Wire.Endian
LeanGtk.DBus.Wire.Endian.big
LeanGtk.DBus.Wire.Endian.little
LeanGtk.DBus.Wire.Endian.marker
LeanGtk.DBus.Wire.Endian.read32
LeanGtk.DBus.Wire.Endian.write32
LeanGtk.DBus.Wire.Frame
LeanGtk.DBus.Wire.Frame.Header
LeanGtk.DBus.Wire.Frame.Header.Valid
LeanGtk.DBus.Wire.Frame.Header.aligned
LeanGtk.DBus.Wire.Frame.Header.body
LeanGtk.DBus.Wire.Frame.Header.check
LeanGtk.DBus.Wire.Frame.Header.check_iff
LeanGtk.DBus.Wire.Frame.Header.endian
LeanGtk.DBus.Wire.Frame.Header.fields
LeanGtk.DBus.Wire.Frame.Header.fixed
LeanGtk.DBus.Wire.Frame.Header.flags
LeanGtk.DBus.Wire.Frame.Header.kind
LeanGtk.DBus.Wire.Frame.Header.mk
LeanGtk.DBus.Wire.Frame.Header.offset
LeanGtk.DBus.Wire.Frame.Header.pad
LeanGtk.DBus.Wire.Frame.Header.serial
LeanGtk.DBus.Wire.Frame.Header.size
LeanGtk.DBus.Wire.Frame.Header.zeros
LeanGtk.DBus.Wire.Frame.Progress
LeanGtk.DBus.Wire.Frame.Scan
LeanGtk.DBus.Wire.Frame.Scan.done
LeanGtk.DBus.Wire.Frame.Scan.need
LeanGtk.DBus.Wire.Frame.body
LeanGtk.DBus.Wire.Frame.decode
LeanGtk.DBus.Wire.Frame.decode_encode
LeanGtk.DBus.Wire.Frame.decode_ok
LeanGtk.DBus.Wire.Frame.encode
LeanGtk.DBus.Wire.Frame.encoded
LeanGtk.DBus.Wire.Frame.endian
LeanGtk.DBus.Wire.Frame.fields
LeanGtk.DBus.Wire.Frame.fixed_size
LeanGtk.DBus.Wire.Frame.flags
LeanGtk.DBus.Wire.Frame.header
LeanGtk.DBus.Wire.Frame.instDecidableEqHeader
LeanGtk.DBus.Wire.Frame.instDecidableEqHeader.decEq
LeanGtk.DBus.Wire.Frame.instDecidableEqScan
LeanGtk.DBus.Wire.Frame.instDecidableEqScan.decEq
LeanGtk.DBus.Wire.Frame.instReprHeader
LeanGtk.DBus.Wire.Frame.instReprHeader.repr
LeanGtk.DBus.Wire.Frame.kind
LeanGtk.DBus.Wire.Frame.mk
LeanGtk.DBus.Wire.Frame.readHeader
LeanGtk.DBus.Wire.Frame.read_fixed
LeanGtk.DBus.Wire.Frame.scan
LeanGtk.DBus.Wire.Frame.scan_encode
LeanGtk.DBus.Wire.Frame.scan_progress
LeanGtk.DBus.Wire.Frame.serial
LeanGtk.DBus.Wire.instDecidableEqEndian
LeanGtk.DBus.Wire.instDecidableEqFrame
LeanGtk.DBus.Wire.instDecidableEqFrame.decEq
LeanGtk.DBus.Wire.instReprEndian
LeanGtk.DBus.Wire.instReprEndian.repr
```

### `LeanGtk.Backend.DBus.Wire.Message`

```text
LeanGtk.DBus.Wire.Message
LeanGtk.DBus.Wire.Message.Progress
LeanGtk.DBus.Wire.Message.Represents
LeanGtk.DBus.Wire.Message.Scan
LeanGtk.DBus.Wire.Message.Scan.done
LeanGtk.DBus.Wire.Message.Scan.need
LeanGtk.DBus.Wire.Message.body
LeanGtk.DBus.Wire.Message.decode
LeanGtk.DBus.Wire.Message.decode_ok
LeanGtk.DBus.Wire.Message.descriptorCount
LeanGtk.DBus.Wire.Message.encode
LeanGtk.DBus.Wire.Message.encoded
LeanGtk.DBus.Wire.Message.endian
LeanGtk.DBus.Wire.Message.field
LeanGtk.DBus.Wire.Message.fields
LeanGtk.DBus.Wire.Message.flags
LeanGtk.DBus.Wire.Message.indices
LeanGtk.DBus.Wire.Message.kind
LeanGtk.DBus.Wire.Message.lookup
LeanGtk.DBus.Wire.Message.mk
LeanGtk.DBus.Wire.Message.pack
LeanGtk.DBus.Wire.Message.required
LeanGtk.DBus.Wire.Message.scan
LeanGtk.DBus.Wire.Message.scan_progress
LeanGtk.DBus.Wire.Message.serial
LeanGtk.DBus.Wire.Message.signature
LeanGtk.DBus.Wire.Message.unpack
LeanGtk.DBus.Wire.Message.unpack_ok
LeanGtk.DBus.Wire.Message.unpack_pack
LeanGtk.DBus.Wire.Message.valid
```

### `LeanGtk.Backend.DBus.Wire.Signature`

```text
LeanGtk.DBus.Wire.Basic
LeanGtk.DBus.Wire.Basic.alignment
LeanGtk.DBus.Wire.Basic.boolean
LeanGtk.DBus.Wire.Basic.byte
LeanGtk.DBus.Wire.Basic.code
LeanGtk.DBus.Wire.Basic.decode
LeanGtk.DBus.Wire.Basic.double
LeanGtk.DBus.Wire.Basic.int16
LeanGtk.DBus.Wire.Basic.int32
LeanGtk.DBus.Wire.Basic.int64
LeanGtk.DBus.Wire.Basic.objectPath
LeanGtk.DBus.Wire.Basic.signature
LeanGtk.DBus.Wire.Basic.string
LeanGtk.DBus.Wire.Basic.uint16
LeanGtk.DBus.Wire.Basic.uint32
LeanGtk.DBus.Wire.Basic.uint64
LeanGtk.DBus.Wire.Basic.unixFd
LeanGtk.DBus.Wire.Signature
LeanGtk.DBus.Wire.Signature.bounded
LeanGtk.DBus.Wire.Signature.bytes
LeanGtk.DBus.Wire.Signature.bytes_parse
LeanGtk.DBus.Wire.Signature.encode
LeanGtk.DBus.Wire.Signature.mk
LeanGtk.DBus.Wire.Signature.ofString
LeanGtk.DBus.Wire.Signature.ofTypes
LeanGtk.DBus.Wire.Signature.parse
LeanGtk.DBus.Wire.Signature.parse_bytes
LeanGtk.DBus.Wire.Signature.read
LeanGtk.DBus.Wire.Signature.read_encode
LeanGtk.DBus.Wire.Signature.read_step
LeanGtk.DBus.Wire.Signature.single
LeanGtk.DBus.Wire.Signature.size_bytes
LeanGtk.DBus.Wire.Signature.size_encode
LeanGtk.DBus.Wire.Signature.size_le
LeanGtk.DBus.Wire.Signature.types
LeanGtk.DBus.Wire.Ty
LeanGtk.DBus.Wire.Ty.alignment
LeanGtk.DBus.Wire.Ty.alignment_valid
LeanGtk.DBus.Wire.Ty.array
LeanGtk.DBus.Wire.Ty.basic
LeanGtk.DBus.Wire.Ty.bounded
LeanGtk.DBus.Wire.Ty.codes
LeanGtk.DBus.Wire.Ty.dict
LeanGtk.DBus.Wire.Ty.elementAlignment
LeanGtk.DBus.Wire.Ty.record
LeanGtk.DBus.Wire.Ty.variant
LeanGtk.DBus.Wire.instBEqTy
LeanGtk.DBus.Wire.instDecidableEqBasic
LeanGtk.DBus.Wire.instReprBasic
LeanGtk.DBus.Wire.instReprBasic.repr
LeanGtk.DBus.Wire.instReprSignature
LeanGtk.DBus.Wire.instReprSignature.repr
LeanGtk.DBus.Wire.instReprTy
LeanGtk.DBus.Wire.typeCodes
LeanGtk.DBus.Wire.validBusName
LeanGtk.DBus.Wire.validErrorName
LeanGtk.DBus.Wire.validInterface
LeanGtk.DBus.Wire.validMember
LeanGtk.DBus.Wire.validObjectPath
LeanGtk.DBus.Wire.validUniqueName
LeanGtk.DBus.Wire.validWellKnownName
```

### `LeanGtk.Backend.DBus.Wire.Value`

```text
LeanGtk.DBus.Wire.Atom
LeanGtk.DBus.Wire.Atom.boolean
LeanGtk.DBus.Wire.Atom.byte
LeanGtk.DBus.Wire.Atom.double
LeanGtk.DBus.Wire.Atom.int16
LeanGtk.DBus.Wire.Atom.int32
LeanGtk.DBus.Wire.Atom.int64
LeanGtk.DBus.Wire.Atom.objectPath
LeanGtk.DBus.Wire.Atom.signature
LeanGtk.DBus.Wire.Atom.string
LeanGtk.DBus.Wire.Atom.uint16
LeanGtk.DBus.Wire.Atom.uint32
LeanGtk.DBus.Wire.Atom.uint64
LeanGtk.DBus.Wire.Atom.unixFd
LeanGtk.DBus.Wire.Value
LeanGtk.DBus.Wire.Value.Consumed
LeanGtk.DBus.Wire.Value.array
LeanGtk.DBus.Wire.Value.atom
LeanGtk.DBus.Wire.Value.consumed
LeanGtk.DBus.Wire.Value.decode
LeanGtk.DBus.Wire.Value.decodeFields
LeanGtk.DBus.Wire.Value.decode_encode
LeanGtk.DBus.Wire.Value.dict
LeanGtk.DBus.Wire.Value.encode
LeanGtk.DBus.Wire.Value.encodeFields
LeanGtk.DBus.Wire.Value.eq_of_same
LeanGtk.DBus.Wire.Value.eq_of_sameEntries
LeanGtk.DBus.Wire.Value.eq_of_sameList
LeanGtk.DBus.Wire.Value.fields_roundtrip
LeanGtk.DBus.Wire.Value.read
LeanGtk.DBus.Wire.Value.read_step
LeanGtk.DBus.Wire.Value.record
LeanGtk.DBus.Wire.Value.same
LeanGtk.DBus.Wire.Value.sameEntries
LeanGtk.DBus.Wire.Value.sameList
LeanGtk.DBus.Wire.Value.variant
LeanGtk.DBus.Wire.Value.within
LeanGtk.DBus.Wire.instDecidableEqAtom
LeanGtk.DBus.Wire.instDecidableEqAtom.decEq
LeanGtk.DBus.Wire.instOrdAtom
LeanGtk.DBus.Wire.instOrdAtom.ord
LeanGtk.DBus.Wire.instReprAtom
LeanGtk.DBus.Wire.instReprAtom.repr
```

### `LeanGtk.Backend.Headless`

```text
LeanGtk.Headless.Machine
LeanGtk.Headless.Machine.mk
LeanGtk.Headless.Machine.pending
LeanGtk.Headless.Machine.png
LeanGtk.Headless.Machine.state
LeanGtk.Headless.Machine.steps
LeanGtk.Headless.Machine.surface
LeanGtk.Headless.Multi.Round
LeanGtk.Headless.Multi.Round.machine
LeanGtk.Headless.Multi.Round.mk
LeanGtk.Headless.Multi.Round.png
LeanGtk.Headless.Multi.Round.steps
LeanGtk.Headless.Multi.Round.surface
LeanGtk.Headless.Multi.Sample
LeanGtk.Headless.Multi.Sample.mk
LeanGtk.Headless.Multi.Sample.output
LeanGtk.Headless.Multi.Sample.surfaces
LeanGtk.Headless.Multi.replay
LeanGtk.Headless.Multi.send
LeanGtk.Headless.Multi.start
LeanGtk.Headless.Step
LeanGtk.Headless.Step.focus
LeanGtk.Headless.Step.mk
LeanGtk.Headless.Step.output
LeanGtk.Headless.Step.surface
LeanGtk.Headless.Step.time
LeanGtk.Headless.Step.title
LeanGtk.Headless.observe
LeanGtk.Headless.send
LeanGtk.Headless.start
```

### `LeanGtk.Backend.IBus.Adapter`

```text
LeanGtk.IBus.Adapter.Delivery
LeanGtk.IBus.Adapter.Delivery.fallback
LeanGtk.IBus.Adapter.Delivery.synthetic
LeanGtk.IBus.Adapter.Delivery.text
LeanGtk.IBus.Adapter.Focus
LeanGtk.IBus.Adapter.Focus.lifetime
LeanGtk.IBus.Adapter.Focus.target
LeanGtk.IBus.Adapter.Native
LeanGtk.IBus.Adapter.Native.key
LeanGtk.IBus.Adapter.Native.mk
LeanGtk.IBus.Adapter.Native.printable
LeanGtk.IBus.Adapter.State
LeanGtk.IBus.Adapter.State.accept
LeanGtk.IBus.Adapter.State.blur
LeanGtk.IBus.Adapter.State.deadline?
LeanGtk.IBus.Adapter.State.held
LeanGtk.IBus.Adapter.State.live
LeanGtk.IBus.Adapter.State.offer
LeanGtk.IBus.Adapter.State.sync
LeanGtk.IBus.Adapter.State.ticket
LeanGtk.IBus.Adapter.State.timeout
LeanGtk.IBus.Adapter.focused
LeanGtk.IBus.Adapter.instDecidableEqDelivery
LeanGtk.IBus.Adapter.instDecidableEqDelivery.decEq
LeanGtk.IBus.Adapter.instDecidableEqFocus
LeanGtk.IBus.Adapter.instDecidableEqFocus.decEq
LeanGtk.IBus.Adapter.instDecidableEqNative
LeanGtk.IBus.Adapter.instDecidableEqNative.decEq
LeanGtk.IBus.Adapter.instReprDelivery
LeanGtk.IBus.Adapter.instReprDelivery.repr
LeanGtk.IBus.Adapter.instReprFocus
LeanGtk.IBus.Adapter.instReprFocus.repr
LeanGtk.IBus.Adapter.instReprNative
LeanGtk.IBus.Adapter.instReprNative.repr
LeanGtk.IBus.Adapter.start
```

### `LeanGtk.Backend.IBus.Service`

```text
LeanGtk.IBus.Service.Decision
LeanGtk.IBus.Service.Input
LeanGtk.IBus.Service.Input.focus
LeanGtk.IBus.Service.Input.key
LeanGtk.IBus.Service.Input.timeout
LeanGtk.IBus.Service.Outcome
LeanGtk.IBus.Service.Outcome.discarded
LeanGtk.IBus.Service.Outcome.fallback
LeanGtk.IBus.Service.Outcome.handled
LeanGtk.IBus.Service.Output
LeanGtk.IBus.Service.Output.forFocus
LeanGtk.IBus.Service.Output.forward
LeanGtk.IBus.Service.Output.key
LeanGtk.IBus.Service.Output.text
LeanGtk.IBus.Service.State
LeanGtk.IBus.Service.State.application
LeanGtk.IBus.Service.State.disabled
LeanGtk.IBus.Service.State.disconnected
LeanGtk.IBus.Service.State.focus
LeanGtk.IBus.Service.State.held
LeanGtk.IBus.Service.State.issued
LeanGtk.IBus.Service.State.outstanding
LeanGtk.IBus.Service.State.receive
LeanGtk.IBus.Service.Target
LeanGtk.IBus.Service.Target.node
LeanGtk.IBus.Service.Target.ofEditor
LeanGtk.IBus.Service.Target.owner
LeanGtk.IBus.Service.Ticket
LeanGtk.IBus.Service.Ticket.generation
LeanGtk.IBus.Service.Ticket.mk
LeanGtk.IBus.Service.Ticket.target
LeanGtk.IBus.Service.config
LeanGtk.IBus.Service.instDecidableEqInput
LeanGtk.IBus.Service.instDecidableEqInput.decEq
LeanGtk.IBus.Service.instDecidableEqOutcome
LeanGtk.IBus.Service.instDecidableEqOutput
LeanGtk.IBus.Service.instDecidableEqOutput.decEq
LeanGtk.IBus.Service.instDecidableEqTarget
LeanGtk.IBus.Service.instDecidableEqTarget.decEq
LeanGtk.IBus.Service.instDecidableEqTicket
LeanGtk.IBus.Service.instDecidableEqTicket.decEq
LeanGtk.IBus.Service.instReprInput
LeanGtk.IBus.Service.instReprInput.repr
LeanGtk.IBus.Service.instReprOutcome
LeanGtk.IBus.Service.instReprOutcome.repr
LeanGtk.IBus.Service.instReprOutput
LeanGtk.IBus.Service.instReprOutput.repr
LeanGtk.IBus.Service.instReprTarget
LeanGtk.IBus.Service.instReprTarget.repr
LeanGtk.IBus.Service.instReprTicket
LeanGtk.IBus.Service.instReprTicket.repr
LeanGtk.IBus.Service.start
```

### `LeanGtk.Backend.IBus.Wire`

```text
LeanGtk.IBus.Wire.Attribute
LeanGtk.IBus.Wire.Attribute.kind
LeanGtk.IBus.Wire.Attribute.mk
LeanGtk.IBus.Wire.Attribute.start
LeanGtk.IBus.Wire.Attribute.stop
LeanGtk.IBus.Wire.Attribute.value
LeanGtk.IBus.Wire.Composition
LeanGtk.IBus.Wire.Composition.cursor
LeanGtk.IBus.Wire.Composition.mk
LeanGtk.IBus.Wire.Composition.mode
LeanGtk.IBus.Wire.Composition.value
LeanGtk.IBus.Wire.Composition.visible
LeanGtk.IBus.Wire.Context
LeanGtk.IBus.Wire.Context.acknowledged
LeanGtk.IBus.Wire.Context.call
LeanGtk.IBus.Wire.Context.handled
LeanGtk.IBus.Wire.Context.owner
LeanGtk.IBus.Wire.Context.path
LeanGtk.IBus.Wire.Context.signal
LeanGtk.IBus.Wire.Key
LeanGtk.IBus.Wire.Key.code
LeanGtk.IBus.Wire.Key.mk
LeanGtk.IBus.Wire.Key.release
LeanGtk.IBus.Wire.Key.state
LeanGtk.IBus.Wire.Key.symbol
LeanGtk.IBus.Wire.Mode
LeanGtk.IBus.Wire.Mode.clear
LeanGtk.IBus.Wire.Mode.commit
LeanGtk.IBus.Wire.Request
LeanGtk.IBus.Wire.Request.clientCommitPreedit
LeanGtk.IBus.Wire.Request.cursor
LeanGtk.IBus.Wire.Request.destroy
LeanGtk.IBus.Wire.Request.focusIn
LeanGtk.IBus.Wire.Request.focusOut
LeanGtk.IBus.Wire.Request.key
LeanGtk.IBus.Wire.Request.reset
LeanGtk.IBus.Wire.Request.setCapabilities
LeanGtk.IBus.Wire.Signal
LeanGtk.IBus.Wire.Signal.commit
LeanGtk.IBus.Wire.Signal.encode
LeanGtk.IBus.Wire.Signal.forward
LeanGtk.IBus.Wire.Signal.hidePreedit
LeanGtk.IBus.Wire.Signal.showPreedit
LeanGtk.IBus.Wire.Signal.update
LeanGtk.IBus.Wire.Text
LeanGtk.IBus.Wire.Text.attributes
LeanGtk.IBus.Wire.Text.decode
LeanGtk.IBus.Wire.Text.encode
LeanGtk.IBus.Wire.Text.mk
LeanGtk.IBus.Wire.Text.text
LeanGtk.IBus.Wire.capabilities
LeanGtk.IBus.Wire.create
LeanGtk.IBus.Wire.created
LeanGtk.IBus.Wire.inputContext
LeanGtk.IBus.Wire.instDecidableEqAttribute
LeanGtk.IBus.Wire.instDecidableEqAttribute.decEq
LeanGtk.IBus.Wire.instDecidableEqComposition
LeanGtk.IBus.Wire.instDecidableEqComposition.decEq
LeanGtk.IBus.Wire.instDecidableEqContext
LeanGtk.IBus.Wire.instDecidableEqContext.decEq
LeanGtk.IBus.Wire.instDecidableEqKey
LeanGtk.IBus.Wire.instDecidableEqKey.decEq
LeanGtk.IBus.Wire.instDecidableEqMode
LeanGtk.IBus.Wire.instDecidableEqRequest
LeanGtk.IBus.Wire.instDecidableEqRequest.decEq
LeanGtk.IBus.Wire.instDecidableEqSignal
LeanGtk.IBus.Wire.instDecidableEqSignal.decEq
LeanGtk.IBus.Wire.instDecidableEqText
LeanGtk.IBus.Wire.instDecidableEqText.decEq
LeanGtk.IBus.Wire.instReprAttribute
LeanGtk.IBus.Wire.instReprAttribute.repr
LeanGtk.IBus.Wire.instReprComposition
LeanGtk.IBus.Wire.instReprComposition.repr
LeanGtk.IBus.Wire.instReprContext
LeanGtk.IBus.Wire.instReprContext.repr
LeanGtk.IBus.Wire.instReprKey
LeanGtk.IBus.Wire.instReprKey.repr
LeanGtk.IBus.Wire.instReprMode
LeanGtk.IBus.Wire.instReprMode.repr
LeanGtk.IBus.Wire.instReprRequest
LeanGtk.IBus.Wire.instReprRequest.repr
LeanGtk.IBus.Wire.instReprSignal
LeanGtk.IBus.Wire.instReprSignal.repr
LeanGtk.IBus.Wire.instReprText
LeanGtk.IBus.Wire.instReprText.repr
LeanGtk.IBus.Wire.service
```

### `LeanGtk.Backend.Interface`

```text
LeanGtk.Backend.Interface
LeanGtk.Backend.Interface.mk
LeanGtk.Backend.Interface.step
LeanGtk.Backend.Output
LeanGtk.Backend.Output.display
LeanGtk.Backend.Output.exit
LeanGtk.Backend.Output.mk
LeanGtk.Backend.Output.more
LeanGtk.Backend.Output.outputs
LeanGtk.Backend.Output.readLimit
LeanGtk.Backend.Output.uploaded
LeanGtk.Backend.Output.wakeAt
```

### `LeanGtk.Backend.Jobs`

```text
LeanGtk.Backend.Jobs.Command
LeanGtk.Backend.Jobs.Command.cancel
LeanGtk.Backend.Jobs.Command.effect
LeanGtk.Backend.Jobs.Command.launch
LeanGtk.Backend.Jobs.Ops
LeanGtk.Backend.Jobs.Ops.cancel
LeanGtk.Backend.Jobs.Ops.check
LeanGtk.Backend.Jobs.Ops.effect
LeanGtk.Backend.Jobs.Ops.launch
LeanGtk.Backend.Jobs.Ops.mk
LeanGtk.Backend.Jobs.Reply
LeanGtk.Backend.Jobs.Reply.effect
LeanGtk.Backend.Jobs.Reply.single
LeanGtk.Backend.Jobs.Reply.task
LeanGtk.Backend.Jobs.State
LeanGtk.Backend.Jobs.State.cleanup
LeanGtk.Backend.Jobs.State.issue
LeanGtk.Backend.Jobs.State.mk
LeanGtk.Backend.Jobs.State.pending
LeanGtk.Backend.Jobs.State.pop
LeanGtk.Backend.Jobs.State.probe
LeanGtk.Backend.Jobs.State.running
LeanGtk.Backend.Jobs.Work
LeanGtk.Backend.Jobs.Work.cancel
LeanGtk.Backend.Jobs.Work.effect
LeanGtk.Backend.Jobs.Work.launch
LeanGtk.Backend.Jobs.Work.probe
LeanGtk.Backend.Jobs.Work.ready
LeanGtk.Backend.Jobs.commands
LeanGtk.Backend.Jobs.perform
```

### `LeanGtk.Backend.Mac.Ax`

```text
LeanGtk.Mac.Ax.Delivery
LeanGtk.Mac.Ax.Delivery.focus
LeanGtk.Mac.Ax.Delivery.message
LeanGtk.Mac.Ax.Publication
LeanGtk.Mac.Ax.Publication.bytes
LeanGtk.Mac.Ax.Publication.mk
LeanGtk.Mac.Ax.Publication.revision
LeanGtk.Mac.Ax.Publication.rows
LeanGtk.Mac.Ax.Request
LeanGtk.Mac.Ax.Request.action
LeanGtk.Mac.Ax.Request.decode
LeanGtk.Mac.Ax.Request.encode
LeanGtk.Mac.Ax.Request.handle
LeanGtk.Mac.Ax.Request.mk
LeanGtk.Mac.Ax.Request.revision
LeanGtk.Mac.Ax.Rows
LeanGtk.Mac.Ax.Snapshot
LeanGtk.Mac.Ax.Snapshot.clear
LeanGtk.Mac.Ax.Snapshot.current
LeanGtk.Mac.Ax.Snapshot.empty
LeanGtk.Mac.Ax.Snapshot.handle?
LeanGtk.Mac.Ax.Snapshot.prepare
LeanGtk.Mac.Ax.Snapshot.publish
LeanGtk.Mac.Ax.Snapshot.receive
LeanGtk.Mac.Ax.Snapshot.revision
LeanGtk.Mac.Ax.actionBit
LeanGtk.Mac.Ax.instDecidableEqRequest
LeanGtk.Mac.Ax.instDecidableEqRequest.decEq
LeanGtk.Mac.Ax.instHashableNodeId
LeanGtk.Mac.Ax.instReprRequest
LeanGtk.Mac.Ax.instReprRequest.repr
LeanGtk.Mac.Ax.roleCode
```

### `LeanGtk.Backend.Mac.Backend`

```text
LeanGtk.Mac.Backend.Config
LeanGtk.Mac.Backend.Config.applicationName
LeanGtk.Mac.Backend.Config.background
LeanGtk.Mac.Backend.Config.controlMotion
LeanGtk.Mac.Backend.Config.env
LeanGtk.Mac.Backend.Config.fonts
LeanGtk.Mac.Backend.Config.host
LeanGtk.Mac.Backend.Config.mk
LeanGtk.Mac.Backend.State
LeanGtk.Mac.Backend.State.accessibility
LeanGtk.Mac.Backend.State.deliver
LeanGtk.Mac.Backend.State.requests
LeanGtk.Mac.Backend.State.runtime
LeanGtk.Mac.Backend.State.services
LeanGtk.Mac.Backend.State.transferClock
LeanGtk.Mac.Backend.interface
LeanGtk.Mac.Backend.start
LeanGtk.Mac.Backend.step
```

### `LeanGtk.Backend.Mac.Event`

```text
LeanGtk.Mac.Event
LeanGtk.Mac.Event.Consumed
LeanGtk.Mac.Event.decode
LeanGtk.Mac.Event.decode_ok
LeanGtk.Mac.Event.events
LeanGtk.Mac.Event.label
LeanGtk.Mac.Event.mk
LeanGtk.Mac.Event.raw
LeanGtk.Mac.Event.scale
```

### `LeanGtk.Backend.Mac.Loop`

```text
LeanGtk.Mac.Loop.Action
LeanGtk.Mac.Loop.Action.accessibility
LeanGtk.Mac.Loop.Action.advance
LeanGtk.Mac.Loop.Action.done
LeanGtk.Mac.Loop.Action.job
LeanGtk.Mac.Loop.Action.openWindow
LeanGtk.Mac.Loop.Action.poll
LeanGtk.Mac.Loop.Action.present
LeanGtk.Mac.Loop.Action.readback
LeanGtk.Mac.Loop.Action.service
LeanGtk.Mac.Loop.Action.transfer
LeanGtk.Mac.Loop.Config
LeanGtk.Mac.Loop.Config.backend
LeanGtk.Mac.Loop.Config.checkFrames
LeanGtk.Mac.Loop.Config.mk
LeanGtk.Mac.Loop.Config.size
LeanGtk.Mac.Loop.Config.stopAfter
LeanGtk.Mac.Loop.Frame
LeanGtk.Mac.Loop.Frame.height
LeanGtk.Mac.Loop.Frame.pixels
LeanGtk.Mac.Loop.Frame.width
LeanGtk.Mac.Loop.Ops
LeanGtk.Mac.Loop.Ops.closeWindow
LeanGtk.Mac.Loop.Ops.jobs
LeanGtk.Mac.Loop.Ops.mk
LeanGtk.Mac.Loop.Ops.next
LeanGtk.Mac.Loop.Ops.now
LeanGtk.Mac.Loop.Ops.openWindow
LeanGtk.Mac.Loop.Ops.present
LeanGtk.Mac.Loop.Ops.readback
LeanGtk.Mac.Loop.State
LeanGtk.Mac.Loop.State.plan
LeanGtk.Mac.Loop.State.stats
LeanGtk.Mac.Loop.Stats
LeanGtk.Mac.Loop.Stats.checked
LeanGtk.Mac.Loop.Stats.code
LeanGtk.Mac.Loop.Stats.frames
LeanGtk.Mac.Loop.Stats.mk
LeanGtk.Mac.Loop.cleanup
LeanGtk.Mac.Loop.instDecidableEqStats
LeanGtk.Mac.Loop.instDecidableEqStats.decEq
LeanGtk.Mac.Loop.instReprStats
LeanGtk.Mac.Loop.instReprStats.repr
LeanGtk.Mac.Loop.perform
LeanGtk.Mac.Loop.start
LeanGtk.Mac.Loop.timeout
```

### `LeanGtk.Backend.Mac.Menu`

```text
LeanGtk.Mac.Menu.Group
LeanGtk.Mac.Menu.Group.items
LeanGtk.Mac.Menu.Group.key
LeanGtk.Mac.Menu.Group.mk
LeanGtk.Mac.Menu.Group.title
LeanGtk.Mac.Menu.Item
LeanGtk.Mac.Menu.Item.enabled
LeanGtk.Mac.Menu.Item.hint
LeanGtk.Mac.Menu.Item.key
LeanGtk.Mac.Menu.Item.mk
LeanGtk.Mac.Menu.Item.tag
LeanGtk.Mac.Menu.Item.title
LeanGtk.Mac.Menu.Snapshot
LeanGtk.Mac.Menu.Snapshot.empty
LeanGtk.Mac.Menu.Snapshot.groups
LeanGtk.Mac.Menu.Snapshot.lookup
LeanGtk.Mac.Menu.Snapshot.lookup_stale
LeanGtk.Mac.Menu.Snapshot.publish
LeanGtk.Mac.Menu.Snapshot.revision
LeanGtk.Mac.Menu.instDecidableEqGroup
LeanGtk.Mac.Menu.instDecidableEqGroup.decEq
LeanGtk.Mac.Menu.instDecidableEqItem
LeanGtk.Mac.Menu.instDecidableEqItem.decEq
LeanGtk.Mac.Menu.instReprGroup
LeanGtk.Mac.Menu.instReprGroup.repr
LeanGtk.Mac.Menu.instReprItem
LeanGtk.Mac.Menu.instReprItem.repr
```

### `LeanGtk.Backend.Mac.Panels`

```text
LeanGtk.Mac.Panels.Completion
LeanGtk.Mac.Panels.Completion.cancelled
LeanGtk.Mac.Panels.Completion.failed
LeanGtk.Mac.Panels.Completion.selected
LeanGtk.Mac.Panels.State
LeanGtk.Mac.Panels.State.cancel
LeanGtk.Mac.Panels.State.dispatch
LeanGtk.Mac.Panels.State.empty
LeanGtk.Mac.Panels.State.grant_origin
LeanGtk.Mac.Panels.State.pending
LeanGtk.Mac.Panels.State.receive
LeanGtk.Mac.Panels.State.serial
LeanGtk.Mac.Panels.instDecidableEqCompletion
LeanGtk.Mac.Panels.instDecidableEqCompletion.decEq
LeanGtk.Mac.Panels.instReprCompletion
LeanGtk.Mac.Panels.instReprCompletion.repr
LeanGtk.Mac.Panels.validPath
```

### `LeanGtk.Backend.Mac.Pasteboard`

```text
LeanGtk.Mac.Pasteboard.Completion
LeanGtk.Mac.Pasteboard.Completion.cancelled
LeanGtk.Mac.Pasteboard.Completion.copied
LeanGtk.Mac.Pasteboard.Completion.failed
LeanGtk.Mac.Pasteboard.Completion.pasted
LeanGtk.Mac.Pasteboard.State
LeanGtk.Mac.Pasteboard.State.busy
LeanGtk.Mac.Pasteboard.State.cancel
LeanGtk.Mac.Pasteboard.State.dispatch
LeanGtk.Mac.Pasteboard.State.empty
LeanGtk.Mac.Pasteboard.State.receive
LeanGtk.Mac.Pasteboard.State.serial
LeanGtk.Mac.Pasteboard.instDecidableEqCompletion
LeanGtk.Mac.Pasteboard.instDecidableEqCompletion.decEq
LeanGtk.Mac.Pasteboard.instReprCompletion
LeanGtk.Mac.Pasteboard.instReprCompletion.repr
LeanGtk.Mac.Transfer.Clock
LeanGtk.Mac.Transfer.Clock.authorize
LeanGtk.Mac.Transfer.Clock.authorize_recorded
LeanGtk.Mac.Transfer.Clock.epoch
LeanGtk.Mac.Transfer.Clock.ledger
LeanGtk.Mac.Transfer.Op
LeanGtk.Mac.Transfer.Op.panel
LeanGtk.Mac.Transfer.Op.read
LeanGtk.Mac.Transfer.Op.write
LeanGtk.Mac.Transfer.Outcome
LeanGtk.Mac.Transfer.Outcome.cancelled
LeanGtk.Mac.Transfer.Outcome.failed
LeanGtk.Mac.Transfer.Outcome.success
LeanGtk.Mac.Transfer.Packet
LeanGtk.Mac.Transfer.Packet.bytes
LeanGtk.Mac.Transfer.Packet.deadline
LeanGtk.Mac.Transfer.Packet.op
LeanGtk.Mac.Transfer.Packet.serial
LeanGtk.Mac.Transfer.Reply
LeanGtk.Mac.Transfer.Reply.mk
LeanGtk.Mac.Transfer.Reply.op
LeanGtk.Mac.Transfer.Reply.outcome
LeanGtk.Mac.Transfer.Reply.serial
LeanGtk.Mac.Transfer.check
LeanGtk.Mac.Transfer.clock
LeanGtk.Mac.Transfer.decode
LeanGtk.Mac.Transfer.instDecidableEqOp
LeanGtk.Mac.Transfer.instDecidableEqOp.decEq
LeanGtk.Mac.Transfer.instReprOp
LeanGtk.Mac.Transfer.instReprOp.repr
LeanGtk.Mac.Transfer.revoke
LeanGtk.Mac.Transfer.sample
LeanGtk.Mac.Transfer.submit
```

### `LeanGtk.Backend.Mac.Service`

```text
LeanGtk.Mac.Service.Config
LeanGtk.Mac.Service.Config.accessibility
LeanGtk.Mac.Service.Config.appearance
LeanGtk.Mac.Service.Config.menu
LeanGtk.Mac.Service.Config.mk
LeanGtk.Mac.Service.Config.panel
LeanGtk.Mac.Service.Config.pasteboard
LeanGtk.Mac.Service.Config.title
LeanGtk.Mac.Service.Input
LeanGtk.Mac.Service.Input.appearance
LeanGtk.Mac.Service.Input.event
LeanGtk.Mac.Service.Input.menu
LeanGtk.Mac.Service.Publication
LeanGtk.Mac.Service.Publication.bytes
LeanGtk.Mac.Service.Publication.groups
LeanGtk.Mac.Service.Publication.mk
LeanGtk.Mac.Service.Publication.revision
LeanGtk.Mac.Service.Request
LeanGtk.Mac.Service.Request.check
LeanGtk.Mac.Service.Request.menu
LeanGtk.Mac.Service.Request.packet
LeanGtk.Mac.Service.Request.watchAppearance
LeanGtk.Mac.Service.Rows
LeanGtk.Mac.Service.TransferCall
LeanGtk.Mac.Service.TransferCall.budget
LeanGtk.Mac.Service.TransferCall.pollPanel
LeanGtk.Mac.Service.TransferCall.revoke
LeanGtk.Mac.Service.TransferCall.submit
LeanGtk.Mac.Service.decode
LeanGtk.Mac.Service.inputLimit
LeanGtk.Mac.Service.isAction
LeanGtk.Mac.Service.send
LeanGtk.Mac.Service.transfer
```

### `LeanGtk.Backend.Portal.Appearance`

```text
LeanGtk.Portal.Appearance.State
LeanGtk.Portal.Appearance.State.current
LeanGtk.Portal.Appearance.State.fallback
LeanGtk.Portal.Appearance.State.preferences
LeanGtk.Portal.Appearance.config
```

### `LeanGtk.Backend.Portal.Commands`

```text
LeanGtk.Portal.Commands.Payload
LeanGtk.Portal.Commands.Payload.notification
LeanGtk.Portal.Commands.Payload.uri
LeanGtk.Portal.Commands.Peer
LeanGtk.Portal.Commands.Peer.caller
LeanGtk.Portal.Commands.Peer.handleToken
LeanGtk.Portal.Commands.Peer.mk
LeanGtk.Portal.Commands.Peer.owner
LeanGtk.Portal.Commands.Peer.parent
LeanGtk.Portal.Commands.Prepared
LeanGtk.Portal.Commands.Prepared.Matches
LeanGtk.Portal.Commands.Prepared.operation
LeanGtk.Portal.Commands.Prepared.payload
LeanGtk.Portal.Commands.Prepared.token
LeanGtk.Portal.Commands.handles
LeanGtk.Portal.Commands.prepare
LeanGtk.Portal.Commands.prepare_ok
LeanGtk.Portal.Commands.priority
```

### `LeanGtk.Backend.Portal.Dispatch`

```text
LeanGtk.Portal.Dispatch.Action
LeanGtk.Portal.Dispatch.Action.clock
LeanGtk.Portal.Dispatch.Action.input
LeanGtk.Portal.Dispatch.Action.reserve
LeanGtk.Portal.Dispatch.Completion
LeanGtk.Portal.Dispatch.Completion.denied
LeanGtk.Portal.Dispatch.Completion.notified
LeanGtk.Portal.Dispatch.Completion.opened
LeanGtk.Portal.Dispatch.Decision
LeanGtk.Portal.Dispatch.Input
LeanGtk.Portal.Dispatch.Input.abort
LeanGtk.Portal.Dispatch.Input.check
LeanGtk.Portal.Dispatch.Input.submit
LeanGtk.Portal.Dispatch.Job
LeanGtk.Portal.Dispatch.Job.mk
LeanGtk.Portal.Dispatch.Job.owner
LeanGtk.Portal.Dispatch.Job.peer
LeanGtk.Portal.Dispatch.Job.receipt
LeanGtk.Portal.Dispatch.Mint
LeanGtk.Portal.Dispatch.State
LeanGtk.Portal.Dispatch.State.active
LeanGtk.Portal.Dispatch.State.application
LeanGtk.Portal.Dispatch.State.authorize
LeanGtk.Portal.Dispatch.State.callPending
LeanGtk.Portal.Dispatch.State.canStart
LeanGtk.Portal.Dispatch.State.disconnected
LeanGtk.Portal.Dispatch.State.emit
LeanGtk.Portal.Dispatch.State.emitted
LeanGtk.Portal.Dispatch.State.firstByte
LeanGtk.Portal.Dispatch.State.issued
LeanGtk.Portal.Dispatch.State.job
LeanGtk.Portal.Dispatch.State.needsCheck
LeanGtk.Portal.Dispatch.State.receive
LeanGtk.Portal.Dispatch.State.rechecked
LeanGtk.Portal.Dispatch.advance
LeanGtk.Portal.Dispatch.config
LeanGtk.Portal.Dispatch.ledger
LeanGtk.Portal.Dispatch.live
LeanGtk.Portal.Dispatch.method
LeanGtk.Portal.Dispatch.replay
LeanGtk.Portal.Dispatch.ruleFor
```

### `LeanGtk.Backend.Portal.Notify`

```text
LeanGtk.Portal.Notify.Priority
LeanGtk.Portal.Notify.Priority.high
LeanGtk.Portal.Notify.Priority.low
LeanGtk.Portal.Notify.Priority.normal
LeanGtk.Portal.Notify.Priority.urgent
LeanGtk.Portal.Notify.acknowledge
LeanGtk.Portal.Notify.add
LeanGtk.Portal.Notify.instDecidableEqPriority
LeanGtk.Portal.Notify.instReprPriority
LeanGtk.Portal.Notify.instReprPriority.repr
LeanGtk.Portal.Notify.remove
```

### `LeanGtk.Backend.Portal.OpenUri`

```text
LeanGtk.Portal.OpenUri.Outcome
LeanGtk.Portal.OpenUri.Outcome.cancelled
LeanGtk.Portal.OpenUri.Outcome.other
LeanGtk.Portal.OpenUri.Outcome.success
LeanGtk.Portal.OpenUri.Pending
LeanGtk.Portal.OpenUri.Pending.response
LeanGtk.Portal.OpenUri.Request
LeanGtk.Portal.OpenUri.Request.call
LeanGtk.Portal.OpenUri.Request.confirm
LeanGtk.Portal.OpenUri.Request.handle
LeanGtk.Portal.OpenUri.Request.rule
LeanGtk.Portal.OpenUri.instDecidableEqOutcome
LeanGtk.Portal.OpenUri.instReprOutcome
LeanGtk.Portal.OpenUri.instReprOutcome.repr
LeanGtk.Portal.OpenUri.prepare
LeanGtk.Portal.OpenUri.validUri
```

### `LeanGtk.Backend.Portal.Settings`

```text
LeanGtk.Portal.Settings.Preferences
LeanGtk.Portal.Settings.Preferences.dark
LeanGtk.Portal.Settings.Preferences.highContrast
LeanGtk.Portal.Settings.Preferences.mk
LeanGtk.Portal.Settings.Preferences.reduceMotion
LeanGtk.Portal.Settings.Preferences.textScale
LeanGtk.Portal.Settings.Snapshot
LeanGtk.Portal.Settings.Snapshot.owner
LeanGtk.Portal.Settings.Snapshot.preferences
LeanGtk.Portal.Settings.Snapshot.update
LeanGtk.Portal.Settings.instDecidableEqPreferences
LeanGtk.Portal.Settings.instDecidableEqPreferences.decEq
LeanGtk.Portal.Settings.instReprPreferences
LeanGtk.Portal.Settings.instReprPreferences.repr
LeanGtk.Portal.Settings.ofReply
LeanGtk.Portal.Settings.readAll
LeanGtk.Portal.Settings.rule
```

### `LeanGtk.Backend.Posix`

```text
LeanGtk.Driver.Posix.Ready
LeanGtk.Driver.Posix.Ready.decode
LeanGtk.Driver.Posix.Ready.error
LeanGtk.Driver.Posix.Ready.hangup
LeanGtk.Driver.Posix.Ready.interrupted
LeanGtk.Driver.Posix.Ready.mk
LeanGtk.Driver.Posix.Ready.pair
LeanGtk.Driver.Posix.Ready.readable
LeanGtk.Driver.Posix.Ready.writable
LeanGtk.Driver.Posix.displayName
LeanGtk.Driver.Posix.instDecidableEqReady
LeanGtk.Driver.Posix.instDecidableEqReady.decEq
LeanGtk.Driver.Posix.instReprReady
LeanGtk.Driver.Posix.instReprReady.repr
LeanGtk.Driver.Posix.socketName
LeanGtk.Driver.Posix.timeout
```

### `LeanGtk.Backend.Wayland.Backend`

```text
LeanGtk.Wayland.Backend.Config
LeanGtk.Wayland.Backend.Config.appId
LeanGtk.Wayland.Backend.Config.background
LeanGtk.Wayland.Backend.Config.controlMotion
LeanGtk.Wayland.Backend.Config.controls
LeanGtk.Wayland.Backend.Config.endian
LeanGtk.Wayland.Backend.Config.env
LeanGtk.Wayland.Backend.Config.fonts
LeanGtk.Wayland.Backend.Config.height
LeanGtk.Wayland.Backend.Config.host
LeanGtk.Wayland.Backend.Config.mk
LeanGtk.Wayland.Backend.Config.title
LeanGtk.Wayland.Backend.Config.width
LeanGtk.Wayland.Backend.Controls
LeanGtk.Wayland.Backend.Controls.action
LeanGtk.Wayland.Backend.Controls.confirmed
LeanGtk.Wayland.Backend.Controls.mk
LeanGtk.Wayland.Backend.State
LeanGtk.Wayland.Backend.State.cfg
LeanGtk.Wayland.Backend.State.keymapBytes
LeanGtk.Wayland.Backend.State.runtime
LeanGtk.Wayland.Backend.State.session
LeanGtk.Wayland.Backend.interface
LeanGtk.Wayland.Backend.keymap
LeanGtk.Wayland.Backend.start
LeanGtk.Wayland.Backend.step
```

### `LeanGtk.Backend.Wayland.Client`

```text
LeanGtk.Wayland.Client.Control
LeanGtk.Wayland.Client.Control.maximize
LeanGtk.Wayland.Client.Control.minimize
LeanGtk.Wayland.Client.Control.restore
LeanGtk.Wayland.Client.Geometry
LeanGtk.Wayland.Client.Geometry.activated
LeanGtk.Wayland.Client.Geometry.fullscreen
LeanGtk.Wayland.Client.Geometry.height
LeanGtk.Wayland.Client.Geometry.maximized
LeanGtk.Wayland.Client.Geometry.mk
LeanGtk.Wayland.Client.Geometry.resizing
LeanGtk.Wayland.Client.Geometry.width
LeanGtk.Wayland.Client.Notice
LeanGtk.Wayland.Client.Notice.close
LeanGtk.Wayland.Client.Notice.configured
LeanGtk.Wayland.Client.Notice.core
LeanGtk.Wayland.Client.Notice.external
LeanGtk.Wayland.Client.Notice.none
LeanGtk.Wayland.Client.Notice.output
LeanGtk.Wayland.Client.Notice.ping
LeanGtk.Wayland.Client.Notice.ready
LeanGtk.Wayland.Client.Output
LeanGtk.Wayland.Client.Output.mk
LeanGtk.Wayland.Client.Output.notice
LeanGtk.Wayland.Client.Output.requests
LeanGtk.Wayland.Client.Output.state
LeanGtk.Wayland.Client.Phase
LeanGtk.Wayland.Client.Phase.active
LeanGtk.Wayland.Client.Phase.closed
LeanGtk.Wayland.Client.Phase.discovering
LeanGtk.Wayland.Client.State
LeanGtk.Wayland.Client.State.closeWindow
LeanGtk.Wayland.Client.State.control
LeanGtk.Wayland.Client.State.finish
LeanGtk.Wayland.Client.State.mk
LeanGtk.Wayland.Client.State.openWindow
LeanGtk.Wayland.Client.State.phase
LeanGtk.Wayland.Client.State.presentable
LeanGtk.Wayland.Client.State.presentable_ok
LeanGtk.Wayland.Client.State.receive
LeanGtk.Wayland.Client.State.registry
LeanGtk.Wayland.Client.Window
LeanGtk.Wayland.Client.Window.current
LeanGtk.Wayland.Client.Window.mk
LeanGtk.Wayland.Client.Window.role
LeanGtk.Wayland.Client.Window.serial
LeanGtk.Wayland.Client.Window.shell
LeanGtk.Wayland.Client.Window.surface
LeanGtk.Wayland.Client.instDecidableEqGeometry
LeanGtk.Wayland.Client.instDecidableEqGeometry.decEq
LeanGtk.Wayland.Client.instReprGeometry
LeanGtk.Wayland.Client.instReprGeometry.repr
LeanGtk.Wayland.Client.start
```

### `LeanGtk.Backend.Wayland.Loop`

```text
LeanGtk.Wayland.Loop.Action
LeanGtk.Wayland.Loop.Action.advance
LeanGtk.Wayland.Loop.Action.connect
LeanGtk.Wayland.Loop.Action.done
LeanGtk.Wayland.Loop.Action.job
LeanGtk.Wayland.Loop.Action.mutate
LeanGtk.Wayland.Loop.Action.poll
LeanGtk.Wayland.Loop.Action.recv
LeanGtk.Wayland.Loop.Action.send
LeanGtk.Wayland.Loop.Action.take
LeanGtk.Wayland.Loop.Batch
LeanGtk.Wayland.Loop.Batch.next
LeanGtk.Wayland.Loop.Batch.sent
LeanGtk.Wayland.Loop.Config
LeanGtk.Wayland.Loop.Config.backend
LeanGtk.Wayland.Loop.Config.mk
LeanGtk.Wayland.Loop.Config.path
LeanGtk.Wayland.Loop.Config.poolBudget
LeanGtk.Wayland.Loop.Config.stopAfter
LeanGtk.Wayland.Loop.Mutation
LeanGtk.Wayland.Loop.Mutation.alloc
LeanGtk.Wayland.Loop.Mutation.dispose
LeanGtk.Wayland.Loop.Mutation.write
LeanGtk.Wayland.Loop.Ops
LeanGtk.Wayland.Loop.Ops.alloc
LeanGtk.Wayland.Loop.Ops.close
LeanGtk.Wayland.Loop.Ops.connect
LeanGtk.Wayland.Loop.Ops.dispose
LeanGtk.Wayland.Loop.Ops.jobs
LeanGtk.Wayland.Loop.Ops.mk
LeanGtk.Wayland.Loop.Ops.now
LeanGtk.Wayland.Loop.Ops.poll
LeanGtk.Wayland.Loop.Ops.recv
LeanGtk.Wayland.Loop.Ops.send
LeanGtk.Wayland.Loop.Ops.take
LeanGtk.Wayland.Loop.Ops.write
LeanGtk.Wayland.Loop.Segment
LeanGtk.Wayland.Loop.Segment.bytes
LeanGtk.Wayland.Loop.Segment.key
LeanGtk.Wayland.Loop.Segment.length
LeanGtk.Wayland.Loop.Segment.mk
LeanGtk.Wayland.Loop.Segment.offset
LeanGtk.Wayland.Loop.State
LeanGtk.Wayland.Loop.State.plan
LeanGtk.Wayland.Loop.State.stats
LeanGtk.Wayland.Loop.Stats
LeanGtk.Wayland.Loop.Stats.code
LeanGtk.Wayland.Loop.Stats.disconnected
LeanGtk.Wayland.Loop.Stats.frames
LeanGtk.Wayland.Loop.Stats.mk
LeanGtk.Wayland.Loop.batch
LeanGtk.Wayland.Loop.cleanup
LeanGtk.Wayland.Loop.instDecidableEqStats
LeanGtk.Wayland.Loop.instDecidableEqStats.decEq
LeanGtk.Wayland.Loop.instReprStats
LeanGtk.Wayland.Loop.instReprStats.repr
LeanGtk.Wayland.Loop.perform
LeanGtk.Wayland.Loop.start
LeanGtk.Wayland.Loop.timeout
```

### `LeanGtk.Backend.Wayland.Presentation`

```text
LeanGtk.Wayland.Presentation.Extensions
LeanGtk.Wayland.Presentation.Extensions.fractional
LeanGtk.Wayland.Presentation.Extensions.mk
LeanGtk.Wayland.Presentation.Extensions.viewport
LeanGtk.Wayland.Presentation.Extent
LeanGtk.Wayland.Presentation.Extent.bounded
LeanGtk.Wayland.Presentation.Extent.height
LeanGtk.Wayland.Presentation.Extent.mk
LeanGtk.Wayland.Presentation.Extent.scale
LeanGtk.Wayland.Presentation.Extent.width
LeanGtk.Wayland.Presentation.Notice
LeanGtk.Wayland.Presentation.Notice.preferred
LeanGtk.Wayland.Presentation.Notice.ready
LeanGtk.Wayland.Presentation.Publication
LeanGtk.Wayland.Presentation.Publication.mk
LeanGtk.Wayland.Presentation.Publication.pool
LeanGtk.Wayland.Presentation.Publication.registry
LeanGtk.Wayland.Presentation.Publication.requests
LeanGtk.Wayland.Presentation.Publication.state
LeanGtk.Wayland.Presentation.Publication.upload
LeanGtk.Wayland.Presentation.State
LeanGtk.Wayland.Presentation.State.blocked
LeanGtk.Wayland.Presentation.State.extensions
LeanGtk.Wayland.Presentation.State.finish
LeanGtk.Wayland.Presentation.State.measure
LeanGtk.Wayland.Presentation.State.pending
LeanGtk.Wayland.Presentation.State.preferred
LeanGtk.Wayland.Presentation.State.receive
LeanGtk.Wayland.Presentation.State.submit
LeanGtk.Wayland.Presentation.State.submitQueued
LeanGtk.Wayland.Presentation.State.surface
LeanGtk.Wayland.Presentation.instDecidableEqNotice
LeanGtk.Wayland.Presentation.instDecidableEqNotice.decEq
LeanGtk.Wayland.Presentation.pixels
LeanGtk.Wayland.Presentation.pixels_nearest
LeanGtk.Wayland.Presentation.start
```

### `LeanGtk.Backend.Wayland.Registry`

```text
LeanGtk.Wayland.Registry.Allocated
LeanGtk.Wayland.Registry.Entry
LeanGtk.Wayland.Registry.Entry.generation
LeanGtk.Wayland.Registry.Entry.iface
LeanGtk.Wayland.Registry.Entry.mk
LeanGtk.Wayland.Registry.Entry.origin
LeanGtk.Wayland.Registry.Entry.retired
LeanGtk.Wayland.Registry.Entry.version
LeanGtk.Wayland.Registry.Event
LeanGtk.Wayland.Registry.Event.announced
LeanGtk.Wayland.Registry.Event.deleted
LeanGtk.Wayland.Registry.Event.removed
LeanGtk.Wayland.Registry.Global
LeanGtk.Wayland.Registry.Global.generation
LeanGtk.Wayland.Registry.Global.iface
LeanGtk.Wayland.Registry.Global.mk
LeanGtk.Wayland.Registry.Global.name
LeanGtk.Wayland.Registry.Global.version
LeanGtk.Wayland.Registry.Handle
LeanGtk.Wayland.Registry.Handle.generation
LeanGtk.Wayland.Registry.Handle.id
LeanGtk.Wayland.Registry.State
LeanGtk.Wayland.Registry.State.allocate
LeanGtk.Wayland.Registry.State.allocated
LeanGtk.Wayland.Registry.State.announce
LeanGtk.Wayland.Registry.State.bindGlobal
LeanGtk.Wayland.Registry.State.bound_global
LeanGtk.Wayland.Registry.State.child
LeanGtk.Wayland.Registry.State.deleteId
LeanGtk.Wayland.Registry.State.delete_other
LeanGtk.Wayland.Registry.State.deleted
LeanGtk.Wayland.Registry.State.endian
LeanGtk.Wayland.Registry.State.find?
LeanGtk.Wayland.Registry.State.global?
LeanGtk.Wayland.Registry.State.lookup
LeanGtk.Wayland.Registry.State.receive
LeanGtk.Wayland.Registry.State.resolve
LeanGtk.Wayland.Registry.State.resolved
LeanGtk.Wayland.Registry.State.retire
LeanGtk.Wayland.Registry.State.retired
LeanGtk.Wayland.Registry.State.server
LeanGtk.Wayland.Registry.State.server_allocated
LeanGtk.Wayland.Registry.State.unique
LeanGtk.Wayland.Registry.State.withdraw
LeanGtk.Wayland.Registry.display
LeanGtk.Wayland.Registry.instDecidableEqEntry
LeanGtk.Wayland.Registry.instDecidableEqEntry.decEq
LeanGtk.Wayland.Registry.instDecidableEqEvent
LeanGtk.Wayland.Registry.instDecidableEqEvent.decEq
LeanGtk.Wayland.Registry.instDecidableEqGlobal
LeanGtk.Wayland.Registry.instDecidableEqGlobal.decEq
LeanGtk.Wayland.Registry.instDecidableEqHandle
LeanGtk.Wayland.Registry.instDecidableEqHandle.decEq
LeanGtk.Wayland.Registry.instReprEntry
LeanGtk.Wayland.Registry.instReprEntry.repr
LeanGtk.Wayland.Registry.instReprEvent
LeanGtk.Wayland.Registry.instReprEvent.repr
LeanGtk.Wayland.Registry.instReprGlobal
LeanGtk.Wayland.Registry.instReprGlobal.repr
LeanGtk.Wayland.Registry.instReprHandle
LeanGtk.Wayland.Registry.instReprHandle.repr
LeanGtk.Wayland.Registry.negotiate
LeanGtk.Wayland.Registry.registry
LeanGtk.Wayland.Registry.start
```

### `LeanGtk.Backend.Wayland.Seat`

```text
LeanGtk.Wayland.Seat.Delivery
LeanGtk.Wayland.Seat.Delivery.bounded
LeanGtk.Wayland.Seat.Delivery.events
LeanGtk.Wayland.Seat.Delivery.mk
LeanGtk.Wayland.Seat.Delivery.surface
LeanGtk.Wayland.Seat.Lookup
LeanGtk.Wayland.Seat.Output
LeanGtk.Wayland.Seat.Output.deliveries
LeanGtk.Wayland.Seat.Output.mk
LeanGtk.Wayland.Seat.Output.registry
LeanGtk.Wayland.Seat.Output.requests
LeanGtk.Wayland.Seat.Output.state
LeanGtk.Wayland.Seat.State
LeanGtk.Wayland.Seat.State.focus
LeanGtk.Wayland.Seat.State.global
LeanGtk.Wayland.Seat.State.hover
LeanGtk.Wayland.Seat.State.keyboard
LeanGtk.Wayland.Seat.State.keymap
LeanGtk.Wayland.Seat.State.keymapSize
LeanGtk.Wayland.Seat.State.modifiers
LeanGtk.Wayland.Seat.State.pointer
LeanGtk.Wayland.Seat.State.receive
LeanGtk.Wayland.Seat.State.release
LeanGtk.Wayland.Seat.State.seat
LeanGtk.Wayland.Seat.State.stream
LeanGtk.Wayland.Seat.bindSeat
LeanGtk.Wayland.Seat.delivery_bounds
```

### `LeanGtk.Backend.Wayland.Session`

```text
LeanGtk.Wayland.Geometry
LeanGtk.Wayland.Geometry.height
LeanGtk.Wayland.Geometry.mk
LeanGtk.Wayland.Geometry.preferred
LeanGtk.Wayland.Geometry.width
LeanGtk.Wayland.Operation
LeanGtk.Wayland.Operation.allocate
LeanGtk.Wayland.Operation.dispose
LeanGtk.Wayland.Operation.write
LeanGtk.Wayland.Session
LeanGtk.Wayland.Session.clear
LeanGtk.Wayland.Session.client
LeanGtk.Wayland.Session.control
LeanGtk.Wayland.Session.display
LeanGtk.Wayland.Session.draining
LeanGtk.Wayland.Session.enqueue
LeanGtk.Wayland.Session.events
LeanGtk.Wayland.Session.finish
LeanGtk.Wayland.Session.flush
LeanGtk.Wayland.Session.geometry
LeanGtk.Wayland.Session.keymapSize
LeanGtk.Wayland.Session.mk
LeanGtk.Wayland.Session.operations
LeanGtk.Wayland.Session.pool
LeanGtk.Wayland.Session.presentation
LeanGtk.Wayland.Session.receive
LeanGtk.Wayland.Session.resize
LeanGtk.Wayland.Session.seat
LeanGtk.Wayland.Session.shm
LeanGtk.Wayland.Session.start
LeanGtk.Wayland.Session.uploaded
LeanGtk.Wayland.instDecidableEqGeometry
LeanGtk.Wayland.instDecidableEqGeometry.decEq
```

### `LeanGtk.Backend.Wayland.Shm`

```text
LeanGtk.Wayland.Shm.Binding
LeanGtk.Wayland.Shm.Binding.argb
LeanGtk.Wayland.Shm.Binding.create
LeanGtk.Wayland.Shm.Binding.format
LeanGtk.Wayland.Shm.Binding.shm
LeanGtk.Wayland.Shm.Buffer
LeanGtk.Wayland.Shm.Buffer.busy
LeanGtk.Wayland.Shm.Buffer.handle
LeanGtk.Wayland.Shm.Creation
LeanGtk.Wayland.Shm.Creation.createPool
LeanGtk.Wayland.Shm.Creation.first
LeanGtk.Wayland.Shm.Creation.mk
LeanGtk.Wayland.Shm.Creation.second
LeanGtk.Wayland.Shm.Pool
LeanGtk.Wayland.Shm.Pool.bounded
LeanGtk.Wayland.Shm.Pool.busy
LeanGtk.Wayland.Shm.Pool.destroy
LeanGtk.Wayland.Shm.Pool.first
LeanGtk.Wayland.Shm.Pool.handle
LeanGtk.Wayland.Shm.Pool.height
LeanGtk.Wayland.Shm.Pool.release
LeanGtk.Wayland.Shm.Pool.second
LeanGtk.Wayland.Shm.Pool.size
LeanGtk.Wayland.Shm.Pool.submit
LeanGtk.Wayland.Shm.Pool.width
LeanGtk.Wayland.Shm.Upload
LeanGtk.Wayland.Shm.Upload.attach
LeanGtk.Wayland.Shm.Upload.buffer
LeanGtk.Wayland.Shm.Upload.bytes
LeanGtk.Wayland.Shm.Upload.commit
LeanGtk.Wayland.Shm.Upload.damage
LeanGtk.Wayland.Shm.Upload.mk
LeanGtk.Wayland.Shm.Upload.offset
LeanGtk.Wayland.Shm.Upload.pool
LeanGtk.Wayland.Shm.argb
LeanGtk.Wayland.Shm.bindShm
LeanGtk.Wayland.Shm.upload_bounds
```

### `LeanGtk.Backend.Wayland.Wire.Arguments`

```text
LeanGtk.Wayland.Wire.Arg
LeanGtk.Wayland.Wire.Arg.array
LeanGtk.Wayland.Wire.Arg.dynamicId
LeanGtk.Wayland.Wire.Arg.fd
LeanGtk.Wayland.Wire.Arg.fixed
LeanGtk.Wayland.Wire.Arg.int
LeanGtk.Wayland.Wire.Arg.newId
LeanGtk.Wayland.Wire.Arg.object
LeanGtk.Wayland.Wire.Arg.string
LeanGtk.Wayland.Wire.Arg.uint
LeanGtk.Wayland.Wire.ArgType
LeanGtk.Wayland.Wire.ArgType.array
LeanGtk.Wayland.Wire.ArgType.dynamicId
LeanGtk.Wayland.Wire.ArgType.fd
LeanGtk.Wayland.Wire.ArgType.fixed
LeanGtk.Wayland.Wire.ArgType.int
LeanGtk.Wayland.Wire.ArgType.newId
LeanGtk.Wayland.Wire.ArgType.object
LeanGtk.Wayland.Wire.ArgType.string
LeanGtk.Wayland.Wire.ArgType.uint
LeanGtk.Wayland.Wire.Arguments.Consumed
LeanGtk.Wayland.Wire.Arguments.Progress
LeanGtk.Wayland.Wire.Arguments.Scan
LeanGtk.Wayland.Wire.Arguments.Scan.done
LeanGtk.Wayland.Wire.Arguments.Scan.needBytes
LeanGtk.Wayland.Wire.Arguments.Scan.needFDs
LeanGtk.Wayland.Wire.Arguments.decode
LeanGtk.Wayland.Wire.Arguments.decode_ok
LeanGtk.Wayland.Wire.Arguments.encode
LeanGtk.Wayland.Wire.Arguments.encoded
LeanGtk.Wayland.Wire.Arguments.instDecidableEqScan
LeanGtk.Wayland.Wire.Arguments.instDecidableEqScan.decEq
LeanGtk.Wayland.Wire.Arguments.ordered
LeanGtk.Wayland.Wire.Arguments.pack
LeanGtk.Wayland.Wire.Arguments.scan
LeanGtk.Wayland.Wire.Arguments.scan_progress
LeanGtk.Wayland.Wire.Arguments.unpack
LeanGtk.Wayland.Wire.Arguments.unpack_ok
LeanGtk.Wayland.Wire.Arguments.unpack_pack
LeanGtk.Wayland.Wire.Schema
LeanGtk.Wayland.Wire.Schema.mk
LeanGtk.Wayland.Wire.Schema.objectId
LeanGtk.Wayland.Wire.Schema.opcode
LeanGtk.Wayland.Wire.Schema.slots
LeanGtk.Wayland.Wire.Schema.types
LeanGtk.Wayland.Wire.instDecidableEqArg
LeanGtk.Wayland.Wire.instDecidableEqArg.decEq
LeanGtk.Wayland.Wire.instDecidableEqArgType
LeanGtk.Wayland.Wire.instDecidableEqArgType.decEq
LeanGtk.Wayland.Wire.instDecidableEqSchema
LeanGtk.Wayland.Wire.instDecidableEqSchema.decEq
LeanGtk.Wayland.Wire.instReprArgType
LeanGtk.Wayland.Wire.instReprArgType.repr
LeanGtk.Wayland.Wire.instReprSchema
LeanGtk.Wayland.Wire.instReprSchema.repr
```

### `LeanGtk.Backend.Wayland.Wire.Frame`

```text
LeanGtk.Wayland.Wire.Endian
LeanGtk.Wayland.Wire.Endian.big
LeanGtk.Wayland.Wire.Endian.little
LeanGtk.Wayland.Wire.Endian.read32
LeanGtk.Wayland.Wire.Endian.write32
LeanGtk.Wayland.Wire.Frame
LeanGtk.Wayland.Wire.Frame.Header
LeanGtk.Wayland.Wire.Frame.Header.Valid
LeanGtk.Wayland.Wire.Frame.Header.check
LeanGtk.Wayland.Wire.Frame.Header.check_iff
LeanGtk.Wayland.Wire.Frame.Header.control
LeanGtk.Wayland.Wire.Frame.Header.fixed
LeanGtk.Wayland.Wire.Frame.Header.mk
LeanGtk.Wayland.Wire.Frame.Header.objectId
LeanGtk.Wayland.Wire.Frame.Header.opcode
LeanGtk.Wayland.Wire.Frame.Header.size
LeanGtk.Wayland.Wire.Frame.Header.unpack
LeanGtk.Wayland.Wire.Frame.Progress
LeanGtk.Wayland.Wire.Frame.Scan
LeanGtk.Wayland.Wire.Frame.Scan.done
LeanGtk.Wayland.Wire.Frame.Scan.need
LeanGtk.Wayland.Wire.Frame.body
LeanGtk.Wayland.Wire.Frame.decode
LeanGtk.Wayland.Wire.Frame.decode_encode
LeanGtk.Wayland.Wire.Frame.decode_ok
LeanGtk.Wayland.Wire.Frame.encode
LeanGtk.Wayland.Wire.Frame.encoded
LeanGtk.Wayland.Wire.Frame.fixed_size
LeanGtk.Wayland.Wire.Frame.header
LeanGtk.Wayland.Wire.Frame.instDecidableEqHeader
LeanGtk.Wayland.Wire.Frame.instDecidableEqHeader.decEq
LeanGtk.Wayland.Wire.Frame.instDecidableEqScan
LeanGtk.Wayland.Wire.Frame.instDecidableEqScan.decEq
LeanGtk.Wayland.Wire.Frame.instReprHeader
LeanGtk.Wayland.Wire.Frame.instReprHeader.repr
LeanGtk.Wayland.Wire.Frame.mk
LeanGtk.Wayland.Wire.Frame.objectId
LeanGtk.Wayland.Wire.Frame.opcode
LeanGtk.Wayland.Wire.Frame.readHeader
LeanGtk.Wayland.Wire.Frame.read_fixed
LeanGtk.Wayland.Wire.Frame.scan
LeanGtk.Wayland.Wire.Frame.scan_encode
LeanGtk.Wayland.Wire.Frame.scan_progress
LeanGtk.Wayland.Wire.instDecidableEqEndian
LeanGtk.Wayland.Wire.instDecidableEqFrame
LeanGtk.Wayland.Wire.instDecidableEqFrame.decEq
LeanGtk.Wayland.Wire.instReprEndian
LeanGtk.Wayland.Wire.instReprEndian.repr
```

### `LeanGtk.Backend.Wayland.XkbKeymap`

```text
LeanGtk.Wayland.XkbKeymap
LeanGtk.Wayland.XkbKeymap.State
LeanGtk.Wayland.XkbKeymap.State.depressed
LeanGtk.Wayland.XkbKeymap.State.group
LeanGtk.Wayland.XkbKeymap.State.latched
LeanGtk.Wayland.XkbKeymap.State.locked
LeanGtk.Wayland.XkbKeymap.State.mk
LeanGtk.Wayland.XkbKeymap.decode
LeanGtk.Wayland.XkbKeymap.events
LeanGtk.Wayland.XkbKeymap.instReprState
LeanGtk.Wayland.XkbKeymap.instReprState.repr
LeanGtk.Wayland.XkbKeymap.translate
```

### `LeanGtk.Backend.X11.Atoms`

```text
LeanGtk.X11.Atoms.Cache
LeanGtk.X11.Atoms.Cache.bytesBound
LeanGtk.X11.Atoms.Cache.delivered
LeanGtk.X11.Atoms.Cache.entries
LeanGtk.X11.Atoms.Cache.entryBound
LeanGtk.X11.Atoms.Cache.issued
LeanGtk.X11.Atoms.Cache.lookup
LeanGtk.X11.Atoms.Cache.mk
LeanGtk.X11.Atoms.Cache.name?
LeanGtk.X11.Atoms.Cache.pending
LeanGtk.X11.Atoms.Cache.queryBound
LeanGtk.X11.Atoms.Query
LeanGtk.X11.Atoms.Query.intern
LeanGtk.X11.Atoms.Query.name
LeanGtk.X11.Atoms.nameBytes
```

### `LeanGtk.Backend.X11.Backend`

```text
LeanGtk.X11.Backend.Config
LeanGtk.X11.Backend.Config.applicationName
LeanGtk.X11.Backend.Config.background
LeanGtk.X11.Backend.Config.controlMotion
LeanGtk.X11.Backend.Config.env
LeanGtk.X11.Backend.Config.fonts
LeanGtk.X11.Backend.Config.host
LeanGtk.X11.Backend.Config.mk
LeanGtk.X11.Backend.Config.quantum
LeanGtk.X11.Backend.Config.startup
LeanGtk.X11.Backend.State
LeanGtk.X11.Backend.State.buffered
LeanGtk.X11.Backend.State.cfg
LeanGtk.X11.Backend.State.epoch
LeanGtk.X11.Backend.State.mk
LeanGtk.X11.Backend.State.now
LeanGtk.X11.Backend.State.runtime
LeanGtk.X11.Backend.State.session
LeanGtk.X11.Backend.instDecidableEqWork
LeanGtk.X11.Backend.interface
LeanGtk.X11.Backend.start
LeanGtk.X11.Backend.step
```

### `LeanGtk.Backend.X11.Client`

```text
LeanGtk.X11.Client.Big
LeanGtk.X11.Client.Big.enable
LeanGtk.X11.Client.Big.maxWords
LeanGtk.X11.Client.Big.mk
LeanGtk.X11.Client.Big.opcode
LeanGtk.X11.Client.Big.query
LeanGtk.X11.Client.Lookup
LeanGtk.X11.Client.Lookup.blocked
LeanGtk.X11.Client.Lookup.cached
LeanGtk.X11.Client.Lookup.sent
LeanGtk.X11.Client.Message
LeanGtk.X11.Client.Message.ignored
LeanGtk.X11.Client.Message.mapping
LeanGtk.X11.Client.Message.monitor
LeanGtk.X11.Client.Message.response
LeanGtk.X11.Client.Message.window
LeanGtk.X11.Client.Monitors
LeanGtk.X11.Client.Monitors.extension?
LeanGtk.X11.Client.Monitors.mk
LeanGtk.X11.Client.Monitors.query
LeanGtk.X11.Client.Monitors.selected
LeanGtk.X11.Client.Monitors.version
LeanGtk.X11.Client.Progress
LeanGtk.X11.Client.Progress.need
LeanGtk.X11.Client.Progress.ready
LeanGtk.X11.Client.Read
LeanGtk.X11.Client.SelectionWrite
LeanGtk.X11.Client.SelectionWrite.mk
LeanGtk.X11.Client.SelectionWrite.sent
LeanGtk.X11.Client.SelectionWrite.state
LeanGtk.X11.Client.State
LeanGtk.X11.Client.State.answerSelection
LeanGtk.X11.Client.State.answerSelection_ids
LeanGtk.X11.Client.State.atoms
LeanGtk.X11.Client.State.big
LeanGtk.X11.Client.State.cancelSelection
LeanGtk.X11.Client.State.cancelXdnd
LeanGtk.X11.Client.State.caps
LeanGtk.X11.Client.State.choice
LeanGtk.X11.Client.State.close
LeanGtk.X11.Client.State.closed
LeanGtk.X11.Client.State.driveXdnd
LeanGtk.X11.Client.State.driveXdnd_completed
LeanGtk.X11.Client.State.driveXdnd_ids
LeanGtk.X11.Client.State.ids
LeanGtk.X11.Client.State.info
LeanGtk.X11.Client.State.intern
LeanGtk.X11.Client.State.issue
LeanGtk.X11.Client.State.issueSelection
LeanGtk.X11.Client.State.issueSelection_ok
LeanGtk.X11.Client.State.issueXdnd
LeanGtk.X11.Client.State.issueXdnd_ok
LeanGtk.X11.Client.State.issue_ok
LeanGtk.X11.Client.State.mk
LeanGtk.X11.Client.State.monitors
LeanGtk.X11.Client.State.peers
LeanGtk.X11.Client.State.pollSettings
LeanGtk.X11.Client.State.receive
LeanGtk.X11.Client.State.receiveSettings
LeanGtk.X11.Client.State.receive_ok
LeanGtk.X11.Client.State.route
LeanGtk.X11.Client.State.route_window
LeanGtk.X11.Client.State.seq
LeanGtk.X11.Client.State.settings
LeanGtk.X11.Client.State.xdnd
LeanGtk.X11.Client.Write
LeanGtk.X11.Client.Write.bytes
LeanGtk.X11.Client.Write.created
LeanGtk.X11.Client.Write.mk
LeanGtk.X11.Client.Write.out
LeanGtk.X11.Client.Write.retry
LeanGtk.X11.Client.Write.state
LeanGtk.X11.Client.XdndWrite
LeanGtk.X11.Client.XdndWrite.mk
LeanGtk.X11.Client.XdndWrite.sent
LeanGtk.X11.Client.XdndWrite.state
LeanGtk.X11.Client.append
LeanGtk.X11.Client.connect
LeanGtk.X11.Client.queryBig
LeanGtk.X11.Client.setupNeed
LeanGtk.X11.Client.start
LeanGtk.X11.Client.windowId
```

### `LeanGtk.Backend.X11.Cursor`

```text
LeanGtk.X11.Cursor.Colors
LeanGtk.X11.Cursor.Colors.backBlue
LeanGtk.X11.Cursor.Colors.backGreen
LeanGtk.X11.Cursor.Colors.backRed
LeanGtk.X11.Cursor.Colors.blue
LeanGtk.X11.Cursor.Colors.green
LeanGtk.X11.Cursor.Colors.mk
LeanGtk.X11.Cursor.Colors.red
LeanGtk.X11.Cursor.Shape
LeanGtk.X11.Cursor.Shape.arrow
LeanGtk.X11.Cursor.Shape.crosshair
LeanGtk.X11.Cursor.Shape.glyph
LeanGtk.X11.Cursor.Shape.help
LeanGtk.X11.Cursor.Shape.horizontal
LeanGtk.X11.Cursor.Shape.in_range
LeanGtk.X11.Cursor.Shape.move
LeanGtk.X11.Cursor.Shape.northEast
LeanGtk.X11.Cursor.Shape.northWest
LeanGtk.X11.Cursor.Shape.pointer
LeanGtk.X11.Cursor.Shape.southEast
LeanGtk.X11.Cursor.Shape.southWest
LeanGtk.X11.Cursor.Shape.text
LeanGtk.X11.Cursor.Shape.vertical
LeanGtk.X11.Cursor.Shape.wait
LeanGtk.X11.Cursor.closeFont
LeanGtk.X11.Cursor.create
LeanGtk.X11.Cursor.free
LeanGtk.X11.Cursor.instDecidableEqColors
LeanGtk.X11.Cursor.instDecidableEqColors.decEq
LeanGtk.X11.Cursor.instDecidableEqShape
LeanGtk.X11.Cursor.instReprColors
LeanGtk.X11.Cursor.instReprColors.repr
LeanGtk.X11.Cursor.instReprShape
LeanGtk.X11.Cursor.instReprShape.repr
LeanGtk.X11.Cursor.install
LeanGtk.X11.Cursor.openFont
LeanGtk.X11.Cursor.recolor
```

### `LeanGtk.Backend.X11.Host`

```text
LeanGtk.Driver.XHost.Channel
LeanGtk.Driver.XHost.Channel.desktop
LeanGtk.Driver.XHost.Channel.display
LeanGtk.Driver.XHost.Channel.ibus
LeanGtk.Driver.XHost.Ops
LeanGtk.Driver.XHost.Ops.attempt
LeanGtk.Driver.XHost.Ops.checked
LeanGtk.Driver.XHost.Ops.checkedWrite
LeanGtk.Driver.XHost.Ops.clock
LeanGtk.Driver.XHost.Ops.close
LeanGtk.Driver.XHost.Ops.credentials
LeanGtk.Driver.XHost.Ops.defaultDisplay
LeanGtk.Driver.XHost.Ops.display
LeanGtk.Driver.XHost.Ops.drive
LeanGtk.Driver.XHost.Ops.entropy
LeanGtk.Driver.XHost.Ops.get
LeanGtk.Driver.XHost.Ops.jobs
LeanGtk.Driver.XHost.Ops.mk
LeanGtk.Driver.XHost.Ops.pair
LeanGtk.Driver.XHost.Ops.peer
LeanGtk.Driver.XHost.Ops.poll
LeanGtk.Driver.XHost.Ops.read
LeanGtk.Driver.XHost.Ops.save
LeanGtk.Driver.XHost.Ops.startupFonts
LeanGtk.Driver.XHost.Ops.write
LeanGtk.Driver.XHost.Registry
LeanGtk.Driver.XHost.connect
LeanGtk.Driver.XHost.run
```

### `LeanGtk.Backend.X11.Icon`

```text
LeanGtk.X11.Icon.atomNames
LeanGtk.X11.Icon.encode
LeanGtk.X11.Icon.payloadWords
LeanGtk.X11.Icon.properties
LeanGtk.X11.Icon.title
```

### `LeanGtk.Backend.X11.Ids`

```text
LeanGtk.X11.Ids.Entry
LeanGtk.X11.Ids.Entry.ancestors
LeanGtk.X11.Ids.Entry.handle
LeanGtk.X11.Ids.Entry.id
LeanGtk.X11.Ids.Entry.mk
LeanGtk.X11.Ids.Entry.retired
LeanGtk.X11.Ids.Grant
LeanGtk.X11.Ids.Grant.accepts
LeanGtk.X11.Ids.Grant.base
LeanGtk.X11.Ids.Grant.mask
LeanGtk.X11.Ids.Grant.mk
LeanGtk.X11.Ids.Handle
LeanGtk.X11.Ids.Handle.birth
LeanGtk.X11.Ids.Handle.id
LeanGtk.X11.Ids.Handle.kind
LeanGtk.X11.Ids.Handle.mk
LeanGtk.X11.Ids.Kind
LeanGtk.X11.Ids.Kind.colormap
LeanGtk.X11.Ids.Kind.cursor
LeanGtk.X11.Ids.Kind.font
LeanGtk.X11.Ids.Kind.gc
LeanGtk.X11.Ids.Kind.pixmap
LeanGtk.X11.Ids.Kind.window
LeanGtk.X11.Ids.State
LeanGtk.X11.Ids.State.Dead
LeanGtk.X11.Ids.State.Follows
LeanGtk.X11.Ids.State.Follows.ack
LeanGtk.X11.Ids.State.Follows.dead
LeanGtk.X11.Ids.State.Follows.grant
LeanGtk.X11.Ids.State.Follows.held
LeanGtk.X11.Ids.State.Follows.last
LeanGtk.X11.Ids.State.Follows.mk
LeanGtk.X11.Ids.State.Follows.trans
LeanGtk.X11.Ids.State.Held
LeanGtk.X11.Ids.State.Live
LeanGtk.X11.Ids.State.Trace
LeanGtk.X11.Ids.State.Trace.acknowledge
LeanGtk.X11.Ids.State.Trace.create
LeanGtk.X11.Ids.State.Trace.destroy
LeanGtk.X11.Ids.State.Trace.follows
LeanGtk.X11.Ids.State.Trace.start
LeanGtk.X11.Ids.State.Trace.use
LeanGtk.X11.Ids.State.ack_ok
LeanGtk.X11.Ids.State.acknowledge
LeanGtk.X11.Ids.State.acknowledged
LeanGtk.X11.Ids.State.bounded
LeanGtk.X11.Ids.State.create
LeanGtk.X11.Ids.State.create_ok
LeanGtk.X11.Ids.State.cursor
LeanGtk.X11.Ids.State.destroy
LeanGtk.X11.Ids.State.destroy_ok
LeanGtk.X11.Ids.State.distinct
LeanGtk.X11.Ids.State.grant
LeanGtk.X11.Ids.State.granted
LeanGtk.X11.Ids.State.held_fresh
LeanGtk.X11.Ids.State.last
LeanGtk.X11.Ids.State.live
LeanGtk.X11.Ids.State.live_iff
LeanGtk.X11.Ids.State.mk
LeanGtk.X11.Ids.State.no_use
LeanGtk.X11.Ids.State.past
LeanGtk.X11.Ids.State.rows
LeanGtk.X11.Ids.State.use
LeanGtk.X11.Ids.State.use_ok
LeanGtk.X11.Ids.State.window?
LeanGtk.X11.Ids.State.window_ok
LeanGtk.X11.Ids.grant
LeanGtk.X11.Ids.init
LeanGtk.X11.Ids.instDecidableEqEntry
LeanGtk.X11.Ids.instDecidableEqEntry.decEq
LeanGtk.X11.Ids.instDecidableEqGrant
LeanGtk.X11.Ids.instDecidableEqGrant.decEq
LeanGtk.X11.Ids.instDecidableEqHandle
LeanGtk.X11.Ids.instDecidableEqHandle.decEq
LeanGtk.X11.Ids.instDecidableEqKind
LeanGtk.X11.Ids.instReprEntry
LeanGtk.X11.Ids.instReprEntry.repr
LeanGtk.X11.Ids.instReprGrant
LeanGtk.X11.Ids.instReprGrant.repr
LeanGtk.X11.Ids.instReprHandle
LeanGtk.X11.Ids.instReprHandle.repr
LeanGtk.X11.Ids.instReprKind
LeanGtk.X11.Ids.instReprKind.repr
```

### `LeanGtk.Backend.X11.InputMethod`

```text
LeanGtk.X11.InputMethod.Input
LeanGtk.X11.InputMethod.Input.eof
LeanGtk.X11.InputMethod.Input.failed
LeanGtk.X11.InputMethod.Input.pump
LeanGtk.X11.InputMethod.Input.read
LeanGtk.X11.InputMethod.Input.written
LeanGtk.X11.InputMethod.Key
LeanGtk.X11.InputMethod.Key.native
LeanGtk.X11.InputMethod.Key.owner
LeanGtk.X11.InputMethod.Key.wire
LeanGtk.X11.InputMethod.State
LeanGtk.X11.InputMethod.State.blocked
LeanGtk.X11.InputMethod.State.delivering
LeanGtk.X11.InputMethod.State.diagnostic
LeanGtk.X11.InputMethod.State.drain
LeanGtk.X11.InputMethod.State.filter
LeanGtk.X11.InputMethod.State.immediate
LeanGtk.X11.InputMethod.State.observe
LeanGtk.X11.InputMethod.State.readLimit
LeanGtk.X11.InputMethod.State.retired
LeanGtk.X11.InputMethod.State.step
LeanGtk.X11.InputMethod.State.sync
LeanGtk.X11.InputMethod.State.waiting
LeanGtk.X11.InputMethod.State.wakeAt
LeanGtk.X11.InputMethod.State.write?
LeanGtk.X11.InputMethod.Verdict
LeanGtk.X11.InputMethod.Verdict.bypass
LeanGtk.X11.InputMethod.Verdict.held
LeanGtk.X11.InputMethod.Verdict.retry
LeanGtk.X11.InputMethod.capture
LeanGtk.X11.InputMethod.instDecidableEqVerdict
LeanGtk.X11.InputMethod.instReprVerdict
LeanGtk.X11.InputMethod.instReprVerdict.repr
LeanGtk.X11.InputMethod.start
LeanGtk.X11.InputMethod.translate
LeanGtk.X11.InputMethod.translate_local
```

### `LeanGtk.Backend.X11.Keymap`

```text
LeanGtk.X11.Keymap
LeanGtk.X11.Keymap.create
LeanGtk.X11.Keymap.modifiers
LeanGtk.X11.Keymap.ofReplies
LeanGtk.X11.Keymap.select
LeanGtk.X11.Keymap.text?
LeanGtk.X11.Keymap.translate
LeanGtk.X11.Keysym.logical
```

### `LeanGtk.Backend.X11.Keysym`

```text
LeanGtk.X11.Keysym.toLower
LeanGtk.X11.Keysym.toUpper
LeanGtk.X11.Keysym.unicode?
```

### `LeanGtk.Backend.X11.Loop`

```text
LeanGtk.Driver.Bus
LeanGtk.Driver.Bus.Model
LeanGtk.Driver.Bus.config
LeanGtk.Driver.Bus.mk
LeanGtk.Driver.Config
LeanGtk.Driver.Config.applicationName
LeanGtk.Driver.Config.authority
LeanGtk.Driver.Config.background
LeanGtk.Driver.Config.display
LeanGtk.Driver.Config.fontDirectory
LeanGtk.Driver.Config.interval
LeanGtk.Driver.Config.mk
LeanGtk.Driver.Config.scale
LeanGtk.Driver.Config.size
LeanGtk.Driver.Config.stopAfter
LeanGtk.Driver.Loop.Grant
LeanGtk.Driver.Loop.Grant.Model
LeanGtk.Driver.Loop.Grant.config
LeanGtk.Driver.Loop.Grant.hooks
LeanGtk.Driver.Loop.Grant.mk
LeanGtk.Driver.Loop.Hooks
LeanGtk.Driver.Loop.Hooks.canStart
LeanGtk.Driver.Loop.Hooks.capture
LeanGtk.Driver.Loop.Hooks.mk
LeanGtk.Driver.Loop.Hooks.needsCheck
LeanGtk.Driver.Loop.Hooks.needsToken
LeanGtk.Driver.Loop.Hooks.permit
LeanGtk.Driver.Loop.Hooks.protectedWrite
LeanGtk.Driver.Loop.Hooks.rejected
LeanGtk.Driver.Loop.Plan
LeanGtk.Driver.Loop.Plan.bus
LeanGtk.Driver.Loop.Plan.busWriting
LeanGtk.Driver.Loop.Plan.mk
LeanGtk.Driver.Loop.Plan.readLimit
LeanGtk.Driver.Loop.Plan.retryWrite
LeanGtk.Driver.Loop.Plan.timeoutMs
LeanGtk.Driver.Loop.Plan.writing
LeanGtk.Driver.Loop.Service
LeanGtk.Driver.Loop.Service.cost
LeanGtk.Driver.Loop.Service.deadline
LeanGtk.Driver.Loop.Service.dirty
LeanGtk.Driver.Loop.Service.disconnect
LeanGtk.Driver.Loop.Service.excess
LeanGtk.Driver.Loop.Service.hooks
LeanGtk.Driver.Loop.Service.mk
LeanGtk.Driver.Loop.Service.pendingUntil
LeanGtk.Driver.Loop.Service.preferRead
LeanGtk.Driver.Loop.Service.preferWrite
LeanGtk.Driver.Loop.Service.pump
LeanGtk.Driver.Loop.Service.queue
LeanGtk.Driver.Loop.Snapshot
LeanGtk.Driver.Loop.State
LeanGtk.Driver.Loop.State.buf
LeanGtk.Driver.Loop.State.checkJobs
LeanGtk.Driver.Loop.State.failed
LeanGtk.Driver.Loop.State.grabUntil
LeanGtk.Driver.Loop.State.inputOpen
LeanGtk.Driver.Loop.State.inputReady
LeanGtk.Driver.Loop.State.lost
LeanGtk.Driver.Loop.State.mk
LeanGtk.Driver.Loop.State.next
LeanGtk.Driver.Loop.State.notices
LeanGtk.Driver.Loop.State.off
LeanGtk.Driver.Loop.State.permit
LeanGtk.Driver.Loop.State.plan
LeanGtk.Driver.Loop.State.preferBus
LeanGtk.Driver.Loop.State.preferDisplay
LeanGtk.Driver.Loop.State.preferInput
LeanGtk.Driver.Loop.State.preferInputWrite
LeanGtk.Driver.Loop.State.replies
LeanGtk.Driver.Loop.State.sent
LeanGtk.Driver.Loop.State.service
LeanGtk.Driver.Loop.State.serviceStep
LeanGtk.Driver.Loop.State.staged
LeanGtk.Driver.Loop.State.stallAt
LeanGtk.Driver.Loop.State.stats
LeanGtk.Driver.Loop.State.stop
LeanGtk.Driver.Loop.State.work
LeanGtk.Driver.Loop.Update
LeanGtk.Driver.Loop.Update.entropy
LeanGtk.Driver.Loop.Update.mk
LeanGtk.Driver.Loop.Update.needsToken
LeanGtk.Driver.Loop.Update.now
LeanGtk.Driver.Loop.Update.source
LeanGtk.Driver.Loop.Update.windows
LeanGtk.Driver.Loop.Work
LeanGtk.Driver.Loop.Work.idle
LeanGtk.Driver.Loop.Work.read
LeanGtk.Driver.Loop.Work.step
LeanGtk.Driver.Loop.Work.write
LeanGtk.Driver.Loop.snapshots
LeanGtk.Driver.Loop.start
LeanGtk.Driver.Notice
LeanGtk.Driver.Notice.appearance
LeanGtk.Driver.Notice.assist
LeanGtk.Driver.Notice.message
LeanGtk.Driver.Notice.settings
LeanGtk.Driver.Stats
LeanGtk.Driver.Stats.busError
LeanGtk.Driver.Stats.code
LeanGtk.Driver.Stats.elapsed
LeanGtk.Driver.Stats.first
LeanGtk.Driver.Stats.frames
LeanGtk.Driver.Stats.last
LeanGtk.Driver.Stats.mk
LeanGtk.Driver.instReprStats
LeanGtk.Driver.instReprStats.repr
LeanGtk.Driver.settings
```

### `LeanGtk.Backend.X11.Multi`

```text
LeanGtk.X11.Multi.Input
LeanGtk.X11.Multi.Input.acknowledge
LeanGtk.X11.Multi.Input.appearance
LeanGtk.X11.Multi.Input.assist
LeanGtk.X11.Multi.Input.clock
LeanGtk.X11.Multi.Input.disconnected
LeanGtk.X11.Multi.Input.display
LeanGtk.X11.Multi.Input.effectDone
LeanGtk.X11.Multi.Input.inputMethod
LeanGtk.X11.Multi.Input.pump
LeanGtk.X11.Multi.Input.quit
LeanGtk.X11.Multi.Input.reopen
LeanGtk.X11.Multi.Input.service
LeanGtk.X11.Multi.Input.settings
LeanGtk.X11.Multi.Input.taskDone
LeanGtk.X11.Multi.Output
LeanGtk.X11.Multi.Output.display
LeanGtk.X11.Multi.Output.exit
LeanGtk.X11.Multi.Output.mk
LeanGtk.X11.Multi.Output.more
LeanGtk.X11.Multi.Output.outputs
LeanGtk.X11.Multi.Output.readLimit
LeanGtk.X11.Multi.Output.uploaded
LeanGtk.X11.Multi.Output.uploadedOwners
LeanGtk.X11.Multi.Output.wakeAt
LeanGtk.X11.Multi.State
LeanGtk.X11.Multi.State.buffered
LeanGtk.X11.Multi.State.cfg
LeanGtk.X11.Multi.State.closing
LeanGtk.X11.Multi.State.critical
LeanGtk.X11.Multi.State.epoch
LeanGtk.X11.Multi.State.inputError
LeanGtk.X11.Multi.State.inputReadLimit
LeanGtk.X11.Multi.State.inputRetired
LeanGtk.X11.Multi.State.inputWaiting
LeanGtk.X11.Multi.State.inputWrite?
LeanGtk.X11.Multi.State.mk
LeanGtk.X11.Multi.State.now
LeanGtk.X11.Multi.State.runtime
LeanGtk.X11.Multi.State.session
LeanGtk.X11.Multi.instDecidableEqWork
LeanGtk.X11.Multi.start
LeanGtk.X11.Multi.startWithInputMethod
LeanGtk.X11.Multi.step
```

### `LeanGtk.Backend.X11.Portal`

```text
LeanGtk.Driver.Loop.portals
```

### `LeanGtk.Backend.X11.Present`

```text
LeanGtk.X11.Present.Chunk
LeanGtk.X11.Present.Chunk.Placed
LeanGtk.X11.Present.Chunk.count
LeanGtk.X11.Present.Chunk.height
LeanGtk.X11.Present.Chunk.mk
LeanGtk.X11.Present.Chunk.packet
LeanGtk.X11.Present.Chunk.pixels
LeanGtk.X11.Present.Chunk.request
LeanGtk.X11.Present.Chunk.width
LeanGtk.X11.Present.Chunk.x
LeanGtk.X11.Present.Chunk.y
LeanGtk.X11.Present.Compatible
LeanGtk.X11.Present.Covers
LeanGtk.X11.Present.Covers.collect_eq
LeanGtk.X11.Present.Covers.decode
LeanGtk.X11.Present.Covers.empty
LeanGtk.X11.Present.Covers.push
LeanGtk.X11.Present.Target
LeanGtk.X11.Present.Target.caps
LeanGtk.X11.Present.Target.depth
LeanGtk.X11.Present.Target.drawable
LeanGtk.X11.Present.Target.format
LeanGtk.X11.Present.Target.gc
LeanGtk.X11.Present.Target.mk
LeanGtk.X11.Present.Target.ofChoice
LeanGtk.X11.Present.area
LeanGtk.X11.Present.capacity
LeanGtk.X11.Present.collect
LeanGtk.X11.Present.damage
LeanGtk.X11.Present.encode
LeanGtk.X11.Present.encode_covers
```

### `LeanGtk.Backend.X11.RandR`

```text
LeanGtk.X11.RandR.Change
LeanGtk.X11.RandR.Change.crtc
LeanGtk.X11.RandR.Change.output
LeanGtk.X11.RandR.Change.resource
LeanGtk.X11.RandR.Change.screen
LeanGtk.X11.RandR.Extension
LeanGtk.X11.RandR.Extension.firstEvent
LeanGtk.X11.RandR.Extension.mk
LeanGtk.X11.RandR.Extension.opcode
LeanGtk.X11.RandR.Extension.valid
LeanGtk.X11.RandR.Operation
LeanGtk.X11.RandR.Operation.expected
LeanGtk.X11.RandR.Operation.getMonitors
LeanGtk.X11.RandR.Operation.minor
LeanGtk.X11.RandR.Operation.queryVersion
LeanGtk.X11.RandR.Operation.selectInput
LeanGtk.X11.RandR.change?
LeanGtk.X11.RandR.changeMask
LeanGtk.X11.RandR.decode
LeanGtk.X11.RandR.discover
LeanGtk.X11.RandR.encode
LeanGtk.X11.RandR.encode_request
LeanGtk.X11.RandR.instDecidableEqChange
LeanGtk.X11.RandR.instDecidableEqExtension
LeanGtk.X11.RandR.instDecidableEqExtension.decEq
LeanGtk.X11.RandR.instDecidableEqOperation
LeanGtk.X11.RandR.instDecidableEqOperation.decEq
LeanGtk.X11.RandR.instReprChange
LeanGtk.X11.RandR.instReprChange.repr
LeanGtk.X11.RandR.instReprExtension
LeanGtk.X11.RandR.instReprExtension.repr
LeanGtk.X11.RandR.instReprOperation
LeanGtk.X11.RandR.instReprOperation.repr
LeanGtk.X11.RandR.query
LeanGtk.X11.RandR.read
LeanGtk.X11.RandR.read_progress
```

### `LeanGtk.Backend.X11.Resources`

```text
LeanGtk.X11.Resources.Action
LeanGtk.X11.Resources.Action.create
LeanGtk.X11.Resources.Action.destroy
LeanGtk.X11.Resources.Action.use
LeanGtk.X11.Resources.Applied
LeanGtk.X11.Resources.Applied.create
LeanGtk.X11.Resources.Applied.destroy
LeanGtk.X11.Resources.Applied.use
LeanGtk.X11.Resources.Authorized
LeanGtk.X11.Resources.Checked
LeanGtk.X11.Resources.Description
LeanGtk.X11.Resources.Description.action
LeanGtk.X11.Resources.Description.mk
LeanGtk.X11.Resources.Description.refs
LeanGtk.X11.Resources.Operand
LeanGtk.X11.Resources.Operand.id
LeanGtk.X11.Resources.Operand.matches
LeanGtk.X11.Resources.Operand.mk
LeanGtk.X11.Resources.Operand.role
LeanGtk.X11.Resources.Operand.server
LeanGtk.X11.Resources.Parent
LeanGtk.X11.Resources.Prepared
LeanGtk.X11.Resources.Prepared.mk
LeanGtk.X11.Resources.Prepared.op
LeanGtk.X11.Resources.Prepared.toUpdate
LeanGtk.X11.Resources.Role
LeanGtk.X11.Resources.Role.drawable
LeanGtk.X11.Resources.Role.exactKind
LeanGtk.X11.Resources.Role.visual
LeanGtk.X11.Resources.Submitted
LeanGtk.X11.Resources.Submitted.Valid
LeanGtk.X11.Resources.Submitted.mk
LeanGtk.X11.Resources.Submitted.sent
LeanGtk.X11.Resources.Submitted.toPrepared
LeanGtk.X11.Resources.Update
LeanGtk.X11.Resources.Update.created
LeanGtk.X11.Resources.Update.ids
LeanGtk.X11.Resources.Update.mk
LeanGtk.X11.Resources.encoded
LeanGtk.X11.Resources.inspect
LeanGtk.X11.Resources.instDecidableEqAction
LeanGtk.X11.Resources.instDecidableEqAction.decEq
LeanGtk.X11.Resources.instDecidableEqDescription
LeanGtk.X11.Resources.instDecidableEqDescription.decEq
LeanGtk.X11.Resources.instDecidableEqOperand
LeanGtk.X11.Resources.instDecidableEqOperand.decEq
LeanGtk.X11.Resources.instDecidableEqRole
LeanGtk.X11.Resources.instDecidableEqRole.decEq
LeanGtk.X11.Resources.instReprAction
LeanGtk.X11.Resources.instReprAction.repr
LeanGtk.X11.Resources.instReprDescription
LeanGtk.X11.Resources.instReprDescription.repr
LeanGtk.X11.Resources.instReprOperand
LeanGtk.X11.Resources.instReprOperand.repr
LeanGtk.X11.Resources.instReprRole
LeanGtk.X11.Resources.instReprRole.repr
LeanGtk.X11.Resources.issue
LeanGtk.X11.Resources.issue_ok
LeanGtk.X11.Resources.packet_ok
LeanGtk.X11.Resources.prepare
LeanGtk.X11.Resources.prepare_checked
```

### `LeanGtk.Backend.X11.Scale`

```text
LeanGtk.X11.MonitorScale.bounds
LeanGtk.X11.MonitorScale.choose
LeanGtk.X11.MonitorScale.overlap
LeanGtk.X11.MonitorScale.physical?
LeanGtk.X11.MonitorScale.resolve
LeanGtk.X11.MonitorScale.resolve_empty
LeanGtk.X11.MonitorScale.resolve_explicit
```

### `LeanGtk.Backend.X11.Selection`

```text
LeanGtk.X11.Selection.Atoms
LeanGtk.X11.Selection.Atoms.clipboard
LeanGtk.X11.Selection.Atoms.incr
LeanGtk.X11.Selection.Atoms.mk
LeanGtk.X11.Selection.Atoms.selection
LeanGtk.X11.Selection.Atoms.target
LeanGtk.X11.Selection.Atoms.targets
LeanGtk.X11.Selection.Atoms.utf8
LeanGtk.X11.Selection.Board
LeanGtk.X11.Selection.Board.clipboard
LeanGtk.X11.Selection.Board.mk
LeanGtk.X11.Selection.Board.offer
LeanGtk.X11.Selection.Board.primary
LeanGtk.X11.Selection.Board.set
LeanGtk.X11.Selection.Change
LeanGtk.X11.Selection.Change.chunk
LeanGtk.X11.Selection.Change.notify
LeanGtk.X11.Selection.Delivery
LeanGtk.X11.Selection.Delivery.targets
LeanGtk.X11.Selection.Delivery.text
LeanGtk.X11.Selection.Id
LeanGtk.X11.Selection.Id.channel
LeanGtk.X11.Selection.Id.mk
LeanGtk.X11.Selection.Id.property
LeanGtk.X11.Selection.Id.requestor
LeanGtk.X11.Selection.Id.target
LeanGtk.X11.Selection.Read
LeanGtk.X11.Selection.Read.done
LeanGtk.X11.Selection.Read.more
LeanGtk.X11.Selection.Receiver
LeanGtk.X11.Selection.Receiver.atoms
LeanGtk.X11.Selection.Receiver.bounded
LeanGtk.X11.Selection.Receiver.bytes
LeanGtk.X11.Selection.Receiver.id
LeanGtk.X11.Selection.Receiver.lower
LeanGtk.X11.Selection.Receiver.remaining
LeanGtk.X11.Selection.Receiver.start
LeanGtk.X11.Selection.Receiver.step
LeanGtk.X11.Selection.Sender
LeanGtk.X11.Selection.Sender.bounded
LeanGtk.X11.Selection.Sender.bytes
LeanGtk.X11.Selection.Sender.chunk
LeanGtk.X11.Selection.Sender.cursor
LeanGtk.X11.Selection.Sender.deleted
LeanGtk.X11.Selection.Sender.fits
LeanGtk.X11.Selection.Sender.id
LeanGtk.X11.Selection.Sender.offset
LeanGtk.X11.Selection.Sender.positive
LeanGtk.X11.Selection.Sender.progress
LeanGtk.X11.Selection.Sender.typeAtom
LeanGtk.X11.Selection.Target
LeanGtk.X11.Selection.Target.targets
LeanGtk.X11.Selection.Target.utf8
LeanGtk.X11.Selection.Write
LeanGtk.X11.Selection.Write.bounded
LeanGtk.X11.Selection.Write.bytes
LeanGtk.X11.Selection.Write.fits
LeanGtk.X11.Selection.Write.format
LeanGtk.X11.Selection.Write.mk
LeanGtk.X11.Selection.Write.pending
LeanGtk.X11.Selection.Write.reply
LeanGtk.X11.Selection.Write.typeAtom
LeanGtk.X11.Selection.atomNames
LeanGtk.X11.Selection.dataOf
LeanGtk.X11.Selection.instDecidableEqAtoms
LeanGtk.X11.Selection.instDecidableEqAtoms.decEq
LeanGtk.X11.Selection.instDecidableEqChange
LeanGtk.X11.Selection.instDecidableEqId
LeanGtk.X11.Selection.instDecidableEqId.decEq
LeanGtk.X11.Selection.instDecidableEqTarget
LeanGtk.X11.Selection.instReprAtoms
LeanGtk.X11.Selection.instReprAtoms.repr
LeanGtk.X11.Selection.instReprChange
LeanGtk.X11.Selection.instReprChange.repr
LeanGtk.X11.Selection.instReprId
LeanGtk.X11.Selection.instReprId.repr
LeanGtk.X11.Selection.instReprTarget
LeanGtk.X11.Selection.instReprTarget.repr
```

### `LeanGtk.Backend.X11.SelectionPeer`

```text
LeanGtk.X11.Client.eventSerial
LeanGtk.X11.SelectionPeer.Action
LeanGtk.X11.SelectionPeer.Action.check
LeanGtk.X11.SelectionPeer.Action.cleanup
LeanGtk.X11.SelectionPeer.Action.notify
LeanGtk.X11.SelectionPeer.Action.operation
LeanGtk.X11.SelectionPeer.Action.sharedCleanup
LeanGtk.X11.SelectionPeer.Action.unwatch
LeanGtk.X11.SelectionPeer.Action.watch
LeanGtk.X11.SelectionPeer.Action.write
LeanGtk.X11.SelectionPeer.Address
LeanGtk.X11.SelectionPeer.Address.notification
LeanGtk.X11.SelectionPeer.Address.owner
LeanGtk.X11.SelectionPeer.Address.peer
LeanGtk.X11.SelectionPeer.Address.property
LeanGtk.X11.SelectionPeer.Address.selection
LeanGtk.X11.SelectionPeer.Address.serial
LeanGtk.X11.SelectionPeer.Address.source
LeanGtk.X11.SelectionPeer.Address.target
LeanGtk.X11.SelectionPeer.Address.time
LeanGtk.X11.SelectionPeer.State
LeanGtk.X11.SelectionPeer.State.answer
LeanGtk.X11.SelectionPeer.State.cancel
LeanGtk.X11.SelectionPeer.State.count
LeanGtk.X11.SelectionPeer.State.count_le
LeanGtk.X11.SelectionPeer.State.delivered
LeanGtk.X11.SelectionPeer.State.empty
LeanGtk.X11.SelectionPeer.State.issued
LeanGtk.X11.SelectionPeer.State.observe
LeanGtk.X11.SelectionPeer.State.prune
LeanGtk.X11.SelectionPeer.State.request?
LeanGtk.X11.SelectionPeer.State.share
LeanGtk.X11.SelectionPeer.State.step?
LeanGtk.X11.SelectionPeer.State.watching?
LeanGtk.X11.SelectionPeer.Step
LeanGtk.X11.SelectionPeer.Step.action
LeanGtk.X11.SelectionPeer.Step.address
LeanGtk.X11.SelectionPeer.Step.after
LeanGtk.X11.SelectionPeer.Step.mk
LeanGtk.X11.SelectionPeer.disjoint
LeanGtk.X11.SelectionPeer.foreign
```

### `LeanGtk.Backend.X11.SelectionWire`

```text
LeanGtk.X11.SelectionWire.Command
LeanGtk.X11.SelectionWire.Command.claim
LeanGtk.X11.SelectionWire.Command.read
LeanGtk.X11.SelectionWire.Completion
LeanGtk.X11.SelectionWire.Completion.channel
LeanGtk.X11.SelectionWire.Completion.mk
LeanGtk.X11.SelectionWire.Completion.owner
LeanGtk.X11.SelectionWire.Completion.result
LeanGtk.X11.SelectionWire.Completion.tag
LeanGtk.X11.SelectionWire.State
LeanGtk.X11.SelectionWire.State.available
LeanGtk.X11.SelectionWire.State.completion
LeanGtk.X11.SelectionWire.State.deadline
LeanGtk.X11.SelectionWire.State.disconnect
LeanGtk.X11.SelectionWire.State.mk
LeanGtk.X11.SelectionWire.State.now
LeanGtk.X11.SelectionWire.State.owner?
LeanGtk.X11.SelectionWire.State.poll
LeanGtk.X11.SelectionWire.State.receive
LeanGtk.X11.SelectionWire.State.reserving
LeanGtk.X11.SelectionWire.State.revoke
LeanGtk.X11.SelectionWire.State.submit
LeanGtk.X11.SelectionWire.State.tick
LeanGtk.X11.SelectionWire.State.writable
LeanGtk.X11.SelectionWire.Submitted
LeanGtk.X11.SelectionWire.Value
LeanGtk.X11.SelectionWire.Value.owned
LeanGtk.X11.SelectionWire.Value.targets
LeanGtk.X11.SelectionWire.Value.text
LeanGtk.X11.SelectionWire.Write
LeanGtk.X11.SelectionWire.Write.checked
LeanGtk.X11.SelectionWire.Write.client
LeanGtk.X11.SelectionWire.Write.mk
LeanGtk.X11.SelectionWire.Write.sent
LeanGtk.X11.SelectionWire.Write.state
LeanGtk.X11.SelectionWire.Write.submitted
LeanGtk.X11.SelectionWire.names
```

### `LeanGtk.Backend.X11.Sequence`

```text
LeanGtk.X11.Sequence.Delivery
LeanGtk.X11.Sequence.Delivery.Valid
LeanGtk.X11.Sequence.Delivery.entry
LeanGtk.X11.Sequence.Delivery.mk
LeanGtk.X11.Sequence.Delivery.response
LeanGtk.X11.Sequence.Delivery.state
LeanGtk.X11.Sequence.Matched
LeanGtk.X11.Sequence.Operation
LeanGtk.X11.Sequence.Operation.graphics
LeanGtk.X11.Sequence.Operation.pending
LeanGtk.X11.Sequence.Operation.randr
LeanGtk.X11.Sequence.Operation.window
LeanGtk.X11.Sequence.Pending
LeanGtk.X11.Sequence.Pending.minor
LeanGtk.X11.Sequence.Pending.mk
LeanGtk.X11.Sequence.Pending.opcode
LeanGtk.X11.Sequence.Pending.reply
LeanGtk.X11.Sequence.Pending.sync
LeanGtk.X11.Sequence.Pending.tag
LeanGtk.X11.Sequence.Response
LeanGtk.X11.Sequence.Response.error
LeanGtk.X11.Sequence.Response.reply
LeanGtk.X11.Sequence.Response.sequence
LeanGtk.X11.Sequence.Sent
LeanGtk.X11.Sequence.Sent.bytes
LeanGtk.X11.Sequence.Sent.entry
LeanGtk.X11.Sequence.Sent.mk
LeanGtk.X11.Sequence.Sent.serial
LeanGtk.X11.Sequence.Sent.state
LeanGtk.X11.Sequence.State
LeanGtk.X11.Sequence.State.acknowledged
LeanGtk.X11.Sequence.State.back
LeanGtk.X11.Sequence.State.bound
LeanGtk.X11.Sequence.State.count
LeanGtk.X11.Sequence.State.front
LeanGtk.X11.Sequence.State.issue
LeanGtk.X11.Sequence.State.issue_ok
LeanGtk.X11.Sequence.State.locked
LeanGtk.X11.Sequence.State.mk
LeanGtk.X11.Sequence.State.next
LeanGtk.X11.Sequence.State.pending
LeanGtk.X11.Sequence.State.read
LeanGtk.X11.Sequence.State.read_ok
LeanGtk.X11.Sequence.State.size
LeanGtk.X11.Sequence.barrier
LeanGtk.X11.Sequence.capacity
LeanGtk.X11.Sequence.instDecidableEqPending
LeanGtk.X11.Sequence.instDecidableEqPending.decEq
LeanGtk.X11.Sequence.instDecidableNeedsBarrier
LeanGtk.X11.Sequence.instReprPending
LeanGtk.X11.Sequence.instReprPending.repr
LeanGtk.X11.Sequence.needsBarrier
```

### `LeanGtk.Backend.X11.Session`

```text
LeanGtk.X11.Session.Progress
LeanGtk.X11.Session.Progress.need
LeanGtk.X11.Session.Progress.ready
LeanGtk.X11.Session.State
LeanGtk.X11.Session.State.client
LeanGtk.X11.Session.State.close
LeanGtk.X11.Session.State.closing
LeanGtk.X11.Session.State.colormap
LeanGtk.X11.Session.State.config
LeanGtk.X11.Session.State.enqueue
LeanGtk.X11.Session.State.gc
LeanGtk.X11.Session.State.logicalSize
LeanGtk.X11.Session.State.mapped
LeanGtk.X11.Session.State.mk
LeanGtk.X11.Session.State.pending
LeanGtk.X11.Session.State.poll
LeanGtk.X11.Session.State.present
LeanGtk.X11.Session.State.raster
LeanGtk.X11.Session.State.ready
LeanGtk.X11.Session.State.receive
LeanGtk.X11.Session.State.scale
LeanGtk.X11.Session.State.setTitle
LeanGtk.X11.Session.State.target?
LeanGtk.X11.Session.State.translation
LeanGtk.X11.Session.State.window?
LeanGtk.X11.Session.State.writable
LeanGtk.X11.Session.Write
LeanGtk.X11.Session.Write.bytes
LeanGtk.X11.Session.Write.created
LeanGtk.X11.Session.Write.mk
LeanGtk.X11.Session.Write.retry
LeanGtk.X11.Session.Write.serial
LeanGtk.X11.Session.Write.state
LeanGtk.X11.Session.frameRequests
LeanGtk.X11.Session.start
LeanGtk.X11.Startup.Progress
LeanGtk.X11.Startup.Progress.need
LeanGtk.X11.Startup.Progress.ready
LeanGtk.X11.Startup.connect
```

### `LeanGtk.Backend.X11.SettingsWatch`

```text
LeanGtk.X11.SettingsWatch.State
LeanGtk.X11.SettingsWatch.State.coordinate
LeanGtk.X11.SettingsWatch.State.critical
LeanGtk.X11.SettingsWatch.State.delivered
LeanGtk.X11.SettingsWatch.State.grabbed
LeanGtk.X11.SettingsWatch.State.matchesDelivery
LeanGtk.X11.SettingsWatch.State.observe
LeanGtk.X11.SettingsWatch.State.otherMask
LeanGtk.X11.SettingsWatch.State.owner
LeanGtk.X11.SettingsWatch.State.poll
LeanGtk.X11.SettingsWatch.State.preferences
LeanGtk.X11.SettingsWatch.State.recoverable
LeanGtk.X11.SettingsWatch.State.serial
LeanGtk.X11.SettingsWatch.State.shared
LeanGtk.X11.SettingsWatch.State.shutdown
LeanGtk.X11.SettingsWatch.State.writable
LeanGtk.X11.SettingsWatch.Write
LeanGtk.X11.SettingsWatch.Write.bytes
LeanGtk.X11.SettingsWatch.Write.mk
LeanGtk.X11.SettingsWatch.Write.seq
LeanGtk.X11.SettingsWatch.Write.state
LeanGtk.X11.SettingsWatch.names
LeanGtk.X11.SettingsWatch.start
LeanGtk.X11.SettingsWatch.wordLimit
```

### `LeanGtk.Backend.X11.Startup`

```text
LeanGtk.X11.Startup.Config
LeanGtk.X11.Startup.Config.icons
LeanGtk.X11.Startup.Config.mk
LeanGtk.X11.Startup.Config.scale
LeanGtk.X11.Startup.Config.screen
LeanGtk.X11.Startup.Config.size
LeanGtk.X11.Startup.Config.title
LeanGtk.X11.Startup.Config.wm
LeanGtk.X11.Startup.Config.xsettings
LeanGtk.X11.Startup.atomNames
LeanGtk.X11.Startup.authority
LeanGtk.X11.Startup.begin
LeanGtk.X11.Startup.copyGC
LeanGtk.X11.Startup.display
LeanGtk.X11.Startup.properties
LeanGtk.X11.Startup.target
LeanGtk.X11.Startup.window
```

### `LeanGtk.Backend.X11.Translate`

```text
LeanGtk.X11.Translate.Batch
LeanGtk.X11.Translate.Batch.events
LeanGtk.X11.Translate.Batch.mk
LeanGtk.X11.Translate.Batch.refresh
LeanGtk.X11.Translate.Batch.state
LeanGtk.X11.Translate.Batch.symbol
LeanGtk.X11.Translate.State
LeanGtk.X11.Translate.State.compose
LeanGtk.X11.Translate.State.endMapping
LeanGtk.X11.Translate.State.held
LeanGtk.X11.Translate.State.install
LeanGtk.X11.Translate.State.keymap
LeanGtk.X11.Translate.State.mk
LeanGtk.X11.Translate.State.released
LeanGtk.X11.Translate.State.revision
LeanGtk.X11.Translate.State.scale
LeanGtk.X11.Translate.State.window
LeanGtk.X11.Translate.composeKey
LeanGtk.X11.Translate.composeKey_commit
LeanGtk.X11.Translate.requests
LeanGtk.X11.Translate.sent_mapping
LeanGtk.X11.Translate.sent_window
LeanGtk.X11.Translate.step
LeanGtk.X11.Translate.step_safe
LeanGtk.X11.Translate.textOK
LeanGtk.X11.Translate.unknown
```

### `LeanGtk.Backend.X11.Windows`

```text
LeanGtk.X11.MultiSession.Batch
LeanGtk.X11.MultiSession.Batch.events
LeanGtk.X11.MultiSession.Batch.key
LeanGtk.X11.MultiSession.Batch.mk
LeanGtk.X11.MultiSession.Batch.owner
LeanGtk.X11.MultiSession.Batched
LeanGtk.X11.MultiSession.Batched.need
LeanGtk.X11.MultiSession.Batched.ready
LeanGtk.X11.MultiSession.Events
LeanGtk.X11.MultiSession.Progress
LeanGtk.X11.MultiSession.Progress.need
LeanGtk.X11.MultiSession.Progress.ready
LeanGtk.X11.MultiSession.SelectionWrite
LeanGtk.X11.MultiSession.SelectionWrite.checked
LeanGtk.X11.MultiSession.SelectionWrite.mk
LeanGtk.X11.MultiSession.SelectionWrite.sent
LeanGtk.X11.MultiSession.SelectionWrite.state
LeanGtk.X11.MultiSession.SelectionWrite.submitted
LeanGtk.X11.MultiSession.SetupProgress
LeanGtk.X11.MultiSession.SetupProgress.need
LeanGtk.X11.MultiSession.SetupProgress.ready
LeanGtk.X11.MultiSession.Slot
LeanGtk.X11.MultiSession.Slot.closing
LeanGtk.X11.MultiSession.Slot.gc
LeanGtk.X11.MultiSession.Slot.logicalSize
LeanGtk.X11.MultiSession.Slot.mapped
LeanGtk.X11.MultiSession.Slot.mk
LeanGtk.X11.MultiSession.Slot.origin
LeanGtk.X11.MultiSession.Slot.owner
LeanGtk.X11.MultiSession.Slot.policy
LeanGtk.X11.MultiSession.Slot.title
LeanGtk.X11.MultiSession.Slot.translation
LeanGtk.X11.MultiSession.Slot.window
LeanGtk.X11.MultiSession.State
LeanGtk.X11.MultiSession.State.canOpen
LeanGtk.X11.MultiSession.State.client
LeanGtk.X11.MultiSession.State.close
LeanGtk.X11.MultiSession.State.closeWindow
LeanGtk.X11.MultiSession.State.closing
LeanGtk.X11.MultiSession.State.colormap
LeanGtk.X11.MultiSession.State.config
LeanGtk.X11.MultiSession.State.critical
LeanGtk.X11.MultiSession.State.driveXdnd
LeanGtk.X11.MultiSession.State.driveXdnd_completed
LeanGtk.X11.MultiSession.State.drops
LeanGtk.X11.MultiSession.State.installScale
LeanGtk.X11.MultiSession.State.lookup
LeanGtk.X11.MultiSession.State.mk
LeanGtk.X11.MultiSession.State.monitors
LeanGtk.X11.MultiSession.State.openWindow
LeanGtk.X11.MultiSession.State.opening?
LeanGtk.X11.MultiSession.State.openingScale
LeanGtk.X11.MultiSession.State.pending
LeanGtk.X11.MultiSession.State.poll
LeanGtk.X11.MultiSession.State.pollSelection
LeanGtk.X11.MultiSession.State.pollSettings
LeanGtk.X11.MultiSession.State.pollXdnd
LeanGtk.X11.MultiSession.State.poll_checked
LeanGtk.X11.MultiSession.State.preferences
LeanGtk.X11.MultiSession.State.present
LeanGtk.X11.MultiSession.State.raster
LeanGtk.X11.MultiSession.State.ready
LeanGtk.X11.MultiSession.State.receive
LeanGtk.X11.MultiSession.State.receiveBatches
LeanGtk.X11.MultiSession.State.scale
LeanGtk.X11.MultiSession.State.scaleChange?
LeanGtk.X11.MultiSession.State.selectionDeadline
LeanGtk.X11.MultiSession.State.selectionTick
LeanGtk.X11.MultiSession.State.selectionWritable
LeanGtk.X11.MultiSession.State.selections
LeanGtk.X11.MultiSession.State.setXdnd
LeanGtk.X11.MultiSession.State.settingsWritable
LeanGtk.X11.MultiSession.State.slots
LeanGtk.X11.MultiSession.State.submitSelection
LeanGtk.X11.MultiSession.State.takeScale
LeanGtk.X11.MultiSession.State.takeSelection
LeanGtk.X11.MultiSession.State.update
LeanGtk.X11.MultiSession.State.writable
LeanGtk.X11.MultiSession.State.xdndDeadline
LeanGtk.X11.MultiSession.State.xdndOwner?
LeanGtk.X11.MultiSession.State.xdndTick
LeanGtk.X11.MultiSession.State.xdndWritable
LeanGtk.X11.MultiSession.Write
LeanGtk.X11.MultiSession.Write.bytes
LeanGtk.X11.MultiSession.Write.created
LeanGtk.X11.MultiSession.Write.mapped
LeanGtk.X11.MultiSession.Write.mk
LeanGtk.X11.MultiSession.Write.owner
LeanGtk.X11.MultiSession.Write.retry
LeanGtk.X11.MultiSession.Write.serial
LeanGtk.X11.MultiSession.Write.state
LeanGtk.X11.MultiSession.XdndWrite
LeanGtk.X11.MultiSession.XdndWrite.checked
LeanGtk.X11.MultiSession.XdndWrite.mk
LeanGtk.X11.MultiSession.XdndWrite.sent
LeanGtk.X11.MultiSession.XdndWrite.state
LeanGtk.X11.MultiSession.XdndWrite.submitted
LeanGtk.X11.MultiSession.connect
LeanGtk.X11.MultiSession.eventCount
LeanGtk.X11.MultiSession.flatten
LeanGtk.X11.MultiSession.start
```

### `LeanGtk.Backend.X11.Wire.Error`

```text
LeanGtk.X11.Wire.ErrorCode
LeanGtk.X11.Wire.ErrorCode.access
LeanGtk.X11.Wire.ErrorCode.alloc
LeanGtk.X11.Wire.ErrorCode.atom
LeanGtk.X11.Wire.ErrorCode.colormap
LeanGtk.X11.Wire.ErrorCode.cursor
LeanGtk.X11.Wire.ErrorCode.drawable
LeanGtk.X11.Wire.ErrorCode.extension
LeanGtk.X11.Wire.ErrorCode.font
LeanGtk.X11.Wire.ErrorCode.gContext
LeanGtk.X11.Wire.ErrorCode.idChoice
LeanGtk.X11.Wire.ErrorCode.implementation
LeanGtk.X11.Wire.ErrorCode.length
LeanGtk.X11.Wire.ErrorCode.mismatch
LeanGtk.X11.Wire.ErrorCode.name
LeanGtk.X11.Wire.ErrorCode.pixmap
LeanGtk.X11.Wire.ErrorCode.request
LeanGtk.X11.Wire.ErrorCode.unknown
LeanGtk.X11.Wire.ErrorCode.value
LeanGtk.X11.Wire.ErrorCode.window
LeanGtk.X11.Wire.ServerError
LeanGtk.X11.Wire.ServerError.code
LeanGtk.X11.Wire.ServerError.decode
LeanGtk.X11.Wire.ServerError.detail
LeanGtk.X11.Wire.ServerError.major
LeanGtk.X11.Wire.ServerError.minor
LeanGtk.X11.Wire.ServerError.mk
LeanGtk.X11.Wire.ServerError.read
LeanGtk.X11.Wire.ServerError.sequence
LeanGtk.X11.Wire.instDecidableEqErrorCode
LeanGtk.X11.Wire.instDecidableEqErrorCode.decEq
LeanGtk.X11.Wire.instDecidableEqServerError
LeanGtk.X11.Wire.instDecidableEqServerError.decEq
LeanGtk.X11.Wire.instReprErrorCode
LeanGtk.X11.Wire.instReprErrorCode.repr
LeanGtk.X11.Wire.instReprServerError
LeanGtk.X11.Wire.instReprServerError.repr
```

### `LeanGtk.Backend.X11.Wire.Event`

```text
LeanGtk.X11.Wire.ClientData
LeanGtk.X11.Wire.ClientData.bytes
LeanGtk.X11.Wire.ClientData.shorts
LeanGtk.X11.Wire.ClientData.size
LeanGtk.X11.Wire.ClientData.words
LeanGtk.X11.Wire.EventData
LeanGtk.X11.Wire.EventData.button
LeanGtk.X11.Wire.EventData.circulate
LeanGtk.X11.Wire.EventData.clientMessage
LeanGtk.X11.Wire.EventData.colormap
LeanGtk.X11.Wire.EventData.configure
LeanGtk.X11.Wire.EventData.configureRequest
LeanGtk.X11.Wire.EventData.create
LeanGtk.X11.Wire.EventData.crossing
LeanGtk.X11.Wire.EventData.destroy
LeanGtk.X11.Wire.EventData.expose
LeanGtk.X11.Wire.EventData.focus
LeanGtk.X11.Wire.EventData.generic
LeanGtk.X11.Wire.EventData.graphicsExposure
LeanGtk.X11.Wire.EventData.gravity
LeanGtk.X11.Wire.EventData.key
LeanGtk.X11.Wire.EventData.keymap
LeanGtk.X11.Wire.EventData.map
LeanGtk.X11.Wire.EventData.mapRequest
LeanGtk.X11.Wire.EventData.mapping
LeanGtk.X11.Wire.EventData.motion
LeanGtk.X11.Wire.EventData.noExposure
LeanGtk.X11.Wire.EventData.property
LeanGtk.X11.Wire.EventData.reparent
LeanGtk.X11.Wire.EventData.resizeRequest
LeanGtk.X11.Wire.EventData.selectionClear
LeanGtk.X11.Wire.EventData.selectionNotify
LeanGtk.X11.Wire.EventData.selectionRequest
LeanGtk.X11.Wire.EventData.unknown
LeanGtk.X11.Wire.EventData.unmap
LeanGtk.X11.Wire.EventData.visibility
LeanGtk.X11.Wire.EventLocation
LeanGtk.X11.Wire.EventLocation.child
LeanGtk.X11.Wire.EventLocation.event
LeanGtk.X11.Wire.EventLocation.mk
LeanGtk.X11.Wire.EventLocation.root
LeanGtk.X11.Wire.EventLocation.rootX
LeanGtk.X11.Wire.EventLocation.rootY
LeanGtk.X11.Wire.EventLocation.state
LeanGtk.X11.Wire.EventLocation.time
LeanGtk.X11.Wire.EventLocation.x
LeanGtk.X11.Wire.EventLocation.y
LeanGtk.X11.Wire.Exposure
LeanGtk.X11.Wire.Exposure.height
LeanGtk.X11.Wire.Exposure.mk
LeanGtk.X11.Wire.Exposure.width
LeanGtk.X11.Wire.Exposure.x
LeanGtk.X11.Wire.Exposure.y
LeanGtk.X11.Wire.PacketKind.eventHeader?
LeanGtk.X11.Wire.ServerEvent
LeanGtk.X11.Wire.ServerEvent.code
LeanGtk.X11.Wire.ServerEvent.data
LeanGtk.X11.Wire.ServerEvent.decode
LeanGtk.X11.Wire.ServerEvent.mk
LeanGtk.X11.Wire.ServerEvent.read
LeanGtk.X11.Wire.ServerEvent.sent
LeanGtk.X11.Wire.ServerEvent.sequence
LeanGtk.X11.Wire.ServerEvent.size
LeanGtk.X11.Wire.WindowGeometry
LeanGtk.X11.Wire.WindowGeometry.border
LeanGtk.X11.Wire.WindowGeometry.height
LeanGtk.X11.Wire.WindowGeometry.mk
LeanGtk.X11.Wire.WindowGeometry.width
LeanGtk.X11.Wire.WindowGeometry.x
LeanGtk.X11.Wire.WindowGeometry.y
LeanGtk.X11.Wire.instDecidableEqEventLocation
LeanGtk.X11.Wire.instDecidableEqEventLocation.decEq
LeanGtk.X11.Wire.instDecidableEqExposure
LeanGtk.X11.Wire.instDecidableEqExposure.decEq
LeanGtk.X11.Wire.instDecidableEqWindowGeometry
LeanGtk.X11.Wire.instDecidableEqWindowGeometry.decEq
LeanGtk.X11.Wire.instReprEventLocation
LeanGtk.X11.Wire.instReprEventLocation.repr
LeanGtk.X11.Wire.instReprExposure
LeanGtk.X11.Wire.instReprExposure.repr
LeanGtk.X11.Wire.instReprWindowGeometry
LeanGtk.X11.Wire.instReprWindowGeometry.repr
```

### `LeanGtk.Backend.X11.Wire.GraphicsRequest`

```text
LeanGtk.X11.Wire.GraphicsRequest
LeanGtk.X11.Wire.GraphicsRequest.bigRequestsEnable
LeanGtk.X11.Wire.GraphicsRequest.changeGC
LeanGtk.X11.Wire.GraphicsRequest.clearArea
LeanGtk.X11.Wire.GraphicsRequest.closeFont
LeanGtk.X11.Wire.GraphicsRequest.copyArea
LeanGtk.X11.Wire.GraphicsRequest.copyGC
LeanGtk.X11.Wire.GraphicsRequest.createCursor
LeanGtk.X11.Wire.GraphicsRequest.createGC
LeanGtk.X11.Wire.GraphicsRequest.createGlyphCursor
LeanGtk.X11.Wire.GraphicsRequest.createPixmap
LeanGtk.X11.Wire.GraphicsRequest.decode
LeanGtk.X11.Wire.GraphicsRequest.decode_encode
LeanGtk.X11.Wire.GraphicsRequest.encode
LeanGtk.X11.Wire.GraphicsRequest.fields
LeanGtk.X11.Wire.GraphicsRequest.freeCursor
LeanGtk.X11.Wire.GraphicsRequest.freeGC
LeanGtk.X11.Wire.GraphicsRequest.freePixmap
LeanGtk.X11.Wire.GraphicsRequest.getImage
LeanGtk.X11.Wire.GraphicsRequest.getKeyboardMapping
LeanGtk.X11.Wire.GraphicsRequest.getModifierMapping
LeanGtk.X11.Wire.GraphicsRequest.model
LeanGtk.X11.Wire.GraphicsRequest.noOperation
LeanGtk.X11.Wire.GraphicsRequest.opcode
LeanGtk.X11.Wire.GraphicsRequest.opcode_eq
LeanGtk.X11.Wire.GraphicsRequest.openFont
LeanGtk.X11.Wire.GraphicsRequest.putImage
LeanGtk.X11.Wire.GraphicsRequest.queryBestSize
LeanGtk.X11.Wire.GraphicsRequest.queryExtension
LeanGtk.X11.Wire.GraphicsRequest.queryKeymap
LeanGtk.X11.Wire.GraphicsRequest.recolorCursor
LeanGtk.X11.Wire.GraphicsRequest.reply
LeanGtk.X11.Wire.GraphicsRequest.setClipRectangles
LeanGtk.X11.Wire.GraphicsRequest.setDashes
LeanGtk.X11.Wire.GraphicsRequest.valid
LeanGtk.X11.Wire.GraphicsRequest.wire
LeanGtk.X11.Wire.instDecidableEqGraphicsRequest
LeanGtk.X11.Wire.instDecidableEqGraphicsRequest.decEq
```

### `LeanGtk.Backend.X11.Wire.RandRReply`

```text
LeanGtk.X11.RandR.Expected
LeanGtk.X11.RandR.Expected.monitors
LeanGtk.X11.RandR.Expected.version
LeanGtk.X11.RandR.Monitor
LeanGtk.X11.RandR.Monitor.automatic
LeanGtk.X11.RandR.Monitor.height
LeanGtk.X11.RandR.Monitor.heightMM
LeanGtk.X11.RandR.Monitor.mk
LeanGtk.X11.RandR.Monitor.name
LeanGtk.X11.RandR.Monitor.outputs
LeanGtk.X11.RandR.Monitor.primary
LeanGtk.X11.RandR.Monitor.width
LeanGtk.X11.RandR.Monitor.widthMM
LeanGtk.X11.RandR.Monitor.x
LeanGtk.X11.RandR.Monitor.y
LeanGtk.X11.RandR.Response
LeanGtk.X11.RandR.Response.monitors
LeanGtk.X11.RandR.Response.version
LeanGtk.X11.RandR.Snapshot
LeanGtk.X11.RandR.Snapshot.mk
LeanGtk.X11.RandR.Snapshot.monitors
LeanGtk.X11.RandR.Snapshot.timestamp
LeanGtk.X11.RandR.Version
LeanGtk.X11.RandR.Version.major
LeanGtk.X11.RandR.Version.minor
LeanGtk.X11.RandR.Version.mk
LeanGtk.X11.RandR.Version.supported
LeanGtk.X11.RandR.instDecidableEqExpected
LeanGtk.X11.RandR.instDecidableEqMonitor
LeanGtk.X11.RandR.instDecidableEqMonitor.decEq
LeanGtk.X11.RandR.instDecidableEqResponse
LeanGtk.X11.RandR.instDecidableEqResponse.decEq
LeanGtk.X11.RandR.instDecidableEqSnapshot
LeanGtk.X11.RandR.instDecidableEqSnapshot.decEq
LeanGtk.X11.RandR.instDecidableEqVersion
LeanGtk.X11.RandR.instDecidableEqVersion.decEq
LeanGtk.X11.RandR.instReprExpected
LeanGtk.X11.RandR.instReprExpected.repr
LeanGtk.X11.RandR.instReprMonitor
LeanGtk.X11.RandR.instReprMonitor.repr
LeanGtk.X11.RandR.instReprResponse
LeanGtk.X11.RandR.instReprResponse.repr
LeanGtk.X11.RandR.instReprSnapshot
LeanGtk.X11.RandR.instReprSnapshot.repr
LeanGtk.X11.RandR.instReprVersion
LeanGtk.X11.RandR.instReprVersion.repr
LeanGtk.X11.RandR.replyBody
```

### `LeanGtk.Backend.X11.Wire.Reply`

```text
LeanGtk.X11.Wire.Packet
LeanGtk.X11.Wire.Packet.Valid
LeanGtk.X11.Wire.Packet.detail
LeanGtk.X11.Wire.Packet.exactBuffer
LeanGtk.X11.Wire.Packet.exact_ok
LeanGtk.X11.Wire.Packet.extraWords
LeanGtk.X11.Wire.Packet.inspect
LeanGtk.X11.Wire.Packet.inspect_ok
LeanGtk.X11.Wire.Packet.kind
LeanGtk.X11.Wire.Packet.mk
LeanGtk.X11.Wire.Packet.read
LeanGtk.X11.Wire.Packet.read_ok
LeanGtk.X11.Wire.Packet.sequence
LeanGtk.X11.Wire.Packet.sequence?
LeanGtk.X11.Wire.Packet.size
LeanGtk.X11.Wire.Packet.window
LeanGtk.X11.Wire.PacketKind
LeanGtk.X11.Wire.PacketKind.error
LeanGtk.X11.Wire.PacketKind.event
LeanGtk.X11.Wire.PacketKind.generic
LeanGtk.X11.Wire.PacketKind.reply
LeanGtk.X11.Wire.Progress
LeanGtk.X11.Wire.Progress.need
LeanGtk.X11.Wire.Progress.ready
LeanGtk.X11.Wire.Reply
LeanGtk.X11.Wire.Reply.data
LeanGtk.X11.Wire.Reply.decode
LeanGtk.X11.Wire.Reply.mk
LeanGtk.X11.Wire.Reply.read
LeanGtk.X11.Wire.Reply.sequence
LeanGtk.X11.Wire.Reply.size
LeanGtk.X11.Wire.ReplyData
LeanGtk.X11.Wire.ReplyData.atom
LeanGtk.X11.Wire.ReplyData.atomName
LeanGtk.X11.Wire.ReplyData.bestSize
LeanGtk.X11.Wire.ReplyData.bigRequests
LeanGtk.X11.Wire.ReplyData.extension
LeanGtk.X11.Wire.ReplyData.geometry
LeanGtk.X11.Wire.ReplyData.image
LeanGtk.X11.Wire.ReplyData.inputFocus
LeanGtk.X11.Wire.ReplyData.keyboardGrab
LeanGtk.X11.Wire.ReplyData.keyboardMapping
LeanGtk.X11.Wire.ReplyData.keymap
LeanGtk.X11.Wire.ReplyData.modifierMapping
LeanGtk.X11.Wire.ReplyData.pointer
LeanGtk.X11.Wire.ReplyData.pointerGrab
LeanGtk.X11.Wire.ReplyData.properties
LeanGtk.X11.Wire.ReplyData.property
LeanGtk.X11.Wire.ReplyData.randr
LeanGtk.X11.Wire.ReplyData.selectionOwner
LeanGtk.X11.Wire.ReplyData.translated
LeanGtk.X11.Wire.ReplyData.tree
LeanGtk.X11.Wire.ReplyData.windowAttributes
LeanGtk.X11.Wire.ReplyKind
LeanGtk.X11.Wire.ReplyKind.bigRequestsEnable
LeanGtk.X11.Wire.ReplyKind.getAtomName
LeanGtk.X11.Wire.ReplyKind.getGeometry
LeanGtk.X11.Wire.ReplyKind.getImage
LeanGtk.X11.Wire.ReplyKind.getInputFocus
LeanGtk.X11.Wire.ReplyKind.getKeyboardMapping
LeanGtk.X11.Wire.ReplyKind.getModifierMapping
LeanGtk.X11.Wire.ReplyKind.getProperty
LeanGtk.X11.Wire.ReplyKind.getSelectionOwner
LeanGtk.X11.Wire.ReplyKind.getWindowAttributes
LeanGtk.X11.Wire.ReplyKind.grabKeyboard
LeanGtk.X11.Wire.ReplyKind.grabPointer
LeanGtk.X11.Wire.ReplyKind.internAtom
LeanGtk.X11.Wire.ReplyKind.listProperties
LeanGtk.X11.Wire.ReplyKind.queryBestSize
LeanGtk.X11.Wire.ReplyKind.queryExtension
LeanGtk.X11.Wire.ReplyKind.queryKeymap
LeanGtk.X11.Wire.ReplyKind.queryPointer
LeanGtk.X11.Wire.ReplyKind.queryTree
LeanGtk.X11.Wire.ReplyKind.randr
LeanGtk.X11.Wire.ReplyKind.translateCoordinates
LeanGtk.X11.Wire.WindowAttributes
LeanGtk.X11.Wire.WindowAttributes.allEventMasks
LeanGtk.X11.Wire.WindowAttributes.backingPixel
LeanGtk.X11.Wire.WindowAttributes.backingPlanes
LeanGtk.X11.Wire.WindowAttributes.backingStore
LeanGtk.X11.Wire.WindowAttributes.bitGravity
LeanGtk.X11.Wire.WindowAttributes.classTag
LeanGtk.X11.Wire.WindowAttributes.colormap
LeanGtk.X11.Wire.WindowAttributes.doNotPropagate
LeanGtk.X11.Wire.WindowAttributes.mapInstalled
LeanGtk.X11.Wire.WindowAttributes.mapState
LeanGtk.X11.Wire.WindowAttributes.mk
LeanGtk.X11.Wire.WindowAttributes.overrideRedirect
LeanGtk.X11.Wire.WindowAttributes.saveUnder
LeanGtk.X11.Wire.WindowAttributes.visual
LeanGtk.X11.Wire.WindowAttributes.windowGravity
LeanGtk.X11.Wire.WindowAttributes.yourEventMask
LeanGtk.X11.Wire.instDecidableEqPacketKind
LeanGtk.X11.Wire.instDecidableEqPacketKind.decEq
LeanGtk.X11.Wire.instDecidableEqReplyKind
LeanGtk.X11.Wire.instDecidableEqReplyKind.decEq
LeanGtk.X11.Wire.instReprPacketKind
LeanGtk.X11.Wire.instReprPacketKind.repr
LeanGtk.X11.Wire.instReprReplyKind
LeanGtk.X11.Wire.instReprReplyKind.repr
```

### `LeanGtk.Backend.X11.Wire.Request`

```text
LeanGtk.X11.Wire.Request
LeanGtk.X11.Wire.Request.Caps
LeanGtk.X11.Wire.Request.Caps.big
LeanGtk.X11.Wire.Request.Caps.extended
LeanGtk.X11.Wire.Request.Caps.mk
LeanGtk.X11.Wire.Request.Caps.ofSetup
LeanGtk.X11.Wire.Request.Caps.standard
LeanGtk.X11.Wire.Request.Length
LeanGtk.X11.Wire.Request.Length.Fits
LeanGtk.X11.Wire.Request.Length.big
LeanGtk.X11.Wire.Request.Length.headerSize
LeanGtk.X11.Wire.Request.Length.standard
LeanGtk.X11.Wire.Request.Length.units
LeanGtk.X11.Wire.Request.body
LeanGtk.X11.Wire.Request.detail
LeanGtk.X11.Wire.Request.encode
LeanGtk.X11.Wire.Request.encodePayload
LeanGtk.X11.Wire.Request.encodePayload_eq
LeanGtk.X11.Wire.Request.encoded
LeanGtk.X11.Wire.Request.header
LeanGtk.X11.Wire.Request.header_size
LeanGtk.X11.Wire.Request.instDecidableEqCaps
LeanGtk.X11.Wire.Request.instDecidableEqCaps.decEq
LeanGtk.X11.Wire.Request.instDecidableEqLength
LeanGtk.X11.Wire.Request.instDecidableEqLength.decEq
LeanGtk.X11.Wire.Request.instDecidableFits
LeanGtk.X11.Wire.Request.instReprCaps
LeanGtk.X11.Wire.Request.instReprCaps.repr
LeanGtk.X11.Wire.Request.instReprLength
LeanGtk.X11.Wire.Request.instReprLength.repr
LeanGtk.X11.Wire.Request.mk
LeanGtk.X11.Wire.Request.opcode
LeanGtk.X11.Wire.Request.opcode_bytes
LeanGtk.X11.Wire.Request.pad
LeanGtk.X11.Wire.Request.pad_eq
LeanGtk.X11.Wire.Request.pad_size
LeanGtk.X11.Wire.Request.padded
LeanGtk.X11.Wire.Request.padding_byte
LeanGtk.X11.Wire.Request.plan
LeanGtk.X11.Wire.Request.plan_ok
LeanGtk.X11.Wire.Request.zeros
LeanGtk.X11.Wire.instDecidableEqRequest
LeanGtk.X11.Wire.instDecidableEqRequest.decEq
```

### `LeanGtk.Backend.X11.Wire.RequestModel`

```text
LeanGtk.X11.Wire.Request.Header
LeanGtk.X11.Wire.Request.Header.detail
LeanGtk.X11.Wire.Request.Header.length
LeanGtk.X11.Wire.Request.Header.mk
LeanGtk.X11.Wire.Request.Header.opcode
LeanGtk.X11.Wire.Request.instDecidableEqHeader
LeanGtk.X11.Wire.Request.instDecidableEqHeader.decEq
LeanGtk.X11.Wire.Request.instReprHeader
LeanGtk.X11.Wire.Request.instReprHeader.repr
LeanGtk.X11.Wire.Request.payload?
LeanGtk.X11.Wire.Request.payload_padded
LeanGtk.X11.Wire.Request.payload_wire
LeanGtk.X11.Wire.Request.readBody
LeanGtk.X11.Wire.Request.readHeader
LeanGtk.X11.Wire.Request.read_body
LeanGtk.X11.Wire.Request.read_header
LeanGtk.X11.Wire.decodeRequest
LeanGtk.X11.Wire.decodeRequest_encode
LeanGtk.X11.Wire.decodeRequest_payload
```

### `LeanGtk.Backend.X11.Wire.Setup`

```text
LeanGtk.X11.Wire.Setup.Choice
LeanGtk.X11.Wire.Setup.Choice.defaultColormap?
LeanGtk.X11.Wire.Setup.Choice.format
LeanGtk.X11.Wire.Setup.Choice.mk
LeanGtk.X11.Wire.Setup.Choice.packed
LeanGtk.X11.Wire.Setup.Choice.pixels
LeanGtk.X11.Wire.Setup.Choice.screen
LeanGtk.X11.Wire.Setup.Choice.supported
LeanGtk.X11.Wire.Setup.Choice.visual
LeanGtk.X11.Wire.Setup.Depth
LeanGtk.X11.Wire.Setup.Depth.depth
LeanGtk.X11.Wire.Setup.Depth.mk
LeanGtk.X11.Wire.Setup.Depth.visuals
LeanGtk.X11.Wire.Setup.Format
LeanGtk.X11.Wire.Setup.Format.bitsPerPixel
LeanGtk.X11.Wire.Setup.Format.depth
LeanGtk.X11.Wire.Setup.Format.mk
LeanGtk.X11.Wire.Setup.Format.scanlinePad
LeanGtk.X11.Wire.Setup.Info
LeanGtk.X11.Wire.Setup.Info.bitmapMSB
LeanGtk.X11.Wire.Setup.Info.bitmapPad
LeanGtk.X11.Wire.Setup.Info.bitmapUnit
LeanGtk.X11.Wire.Setup.Info.formats
LeanGtk.X11.Wire.Setup.Info.imageMSB
LeanGtk.X11.Wire.Setup.Info.maxKeycode
LeanGtk.X11.Wire.Setup.Info.maxRequestLength
LeanGtk.X11.Wire.Setup.Info.minKeycode
LeanGtk.X11.Wire.Setup.Info.mk
LeanGtk.X11.Wire.Setup.Info.motionBuffer
LeanGtk.X11.Wire.Setup.Info.release
LeanGtk.X11.Wire.Setup.Info.resourceBase
LeanGtk.X11.Wire.Setup.Info.resourceMask
LeanGtk.X11.Wire.Setup.Info.screens
LeanGtk.X11.Wire.Setup.Info.vendor
LeanGtk.X11.Wire.Setup.Reply
LeanGtk.X11.Wire.Setup.Reply.authenticate
LeanGtk.X11.Wire.Setup.Reply.failed
LeanGtk.X11.Wire.Setup.Reply.success
LeanGtk.X11.Wire.Setup.Reply.wireSize
LeanGtk.X11.Wire.Setup.Screen
LeanGtk.X11.Wire.Setup.Screen.backingStores
LeanGtk.X11.Wire.Setup.Screen.black
LeanGtk.X11.Wire.Setup.Screen.defaultColormap
LeanGtk.X11.Wire.Setup.Screen.depths
LeanGtk.X11.Wire.Setup.Screen.height
LeanGtk.X11.Wire.Setup.Screen.heightMM
LeanGtk.X11.Wire.Setup.Screen.inputMasks
LeanGtk.X11.Wire.Setup.Screen.maxMaps
LeanGtk.X11.Wire.Setup.Screen.minMaps
LeanGtk.X11.Wire.Setup.Screen.mk
LeanGtk.X11.Wire.Setup.Screen.root
LeanGtk.X11.Wire.Setup.Screen.rootDepth
LeanGtk.X11.Wire.Setup.Screen.rootVisual
LeanGtk.X11.Wire.Setup.Screen.saveUnders
LeanGtk.X11.Wire.Setup.Screen.white
LeanGtk.X11.Wire.Setup.Screen.width
LeanGtk.X11.Wire.Setup.Screen.widthMM
LeanGtk.X11.Wire.Setup.Visual
LeanGtk.X11.Wire.Setup.Visual.bitsPerRgb
LeanGtk.X11.Wire.Setup.Visual.blueMask
LeanGtk.X11.Wire.Setup.Visual.classTag
LeanGtk.X11.Wire.Setup.Visual.entries
LeanGtk.X11.Wire.Setup.Visual.greenMask
LeanGtk.X11.Wire.Setup.Visual.id
LeanGtk.X11.Wire.Setup.Visual.mk
LeanGtk.X11.Wire.Setup.Visual.redMask
LeanGtk.X11.Wire.Setup.choose
LeanGtk.X11.Wire.Setup.compatible
LeanGtk.X11.Wire.Setup.decode
LeanGtk.X11.Wire.Setup.instDecidableEqFormat
LeanGtk.X11.Wire.Setup.instDecidableEqFormat.decEq
LeanGtk.X11.Wire.Setup.instDecidableEqVisual
LeanGtk.X11.Wire.Setup.instDecidableEqVisual.decEq
LeanGtk.X11.Wire.Setup.instReprFormat
LeanGtk.X11.Wire.Setup.instReprFormat.repr
LeanGtk.X11.Wire.Setup.instReprVisual
LeanGtk.X11.Wire.Setup.instReprVisual.repr
LeanGtk.X11.Wire.Setup.paddedSize
LeanGtk.X11.Wire.Setup.read
LeanGtk.X11.Wire.Setup.read_step
LeanGtk.X11.Wire.Setup.request
```

### `LeanGtk.Backend.X11.Wire.Types`

```text
LeanGtk.X11.Wire.bounded
LeanGtk.X11.Wire.bounded_ok
LeanGtk.X11.Wire.card16
LeanGtk.X11.Wire.card32
LeanGtk.X11.Wire.card8
LeanGtk.X11.Wire.chain
LeanGtk.X11.Wire.pad4
LeanGtk.X11.Wire.paddedField
LeanGtk.X11.Wire.put16
LeanGtk.X11.Wire.put32
LeanGtk.X11.Wire.put8
LeanGtk.X11.Wire.putPadded
LeanGtk.X11.Wire.putStr
LeanGtk.X11.Wire.str
```

### `LeanGtk.Backend.X11.Wire.WindowRequest`

```text
LeanGtk.X11.Wire.Fields
LeanGtk.X11.Wire.Fields.WireLaw
LeanGtk.X11.Wire.Fields.aligned
LeanGtk.X11.Wire.Fields.bodySize
LeanGtk.X11.Wire.Fields.data
LeanGtk.X11.Wire.Fields.detail
LeanGtk.X11.Wire.Fields.encode
LeanGtk.X11.Wire.Fields.encode_eq
LeanGtk.X11.Wire.Fields.finalField
LeanGtk.X11.Wire.Fields.final_field
LeanGtk.X11.Wire.Fields.fixed
LeanGtk.X11.Wire.Fields.flag
LeanGtk.X11.Wire.Fields.flag_eq
LeanGtk.X11.Wire.Fields.mk
LeanGtk.X11.Wire.Fields.opcode
LeanGtk.X11.Wire.Fields.packet
LeanGtk.X11.Wire.Fields.r16
LeanGtk.X11.Wire.Fields.r32
LeanGtk.X11.Wire.Fields.r8
LeanGtk.X11.Wire.Fields.rS
LeanGtk.X11.Wire.Fields.read16
LeanGtk.X11.Wire.Fields.read32
LeanGtk.X11.Wire.Fields.read8
LeanGtk.X11.Wire.Fields.readS
LeanGtk.X11.Wire.Fields.short
LeanGtk.X11.Wire.Fields.short_final
LeanGtk.X11.Wire.Fields.take
LeanGtk.X11.Wire.Fields.w16
LeanGtk.X11.Wire.Fields.w32
LeanGtk.X11.Wire.Fields.w8
LeanGtk.X11.Wire.Fields.wS
LeanGtk.X11.Wire.Fields.wire
LeanGtk.X11.Wire.Values
LeanGtk.X11.Wire.Values.aligned
LeanGtk.X11.Wire.Values.count
LeanGtk.X11.Wire.Values.mask
LeanGtk.X11.Wire.Values.mk
LeanGtk.X11.Wire.Values.ofList
LeanGtk.X11.Wire.Values.valid
LeanGtk.X11.Wire.Values.words
LeanGtk.X11.Wire.WindowRequest
LeanGtk.X11.Wire.WindowRequest.changeProperty
LeanGtk.X11.Wire.WindowRequest.changeSaveSet
LeanGtk.X11.Wire.WindowRequest.changeWindowAttributes
LeanGtk.X11.Wire.WindowRequest.circulateWindow
LeanGtk.X11.Wire.WindowRequest.configureWindow
LeanGtk.X11.Wire.WindowRequest.convertSelection
LeanGtk.X11.Wire.WindowRequest.createColormap
LeanGtk.X11.Wire.WindowRequest.createWindow
LeanGtk.X11.Wire.WindowRequest.decode
LeanGtk.X11.Wire.WindowRequest.decode_encode
LeanGtk.X11.Wire.WindowRequest.deleteProperty
LeanGtk.X11.Wire.WindowRequest.destroySubwindows
LeanGtk.X11.Wire.WindowRequest.destroyWindow
LeanGtk.X11.Wire.WindowRequest.encode
LeanGtk.X11.Wire.WindowRequest.fields
LeanGtk.X11.Wire.WindowRequest.freeColormap
LeanGtk.X11.Wire.WindowRequest.getAtomName
LeanGtk.X11.Wire.WindowRequest.getGeometry
LeanGtk.X11.Wire.WindowRequest.getInputFocus
LeanGtk.X11.Wire.WindowRequest.getProperty
LeanGtk.X11.Wire.WindowRequest.getSelectionOwner
LeanGtk.X11.Wire.WindowRequest.getWindowAttributes
LeanGtk.X11.Wire.WindowRequest.grabKeyboard
LeanGtk.X11.Wire.WindowRequest.grabPointer
LeanGtk.X11.Wire.WindowRequest.internAtom
LeanGtk.X11.Wire.WindowRequest.listProperties
LeanGtk.X11.Wire.WindowRequest.mapSubwindows
LeanGtk.X11.Wire.WindowRequest.mapWindow
LeanGtk.X11.Wire.WindowRequest.model
LeanGtk.X11.Wire.WindowRequest.opcode
LeanGtk.X11.Wire.WindowRequest.opcode_eq
LeanGtk.X11.Wire.WindowRequest.queryPointer
LeanGtk.X11.Wire.WindowRequest.queryTree
LeanGtk.X11.Wire.WindowRequest.reparentWindow
LeanGtk.X11.Wire.WindowRequest.reply
LeanGtk.X11.Wire.WindowRequest.sendEvent
LeanGtk.X11.Wire.WindowRequest.setInputFocus
LeanGtk.X11.Wire.WindowRequest.setSelectionOwner
LeanGtk.X11.Wire.WindowRequest.translateCoordinates
LeanGtk.X11.Wire.WindowRequest.ungrabKeyboard
LeanGtk.X11.Wire.WindowRequest.ungrabPointer
LeanGtk.X11.Wire.WindowRequest.unmapSubwindows
LeanGtk.X11.Wire.WindowRequest.unmapWindow
LeanGtk.X11.Wire.WindowRequest.valid
LeanGtk.X11.Wire.WindowRequest.wire
LeanGtk.X11.Wire.instDecidableEqValues
LeanGtk.X11.Wire.instDecidableEqValues.decEq
LeanGtk.X11.Wire.instDecidableEqWindowRequest
LeanGtk.X11.Wire.instDecidableEqWindowRequest.decEq
LeanGtk.X11.Wire.items
LeanGtk.X11.Wire.unitSize
LeanGtk.X11.Wire.validProperty
```

### `LeanGtk.Backend.X11.Wire.Xauth`

```text
LeanGtk.X11.Wire.Xauth.Record
LeanGtk.X11.Wire.Xauth.Record.address
LeanGtk.X11.Wire.Xauth.Record.data
LeanGtk.X11.Wire.Xauth.Record.family
LeanGtk.X11.Wire.Xauth.Record.mk
LeanGtk.X11.Wire.Xauth.Record.name
LeanGtk.X11.Wire.Xauth.Record.number
LeanGtk.X11.Wire.Xauth.Record.payload
LeanGtk.X11.Wire.Xauth.fold
LeanGtk.X11.Wire.Xauth.foldFrom
LeanGtk.X11.Wire.Xauth.read
LeanGtk.X11.Wire.Xauth.read_step
```

### `LeanGtk.Backend.X11.Wm`

```text
LeanGtk.X11.Wm.Action
LeanGtk.X11.Wm.Action.close
LeanGtk.X11.Wm.Action.ignore
LeanGtk.X11.Wm.Action.pong
LeanGtk.X11.Wm.Config
LeanGtk.X11.Wm.Config.className
LeanGtk.X11.Wm.Config.hints
LeanGtk.X11.Wm.Config.instanceName
LeanGtk.X11.Wm.Config.mk
LeanGtk.X11.Wm.Config.process
LeanGtk.X11.Wm.Process
LeanGtk.X11.Wm.Process.fqdn
LeanGtk.X11.Wm.Process.mk
LeanGtk.X11.Wm.Process.pid
LeanGtk.X11.Wm.SizeHints
LeanGtk.X11.Wm.SizeHints.maximum
LeanGtk.X11.Wm.SizeHints.minimum
LeanGtk.X11.Wm.SizeHints.mk
LeanGtk.X11.Wm.atomNames
LeanGtk.X11.Wm.handle
LeanGtk.X11.Wm.properties
LeanGtk.X11.Wm.resourceQuery
LeanGtk.X11.Wm.scale
```

### `LeanGtk.Backend.X11.WmState`

```text
LeanGtk.X11.WmState.Managed
LeanGtk.X11.WmState.Opening
LeanGtk.X11.WmState.Opening.bounds
LeanGtk.X11.WmState.Opening.logical
LeanGtk.X11.WmState.Opening.mk
LeanGtk.X11.WmState.Opening.target
LeanGtk.X11.WmState.Plan
LeanGtk.X11.WmState.Plan.accepted
LeanGtk.X11.WmState.Plan.bounded
LeanGtk.X11.WmState.Plan.requests
LeanGtk.X11.WmState.Plan.state
LeanGtk.X11.WmState.State
LeanGtk.X11.WmState.State.fullScreen
LeanGtk.X11.WmState.State.window
LeanGtk.X11.WmState.atomNames
LeanGtk.X11.WmState.hints
LeanGtk.X11.WmState.initial
LeanGtk.X11.WmState.mapped
LeanGtk.X11.WmState.mapped_ok
LeanGtk.X11.WmState.opening
LeanGtk.X11.WmState.startupAtoms
```

### `LeanGtk.Backend.X11.XSettings`

```text
LeanGtk.X11.XSettings.Entry
LeanGtk.X11.XSettings.Entry.changed
LeanGtk.X11.XSettings.Entry.mk
LeanGtk.X11.XSettings.Entry.value
LeanGtk.X11.XSettings.Preferences
LeanGtk.X11.XSettings.Preferences.dark
LeanGtk.X11.XSettings.Preferences.highContrast
LeanGtk.X11.XSettings.Preferences.mk
LeanGtk.X11.XSettings.Preferences.reduceMotion
LeanGtk.X11.XSettings.Preferences.textScale
LeanGtk.X11.XSettings.Snapshot
LeanGtk.X11.XSettings.Snapshot.entries
LeanGtk.X11.XSettings.Snapshot.mk
LeanGtk.X11.XSettings.Snapshot.preferences
LeanGtk.X11.XSettings.Snapshot.serial
LeanGtk.X11.XSettings.Value
LeanGtk.X11.XSettings.Value.color
LeanGtk.X11.XSettings.Value.integer
LeanGtk.X11.XSettings.Value.string
LeanGtk.X11.XSettings.decode
LeanGtk.X11.XSettings.instDecidableEqEntry
LeanGtk.X11.XSettings.instDecidableEqEntry.decEq
LeanGtk.X11.XSettings.instDecidableEqPreferences
LeanGtk.X11.XSettings.instDecidableEqPreferences.decEq
LeanGtk.X11.XSettings.instDecidableEqValue
LeanGtk.X11.XSettings.instDecidableEqValue.decEq
LeanGtk.X11.XSettings.instReprPreferences
LeanGtk.X11.XSettings.instReprPreferences.repr
```

### `LeanGtk.Backend.X11.Xdnd`

```text
LeanGtk.X11.Xdnd.Address
LeanGtk.X11.Xdnd.Address.mk
LeanGtk.X11.Xdnd.Address.owner
LeanGtk.X11.Xdnd.Address.window
LeanGtk.X11.Xdnd.Context
LeanGtk.X11.Xdnd.Context.accepts
LeanGtk.X11.Xdnd.Context.address
LeanGtk.X11.Xdnd.Context.live
LeanGtk.X11.Xdnd.Context.mk
LeanGtk.X11.Xdnd.Context.now
LeanGtk.X11.Xdnd.Context.ready
LeanGtk.X11.Xdnd.Context.timeout
LeanGtk.X11.Xdnd.Context.tree
LeanGtk.X11.Xdnd.Context.valid
LeanGtk.X11.Xdnd.Delivered
LeanGtk.X11.Xdnd.Input
LeanGtk.X11.Xdnd.Input.cancel
LeanGtk.X11.Xdnd.Input.drop
LeanGtk.X11.Xdnd.Input.enter
LeanGtk.X11.Xdnd.Input.failed
LeanGtk.X11.Xdnd.Input.leave
LeanGtk.X11.Xdnd.Input.position
LeanGtk.X11.Xdnd.Input.repair
LeanGtk.X11.Xdnd.Input.reset
LeanGtk.X11.Xdnd.Input.selection
LeanGtk.X11.Xdnd.Input.types
LeanGtk.X11.Xdnd.Offer
LeanGtk.X11.Xdnd.Offer.accepted
LeanGtk.X11.Xdnd.Offer.mk
LeanGtk.X11.Xdnd.Offer.peer
LeanGtk.X11.Xdnd.Offer.types
LeanGtk.X11.Xdnd.Output
LeanGtk.X11.Xdnd.Output.delivery
LeanGtk.X11.Xdnd.Output.mk
LeanGtk.X11.Xdnd.Output.reply
LeanGtk.X11.Xdnd.Output.state
LeanGtk.X11.Xdnd.Peer
LeanGtk.X11.Xdnd.Peer.address
LeanGtk.X11.Xdnd.Peer.generation
LeanGtk.X11.Xdnd.Peer.mk
LeanGtk.X11.Xdnd.Peer.source
LeanGtk.X11.Xdnd.Peer.supported
LeanGtk.X11.Xdnd.Peer.version
LeanGtk.X11.Xdnd.Phase
LeanGtk.X11.Xdnd.Phase.tracking
LeanGtk.X11.Xdnd.Phase.waiting
LeanGtk.X11.Xdnd.Position
LeanGtk.X11.Xdnd.Position.mk
LeanGtk.X11.Xdnd.Position.point
LeanGtk.X11.Xdnd.Position.target
LeanGtk.X11.Xdnd.Position.time
LeanGtk.X11.Xdnd.Reply
LeanGtk.X11.Xdnd.Reply.convert
LeanGtk.X11.Xdnd.Reply.finished
LeanGtk.X11.Xdnd.Reply.none
LeanGtk.X11.Xdnd.Reply.readTypes
LeanGtk.X11.Xdnd.Reply.status
LeanGtk.X11.Xdnd.Request
LeanGtk.X11.Xdnd.Request.expires
LeanGtk.X11.Xdnd.Request.mk
LeanGtk.X11.Xdnd.Request.peer
LeanGtk.X11.Xdnd.Request.position
LeanGtk.X11.Xdnd.Request.time
LeanGtk.X11.Xdnd.Started
LeanGtk.X11.Xdnd.State
LeanGtk.X11.Xdnd.State.generation
LeanGtk.X11.Xdnd.State.mk
LeanGtk.X11.Xdnd.State.phase
LeanGtk.X11.Xdnd.Trace
LeanGtk.X11.Xdnd.Trace.empty
LeanGtk.X11.Xdnd.Trace.pending
LeanGtk.X11.Xdnd.Trace.step
LeanGtk.X11.Xdnd.Types
LeanGtk.X11.Xdnd.Types.absent
LeanGtk.X11.Xdnd.Types.files
LeanGtk.X11.Xdnd.Types.query
LeanGtk.X11.Xdnd.began
LeanGtk.X11.Xdnd.completed
LeanGtk.X11.Xdnd.instDecidableEqAddress
LeanGtk.X11.Xdnd.instDecidableEqAddress.decEq
LeanGtk.X11.Xdnd.instDecidableEqOffer
LeanGtk.X11.Xdnd.instDecidableEqOffer.decEq
LeanGtk.X11.Xdnd.instDecidableEqPeer
LeanGtk.X11.Xdnd.instDecidableEqPeer.decEq
LeanGtk.X11.Xdnd.instDecidableEqPhase
LeanGtk.X11.Xdnd.instDecidableEqPhase.decEq
LeanGtk.X11.Xdnd.instDecidableEqPosition
LeanGtk.X11.Xdnd.instDecidableEqPosition.decEq
LeanGtk.X11.Xdnd.instDecidableEqReply
LeanGtk.X11.Xdnd.instDecidableEqReply.decEq
LeanGtk.X11.Xdnd.instDecidableEqRequest
LeanGtk.X11.Xdnd.instDecidableEqRequest.decEq
LeanGtk.X11.Xdnd.instDecidableEqState
LeanGtk.X11.Xdnd.instDecidableEqState.decEq
LeanGtk.X11.Xdnd.instDecidableEqTypes
LeanGtk.X11.Xdnd.instReprAddress
LeanGtk.X11.Xdnd.instReprAddress.repr
LeanGtk.X11.Xdnd.instReprOffer
LeanGtk.X11.Xdnd.instReprOffer.repr
LeanGtk.X11.Xdnd.instReprPeer
LeanGtk.X11.Xdnd.instReprPeer.repr
LeanGtk.X11.Xdnd.instReprPhase
LeanGtk.X11.Xdnd.instReprPhase.repr
LeanGtk.X11.Xdnd.instReprPosition
LeanGtk.X11.Xdnd.instReprPosition.repr
LeanGtk.X11.Xdnd.instReprReply
LeanGtk.X11.Xdnd.instReprReply.repr
LeanGtk.X11.Xdnd.instReprRequest
LeanGtk.X11.Xdnd.instReprRequest.repr
LeanGtk.X11.Xdnd.instReprState
LeanGtk.X11.Xdnd.instReprState.repr
LeanGtk.X11.Xdnd.instReprTypes
LeanGtk.X11.Xdnd.instReprTypes.repr
LeanGtk.X11.Xdnd.names
LeanGtk.X11.Xdnd.ordered
LeanGtk.X11.Xdnd.stale
LeanGtk.X11.Xdnd.step
```

### `LeanGtk.Backend.X11.XdndPeer`

```text
LeanGtk.X11.XdndPeer.Action
LeanGtk.X11.XdndPeer.Action.finished
LeanGtk.X11.XdndPeer.Action.operation
LeanGtk.X11.XdndPeer.Action.readTypes
LeanGtk.X11.XdndPeer.Action.status
LeanGtk.X11.XdndPeer.Action.translate
LeanGtk.X11.XdndPeer.Address
LeanGtk.X11.XdndPeer.Address.names
LeanGtk.X11.XdndPeer.Address.origin
LeanGtk.X11.XdndPeer.Address.serial
LeanGtk.X11.XdndPeer.Address.source
LeanGtk.X11.XdndPeer.Address.version
LeanGtk.X11.XdndPeer.Address.window
LeanGtk.X11.XdndPeer.Drive
LeanGtk.X11.XdndPeer.Drive.failed
LeanGtk.X11.XdndPeer.Drive.next
LeanGtk.X11.XdndPeer.Drive.repair
LeanGtk.X11.XdndPeer.Drive.selection
LeanGtk.X11.XdndPeer.Names
LeanGtk.X11.XdndPeer.Names.aware
LeanGtk.X11.XdndPeer.Names.copy
LeanGtk.X11.XdndPeer.Names.drop
LeanGtk.X11.XdndPeer.Names.enter
LeanGtk.X11.XdndPeer.Names.finished
LeanGtk.X11.XdndPeer.Names.leave
LeanGtk.X11.XdndPeer.Names.mk
LeanGtk.X11.XdndPeer.Names.position
LeanGtk.X11.XdndPeer.Names.selection
LeanGtk.X11.XdndPeer.Names.status
LeanGtk.X11.XdndPeer.Names.typeList
LeanGtk.X11.XdndPeer.Names.uri
LeanGtk.X11.XdndPeer.Origin
LeanGtk.X11.XdndPeer.State
LeanGtk.X11.XdndPeer.State.cancel
LeanGtk.X11.XdndPeer.State.delivered
LeanGtk.X11.XdndPeer.State.drive
LeanGtk.X11.XdndPeer.State.drive_completed
LeanGtk.X11.XdndPeer.State.empty
LeanGtk.X11.XdndPeer.State.issued
LeanGtk.X11.XdndPeer.State.observe
LeanGtk.X11.XdndPeer.State.request?
LeanGtk.X11.XdndPeer.State.step?
LeanGtk.X11.XdndPeer.State.window?
LeanGtk.X11.XdndPeer.Step
LeanGtk.X11.XdndPeer.Step.action
LeanGtk.X11.XdndPeer.Step.address
LeanGtk.X11.XdndPeer.Step.after
LeanGtk.X11.XdndPeer.Step.mk
LeanGtk.X11.XdndPeer.Update
LeanGtk.X11.XdndPeer.Update.delivery
LeanGtk.X11.XdndPeer.Update.mk
LeanGtk.X11.XdndPeer.Update.state
LeanGtk.X11.XdndPeer.advertise
LeanGtk.X11.XdndPeer.instDecidableEqAction
LeanGtk.X11.XdndPeer.instDecidableEqAction.decEq
LeanGtk.X11.XdndPeer.instReprAction
LeanGtk.X11.XdndPeer.instReprAction.repr
LeanGtk.X11.XdndPeer.offersFiles
LeanGtk.X11.XdndPeer.resolve
LeanGtk.X11.XdndPeer.typeLimit
```

### `LeanGtk.Backend.X11.XdndRoute`

```text
LeanGtk.X11.XdndRoute.Receiver
LeanGtk.X11.XdndRoute.Receiver.address
LeanGtk.X11.XdndRoute.Receiver.completed
LeanGtk.X11.XdndRoute.Receiver.context
LeanGtk.X11.XdndRoute.Receiver.deadline
LeanGtk.X11.XdndRoute.Receiver.now
LeanGtk.X11.XdndRoute.Receiver.state
LeanGtk.X11.XdndRoute.Receiver.step
LeanGtk.X11.XdndRoute.start
```

### `LeanGtk.Backend.X11.XdndWire`

```text
LeanGtk.X11.XdndWire.State
LeanGtk.X11.XdndWire.State.checkNames
LeanGtk.X11.XdndWire.State.configure
LeanGtk.X11.XdndWire.State.deadline
LeanGtk.X11.XdndWire.State.discovering
LeanGtk.X11.XdndWire.State.drive
LeanGtk.X11.XdndWire.State.enabled
LeanGtk.X11.XdndWire.State.mk
LeanGtk.X11.XdndWire.State.now
LeanGtk.X11.XdndWire.State.outstanding?
LeanGtk.X11.XdndWire.State.poll
LeanGtk.X11.XdndWire.State.receive
LeanGtk.X11.XdndWire.State.requestor?
LeanGtk.X11.XdndWire.State.revoke
LeanGtk.X11.XdndWire.State.tick
LeanGtk.X11.XdndWire.State.writable
LeanGtk.X11.XdndWire.Submitted
LeanGtk.X11.XdndWire.Update
LeanGtk.X11.XdndWire.Update.applied
LeanGtk.X11.XdndWire.Update.client
LeanGtk.X11.XdndWire.Update.completed
LeanGtk.X11.XdndWire.Update.delivery
LeanGtk.X11.XdndWire.Update.mk
LeanGtk.X11.XdndWire.Update.state
LeanGtk.X11.XdndWire.Write
LeanGtk.X11.XdndWire.Write.checked
LeanGtk.X11.XdndWire.Write.client
LeanGtk.X11.XdndWire.Write.mk
LeanGtk.X11.XdndWire.Write.sent
LeanGtk.X11.XdndWire.Write.state
LeanGtk.X11.XdndWire.Write.submitted
LeanGtk.X11.XdndWire.names
```

### `LeanGtk.Core.Affine`

```text
LeanGtk.Aff
LeanGtk.Aff.a
LeanGtk.Aff.apply
LeanGtk.Aff.apply_id
LeanGtk.Aff.apply_injective
LeanGtk.Aff.apply_inv_apply
LeanGtk.Aff.apply_mul
LeanGtk.Aff.apply_rotate
LeanGtk.Aff.apply_scale
LeanGtk.Aff.apply_translate
LeanGtk.Aff.b
LeanGtk.Aff.c
LeanGtk.Aff.d
LeanGtk.Aff.det
LeanGtk.Aff.det_mul
LeanGtk.Aff.det_rotate
LeanGtk.Aff.det_scale
LeanGtk.Aff.det_translate
LeanGtk.Aff.e
LeanGtk.Aff.ext'
LeanGtk.Aff.f
LeanGtk.Aff.id
LeanGtk.Aff.id_mul
LeanGtk.Aff.instInv
LeanGtk.Aff.instMul
LeanGtk.Aff.inv
LeanGtk.Aff.inv?
LeanGtk.Aff.inv?_apply_apply
LeanGtk.Aff.inv?_eq_some
LeanGtk.Aff.inv_apply_apply
LeanGtk.Aff.inv_def
LeanGtk.Aff.inv_mul
LeanGtk.Aff.mk
LeanGtk.Aff.mul
LeanGtk.Aff.mul_assoc
LeanGtk.Aff.mul_def
LeanGtk.Aff.mul_id
LeanGtk.Aff.mul_inv
LeanGtk.Aff.rotate
LeanGtk.Aff.scale
LeanGtk.Aff.translate
LeanGtk.Pt
LeanGtk.Pt.mk
LeanGtk.Pt.ofLen
LeanGtk.Pt.x
LeanGtk.Pt.y
LeanGtk.instDecidableEqAff
LeanGtk.instDecidableEqAff.decEq
LeanGtk.instDecidableEqPt
LeanGtk.instDecidableEqPt.decEq
LeanGtk.instInhabitedAff
LeanGtk.instInhabitedPt
LeanGtk.instReprAff
LeanGtk.instReprAff.repr
LeanGtk.instReprPt
LeanGtk.instReprPt.repr
LeanGtk.«term_≫_»
```

### `LeanGtk.Core.Basic`

```text
LeanGtk.version
LeanGtk.versionString
```

### `LeanGtk.Core.Bytes.Lemmas`

```text
LeanGtk.Bytes.Reader.Agree
LeanGtk.Bytes.Reader.Agree.refl
LeanGtk.Bytes.Reader.SameResult
LeanGtk.Bytes.Reader.Step
LeanGtk.Bytes.Reader.Step.bytes
LeanGtk.Bytes.Reader.Step.mk
LeanGtk.Bytes.Reader.Step.pos
LeanGtk.Bytes.Reader.Step.remaining
LeanGtk.Bytes.Reader.Step.source
LeanGtk.Bytes.Reader.Step.stop
LeanGtk.Bytes.Reader.align_isOk_iff
LeanGtk.Bytes.Reader.align_ok
LeanGtk.Bytes.Reader.byte_agree
LeanGtk.Bytes.Reader.byte_of_extends
LeanGtk.Bytes.Reader.bytesN_isOk_iff
LeanGtk.Bytes.Reader.bytesN_ok
LeanGtk.Bytes.Reader.bytesN_step
LeanGtk.Bytes.Reader.i16be_agree
LeanGtk.Bytes.Reader.i16be_isOk_iff
LeanGtk.Bytes.Reader.i16be_ofBytesAt
LeanGtk.Bytes.Reader.i16be_step
LeanGtk.Bytes.Reader.i16be_write
LeanGtk.Bytes.Reader.i16le_agree
LeanGtk.Bytes.Reader.i16le_isOk_iff
LeanGtk.Bytes.Reader.i16le_ofBytesAt
LeanGtk.Bytes.Reader.i16le_step
LeanGtk.Bytes.Reader.i16le_write
LeanGtk.Bytes.Reader.i32be_agree
LeanGtk.Bytes.Reader.i32be_isOk_iff
LeanGtk.Bytes.Reader.i32be_ofBytesAt
LeanGtk.Bytes.Reader.i32be_step
LeanGtk.Bytes.Reader.i32be_write
LeanGtk.Bytes.Reader.i32le_agree
LeanGtk.Bytes.Reader.i32le_isOk_iff
LeanGtk.Bytes.Reader.i32le_ofBytesAt
LeanGtk.Bytes.Reader.i32le_step
LeanGtk.Bytes.Reader.i32le_write
LeanGtk.Bytes.Reader.i8_agree
LeanGtk.Bytes.Reader.i8_isOk_iff
LeanGtk.Bytes.Reader.i8_ofBytesAt
LeanGtk.Bytes.Reader.i8_step
LeanGtk.Bytes.Reader.i8_write
LeanGtk.Bytes.Reader.join16
LeanGtk.Bytes.Reader.join32
LeanGtk.Bytes.Reader.padTo_spec
LeanGtk.Bytes.Reader.skip_agree
LeanGtk.Bytes.Reader.skip_isOk_iff
LeanGtk.Bytes.Reader.skip_step
LeanGtk.Bytes.Reader.slice_agree
LeanGtk.Bytes.Reader.slice_isOk_iff
LeanGtk.Bytes.Reader.slice_ok
LeanGtk.Bytes.Reader.slice_step
LeanGtk.Bytes.Reader.step_advance
LeanGtk.Bytes.Reader.take_agree
LeanGtk.Bytes.Reader.take_eq_error
LeanGtk.Bytes.Reader.take_isOk_iff
LeanGtk.Bytes.Reader.take_neg
LeanGtk.Bytes.Reader.take_pos
LeanGtk.Bytes.Reader.take_step
LeanGtk.Bytes.Reader.u16be_agree
LeanGtk.Bytes.Reader.u16be_isOk_iff
LeanGtk.Bytes.Reader.u16be_ofBytesAt
LeanGtk.Bytes.Reader.u16be_step
LeanGtk.Bytes.Reader.u16be_write
LeanGtk.Bytes.Reader.u16le_agree
LeanGtk.Bytes.Reader.u16le_isOk_iff
LeanGtk.Bytes.Reader.u16le_ofBytesAt
LeanGtk.Bytes.Reader.u16le_step
LeanGtk.Bytes.Reader.u16le_write
LeanGtk.Bytes.Reader.u32be_agree
LeanGtk.Bytes.Reader.u32be_isOk_iff
LeanGtk.Bytes.Reader.u32be_ofBytesAt
LeanGtk.Bytes.Reader.u32be_step
LeanGtk.Bytes.Reader.u32be_write
LeanGtk.Bytes.Reader.u32le_agree
LeanGtk.Bytes.Reader.u32le_isOk_iff
LeanGtk.Bytes.Reader.u32le_ofBytesAt
LeanGtk.Bytes.Reader.u32le_step
LeanGtk.Bytes.Reader.u32le_write
LeanGtk.Bytes.Reader.u8_agree
LeanGtk.Bytes.Reader.u8_isOk_iff
LeanGtk.Bytes.Reader.u8_ofBytesAt
LeanGtk.Bytes.Reader.u8_step
LeanGtk.Bytes.Reader.u8_write
LeanGtk.Bytes.Writer.Extends
LeanGtk.Bytes.Writer.Extends.refl
LeanGtk.Bytes.Writer.Extends.trans
LeanGtk.Bytes.Writer.align_spec
LeanGtk.Bytes.Writer.append_spec
LeanGtk.Bytes.Writer.extends_i16be
LeanGtk.Bytes.Writer.extends_i16le
LeanGtk.Bytes.Writer.extends_i32be
LeanGtk.Bytes.Writer.extends_i32le
LeanGtk.Bytes.Writer.extends_i8
LeanGtk.Bytes.Writer.extends_u16be
LeanGtk.Bytes.Writer.extends_u16le
LeanGtk.Bytes.Writer.extends_u32be
LeanGtk.Bytes.Writer.extends_u32le
LeanGtk.Bytes.Writer.extends_u8
LeanGtk.Bytes.Writer.getElem?_u8
LeanGtk.Bytes.Writer.size_i16be
LeanGtk.Bytes.Writer.size_i16le
LeanGtk.Bytes.Writer.size_i32be
LeanGtk.Bytes.Writer.size_i32le
LeanGtk.Bytes.Writer.size_i8
LeanGtk.Bytes.Writer.size_u16be
LeanGtk.Bytes.Writer.size_u16le
LeanGtk.Bytes.Writer.size_u32be
LeanGtk.Bytes.Writer.size_u32le
LeanGtk.Bytes.Writer.size_u8
LeanGtk.Bytes.Writer.zeros_spec
LeanGtk.Bytes.getElem?_push
```

### `LeanGtk.Core.Bytes.Reader`

```text
LeanGtk.Bytes.Decoder
LeanGtk.Bytes.Reader
LeanGtk.Bytes.Reader.advance
LeanGtk.Bytes.Reader.align
LeanGtk.Bytes.Reader.atEnd
LeanGtk.Bytes.Reader.be16
LeanGtk.Bytes.Reader.be32
LeanGtk.Bytes.Reader.byte
LeanGtk.Bytes.Reader.bytes
LeanGtk.Bytes.Reader.bytesN
LeanGtk.Bytes.Reader.eof
LeanGtk.Bytes.Reader.expectEnd
LeanGtk.Bytes.Reader.i16be
LeanGtk.Bytes.Reader.i16le
LeanGtk.Bytes.Reader.i32be
LeanGtk.Bytes.Reader.i32le
LeanGtk.Bytes.Reader.i8
LeanGtk.Bytes.Reader.le16
LeanGtk.Bytes.Reader.le32
LeanGtk.Bytes.Reader.mk
LeanGtk.Bytes.Reader.ofBytes
LeanGtk.Bytes.Reader.ofBytesAt
LeanGtk.Bytes.Reader.padTo
LeanGtk.Bytes.Reader.pos
LeanGtk.Bytes.Reader.pos_le_stop
LeanGtk.Bytes.Reader.remaining
LeanGtk.Bytes.Reader.skip
LeanGtk.Bytes.Reader.slice
LeanGtk.Bytes.Reader.source
LeanGtk.Bytes.Reader.stop
LeanGtk.Bytes.Reader.stop_le_size
LeanGtk.Bytes.Reader.sub
LeanGtk.Bytes.Reader.take
LeanGtk.Bytes.Reader.u16be
LeanGtk.Bytes.Reader.u16le
LeanGtk.Bytes.Reader.u32be
LeanGtk.Bytes.Reader.u32le
LeanGtk.Bytes.Reader.u8
```

### `LeanGtk.Core.Bytes.Writer`

```text
LeanGtk.Bytes.Writer
LeanGtk.Bytes.Writer.align
LeanGtk.Bytes.Writer.append
LeanGtk.Bytes.Writer.bytes
LeanGtk.Bytes.Writer.empty
LeanGtk.Bytes.Writer.i16be
LeanGtk.Bytes.Writer.i16le
LeanGtk.Bytes.Writer.i32be
LeanGtk.Bytes.Writer.i32le
LeanGtk.Bytes.Writer.i8
LeanGtk.Bytes.Writer.mk
LeanGtk.Bytes.Writer.padTo
LeanGtk.Bytes.Writer.size
LeanGtk.Bytes.Writer.u16be
LeanGtk.Bytes.Writer.u16le
LeanGtk.Bytes.Writer.u32be
LeanGtk.Bytes.Writer.u32le
LeanGtk.Bytes.Writer.u8
LeanGtk.Bytes.Writer.zeros
```

### `LeanGtk.Core.Color`

```text
LeanGtk.Rgba
LeanGtk.Rgba.a
LeanGtk.Rgba.b
LeanGtk.Rgba.b_le
LeanGtk.Rgba.ext
LeanGtk.Rgba.ext_iff
LeanGtk.Rgba.g
LeanGtk.Rgba.g_le
LeanGtk.Rgba.instDecidableEq
LeanGtk.Rgba.instInhabited
LeanGtk.Rgba.instRepr
LeanGtk.Rgba.instToString
LeanGtk.Rgba.mk
LeanGtk.Rgba.mk?
LeanGtk.Rgba.ofRgb
LeanGtk.Rgba.ofStraight
LeanGtk.Rgba.ofStraight_toStraight
LeanGtk.Rgba.premulChan
LeanGtk.Rgba.premulChan_le
LeanGtk.Rgba.premulChan_opaque
LeanGtk.Rgba.premulChan_toNat
LeanGtk.Rgba.premulChan_unpremulChan
LeanGtk.Rgba.r
LeanGtk.Rgba.r_le
LeanGtk.Rgba.toStraight
LeanGtk.Rgba.toStraight_ofStraight_opaque
LeanGtk.Rgba.transparent
LeanGtk.Rgba.unpremulChan
LeanGtk.Rgba.unpremulChan_opaque
LeanGtk.Straight
LeanGtk.Straight.a
LeanGtk.Straight.b
LeanGtk.Straight.g
LeanGtk.Straight.mk
LeanGtk.Straight.r
LeanGtk.div255
LeanGtk.div255_mono
LeanGtk.div255_mul255
LeanGtk.div255_mul_le
LeanGtk.instDecidableEqStraight
LeanGtk.instDecidableEqStraight.decEq
LeanGtk.instInhabitedStraight
LeanGtk.instReprStraight
LeanGtk.instReprStraight.repr
```

### `LeanGtk.Core.Error`

```text
LeanGtk.Error
LeanGtk.Error.instToString
LeanGtk.Error.invalidArgument
LeanGtk.Error.limitExceeded
LeanGtk.Error.malformed
LeanGtk.Error.notFound
LeanGtk.Error.protocol
LeanGtk.Error.toMessage
LeanGtk.Error.unsupported
LeanGtk.Limits.check
LeanGtk.Limits.check_eq_error
LeanGtk.Limits.check_eq_ok_iff
LeanGtk.Result
LeanGtk.instDecidableEqError
LeanGtk.instDecidableEqError.decEq
LeanGtk.instInhabitedError
LeanGtk.instReprError
LeanGtk.instReprError.repr
```

### `LeanGtk.Core.FileDrop`

```text
LeanGtk.FileDrop.Grant
LeanGtk.FileDrop.Grant.localUri
LeanGtk.FileDrop.Grant.path
LeanGtk.FileDrop.Grant.valid
LeanGtk.FileDrop.Payload
LeanGtk.FileDrop.Payload.bounded
LeanGtk.FileDrop.Payload.count
LeanGtk.FileDrop.Payload.files
LeanGtk.FileDrop.Payload.nonempty
LeanGtk.FileDrop.decode
LeanGtk.FileDrop.instDecidableEqGrant
LeanGtk.FileDrop.instDecidableEqGrant.decEq
LeanGtk.FileDrop.instDecidableEqPayload
LeanGtk.FileDrop.instDecidableEqPayload.decEq
LeanGtk.FileDrop.instReprGrant
LeanGtk.FileDrop.instReprGrant.repr
LeanGtk.FileDrop.instReprPayload
LeanGtk.FileDrop.instReprPayload.repr
LeanGtk.FileDrop.path?
LeanGtk.FileDrop.validPath
```

### `LeanGtk.Core.Fold`

```text
LeanGtk.Fold.array
LeanGtk.Fold.arrayFrom
LeanGtk.Fold.arrayFrom_eq
LeanGtk.Fold.array_eq_foldl
LeanGtk.Fold.array_eq_list_foldl
LeanGtk.Fold.array_induction
LeanGtk.Fold.bytes
LeanGtk.Fold.bytesFrom
LeanGtk.Fold.bytesFrom_eq
LeanGtk.Fold.bytes_eq_list_foldl
LeanGtk.Fold.bytes_induction
LeanGtk.Fold.range
LeanGtk.Fold.range_eq_list_foldl
LeanGtk.Fold.range_ge
LeanGtk.Fold.range_induction
LeanGtk.Fold.range_lt
```

### `LeanGtk.Core.Geom`

```text
LeanGtk.Coord
LeanGtk.Coord.decLe
LeanGtk.Coord.decLt
LeanGtk.Coord.eq_iff
LeanGtk.Coord.key
LeanGtk.Coord.key_add
LeanGtk.Coord.key_inj
LeanGtk.Coord.key_max
LeanGtk.Coord.key_min
LeanGtk.Coord.key_ofKey
LeanGtk.Coord.key_sub
LeanGtk.Coord.key_zero
LeanGtk.Coord.le_iff
LeanGtk.Coord.lt_iff
LeanGtk.Coord.mk
LeanGtk.Coord.ofKey
LeanGtk.GInsets
LeanGtk.GInsets.Nonneg
LeanGtk.GInsets.bottom
LeanGtk.GInsets.left
LeanGtk.GInsets.mk
LeanGtk.GInsets.right
LeanGtk.GInsets.top
LeanGtk.GInsets.uniform
LeanGtk.GInsets.zero
LeanGtk.GPoint
LeanGtk.GPoint.add_x
LeanGtk.GPoint.add_y
LeanGtk.GPoint.mk
LeanGtk.GPoint.sub_x
LeanGtk.GPoint.sub_y
LeanGtk.GPoint.x
LeanGtk.GPoint.y
LeanGtk.GRect
LeanGtk.GRect.IsEmpty
LeanGtk.GRect.IsNormal
LeanGtk.GRect.Subset
LeanGtk.GRect.contains
LeanGtk.GRect.contains_inset
LeanGtk.GRect.contains_inter
LeanGtk.GRect.contains_normalize
LeanGtk.GRect.contains_translate
LeanGtk.GRect.contains_translate_iff
LeanGtk.GRect.empty
LeanGtk.GRect.empty_isEmpty
LeanGtk.GRect.eq_of_contains_iff
LeanGtk.GRect.ext_key
LeanGtk.GRect.height
LeanGtk.GRect.hull
LeanGtk.GRect.hullRaw
LeanGtk.GRect.hull_isNormal
LeanGtk.GRect.hull_subset
LeanGtk.GRect.inset
LeanGtk.GRect.inset_subset
LeanGtk.GRect.instDecidableContains
LeanGtk.GRect.instDecidableIsEmpty
LeanGtk.GRect.instHasSubset
LeanGtk.GRect.instInter
LeanGtk.GRect.instUnion
LeanGtk.GRect.inter
LeanGtk.GRect.interRaw
LeanGtk.GRect.inter_assoc
LeanGtk.GRect.inter_comm
LeanGtk.GRect.inter_def
LeanGtk.GRect.inter_eq_empty
LeanGtk.GRect.inter_isNormal
LeanGtk.GRect.inter_self
LeanGtk.GRect.inter_self_of_isNormal
LeanGtk.GRect.isEmpty_iff
LeanGtk.GRect.isEmpty_translate
LeanGtk.GRect.mk
LeanGtk.GRect.normalize
LeanGtk.GRect.normalize_isNormal
LeanGtk.GRect.normalize_of_isEmpty
LeanGtk.GRect.normalize_of_isNormal
LeanGtk.GRect.normalize_of_not_isEmpty
LeanGtk.GRect.not_contains_empty
LeanGtk.GRect.ofOriginSize
LeanGtk.GRect.origin
LeanGtk.GRect.size
LeanGtk.GRect.subset_def
LeanGtk.GRect.subset_hull_left
LeanGtk.GRect.subset_hull_right
LeanGtk.GRect.translate
LeanGtk.GRect.union_def
LeanGtk.GRect.width
LeanGtk.GRect.x0
LeanGtk.GRect.x1
LeanGtk.GRect.y0
LeanGtk.GRect.y1
LeanGtk.GSize
LeanGtk.GSize.h
LeanGtk.GSize.mk
LeanGtk.GSize.w
LeanGtk.IInsets
LeanGtk.IPoint
LeanGtk.IRect
LeanGtk.ISize
LeanGtk.Insets
LeanGtk.Point
LeanGtk.Rect
LeanGtk.Size
LeanGtk.instAddGPoint
LeanGtk.instCoordInt
LeanGtk.instCoordLen
LeanGtk.instDecidableEqGInsets
LeanGtk.instDecidableEqGInsets.decEq
LeanGtk.instDecidableEqGPoint
LeanGtk.instDecidableEqGPoint.decEq
LeanGtk.instDecidableEqGRect
LeanGtk.instDecidableEqGRect.decEq
LeanGtk.instDecidableEqGSize
LeanGtk.instDecidableEqGSize.decEq
LeanGtk.instInhabitedGInsets
LeanGtk.instInhabitedGPoint
LeanGtk.instInhabitedGRect
LeanGtk.instInhabitedGSize
LeanGtk.instReprGInsets
LeanGtk.instReprGInsets.repr
LeanGtk.instReprGPoint
LeanGtk.instReprGPoint.repr
LeanGtk.instReprGRect
LeanGtk.instReprGRect.repr
LeanGtk.instReprGSize
LeanGtk.instReprGSize.repr
LeanGtk.instSubGPoint
LeanGtk.tacticCoord_omega_
```

### `LeanGtk.Core.Lawful`

```text
LeanGtk.LawfulLens
LeanGtk.LawfulLens.get_set
LeanGtk.LawfulLens.mk
LeanGtk.LawfulLens.set_get
LeanGtk.LawfulLens.set_set
LeanGtk.Lens
LeanGtk.Lens.comp
LeanGtk.Lens.comp_assoc
LeanGtk.Lens.comp_id
LeanGtk.Lens.fst
LeanGtk.Lens.get
LeanGtk.Lens.get_modify
LeanGtk.Lens.id
LeanGtk.Lens.id_comp
LeanGtk.Lens.lawful_comp
LeanGtk.Lens.lawful_fst
LeanGtk.Lens.lawful_id
LeanGtk.Lens.lawful_snd
LeanGtk.Lens.mk
LeanGtk.Lens.modify
LeanGtk.Lens.modify_id
LeanGtk.Lens.modify_modify
LeanGtk.Lens.set
LeanGtk.Lens.snd
LeanGtk.Monotone
LeanGtk.Monotone.add_right_nat
LeanGtk.Monotone.comp
LeanGtk.Monotone.const
LeanGtk.Monotone.const_nat
LeanGtk.Monotone.id
LeanGtk.Monotone.max_nat
LeanGtk.Monotone.min_nat
LeanGtk.Monotone.sub_right_nat
```

### `LeanGtk.Core.Len`

```text
LeanGtk.Len
LeanGtk.Len.instAdd
LeanGtk.Len.instDecidableLe
LeanGtk.Len.instDecidableLt
LeanGtk.Len.instHMulInt
LeanGtk.Len.instLE
LeanGtk.Len.instLT
LeanGtk.Len.instMax
LeanGtk.Len.instMin
LeanGtk.Len.instNeg
LeanGtk.Len.instOfNat
LeanGtk.Len.instOfScientific
LeanGtk.Len.instSub
LeanGtk.Len.instToString
LeanGtk.Len.instZero
LeanGtk.Len.le_iff
LeanGtk.Len.le_iff_toRat_le
LeanGtk.Len.lt_iff
LeanGtk.Len.mk
LeanGtk.Len.ofPx
LeanGtk.Len.ofRat
LeanGtk.Len.ofRat_error
LeanGtk.Len.ofRat_toRat
LeanGtk.Len.toRat
LeanGtk.Len.toRat_add
LeanGtk.Len.toRat_inj
LeanGtk.Len.toRat_neg
LeanGtk.Len.toRat_ofPx
LeanGtk.Len.toRat_smul
LeanGtk.Len.toRat_sub
LeanGtk.Len.toString
LeanGtk.Len.units
LeanGtk.Len.unitsPerPx
LeanGtk.Len.units_add
LeanGtk.Len.units_neg
LeanGtk.Len.units_smul
LeanGtk.Len.units_sub
LeanGtk.instDecidableEqLen
LeanGtk.instDecidableEqLen.decEq
LeanGtk.instHashableLen
LeanGtk.instHashableLen.hash
LeanGtk.instInhabitedLen
LeanGtk.instOrdLen
LeanGtk.instOrdLen.ord
LeanGtk.instReprLen
LeanGtk.instReprLen.repr
LeanGtk.roundHalf
LeanGtk.roundHalf_add_int
LeanGtk.roundHalf_eq_iff
LeanGtk.roundHalf_error
LeanGtk.roundHalf_intCast
LeanGtk.roundHalf_mono
```

### `LeanGtk.Core.Limits`

```text
LeanGtk.LimitKind
LeanGtk.LimitKind.activationWindow
LeanGtk.LimitKind.all
LeanGtk.LimitKind.all_nodup
LeanGtk.LimitKind.animDuration
LeanGtk.LimitKind.arcSegCap
LeanGtk.LimitKind.children
LeanGtk.LimitKind.clipboard
LeanGtk.LimitKind.coordLimit
LeanGtk.LimitKind.curveSegCap
LeanGtk.LimitKind.describe
LeanGtk.LimitKind.displayReply
LeanGtk.LimitKind.eventQueue
LeanGtk.LimitKind.fontBytes
LeanGtk.LimitKind.glyphDepth
LeanGtk.LimitKind.glyphPoints
LeanGtk.LimitKind.imageSide
LeanGtk.LimitKind.instToString
LeanGtk.LimitKind.maxDashSteps
LeanGtk.LimitKind.mem_all
LeanGtk.LimitKind.msgsPerFrame
LeanGtk.LimitKind.nodes
LeanGtk.LimitKind.paragraphBytes
LeanGtk.LimitKind.rasterTol
LeanGtk.LimitKind.secureDelay
LeanGtk.LimitKind.side
LeanGtk.LimitKind.springSettle
LeanGtk.LimitKind.treeDepth
LeanGtk.LimitKind.undo
LeanGtk.LimitKind.vSamples
LeanGtk.Limits
LeanGtk.Limits.WellFormed
LeanGtk.Limits.WellFormed.get_pos
LeanGtk.Limits.activationWindow
LeanGtk.Limits.animDuration
LeanGtk.Limits.arcSegCap
LeanGtk.Limits.children
LeanGtk.Limits.clipboard
LeanGtk.Limits.coordLimit
LeanGtk.Limits.curveSegCap
LeanGtk.Limits.default
LeanGtk.Limits.default_wellFormed
LeanGtk.Limits.displayReply
LeanGtk.Limits.eventQueue
LeanGtk.Limits.fontBytes
LeanGtk.Limits.get
LeanGtk.Limits.glyphDepth
LeanGtk.Limits.glyphPoints
LeanGtk.Limits.imageSide
LeanGtk.Limits.instDecidableWellFormed
LeanGtk.Limits.instInhabited
LeanGtk.Limits.maxDashSteps
LeanGtk.Limits.mk
LeanGtk.Limits.msgsPerFrame
LeanGtk.Limits.nodes
LeanGtk.Limits.paragraphBytes
LeanGtk.Limits.rasterTol
LeanGtk.Limits.secureDelay
LeanGtk.Limits.side
LeanGtk.Limits.springSettle
LeanGtk.Limits.treeDepth
LeanGtk.Limits.undo
LeanGtk.Limits.vSamples
LeanGtk.Limits.wellFormed_iff
LeanGtk.instDecidableEqLimitKind
LeanGtk.instDecidableEqLimits
LeanGtk.instDecidableEqLimits.decEq
LeanGtk.instInhabitedLimitKind
LeanGtk.instReprLimitKind
LeanGtk.instReprLimitKind.repr
LeanGtk.instReprLimits
LeanGtk.instReprLimits.repr
```

### `LeanGtk.Core.Region`

```text
LeanGtk.GRect.contains_sub
LeanGtk.GRect.exists_filter_nonempty
LeanGtk.GRect.sub
LeanGtk.GRegion
LeanGtk.GRegion.bounds
LeanGtk.GRegion.contains
LeanGtk.GRegion.contains_bounds
LeanGtk.GRegion.contains_cut
LeanGtk.GRegion.contains_diff
LeanGtk.GRegion.contains_foldl_cut
LeanGtk.GRegion.contains_inter
LeanGtk.GRegion.contains_ofRect
LeanGtk.GRegion.contains_translate
LeanGtk.GRegion.contains_union
LeanGtk.GRegion.cut
LeanGtk.GRegion.diff
LeanGtk.GRegion.empty
LeanGtk.GRegion.instDecidableContains
LeanGtk.GRegion.instInter
LeanGtk.GRegion.instSDiff
LeanGtk.GRegion.instUnion
LeanGtk.GRegion.inter
LeanGtk.GRegion.inter_def
LeanGtk.GRegion.isEmpty
LeanGtk.GRegion.isEmpty_iff
LeanGtk.GRegion.mk
LeanGtk.GRegion.not_contains_empty
LeanGtk.GRegion.ofRect
LeanGtk.GRegion.rects
LeanGtk.GRegion.sdiff_def
LeanGtk.GRegion.translate
LeanGtk.GRegion.union
LeanGtk.GRegion.union_def
LeanGtk.IRegion
LeanGtk.Region
LeanGtk.instDecidableEqGRegion
LeanGtk.instDecidableEqGRegion.decEq
LeanGtk.instInhabitedGRegion
LeanGtk.instReprGRegion
LeanGtk.instReprGRegion.repr
```

### `LeanGtk.Core.Scale`

```text
LeanGtk.Scale
LeanGtk.Scale.edge
LeanGtk.Scale.edge_mono
LeanGtk.Scale.ext
LeanGtk.Scale.factor
LeanGtk.Scale.instDecidableEq
LeanGtk.Scale.instInhabited
LeanGtk.Scale.instToString
LeanGtk.Scale.mk
LeanGtk.Scale.ofRat?
LeanGtk.Scale.one
LeanGtk.Scale.pos
LeanGtk.Scale.toDevicePx
LeanGtk.Scale.toDevicePx_mono
LeanGtk.Scale.toSubpx
LeanGtk.Scale.toSubpxExact
LeanGtk.Scale.toSubpx_error
LeanGtk.Scale.toSubpx_mono
LeanGtk.snap
LeanGtk.snap_add_int
LeanGtk.snap_adjacent_cover
LeanGtk.snap_adjacent_disjoint
LeanGtk.snap_mono
LeanGtk.subpxPerPx
```

### `LeanGtk.Core.Storable`

```text
LeanGtk.Storable
LeanGtk.Storable.decode
LeanGtk.Storable.decodeField
LeanGtk.Storable.decodeList
LeanGtk.Storable.decodeList_map_encode
LeanGtk.Storable.decode_encode
LeanGtk.Storable.encode
LeanGtk.Storable.mk
LeanGtk.instStorableArray
LeanGtk.instStorableBool
LeanGtk.instStorableByteArray
LeanGtk.instStorableInt
LeanGtk.instStorableList
LeanGtk.instStorableNat
LeanGtk.instStorableOption
LeanGtk.instStorableProd
LeanGtk.instStorableString
LeanGtk.instStorableUnit
```

### `LeanGtk.Core.Value`

```text
LeanGtk.Value
LeanGtk.Value.bool
LeanGtk.Value.bytes
LeanGtk.Value.decEq
LeanGtk.Value.decEqFields
LeanGtk.Value.decEqList
LeanGtk.Value.field?
LeanGtk.Value.fieldsText
LeanGtk.Value.instDecidableEq
LeanGtk.Value.instRepr
LeanGtk.Value.int
LeanGtk.Value.kind
LeanGtk.Value.list
LeanGtk.Value.listText
LeanGtk.Value.record
LeanGtk.Value.string
LeanGtk.Value.tag
LeanGtk.Value.toText
LeanGtk.Value.unit
LeanGtk.Value.variant
LeanGtk.instInhabitedValue
```

### `LeanGtk.Dev.Preview`

```text
LeanGtk.Preview.Initial
LeanGtk.Preview.Initial.mk
LeanGtk.Preview.Initial.retain
LeanGtk.Preview.dataUrl
LeanGtk.Preview.instInitial
LeanGtk.Preview.instInitialLocalMsg
LeanGtk.Preview.instInitialUnit
LeanGtk.Preview.loadFonts
LeanGtk.Preview.png
LeanGtk.Preview.present
LeanGtk.Preview.surface
LeanGtk.Preview.widget
LeanGtk.Preview.«command#preview_»
```

### `LeanGtk.Dev.Stateful`

```text
LeanGtk.elabStateful
LeanGtk.statefulTerm
```

### `LeanGtk.Dev.StorableDerive`

```text
LeanGtk.StorableDerive.ctorTag
LeanGtk.StorableDerive.handler
LeanGtk.StorableDerive.mkCmds
LeanGtk.StorableDerive.mkEnumCmds
LeanGtk.StorableDerive.mkStructCmds
```

### `LeanGtk.Dev.ViewMacros`

```text
LeanGtk.«termBind%_»
```

### `LeanGtk.Driver.App`

```text
LeanGtk.App.run
```

### `LeanGtk.Driver.Assets`

```text
LeanGtk.Driver.FontAsset.bytes
```

### `LeanGtk.Driver.Display`

```text
LeanGtk.Driver.credentials
```

### `LeanGtk.Driver.Fonts`

```text
LeanGtk.Driver.fontCatalog
LeanGtk.Driver.startupFonts
```

### `LeanGtk.Driver.Mac`

```text
LeanGtk.Driver.Mac.run
```

### `LeanGtk.Driver.Posix`

```text
LeanGtk.Driver.Posix.Socket
LeanGtk.Driver.Posix.Socket.close
LeanGtk.Driver.Posix.Socket.poll
LeanGtk.Driver.Posix.Socket.pollPair
LeanGtk.Driver.Posix.Socket.read
LeanGtk.Driver.Posix.Socket.write
LeanGtk.Driver.Posix.Socket.writeChecked
LeanGtk.Driver.Posix.connect
LeanGtk.Driver.Posix.now
LeanGtk.Driver.Posix.withBus
LeanGtk.Driver.Posix.withOptionalBus
LeanGtk.Driver.Posix.withSocket
```

### `LeanGtk.Driver.Run`

```text
LeanGtk.Driver.run
LeanGtk.Driver.runWithBus
LeanGtk.Driver.runWithIBus
LeanGtk.Driver.runWithPortals
```

### `LeanGtk.Driver.Wayland`

```text
LeanGtk.Driver.Wayland.run
```

### `LeanGtk.Driver.Worker`

```text
LeanGtk.Driver.checked
LeanGtk.Driver.drive
LeanGtk.Driver.jobOps
```

### `LeanGtk.Event.Check`

```text
LeanGtk.Event.Check.focus
LeanGtk.Event.Check.liveGrab
LeanGtk.Event.Check.pairing
LeanGtk.Event.Check.validation
```

### `LeanGtk.Event.Compose`

```text
LeanGtk.Compose.Batch
LeanGtk.Compose.Batch.apply
LeanGtk.Compose.Batch.events
LeanGtk.Compose.Batch.mk
LeanGtk.Compose.Batch.state
LeanGtk.Compose.Decision
LeanGtk.Compose.Decision.beginEdit
LeanGtk.Compose.Decision.cancel
LeanGtk.Compose.Decision.commit
LeanGtk.Compose.Decision.emit
LeanGtk.Compose.Decision.hold
LeanGtk.Compose.Decision.pass
LeanGtk.Compose.State
LeanGtk.Compose.State.commit_edit
LeanGtk.Compose.State.commit_once
LeanGtk.Compose.State.decideKey
LeanGtk.Compose.State.feed
LeanGtk.Compose.State.idle
LeanGtk.Compose.State.multi
LeanGtk.Compose.State.prefixKey
LeanGtk.Compose.State.release
LeanGtk.Compose.State.reset
LeanGtk.Compose.instDecidableEqBatch
LeanGtk.Compose.instDecidableEqBatch.decEq
LeanGtk.Compose.instDecidableEqDecision
LeanGtk.Compose.instDecidableEqDecision.decEq
LeanGtk.Compose.instDecidableEqState
LeanGtk.Compose.instDecidableEqState.decEq
LeanGtk.Compose.instInhabitedState
LeanGtk.Compose.instReprBatch
LeanGtk.Compose.instReprBatch.repr
LeanGtk.Compose.instReprDecision
LeanGtk.Compose.instReprDecision.repr
LeanGtk.Compose.instReprState
LeanGtk.Compose.instReprState.repr
LeanGtk.Compose.leader
LeanGtk.Compose.lookup
```

### `LeanGtk.Event.Dispatch`

```text
LeanGtk.EventDispatch.Call
LeanGtk.EventDispatch.Call.mk
LeanGtk.EventDispatch.Call.reply
LeanGtk.EventDispatch.Call.slot
LeanGtk.EventDispatch.Handler
LeanGtk.EventDispatch.Phase
LeanGtk.EventDispatch.Phase.bubble
LeanGtk.EventDispatch.Phase.capture
LeanGtk.EventDispatch.Reply
LeanGtk.EventDispatch.Reply.animation
LeanGtk.EventDispatch.Reply.consumed
LeanGtk.EventDispatch.Reply.emission
LeanGtk.EventDispatch.Reply.message
LeanGtk.EventDispatch.Reply.mk
LeanGtk.EventDispatch.Runs
LeanGtk.EventDispatch.Runs.done
LeanGtk.EventDispatch.Runs.more
LeanGtk.EventDispatch.Runs.prefix
LeanGtk.EventDispatch.Runs.stop
LeanGtk.EventDispatch.Signal
LeanGtk.EventDispatch.Signal.cancel
LeanGtk.EventDispatch.Signal.changed
LeanGtk.EventDispatch.Signal.chord
LeanGtk.EventDispatch.Signal.down
LeanGtk.EventDispatch.Signal.hover
LeanGtk.EventDispatch.Signal.input
LeanGtk.EventDispatch.Signal.up
LeanGtk.EventDispatch.Slot
LeanGtk.EventDispatch.Slot.key
LeanGtk.EventDispatch.Slot.mk
LeanGtk.EventDispatch.Slot.node
LeanGtk.EventDispatch.Slot.phase
LeanGtk.EventDispatch.adjust
LeanGtk.EventDispatch.adjustPoint
LeanGtk.EventDispatch.bounded
LeanGtk.EventDispatch.controls
LeanGtk.EventDispatch.emission_messages
LeanGtk.EventDispatch.emissions
LeanGtk.EventDispatch.instDecidableEqPhase
LeanGtk.EventDispatch.instDecidableEqSignal
LeanGtk.EventDispatch.instDecidableEqSignal.decEq
LeanGtk.EventDispatch.instReprPhase
LeanGtk.EventDispatch.instReprPhase.repr
LeanGtk.EventDispatch.instReprSignal
LeanGtk.EventDispatch.instReprSignal.repr
LeanGtk.EventDispatch.keyAdjustment
LeanGtk.EventDispatch.key_parity
LeanGtk.EventDispatch.messages
LeanGtk.EventDispatch.plan
LeanGtk.EventDispatch.press
LeanGtk.EventDispatch.run
LeanGtk.EventDispatch.runs
LeanGtk.EventDispatch.soundPath
LeanGtk.EventDispatch.soundPath_of_distinct
LeanGtk.EventDispatch.tap_animation
LeanGtk.EventDispatch.tap_parity
LeanGtk.EventDispatch.target_emission
LeanGtk.EventDispatch.target_message
LeanGtk.EventDispatch.widget
LeanGtk.EventDispatch.widgetReply
```

### `LeanGtk.Event.DragDrop`

```text
LeanGtk.DragDrop.Accept
LeanGtk.DragDrop.Drop
LeanGtk.DragDrop.Drop.mk
LeanGtk.DragDrop.Drop.payload
LeanGtk.DragDrop.Drop.position
LeanGtk.DragDrop.Drop.source
LeanGtk.DragDrop.Drop.target
LeanGtk.DragDrop.Format
LeanGtk.DragDrop.Format.files
LeanGtk.DragDrop.Format.text
LeanGtk.DragDrop.Payload
LeanGtk.DragDrop.Payload.bounded
LeanGtk.DragDrop.Payload.check
LeanGtk.DragDrop.Payload.decode
LeanGtk.DragDrop.Payload.mk
LeanGtk.DragDrop.Payload.text
LeanGtk.DragDrop.Payload.valid
LeanGtk.DragDrop.Pending
LeanGtk.DragDrop.Pending.mk
LeanGtk.DragDrop.Pending.payload
LeanGtk.DragDrop.Pending.source
LeanGtk.DragDrop.State
LeanGtk.DragDrop.completed
LeanGtk.DragDrop.front
LeanGtk.DragDrop.instDecidableEqDrop
LeanGtk.DragDrop.instDecidableEqDrop.decEq
LeanGtk.DragDrop.instDecidableEqFormat
LeanGtk.DragDrop.instDecidableEqPayload
LeanGtk.DragDrop.instDecidableEqPayload.decEq
LeanGtk.DragDrop.instDecidableEqPending
LeanGtk.DragDrop.instDecidableEqPending.decEq
LeanGtk.DragDrop.instReprDrop
LeanGtk.DragDrop.instReprDrop.repr
LeanGtk.DragDrop.instReprFormat
LeanGtk.DragDrop.instReprFormat.repr
LeanGtk.DragDrop.instReprPayload
LeanGtk.DragDrop.instReprPayload.repr
LeanGtk.DragDrop.instReprPending
LeanGtk.DragDrop.instReprPending.repr
LeanGtk.DragDrop.live
LeanGtk.DragDrop.repair
LeanGtk.DragDrop.start
LeanGtk.DragDrop.step
LeanGtk.DragDrop.targetAt
LeanGtk.DragDrop.targetAt_some
```

### `LeanGtk.Event.EditorInput`

```text
LeanGtk.EditorInput.State
LeanGtk.EditorInput.State.buffer
LeanGtk.EditorInput.State.cancel_run
LeanGtk.EditorInput.State.change?
LeanGtk.EditorInput.State.command
LeanGtk.EditorInput.State.command_ok
LeanGtk.EditorInput.State.commit
LeanGtk.EditorInput.State.commit_ok
LeanGtk.EditorInput.State.compose
LeanGtk.EditorInput.State.composed
LeanGtk.EditorInput.State.drag
LeanGtk.EditorInput.State.edits
LeanGtk.EditorInput.State.handle
LeanGtk.EditorInput.State.key
LeanGtk.EditorInput.State.layout
LeanGtk.EditorInput.State.mk
LeanGtk.EditorInput.State.preedit
LeanGtk.EditorInput.State.preedit_ok
LeanGtk.EditorInput.State.present
LeanGtk.EditorInput.State.previous
LeanGtk.EditorInput.State.reserved
LeanGtk.EditorInput.State.reset
LeanGtk.EditorInput.State.run
LeanGtk.EditorInput.State.run_buffer
LeanGtk.EditorInput.State.scroll
LeanGtk.EditorInput.State.start
LeanGtk.EditorInput.State.sync
LeanGtk.EditorInput.State.text
LeanGtk.EditorInput.State.typing
```

### `LeanGtk.Event.FileDrop`

```text
LeanGtk.FileDrop.Drop
LeanGtk.FileDrop.Drop.mk
LeanGtk.FileDrop.Drop.payload
LeanGtk.FileDrop.Drop.position
LeanGtk.FileDrop.Drop.target
LeanGtk.FileDrop.instDecidableEqDrop
LeanGtk.FileDrop.instDecidableEqDrop.decEq
LeanGtk.FileDrop.instReprDrop
LeanGtk.FileDrop.instReprDrop.repr
LeanGtk.FileDrop.targetAt
```

### `LeanGtk.Event.Focus`

```text
LeanGtk.Focus.Entry
LeanGtk.Focus.Entry.eligible
LeanGtk.Focus.Entry.enabled
LeanGtk.Focus.Entry.focusable
LeanGtk.Focus.Entry.id
LeanGtk.Focus.Entry.mk
LeanGtk.Focus.Entry.visible
LeanGtk.Focus.Scope
LeanGtk.Focus.Scope.Valid
LeanGtk.Focus.Scope.enters
LeanGtk.Focus.Scope.entries
LeanGtk.Focus.Scope.exactOrder
LeanGtk.Focus.Scope.inverses
LeanGtk.Focus.Scope.mem_ofTree
LeanGtk.Focus.Scope.mk
LeanGtk.Focus.Scope.nodup
LeanGtk.Focus.Scope.ofEntries
LeanGtk.Focus.Scope.ofTree
LeanGtk.Focus.Scope.order
LeanGtk.Focus.Scope.reaches
LeanGtk.Focus.Scope.repair
LeanGtk.Focus.Scope.repair_some
LeanGtk.Focus.Scope.request
LeanGtk.Focus.Scope.steps_at
LeanGtk.Focus.Scope.tabNext
LeanGtk.Focus.Scope.tabPrev
LeanGtk.Focus.Scope.tabSteps
LeanGtk.Focus.Scope.valid_next
LeanGtk.Focus.Scope.valid_prev
LeanGtk.Focus.State
LeanGtk.Focus.defaultFocusable
LeanGtk.Focus.nodes
```

### `LeanGtk.Event.Gesture.Arena`

```text
LeanGtk.Gesture.Arena.Bid
LeanGtk.Gesture.Arena.Bid.mk
LeanGtk.Gesture.Arena.Bid.next
LeanGtk.Gesture.Arena.Bid.signal
LeanGtk.Gesture.Arena.Bid.slot
LeanGtk.Gesture.Arena.Delivery
LeanGtk.Gesture.Arena.Delivery.mk
LeanGtk.Gesture.Arena.Delivery.signal
LeanGtk.Gesture.Arena.Delivery.slot
LeanGtk.Gesture.Arena.Input
LeanGtk.Gesture.Arena.Machine
LeanGtk.Gesture.Arena.Machine.advance
LeanGtk.Gesture.Arena.Machine.drag
LeanGtk.Gesture.Arena.Machine.hover
LeanGtk.Gesture.Arena.Machine.outcome
LeanGtk.Gesture.Arena.Machine.press
LeanGtk.Gesture.Arena.Recognizer
LeanGtk.Gesture.Arena.Recognizer.drag
LeanGtk.Gesture.Arena.Recognizer.hover
LeanGtk.Gesture.Arena.Recognizer.press
LeanGtk.Gesture.Arena.Signal
LeanGtk.Gesture.Arena.Signal.drag
LeanGtk.Gesture.Arena.Signal.hover
LeanGtk.Gesture.Arena.Signal.press
LeanGtk.Gesture.Arena.State
LeanGtk.Gesture.Arena.State.done
LeanGtk.Gesture.Arena.State.owned
LeanGtk.Gesture.Arena.State.racing
LeanGtk.Gesture.Arena.State.winner
LeanGtk.Gesture.Arena.Trace
LeanGtk.Gesture.Arena.Trace.mk
LeanGtk.Gesture.Arena.Trace.outputs
LeanGtk.Gesture.Arena.Trace.push
LeanGtk.Gesture.Arena.Trace.state
LeanGtk.Gesture.Arena.bids
LeanGtk.Gesture.Arena.choose
LeanGtk.Gesture.Arena.delivery
LeanGtk.Gesture.Arena.exclusive
LeanGtk.Gesture.Arena.finish
LeanGtk.Gesture.Arena.instDecidableEqDelivery
LeanGtk.Gesture.Arena.instDecidableEqDelivery.decEq
LeanGtk.Gesture.Arena.instDecidableEqMachine
LeanGtk.Gesture.Arena.instDecidableEqMachine.decEq
LeanGtk.Gesture.Arena.instDecidableEqRecognizer
LeanGtk.Gesture.Arena.instDecidableEqRecognizer.decEq
LeanGtk.Gesture.Arena.instDecidableEqSignal
LeanGtk.Gesture.Arena.instDecidableEqSignal.decEq
LeanGtk.Gesture.Arena.instDecidableEqState
LeanGtk.Gesture.Arena.instDecidableEqState.decEq
LeanGtk.Gesture.Arena.instDecidableEqTrace
LeanGtk.Gesture.Arena.instDecidableEqTrace.decEq
LeanGtk.Gesture.Arena.instReprDelivery
LeanGtk.Gesture.Arena.instReprDelivery.repr
LeanGtk.Gesture.Arena.instReprMachine
LeanGtk.Gesture.Arena.instReprMachine.repr
LeanGtk.Gesture.Arena.instReprRecognizer
LeanGtk.Gesture.Arena.instReprRecognizer.repr
LeanGtk.Gesture.Arena.instReprSignal
LeanGtk.Gesture.Arena.instReprSignal.repr
LeanGtk.Gesture.Arena.instReprState
LeanGtk.Gesture.Arena.instReprState.repr
LeanGtk.Gesture.Arena.instReprTrace
LeanGtk.Gesture.Arena.instReprTrace.repr
LeanGtk.Gesture.Arena.retain
LeanGtk.Gesture.Arena.run
LeanGtk.Gesture.Arena.stable
LeanGtk.Gesture.Arena.start
LeanGtk.Gesture.Arena.step
```

### `LeanGtk.Event.Gesture.Drag`

```text
LeanGtk.Gesture.Drag.Input
LeanGtk.Gesture.Drag.Input.cancel
LeanGtk.Gesture.Drag.Input.event
LeanGtk.Gesture.Drag.Input.finish
LeanGtk.Gesture.Drag.Output
LeanGtk.Gesture.Drag.Output.began
LeanGtk.Gesture.Drag.Output.cancelled
LeanGtk.Gesture.Drag.Output.changed
LeanGtk.Gesture.Drag.Output.delta
LeanGtk.Gesture.Drag.Output.ended
LeanGtk.Gesture.Drag.Output.failed
LeanGtk.Gesture.Drag.Output.quiet
LeanGtk.Gesture.Drag.Phase
LeanGtk.Gesture.Drag.Phase.Terminal
LeanGtk.Gesture.Drag.Phase.cancelled
LeanGtk.Gesture.Drag.Phase.ended
LeanGtk.Gesture.Drag.Phase.failed
LeanGtk.Gesture.Drag.Phase.tracking
LeanGtk.Gesture.Drag.Phase.waiting
LeanGtk.Gesture.Drag.State
LeanGtk.Gesture.Drag.State.Valid
LeanGtk.Gesture.Drag.State.button
LeanGtk.Gesture.Drag.State.current
LeanGtk.Gesture.Drag.State.displacement
LeanGtk.Gesture.Drag.State.mk
LeanGtk.Gesture.Drag.State.phase
LeanGtk.Gesture.Drag.State.start
LeanGtk.Gesture.Drag.Trace
LeanGtk.Gesture.Drag.Trace.mk
LeanGtk.Gesture.Drag.Trace.outputs
LeanGtk.Gesture.Drag.Trace.push
LeanGtk.Gesture.Drag.Trace.state
LeanGtk.Gesture.Drag.Trace.total
LeanGtk.Gesture.Drag.cancel
LeanGtk.Gesture.Drag.displacement
LeanGtk.Gesture.Drag.finish
LeanGtk.Gesture.Drag.instDecidableEqInput
LeanGtk.Gesture.Drag.instDecidableEqInput.decEq
LeanGtk.Gesture.Drag.instDecidableEqOutput
LeanGtk.Gesture.Drag.instDecidableEqOutput.decEq
LeanGtk.Gesture.Drag.instDecidableEqPhase
LeanGtk.Gesture.Drag.instDecidableEqState
LeanGtk.Gesture.Drag.instDecidableEqState.decEq
LeanGtk.Gesture.Drag.instInhabitedInput
LeanGtk.Gesture.Drag.instInhabitedOutput
LeanGtk.Gesture.Drag.instInhabitedPhase
LeanGtk.Gesture.Drag.instInhabitedState
LeanGtk.Gesture.Drag.instInhabitedTrace
LeanGtk.Gesture.Drag.instReprInput
LeanGtk.Gesture.Drag.instReprInput.repr
LeanGtk.Gesture.Drag.instReprOutput
LeanGtk.Gesture.Drag.instReprOutput.repr
LeanGtk.Gesture.Drag.instReprPhase
LeanGtk.Gesture.Drag.instReprPhase.repr
LeanGtk.Gesture.Drag.instReprState
LeanGtk.Gesture.Drag.instReprState.repr
LeanGtk.Gesture.Drag.instReprTrace
LeanGtk.Gesture.Drag.instReprTrace.repr
LeanGtk.Gesture.Drag.run
LeanGtk.Gesture.Drag.step
LeanGtk.Gesture.Drag.terminal
LeanGtk.Gesture.Hover.Output
LeanGtk.Gesture.Hover.Output.cancelled
LeanGtk.Gesture.Hover.Output.ended
LeanGtk.Gesture.Hover.Output.entered
LeanGtk.Gesture.Hover.Output.failed
LeanGtk.Gesture.Hover.Output.moved
LeanGtk.Gesture.Hover.Output.quiet
LeanGtk.Gesture.Hover.State
LeanGtk.Gesture.Hover.State.current
LeanGtk.Gesture.Hover.State.mk
LeanGtk.Gesture.Hover.State.phase
LeanGtk.Gesture.Hover.cancel
LeanGtk.Gesture.Hover.finish
LeanGtk.Gesture.Hover.instDecidableEqOutput
LeanGtk.Gesture.Hover.instDecidableEqOutput.decEq
LeanGtk.Gesture.Hover.instDecidableEqState
LeanGtk.Gesture.Hover.instDecidableEqState.decEq
LeanGtk.Gesture.Hover.instInhabitedOutput
LeanGtk.Gesture.Hover.instInhabitedState
LeanGtk.Gesture.Hover.instReprOutput
LeanGtk.Gesture.Hover.instReprOutput.repr
LeanGtk.Gesture.Hover.instReprState
LeanGtk.Gesture.Hover.instReprState.repr
LeanGtk.Gesture.Hover.step
LeanGtk.Gesture.Hover.terminal
```

### `LeanGtk.Event.Gesture.Press`

```text
LeanGtk.Gesture.Press.Action
LeanGtk.Gesture.Press.Action.cancel
LeanGtk.Gesture.Press.Action.clock
LeanGtk.Gesture.Press.Action.down
LeanGtk.Gesture.Press.Action.finish
LeanGtk.Gesture.Press.Action.move
LeanGtk.Gesture.Press.Action.up
LeanGtk.Gesture.Press.Close
LeanGtk.Gesture.Press.Config
LeanGtk.Gesture.Press.Config.button
LeanGtk.Gesture.Press.Config.doubleInterval
LeanGtk.Gesture.Press.Config.kind
LeanGtk.Gesture.Press.Config.mk
LeanGtk.Gesture.Press.Config.slop
LeanGtk.Gesture.Press.Config.tapLimit
LeanGtk.Gesture.Press.Config.threshold
LeanGtk.Gesture.Press.Input
LeanGtk.Gesture.Press.Input.cancel
LeanGtk.Gesture.Press.Input.event
LeanGtk.Gesture.Press.Input.finish
LeanGtk.Gesture.Press.Input.tick
LeanGtk.Gesture.Press.Kind
LeanGtk.Gesture.Press.Kind.doubleTap
LeanGtk.Gesture.Press.Kind.longPress
LeanGtk.Gesture.Press.Kind.tap
LeanGtk.Gesture.Press.Outcome
LeanGtk.Gesture.Press.Outcome.cancelled
LeanGtk.Gesture.Press.Outcome.ended
LeanGtk.Gesture.Press.Outcome.failed
LeanGtk.Gesture.Press.Recognition
LeanGtk.Gesture.Press.Recognition.doubleTap
LeanGtk.Gesture.Press.Recognition.longPress
LeanGtk.Gesture.Press.Recognition.tap
LeanGtk.Gesture.Press.Sample
LeanGtk.Gesture.Press.Sample.mk
LeanGtk.Gesture.Press.Sample.pos
LeanGtk.Gesture.Press.Sample.time
LeanGtk.Gesture.Press.State
LeanGtk.Gesture.Press.State.between
LeanGtk.Gesture.Press.State.done
LeanGtk.Gesture.Press.State.held
LeanGtk.Gesture.Press.State.waiting
LeanGtk.Gesture.Press.Stroke
LeanGtk.Gesture.Press.Stroke.last
LeanGtk.Gesture.Press.Stroke.mk
LeanGtk.Gesture.Press.Stroke.peak
LeanGtk.Gesture.Press.Stroke.start
LeanGtk.Gesture.Press.TapOK
LeanGtk.Gesture.Press.Valid
LeanGtk.Gesture.Press.beginStroke
LeanGtk.Gesture.Press.cancel
LeanGtk.Gesture.Press.distSq
LeanGtk.Gesture.Press.done_step
LeanGtk.Gesture.Press.feed
LeanGtk.Gesture.Press.feed_done
LeanGtk.Gesture.Press.finish
LeanGtk.Gesture.Press.instDecidableClose
LeanGtk.Gesture.Press.instDecidableEqAction
LeanGtk.Gesture.Press.instDecidableEqAction.decEq
LeanGtk.Gesture.Press.instDecidableEqConfig
LeanGtk.Gesture.Press.instDecidableEqConfig.decEq
LeanGtk.Gesture.Press.instDecidableEqInput
LeanGtk.Gesture.Press.instDecidableEqInput.decEq
LeanGtk.Gesture.Press.instDecidableEqKind
LeanGtk.Gesture.Press.instDecidableEqOutcome
LeanGtk.Gesture.Press.instDecidableEqRecognition
LeanGtk.Gesture.Press.instDecidableEqRecognition.decEq
LeanGtk.Gesture.Press.instDecidableEqSample
LeanGtk.Gesture.Press.instDecidableEqSample.decEq
LeanGtk.Gesture.Press.instDecidableEqState
LeanGtk.Gesture.Press.instDecidableEqState.decEq
LeanGtk.Gesture.Press.instDecidableEqStroke
LeanGtk.Gesture.Press.instDecidableEqStroke.decEq
LeanGtk.Gesture.Press.instDecidableTapOK
LeanGtk.Gesture.Press.instDecidableValid
LeanGtk.Gesture.Press.instReprAction
LeanGtk.Gesture.Press.instReprAction.repr
LeanGtk.Gesture.Press.instReprConfig
LeanGtk.Gesture.Press.instReprConfig.repr
LeanGtk.Gesture.Press.instReprInput
LeanGtk.Gesture.Press.instReprInput.repr
LeanGtk.Gesture.Press.instReprKind
LeanGtk.Gesture.Press.instReprKind.repr
LeanGtk.Gesture.Press.instReprOutcome
LeanGtk.Gesture.Press.instReprOutcome.repr
LeanGtk.Gesture.Press.instReprRecognition
LeanGtk.Gesture.Press.instReprRecognition.repr
LeanGtk.Gesture.Press.instReprSample
LeanGtk.Gesture.Press.instReprSample.repr
LeanGtk.Gesture.Press.instReprState
LeanGtk.Gesture.Press.instReprState.repr
LeanGtk.Gesture.Press.instReprStroke
LeanGtk.Gesture.Press.instReprStroke.repr
LeanGtk.Gesture.Press.observe
LeanGtk.Gesture.Press.pointer
LeanGtk.Gesture.Press.record
LeanGtk.Gesture.Press.sound
LeanGtk.Gesture.Press.step
LeanGtk.Gesture.Press.tap_path
LeanGtk.Gesture.Press.tap_release
```

### `LeanGtk.Event.Grab`

```text
LeanGtk.Grab.Batch
LeanGtk.Grab.Batch.close
LeanGtk.Grab.Batch.deliveries
LeanGtk.Grab.Batch.messages
LeanGtk.Grab.Batch.mk
LeanGtk.Grab.Batch.paired
LeanGtk.Grab.Batch.state
LeanGtk.Grab.Batch.thenDo
LeanGtk.Grab.Context
LeanGtk.Grab.Context.accept
LeanGtk.Grab.Context.mk
LeanGtk.Grab.Context.primary
LeanGtk.Grab.Context.root
LeanGtk.Grab.Context.session
LeanGtk.Grab.Context.slop
LeanGtk.Grab.Context.tapLimit
LeanGtk.Grab.Delivery
LeanGtk.Grab.Delivery.calls
LeanGtk.Grab.Delivery.mk
LeanGtk.Grab.Delivery.recipient
LeanGtk.Grab.Delivery.signal
LeanGtk.Grab.Held
LeanGtk.Grab.Held.button
LeanGtk.Grab.Held.downTimeMs
LeanGtk.Grab.Held.gesture
LeanGtk.Grab.Held.mk
LeanGtk.Grab.Held.recipient
LeanGtk.Grab.Paired
LeanGtk.Grab.Paired.append
LeanGtk.Grab.Paired.cancel
LeanGtk.Grab.Paired.down
LeanGtk.Grab.Paired.nil
LeanGtk.Grab.Paired.observe
LeanGtk.Grab.Paired.up
LeanGtk.Grab.Recipient
LeanGtk.Grab.Recipient.birth
LeanGtk.Grab.Recipient.mk
LeanGtk.Grab.Recipient.owner
LeanGtk.Grab.Recipient.target
LeanGtk.Grab.State
LeanGtk.Grab.Terminal
LeanGtk.Grab.Token
LeanGtk.Grab.Token.button
LeanGtk.Grab.Token.mk
LeanGtk.Grab.Token.owner
LeanGtk.Grab.after_down
LeanGtk.Grab.close_paired
LeanGtk.Grab.close_state
LeanGtk.Grab.finish
LeanGtk.Grab.hoverAt
LeanGtk.Grab.hoverChange
LeanGtk.Grab.instDecidableEqToken
LeanGtk.Grab.instDecidableEqToken.decEq
LeanGtk.Grab.instReprToken
LeanGtk.Grab.instReprToken.repr
LeanGtk.Grab.lost_lifetime
LeanGtk.Grab.lost_target
LeanGtk.Grab.motion
LeanGtk.Grab.observation
LeanGtk.Grab.pick
LeanGtk.Grab.raw
LeanGtk.Grab.refresh
LeanGtk.Grab.refresh_owner
LeanGtk.Grab.releases
LeanGtk.Grab.repair
LeanGtk.Grab.repair_lost
LeanGtk.Grab.run
LeanGtk.Grab.starts
LeanGtk.Grab.step
LeanGtk.Grab.synthetic_release
LeanGtk.Grab.tap_bounds
LeanGtk.Grab.terminal
LeanGtk.Grab.token
```

### `LeanGtk.Event.HitTest`

```text
LeanGtk.HitTarget
LeanGtk.HitTarget.Allows
LeanGtk.HitTarget.Eligible
LeanGtk.HitTarget.Route
LeanGtk.HitTarget.Route.child
LeanGtk.HitTarget.Route.self
LeanGtk.HitTarget.accepts
LeanGtk.HitTarget.accepts_iff
LeanGtk.HitTarget.ancestors
LeanGtk.HitTarget.defaultAccept
LeanGtk.HitTarget.frontToBack
LeanGtk.HitTarget.frontToBack_eq
LeanGtk.HitTarget.handlers
LeanGtk.HitTarget.hit_iff
LeanGtk.HitTarget.id
LeanGtk.HitTarget.miss_iff
LeanGtk.HitTarget.mk
LeanGtk.HitTarget.node
LeanGtk.HitTarget.paintOrder
LeanGtk.HitTarget.path
LeanGtk.HitTarget.route
LeanGtk.HitTarget.visible
LeanGtk.hitTest
```

### `LeanGtk.Event.Input`

```text
LeanGtk.Event
LeanGtk.Event.mk
LeanGtk.Event.raw
LeanGtk.Event.synthetic
LeanGtk.PointerAction
LeanGtk.PointerAction.down
LeanGtk.PointerAction.enter
LeanGtk.PointerAction.leave
LeanGtk.PointerAction.move
LeanGtk.PointerAction.up
LeanGtk.PointerEvent
LeanGtk.PointerEvent.action
LeanGtk.PointerEvent.gestureTimeMs
LeanGtk.PointerEvent.mk
LeanGtk.PointerEvent.modifiers
LeanGtk.PointerEvent.position
LeanGtk.RawEvent
LeanGtk.RawEvent.InRange
LeanGtk.RawEvent.PositionInRange
LeanGtk.RawEvent.clamp
LeanGtk.RawEvent.clamp_ok
LeanGtk.RawEvent.key
LeanGtk.RawEvent.pointer
LeanGtk.RawEvent.resets
LeanGtk.RawEvent.scroll
LeanGtk.RawEvent.text
LeanGtk.RawEvent.window
LeanGtk.ScrollEvent
LeanGtk.ScrollEvent.delta
LeanGtk.ScrollEvent.mk
LeanGtk.ScrollEvent.modifiers
LeanGtk.ScrollEvent.position
LeanGtk.ScrollEvent.precise
LeanGtk.TextEvent
LeanGtk.TextEvent.cancel
LeanGtk.TextEvent.commit
LeanGtk.TextEvent.preedit
LeanGtk.WindowEvent
LeanGtk.WindowEvent.closeRequested
LeanGtk.WindowEvent.closed
LeanGtk.WindowEvent.disconnected
LeanGtk.WindowEvent.expose
LeanGtk.WindowEvent.focus
LeanGtk.WindowEvent.mapped
LeanGtk.WindowEvent.resized
LeanGtk.WindowEvent.unmapped
LeanGtk.instDecidableEqEvent
LeanGtk.instDecidableEqEvent.decEq
LeanGtk.instDecidableEqPointerAction
LeanGtk.instDecidableEqPointerAction.decEq
LeanGtk.instDecidableEqPointerEvent
LeanGtk.instDecidableEqPointerEvent.decEq
LeanGtk.instDecidableEqRawEvent
LeanGtk.instDecidableEqRawEvent.decEq
LeanGtk.instDecidableEqScrollEvent
LeanGtk.instDecidableEqScrollEvent.decEq
LeanGtk.instDecidableEqTextEvent
LeanGtk.instDecidableEqTextEvent.decEq
LeanGtk.instDecidableEqWindowEvent
LeanGtk.instDecidableEqWindowEvent.decEq
LeanGtk.instInhabitedEvent
LeanGtk.instInhabitedPointerAction
LeanGtk.instInhabitedPointerEvent
LeanGtk.instInhabitedRawEvent
LeanGtk.instInhabitedScrollEvent
LeanGtk.instInhabitedTextEvent
LeanGtk.instInhabitedWindowEvent
LeanGtk.instReprEvent
LeanGtk.instReprEvent.repr
LeanGtk.instReprPointerAction
LeanGtk.instReprPointerAction.repr
LeanGtk.instReprPointerEvent
LeanGtk.instReprPointerEvent.repr
LeanGtk.instReprRawEvent
LeanGtk.instReprRawEvent.repr
LeanGtk.instReprScrollEvent
LeanGtk.instReprScrollEvent.repr
LeanGtk.instReprTextEvent
LeanGtk.instReprTextEvent.repr
LeanGtk.instReprWindowEvent
LeanGtk.instReprWindowEvent.repr
```

### `LeanGtk.Event.KeyState`

```text
LeanGtk.KeyState
LeanGtk.KeyState.empty
LeanGtk.KeyState.pressed
LeanGtk.KeyState.update
LeanGtk.KeyState.window
```

### `LeanGtk.Event.Keys`

```text
LeanGtk.CompositionKey
LeanGtk.CompositionKey.continuation
LeanGtk.CompositionKey.plain
LeanGtk.CompositionKey.start
LeanGtk.KeyEvent
LeanGtk.KeyEvent.composition
LeanGtk.KeyEvent.down
LeanGtk.KeyEvent.logical
LeanGtk.KeyEvent.mk
LeanGtk.KeyEvent.modifiers
LeanGtk.KeyEvent.physical
LeanGtk.KeyEvent.repeat
LeanGtk.LogicalKey
LeanGtk.LogicalKey.alt
LeanGtk.LogicalKey.backspace
LeanGtk.LogicalKey.capsLock
LeanGtk.LogicalKey.character
LeanGtk.LogicalKey.control
LeanGtk.LogicalKey.delete
LeanGtk.LogicalKey.down
LeanGtk.LogicalKey.end
LeanGtk.LogicalKey.enter
LeanGtk.LogicalKey.escape
LeanGtk.LogicalKey.function
LeanGtk.LogicalKey.home
LeanGtk.LogicalKey.insert
LeanGtk.LogicalKey.left
LeanGtk.LogicalKey.meta
LeanGtk.LogicalKey.numLock
LeanGtk.LogicalKey.other
LeanGtk.LogicalKey.pageDown
LeanGtk.LogicalKey.pageUp
LeanGtk.LogicalKey.right
LeanGtk.LogicalKey.shift
LeanGtk.LogicalKey.space
LeanGtk.LogicalKey.tab
LeanGtk.LogicalKey.up
LeanGtk.Modifiers
LeanGtk.Modifiers.alt
LeanGtk.Modifiers.capsLock
LeanGtk.Modifiers.control
LeanGtk.Modifiers.meta
LeanGtk.Modifiers.mk
LeanGtk.Modifiers.numLock
LeanGtk.Modifiers.shift
LeanGtk.instDecidableEqCompositionKey
LeanGtk.instDecidableEqKeyEvent
LeanGtk.instDecidableEqKeyEvent.decEq
LeanGtk.instDecidableEqLogicalKey
LeanGtk.instDecidableEqLogicalKey.decEq
LeanGtk.instDecidableEqModifiers
LeanGtk.instDecidableEqModifiers.decEq
LeanGtk.instInhabitedCompositionKey
LeanGtk.instInhabitedKeyEvent
LeanGtk.instInhabitedLogicalKey
LeanGtk.instInhabitedModifiers
LeanGtk.instReprCompositionKey
LeanGtk.instReprCompositionKey.repr
LeanGtk.instReprKeyEvent
LeanGtk.instReprKeyEvent.repr
LeanGtk.instReprLogicalKey
LeanGtk.instReprLogicalKey.repr
LeanGtk.instReprModifiers
LeanGtk.instReprModifiers.repr
```

### `LeanGtk.Event.ModalScope`

```text
LeanGtk.ModalScope.Action
LeanGtk.ModalScope.Action.clear
LeanGtk.ModalScope.Action.next
LeanGtk.ModalScope.Action.prev
LeanGtk.ModalScope.Action.repair
LeanGtk.ModalScope.Action.request
LeanGtk.ModalScope.active
LeanGtk.ModalScope.confined
LeanGtk.ModalScope.panel
LeanGtk.ModalScope.restore
LeanGtk.ModalScope.restrict
LeanGtk.ModalScope.run
LeanGtk.ModalScope.step
LeanGtk.ModalScope.valid_step
```

### `LeanGtk.Event.Scroll`

```text
LeanGtk.Scroll.down_eq_wheel
LeanGtk.Scroll.key
LeanGtk.Scroll.line
LeanGtk.Scroll.wheel
```

### `LeanGtk.Event.SecureAction`

```text
LeanGtk.SecureAction.Sample
LeanGtk.SecureAction.Sample.ctx
LeanGtk.SecureAction.Sample.mk
LeanGtk.SecureAction.Sample.point
LeanGtk.SecureAction.Sample.time
LeanGtk.SecureAction.State
LeanGtk.SecureAction.State.dwell
LeanGtk.SecureAction.State.last
LeanGtk.SecureAction.State.mk
LeanGtk.SecureAction.candidate
LeanGtk.SecureAction.covers
LeanGtk.SecureAction.instDecidableEqState
LeanGtk.SecureAction.instDecidableEqState.decEq
LeanGtk.SecureAction.instReprState
LeanGtk.SecureAction.instReprState.repr
LeanGtk.SecureAction.observe
LeanGtk.SecureAction.permit
LeanGtk.SecureAction.run
LeanGtk.SecureAction.visible
```

### `LeanGtk.Event.Shortcut`

```text
LeanGtk.Shortcut.Address
LeanGtk.Shortcut.Address.chord
LeanGtk.Shortcut.Address.mk
LeanGtk.Shortcut.Address.scope
LeanGtk.Shortcut.Binding
LeanGtk.Shortcut.Binding.address
LeanGtk.Shortcut.Binding.allowRepeat
LeanGtk.Shortcut.Binding.chord
LeanGtk.Shortcut.Binding.enabled
LeanGtk.Shortcut.Binding.message
LeanGtk.Shortcut.Binding.mk
LeanGtk.Shortcut.Binding.scope
LeanGtk.Shortcut.Chord
LeanGtk.Shortcut.Chord.alt
LeanGtk.Shortcut.Chord.control
LeanGtk.Shortcut.Chord.key
LeanGtk.Shortcut.Chord.meta
LeanGtk.Shortcut.Chord.mk
LeanGtk.Shortcut.Chord.normalized
LeanGtk.Shortcut.Chord.ofKey
LeanGtk.Shortcut.Chord.shift
LeanGtk.Shortcut.Consumer
LeanGtk.Shortcut.Consumer.shortcut
LeanGtk.Shortcut.Consumer.text
LeanGtk.Shortcut.Consumer.widget
LeanGtk.Shortcut.Delivery
LeanGtk.Shortcut.Delivery.consumer
LeanGtk.Shortcut.Delivery.message
LeanGtk.Shortcut.Delivery.mk
LeanGtk.Shortcut.Handler
LeanGtk.Shortcut.Scope
LeanGtk.Shortcut.Scope.subtree
LeanGtk.Shortcut.Scope.window
LeanGtk.Shortcut.Table
LeanGtk.Shortcut.Table.bindings
LeanGtk.Shortcut.Table.conflicts
LeanGtk.Shortcut.Table.mk
LeanGtk.Shortcut.accepts
LeanGtk.Shortcut.build
LeanGtk.Shortcut.first
LeanGtk.Shortcut.instDecidableEqAddress
LeanGtk.Shortcut.instDecidableEqAddress.decEq
LeanGtk.Shortcut.instDecidableEqChord
LeanGtk.Shortcut.instDecidableEqChord.decEq
LeanGtk.Shortcut.instDecidableEqConsumer
LeanGtk.Shortcut.instDecidableEqConsumer.decEq
LeanGtk.Shortcut.instDecidableEqDelivery
LeanGtk.Shortcut.instDecidableEqDelivery.decEq
LeanGtk.Shortcut.instDecidableEqScope
LeanGtk.Shortcut.instDecidableEqScope.decEq
LeanGtk.Shortcut.instReprAddress
LeanGtk.Shortcut.instReprAddress.repr
LeanGtk.Shortcut.instReprBinding
LeanGtk.Shortcut.instReprBinding.repr
LeanGtk.Shortcut.instReprChord
LeanGtk.Shortcut.instReprChord.repr
LeanGtk.Shortcut.instReprConsumer
LeanGtk.Shortcut.instReprConsumer.repr
LeanGtk.Shortcut.instReprDelivery
LeanGtk.Shortcut.instReprDelivery.repr
LeanGtk.Shortcut.instReprScope
LeanGtk.Shortcut.instReprScope.repr
LeanGtk.Shortcut.instReprTable
LeanGtk.Shortcut.instReprTable.repr
LeanGtk.Shortcut.lookup
LeanGtk.Shortcut.reported
LeanGtk.Shortcut.resolve
LeanGtk.Shortcut.route
LeanGtk.Shortcut.routeEvent
```

### `LeanGtk.Event.TextInput`

```text
LeanGtk.Preedit
LeanGtk.Preedit.bounded
LeanGtk.Preedit.cursor
LeanGtk.Preedit.cursor_le
LeanGtk.Preedit.mk
LeanGtk.Preedit.text
LeanGtk.TextInput
LeanGtk.TextInput.buffer
LeanGtk.TextInput.cancel
LeanGtk.TextInput.cancel_sequence
LeanGtk.TextInput.commands
LeanGtk.TextInput.commit
LeanGtk.TextInput.commit_ok
LeanGtk.TextInput.commit_text
LeanGtk.TextInput.composition
LeanGtk.TextInput.edit
LeanGtk.TextInput.handle
LeanGtk.TextInput.handle_reset
LeanGtk.TextInput.history
LeanGtk.TextInput.mk
LeanGtk.TextInput.preedit
LeanGtk.TextInput.run
LeanGtk.TextInput.run_history
LeanGtk.TextInput.run_secret
LeanGtk.TextInput.secret
LeanGtk.TextInput.start
LeanGtk.TextInput.step
LeanGtk.TextInput.step_secret
```

### `LeanGtk.Event.TextSelection`

```text
LeanGtk.TextSelection.Drag
LeanGtk.TextSelection.Drag.first
LeanGtk.TextSelection.Drag.last
LeanGtk.TextSelection.Drag.mk
LeanGtk.TextSelection.Drag.shifted
LeanGtk.TextSelection.Drag.stroke
LeanGtk.TextSelection.Drag.unit
LeanGtk.TextSelection.Input
LeanGtk.TextSelection.Input.cancel
LeanGtk.TextSelection.Input.navigate
LeanGtk.TextSelection.Input.pointer
LeanGtk.TextSelection.RangeAt
LeanGtk.TextSelection.State
LeanGtk.TextSelection.State.column
LeanGtk.TextSelection.State.drag
LeanGtk.TextSelection.State.layout
LeanGtk.TextSelection.State.mk
LeanGtk.TextSelection.State.previous
LeanGtk.TextSelection.State.reset
LeanGtk.TextSelection.State.step
LeanGtk.TextSelection.State.stepWith
LeanGtk.TextSelection.UnitKind
LeanGtk.TextSelection.UnitKind.boundary
LeanGtk.TextSelection.UnitKind.line
LeanGtk.TextSelection.UnitKind.word
LeanGtk.TextSelection.event
LeanGtk.TextSelection.instDecidableEqInput
LeanGtk.TextSelection.instDecidableEqInput.decEq
LeanGtk.TextSelection.instDecidableEqUnitKind
LeanGtk.TextSelection.instReprInput
LeanGtk.TextSelection.instReprInput.repr
LeanGtk.TextSelection.instReprUnitKind
LeanGtk.TextSelection.instReprUnitKind.repr
LeanGtk.TextSelection.key
```

### `LeanGtk.Event.Validate`

```text
LeanGtk.Validator.Alternates
LeanGtk.Validator.Alternates.cons
LeanGtk.Validator.Alternates.nil
LeanGtk.Validator.Batch
LeanGtk.Validator.Batch.events
LeanGtk.Validator.Batch.mk
LeanGtk.Validator.Batch.state
LeanGtk.Validator.Channel
LeanGtk.Validator.Channel.active
LeanGtk.Validator.Channel.button
LeanGtk.Validator.Channel.crossing
LeanGtk.Validator.Channel.transition
LeanGtk.Validator.State
LeanGtk.Validator.State.Allows
LeanGtk.Validator.State.advance
LeanGtk.Validator.State.held
LeanGtk.Validator.State.idle
LeanGtk.Validator.State.inside
LeanGtk.Validator.State.last
LeanGtk.Validator.State.mk
LeanGtk.Validator.State.moving
LeanGtk.Validator.Valid
LeanGtk.Validator.Valid.alternates
LeanGtk.Validator.Valid.append
LeanGtk.Validator.Valid.before
LeanGtk.Validator.Valid.cons
LeanGtk.Validator.Valid.nil
LeanGtk.Validator.Valid.unique
LeanGtk.Validator.instDecidableAllows
LeanGtk.Validator.instDecidableEqBatch
LeanGtk.Validator.instDecidableEqBatch.decEq
LeanGtk.Validator.instDecidableEqState
LeanGtk.Validator.instDecidableEqState.decEq
LeanGtk.Validator.instInhabitedState
LeanGtk.Validator.instReprBatch
LeanGtk.Validator.instReprBatch.repr
LeanGtk.Validator.instReprState
LeanGtk.Validator.instReprState.repr
LeanGtk.Validator.repair
LeanGtk.Validator.repairs
LeanGtk.Validator.run
LeanGtk.Validator.run_valid
LeanGtk.Validator.step
LeanGtk.Validator.step_reset
LeanGtk.Validator.step_valid
```

### `LeanGtk.Graphics.Blur`

```text
LeanGtk.Blur.blur
LeanGtk.Blur.blurR
LeanGtk.Blur.blurR_get_outside
LeanGtk.Blur.blurRef
LeanGtk.Blur.blur_bounds
LeanGtk.Blur.blur_eq
LeanGtk.Blur.blur_get_outside
LeanGtk.Blur.box
LeanGtk.Blur.boxRef
LeanGtk.Blur.box_bounds
LeanGtk.Blur.box_eq
LeanGtk.Blur.get_toNat_le
LeanGtk.Blur.grow
LeanGtk.Blur.hBox
LeanGtk.Blur.hBox_eq
LeanGtk.Blur.hData
LeanGtk.Blur.hData_eq
LeanGtk.Blur.hData_size
LeanGtk.Blur.hRef
LeanGtk.Blur.hRef_eq_hBox
LeanGtk.Blur.hRef_get
LeanGtk.Blur.hRef_get_toNat
LeanGtk.Blur.hRow
LeanGtk.Blur.hRow_eq
LeanGtk.Blur.hStep
LeanGtk.Blur.hStep_hT
LeanGtk.Blur.hSum
LeanGtk.Blur.hT
LeanGtk.Blur.hT_succ
LeanGtk.Blur.hT_zero
LeanGtk.Blur.hVal
LeanGtk.Blur.mask_ext
LeanGtk.Blur.mean
LeanGtk.Blur.mean_eq_roundHalf
LeanGtk.Blur.mean_le_255
LeanGtk.Blur.mean_zero
LeanGtk.Blur.range_sim
LeanGtk.Blur.rd_eq_get
LeanGtk.Blur.rowIn
LeanGtk.Blur.rowIn_eq
LeanGtk.Blur.split
LeanGtk.Blur.split_sum
LeanGtk.Blur.transpose
LeanGtk.Blur.transpose_get
LeanGtk.Blur.vBox
LeanGtk.Blur.vBox_eq
LeanGtk.Blur.vRef
LeanGtk.Blur.vRef_eq_vBox
LeanGtk.Blur.vRef_get
LeanGtk.Blur.vRef_get_toNat
LeanGtk.Blur.vSum
LeanGtk.Blur.windowSum
LeanGtk.Blur.windowSum_eq_zero
LeanGtk.Blur.windowSum_le
LeanGtk.Blur.windowSum_succ
LeanGtk.Mask.ofRect
LeanGtk.Mask.shift
LeanGtk.Mask.shift_get
LeanGtk.Shadow
LeanGtk.Shadow.color
LeanGtk.Shadow.dx
LeanGtk.Shadow.dy
LeanGtk.Shadow.mk
LeanGtk.Shadow.ofMask
LeanGtk.Shadow.ofRect
LeanGtk.Shadow.radius
```

### `LeanGtk.Graphics.Bounds`

```text
LeanGtk.DisplayList.Bounds.atMap
LeanGtk.DisplayList.Bounds.atMap_sound
LeanGtk.DisplayList.Bounds.children
LeanGtk.DisplayList.Bounds.contains
LeanGtk.DisplayList.Bounds.edgeBox
LeanGtk.DisplayList.Bounds.instDecidableContains
LeanGtk.DisplayList.Bounds.join
LeanGtk.DisplayList.Bounds.localBox
LeanGtk.DisplayList.Bounds.outside_edges
LeanGtk.DisplayList.Bounds.outside_join
LeanGtk.DisplayList.Bounds.restrict
LeanGtk.DisplayList.bounds
LeanGtk.DisplayList.bounds_sound
```

### `LeanGtk.Graphics.Checksum`

```text
LeanGtk.Checksum.adler32
LeanGtk.Checksum.adler32Fast
LeanGtk.Checksum.adler32_eq_fast
LeanGtk.Checksum.adler32_lt
LeanGtk.Checksum.adlerGo
LeanGtk.Checksum.adlerGo_eq_foldl
LeanGtk.Checksum.adlerStep
LeanGtk.Checksum.crc32
LeanGtk.Checksum.crcBits8
LeanGtk.Checksum.crcBits8_hi
LeanGtk.Checksum.crcBits8_xor
LeanGtk.Checksum.crcByte
LeanGtk.Checksum.crcByteT
LeanGtk.Checksum.crcByteT_eq
LeanGtk.Checksum.crcGo
LeanGtk.Checksum.crcGo_eq
LeanGtk.Checksum.crcPoly
LeanGtk.Checksum.crcStep
LeanGtk.Checksum.crcStep_even
LeanGtk.Checksum.crcStep_xor
LeanGtk.Checksum.crcTable
LeanGtk.Checksum.crcTable_getElem
LeanGtk.Checksum.crcTable_size
LeanGtk.Checksum.crcUpdate
LeanGtk.Checksum.crcUpdateFast
LeanGtk.Checksum.crcUpdate_eq_fast
LeanGtk.Checksum.foldl_inv
LeanGtk.Checksum.hiBit
LeanGtk.Checksum.highMask_true
LeanGtk.Checksum.lowIdx
LeanGtk.Checksum.lowIdx_lt
LeanGtk.Checksum.lowMask_false
LeanGtk.Checksum.low_cases
LeanGtk.Checksum.low_xor
LeanGtk.Checksum.masks_split
LeanGtk.Checksum.mod65521
LeanGtk.Checksum.mod65521_eq
LeanGtk.Checksum.pushBE32
LeanGtk.Checksum.shr_shr
LeanGtk.Checksum.size_pushBE32
LeanGtk.Checksum.split_low_high
LeanGtk.Checksum.xor_left_comm
```

### `LeanGtk.Graphics.Clip`

```text
LeanGtk.Clip
LeanGtk.Clip.Hard
LeanGtk.Clip.Hard.inter
LeanGtk.Clip.Hard.rect
LeanGtk.Clip.HardVal
LeanGtk.Clip.applyMask
LeanGtk.Clip.applyMask_bounds_subset
LeanGtk.Clip.applyMask_get
LeanGtk.Clip.applyMask_get_le_cov
LeanGtk.Clip.applyMask_get_le_mask
LeanGtk.Clip.both
LeanGtk.Clip.bounds
LeanGtk.Clip.bounds_inter
LeanGtk.Clip.bounds_inter_subset_left
LeanGtk.Clip.bounds_inter_subset_right
LeanGtk.Clip.bounds_isNormal
LeanGtk.Clip.cov
LeanGtk.Clip.covMul
LeanGtk.Clip.covMul_255_left
LeanGtk.Clip.covMul_255_right
LeanGtk.Clip.covMul_assoc_le
LeanGtk.Clip.covMul_assoc_le'
LeanGtk.Clip.covMul_assoc_of_hard
LeanGtk.Clip.covMul_comm
LeanGtk.Clip.covMul_le_left
LeanGtk.Clip.covMul_le_right
LeanGtk.Clip.covMul_mono
LeanGtk.Clip.covMul_zero_left
LeanGtk.Clip.covMul_zero_right
LeanGtk.Clip.cov_both
LeanGtk.Clip.cov_both_rect
LeanGtk.Clip.cov_eq_zero_of_not_contains
LeanGtk.Clip.cov_inter
LeanGtk.Clip.cov_inter_assoc_le
LeanGtk.Clip.cov_inter_assoc_of_Hard
LeanGtk.Clip.cov_inter_assoc_of_hard
LeanGtk.Clip.cov_inter_comm
LeanGtk.Clip.cov_inter_le_left
LeanGtk.Clip.cov_inter_le_right
LeanGtk.Clip.cov_inter_mono_left
LeanGtk.Clip.cov_inter_mono_right
LeanGtk.Clip.cov_inter_rect_of_subset
LeanGtk.Clip.cov_le_255
LeanGtk.Clip.cov_mask
LeanGtk.Clip.cov_rect
LeanGtk.Clip.cov_rect_inter
LeanGtk.Clip.cov_rect_inter_of_subset
LeanGtk.Clip.div255_bounds
LeanGtk.Clip.instInhabited
LeanGtk.Clip.instInter
LeanGtk.Clip.inter
LeanGtk.Clip.mask
LeanGtk.Clip.rect
LeanGtk.Clip.rect_inter_rect
```

### `LeanGtk.Graphics.Composite`

```text
LeanGtk.div255Fast
LeanGtk.div255Fast_eq
LeanGtk.overChan
LeanGtk.overChanFast
LeanGtk.overChanFast_eq
LeanGtk.overChan_alpha_le
LeanGtk.overChan_le_alpha
LeanGtk.overQ
LeanGtk.over₈
LeanGtk.over₈Fast
LeanGtk.over₈_eq_fast
LeanGtk.over₈_opaque
LeanGtk.over₈_round
LeanGtk.over₈_transparent
LeanGtk.roundQ
LeanGtk.roundQ_add_div255
LeanGtk.roundQ_overQ
LeanGtk.toNat_ofNat_of_le
```

### `LeanGtk.Graphics.Coverage`

```text
LeanGtk.FillRule
LeanGtk.FillRule.evenOdd
LeanGtk.FillRule.nonzero
LeanGtk.Raster.Config.one_le_samples
LeanGtk.Raster.Config.samples
LeanGtk.Raster.Config.samples_le
LeanGtk.Raster.Coverage.DisjointOn
LeanGtk.Raster.Coverage.area
LeanGtk.Raster.Coverage.area_append
LeanGtk.Raster.Coverage.area_le
LeanGtk.Raster.Coverage.area_rect
LeanGtk.Raster.Coverage.area_translate
LeanGtk.Raster.Coverage.crosses
LeanGtk.Raster.Coverage.crosses_translate
LeanGtk.Raster.Coverage.get_specMask
LeanGtk.Raster.Coverage.hasRight
LeanGtk.Raster.Coverage.hasRight_translate
LeanGtk.Raster.Coverage.insideAt
LeanGtk.Raster.Coverage.insideAt_of_balanced
LeanGtk.Raster.Coverage.insideAt_rect
LeanGtk.Raster.Coverage.insideAt_translate
LeanGtk.Raster.Coverage.insideAt_vpair
LeanGtk.Raster.Coverage.lineLen
LeanGtk.Raster.Coverage.lineLen_append
LeanGtk.Raster.Coverage.lineLen_le
LeanGtk.Raster.Coverage.lineLen_rect
LeanGtk.Raster.Coverage.lineLen_translate
LeanGtk.Raster.Coverage.lineWinding
LeanGtk.Raster.Coverage.lineWinding_append
LeanGtk.Raster.Coverage.natSum
LeanGtk.Raster.Coverage.natSum_add
LeanGtk.Raster.Coverage.natSum_congr
LeanGtk.Raster.Coverage.natSum_const
LeanGtk.Raster.Coverage.natSum_le
LeanGtk.Raster.Coverage.rectEdges
LeanGtk.Raster.Coverage.rectEdges_eq
LeanGtk.Raster.Coverage.rectPoly
LeanGtk.Raster.Coverage.sampleY
LeanGtk.Raster.Coverage.sampleY_add
LeanGtk.Raster.Coverage.sampleY_bounds
LeanGtk.Raster.Coverage.spec
LeanGtk.Raster.Coverage.specMask
LeanGtk.Raster.Coverage.spec_append
LeanGtk.Raster.Coverage.spec_rect
LeanGtk.Raster.Coverage.spec_toNat
LeanGtk.Raster.Coverage.spec_translate
LeanGtk.Raster.Coverage.translateEdges
LeanGtk.Raster.Coverage.windAt
LeanGtk.Raster.Coverage.windAt_translate
LeanGtk.Raster.Coverage.winding
LeanGtk.Raster.Coverage.winding_append
LeanGtk.Raster.Coverage.winding_eq_of_not_hasRight
LeanGtk.Raster.Coverage.winding_translate
LeanGtk.Raster.Coverage.xAt_translate
LeanGtk.Raster.Edge.translate
LeanGtk.Raster.Edge.xAt
LeanGtk.Raster.covByte
LeanGtk.Raster.covByte_add
LeanGtk.Raster.covByte_eq_roundHalf
LeanGtk.Raster.covByte_full
LeanGtk.Raster.covByte_toNat
LeanGtk.Raster.covByte_zero
LeanGtk.Raster.inside
LeanGtk.Raster.inside_zero
LeanGtk.Raster.roundHalf_add
LeanGtk.instDecidableEqFillRule
LeanGtk.instInhabitedFillRule
LeanGtk.instReprFillRule
LeanGtk.instReprFillRule.repr
```

### `LeanGtk.Graphics.Cull`

```text
LeanGtk.DisplayList.cull
LeanGtk.DisplayList.cullChildren
LeanGtk.DisplayList.cull_denote
LeanGtk.DisplayList.misses
LeanGtk.DisplayList.misses_sound
LeanGtk.DisplayList.render_cull
```

### `LeanGtk.Graphics.Damage`

```text
LeanGtk.Damage
LeanGtk.Damage.change
LeanGtk.Damage.contains
LeanGtk.Damage.empty
LeanGtk.Damage.extent
LeanGtk.Damage.full
LeanGtk.Damage.instDecidableContains
LeanGtk.Damage.onSurface
LeanGtk.Damage.outside_union
LeanGtk.Damage.region
LeanGtk.Damage.siblings
LeanGtk.Damage.union
LeanGtk.damage
LeanGtk.damage_sound
LeanGtk.frame
LeanGtk.frame_equation
LeanGtk.frame_get
LeanGtk.frame_premul
LeanGtk.instDecidableEqClip
LeanGtk.instDecidableEqClip.decEq
LeanGtk.instDecidableEqGradient
LeanGtk.instDecidableEqGradient.decEq
LeanGtk.instDecidableEqMask
LeanGtk.instDecidableEqMask.decEq
LeanGtk.instDecidableEqPaint
LeanGtk.instDecidableEqPaint.decEq
LeanGtk.instDecidableEqShadow
LeanGtk.instDecidableEqShadow.decEq
LeanGtk.instDecidableEqSurface
LeanGtk.instDecidableEqSurface.decEq
LeanGtk.repaint
```

### `LeanGtk.Graphics.Deflate`

```text
LeanGtk.Deflate.BitW
LeanGtk.Deflate.BitW.acc
LeanGtk.Deflate.BitW.buf
LeanGtk.Deflate.BitW.finish
LeanGtk.Deflate.BitW.flush
LeanGtk.Deflate.BitW.mk
LeanGtk.Deflate.BitW.n
LeanGtk.Deflate.BitW.put
LeanGtk.Deflate.BitW.putLit
LeanGtk.Deflate.BitW.putMatch
LeanGtk.Deflate.Ref.BitWriter
LeanGtk.Deflate.Ref.BitWriter.acc
LeanGtk.Deflate.Ref.BitWriter.buf
LeanGtk.Deflate.Ref.BitWriter.empty
LeanGtk.Deflate.Ref.BitWriter.finish
LeanGtk.Deflate.Ref.BitWriter.flush
LeanGtk.Deflate.Ref.BitWriter.mk
LeanGtk.Deflate.Ref.BitWriter.n
LeanGtk.Deflate.Ref.BitWriter.put
LeanGtk.Deflate.Ref.BitWriter.putCode
LeanGtk.Deflate.Ref.BitWriter.putLit
LeanGtk.Deflate.Ref.BitWriter.putMatch
LeanGtk.Deflate.Ref.deflateFixed
LeanGtk.Deflate.Ref.findBase
LeanGtk.Deflate.Ref.findMatch
LeanGtk.Deflate.Ref.fixedGo
LeanGtk.Deflate.Ref.hash3
LeanGtk.Deflate.Ref.matchLen
LeanGtk.Deflate.Ref.rev
LeanGtk.Deflate.adlerTrailer
LeanGtk.Deflate.be32
LeanGtk.Deflate.deflateFixed
LeanGtk.Deflate.deflateStored
LeanGtk.Deflate.deflateStoredFast
LeanGtk.Deflate.deflateStoredFrom
LeanGtk.Deflate.deflateStoredFrom_size
LeanGtk.Deflate.deflateStored_eq_fast
LeanGtk.Deflate.deflateStored_size
LeanGtk.Deflate.deflateStored_size_le
LeanGtk.Deflate.distBase
LeanGtk.Deflate.distExtra
LeanGtk.Deflate.distTable
LeanGtk.Deflate.fixedGo
LeanGtk.Deflate.getElem_mid
LeanGtk.Deflate.hash3
LeanGtk.Deflate.le16
LeanGtk.Deflate.lenBase
LeanGtk.Deflate.lenExtra
LeanGtk.Deflate.litTable
LeanGtk.Deflate.matchAt
LeanGtk.Deflate.matchLen
LeanGtk.Deflate.rd
LeanGtk.Deflate.scanDown
LeanGtk.Deflate.shl_or_eq
LeanGtk.Deflate.storedBlock
LeanGtk.Deflate.storedBlockCount
LeanGtk.Deflate.storedBlock_size
LeanGtk.Deflate.storedGo
LeanGtk.Deflate.storedGo_eq
LeanGtk.Deflate.storedHeader
LeanGtk.Deflate.zlibFixed
LeanGtk.Deflate.zlibHeader
LeanGtk.Deflate.zlibStored
LeanGtk.Deflate.zlibStored_size
LeanGtk.Deflate.zlibWrap
```

### `LeanGtk.Graphics.Denote`

```text
LeanGtk.DisplayList.borderPath
LeanGtk.DisplayList.clipByte
LeanGtk.DisplayList.coverage
LeanGtk.DisplayList.coverageFill
LeanGtk.DisplayList.coverage_eq_fill
LeanGtk.DisplayList.denote
LeanGtk.DisplayList.denote_append
LeanGtk.DisplayList.denote_clip
LeanGtk.DisplayList.denote_clip_rect
LeanGtk.DisplayList.denote_cons
LeanGtk.DisplayList.denote_empty
LeanGtk.DisplayList.denote_opacityGroup
LeanGtk.DisplayList.draw
LeanGtk.DisplayList.edges
LeanGtk.DisplayList.eval
LeanGtk.DisplayList.evalChildren
LeanGtk.DisplayList.localPoint
LeanGtk.DisplayList.pixelBox
LeanGtk.DisplayList.sampleImage
LeanGtk.DisplayList.samplePaint
LeanGtk.Px
LeanGtk.Rgba.modulate
LeanGtk.Rgba.modulate_full
LeanGtk.Rgba.modulate_zero
LeanGtk.«term⟦_⟧»
```

### `LeanGtk.Graphics.DisplayList`

```text
LeanGtk.DisplayList
LeanGtk.DisplayList.WellFormed
LeanGtk.DisplayList.border
LeanGtk.DisplayList.clip
LeanGtk.DisplayList.container
LeanGtk.DisplayList.fill
LeanGtk.DisplayList.glyphRun
LeanGtk.DisplayList.image
LeanGtk.DisplayList.instDecidableWellFormed
LeanGtk.DisplayList.opacityGroup
LeanGtk.DisplayList.roundedRect
LeanGtk.DisplayList.shadow
LeanGtk.DisplayList.stroke
LeanGtk.DisplayList.transform
LeanGtk.DisplayList.validate
LeanGtk.ImageFilter
LeanGtk.ImageFilter.bilinear
LeanGtk.ImageFilter.nearest
LeanGtk.OutlineGlyph
LeanGtk.OutlineGlyph.mk
LeanGtk.OutlineGlyph.outline
LeanGtk.OutlineGlyph.placement
LeanGtk.instDecidableEqImageFilter
LeanGtk.instDecidableEqOutlineGlyph
LeanGtk.instDecidableEqOutlineGlyph.decEq
LeanGtk.instInhabitedDisplayList
LeanGtk.instInhabitedImageFilter
LeanGtk.instInhabitedOutlineGlyph
LeanGtk.instReprImageFilter
LeanGtk.instReprImageFilter.repr
LeanGtk.instReprOutlineGlyph
LeanGtk.instReprOutlineGlyph.repr
```

### `LeanGtk.Graphics.Fill`

```text
LeanGtk.Raster.RState
LeanGtk.Raster.RState.active
LeanGtk.Raster.RState.idx
LeanGtk.Raster.RState.mk
LeanGtk.Raster.RState.out
LeanGtk.Raster.RState.steps
LeanGtk.Raster.activate
LeanGtk.Raster.activate_inv
LeanGtk.Raster.addSpan
LeanGtk.Raster.ceilSub
LeanGtk.Raster.crossStep
LeanGtk.Raster.crossings
LeanGtk.Raster.edgeBBox
LeanGtk.Raster.edgeBBox.go
LeanGtk.Raster.fill
LeanGtk.Raster.fillCounted
LeanGtk.Raster.fillCounted_fst
LeanGtk.Raster.fillCounted_steps_le
LeanGtk.Raster.fill_dims_le
LeanGtk.Raster.floorSub
LeanGtk.Raster.instInhabitedRState
LeanGtk.Raster.maskRect
LeanGtk.Raster.maskRect_le
LeanGtk.Raster.pushRow
LeanGtk.Raster.pushRow_size
LeanGtk.Raster.rowLoop
LeanGtk.Raster.rowLoop_inv
LeanGtk.Raster.rowLoop_out_size
LeanGtk.Raster.rowStep
LeanGtk.Raster.rowStep_inv
LeanGtk.Raster.sampleLoop
LeanGtk.Raster.sortEdges
LeanGtk.Raster.sweep
LeanGtk.Raster.sweepStep
```

### `LeanGtk.Graphics.FillLemmas`

```text
LeanGtk.Raster.FillProof.Inv
LeanGtk.Raster.FillProof.SInv
LeanGtk.Raster.FillProof.Sorted
LeanGtk.Raster.FillProof.SortedY
LeanGtk.Raster.FillProof.Within
LeanGtk.Raster.FillProof.activate_row
LeanGtk.Raster.FillProof.activate_spec
LeanGtk.Raster.FillProof.add_natSum_congr
LeanGtk.Raster.FillProof.any_edges
LeanGtk.Raster.FillProof.area_eq_zero
LeanGtk.Raster.FillProof.cellIn
LeanGtk.Raster.FillProof.cellIn_crossings
LeanGtk.Raster.FillProof.cellIn_edges
LeanGtk.Raster.FillProof.cellIn_perm
LeanGtk.Raster.FillProof.cell_step
LeanGtk.Raster.FillProof.crossOf
LeanGtk.Raster.FillProof.crossings_spec
LeanGtk.Raster.FillProof.edgeBBox_go
LeanGtk.Raster.FillProof.edgeBBox_within
LeanGtk.Raster.FillProof.foldl_crossStep
LeanGtk.Raster.FillProof.foldl_sweepStep_inv
LeanGtk.Raster.FillProof.insideAt_of_left
LeanGtk.Raster.FillProof.insideAt_of_right
LeanGtk.Raster.FillProof.insideAt_outside
LeanGtk.Raster.FillProof.inv_init
LeanGtk.Raster.FillProof.natSum_interval
LeanGtk.Raster.FillProof.natSum_succ'
LeanGtk.Raster.FillProof.perm_any
LeanGtk.Raster.FillProof.perm_sum_int
LeanGtk.Raster.FillProof.psum
LeanGtk.Raster.FillProof.psum_addSpan
LeanGtk.Raster.FillProof.psum_modify
LeanGtk.Raster.FillProof.psum_replicate
LeanGtk.Raster.FillProof.pushRow_rd
LeanGtk.Raster.FillProof.rowLoop_rd
LeanGtk.Raster.FillProof.rowStep_spec
LeanGtk.Raster.FillProof.sampleLoop_psum
LeanGtk.Raster.FillProof.sortEdges_perm
LeanGtk.Raster.FillProof.sortEdges_sorted
LeanGtk.Raster.FillProof.sweepStep_inv
LeanGtk.Raster.FillProof.sweep_psum
LeanGtk.Raster.FillProof.wnL
LeanGtk.Raster.FillProof.wnL_all
LeanGtk.Raster.FillProof.wnL_append
LeanGtk.Raster.FillProof.wnL_edges
LeanGtk.Raster.FillProof.wnL_nil
LeanGtk.Raster.FillProof.xAt_bounds
LeanGtk.Raster.fill_eq_spec
```

### `LeanGtk.Graphics.Flatten`

```text
LeanGtk.Raster.Config
LeanGtk.Raster.Config.arcCap
LeanGtk.Raster.Config.arcSegCap
LeanGtk.Raster.Config.coordLimit
LeanGtk.Raster.Config.curveSegCap
LeanGtk.Raster.Config.maxDashSteps
LeanGtk.Raster.Config.mk
LeanGtk.Raster.Config.ofLimits
LeanGtk.Raster.Config.ofLimits_default
LeanGtk.Raster.Config.one_le_segCap
LeanGtk.Raster.Config.polyCap
LeanGtk.Raster.Config.segCap
LeanGtk.Raster.Config.tol
LeanGtk.Raster.Config.vSamples
LeanGtk.Raster.DPath
LeanGtk.Raster.DPath.ofPath
LeanGtk.Raster.DPath.ofPath_size
LeanGtk.Raster.DSeg
LeanGtk.Raster.DSeg.closePath
LeanGtk.Raster.DSeg.curveTo
LeanGtk.Raster.DSeg.lineTo
LeanGtk.Raster.DSeg.moveTo
LeanGtk.Raster.Edge
LeanGtk.Raster.Edge.mk
LeanGtk.Raster.Edge.wind
LeanGtk.Raster.Edge.x0
LeanGtk.Raster.Edge.x1
LeanGtk.Raster.Edge.y0
LeanGtk.Raster.Edge.y1
LeanGtk.Raster.FPt
LeanGtk.Raster.FPt.mk
LeanGtk.Raster.FPt.ofPt
LeanGtk.Raster.FPt.x
LeanGtk.Raster.FPt.y
LeanGtk.Raster.FState
LeanGtk.Raster.FState.cur
LeanGtk.Raster.FState.edges
LeanGtk.Raster.FState.mk
LeanGtk.Raster.FState.start
LeanGtk.Raster.PState
LeanGtk.Raster.PState.cur
LeanGtk.Raster.PState.mk
LeanGtk.Raster.PState.segs
LeanGtk.Raster.PState.start
LeanGtk.Raster.PState.step
LeanGtk.Raster.absLe
LeanGtk.Raster.bez
LeanGtk.Raster.bezAt
LeanGtk.Raster.bezAtW
LeanGtk.Raster.bezAt_eq_bezAtW
LeanGtk.Raster.bezAt_near
LeanGtk.Raster.bezCoordW
LeanGtk.Raster.bezCoordW_eq
LeanGtk.Raster.bezDD
LeanGtk.Raster.bezDD_bound
LeanGtk.Raster.bezNum
LeanGtk.Raster.bezNumW
LeanGtk.Raster.bezNumW_ofInt
LeanGtk.Raster.bezNum_bound
LeanGtk.Raster.bezNum_d3
LeanGtk.Raster.bezNum_eq
LeanGtk.Raster.bezNum_fd0
LeanGtk.Raster.bezOk
LeanGtk.Raster.bezOk_iff
LeanGtk.Raster.bez_sub_chord
LeanGtk.Raster.bmod64
LeanGtk.Raster.chordDev
LeanGtk.Raster.chord_err
LeanGtk.Raster.clampCoord
LeanGtk.Raster.cubicFD
LeanGtk.Raster.cubicFDW
LeanGtk.Raster.cubicFD_eq
LeanGtk.Raster.cubicFD_eq_cubicFDW
LeanGtk.Raster.cubicLoop
LeanGtk.Raster.cubicLoopFD
LeanGtk.Raster.cubicLoopFDW
LeanGtk.Raster.cubicLoopFDW_eq
LeanGtk.Raster.cubicLoopFD_eq
LeanGtk.Raster.cubicVertex
LeanGtk.Raster.cubic_flatten_err
LeanGtk.Raster.dd2
LeanGtk.Raster.dd2_bounds
LeanGtk.Raster.defaultCoordLimit
LeanGtk.Raster.devPt
LeanGtk.Raster.fdivW
LeanGtk.Raster.fdivW_toInt
LeanGtk.Raster.fits30
LeanGtk.Raster.fits31
LeanGtk.Raster.fits31_iff
LeanGtk.Raster.flatness
LeanGtk.Raster.flatten
LeanGtk.Raster.flattenCubic
LeanGtk.Raster.flattenCubic_size
LeanGtk.Raster.flattenPath
LeanGtk.Raster.flattenPath_size_le
LeanGtk.Raster.flattenSeg
LeanGtk.Raster.flatten_err
LeanGtk.Raster.flatten_err_tol
LeanGtk.Raster.flatten_size_le
LeanGtk.Raster.hullOutside
LeanGtk.Raster.instDecidableEqDSeg
LeanGtk.Raster.instDecidableEqDSeg.decEq
LeanGtk.Raster.instDecidableEqEdge
LeanGtk.Raster.instDecidableEqEdge.decEq
LeanGtk.Raster.instDecidableEqFPt
LeanGtk.Raster.instDecidableEqFPt.decEq
LeanGtk.Raster.instInhabitedConfig
LeanGtk.Raster.instInhabitedDSeg
LeanGtk.Raster.instInhabitedEdge
LeanGtk.Raster.instInhabitedFPt
LeanGtk.Raster.instInhabitedFState
LeanGtk.Raster.instInhabitedPState
LeanGtk.Raster.instReprConfig
LeanGtk.Raster.instReprConfig.repr
LeanGtk.Raster.instReprDSeg
LeanGtk.Raster.instReprDSeg.repr
LeanGtk.Raster.instReprEdge
LeanGtk.Raster.instReprEdge.repr
LeanGtk.Raster.instReprFPt
LeanGtk.Raster.instReprFPt.repr
LeanGtk.Raster.lerp
LeanGtk.Raster.mul_within
LeanGtk.Raster.ofInt_add_eq
LeanGtk.Raster.polygonEdges
LeanGtk.Raster.pushLine
LeanGtk.Raster.pushLine_size
LeanGtk.Raster.quadBez
LeanGtk.Raster.quad_elevate_exact
LeanGtk.Raster.roundDivI
LeanGtk.Raster.roundDivI_err
LeanGtk.Raster.roundDivI_near
LeanGtk.Raster.roundDivW
LeanGtk.Raster.roundDivW_bez
LeanGtk.Raster.roundDivW_toInt
LeanGtk.Raster.segCount
LeanGtk.Raster.segCountGo
LeanGtk.Raster.segCount_spec
LeanGtk.Raster.segCount_tol_of_cap
LeanGtk.Raster.subUnit
LeanGtk.Raster.toInt64_toInt
LeanGtk.Raster.toSub
LeanGtk.Raster.toSubW
LeanGtk.Raster.toSub_eq_roundHalf
LeanGtk.Raster.toSub_eq_toSubW
```

### `LeanGtk.Graphics.Image`

```text
LeanGtk.Image
LeanGtk.Image.bilerp
LeanGtk.Image.bilerpChan
LeanGtk.Image.bilerpChan_le
LeanGtk.Image.bilerpChan_le_alpha
LeanGtk.Image.bilerp_chan
LeanGtk.Image.bilerp_spec
LeanGtk.Image.bilerp_zero
LeanGtk.Image.bilinChan
LeanGtk.Image.bilinChan_bounds
LeanGtk.Image.bilinChan_bounds_of
LeanGtk.Image.bilinChan_eq_weighted
LeanGtk.Image.bilinChan_mono
LeanGtk.Image.bilinChan_zero
LeanGtk.Image.bilinWeights
LeanGtk.Image.bilinWeights_sum
LeanGtk.Image.chanAt_ofFn
LeanGtk.Image.clampIdx
LeanGtk.Image.ediv_range
LeanGtk.Image.fitBox
LeanGtk.Image.fitBox_spec
LeanGtk.Image.frac
LeanGtk.Image.frac_lt
LeanGtk.Image.genByte
LeanGtk.Image.generate
LeanGtk.Image.generate_eq_ok
LeanGtk.Image.generate_isOk
LeanGtk.Image.get_ofFn
LeanGtk.Image.lerpW
LeanGtk.Image.lerpW_bounds
LeanGtk.Image.lerpW_mono
LeanGtk.Image.letterbox
LeanGtk.Image.letterboxMap
LeanGtk.Image.letterboxMap_lt
LeanGtk.Image.letterbox_spec
LeanGtk.Image.ofFn
LeanGtk.Image.ofFn_h
LeanGtk.Image.ofFn_premul
LeanGtk.Image.ofFn_w
LeanGtk.Image.rows_size
LeanGtk.Image.sampleBilinear
LeanGtk.Image.sampleBilinear_bounds
LeanGtk.Image.sampleBilinear_centre
LeanGtk.Image.scaleBilinear
LeanGtk.Image.scaleBilinear_spec
LeanGtk.Image.scaleNearest
LeanGtk.Image.scaleNearest_isOk
LeanGtk.Image.scaleNearest_spec
LeanGtk.Image.tap0
LeanGtk.Image.taps
LeanGtk.Image.toNat_ofNat_le
```

### `LeanGtk.Graphics.Inflate`

```text
LeanGtk.Inflate.CodeKind
LeanGtk.Inflate.CodeKind.codeLengths
LeanGtk.Inflate.CodeKind.litOrDist
LeanGtk.Inflate.Huffman
LeanGtk.Inflate.Huffman.counts
LeanGtk.Inflate.Huffman.mk
LeanGtk.Inflate.Huffman.ofTables
LeanGtk.Inflate.Huffman.symbols
LeanGtk.Inflate.Huffman.table
LeanGtk.Inflate.Huffman.table_ok
LeanGtk.Inflate.Out
LeanGtk.Inflate.bitAt
LeanGtk.Inflate.bitAt_some
LeanGtk.Inflate.blockBodyW
LeanGtk.Inflate.blockBodyW_bound
LeanGtk.Inflate.blockBodyW_fst
LeanGtk.Inflate.blocks
LeanGtk.Inflate.blocksW
LeanGtk.Inflate.blocksW_bound
LeanGtk.Inflate.blocksW_fst
LeanGtk.Inflate.blocks_deflateStoredFrom
LeanGtk.Inflate.blocks_storedBlock
LeanGtk.Inflate.build
LeanGtk.Inflate.buildCost
LeanGtk.Inflate.clOrder
LeanGtk.Inflate.clOrder_take_length
LeanGtk.Inflate.codes
LeanGtk.Inflate.codesW
LeanGtk.Inflate.codesW_bound
LeanGtk.Inflate.codesW_fst
LeanGtk.Inflate.copyBack
LeanGtk.Inflate.copyBackFast
LeanGtk.Inflate.copyBack_eq_fast
LeanGtk.Inflate.copyBack_getElem
LeanGtk.Inflate.copyBack_size
LeanGtk.Inflate.countLengths
LeanGtk.Inflate.decodeGo
LeanGtk.Inflate.decodeGoB
LeanGtk.Inflate.decodeGoB_decodeGo
LeanGtk.Inflate.decodeGoB_some
LeanGtk.Inflate.decodeGoW
LeanGtk.Inflate.decodeGoW_fst
LeanGtk.Inflate.decodeGoW_ok
LeanGtk.Inflate.decodeGoW_snd_le
LeanGtk.Inflate.decodeSym
LeanGtk.Inflate.decodeSymW
LeanGtk.Inflate.decodeSymW_fst
LeanGtk.Inflate.decodeSymW_ok
LeanGtk.Inflate.decodeSymW_snd_le
LeanGtk.Inflate.decodeSym_eq
LeanGtk.Inflate.fixedDist
LeanGtk.Inflate.fixedLit
LeanGtk.Inflate.fixedLitLengths
LeanGtk.Inflate.getElem_push_eq'
LeanGtk.Inflate.getElem_push_lt'
LeanGtk.Inflate.inflate
LeanGtk.Inflate.inflateAt
LeanGtk.Inflate.inflateAtW
LeanGtk.Inflate.inflateAtW_fst
LeanGtk.Inflate.inflateAtW_steps_le
LeanGtk.Inflate.inflateAtW_steps_le_of_ok
LeanGtk.Inflate.inflateAt_cap
LeanGtk.Inflate.inflateW
LeanGtk.Inflate.inflateW_fst
LeanGtk.Inflate.inflateW_steps_le
LeanGtk.Inflate.inflate_deflateStored
LeanGtk.Inflate.inflate_size_le
LeanGtk.Inflate.instDecidableEqCodeKind
LeanGtk.Inflate.instInhabitedHuffman
LeanGtk.Inflate.leftOver
LeanGtk.Inflate.leftOver.go
LeanGtk.Inflate.limitErr
LeanGtk.Inflate.mkTable
LeanGtk.Inflate.offsets
LeanGtk.Inflate.okExtra
LeanGtk.Inflate.or4_mod_eight
LeanGtk.Inflate.peek9
LeanGtk.Inflate.peek9_bit
LeanGtk.Inflate.postD
LeanGtk.Inflate.postL
LeanGtk.Inflate.postW
LeanGtk.Inflate.readBits
LeanGtk.Inflate.readBits_ok
LeanGtk.Inflate.readBits_storedBlock
LeanGtk.Inflate.readClLengths
LeanGtk.Inflate.readClLengths_ok
LeanGtk.Inflate.readDynamic
LeanGtk.Inflate.readDynamicW
LeanGtk.Inflate.readDynamicW_bound
LeanGtk.Inflate.readDynamicW_fst
LeanGtk.Inflate.readLengths
LeanGtk.Inflate.readLengthsW
LeanGtk.Inflate.readLengthsW_bound
LeanGtk.Inflate.readLengthsW_fst
LeanGtk.Inflate.repeatTo
LeanGtk.Inflate.repeatTo_spec
LeanGtk.Inflate.shiftRight_and_one
LeanGtk.Inflate.src9
LeanGtk.Inflate.stored
LeanGtk.Inflate.storedW
LeanGtk.Inflate.storedW_bound
LeanGtk.Inflate.storedW_fst
LeanGtk.Inflate.stored_storedBlock
LeanGtk.Inflate.tableCost
LeanGtk.Inflate.tableEntry
LeanGtk.Inflate.truncated
LeanGtk.Inflate.twoPow
LeanGtk.Inflate.twoPow_getD
LeanGtk.Inflate.window_bit
LeanGtk.Inflate.zlibDecode
LeanGtk.Inflate.zlibDecodeOut
LeanGtk.Inflate.zlibDecodeOutW
LeanGtk.Inflate.zlibDecodeOutW_fst
LeanGtk.Inflate.zlibDecodeOutW_snd
LeanGtk.Inflate.zlibDecodeOut_cap
LeanGtk.Inflate.zlibDecodeW
LeanGtk.Inflate.zlibDecodeW_fst
LeanGtk.Inflate.zlibDecodeW_steps_le
LeanGtk.Inflate.zlibDecodeW_steps_le_of_ok
LeanGtk.Inflate.zlibDecode_cap
LeanGtk.Inflate.zlibDecode_size_le
LeanGtk.Inflate.zlibDecode_zlibStored
```

### `LeanGtk.Graphics.Mask`

```text
LeanGtk.Mask
LeanGtk.Mask.bounds
LeanGtk.Mask.data
LeanGtk.Mask.empty
LeanGtk.Mask.get
LeanGtk.Mask.getIdx
LeanGtk.Mask.get_eq_getIdx
LeanGtk.Mask.get_ofFn
LeanGtk.Mask.get_of_not_contains
LeanGtk.Mask.h
LeanGtk.Mask.idx_lt
LeanGtk.Mask.instInhabited
LeanGtk.Mask.mk
LeanGtk.Mask.ofFn
LeanGtk.Mask.size_eq
LeanGtk.Mask.total
LeanGtk.Mask.w
LeanGtk.Mask.x0
LeanGtk.Mask.y0
```

### `LeanGtk.Graphics.Opaque`

```text
LeanGtk.DisplayList.opaqueRegion
LeanGtk.DisplayList.opaqueRegion_iff
LeanGtk.DisplayList.skip_opaque_prefix
```

### `LeanGtk.Graphics.Paint`

```text
LeanGtk.Gradient
LeanGtk.Gradient.castStops
LeanGtk.Gradient.lerpChan
LeanGtk.Gradient.lerpChan_bounds
LeanGtk.Gradient.lerpChan_eq_round
LeanGtk.Gradient.lerpChan_le_alpha
LeanGtk.Gradient.lerpChan_mono
LeanGtk.Gradient.lerpQ
LeanGtk.Gradient.lerpRgba
LeanGtk.Gradient.lerpRgbaChan
LeanGtk.Gradient.lerpRgbaChan_le
LeanGtk.Gradient.lerpRgba_chan
LeanGtk.Gradient.mk
LeanGtk.Gradient.mul_self_nonneg
LeanGtk.Gradient.param16
LeanGtk.Gradient.param16_radial
LeanGtk.Gradient.paramQ
LeanGtk.Gradient.pixelCentre
LeanGtk.Gradient.q16
LeanGtk.Gradient.quantStops
LeanGtk.Gradient.radiusSqQ
LeanGtk.Gradient.radiusSqQ_nonneg
LeanGtk.Gradient.ramp16
LeanGtk.Gradient.ramp16_at_stop
LeanGtk.Gradient.ramp16_eq_round
LeanGtk.Gradient.rampQ
LeanGtk.Gradient.roundHalf_div
LeanGtk.Gradient.shape
LeanGtk.Gradient.stops
LeanGtk.Gradient.toGrad
LeanGtk.Gradient.toNat_ofNat_le
LeanGtk.GradientShape
LeanGtk.GradientShape.linear
LeanGtk.GradientShape.radial
LeanGtk.Paint
LeanGtk.Paint.color8
LeanGtk.Paint.color8_at_stop
LeanGtk.Paint.color8_eq_round
LeanGtk.Paint.color8_linear_at_stop
LeanGtk.Paint.color8_solid
LeanGtk.Paint.gradient
LeanGtk.Paint.linear
LeanGtk.Paint.linearColorQ
LeanGtk.Paint.radial
LeanGtk.Paint.solid
LeanGtk.instDecidableEqGradientShape
LeanGtk.instDecidableEqGradientShape.decEq
LeanGtk.instInhabitedGradientShape
LeanGtk.instReprGradientShape
LeanGtk.instReprGradientShape.repr
```

### `LeanGtk.Graphics.Path`

```text
LeanGtk.Path
LeanGtk.Path.append
LeanGtk.Path.circle
LeanGtk.Path.clampRadius
LeanGtk.Path.close
LeanGtk.Path.cmds
LeanGtk.Path.cubicTo
LeanGtk.Path.ellipse
LeanGtk.Path.empty
LeanGtk.Path.instAppend
LeanGtk.Path.kappa
LeanGtk.Path.line
LeanGtk.Path.lineTo
LeanGtk.Path.mapPts
LeanGtk.Path.mk
LeanGtk.Path.moveTo
LeanGtk.Path.ofRect
LeanGtk.Path.ofRoundedRect
LeanGtk.Path.push
LeanGtk.Path.quadTo
LeanGtk.Path.rect
LeanGtk.Path.roundedRect
LeanGtk.Path.transform
LeanGtk.Path.transform_comp
LeanGtk.Path.transform_id
LeanGtk.Path.transform_size
LeanGtk.PathCmd
LeanGtk.PathCmd.close
LeanGtk.PathCmd.cubicTo
LeanGtk.PathCmd.endPt?
LeanGtk.PathCmd.lineTo
LeanGtk.PathCmd.mapPts
LeanGtk.PathCmd.mapPts_comp
LeanGtk.PathCmd.mapPts_id
LeanGtk.PathCmd.moveTo
LeanGtk.PathCmd.quadTo
LeanGtk.elevate
LeanGtk.elevate1
LeanGtk.instDecidableEqPath
LeanGtk.instDecidableEqPath.decEq
LeanGtk.instDecidableEqPathCmd
LeanGtk.instDecidableEqPathCmd.decEq
LeanGtk.instInhabitedPath
LeanGtk.instInhabitedPathCmd
LeanGtk.instReprPath
LeanGtk.instReprPath.repr
LeanGtk.instReprPathCmd
LeanGtk.instReprPathCmd.repr
```

### `LeanGtk.Graphics.PixelFormat`

```text
LeanGtk.PixelFormat
LeanGtk.PixelFormat.all
LeanGtk.PixelFormat.argb
LeanGtk.PixelFormat.bgra
LeanGtk.PixelFormat.bgrx
LeanGtk.PixelFormat.decode
LeanGtk.PixelFormat.decode_encode
LeanGtk.PixelFormat.dst
LeanGtk.PixelFormat.encode
LeanGtk.PixelFormat.encodeRgba
LeanGtk.PixelFormat.fromServerRow
LeanGtk.PixelFormat.fromServerRow_toServerRow
LeanGtk.PixelFormat.rd_fromServerRow
LeanGtk.PixelFormat.rd_toServerRow
LeanGtk.PixelFormat.rgba
LeanGtk.PixelFormat.size_fromServerRow
LeanGtk.PixelFormat.size_toServerRow
LeanGtk.PixelFormat.src
LeanGtk.PixelFormat.toServerRow
LeanGtk.PixelFormat.xrgb
LeanGtk.Surface.fromServerRow_toServerRow_row
LeanGtk.Surface.rectBytes
LeanGtk.Surface.rectBytes_spec
LeanGtk.Surface.rectBytes_spec_raw
LeanGtk.instDecidableEqPixelFormat
LeanGtk.instInhabitedPixelFormat
LeanGtk.instReprPixelFormat
LeanGtk.instReprPixelFormat.repr
```

### `LeanGtk.Graphics.Png.ChunkLemmas`

```text
LeanGtk.Png.Chunks.header_ihdrData
LeanGtk.Png.Chunks.parseChunks_ihdr
LeanGtk.Png.Chunks.readChunk_chunk
LeanGtk.Png.Chunks.readRest_idat
LeanGtk.Png.Chunks.readRest_iend
LeanGtk.Png.Chunks.read_signature
LeanGtk.Png.Chunks.rgbaHeader
```

### `LeanGtk.Graphics.Png.Chunks`

```text
LeanGtk.Png.Chunks
LeanGtk.Png.Chunks.Stage
LeanGtk.Png.Chunks.Stage.afterData
LeanGtk.Png.Chunks.Stage.beforeData
LeanGtk.Png.Chunks.Stage.inData
LeanGtk.Png.Chunks.colorType
LeanGtk.Png.Chunks.depth
LeanGtk.Png.Chunks.h
LeanGtk.Png.Chunks.header
LeanGtk.Png.Chunks.idat
LeanGtk.Png.Chunks.instDecidableEqStage
LeanGtk.Png.Chunks.interlace
LeanGtk.Png.Chunks.mk
LeanGtk.Png.Chunks.palette
LeanGtk.Png.Chunks.readChunk
LeanGtk.Png.Chunks.readRest
LeanGtk.Png.Chunks.tPLTE
LeanGtk.Png.Chunks.tTRNS
LeanGtk.Png.Chunks.transparency
LeanGtk.Png.Chunks.validDepth
LeanGtk.Png.Chunks.validType
LeanGtk.Png.Chunks.w
LeanGtk.Png.parseChunks
```

### `LeanGtk.Graphics.Png.Decode`

```text
LeanGtk.Png.Chunks.format
LeanGtk.Png.decode
LeanGtk.Png.decode_of_parse
LeanGtk.Png.decode_stored_of_parse
```

### `LeanGtk.Graphics.Png.Encode`

```text
LeanGtk.Png.Compression
LeanGtk.Png.Compression.fixed
LeanGtk.Png.Compression.stored
LeanGtk.Png.be32
LeanGtk.Png.be32_size
LeanGtk.Png.chanOf
LeanGtk.Png.chunk
LeanGtk.Png.chunk_size
LeanGtk.Png.compress
LeanGtk.Png.encode
LeanGtk.Png.encodeWith
LeanGtk.Png.encodeWith_size
LeanGtk.Png.encodeWith_stored_size
LeanGtk.Png.encode_ok
LeanGtk.Png.idatCount
LeanGtk.Png.idatGo
LeanGtk.Png.idatGo_size
LeanGtk.Png.idatMax
LeanGtk.Png.ihdrData
LeanGtk.Png.ihdrData_size
LeanGtk.Png.instDecidableEqCompression
LeanGtk.Png.instInhabitedCompression
LeanGtk.Png.instReprCompression
LeanGtk.Png.instReprCompression.repr
LeanGtk.Png.scanByte
LeanGtk.Png.scanlines
LeanGtk.Png.scanlines_spec
LeanGtk.Png.sideOk
LeanGtk.Png.signature
LeanGtk.Png.straightAt
LeanGtk.Png.straight_eq
LeanGtk.Png.tIDAT
LeanGtk.Png.tIEND
LeanGtk.Png.tIHDR
```

### `LeanGtk.Graphics.Png.ParseLemmas`

```text
LeanGtk.Png.idatGo_prefix
LeanGtk.Png.parseChunks_encodeWith
LeanGtk.Png.readRest_idatGo
```

### `LeanGtk.Graphics.Png.PixelLemmas`

```text
LeanGtk.Png.decode_scanlines
LeanGtk.Png.expectedSize_scanlines
LeanGtk.Png.ofFn_scanlines
LeanGtk.Png.plainPixel_scanlines
```

### `LeanGtk.Graphics.Png.Pixels`

```text
LeanGtk.Png.Pixels.Format
LeanGtk.Png.Pixels.Format.bitDepth
LeanGtk.Png.Pixels.Format.colorType
LeanGtk.Png.Pixels.Format.height
LeanGtk.Png.Pixels.Format.interlaced
LeanGtk.Png.Pixels.Format.mk
LeanGtk.Png.Pixels.Format.palette
LeanGtk.Png.Pixels.Format.transparency
LeanGtk.Png.Pixels.Format.width
LeanGtk.Png.Pixels.decode
LeanGtk.Png.Pixels.decode_plain
LeanGtk.Png.Pixels.expectedSize
LeanGtk.Png.Pixels.expectedSize_rgba8
LeanGtk.Png.Pixels.plainPixel
LeanGtk.Png.Pixels.plainRows
LeanGtk.Png.Pixels.rgba8
```

### `LeanGtk.Graphics.Png.RoundTrip`

```text
LeanGtk.Png.decode_encode_fixed_of_zlib
LeanGtk.Png.decode_encode_of_zlib
LeanGtk.Png.decode_encode_stored
```

### `LeanGtk.Graphics.Render`

```text
LeanGtk.Surface.chanAt_mapRegion
LeanGtk.Surface.ext_chanAt
LeanGtk.Surface.ext_get
LeanGtk.Surface.get_mapRegion
LeanGtk.Surface.mapPixel
LeanGtk.Surface.mapRegion
LeanGtk.Surface.mapRegion_h
LeanGtk.Surface.mapRegion_premul
LeanGtk.Surface.mapRegion_w
LeanGtk.render
LeanGtk.render_congr
LeanGtk.render_eq_denote
LeanGtk.render_h
LeanGtk.render_inB
LeanGtk.render_outside_clip
LeanGtk.render_premul
LeanGtk.render_w
```

### `LeanGtk.Graphics.RenderCounted`

```text
LeanGtk.RenderWork.Budget
LeanGtk.RenderWork.Budget.add
LeanGtk.RenderWork.Budget.cost
LeanGtk.RenderWork.Budget.cost_add
LeanGtk.RenderWork.Budget.edgeCount
LeanGtk.RenderWork.Budget.mk
LeanGtk.RenderWork.Budget.nodes
LeanGtk.RenderWork.bound
LeanGtk.RenderWork.clipNodes
LeanGtk.RenderWork.height
LeanGtk.RenderWork.measure
LeanGtk.RenderWork.measureChildren
LeanGtk.RenderWork.visit
LeanGtk.RenderWork.visitChildren
LeanGtk.RenderWork.visit_spec
LeanGtk.RenderWork.width
LeanGtk.renderCounted
LeanGtk.renderCounted_spec
```

### `LeanGtk.Graphics.Stroke`

```text
LeanGtk.LineCap
LeanGtk.LineCap.butt
LeanGtk.LineCap.round
LeanGtk.LineCap.square
LeanGtk.LineJoin
LeanGtk.LineJoin.bevel
LeanGtk.LineJoin.miter
LeanGtk.LineJoin.round
LeanGtk.Raster.Stroke.Ctr
LeanGtk.Raster.Stroke.Ctr.fx
LeanGtk.Raster.Stroke.Ctr.fy
LeanGtk.Raster.Stroke.Ctr.mk
LeanGtk.Raster.Stroke.Ctr.ofFPt
LeanGtk.Raster.Stroke.Ctr.ofPt
LeanGtk.Raster.Stroke.Ctr.x
LeanGtk.Raster.Stroke.Ctr.y
LeanGtk.Raster.Stroke.DashSt
LeanGtk.Raster.Stroke.DashSt.fresh
LeanGtk.Raster.Stroke.DashSt.i
LeanGtk.Raster.Stroke.DashSt.idx
LeanGtk.Raster.Stroke.DashSt.mk
LeanGtk.Raster.Stroke.DashSt.rem
LeanGtk.Raster.Stroke.DashSt.s
LeanGtk.Raster.Stroke.Geo
LeanGtk.Raster.Stroke.Geo.make
LeanGtk.Raster.Stroke.Geo.metric
LeanGtk.Raster.Stroke.Geo.mk
LeanGtk.Raster.Stroke.Geo.pen
LeanGtk.Raster.Stroke.Metric
LeanGtk.Raster.Stroke.Metric.none
LeanGtk.Raster.Stroke.Metric.pen
LeanGtk.Raster.Stroke.Metric.user
LeanGtk.Raster.Stroke.Pen
LeanGtk.Raster.Stroke.Pen.circI
LeanGtk.Raster.Stroke.Pen.circM
LeanGtk.Raster.Stroke.Pen.circle
LeanGtk.Raster.Stroke.Pen.detPos
LeanGtk.Raster.Stroke.Pen.inv
LeanGtk.Raster.Stroke.Pen.lim
LeanGtk.Raster.Stroke.Pen.make
LeanGtk.Raster.Stroke.Pen.map
LeanGtk.Raster.Stroke.Pen.mk
LeanGtk.Raster.Stroke.Pen.polyCap
LeanGtk.Raster.Stroke.Pen.r
LeanGtk.Raster.Stroke.SegG
LeanGtk.Raster.Stroke.SegG.ax
LeanGtk.Raster.Stroke.SegG.ay
LeanGtk.Raster.Stroke.SegG.d
LeanGtk.Raster.Stroke.SegG.len
LeanGtk.Raster.Stroke.SegG.lim
LeanGtk.Raster.Stroke.SegG.mk
LeanGtk.Raster.Stroke.SegG.nx
LeanGtk.Raster.Stroke.SegG.ny
LeanGtk.Raster.Stroke.SegG.p
LeanGtk.Raster.Stroke.SegG.q
LeanGtk.Raster.Stroke.SegG.smooth
LeanGtk.Raster.Stroke.SegG.tx
LeanGtk.Raster.Stroke.SegG.ty
LeanGtk.Raster.Stroke.Sub
LeanGtk.Raster.Stroke.Sub.closed
LeanGtk.Raster.Stroke.Sub.drawn
LeanGtk.Raster.Stroke.Sub.mk
LeanGtk.Raster.Stroke.Sub.pts
LeanGtk.Raster.Stroke.SubState
LeanGtk.Raster.Stroke.SubState.cur
LeanGtk.Raster.Stroke.SubState.done
LeanGtk.Raster.Stroke.SubState.last
LeanGtk.Raster.Stroke.SubState.mk
LeanGtk.Raster.Stroke.SubState.start
LeanGtk.Raster.Stroke.along
LeanGtk.Raster.Stroke.arcCount
LeanGtk.Raster.Stroke.arcCountGo
LeanGtk.Raster.Stroke.arcCountGoI
LeanGtk.Raster.Stroke.area2
LeanGtk.Raster.Stroke.areaNeg
LeanGtk.Raster.Stroke.capEnd
LeanGtk.Raster.Stroke.capStart
LeanGtk.Raster.Stroke.circleTable
LeanGtk.Raster.Stroke.circleTableI
LeanGtk.Raster.Stroke.crossSign
LeanGtk.Raster.Stroke.cubicPts
LeanGtk.Raster.Stroke.dashEnd
LeanGtk.Raster.Stroke.dashEstimate
LeanGtk.Raster.Stroke.dashLoop
LeanGtk.Raster.Stroke.dashOf
LeanGtk.Raster.Stroke.dashSetup
LeanGtk.Raster.Stroke.dashStartGo
LeanGtk.Raster.Stroke.dashThrough
LeanGtk.Raster.Stroke.dminOf
LeanGtk.Raster.Stroke.dot
LeanGtk.Raster.Stroke.emit
LeanGtk.Raster.Stroke.fone
LeanGtk.Raster.Stroke.frameBits
LeanGtk.Raster.Stroke.gp
LeanGtk.Raster.Stroke.gq
LeanGtk.Raster.Stroke.gridQ
LeanGtk.Raster.Stroke.hairPen
LeanGtk.Raster.Stroke.instInhabitedCtr
LeanGtk.Raster.Stroke.instInhabitedDashSt
LeanGtk.Raster.Stroke.instInhabitedGeo
LeanGtk.Raster.Stroke.instInhabitedMetric
LeanGtk.Raster.Stroke.instInhabitedPen
LeanGtk.Raster.Stroke.instInhabitedSegG
LeanGtk.Raster.Stroke.instInhabitedSub
LeanGtk.Raster.Stroke.instInhabitedSubState
LeanGtk.Raster.Stroke.join
LeanGtk.Raster.Stroke.lin
LeanGtk.Raster.Stroke.miterOK
LeanGtk.Raster.Stroke.miterOf
LeanGtk.Raster.Stroke.mkSeg
LeanGtk.Raster.Stroke.mkSegs
LeanGtk.Raster.Stroke.norm2
LeanGtk.Raster.Stroke.off
LeanGtk.Raster.Stroke.offCoord
LeanGtk.Raster.Stroke.pSeg
LeanGtk.Raster.Stroke.padd
LeanGtk.Raster.Stroke.penPts
LeanGtk.Raster.Stroke.perp
LeanGtk.Raster.Stroke.psc
LeanGtk.Raster.Stroke.pushPoly
LeanGtk.Raster.Stroke.quadPts
LeanGtk.Raster.Stroke.smoothDmin
LeanGtk.Raster.Stroke.smoothMiterLimit
LeanGtk.Raster.Stroke.solidStep
LeanGtk.Raster.Stroke.solidSub
LeanGtk.Raster.Stroke.sqrtBits
LeanGtk.Raster.Stroke.sqrtDen
LeanGtk.Raster.Stroke.sqrtQ
LeanGtk.Raster.Stroke.sqrtScale
LeanGtk.Raster.Stroke.strokeDPath
LeanGtk.Raster.Stroke.strokePath
LeanGtk.Raster.Stroke.strokeSub
LeanGtk.Raster.Stroke.strokeSubs
LeanGtk.Raster.Stroke.subpaths
LeanGtk.Raster.Stroke.tipPt
LeanGtk.Raster.Stroke.toPt
LeanGtk.Raster.Stroke.totalLen
LeanGtk.Raster.Stroke.userToSub
LeanGtk.StrokeStyle
LeanGtk.StrokeStyle.cap
LeanGtk.StrokeStyle.dash
LeanGtk.StrokeStyle.dashOffset
LeanGtk.StrokeStyle.join
LeanGtk.StrokeStyle.miterLimit
LeanGtk.StrokeStyle.mk
LeanGtk.StrokeStyle.width
LeanGtk.instDecidableEqLineCap
LeanGtk.instDecidableEqLineJoin
LeanGtk.instDecidableEqStrokeStyle
LeanGtk.instDecidableEqStrokeStyle.decEq
LeanGtk.instInhabitedLineCap
LeanGtk.instInhabitedLineJoin
LeanGtk.instInhabitedStrokeStyle
LeanGtk.instReprLineCap
LeanGtk.instReprLineCap.repr
LeanGtk.instReprLineJoin
LeanGtk.instReprLineJoin.repr
LeanGtk.instReprStrokeStyle
LeanGtk.instReprStrokeStyle.repr
```

### `LeanGtk.Graphics.StrokeLemmas`

```text
LeanGtk.Raster.Stroke.Geo.make_polyCap
LeanGtk.Raster.Stroke.arcCountGoI_eq
LeanGtk.Raster.Stroke.arcCount_eq
LeanGtk.Raster.Stroke.capEnd_size
LeanGtk.Raster.Stroke.capStart_size
LeanGtk.Raster.Stroke.dashEnd_size
LeanGtk.Raster.Stroke.dashLoopC
LeanGtk.Raster.Stroke.dashLoopC_spec
LeanGtk.Raster.Stroke.dashLoop_size
LeanGtk.Raster.Stroke.dashThrough_size
LeanGtk.Raster.Stroke.dot_size
LeanGtk.Raster.Stroke.emit_size
LeanGtk.Raster.Stroke.gridQ_err
LeanGtk.Raster.Stroke.join_size
LeanGtk.Raster.Stroke.mkSegs_size
LeanGtk.Raster.Stroke.planCost
LeanGtk.Raster.Stroke.ptCount
LeanGtk.Raster.Stroke.pushPoly_size
LeanGtk.Raster.Stroke.solidSub_size
LeanGtk.Raster.Stroke.sqrtQ_eq
LeanGtk.Raster.Stroke.sqrtQ_rel
LeanGtk.Raster.Stroke.sqrtQ_spec
LeanGtk.Raster.Stroke.strokeDPathC
LeanGtk.Raster.Stroke.strokeDPathC_spec
LeanGtk.Raster.Stroke.strokeDPath_size_le
LeanGtk.Raster.Stroke.strokePathC
LeanGtk.Raster.Stroke.strokePathC_fst
LeanGtk.Raster.Stroke.strokePathC_steps_le
LeanGtk.Raster.Stroke.strokePath_size_le
LeanGtk.Raster.Stroke.strokeSubC
LeanGtk.Raster.Stroke.strokeSubC_spec
LeanGtk.Raster.Stroke.strokeSub_size
LeanGtk.Raster.Stroke.strokeSubsC
LeanGtk.Raster.Stroke.strokeSubsC_spec
LeanGtk.Raster.Stroke.strokeSubs_size
LeanGtk.Raster.Stroke.subpaths_bound
```

### `LeanGtk.Graphics.Surface`

```text
LeanGtk.Buf.build
LeanGtk.Buf.buildRows
LeanGtk.Buf.buildRows_row
LeanGtk.Buf.buildRows_spec
LeanGtk.Buf.build_spec
LeanGtk.Buf.ext_rd
LeanGtk.Buf.ite_neg
LeanGtk.Buf.ite_pos
LeanGtk.Buf.rd
LeanGtk.Buf.rd_copySlice
LeanGtk.Buf.rd_push
LeanGtk.Buf.rd_wr
LeanGtk.Buf.rd_wr4
LeanGtk.Buf.size_copySlice
LeanGtk.Buf.size_emptyWithCapacity
LeanGtk.Buf.size_set
LeanGtk.Buf.size_wr
LeanGtk.Buf.size_wr4
LeanGtk.Buf.wr
LeanGtk.Buf.wr4
LeanGtk.Rgba.chan
LeanGtk.Rgba.chan_le
LeanGtk.Rgba.ext_chan
LeanGtk.Surface
LeanGtk.Surface.Bounded
LeanGtk.Surface.FillInv
LeanGtk.Surface.InB
LeanGtk.Surface.Premul
LeanGtk.Surface.bounds
LeanGtk.Surface.bytes
LeanGtk.Surface.chanAt
LeanGtk.Surface.chanAt_copyRows
LeanGtk.Surface.chanAt_fillRect
LeanGtk.Surface.chanAt_of_inB
LeanGtk.Surface.chanAt_of_not_inB
LeanGtk.Surface.chanAt_set
LeanGtk.Surface.clampTo
LeanGtk.Surface.clampTo_le
LeanGtk.Surface.clampTo_of_le
LeanGtk.Surface.clipHi
LeanGtk.Surface.clipLo
LeanGtk.Surface.clip_mem
LeanGtk.Surface.copyBox_ok
LeanGtk.Surface.copyLoop
LeanGtk.Surface.copyLoop_spec
LeanGtk.Surface.copyRows
LeanGtk.Surface.copyRows_bytes
LeanGtk.Surface.copyRows_h
LeanGtk.Surface.copyRows_premul
LeanGtk.Surface.copyRows_w
LeanGtk.Surface.copyX0
LeanGtk.Surface.copyX1
LeanGtk.Surface.copyX_mem
LeanGtk.Surface.copyY0
LeanGtk.Surface.copyY1
LeanGtk.Surface.copyY_mem
LeanGtk.Surface.fillLoop
LeanGtk.Surface.fillLoop_row
LeanGtk.Surface.fillLoop_spec
LeanGtk.Surface.fillRect
LeanGtk.Surface.fillRect_h
LeanGtk.Surface.fillRect_premul
LeanGtk.Surface.fillRect_w
LeanGtk.Surface.get
LeanGtk.Surface.get_chan_of_premul
LeanGtk.Surface.get_congr
LeanGtk.Surface.get_copyRows
LeanGtk.Surface.get_eq_of_chan
LeanGtk.Surface.get_fillRect
LeanGtk.Surface.get_of_not_inB
LeanGtk.Surface.get_set
LeanGtk.Surface.get_set_ne
LeanGtk.Surface.get_set_self
LeanGtk.Surface.h
LeanGtk.Surface.instDecidableInB
LeanGtk.Surface.mk
LeanGtk.Surface.new
LeanGtk.Surface.new_eq_error
LeanGtk.Surface.new_eq_ok
LeanGtk.Surface.new_isOk
LeanGtk.Surface.new_premul
LeanGtk.Surface.ofBytes?
LeanGtk.Surface.off
LeanGtk.Surface.off_add_le
LeanGtk.Surface.off_window
LeanGtk.Surface.row
LeanGtk.Surface.row_spec
LeanGtk.Surface.set
LeanGtk.Surface.set_bytes
LeanGtk.Surface.set_h
LeanGtk.Surface.set_premul
LeanGtk.Surface.set_w
LeanGtk.Surface.size_eq
LeanGtk.Surface.size_le_of_bounded
LeanGtk.Surface.w
```

### `LeanGtk.Layout.Align`

```text
LeanGtk.Alignment
LeanGtk.Alignment.center
LeanGtk.Alignment.horizontal
LeanGtk.Alignment.mk
LeanGtk.Alignment.origin
LeanGtk.Alignment.vertical
LeanGtk.AlignmentGuide
LeanGtk.AlignmentGuide.mk
LeanGtk.AlignmentGuide.position
LeanGtk.BaselineSpan
LeanGtk.BaselineSpan.above
LeanGtk.BaselineSpan.below
LeanGtk.BaselineSpan.height
LeanGtk.BaselineSpan.mk
LeanGtk.BaselineSpan.ofBoxes
LeanGtk.Box.baselineGuide
LeanGtk.HorizontalAlignment
LeanGtk.HorizontalAlignment.center
LeanGtk.HorizontalAlignment.guide
LeanGtk.HorizontalAlignment.leading
LeanGtk.HorizontalAlignment.offset
LeanGtk.HorizontalAlignment.offset_rtl
LeanGtk.HorizontalAlignment.trailing
LeanGtk.LayoutNode.alignmentGuide
LeanGtk.VerticalAlignment
LeanGtk.VerticalAlignment.baseline
LeanGtk.VerticalAlignment.baseline_eq
LeanGtk.VerticalAlignment.bottom
LeanGtk.VerticalAlignment.center
LeanGtk.VerticalAlignment.guide
LeanGtk.VerticalAlignment.offset
LeanGtk.VerticalAlignment.top
LeanGtk.instInhabitedAlignment
LeanGtk.instInhabitedBaselineSpan
LeanGtk.instInhabitedHorizontalAlignment
LeanGtk.instInhabitedVerticalAlignment
LeanGtk.instLawfulLayoutAlignmentGuide
LeanGtk.instLayoutAlignmentGuide
LeanGtk.leadingX
```

### `LeanGtk.Layout.Box`

```text
LeanGtk.Box
LeanGtk.Box.baseline
LeanGtk.Box.bounds
LeanGtk.Box.children
LeanGtk.Box.childrenFit
LeanGtk.Box.clip
LeanGtk.Box.constrain
LeanGtk.Box.constrain_baseline
LeanGtk.Box.constrain_children
LeanGtk.Box.constrain_fits
LeanGtk.Box.constrain_inside
LeanGtk.Box.firstOverflow
LeanGtk.Box.h
LeanGtk.Box.leaf
LeanGtk.Box.mk
LeanGtk.Box.overflow
LeanGtk.Box.scrollPosition
LeanGtk.Box.size
LeanGtk.Box.w
LeanGtk.Placed
LeanGtk.Placed.Fits
LeanGtk.Placed.Fits.subset
LeanGtk.Placed.box
LeanGtk.Placed.frame
LeanGtk.Placed.instDecidableFits
LeanGtk.Placed.mk
LeanGtk.Placed.origin
LeanGtk.instInhabitedPlaced
```

### `LeanGtk.Layout.Check`

```text
LeanGtk.LayoutCheck.Kind
LeanGtk.LayoutCheck.Kind.check
LeanGtk.LayoutCheck.Kind.grid
LeanGtk.LayoutCheck.Kind.ordinary
LeanGtk.LayoutCheck.Kind.stack
LeanGtk.LayoutCheck.Schema
LeanGtk.LayoutCheck.Schema.node
LeanGtk.LayoutCheck.apart
LeanGtk.LayoutCheck.apart_iff
LeanGtk.LayoutCheck.containment
LeanGtk.LayoutCheck.containment_iff
LeanGtk.LayoutCheck.grid
LeanGtk.LayoutCheck.gridCell
LeanGtk.LayoutCheck.gridCell_iff
LeanGtk.LayoutCheck.grid_pass
LeanGtk.LayoutCheck.instInhabitedKind
LeanGtk.LayoutCheck.neighbors
LeanGtk.LayoutCheck.neighbors_iff
LeanGtk.LayoutCheck.pairs
LeanGtk.LayoutCheck.pairs_iff
LeanGtk.LayoutCheck.pass
LeanGtk.LayoutCheck.pass_local
LeanGtk.LayoutCheck.size
LeanGtk.LayoutCheck.size_iff
LeanGtk.LayoutCheck.stackFill
LeanGtk.LayoutCheck.stackFill_pass
LeanGtk.LayoutCheck.stackOrder
LeanGtk.LayoutCheck.stackOrder_iff
LeanGtk.LayoutCheck.stackOrder_pass
LeanGtk.LayoutCheck.tree
```

### `LeanGtk.Layout.Constraints`

```text
LeanGtk.Constraints
LeanGtk.Constraints.Fits
LeanGtk.Constraints.Fits.nonneg
LeanGtk.Constraints.checked
LeanGtk.Constraints.constrain
LeanGtk.Constraints.constrain_eq
LeanGtk.Constraints.constrain_fits
LeanGtk.Constraints.constrain_idem
LeanGtk.Constraints.constrain_mono
LeanGtk.Constraints.constrain_tight
LeanGtk.Constraints.hNonneg
LeanGtk.Constraints.hValid
LeanGtk.Constraints.instDecidableFits
LeanGtk.Constraints.instInhabited
LeanGtk.Constraints.loose
LeanGtk.Constraints.loosen
LeanGtk.Constraints.maxH
LeanGtk.Constraints.maxW
LeanGtk.Constraints.minH
LeanGtk.Constraints.minW
LeanGtk.Constraints.mk
LeanGtk.Constraints.tight
LeanGtk.Constraints.unbounded
LeanGtk.Constraints.wNonneg
LeanGtk.Constraints.wValid
LeanGtk.MaxLen
LeanGtk.MaxLen.admits
LeanGtk.MaxLen.admits_mono
LeanGtk.MaxLen.cap
LeanGtk.MaxLen.clamp
LeanGtk.MaxLen.clamp_eq
LeanGtk.MaxLen.clamp_fits
LeanGtk.MaxLen.clamp_mono
LeanGtk.MaxLen.finite
LeanGtk.MaxLen.infinity
LeanGtk.MaxLen.instDecidableAdmits
LeanGtk.instDecidableEqConstraints
LeanGtk.instDecidableEqConstraints.decEq
LeanGtk.instDecidableEqMaxLen
LeanGtk.instDecidableEqMaxLen.decEq
LeanGtk.instInhabitedMaxLen
LeanGtk.instReprConstraints
LeanGtk.instReprConstraints.repr
LeanGtk.instReprMaxLen
LeanGtk.instReprMaxLen.repr
```

### `LeanGtk.Layout.DebugPaint`

```text
LeanGtk.debugPaint
```

### `LeanGtk.Layout.Distribute`

```text
LeanGtk.Distribute.Cursor
LeanGtk.Distribute.Cursor.demand
LeanGtk.Distribute.Cursor.mk
LeanGtk.Distribute.Cursor.rev
LeanGtk.Distribute.Cursor.seen
LeanGtk.Distribute.Demand
LeanGtk.Distribute.Demand.base
LeanGtk.Distribute.Demand.flex
LeanGtk.Distribute.Demand.minimum
LeanGtk.Distribute.Demand.mk
LeanGtk.Distribute.Demand.natural
LeanGtk.Distribute.Demand.ofIntrinsic
LeanGtk.Distribute.Demand.priority
LeanGtk.Distribute.Demand.want
LeanGtk.Distribute.Grant
LeanGtk.Distribute.Grant.bonus
LeanGtk.Distribute.Grant.growth
LeanGtk.Distribute.Grant.item
LeanGtk.Distribute.Grant.mk
LeanGtk.Distribute.Grant.size
LeanGtk.Distribute.Grant.units
LeanGtk.Distribute.Item
LeanGtk.Distribute.allocate
LeanGtk.Distribute.allocate_items
LeanGtk.Distribute.allocate_length
LeanGtk.Distribute.allocate_limits
LeanGtk.Distribute.earlier
LeanGtk.Distribute.gaps
LeanGtk.Distribute.higher
LeanGtk.Distribute.instDecidableEqDemand
LeanGtk.Distribute.instDecidableEqDemand.decEq
LeanGtk.Distribute.instDecidableEqGrant
LeanGtk.Distribute.instDecidableEqGrant.decEq
LeanGtk.Distribute.instInhabitedDemand
LeanGtk.Distribute.instReprDemand
LeanGtk.Distribute.instReprDemand.repr
LeanGtk.Distribute.instReprGrant
LeanGtk.Distribute.instReprGrant.repr
LeanGtk.Distribute.issue
LeanGtk.Distribute.issue_bonus
LeanGtk.Distribute.issue_items
LeanGtk.Distribute.issue_prefix
LeanGtk.Distribute.issue_sum
LeanGtk.Distribute.natural
LeanGtk.Distribute.occupied
LeanGtk.Distribute.occupied_eq
LeanGtk.Distribute.required
LeanGtk.Distribute.share
LeanGtk.Distribute.share_full
LeanGtk.Distribute.share_mono
LeanGtk.Distribute.sizes
LeanGtk.Distribute.sizes_size
LeanGtk.Distribute.sizes_sum
LeanGtk.Distribute.step
LeanGtk.Distribute.total
```

### `LeanGtk.Layout.Frame`

```text
LeanGtk.AspectRatio
LeanGtk.AspectRatio.alignment
LeanGtk.AspectRatio.fit
LeanGtk.AspectRatio.mk
LeanGtk.AspectRatio.ratio
LeanGtk.AspectRatio.rtl
LeanGtk.Constraints.inset
LeanGtk.EdgeInsets
LeanGtk.EdgeInsets.bottom
LeanGtk.EdgeInsets.leading
LeanGtk.EdgeInsets.mk
LeanGtk.EdgeInsets.nonneg
LeanGtk.EdgeInsets.resolve
LeanGtk.EdgeInsets.top
LeanGtk.EdgeInsets.trailing
LeanGtk.EdgeInsets.uniform
LeanGtk.Frame
LeanGtk.Frame.alignment
LeanGtk.Frame.height
LeanGtk.Frame.limits
LeanGtk.Frame.maxHeight
LeanGtk.Frame.maxWidth
LeanGtk.Frame.minHeight
LeanGtk.Frame.minWidth
LeanGtk.Frame.mk
LeanGtk.Frame.rtl
LeanGtk.Frame.width
LeanGtk.FrameLimit
LeanGtk.FrameLimit.finite
LeanGtk.FrameLimit.infinity
LeanGtk.FrameLimit.natural
LeanGtk.LayoutNode.aspectRatio
LeanGtk.LayoutNode.frame
LeanGtk.LayoutNode.insets
LeanGtk.LayoutNode.offset
LeanGtk.LayoutNode.padding
LeanGtk.LayoutNode.safeAreaInsets
LeanGtk.Offset
LeanGtk.Offset.delta
LeanGtk.Offset.mk
LeanGtk.Offset.rtl
LeanGtk.Padding
LeanGtk.Padding.border
LeanGtk.Padding.child_fits
LeanGtk.Padding.content
LeanGtk.Padding.content_subset
LeanGtk.Padding.expand
LeanGtk.Padding.insets
LeanGtk.Padding.instLawfulLayout
LeanGtk.Padding.instLayout
LeanGtk.Padding.mk
LeanGtk.Padding.nonneg
LeanGtk.Padding.origin
LeanGtk.Padding.padding
LeanGtk.Padding.rtl
LeanGtk.Padding.safeArea
LeanGtk.instInhabitedAspectRatio
LeanGtk.instInhabitedEdgeInsets
LeanGtk.instInhabitedFrame
LeanGtk.instInhabitedFrameLimit
LeanGtk.instInhabitedOffset
LeanGtk.instInhabitedPadding
LeanGtk.instLawfulLayoutAspectRatio
LeanGtk.instLawfulLayoutFrame
LeanGtk.instLawfulLayoutOffset
LeanGtk.instLayoutAspectRatio
LeanGtk.instLayoutFrame
LeanGtk.instLayoutOffset
LeanGtk.instReprEdgeInsets
LeanGtk.instReprEdgeInsets.repr
LeanGtk.instReprFrameLimit
LeanGtk.instReprFrameLimit.repr
```

### `LeanGtk.Layout.Grid`

```text
LeanGtk.Grid
LeanGtk.Grid.Geometry
LeanGtk.Grid.Geometry.apart
LeanGtk.Grid.Geometry.frame
LeanGtk.Grid.Geometry.frame_size
LeanGtk.Grid.Geometry.mk
LeanGtk.Grid.Geometry.rect
LeanGtk.Grid.Geometry.size
LeanGtk.Grid.Geometry.x
LeanGtk.Grid.Geometry.y
LeanGtk.Grid.Tracks
LeanGtk.Grid.Tracks.adjacent
LeanGtk.Grid.Tracks.cut_eq
LeanGtk.Grid.Tracks.cuts
LeanGtk.Grid.Tracks.gap
LeanGtk.Grid.Tracks.lengths
LeanGtk.Grid.Tracks.mk
LeanGtk.Grid.Tracks.separate
LeanGtk.Grid.Tracks.span
LeanGtk.Grid.Tracks.span_eq
LeanGtk.Grid.Tracks.start
LeanGtk.Grid.Tracks.stop
LeanGtk.Grid.Tracks.stop_le
LeanGtk.Grid.Tracks.used
LeanGtk.Grid.actual
LeanGtk.Grid.apart
LeanGtk.Grid.capacity
LeanGtk.Grid.cell_inside
LeanGtk.Grid.cells
LeanGtk.Grid.checked
LeanGtk.Grid.columnGap
LeanGtk.Grid.columns
LeanGtk.Grid.demands
LeanGtk.Grid.fitGap
LeanGtk.Grid.geometry
LeanGtk.Grid.geometry_count
LeanGtk.Grid.geometry_fit
LeanGtk.Grid.horizontal
LeanGtk.Grid.instLawfulLayout
LeanGtk.Grid.instLayout
LeanGtk.Grid.instReprTracks
LeanGtk.Grid.instReprTracks.repr
LeanGtk.Grid.mk
LeanGtk.Grid.node
LeanGtk.Grid.node_eq
LeanGtk.Grid.placed
LeanGtk.Grid.plan
LeanGtk.Grid.preferred
LeanGtk.Grid.resolve
LeanGtk.Grid.resolve_bound
LeanGtk.Grid.resolve_count
LeanGtk.Grid.resolved
LeanGtk.Grid.rowGap
LeanGtk.Grid.rows
LeanGtk.Grid.rtl
LeanGtk.Grid.separated
LeanGtk.Grid.slot
LeanGtk.Grid.slot_nonneg
LeanGtk.Grid.targets
LeanGtk.Grid.valid
LeanGtk.Grid.valid_cell
LeanGtk.Grid.vertical
LeanGtk.GridCell
LeanGtk.GridCell.Apart
LeanGtk.GridCell.Valid
LeanGtk.GridCell.column
LeanGtk.GridCell.columns
LeanGtk.GridCell.mk
LeanGtk.GridCell.row
LeanGtk.GridCell.rows
LeanGtk.GridTrack
LeanGtk.GridTrack.auto
LeanGtk.GridTrack.fixed
LeanGtk.GridTrack.fraction
LeanGtk.instDecidableEqGridCell
LeanGtk.instDecidableEqGridCell.decEq
LeanGtk.instDecidableEqGridTrack
LeanGtk.instDecidableEqGridTrack.decEq
LeanGtk.instDecidableRelGridCellApart
LeanGtk.instDecidableValid
LeanGtk.instInhabitedGridCell
LeanGtk.instInhabitedGridTrack
LeanGtk.instReprGridCell
LeanGtk.instReprGridCell.repr
LeanGtk.instReprGridTrack
LeanGtk.instReprGridTrack.repr
```

### `LeanGtk.Layout.Lawful`

```text
LeanGtk.LayoutValid
LeanGtk.LayoutValid.intro
LeanGtk.layoutCached_eq
LeanGtk.layout_counts
LeanGtk.layout_valid
```

### `LeanGtk.Layout.Mirror`

```text
LeanGtk.Alignment.native_mirror
LeanGtk.Grid.Geometry.native_mirror
LeanGtk.Grid.native_slot
LeanGtk.HorizontalAlignment.Stable
LeanGtk.HorizontalAlignment.native_mirror
LeanGtk.LayoutNode.DirectionAware
LeanGtk.LayoutNode.DirectionAware.layout
LeanGtk.LayoutNode.leaf_direction
LeanGtk.LayoutPlan.mirrored
LeanGtk.LayoutPlan.mirrored_sound
LeanGtk.LayoutRule.mirrored
LeanGtk.LayoutRule.prepare_mirrors
LeanGtk.LinearStack.direction
LeanGtk.LinearStack.finish_native_mirror
LeanGtk.LinearStack.native_mirror
LeanGtk.LinearStack.place_native_mirror
LeanGtk.Padding.native_mirror
LeanGtk.Placed.fits_mirrored
LeanGtk.Placed.mirrored
LeanGtk.PreparedLayout.Mirrors
LeanGtk.PreparedLayout.Mirrors.mk
LeanGtk.PreparedLayout.Mirrors.queries
LeanGtk.PreparedLayout.Mirrors.run
LeanGtk.PreparedLayout.Mirrors.summary
LeanGtk.VerticalAlignment.Stable
LeanGtk.VerticalAlignment.native_mirror
LeanGtk.layout_mirror
LeanGtk.mirror
LeanGtk.mirrorFrames
LeanGtk.mirrorFrames_baseline
LeanGtk.mirrorFrames_children
LeanGtk.mirrorFrames_clip
LeanGtk.mirrorFrames_overflow
LeanGtk.mirrorFrames_scrollPosition
LeanGtk.mirrorFrames_size
LeanGtk.mirrorFrames_twice
LeanGtk.mirrorOrigin
LeanGtk.mirrorOrigin_twice
LeanGtk.prepare_mirror
```

### `LeanGtk.Layout.Node`

```text
LeanGtk.Intrinsics
LeanGtk.Intrinsics.flex
LeanGtk.Intrinsics.minimum
LeanGtk.Intrinsics.mk
LeanGtk.Intrinsics.natural
LeanGtk.Intrinsics.priority
LeanGtk.LawfulLayout
LeanGtk.LawfulLayout.children_inside
LeanGtk.LawfulLayout.each_child_once
LeanGtk.LawfulLayout.mk
LeanGtk.LawfulLayout.ofSound
LeanGtk.LawfulLayout.size_within
LeanGtk.Layout
LeanGtk.Layout.clamped
LeanGtk.Layout.clamped.mk
LeanGtk.Layout.clamped.value
LeanGtk.Layout.intrinsic
LeanGtk.Layout.layout
LeanGtk.Layout.mk
LeanGtk.LayoutEnv
LeanGtk.LayoutEnv.mk
LeanGtk.LayoutEnv.rtl
LeanGtk.LayoutEnv.textScale
LeanGtk.LayoutNode
LeanGtk.LayoutNode.dynamic
LeanGtk.LayoutNode.leaf
LeanGtk.LayoutNode.measured
LeanGtk.LayoutNode.mk
LeanGtk.LayoutNode.ofLayout
LeanGtk.LayoutPlan
LeanGtk.LayoutPlan.Sound
LeanGtk.LayoutPlan.Sound.children_inside
LeanGtk.LayoutPlan.Sound.each_child_once
LeanGtk.LayoutPlan.Sound.mk
LeanGtk.LayoutPlan.Sound.size_within
LeanGtk.LayoutPlan.checked
LeanGtk.LayoutPlan.checked_sound
LeanGtk.LayoutPlan.finish
LeanGtk.LayoutPlan.mk
LeanGtk.LayoutPlan.proposals
LeanGtk.LayoutRule
LeanGtk.LayoutRule.intrinsic
LeanGtk.LayoutRule.mk
LeanGtk.LayoutRule.plan
LeanGtk.LayoutRule.sound
LeanGtk.instInhabitedIntrinsics
LeanGtk.instInhabitedLayoutEnv
LeanGtk.instLawfulLayoutClamped
LeanGtk.instLayoutClamped
```

### `LeanGtk.Layout.Overlay`

```text
LeanGtk.Background
LeanGtk.Background.alignment
LeanGtk.Background.fill
LeanGtk.Background.mk
LeanGtk.Background.rtl
LeanGtk.LayoutNode.background
LeanGtk.LayoutNode.overlay
LeanGtk.Overlay
LeanGtk.Overlay.alignment
LeanGtk.Overlay.fill
LeanGtk.Overlay.mk
LeanGtk.Overlay.rtl
LeanGtk.instInhabitedBackground
LeanGtk.instInhabitedOverlay
LeanGtk.instLawfulLayoutBackground
LeanGtk.instLawfulLayoutOverlay
LeanGtk.instLayoutBackground
LeanGtk.instLayoutOverlay
```

### `LeanGtk.Layout.Place`

```text
LeanGtk.Placement.Side
LeanGtk.Placement.Side.above
LeanGtk.Placement.Side.below
LeanGtk.Placement.Side.leading
LeanGtk.Placement.Side.trailing
LeanGtk.Placement.instDecidableEqSide
LeanGtk.Placement.instReprSide
LeanGtk.Placement.instReprSide.repr
LeanGtk.Placement.place
LeanGtk.Placement.place_inside
LeanGtk.Placement.place_size
```

### `LeanGtk.Layout.Protocol`

```text
LeanGtk.Box.recordOverflows
LeanGtk.LayoutBatch
LeanGtk.LayoutBatch.boxes
LeanGtk.LayoutBatch.calls
LeanGtk.LayoutBatch.diagnostics
LeanGtk.LayoutBatch.mk
LeanGtk.LayoutBatch.step
LeanGtk.LayoutCache
LeanGtk.LayoutCache.constraints
LeanGtk.LayoutCache.mk
LeanGtk.LayoutCache.pass
LeanGtk.LayoutCache.valid
LeanGtk.LayoutNode.count
LeanGtk.LayoutNode.intrinsic
LeanGtk.LayoutNode.prepare
LeanGtk.LayoutOverflow
LeanGtk.LayoutOverflow.bounds
LeanGtk.LayoutOverflow.frame
LeanGtk.LayoutOverflow.mk
LeanGtk.LayoutPass
LeanGtk.LayoutPass.box
LeanGtk.LayoutPass.calls
LeanGtk.LayoutPass.diagnostics
LeanGtk.LayoutPass.intrinsicQueries
LeanGtk.LayoutPass.mk
LeanGtk.LayoutRule.prepare
LeanGtk.PreparedLayout
LeanGtk.PreparedLayout.mk
LeanGtk.PreparedLayout.queries
LeanGtk.PreparedLayout.run
LeanGtk.PreparedLayout.summary
LeanGtk.instBEqLayoutOverflow
LeanGtk.instBEqLayoutOverflow.beq
LeanGtk.instReprLayoutOverflow
LeanGtk.instReprLayoutOverflow.repr
LeanGtk.layout
LeanGtk.layoutCached
LeanGtk.layoutPass
```

### `LeanGtk.Layout.Scroll`

```text
LeanGtk.Scroll.Axis
LeanGtk.Scroll.Axis.atOffset
LeanGtk.Scroll.Axis.clamp
LeanGtk.Scroll.Axis.clamp_bounds
LeanGtk.Scroll.Axis.clamp_eq
LeanGtk.Scroll.Axis.clamp_mono
LeanGtk.Scroll.Axis.content
LeanGtk.Scroll.Axis.horizontal
LeanGtk.Scroll.Axis.maxOffset
LeanGtk.Scroll.Axis.mk
LeanGtk.Scroll.Axis.nonneg
LeanGtk.Scroll.Axis.vertical
LeanGtk.Scroll.Axis.viewport
LeanGtk.Scroll.Bar
LeanGtk.Scroll.Bar.axis
LeanGtk.Scroll.Bar.length
LeanGtk.Scroll.Bar.minThumb
LeanGtk.Scroll.Bar.mk
LeanGtk.Scroll.Bar.offsetAt
LeanGtk.Scroll.Bar.offsetAt_bounds
LeanGtk.Scroll.Bar.position
LeanGtk.Scroll.Bar.position_bounds
LeanGtk.Scroll.Bar.thumb
LeanGtk.Scroll.Bar.thumb_bounds
LeanGtk.Scroll.Bar.track
LeanGtk.Scroll.Bar.travel
LeanGtk.Scroll.Bar.travel_nonneg
LeanGtk.Scroll.State
LeanGtk.Scroll.State.axis
LeanGtk.Scroll.State.mk
LeanGtk.Scroll.State.move
LeanGtk.Scroll.State.offset
LeanGtk.Scroll.State.resize
LeanGtk.Scroll.State.valid
LeanGtk.Scroll.instDecidableEqAxis
LeanGtk.Scroll.instDecidableEqAxis.decEq
LeanGtk.Scroll.instDecidableEqBar
LeanGtk.Scroll.instDecidableEqBar.decEq
LeanGtk.Scroll.instDecidableEqState
LeanGtk.Scroll.instDecidableEqState.decEq
LeanGtk.Scroll.instInhabitedAxis
LeanGtk.Scroll.instInhabitedBar
LeanGtk.Scroll.instReprAxis
LeanGtk.Scroll.instReprAxis.repr
LeanGtk.Scroll.instReprBar
LeanGtk.Scroll.instReprBar.repr
LeanGtk.Scroll.instReprState
LeanGtk.Scroll.instReprState.repr
LeanGtk.Scroll.project
LeanGtk.Scroll.project_bounds
LeanGtk.Scroll.project_end
LeanGtk.Scroll.project_mono
```

### `LeanGtk.Layout.Snap`

```text
LeanGtk.Box.locate
LeanGtk.Box.locate_snap
LeanGtk.Box.snap
LeanGtk.Box.snap_child
LeanGtk.Box.snap_children
LeanGtk.Box.snap_frame
LeanGtk.Box.snap_frames
LeanGtk.DeviceBox
LeanGtk.DeviceBox.baseline
LeanGtk.DeviceBox.children
LeanGtk.DeviceBox.clip
LeanGtk.DeviceBox.frame
LeanGtk.DeviceBox.locate
LeanGtk.DeviceBox.mk
LeanGtk.DeviceBox.overflow
LeanGtk.Scale.edge_add_mono
LeanGtk.Scale.snapRectAt
LeanGtk.Scale.snapRectAt_disjoint
LeanGtk.Scale.snapRectAt_empty
LeanGtk.Scale.snapRectAt_subset
```

### `LeanGtk.Layout.Stack`

```text
LeanGtk.DepthStack
LeanGtk.DepthStack.alignment
LeanGtk.DepthStack.mk
LeanGtk.DepthStack.rtl
LeanGtk.LayoutNode.flex
LeanGtk.LayoutNode.hstack
LeanGtk.LayoutNode.hstack_layout
LeanGtk.LayoutNode.layoutPriority
LeanGtk.LayoutNode.mapSummary
LeanGtk.LayoutNode.spacer
LeanGtk.LayoutNode.vstack
LeanGtk.LayoutNode.vstack_layout
LeanGtk.LayoutNode.zstack
LeanGtk.LinearStack
LeanGtk.LinearStack.actual_sizes
LeanGtk.LinearStack.alignment
LeanGtk.LinearStack.atDistance
LeanGtk.LinearStack.available
LeanGtk.LinearStack.axis
LeanGtk.LinearStack.capacity
LeanGtk.LinearStack.children_eq
LeanGtk.LinearStack.demands
LeanGtk.LinearStack.disjoint
LeanGtk.LinearStack.endpoints
LeanGtk.LinearStack.envelope
LeanGtk.LinearStack.finish
LeanGtk.LinearStack.finish_fit
LeanGtk.LinearStack.finish_main
LeanGtk.LinearStack.gap
LeanGtk.LinearStack.grants
LeanGtk.LinearStack.instLawfulLayout
LeanGtk.LinearStack.instLayout
LeanGtk.LinearStack.layout_eq
LeanGtk.LinearStack.measured
LeanGtk.LinearStack.measured_main
LeanGtk.LinearStack.measured_nonneg
LeanGtk.LinearStack.mk
LeanGtk.LinearStack.node
LeanGtk.LinearStack.ordered
LeanGtk.LinearStack.parentBox
LeanGtk.LinearStack.place
LeanGtk.LinearStack.place_boxes
LeanGtk.LinearStack.place_cons
LeanGtk.LinearStack.proposal
LeanGtk.LinearStack.proposal_eq
LeanGtk.LinearStack.proposals
LeanGtk.LinearStack.rtl
LeanGtk.LinearStack.run_fits
LeanGtk.LinearStack.sound
LeanGtk.LinearStack.spacing
LeanGtk.LinearStack.spacing_exact
LeanGtk.LinearStack.start
LeanGtk.LinearStack.stop
LeanGtk.LinearStack.summaries
LeanGtk.LinearStack.summary
LeanGtk.LinearStack.used
LeanGtk.LinearStack.used_eq
LeanGtk.LinearStack.walk
LeanGtk.Spacer
LeanGtk.Spacer.minimum
LeanGtk.Spacer.mk
LeanGtk.Spacer.weight
LeanGtk.StackAxis
LeanGtk.StackAxis.cross
LeanGtk.StackAxis.horizontal
LeanGtk.StackAxis.main
LeanGtk.StackAxis.size
LeanGtk.StackAxis.vertical
LeanGtk.instDecidableEqStackAxis
LeanGtk.instInhabitedStackAxis
LeanGtk.instLawfulLayoutDepthStack
LeanGtk.instLawfulLayoutSpacer
LeanGtk.instLayoutDepthStack
LeanGtk.instLayoutSpacer
```

### `LeanGtk.Layout.Target`

```text
LeanGtk.LayoutNode.minimumTarget
LeanGtk.Target.Admits
LeanGtk.Target.Meets
LeanGtk.Target.admits_of_fits
LeanGtk.Target.check
LeanGtk.Target.check_errors
LeanGtk.Target.check_iff
LeanGtk.Target.incompatible
LeanGtk.Target.instDecidableAdmits
LeanGtk.Target.instDecidableMeets
LeanGtk.Target.intrinsic_meets
LeanGtk.Target.layout_meets
LeanGtk.Target.minimum
LeanGtk.Target.outside
LeanGtk.Target.place
LeanGtk.Target.place_admitted
LeanGtk.Target.undersized
```

### `LeanGtk.Layout.TextLeaf`

```text
LeanGtk.TextLeaf
LeanGtk.TextLeaf.alignment
LeanGtk.TextLeaf.fits_natural
LeanGtk.TextLeaf.height_for_width
LeanGtk.TextLeaf.intrinsic_eq
LeanGtk.TextLeaf.layout_eq
LeanGtk.TextLeaf.lineHeight
LeanGtk.TextLeaf.measure
LeanGtk.TextLeaf.mk
LeanGtk.TextLeaf.natural
LeanGtk.TextLeaf.natural_nonneg
LeanGtk.TextLeaf.node
LeanGtk.TextLeaf.ofString
LeanGtk.TextLeaf.paragraph
LeanGtk.TextLeaf.paragraph_eq
LeanGtk.TextLeaf.resolve
LeanGtk.TextLeaf.resolve_text
LeanGtk.TextLeaf.run
LeanGtk.TextLeaf.scaled
LeanGtk.TextLeaf.scaled_text
LeanGtk.TextLeaf.style
LeanGtk.TextLeaf.summary
LeanGtk.TextLeaf.tight_natural
```

### `LeanGtk.Layout.Viewport`

```text
LeanGtk.Box.scrollState
LeanGtk.LayoutNode.scroll
LeanGtk.Viewport
LeanGtk.Viewport.finish
LeanGtk.Viewport.finish_boxes
LeanGtk.Viewport.gutter
LeanGtk.Viewport.instLawfulLayout
LeanGtk.Viewport.instLayout
LeanGtk.Viewport.mk
LeanGtk.Viewport.offset
LeanGtk.Viewport.proposal
LeanGtk.Viewport.rtl
LeanGtk.Viewport.summary
```

### `LeanGtk.Proofs.Correctness.Accessibility`

```text
LeanGtk.Proofs.accessibility_actions
LeanGtk.Proofs.accessibility_geometry
LeanGtk.Proofs.accessibility_order
LeanGtk.Proofs.accessibility_state
```

### `LeanGtk.Proofs.Correctness.Affine`

```text
LeanGtk.Proofs.aff_apply_comp
LeanGtk.Proofs.aff_apply_inv_apply
LeanGtk.Proofs.aff_comp_assoc
LeanGtk.Proofs.aff_comp_id
LeanGtk.Proofs.aff_id_comp
LeanGtk.Proofs.aff_inv_apply_apply
```

### `LeanGtk.Proofs.Correctness.AnimatedFrames`

```text
LeanGtk.Proofs.animated_hit
LeanGtk.Proofs.animated_layout
LeanGtk.Proofs.animated_paint
LeanGtk.Proofs.animated_scroll
```

### `LeanGtk.Proofs.Correctness.AnimationClock`

```text
LeanGtk.Proofs.animation_advance
LeanGtk.Proofs.animation_demand
LeanGtk.Proofs.animation_trace
LeanGtk.Proofs.animation_track
```

### `LeanGtk.Proofs.Correctness.AnimationRuntime`

```text
LeanGtk.Proofs.animation_runtime_frame
LeanGtk.Proofs.animation_runtime_pending
LeanGtk.Proofs.animation_runtime_plan
LeanGtk.Proofs.animation_runtime_tracks
```

### `LeanGtk.Proofs.Correctness.Bidi`

```text
LeanGtk.Proofs.bidi_reordering
```

### `LeanGtk.Proofs.Correctness.Bindings`

```text
LeanGtk.Proofs.binding_checked
LeanGtk.Proofs.binding_composition
LeanGtk.Proofs.binding_laws
LeanGtk.Proofs.binding_missing
```

### `LeanGtk.Proofs.Correctness.Blur`

```text
LeanGtk.Proofs.blur_eq_three_box_filters
LeanGtk.Proofs.blur_values_in_range
LeanGtk.Proofs.blur_zero_outside_grown_bounds
```

### `LeanGtk.Proofs.Correctness.Caret`

```text
LeanGtk.Proofs.caret_roundtrip
```

### `LeanGtk.Proofs.Correctness.Commands`

```text
LeanGtk.Proofs.commands_authority
LeanGtk.Proofs.commands_batch
LeanGtk.Proofs.commands_channels
LeanGtk.Proofs.commands_pending
LeanGtk.Proofs.commands_tasks
```

### `LeanGtk.Proofs.Correctness.Compositing`

```text
LeanGtk.Proofs.over8_correctly_rounded
LeanGtk.Proofs.over8_opaque_source
LeanGtk.Proofs.over8_preserves_premultiplied
LeanGtk.Proofs.over8_transparent_source
```

### `LeanGtk.Proofs.Correctness.ContentCoordinates`

```text
LeanGtk.Proofs.content_screen_content
LeanGtk.Proofs.screen_content_screen
```

### `LeanGtk.Proofs.Correctness.Contrast`

```text
LeanGtk.Proofs.theme_contrast
LeanGtk.Proofs.wcag_channels
LeanGtk.Proofs.wcag_luminance
```

### `LeanGtk.Proofs.Correctness.ControlAudit`

```text
LeanGtk.Proofs.control_activation
LeanGtk.Proofs.control_edit
LeanGtk.Proofs.control_names
LeanGtk.Proofs.control_samples
LeanGtk.Proofs.control_steps
```

### `LeanGtk.Proofs.Correctness.ControlLayout`

```text
LeanGtk.Proofs.control_natural
LeanGtk.Proofs.control_presentation
LeanGtk.Proofs.control_targets
```

### `LeanGtk.Proofs.Correctness.CoverageSpec`

```text
LeanGtk.Proofs.coverage_disjoint_areas_add
LeanGtk.Proofs.coverage_in_range
LeanGtk.Proofs.coverage_rect_exact
LeanGtk.Proofs.coverage_translate
```

### `LeanGtk.Proofs.Correctness.Culling`

```text
LeanGtk.Proofs.bounds_sound
LeanGtk.Proofs.opaque_region
LeanGtk.Proofs.render_cull
LeanGtk.Proofs.skip_opaque_prefix
```

### `LeanGtk.Proofs.Correctness.Curves`

```text
LeanGtk.Proofs.curve_bisection
LeanGtk.Proofs.curve_range
LeanGtk.Proofs.lerp_range
```

### `LeanGtk.Proofs.Correctness.Damage`

```text
LeanGtk.Proofs.damage_sound
LeanGtk.Proofs.frame_equation
```

### `LeanGtk.Proofs.Correctness.Denotation`

```text
LeanGtk.Proofs.container_composition
LeanGtk.Proofs.opacity_group_layer
LeanGtk.Proofs.rectangular_clip
```

### `LeanGtk.Proofs.Correctness.Dispatch`

```text
LeanGtk.Proofs.dispatch_grab
LeanGtk.Proofs.dispatch_pairing
LeanGtk.Proofs.dispatch_pointer
LeanGtk.Proofs.dispatch_repair
LeanGtk.Proofs.dispatch_route
LeanGtk.Proofs.dispatch_tap_bounds
```

### `LeanGtk.Proofs.Correctness.Distribution`

```text
LeanGtk.Proofs.distribution_children
LeanGtk.Proofs.distribution_extremes
LeanGtk.Proofs.distribution_fit
LeanGtk.Proofs.distribution_remainder
```

### `LeanGtk.Proofs.Correctness.Drag`

```text
LeanGtk.Proofs.drag_displacement
LeanGtk.Proofs.drag_hover_finish
```

### `LeanGtk.Proofs.Correctness.Editing`

```text
LeanGtk.Proofs.editing_boundaries
LeanGtk.Proofs.editing_history
```

### `LeanGtk.Proofs.Correctness.EditorInput`

```text
LeanGtk.Proofs.editor_input_cancel
LeanGtk.Proofs.editor_input_commit
LeanGtk.Proofs.editor_input_history
```

### `LeanGtk.Proofs.Correctness.EditorInvariants`

```text
LeanGtk.Proofs.editor_coalescing
LeanGtk.Proofs.editor_invariants
LeanGtk.Proofs.editor_undo
```

### `LeanGtk.Proofs.Correctness.Environment`

```text
LeanGtk.Proofs.environment_invalid
LeanGtk.Proofs.environment_modifier
LeanGtk.Proofs.environment_nearest
```

### `LeanGtk.Proofs.Correctness.Fill`

```text
LeanGtk.Proofs.fill_eq_coverage_spec
LeanGtk.Proofs.fill_work_bound
```

### `LeanGtk.Proofs.Correctness.Flatten`

```text
LeanGtk.Proofs.flatten_seg_count
LeanGtk.Proofs.flatten_size_bound
LeanGtk.Proofs.flatten_vertex_rounding
LeanGtk.Proofs.flatten_within_tol
LeanGtk.Proofs.quad_elevation_exact
```

### `LeanGtk.Proofs.Correctness.Focus`

```text
LeanGtk.Proofs.focus_cycle
LeanGtk.Proofs.focus_ownership
LeanGtk.Proofs.focus_repair
```

### `LeanGtk.Proofs.Correctness.Frames`

```text
LeanGtk.Proofs.frame_insets
LeanGtk.Proofs.frame_placement
```

### `LeanGtk.Proofs.Correctness.Geometry`

```text
LeanGtk.Proofs.rect_empty_normal_form
LeanGtk.Proofs.rect_inter_assoc
LeanGtk.Proofs.rect_inter_comm
LeanGtk.Proofs.rect_inter_contains
LeanGtk.Proofs.rect_inter_idempotent
LeanGtk.Proofs.rect_normal_unique
LeanGtk.Proofs.rect_ops_normal
LeanGtk.Proofs.rect_subset_union
LeanGtk.Proofs.rect_union_least
LeanGtk.Proofs.region_diff_contains
LeanGtk.Proofs.region_inter_contains
LeanGtk.Proofs.region_union_contains
```

### `LeanGtk.Proofs.Correctness.Gestures`

```text
LeanGtk.Proofs.gesture_completion
LeanGtk.Proofs.gesture_exclusive
LeanGtk.Proofs.gesture_priority
```

### `LeanGtk.Proofs.Correctness.Grapheme`

```text
LeanGtk.Proofs.grapheme_partition
```

### `LeanGtk.Proofs.Correctness.Grids`

```text
LeanGtk.Proofs.grid_budget
LeanGtk.Proofs.grid_disjoint
LeanGtk.Proofs.grid_gaps
LeanGtk.Proofs.grid_span
```

### `LeanGtk.Proofs.Correctness.HostInput`

```text
LeanGtk.Proofs.host_activation
LeanGtk.Proofs.host_idle
LeanGtk.Proofs.host_native
LeanGtk.Proofs.host_retry
LeanGtk.Proofs.host_tasks
LeanGtk.Proofs.host_transactions
```

### `LeanGtk.Proofs.Correctness.KeyedLists`

```text
LeanGtk.Proofs.keyed_duplicate
LeanGtk.Proofs.keyed_keep
```

### `LeanGtk.Proofs.Correctness.LayoutCore`

```text
LeanGtk.Proofs.layout_cache
LeanGtk.Proofs.layout_containment
LeanGtk.Proofs.layout_custom
LeanGtk.Proofs.layout_linear
LeanGtk.Proofs.layout_size
```

### `LeanGtk.Proofs.Correctness.Lifecycle`

```text
LeanGtk.Proofs.lifecycle_alternates
LeanGtk.Proofs.lifecycle_events
LeanGtk.Proofs.lifecycle_owner
LeanGtk.Proofs.lifecycle_tasks
```

### `LeanGtk.Proofs.Correctness.LineBreak`

```text
LeanGtk.Proofs.line_break_longest
LeanGtk.Proofs.line_break_partition
LeanGtk.Proofs.line_break_valid
LeanGtk.Proofs.line_break_width
```

### `LeanGtk.Proofs.Correctness.LocalState`

```text
LeanGtk.Proofs.local_state_preserved
LeanGtk.Proofs.local_state_render
```

### `LeanGtk.Proofs.Correctness.Memo`

```text
LeanGtk.Proofs.memo_sound
```

### `LeanGtk.Proofs.Correctness.MenuCommands`

```text
LeanGtk.Proofs.menu_commands
LeanGtk.Proofs.menu_consumer
```

### `LeanGtk.Proofs.Correctness.Mirroring`

```text
LeanGtk.Proofs.mirror_driver
LeanGtk.Proofs.mirror_geometry
LeanGtk.Proofs.mirror_layout
LeanGtk.Proofs.mirror_native_stack
```

### `LeanGtk.Proofs.Correctness.Modal`

```text
LeanGtk.Proofs.alert_secure
LeanGtk.Proofs.modal_focus
LeanGtk.Proofs.modal_present
```

### `LeanGtk.Proofs.Correctness.Numbers`

```text
LeanGtk.Proofs.device_conversion_error_le_half_subpixel
LeanGtk.Proofs.device_conversion_monotone
LeanGtk.Proofs.len_add_exact
LeanGtk.Proofs.len_edge_monotone
LeanGtk.Proofs.len_mul_int_exact
LeanGtk.Proofs.len_neg_exact
LeanGtk.Proofs.len_order_exact
LeanGtk.Proofs.len_round_trip
LeanGtk.Proofs.len_rounding_error_le_half_unit
LeanGtk.Proofs.len_sub_exact
LeanGtk.Proofs.snap_adjacent_no_gap
LeanGtk.Proofs.snap_adjacent_no_overlap
LeanGtk.Proofs.snap_monotone
LeanGtk.Proofs.snap_shift_whole_pixels
```

### `LeanGtk.Proofs.Correctness.PaintContainment`

```text
LeanGtk.Proofs.paint_ancestor
LeanGtk.Proofs.paint_containment
LeanGtk.Proofs.paint_raster
```

### `LeanGtk.Proofs.Correctness.Paragraph`

```text
LeanGtk.Proofs.paragraph_advance
LeanGtk.Proofs.paragraph_breaks
LeanGtk.Proofs.paragraph_position
```

### `LeanGtk.Proofs.Correctness.Placement`

```text
LeanGtk.Proofs.layer_hits
LeanGtk.Proofs.place_inside
```

### `LeanGtk.Proofs.Correctness.Presentation`

```text
LeanGtk.Proofs.frames
LeanGtk.Proofs.frames_local
LeanGtk.Proofs.frames_transfer
```

### `LeanGtk.Proofs.Correctness.Press`

```text
LeanGtk.Proofs.press_excursion
LeanGtk.Proofs.press_terminal
LeanGtk.Proofs.press_timing
```

### `LeanGtk.Proofs.Correctness.Reconcile`

```text
LeanGtk.Proofs.reconcile_keep
LeanGtk.Proofs.reconcile_replace
LeanGtk.Proofs.reconcile_resolver
LeanGtk.Proofs.reconcile_view
```

### `LeanGtk.Proofs.Correctness.ReduceMotion`

```text
LeanGtk.Proofs.reduce_descriptor
LeanGtk.Proofs.reduce_inflight
LeanGtk.Proofs.reduce_schedules
```

### `LeanGtk.Proofs.Correctness.Render`

```text
LeanGtk.Proofs.render_eq_denote
LeanGtk.Proofs.render_outside_clip
LeanGtk.Proofs.render_preserves_surface
```

### `LeanGtk.Proofs.Correctness.Routing`

```text
LeanGtk.Proofs.routing_grab
LeanGtk.Proofs.routing_order
LeanGtk.Proofs.routing_present
```

### `LeanGtk.Proofs.Correctness.Runtime`

```text
LeanGtk.Proofs.runtime_bounds
LeanGtk.Proofs.runtime_budget
LeanGtk.Proofs.runtime_defer
LeanGtk.Proofs.runtime_order
LeanGtk.Proofs.runtime_progress
LeanGtk.Proofs.runtime_schedule
LeanGtk.Proofs.runtime_scroll
LeanGtk.Proofs.runtime_snapshot
```

### `LeanGtk.Proofs.Correctness.Sampling`

```text
LeanGtk.Proofs.bilinear_scale_samples_centres
LeanGtk.Proofs.bilinear_weights_sum
LeanGtk.Proofs.bilinear_within_taps
LeanGtk.Proofs.gradient_fixed_point_is_rounded_ramp
LeanGtk.Proofs.gradient_radial_parameter_exact
LeanGtk.Proofs.gradient_stop_colours
LeanGtk.Proofs.letterbox_maps_to_source_or_border
LeanGtk.Proofs.resampling_respects_side_limit
LeanGtk.Proofs.scale_nearest_samples_source
```

### `LeanGtk.Proofs.Correctness.Scheduler`

```text
LeanGtk.Proofs.scheduler_clock
LeanGtk.Proofs.scheduler_due
LeanGtk.Proofs.scheduler_frame
LeanGtk.Proofs.scheduler_idle
LeanGtk.Proofs.scheduler_pacing
LeanGtk.Proofs.scheduler_wake
```

### `LeanGtk.Proofs.Correctness.ScrollPhysics`

```text
LeanGtk.Proofs.physics_demand
LeanGtk.Proofs.physics_motion
LeanGtk.Proofs.physics_offset
LeanGtk.Proofs.physics_thumb
```

### `LeanGtk.Proofs.Correctness.Scrolling`

```text
LeanGtk.Proofs.scroll_end
LeanGtk.Proofs.scroll_mono
LeanGtk.Proofs.scroll_offset
LeanGtk.Proofs.scroll_thumb
```

### `LeanGtk.Proofs.Correctness.Shape2`

```text
LeanGtk.Proofs.advanced_shaping
```

### `LeanGtk.Proofs.Correctness.Shaping`

```text
LeanGtk.Proofs.shaping_partition
```

### `LeanGtk.Proofs.Correctness.Shortcuts`

```text
LeanGtk.Proofs.shortcut_conflicts
LeanGtk.Proofs.shortcut_consumer
LeanGtk.Proofs.shortcut_resolution
```

### `LeanGtk.Proofs.Correctness.Snapping`

```text
LeanGtk.Proofs.snapping_inside
LeanGtk.Proofs.snapping_siblings
LeanGtk.Proofs.snapping_spacing
LeanGtk.Proofs.snapping_tree
```

### `LeanGtk.Proofs.Correctness.Snapshot`

```text
LeanGtk.Proofs.snapshot_frame
LeanGtk.Proofs.snapshot_local
LeanGtk.Proofs.snapshot_updates
```

### `LeanGtk.Proofs.Correctness.Springs`

```text
LeanGtk.Proofs.spring_continuity
LeanGtk.Proofs.spring_deadline
LeanGtk.Proofs.spring_retarget
LeanGtk.Proofs.spring_steps
```

### `LeanGtk.Proofs.Correctness.Stacks`

```text
LeanGtk.Proofs.stack_fill
LeanGtk.Proofs.stack_grants
LeanGtk.Proofs.stack_order
LeanGtk.Proofs.stack_spacing
```

### `LeanGtk.Proofs.Correctness.Surface`

```text
LeanGtk.Proofs.surface_new_respects_side_limit
LeanGtk.Proofs.surface_ops_keep_size
LeanGtk.Proofs.surface_rect_bytes_exact
LeanGtk.Proofs.surface_row_server_round_trip
LeanGtk.Proofs.surface_size_bounded
```

### `LeanGtk.Proofs.Correctness.Targets`

```text
LeanGtk.Proofs.target_audit
LeanGtk.Proofs.target_incompatible
LeanGtk.Proofs.target_intrinsics
LeanGtk.Proofs.target_layout
```

### `LeanGtk.Proofs.Correctness.TextInput`

```text
LeanGtk.Proofs.text_input_cancel
LeanGtk.Proofs.text_input_commit
```

### `LeanGtk.Proofs.Correctness.TextLayout`

```text
LeanGtk.Proofs.text_layout
LeanGtk.Proofs.text_natural
```

### `LeanGtk.Proofs.Correctness.TextPaint`

```text
LeanGtk.Proofs.text_ink_bounds
LeanGtk.Proofs.text_mask_render
LeanGtk.Proofs.text_paint_advance
```

### `LeanGtk.Proofs.Correctness.Timelines`

```text
LeanGtk.Proofs.timeline_endpoints
LeanGtk.Proofs.timeline_retarget
LeanGtk.Proofs.timeline_spring_axes
```

### `LeanGtk.Proofs.Correctness.Tracks`

```text
LeanGtk.Proofs.track_demand
LeanGtk.Proofs.track_prior
LeanGtk.Proofs.track_retarget
LeanGtk.Proofs.track_sample
LeanGtk.Proofs.track_updates
```

### `LeanGtk.Proofs.Correctness.Transactions`

```text
LeanGtk.Proofs.transaction_channels
LeanGtk.Proofs.transaction_matches
LeanGtk.Proofs.transaction_scope
```

### `LeanGtk.Proofs.Correctness.TransitionRuntime`

```text
LeanGtk.Proofs.transition_runtime_composite
LeanGtk.Proofs.transition_runtime_deadline
LeanGtk.Proofs.transition_runtime_isolation
```

### `LeanGtk.Proofs.Correctness.Transitions`

```text
LeanGtk.Proofs.transition_commit
LeanGtk.Proofs.transition_deadline
LeanGtk.Proofs.transition_isolation
```

### `LeanGtk.Proofs.Correctness.Truncation`

```text
LeanGtk.Proofs.truncation_fit
LeanGtk.Proofs.truncation_reject
LeanGtk.Proofs.truncation_text
```

### `LeanGtk.Proofs.Correctness.ViewMap`

```text
LeanGtk.Proofs.view_map
```

### `LeanGtk.Proofs.Correctness.Virtualization`

```text
LeanGtk.Proofs.lazy_pixels
```

### `LeanGtk.Proofs.Correctness.WindowAnimation`

```text
LeanGtk.Proofs.window_animation
LeanGtk.Proofs.window_animation_demand
LeanGtk.Proofs.window_animation_retry
LeanGtk.Proofs.window_tracks
```

### `LeanGtk.Proofs.Correctness.X11Client`

```text
LeanGtk.Proofs.x11_client_event
LeanGtk.Proofs.x11_client_lifetime
LeanGtk.Proofs.x11_client_read
LeanGtk.Proofs.x11_client_write
LeanGtk.Proofs.x11_selection_write
LeanGtk.Proofs.x11_xdnd_write
```

### `LeanGtk.Proofs.Correctness.X11Graphics`

```text
LeanGtk.Proofs.x11_graphics_roundtrip
LeanGtk.Proofs.x11_graphics_wire
LeanGtk.Proofs.x11_put_image
```

### `LeanGtk.Proofs.Correctness.X11Ids`

```text
LeanGtk.Proofs.x11_ids_ack
LeanGtk.Proofs.x11_ids_create
LeanGtk.Proofs.x11_ids_destroy
LeanGtk.Proofs.x11_ids_held
LeanGtk.Proofs.x11_ids_live
LeanGtk.Proofs.x11_ids_revoked
```

### `LeanGtk.Proofs.Correctness.X11Present`

```text
LeanGtk.Proofs.x11_present
LeanGtk.Proofs.x11_present_damage
```

### `LeanGtk.Proofs.Correctness.X11Requests`

```text
LeanGtk.Proofs.x11_request_fields
LeanGtk.Proofs.x11_request_payload
LeanGtk.Proofs.x11_request_roundtrip
```

### `LeanGtk.Proofs.Correctness.X11Resources`

```text
LeanGtk.Proofs.x11_resources
LeanGtk.Proofs.x11_resources_lifetime
```

### `LeanGtk.Proofs.Correctness.X11Sequence`

```text
LeanGtk.Proofs.x11_sequence_issue
LeanGtk.Proofs.x11_sequence_response
```

### `LeanGtk.Proofs.Correctness.X11Windows`

```text
LeanGtk.Proofs.x11_windows_roundtrip
LeanGtk.Proofs.x11_windows_wire
```

### `LeanGtk.Proofs.Privacy.EmbeddedFootprint`

```text
LeanGtk.Proofs.embedded_effects
LeanGtk.Proofs.embedded_footprint
```

### `LeanGtk.Proofs.Privacy.Footprint`

```text
LeanGtk.Proofs.display_footprint
LeanGtk.Proofs.host_authority
LeanGtk.Proofs.host_footprint
```

### `LeanGtk.Proofs.Privacy.MultiFootprint`

```text
LeanGtk.Proofs.multi_display_footprint
```

### `LeanGtk.Proofs.Security.Activation`

```text
LeanGtk.Proofs.activation_gate
LeanGtk.Proofs.activation_mint
LeanGtk.Proofs.activation_trace
LeanGtk.Proofs.commands_closed
```

### `LeanGtk.Proofs.Security.Clipboard`

```text
LeanGtk.Proofs.selection_offer
LeanGtk.Proofs.selection_receive
LeanGtk.Proofs.selection_send
LeanGtk.Proofs.selection_write
```

### `LeanGtk.Proofs.Security.Drops`

```text
LeanGtk.Proofs.drop_format
LeanGtk.Proofs.drop_geometry
LeanGtk.Proofs.internal_drop
```

### `LeanGtk.Proofs.Security.Grants`

```text
LeanGtk.Proofs.chooser_grant
LeanGtk.Proofs.chooser_path
```

### `LeanGtk.Proofs.Security.HitTesting`

```text
LeanGtk.Proofs.hit_geometry
LeanGtk.Proofs.hit_topmost
```

### `LeanGtk.Proofs.Security.PortalDispatch`

```text
LeanGtk.Proofs.portal_emit
LeanGtk.Proofs.portal_first_byte
```

### `LeanGtk.Proofs.Security.Portals`

```text
LeanGtk.Proofs.portal_creation
LeanGtk.Proofs.portal_source
```

### `LeanGtk.Proofs.Security.SecretFields`

```text
LeanGtk.Proofs.secret_copy
LeanGtk.Proofs.secret_fields
LeanGtk.Proofs.secret_values
```

### `LeanGtk.Proofs.Security.SecureActions`

```text
LeanGtk.Proofs.secure_press
LeanGtk.Proofs.secure_replacement
```

### `LeanGtk.Proofs.Security.Xdnd`

```text
LeanGtk.Proofs.xdnd_completed
LeanGtk.Proofs.xdnd_files
LeanGtk.Proofs.xdnd_stale
```

### `LeanGtk.Proofs.Stability.DBusClient`

```text
LeanGtk.Proofs.dbus_client_replies
```

### `LeanGtk.Proofs.Stability.DBusCodec`

```text
LeanGtk.Proofs.dbus_message_progress
LeanGtk.Proofs.dbus_message_roundtrip
```

### `LeanGtk.Proofs.Stability.DBusFrame`

```text
LeanGtk.Proofs.dbus_frame_progress
LeanGtk.Proofs.dbus_frame_roundtrip
```

### `LeanGtk.Proofs.Stability.DBusSignature`

```text
LeanGtk.Proofs.dbus_signature_canonical
LeanGtk.Proofs.dbus_signature_encode
LeanGtk.Proofs.dbus_signature_read
```

### `LeanGtk.Proofs.Stability.DBusValue`

```text
LeanGtk.Proofs.dbus_value_progress
LeanGtk.Proofs.dbus_value_roundtrip
```

### `LeanGtk.Proofs.Stability.EventStreams`

```text
LeanGtk.Proofs.event_alternation
LeanGtk.Proofs.event_reset
LeanGtk.Proofs.event_validation
```

### `LeanGtk.Proofs.Stability.FontCmap`

```text
LeanGtk.Proofs.font_cmap_bounds
LeanGtk.Proofs.font_cmap_glyphs
LeanGtk.Proofs.font_cmap_indirect
```

### `LeanGtk.Proofs.Stability.FontDirectory`

```text
LeanGtk.Proofs.font_directory_bounds
LeanGtk.Proofs.font_read_bounds
LeanGtk.Proofs.font_table_bounds
```

### `LeanGtk.Proofs.Stability.FontKerning`

```text
LeanGtk.Proofs.font_kerning_glyphs
LeanGtk.Proofs.font_kerning_offsets
LeanGtk.Proofs.font_kerning_tables
```

### `LeanGtk.Proofs.Stability.FontMetrics`

```text
LeanGtk.Proofs.font_bearing_bounds
LeanGtk.Proofs.font_metric_count
LeanGtk.Proofs.font_name_bounds
```

### `LeanGtk.Proofs.Stability.FontOutlines`

```text
LeanGtk.Proofs.outline_bounds
LeanGtk.Proofs.outline_visit
```

### `LeanGtk.Proofs.Stability.FontTables`

```text
LeanGtk.Proofs.font_post_read_bounds
LeanGtk.Proofs.font_tables_bounds
LeanGtk.Proofs.font_tables_glyphs
```

### `LeanGtk.Proofs.Stability.GlyphRecords`

```text
LeanGtk.Proofs.glyph_loca_read
LeanGtk.Proofs.glyph_record_valid
LeanGtk.Proofs.glyph_slice_bounds
```

### `LeanGtk.Proofs.Stability.Inflate`

```text
LeanGtk.Proofs.inflate_output_bounded
LeanGtk.Proofs.inflate_stored_round_trip
LeanGtk.Proofs.inflate_work_bounded
```

### `LeanGtk.Proofs.Stability.MacEvent`

```text
LeanGtk.Proofs.mac_event_progress
```

### `LeanGtk.Proofs.Stability.Png`

```text
LeanGtk.Proofs.png_default_of_zlib
LeanGtk.Proofs.png_framing_round_trip
LeanGtk.Proofs.png_stored_round_trip
```

### `LeanGtk.Proofs.Stability.Queues`

```text
LeanGtk.Proofs.event_queue
LeanGtk.Proofs.message_drain
LeanGtk.Proofs.message_queue
```

### `LeanGtk.Proofs.Stability.RenderWork`

```text
LeanGtk.Proofs.render_work_bound
```

### `LeanGtk.Proofs.Stability.Stroke`

```text
LeanGtk.Proofs.stroke_size_bound
LeanGtk.Proofs.stroke_work_bound
```

### `LeanGtk.Proofs.Stability.TileCache`

```text
LeanGtk.Proofs.tile_cache_bounds
LeanGtk.Proofs.tile_cache_stale
```

### `LeanGtk.Proofs.Stability.Utf8`

```text
LeanGtk.Proofs.utf8_bounds
LeanGtk.Proofs.utf8_preservation
LeanGtk.Proofs.utf8_replacement
```

### `LeanGtk.Proofs.Stability.WaylandCodec`

```text
LeanGtk.Proofs.wayland_codec_progress
LeanGtk.Proofs.wayland_codec_roundtrip
```

### `LeanGtk.Proofs.Stability.WaylandFrame`

```text
LeanGtk.Proofs.wayland_frame_progress
LeanGtk.Proofs.wayland_frame_roundtrip
```

### `LeanGtk.Proofs.Stability.WaylandRegistry`

```text
LeanGtk.Proofs.wayland_registry_bind
LeanGtk.Proofs.wayland_registry_ids
LeanGtk.Proofs.wayland_registry_retirement
```

### `LeanGtk.Proofs.Stability.X11Decode`

```text
LeanGtk.Proofs.x11_error
LeanGtk.Proofs.x11_inspect
LeanGtk.Proofs.x11_reply
LeanGtk.Proofs.x11_response_exact
```

### `LeanGtk.Proofs.Stability.X11EventDecode`

```text
LeanGtk.Proofs.x11_event
LeanGtk.Proofs.x11_event_exact
LeanGtk.Proofs.x11_event_generic
```

### `LeanGtk.Proofs.Stability.X11Events`

```text
LeanGtk.Proofs.x11_events
LeanGtk.Proofs.x11_events_reject
```

### `LeanGtk.Proofs.Stability.X11Setup`

```text
LeanGtk.Proofs.x11_setup_decode
LeanGtk.Proofs.x11_setup_frame
LeanGtk.Proofs.x11_setup_request
```

### `LeanGtk.Proofs.Stability.X11Wire`

```text
LeanGtk.Proofs.x11_authority
LeanGtk.Proofs.x11_authority_stream
LeanGtk.Proofs.x11_cards
LeanGtk.Proofs.x11_padding
LeanGtk.Proofs.x11_str
```

### `LeanGtk.Spec.Correctness.Accessibility`

```text
LeanGtk.Spec.accessibility_actions
LeanGtk.Spec.accessibility_geometry
LeanGtk.Spec.accessibility_order
LeanGtk.Spec.accessibility_state
```

### `LeanGtk.Spec.Correctness.Affine`

```text
LeanGtk.Spec.aff_apply_comp
LeanGtk.Spec.aff_apply_inv_apply
LeanGtk.Spec.aff_comp_assoc
LeanGtk.Spec.aff_comp_id
LeanGtk.Spec.aff_id_comp
LeanGtk.Spec.aff_inv_apply_apply
```

### `LeanGtk.Spec.Correctness.AnimatedFrames`

```text
LeanGtk.Spec.animated_hit
LeanGtk.Spec.animated_layout
LeanGtk.Spec.animated_paint
LeanGtk.Spec.animated_scroll
```

### `LeanGtk.Spec.Correctness.AnimationClock`

```text
LeanGtk.Spec.animation_advance
LeanGtk.Spec.animation_demand
LeanGtk.Spec.animation_trace
LeanGtk.Spec.animation_track
```

### `LeanGtk.Spec.Correctness.AnimationRuntime`

```text
LeanGtk.Spec.animation_runtime_frame
LeanGtk.Spec.animation_runtime_pending
LeanGtk.Spec.animation_runtime_plan
LeanGtk.Spec.animation_runtime_tracks
```

### `LeanGtk.Spec.Correctness.Bidi`

```text
LeanGtk.Spec.bidi_reordering
```

### `LeanGtk.Spec.Correctness.Bindings`

```text
LeanGtk.Spec.binding_checked
LeanGtk.Spec.binding_composition
LeanGtk.Spec.binding_laws
LeanGtk.Spec.binding_missing
```

### `LeanGtk.Spec.Correctness.Blur`

```text
LeanGtk.Spec.blur_eq_three_box_filters
LeanGtk.Spec.blur_values_in_range
LeanGtk.Spec.blur_zero_outside_grown_bounds
```

### `LeanGtk.Spec.Correctness.Caret`

```text
LeanGtk.Spec.caret_roundtrip
```

### `LeanGtk.Spec.Correctness.Commands`

```text
LeanGtk.Spec.commands_authority
LeanGtk.Spec.commands_batch
LeanGtk.Spec.commands_channels
LeanGtk.Spec.commands_pending
LeanGtk.Spec.commands_tasks
```

### `LeanGtk.Spec.Correctness.Compositing`

```text
LeanGtk.Spec.over8_correctly_rounded
LeanGtk.Spec.over8_opaque_source
LeanGtk.Spec.over8_preserves_premultiplied
LeanGtk.Spec.over8_transparent_source
```

### `LeanGtk.Spec.Correctness.ContentCoordinates`

```text
LeanGtk.Spec.content_screen_content
LeanGtk.Spec.screen_content_screen
```

### `LeanGtk.Spec.Correctness.Contrast`

```text
LeanGtk.Spec.theme_contrast
LeanGtk.Spec.wcag_channels
LeanGtk.Spec.wcag_luminance
```

### `LeanGtk.Spec.Correctness.ControlAudit`

```text
LeanGtk.Spec.control_activation
LeanGtk.Spec.control_edit
LeanGtk.Spec.control_names
LeanGtk.Spec.control_samples
LeanGtk.Spec.control_steps
```

### `LeanGtk.Spec.Correctness.ControlLayout`

```text
LeanGtk.Spec.control_natural
LeanGtk.Spec.control_presentation
LeanGtk.Spec.control_targets
```

### `LeanGtk.Spec.Correctness.CoverageSpec`

```text
LeanGtk.Spec.coverage_disjoint_areas_add
LeanGtk.Spec.coverage_in_range
LeanGtk.Spec.coverage_rect_exact
LeanGtk.Spec.coverage_translate
```

### `LeanGtk.Spec.Correctness.Culling`

```text
LeanGtk.Spec.bounds_sound
LeanGtk.Spec.opaque_region
LeanGtk.Spec.render_cull
LeanGtk.Spec.skip_opaque_prefix
```

### `LeanGtk.Spec.Correctness.Curves`

```text
LeanGtk.Spec.curve_bisection
LeanGtk.Spec.curve_range
LeanGtk.Spec.lerp_range
```

### `LeanGtk.Spec.Correctness.Damage`

```text
LeanGtk.Spec.damage_sound
LeanGtk.Spec.frame_equation
```

### `LeanGtk.Spec.Correctness.Denotation`

```text
LeanGtk.Spec.container_composition
LeanGtk.Spec.opacity_group_layer
LeanGtk.Spec.rectangular_clip
```

### `LeanGtk.Spec.Correctness.Dispatch`

```text
LeanGtk.Spec.dispatch_grab
LeanGtk.Spec.dispatch_pairing
LeanGtk.Spec.dispatch_pointer
LeanGtk.Spec.dispatch_repair
LeanGtk.Spec.dispatch_route
LeanGtk.Spec.dispatch_tap_bounds
```

### `LeanGtk.Spec.Correctness.Distribution`

```text
LeanGtk.Spec.distribution_children
LeanGtk.Spec.distribution_extremes
LeanGtk.Spec.distribution_fit
LeanGtk.Spec.distribution_remainder
```

### `LeanGtk.Spec.Correctness.Drag`

```text
LeanGtk.Spec.drag_displacement
LeanGtk.Spec.drag_hover_finish
```

### `LeanGtk.Spec.Correctness.Editing`

```text
LeanGtk.Spec.editing_boundaries
LeanGtk.Spec.editing_history
```

### `LeanGtk.Spec.Correctness.EditorInput`

```text
LeanGtk.Spec.editor_input_cancel
LeanGtk.Spec.editor_input_commit
LeanGtk.Spec.editor_input_history
```

### `LeanGtk.Spec.Correctness.EditorInvariants`

```text
LeanGtk.Spec.editor_coalescing
LeanGtk.Spec.editor_invariants
LeanGtk.Spec.editor_undo
```

### `LeanGtk.Spec.Correctness.Environment`

```text
LeanGtk.Spec.environment_invalid
LeanGtk.Spec.environment_modifier
LeanGtk.Spec.environment_nearest
```

### `LeanGtk.Spec.Correctness.Fill`

```text
LeanGtk.Spec.fill_eq_coverage_spec
LeanGtk.Spec.fill_work_bound
```

### `LeanGtk.Spec.Correctness.Flatten`

```text
LeanGtk.Spec.flatten_seg_count
LeanGtk.Spec.flatten_size_bound
LeanGtk.Spec.flatten_vertex_rounding
LeanGtk.Spec.flatten_within_tol
LeanGtk.Spec.quad_elevation_exact
```

### `LeanGtk.Spec.Correctness.Focus`

```text
LeanGtk.Spec.focus_cycle
LeanGtk.Spec.focus_ownership
LeanGtk.Spec.focus_repair
```

### `LeanGtk.Spec.Correctness.Frames`

```text
LeanGtk.Spec.frame_insets
LeanGtk.Spec.frame_placement
```

### `LeanGtk.Spec.Correctness.Geometry`

```text
LeanGtk.Spec.rect_empty_normal_form
LeanGtk.Spec.rect_inter_assoc
LeanGtk.Spec.rect_inter_comm
LeanGtk.Spec.rect_inter_contains
LeanGtk.Spec.rect_inter_idempotent
LeanGtk.Spec.rect_normal_unique
LeanGtk.Spec.rect_ops_normal
LeanGtk.Spec.rect_subset_union
LeanGtk.Spec.rect_union_least
LeanGtk.Spec.region_diff_contains
LeanGtk.Spec.region_inter_contains
LeanGtk.Spec.region_union_contains
```

### `LeanGtk.Spec.Correctness.Gestures`

```text
LeanGtk.Spec.gesture_completion
LeanGtk.Spec.gesture_exclusive
LeanGtk.Spec.gesture_priority
```

### `LeanGtk.Spec.Correctness.Grapheme`

```text
LeanGtk.Spec.grapheme_partition
```

### `LeanGtk.Spec.Correctness.Grids`

```text
LeanGtk.Spec.grid_budget
LeanGtk.Spec.grid_disjoint
LeanGtk.Spec.grid_gaps
LeanGtk.Spec.grid_span
```

### `LeanGtk.Spec.Correctness.HostInput`

```text
LeanGtk.Spec.host_activation
LeanGtk.Spec.host_idle
LeanGtk.Spec.host_native
LeanGtk.Spec.host_retry
LeanGtk.Spec.host_tasks
LeanGtk.Spec.host_transactions
```

### `LeanGtk.Spec.Correctness.KeyedLists`

```text
LeanGtk.Spec.keyed_duplicate
LeanGtk.Spec.keyed_keep
```

### `LeanGtk.Spec.Correctness.LayoutCore`

```text
LeanGtk.Spec.layout_cache
LeanGtk.Spec.layout_containment
LeanGtk.Spec.layout_custom
LeanGtk.Spec.layout_linear
LeanGtk.Spec.layout_size
```

### `LeanGtk.Spec.Correctness.Lifecycle`

```text
LeanGtk.Spec.lifecycle_alternates
LeanGtk.Spec.lifecycle_events
LeanGtk.Spec.lifecycle_owner
LeanGtk.Spec.lifecycle_tasks
```

### `LeanGtk.Spec.Correctness.LineBreak`

```text
LeanGtk.Spec.line_break_longest
LeanGtk.Spec.line_break_partition
LeanGtk.Spec.line_break_valid
LeanGtk.Spec.line_break_width
```

### `LeanGtk.Spec.Correctness.LocalState`

```text
LeanGtk.Spec.local_state_preserved
LeanGtk.Spec.local_state_render
```

### `LeanGtk.Spec.Correctness.Memo`

```text
LeanGtk.Spec.memo_sound
```

### `LeanGtk.Spec.Correctness.MenuCommands`

```text
LeanGtk.Spec.menu_commands
LeanGtk.Spec.menu_consumer
```

### `LeanGtk.Spec.Correctness.Mirroring`

```text
LeanGtk.Spec.mirror_driver
LeanGtk.Spec.mirror_geometry
LeanGtk.Spec.mirror_layout
LeanGtk.Spec.mirror_native_stack
```

### `LeanGtk.Spec.Correctness.Modal`

```text
LeanGtk.Spec.alert_secure
LeanGtk.Spec.modal_focus
LeanGtk.Spec.modal_present
```

### `LeanGtk.Spec.Correctness.Numbers`

```text
LeanGtk.Spec.device_conversion_error_le_half_subpixel
LeanGtk.Spec.device_conversion_monotone
LeanGtk.Spec.len_add_exact
LeanGtk.Spec.len_edge_monotone
LeanGtk.Spec.len_mul_int_exact
LeanGtk.Spec.len_neg_exact
LeanGtk.Spec.len_order_exact
LeanGtk.Spec.len_round_trip
LeanGtk.Spec.len_rounding_error_le_half_unit
LeanGtk.Spec.len_sub_exact
LeanGtk.Spec.snap_adjacent_no_gap
LeanGtk.Spec.snap_adjacent_no_overlap
LeanGtk.Spec.snap_monotone
LeanGtk.Spec.snap_shift_whole_pixels
```

### `LeanGtk.Spec.Correctness.PaintContainment`

```text
LeanGtk.Spec.paint_ancestor
LeanGtk.Spec.paint_containment
LeanGtk.Spec.paint_raster
```

### `LeanGtk.Spec.Correctness.Paragraph`

```text
LeanGtk.Spec.paragraph_advance
LeanGtk.Spec.paragraph_breaks
LeanGtk.Spec.paragraph_position
```

### `LeanGtk.Spec.Correctness.Placement`

```text
LeanGtk.Spec.layer_hits
LeanGtk.Spec.place_inside
```

### `LeanGtk.Spec.Correctness.Presentation`

```text
LeanGtk.Spec.Presented
LeanGtk.Spec.frames
LeanGtk.Spec.frames_local
LeanGtk.Spec.frames_transfer
```

### `LeanGtk.Spec.Correctness.Press`

```text
LeanGtk.Spec.press_excursion
LeanGtk.Spec.press_terminal
LeanGtk.Spec.press_timing
```

### `LeanGtk.Spec.Correctness.Reconcile`

```text
LeanGtk.Spec.reconcile_keep
LeanGtk.Spec.reconcile_replace
LeanGtk.Spec.reconcile_resolver
LeanGtk.Spec.reconcile_view
```

### `LeanGtk.Spec.Correctness.ReduceMotion`

```text
LeanGtk.Spec.reduce_descriptor
LeanGtk.Spec.reduce_inflight
LeanGtk.Spec.reduce_schedules
```

### `LeanGtk.Spec.Correctness.Render`

```text
LeanGtk.Spec.render_eq_denote
LeanGtk.Spec.render_outside_clip
LeanGtk.Spec.render_preserves_surface
```

### `LeanGtk.Spec.Correctness.Routing`

```text
LeanGtk.Spec.routing_grab
LeanGtk.Spec.routing_order
LeanGtk.Spec.routing_present
```

### `LeanGtk.Spec.Correctness.Runtime`

```text
LeanGtk.Spec.runtime_bounds
LeanGtk.Spec.runtime_budget
LeanGtk.Spec.runtime_defer
LeanGtk.Spec.runtime_order
LeanGtk.Spec.runtime_progress
LeanGtk.Spec.runtime_schedule
LeanGtk.Spec.runtime_scroll
LeanGtk.Spec.runtime_snapshot
```

### `LeanGtk.Spec.Correctness.Sampling`

```text
LeanGtk.Spec.bilinear_scale_samples_centres
LeanGtk.Spec.bilinear_weights_sum
LeanGtk.Spec.bilinear_within_taps
LeanGtk.Spec.gradient_fixed_point_is_rounded_ramp
LeanGtk.Spec.gradient_radial_parameter_exact
LeanGtk.Spec.gradient_stop_colours
LeanGtk.Spec.letterbox_maps_to_source_or_border
LeanGtk.Spec.resampling_respects_side_limit
LeanGtk.Spec.scale_nearest_samples_source
```

### `LeanGtk.Spec.Correctness.Scheduler`

```text
LeanGtk.Spec.scheduler_clock
LeanGtk.Spec.scheduler_due
LeanGtk.Spec.scheduler_frame
LeanGtk.Spec.scheduler_idle
LeanGtk.Spec.scheduler_pacing
LeanGtk.Spec.scheduler_wake
```

### `LeanGtk.Spec.Correctness.ScrollPhysics`

```text
LeanGtk.Spec.physics_demand
LeanGtk.Spec.physics_motion
LeanGtk.Spec.physics_offset
LeanGtk.Spec.physics_thumb
```

### `LeanGtk.Spec.Correctness.Scrolling`

```text
LeanGtk.Spec.scroll_end
LeanGtk.Spec.scroll_mono
LeanGtk.Spec.scroll_offset
LeanGtk.Spec.scroll_thumb
```

### `LeanGtk.Spec.Correctness.Shape2`

```text
LeanGtk.Spec.advanced_shaping
```

### `LeanGtk.Spec.Correctness.Shaping`

```text
LeanGtk.Spec.shaping_partition
```

### `LeanGtk.Spec.Correctness.Shortcuts`

```text
LeanGtk.Spec.Consumes
LeanGtk.Spec.Winning
LeanGtk.Spec.shortcut_conflicts
LeanGtk.Spec.shortcut_consumer
LeanGtk.Spec.shortcut_resolution
```

### `LeanGtk.Spec.Correctness.Snapping`

```text
LeanGtk.Spec.snapping_inside
LeanGtk.Spec.snapping_siblings
LeanGtk.Spec.snapping_spacing
LeanGtk.Spec.snapping_tree
```

### `LeanGtk.Spec.Correctness.Snapshot`

```text
LeanGtk.Spec.FrameEquation
LeanGtk.Spec.snapshot_frame
LeanGtk.Spec.snapshot_local
LeanGtk.Spec.snapshot_updates
```

### `LeanGtk.Spec.Correctness.Springs`

```text
LeanGtk.Spec.spring_continuity
LeanGtk.Spec.spring_deadline
LeanGtk.Spec.spring_retarget
LeanGtk.Spec.spring_steps
```

### `LeanGtk.Spec.Correctness.Stacks`

```text
LeanGtk.Spec.stack_fill
LeanGtk.Spec.stack_grants
LeanGtk.Spec.stack_order
LeanGtk.Spec.stack_spacing
```

### `LeanGtk.Spec.Correctness.Surface`

```text
LeanGtk.Spec.surface_new_respects_side_limit
LeanGtk.Spec.surface_ops_keep_size
LeanGtk.Spec.surface_rect_bytes_exact
LeanGtk.Spec.surface_row_server_round_trip
LeanGtk.Spec.surface_size_bounded
```

### `LeanGtk.Spec.Correctness.Targets`

```text
LeanGtk.Spec.target_audit
LeanGtk.Spec.target_incompatible
LeanGtk.Spec.target_intrinsics
LeanGtk.Spec.target_layout
```

### `LeanGtk.Spec.Correctness.TextInput`

```text
LeanGtk.Spec.text_input_cancel
LeanGtk.Spec.text_input_commit
```

### `LeanGtk.Spec.Correctness.TextLayout`

```text
LeanGtk.Spec.text_layout
LeanGtk.Spec.text_natural
```

### `LeanGtk.Spec.Correctness.TextPaint`

```text
LeanGtk.Spec.text_ink_bounds
LeanGtk.Spec.text_mask_render
LeanGtk.Spec.text_paint_advance
```

### `LeanGtk.Spec.Correctness.Timelines`

```text
LeanGtk.Spec.timeline_endpoints
LeanGtk.Spec.timeline_retarget
LeanGtk.Spec.timeline_spring_axes
```

### `LeanGtk.Spec.Correctness.Tracks`

```text
LeanGtk.Spec.track_demand
LeanGtk.Spec.track_prior
LeanGtk.Spec.track_retarget
LeanGtk.Spec.track_sample
LeanGtk.Spec.track_updates
```

### `LeanGtk.Spec.Correctness.Transactions`

```text
LeanGtk.Spec.transaction_channels
LeanGtk.Spec.transaction_matches
LeanGtk.Spec.transaction_scope
```

### `LeanGtk.Spec.Correctness.TransitionRuntime`

```text
LeanGtk.Spec.transition_runtime_composite
LeanGtk.Spec.transition_runtime_deadline
LeanGtk.Spec.transition_runtime_isolation
```

### `LeanGtk.Spec.Correctness.Transitions`

```text
LeanGtk.Spec.transition_commit
LeanGtk.Spec.transition_deadline
LeanGtk.Spec.transition_isolation
```

### `LeanGtk.Spec.Correctness.Truncation`

```text
LeanGtk.Spec.truncation_fit
LeanGtk.Spec.truncation_reject
LeanGtk.Spec.truncation_text
```

### `LeanGtk.Spec.Correctness.ViewMap`

```text
LeanGtk.Spec.view_map
```

### `LeanGtk.Spec.Correctness.Virtualization`

```text
LeanGtk.Spec.lazy_pixels
```

### `LeanGtk.Spec.Correctness.WindowAnimation`

```text
LeanGtk.Spec.window_animation
LeanGtk.Spec.window_animation_demand
LeanGtk.Spec.window_animation_retry
LeanGtk.Spec.window_tracks
```

### `LeanGtk.Spec.Correctness.X11Client`

```text
LeanGtk.Spec.X11History
LeanGtk.Spec.X11History.answer
LeanGtk.Spec.X11History.cancel
LeanGtk.Spec.X11History.cancelXdnd
LeanGtk.Spec.X11History.driveXdnd
LeanGtk.Spec.X11History.read
LeanGtk.Spec.X11History.selection
LeanGtk.Spec.X11History.send
LeanGtk.Spec.X11History.start
LeanGtk.Spec.X11History.xdnd
LeanGtk.Spec.X11Matched
LeanGtk.Spec.x11_client_event
LeanGtk.Spec.x11_client_lifetime
LeanGtk.Spec.x11_client_read
LeanGtk.Spec.x11_client_write
LeanGtk.Spec.x11_selection_write
LeanGtk.Spec.x11_xdnd_write
```

### `LeanGtk.Spec.Correctness.X11Graphics`

```text
LeanGtk.Spec.x11_graphics_roundtrip
LeanGtk.Spec.x11_graphics_wire
LeanGtk.Spec.x11_put_image
```

### `LeanGtk.Spec.Correctness.X11Ids`

```text
LeanGtk.Spec.x11_ids_ack
LeanGtk.Spec.x11_ids_create
LeanGtk.Spec.x11_ids_destroy
LeanGtk.Spec.x11_ids_held
LeanGtk.Spec.x11_ids_live
LeanGtk.Spec.x11_ids_revoked
```

### `LeanGtk.Spec.Correctness.X11Present`

```text
LeanGtk.Spec.X11Sent
LeanGtk.Spec.packetPixels
LeanGtk.Spec.x11Payload
LeanGtk.Spec.x11_present
LeanGtk.Spec.x11_present_damage
```

### `LeanGtk.Spec.Correctness.X11Requests`

```text
LeanGtk.Spec.x11_request_fields
LeanGtk.Spec.x11_request_payload
LeanGtk.Spec.x11_request_roundtrip
```

### `LeanGtk.Spec.Correctness.X11Resources`

```text
LeanGtk.Spec.X11Effect
LeanGtk.Spec.x11_resources
LeanGtk.Spec.x11_resources_lifetime
```

### `LeanGtk.Spec.Correctness.X11Sequence`

```text
LeanGtk.Spec.x11_sequence_issue
LeanGtk.Spec.x11_sequence_response
```

### `LeanGtk.Spec.Correctness.X11Windows`

```text
LeanGtk.Spec.x11_windows_roundtrip
LeanGtk.Spec.x11_windows_wire
```

### `LeanGtk.Spec.Privacy.EmbeddedFootprint`

```text
LeanGtk.Spec.EmbeddedFootprint
LeanGtk.Spec.embedded_effects
LeanGtk.Spec.embedded_footprint
```

### `LeanGtk.Spec.Privacy.Footprint`

```text
LeanGtk.Spec.NativeFootprint
LeanGtk.Spec.display_footprint
LeanGtk.Spec.host_authority
LeanGtk.Spec.host_footprint
```

### `LeanGtk.Spec.Privacy.MultiFootprint`

```text
LeanGtk.Spec.WindowFootprint
LeanGtk.Spec.multi_display_footprint
```

### `LeanGtk.Spec.Security.Activation`

```text
LeanGtk.Spec.activation_gate
LeanGtk.Spec.activation_mint
LeanGtk.Spec.activation_trace
LeanGtk.Spec.commands_closed
```

### `LeanGtk.Spec.Security.Clipboard`

```text
LeanGtk.Spec.selection_offer
LeanGtk.Spec.selection_receive
LeanGtk.Spec.selection_send
LeanGtk.Spec.selection_write
```

### `LeanGtk.Spec.Security.Drops`

```text
LeanGtk.Spec.drop_format
LeanGtk.Spec.drop_geometry
LeanGtk.Spec.internal_drop
```

### `LeanGtk.Spec.Security.Grants`

```text
LeanGtk.Spec.chooser_grant
LeanGtk.Spec.chooser_path
```

### `LeanGtk.Spec.Security.HitTesting`

```text
LeanGtk.Spec.hit_geometry
LeanGtk.Spec.hit_topmost
```

### `LeanGtk.Spec.Security.PortalDispatch`

```text
LeanGtk.Spec.portal_emit
LeanGtk.Spec.portal_first_byte
```

### `LeanGtk.Spec.Security.Portals`

```text
LeanGtk.Spec.portal_creation
LeanGtk.Spec.portal_source
```

### `LeanGtk.Spec.Security.SecretFields`

```text
LeanGtk.Spec.secret_copy
LeanGtk.Spec.secret_fields
LeanGtk.Spec.secret_values
```

### `LeanGtk.Spec.Security.SecureActions`

```text
LeanGtk.Spec.SecureAt
LeanGtk.Spec.secure_press
LeanGtk.Spec.secure_replacement
```

### `LeanGtk.Spec.Security.Xdnd`

```text
LeanGtk.Spec.xdnd_completed
LeanGtk.Spec.xdnd_files
LeanGtk.Spec.xdnd_stale
```

### `LeanGtk.Spec.Stability.DBusClient`

```text
LeanGtk.Spec.dbus_client_replies
```

### `LeanGtk.Spec.Stability.DBusCodec`

```text
LeanGtk.Spec.dbus_message_progress
LeanGtk.Spec.dbus_message_roundtrip
```

### `LeanGtk.Spec.Stability.DBusFrame`

```text
LeanGtk.Spec.dbus_frame_progress
LeanGtk.Spec.dbus_frame_roundtrip
```

### `LeanGtk.Spec.Stability.DBusSignature`

```text
LeanGtk.Spec.dbus_signature_canonical
LeanGtk.Spec.dbus_signature_encode
LeanGtk.Spec.dbus_signature_read
```

### `LeanGtk.Spec.Stability.DBusValue`

```text
LeanGtk.Spec.dbus_value_progress
LeanGtk.Spec.dbus_value_roundtrip
```

### `LeanGtk.Spec.Stability.EventStreams`

```text
LeanGtk.Spec.event_alternation
LeanGtk.Spec.event_reset
LeanGtk.Spec.event_validation
```

### `LeanGtk.Spec.Stability.FontCmap`

```text
LeanGtk.Spec.font_cmap_bounds
LeanGtk.Spec.font_cmap_glyphs
LeanGtk.Spec.font_cmap_indirect
```

### `LeanGtk.Spec.Stability.FontDirectory`

```text
LeanGtk.Spec.font_directory_bounds
LeanGtk.Spec.font_read_bounds
LeanGtk.Spec.font_table_bounds
```

### `LeanGtk.Spec.Stability.FontKerning`

```text
LeanGtk.Spec.font_kerning_glyphs
LeanGtk.Spec.font_kerning_offsets
LeanGtk.Spec.font_kerning_tables
```

### `LeanGtk.Spec.Stability.FontMetrics`

```text
LeanGtk.Spec.font_bearing_bounds
LeanGtk.Spec.font_metric_count
LeanGtk.Spec.font_name_bounds
```

### `LeanGtk.Spec.Stability.FontOutlines`

```text
LeanGtk.Spec.outline_bounds
LeanGtk.Spec.outline_visit
```

### `LeanGtk.Spec.Stability.FontTables`

```text
LeanGtk.Spec.font_post_read_bounds
LeanGtk.Spec.font_tables_bounds
LeanGtk.Spec.font_tables_glyphs
```

### `LeanGtk.Spec.Stability.GlyphRecords`

```text
LeanGtk.Spec.glyph_loca_read
LeanGtk.Spec.glyph_record_valid
LeanGtk.Spec.glyph_slice_bounds
```

### `LeanGtk.Spec.Stability.Inflate`

```text
LeanGtk.Spec.inflate_output_bounded
LeanGtk.Spec.inflate_stored_round_trip
LeanGtk.Spec.inflate_work_bounded
```

### `LeanGtk.Spec.Stability.MacEvent`

```text
LeanGtk.Spec.mac_event_progress
```

### `LeanGtk.Spec.Stability.Png`

```text
LeanGtk.Spec.png_default_of_zlib
LeanGtk.Spec.png_framing_round_trip
LeanGtk.Spec.png_stored_round_trip
```

### `LeanGtk.Spec.Stability.Queues`

```text
LeanGtk.Spec.event_queue
LeanGtk.Spec.message_drain
LeanGtk.Spec.message_queue
```

### `LeanGtk.Spec.Stability.RenderWork`

```text
LeanGtk.Spec.render_work_bound
```

### `LeanGtk.Spec.Stability.Stroke`

```text
LeanGtk.Spec.stroke_size_bound
LeanGtk.Spec.stroke_work_bound
```

### `LeanGtk.Spec.Stability.TileCache`

```text
LeanGtk.Spec.tile_cache_bounds
LeanGtk.Spec.tile_cache_stale
```

### `LeanGtk.Spec.Stability.Utf8`

```text
LeanGtk.Spec.utf8_bounds
LeanGtk.Spec.utf8_preservation
LeanGtk.Spec.utf8_replacement
```

### `LeanGtk.Spec.Stability.WaylandCodec`

```text
LeanGtk.Spec.wayland_codec_progress
LeanGtk.Spec.wayland_codec_roundtrip
```

### `LeanGtk.Spec.Stability.WaylandFrame`

```text
LeanGtk.Spec.wayland_frame_progress
LeanGtk.Spec.wayland_frame_roundtrip
```

### `LeanGtk.Spec.Stability.WaylandRegistry`

```text
LeanGtk.Spec.wayland_registry_bind
LeanGtk.Spec.wayland_registry_ids
LeanGtk.Spec.wayland_registry_retirement
```

### `LeanGtk.Spec.Stability.X11Decode`

```text
LeanGtk.Spec.x11_error
LeanGtk.Spec.x11_inspect
LeanGtk.Spec.x11_reply
LeanGtk.Spec.x11_response_exact
```

### `LeanGtk.Spec.Stability.X11EventDecode`

```text
LeanGtk.Spec.x11_event
LeanGtk.Spec.x11_event_exact
LeanGtk.Spec.x11_event_generic
```

### `LeanGtk.Spec.Stability.X11Events`

```text
LeanGtk.Spec.x11_events
LeanGtk.Spec.x11_events_reject
```

### `LeanGtk.Spec.Stability.X11Setup`

```text
LeanGtk.Spec.x11_setup_decode
LeanGtk.Spec.x11_setup_frame
LeanGtk.Spec.x11_setup_request
```

### `LeanGtk.Spec.Stability.X11Wire`

```text
LeanGtk.Spec.WireRecords
LeanGtk.Spec.WireRecords.done
LeanGtk.Spec.WireRecords.step
LeanGtk.Spec.WireStep
LeanGtk.Spec.x11_authority
LeanGtk.Spec.x11_authority_stream
LeanGtk.Spec.x11_cards
LeanGtk.Spec.x11_padding
LeanGtk.Spec.x11_str
```

### `LeanGtk.Style.Contrast`

```text
LeanGtk.WCAG.Exact
LeanGtk.WCAG.Meets
LeanGtk.WCAG.all_pairs
LeanGtk.WCAG.audit
LeanGtk.WCAG.certified
LeanGtk.WCAG.certified_all
LeanGtk.WCAG.channel_bounds
LeanGtk.WCAG.denominator
LeanGtk.WCAG.hi
LeanGtk.WCAG.high
LeanGtk.WCAG.linear
LeanGtk.WCAG.lo
LeanGtk.WCAG.low
LeanGtk.WCAG.luminance
LeanGtk.WCAG.numerator
LeanGtk.WCAG.offset
LeanGtk.WCAG.passes
LeanGtk.WCAG.sound
LeanGtk.WCAG.table
LeanGtk.WCAG.table_size
LeanGtk.WCAG.twice
LeanGtk.WCAG.twice_eq
LeanGtk.WCAG.weighted
LeanGtk.WCAG.weighted_bounds
```

### `LeanGtk.Style.Symbols`

```text
LeanGtk.Symbol
LeanGtk.Symbol.all
LeanGtk.Symbol.arrowDown
LeanGtk.Symbol.arrowLeft
LeanGtk.Symbol.arrowRight
LeanGtk.Symbol.arrowUp
LeanGtk.Symbol.bell
LeanGtk.Symbol.calendar
LeanGtk.Symbol.check
LeanGtk.Symbol.chevronDown
LeanGtk.Symbol.chevronLeft
LeanGtk.Symbol.chevronRight
LeanGtk.Symbol.chevronUp
LeanGtk.Symbol.chevronsUpDown
LeanGtk.Symbol.circle
LeanGtk.Symbol.circleCheck
LeanGtk.Symbol.circleMinus
LeanGtk.Symbol.circlePlus
LeanGtk.Symbol.circleQuestionMark
LeanGtk.Symbol.circleX
LeanGtk.Symbol.clipboard
LeanGtk.Symbol.clock
LeanGtk.Symbol.copy
LeanGtk.Symbol.download
LeanGtk.Symbol.ellipsis
LeanGtk.Symbol.ellipsisVertical
LeanGtk.Symbol.exclamationmarkTriangle
LeanGtk.Symbol.externalLink
LeanGtk.Symbol.eye
LeanGtk.Symbol.eyeOff
LeanGtk.Symbol.file
LeanGtk.Symbol.folder
LeanGtk.Symbol.folderOpen
LeanGtk.Symbol.funnel
LeanGtk.Symbol.heart
LeanGtk.Symbol.house
LeanGtk.Symbol.image
LeanGtk.Symbol.info
LeanGtk.Symbol.layoutGrid
LeanGtk.Symbol.link
LeanGtk.Symbol.list
LeanGtk.Symbol.loaderCircle
LeanGtk.Symbol.lock
LeanGtk.Symbol.lockOpen
LeanGtk.Symbol.mail
LeanGtk.Symbol.maximize
LeanGtk.Symbol.menu
LeanGtk.Symbol.minimize
LeanGtk.Symbol.minus
LeanGtk.Symbol.moon
LeanGtk.Symbol.panelLeft
LeanGtk.Symbol.path
LeanGtk.Symbol.pause
LeanGtk.Symbol.pencil
LeanGtk.Symbol.play
LeanGtk.Symbol.plus
LeanGtk.Symbol.redo2
LeanGtk.Symbol.refreshCw
LeanGtk.Symbol.rotateCcw
LeanGtk.Symbol.save
LeanGtk.Symbol.scissors
LeanGtk.Symbol.search
LeanGtk.Symbol.settings
LeanGtk.Symbol.skipBack
LeanGtk.Symbol.skipForward
LeanGtk.Symbol.square
LeanGtk.Symbol.squareStop
LeanGtk.Symbol.star
LeanGtk.Symbol.sun
LeanGtk.Symbol.trash
LeanGtk.Symbol.undo2
LeanGtk.Symbol.upload
LeanGtk.Symbol.user
LeanGtk.Symbol.volume2
LeanGtk.Symbol.volumeX
LeanGtk.Symbol.x
LeanGtk.Symbol.zoomIn
LeanGtk.Symbol.zoomOut
LeanGtk.instDecidableEqSymbol
LeanGtk.instInhabitedSymbol
LeanGtk.instReprSymbol
LeanGtk.instReprSymbol.repr
```

### `LeanGtk.Style.Theme`

```text
LeanGtk.ButtonColors
LeanGtk.ButtonColors.background
LeanGtk.ButtonColors.border
LeanGtk.ButtonColors.foreground
LeanGtk.ButtonColors.mk
LeanGtk.ContrastUse.minimum
LeanGtk.Theme
LeanGtk.Theme.all
LeanGtk.Theme.button
LeanGtk.Theme.color
LeanGtk.Theme.dark
LeanGtk.Theme.declaredPairs
LeanGtk.Theme.highContrast
LeanGtk.Theme.highContrastDark
LeanGtk.Theme.light
LeanGtk.Theme.opaque_color
LeanGtk.Theme.resolve
LeanGtk.Theme.select
LeanGtk.Theme.tintSlot
LeanGtk.instDecidableEqButtonColors
LeanGtk.instDecidableEqButtonColors.decEq
LeanGtk.instDecidableEqTheme
LeanGtk.instInhabitedTheme
LeanGtk.instReprButtonColors
LeanGtk.instReprButtonColors.repr
LeanGtk.instReprTheme
LeanGtk.instReprTheme.repr
```

### `LeanGtk.Style.Tokens`

```text
LeanGtk.ButtonStyle
LeanGtk.ButtonStyle.destructive
LeanGtk.ButtonStyle.plain
LeanGtk.ButtonStyle.prominent
LeanGtk.ButtonStyle.standard
LeanGtk.ColorPair
LeanGtk.ColorPair.background
LeanGtk.ColorPair.foreground
LeanGtk.ColorPair.mk
LeanGtk.ColorPair.usage
LeanGtk.ColorToken
LeanGtk.ColorToken.accent
LeanGtk.ColorToken.boundary
LeanGtk.ColorToken.canvas
LeanGtk.ColorToken.control
LeanGtk.ColorToken.destructive
LeanGtk.ColorToken.field
LeanGtk.ColorToken.focusRing
LeanGtk.ColorToken.onAccent
LeanGtk.ColorToken.positive
LeanGtk.ColorToken.primary
LeanGtk.ColorToken.secondary
LeanGtk.ColorToken.surface
LeanGtk.ColorValue
LeanGtk.ColorValue.accent
LeanGtk.ColorValue.boundary
LeanGtk.ColorValue.canvas
LeanGtk.ColorValue.control
LeanGtk.ColorValue.destructive
LeanGtk.ColorValue.field
LeanGtk.ColorValue.fixed
LeanGtk.ColorValue.focusRing
LeanGtk.ColorValue.ofRgb
LeanGtk.ColorValue.onAccent
LeanGtk.ColorValue.positive
LeanGtk.ColorValue.primary
LeanGtk.ColorValue.secondary
LeanGtk.ColorValue.surface
LeanGtk.ColorValue.token
LeanGtk.ColorValue.transparent
LeanGtk.ContrastUse
LeanGtk.ContrastUse.boundary
LeanGtk.ContrastUse.largeText
LeanGtk.ContrastUse.text
LeanGtk.instCoeColorTokenColorValue
LeanGtk.instCoeRgbaColorValue
LeanGtk.instDecidableEqButtonStyle
LeanGtk.instDecidableEqColorPair
LeanGtk.instDecidableEqColorPair.decEq
LeanGtk.instDecidableEqColorToken
LeanGtk.instDecidableEqColorValue
LeanGtk.instDecidableEqColorValue.decEq
LeanGtk.instDecidableEqContrastUse
LeanGtk.instInhabitedButtonStyle
LeanGtk.instInhabitedColorToken
LeanGtk.instInhabitedContrastUse
LeanGtk.instReprButtonStyle
LeanGtk.instReprButtonStyle.repr
LeanGtk.instReprColorPair
LeanGtk.instReprColorPair.repr
LeanGtk.instReprColorToken
LeanGtk.instReprColorToken.repr
LeanGtk.instReprColorValue
LeanGtk.instReprColorValue.repr
LeanGtk.instReprContrastUse
LeanGtk.instReprContrastUse.repr
```

### `LeanGtk.Style.Typography`

```text
LeanGtk.TypeStyle
LeanGtk.TypeStyle.body
LeanGtk.TypeStyle.caption
LeanGtk.TypeStyle.headline
LeanGtk.TypeStyle.monospaced
LeanGtk.TypeStyle.title
LeanGtk.Typography.base
LeanGtk.Typography.factor
LeanGtk.Typography.scaled
LeanGtk.Typography.scaled_pos
LeanGtk.Typography.size
LeanGtk.Typography.size_nonpos
LeanGtk.Typography.size_one
LeanGtk.instDecidableEqTypeStyle
LeanGtk.instInhabitedTypeStyle
LeanGtk.instReprTypeStyle
LeanGtk.instReprTypeStyle.repr
```

### `LeanGtk.Test.Harness`

```text
LeanGtk.Element
LeanGtk.Element.enabled
LeanGtk.Element.frame
LeanGtk.Element.id
LeanGtk.Element.mk
LeanGtk.Element.name
LeanGtk.Element.text
LeanGtk.Query
LeanGtk.Query.button
LeanGtk.Query.id
LeanGtk.Query.role
LeanGtk.Query.text
LeanGtk.Query.textField
LeanGtk.UITest
LeanGtk.UITest.App
LeanGtk.UITest.App.advance
LeanGtk.UITest.App.event
LeanGtk.UITest.App.expect
LeanGtk.UITest.App.expectSnapshot
LeanGtk.UITest.App.find
LeanGtk.UITest.App.key
LeanGtk.UITest.App.scroll
LeanGtk.UITest.App.snapshot
LeanGtk.UITest.App.tap
LeanGtk.UITest.App.type
LeanGtk.UITest.Config
LeanGtk.UITest.Config.background
LeanGtk.UITest.Config.fonts
LeanGtk.UITest.Config.goldens
LeanGtk.UITest.Config.height
LeanGtk.UITest.Config.mk
LeanGtk.UITest.Config.record
LeanGtk.UITest.Config.width
LeanGtk.UITest.Context
LeanGtk.UITest.Context.config
LeanGtk.UITest.Context.mk
LeanGtk.UITest.Context.session
LeanGtk.UITest.Context.snapshots
LeanGtk.UITest.Report
LeanGtk.UITest.Report.mk
LeanGtk.UITest.Report.replay
LeanGtk.UITest.Report.samples
LeanGtk.UITest.Report.snapshots
LeanGtk.UITest.Session
LeanGtk.UITest.Session.running
LeanGtk.UITest.eval
LeanGtk.UITest.launchWith
LeanGtk.UITest.mk
LeanGtk.UITest.run
LeanGtk.instMonadUITest
LeanGtk.instReprQuery
LeanGtk.instReprQuery.repr
LeanGtk.launch
LeanGtk.launchLocal
```

### `LeanGtk.Test.Trace`

```text
LeanGtk.Headless.Sample
LeanGtk.Headless.Sample.blocked
LeanGtk.Headless.Sample.cancelled
LeanGtk.Headless.Sample.clock
LeanGtk.Headless.Sample.display
LeanGtk.Headless.Sample.effects
LeanGtk.Headless.Sample.errors
LeanGtk.Headless.Sample.events
LeanGtk.Headless.Sample.exit
LeanGtk.Headless.Sample.focus
LeanGtk.Headless.Sample.frame
LeanGtk.Headless.Sample.mk
LeanGtk.Headless.Sample.pixels
LeanGtk.Headless.Sample.processed
LeanGtk.Headless.Sample.published
LeanGtk.Headless.Sample.retries
LeanGtk.Headless.Sample.tasks
LeanGtk.Headless.Sample.title
LeanGtk.Headless.Sample.uploads
LeanGtk.Headless.Sample.wakeAt
LeanGtk.Headless.Step.sample
LeanGtk.Headless.Trace
LeanGtk.Headless.Trace.initial
LeanGtk.Headless.Trace.inputs
LeanGtk.Headless.Trace.mk
LeanGtk.Headless.Trace.push
LeanGtk.Headless.Trace.replay
LeanGtk.Headless.Trace.samples
LeanGtk.Headless.instBEqSample
LeanGtk.Headless.instBEqSample.beq
LeanGtk.Headless.record
```

### `LeanGtk.Text.Attributed`

```text
LeanGtk.Attributed
LeanGtk.Attributed.Family
LeanGtk.Attributed.Family.monospaced
LeanGtk.Attributed.Family.sans
LeanGtk.Attributed.Family.serif
LeanGtk.Attributed.Font
LeanGtk.Attributed.Font.family
LeanGtk.Attributed.Font.italic
LeanGtk.Attributed.Font.mk
LeanGtk.Attributed.Font.weight
LeanGtk.Attributed.Fragment
LeanGtk.Attributed.Fragment.box
LeanGtk.Attributed.Fragment.line
LeanGtk.Attributed.Fragment.mk
LeanGtk.Attributed.Fragment.range
LeanGtk.Attributed.Layout
LeanGtk.Attributed.Layout.fragments
LeanGtk.Attributed.Layout.linkAt
LeanGtk.Attributed.Layout.ordered
LeanGtk.Attributed.Layout.paint
LeanGtk.Attributed.Layout.paragraph
LeanGtk.Attributed.Layout.source
LeanGtk.Attributed.Layout.text_eq
LeanGtk.Attributed.Link
LeanGtk.Attributed.Link.allowed
LeanGtk.Attributed.Link.parse
LeanGtk.Attributed.Link.target
LeanGtk.Attributed.Piece
LeanGtk.Attributed.Piece.mk
LeanGtk.Attributed.Piece.style
LeanGtk.Attributed.Piece.text
LeanGtk.Attributed.Span
LeanGtk.Attributed.Span.mk
LeanGtk.Attributed.Span.start
LeanGtk.Attributed.Span.stop
LeanGtk.Attributed.Span.style
LeanGtk.Attributed.Style
LeanGtk.Attributed.Style.color
LeanGtk.Attributed.Style.font
LeanGtk.Attributed.Style.link
LeanGtk.Attributed.Style.mk
LeanGtk.Attributed.Style.strike
LeanGtk.Attributed.Style.underline
LeanGtk.Attributed.Weight
LeanGtk.Attributed.Weight.bold
LeanGtk.Attributed.Weight.medium
LeanGtk.Attributed.Weight.regular
LeanGtk.Attributed.Weight.semibold
LeanGtk.Attributed.allowedTarget
LeanGtk.Attributed.bounded
LeanGtk.Attributed.bytes
LeanGtk.Attributed.clusters
LeanGtk.Attributed.count
LeanGtk.Attributed.instDecidableEqFamily
LeanGtk.Attributed.instDecidableEqFont
LeanGtk.Attributed.instDecidableEqFont.decEq
LeanGtk.Attributed.instDecidableEqLink
LeanGtk.Attributed.instDecidableEqLink.decEq
LeanGtk.Attributed.instDecidableEqPiece
LeanGtk.Attributed.instDecidableEqPiece.decEq
LeanGtk.Attributed.instDecidableEqSpan
LeanGtk.Attributed.instDecidableEqSpan.decEq
LeanGtk.Attributed.instDecidableEqStyle
LeanGtk.Attributed.instDecidableEqStyle.decEq
LeanGtk.Attributed.instDecidableEqWeight
LeanGtk.Attributed.instReprFamily
LeanGtk.Attributed.instReprFamily.repr
LeanGtk.Attributed.instReprFont
LeanGtk.Attributed.instReprFont.repr
LeanGtk.Attributed.instReprLink
LeanGtk.Attributed.instReprLink.repr
LeanGtk.Attributed.instReprPiece
LeanGtk.Attributed.instReprPiece.repr
LeanGtk.Attributed.instReprSpan
LeanGtk.Attributed.instReprSpan.repr
LeanGtk.Attributed.instReprStyle
LeanGtk.Attributed.instReprStyle.repr
LeanGtk.Attributed.instReprWeight
LeanGtk.Attributed.instReprWeight.repr
LeanGtk.Attributed.layout
LeanGtk.Attributed.ofPieces
LeanGtk.Attributed.ofSpans
LeanGtk.Attributed.partition
LeanGtk.Attributed.spans
LeanGtk.Attributed.styleAt
LeanGtk.Attributed.text
```

### `LeanGtk.Text.BidiLayout`

```text
LeanGtk.BidiLayout
LeanGtk.BidiLayout.Cell
LeanGtk.BidiLayout.Cell.hard
LeanGtk.BidiLayout.Cell.index
LeanGtk.BidiLayout.Cell.left
LeanGtk.BidiLayout.Cell.mk
LeanGtk.BidiLayout.Cell.right
LeanGtk.BidiLayout.Cell.rtl
LeanGtk.BidiLayout.Row
LeanGtk.BidiLayout.Row.cells
LeanGtk.BidiLayout.Row.level
LeanGtk.BidiLayout.Row.levels
LeanGtk.BidiLayout.Row.mk
LeanGtk.BidiLayout.Row.order
LeanGtk.BidiLayout.Row.order_perm
LeanGtk.BidiLayout.Row.rtl
LeanGtk.BidiLayout.Row.source
LeanGtk.BidiLayout.Row.stops
LeanGtk.BidiLayout.Row.visual
LeanGtk.BidiLayout.Row.visual_perm
LeanGtk.BidiLayout.Stop
LeanGtk.BidiLayout.Stop.affinity
LeanGtk.BidiLayout.Stop.index
LeanGtk.BidiLayout.Stop.mk
LeanGtk.BidiLayout.Stop.point
LeanGtk.BidiLayout.buffer
LeanGtk.BidiLayout.caret
LeanGtk.BidiLayout.current
LeanGtk.BidiLayout.hit
LeanGtk.BidiLayout.instDecidableEqCell
LeanGtk.BidiLayout.instDecidableEqCell.decEq
LeanGtk.BidiLayout.instDecidableEqStop
LeanGtk.BidiLayout.instDecidableEqStop.decEq
LeanGtk.BidiLayout.instReprCell
LeanGtk.BidiLayout.instReprCell.repr
LeanGtk.BidiLayout.instReprStop
LeanGtk.BidiLayout.instReprStop.repr
LeanGtk.BidiLayout.make
LeanGtk.BidiLayout.mk
LeanGtk.BidiLayout.move
LeanGtk.BidiLayout.move_valid
LeanGtk.BidiLayout.ofEditor
LeanGtk.BidiLayout.paint
LeanGtk.BidiLayout.paragraphs
LeanGtk.BidiLayout.place
LeanGtk.BidiLayout.resize
LeanGtk.BidiLayout.row
LeanGtk.BidiLayout.rows
LeanGtk.BidiLayout.scroll
LeanGtk.BidiLayout.slot
LeanGtk.BidiLayout.source
LeanGtk.BidiLayout.spans
LeanGtk.BidiLayout.viewport
```

### `LeanGtk.Text.BidiPaint`

```text
LeanGtk.BidiLayout.MirrorGlyph
LeanGtk.BidiLayout.MirrorGlyph.gid
LeanGtk.BidiLayout.MirrorGlyph.mk
LeanGtk.BidiLayout.MirrorGlyph.placement
LeanGtk.BidiLayout.MirrorGlyph.reflect
LeanGtk.BidiLayout.MirrorGlyph.source
LeanGtk.BidiLayout.Row.mirrorPlan
LeanGtk.BidiLayout.Row.mirrorPlan_source
LeanGtk.BidiLayout.Row.placeMirrored
LeanGtk.BidiLayout.Row.placeMirrored_end
LeanGtk.BidiLayout.mirrorGlyph
LeanGtk.BidiLayout.mirrorGlyph_source
LeanGtk.BidiLayout.paintMirrored
```

### `LeanGtk.Text.Break`

```text
LeanGtk.LineBreak.Cluster
LeanGtk.LineBreak.Cluster.advance
LeanGtk.LineBreak.Cluster.mk
LeanGtk.LineBreak.Cluster.text
LeanGtk.LineBreak.Fits
LeanGtk.LineBreak.Joined
LeanGtk.LineBreak.Joined.single
LeanGtk.LineBreak.Joined.snoc
LeanGtk.LineBreak.Line
LeanGtk.LineBreak.Marked
LeanGtk.LineBreak.Marked.before
LeanGtk.LineBreak.Marked.item
LeanGtk.LineBreak.Marked.mk
LeanGtk.LineBreak.Maximal
LeanGtk.LineBreak.Packed
LeanGtk.LineBreak.Packed.cons
LeanGtk.LineBreak.Packed.flatten
LeanGtk.LineBreak.Packed.nil
LeanGtk.LineBreak.Runs
LeanGtk.LineBreak.Runs.cons
LeanGtk.LineBreak.Runs.nil
LeanGtk.LineBreak.Segment
LeanGtk.LineBreak.Segmented
LeanGtk.LineBreak.SegmentedBy
LeanGtk.LineBreak.breakLines
LeanGtk.LineBreak.fits
LeanGtk.LineBreak.greedy
LeanGtk.LineBreak.instBEqCluster
LeanGtk.LineBreak.instBEqCluster.beq
LeanGtk.LineBreak.instInhabitedCluster
LeanGtk.LineBreak.instReprCluster
LeanGtk.LineBreak.instReprCluster.repr
LeanGtk.LineBreak.lineWidth
LeanGtk.LineBreak.lineWidth_clusters
LeanGtk.LineBreak.longest
LeanGtk.LineBreak.mandatory
LeanGtk.LineBreak.marked
LeanGtk.LineBreak.marked_items
LeanGtk.LineBreak.measureText
LeanGtk.LineBreak.measureText_join
LeanGtk.LineBreak.opportunity
LeanGtk.LineBreak.pack
LeanGtk.LineBreak.pack_spec
LeanGtk.LineBreak.partition
LeanGtk.LineBreak.permitted
LeanGtk.LineBreak.runs_spec
LeanGtk.LineBreak.segmentWidth
LeanGtk.LineBreak.segments
LeanGtk.LineBreak.segmentsBy
LeanGtk.LineBreak.segmentsBy_flatten
LeanGtk.LineBreak.segmentsBy_nil
LeanGtk.LineBreak.segmentsBy_spec
LeanGtk.LineBreak.segments_spec
LeanGtk.LineBreak.text_partition
LeanGtk.LineBreak.width
LeanGtk.LineBreak.width_append
```

### `LeanGtk.Text.Buffer`

```text
LeanGtk.TextBuffer
LeanGtk.TextBuffer.Valid
LeanGtk.TextBuffer.anchor
LeanGtk.TextBuffer.anchor_le
LeanGtk.TextBuffer.bytes_le
LeanGtk.TextBuffer.caret
LeanGtk.TextBuffer.caret_le
LeanGtk.TextBuffer.clusters
LeanGtk.TextBuffer.empty
LeanGtk.TextBuffer.length
LeanGtk.TextBuffer.mk
LeanGtk.TextBuffer.ofString
LeanGtk.TextBuffer.segmented
LeanGtk.TextBuffer.select
LeanGtk.TextBuffer.selected
LeanGtk.TextBuffer.slice
LeanGtk.TextBuffer.start
LeanGtk.TextBuffer.stop
LeanGtk.TextBuffer.text
LeanGtk.TextBuffer.valid
```

### `LeanGtk.Text.Caret`

```text
LeanGtk.Affinity
LeanGtk.Affinity.downstream
LeanGtk.Affinity.upstream
LeanGtk.Caret
LeanGtk.Caret.affinity
LeanGtk.Caret.mk
LeanGtk.Caret.occurrence
LeanGtk.Caret.point
LeanGtk.Paragraph.caretAt
LeanGtk.Paragraph.caretPoints
LeanGtk.Paragraph.caretPoints_length
LeanGtk.Paragraph.caret_iff
LeanGtk.Paragraph.caret_roundtrip
LeanGtk.Paragraph.indexOfCaret
LeanGtk.Paragraph.nearestCaret
LeanGtk.instDecidableEqAffinity
LeanGtk.instDecidableEqCaret
LeanGtk.instDecidableEqCaret.decEq
LeanGtk.instInhabitedAffinity
LeanGtk.instInhabitedCaret
LeanGtk.instReprAffinity
LeanGtk.instReprAffinity.repr
LeanGtk.instReprCaret
LeanGtk.instReprCaret.repr
```

### `LeanGtk.Text.Edit`

```text
LeanGtk.Edit
LeanGtk.Edit.deleteBackward
LeanGtk.Edit.deleteForward
LeanGtk.Edit.insert
LeanGtk.Edit.move
LeanGtk.Edit.select
LeanGtk.Edit.selectAll
LeanGtk.EditDirection
LeanGtk.EditDirection.backward
LeanGtk.EditDirection.forward
LeanGtk.MoveUnit
LeanGtk.MoveUnit.cluster
LeanGtk.MoveUnit.line
LeanGtk.MoveUnit.word
LeanGtk.TextBuffer.apply
LeanGtk.TextBuffer.apply_valid
LeanGtk.TextBuffer.insert_text
LeanGtk.instDecidableEqEdit
LeanGtk.instDecidableEqEdit.decEq
LeanGtk.instDecidableEqEditDirection
LeanGtk.instDecidableEqMoveUnit
LeanGtk.instReprEdit
LeanGtk.instReprEdit.repr
LeanGtk.instReprEditDirection
LeanGtk.instReprEditDirection.repr
LeanGtk.instReprMoveUnit
LeanGtk.instReprMoveUnit.repr
```

### `LeanGtk.Text.EditCommands`

```text
LeanGtk.EditCommands.Change
LeanGtk.EditCommands.Change.backspace
LeanGtk.EditCommands.Change.cut
LeanGtk.EditCommands.Change.deleteForward
LeanGtk.EditCommands.Change.deleteWord
LeanGtk.EditCommands.Change.insert
LeanGtk.EditCommands.Change.newline
LeanGtk.EditCommands.Change.replace
LeanGtk.EditCommands.Change.run
LeanGtk.EditCommands.Change.tab
LeanGtk.EditCommands.Change.typeText
LeanGtk.EditCommands.Command
LeanGtk.EditCommands.Command.coalesce
LeanGtk.EditCommands.Command.edit
LeanGtk.EditCommands.Command.move
LeanGtk.EditCommands.Command.redo
LeanGtk.EditCommands.Command.select
LeanGtk.EditCommands.Command.stop
LeanGtk.EditCommands.Command.transaction
LeanGtk.EditCommands.Command.undo
LeanGtk.EditCommands.Family
LeanGtk.EditCommands.Family.backward
LeanGtk.EditCommands.Family.forward
LeanGtk.EditCommands.Family.typing
LeanGtk.EditCommands.Group
LeanGtk.EditCommands.Group.family
LeanGtk.EditCommands.Group.mk
LeanGtk.EditCommands.Group.time
LeanGtk.EditCommands.History
LeanGtk.EditCommands.History.bounded
LeanGtk.EditCommands.History.current
LeanGtk.EditCommands.History.evictions
LeanGtk.EditCommands.History.future
LeanGtk.EditCommands.History.mk
LeanGtk.EditCommands.History.past
LeanGtk.EditCommands.History.push
LeanGtk.EditCommands.History.redo
LeanGtk.EditCommands.History.redo_undo
LeanGtk.EditCommands.History.undo
LeanGtk.EditCommands.History.undo_push
LeanGtk.EditCommands.History.undo_redo
LeanGtk.EditCommands.Snapshot
LeanGtk.EditCommands.Snapshot.affinity
LeanGtk.EditCommands.Snapshot.buffer
LeanGtk.EditCommands.Snapshot.column
LeanGtk.EditCommands.Snapshot.mk
LeanGtk.EditCommands.State
LeanGtk.EditCommands.State.apply
LeanGtk.EditCommands.State.buffer
LeanGtk.EditCommands.State.changed
LeanGtk.EditCommands.State.coalesce_ok
LeanGtk.EditCommands.State.continues
LeanGtk.EditCommands.State.edit_ok
LeanGtk.EditCommands.State.group
LeanGtk.EditCommands.State.history
LeanGtk.EditCommands.State.joins
LeanGtk.EditCommands.State.mk
LeanGtk.EditCommands.State.position
LeanGtk.EditCommands.State.select
LeanGtk.EditCommands.State.start
LeanGtk.EditCommands.State.transaction_ok
LeanGtk.EditCommands.Transaction
LeanGtk.EditCommands.Transaction.first
LeanGtk.EditCommands.Transaction.mk
LeanGtk.EditCommands.Transaction.rest
LeanGtk.EditCommands.Transaction.run
LeanGtk.EditCommands.instDecidableEqChange
LeanGtk.EditCommands.instDecidableEqChange.decEq
LeanGtk.EditCommands.instDecidableEqFamily
LeanGtk.EditCommands.instDecidableEqGroup
LeanGtk.EditCommands.instDecidableEqGroup.decEq
LeanGtk.EditCommands.instDecidableEqTransaction
LeanGtk.EditCommands.instDecidableEqTransaction.decEq
LeanGtk.EditCommands.instReprChange
LeanGtk.EditCommands.instReprChange.repr
LeanGtk.EditCommands.instReprFamily
LeanGtk.EditCommands.instReprFamily.repr
LeanGtk.EditCommands.instReprGroup
LeanGtk.EditCommands.instReprGroup.repr
LeanGtk.EditCommands.instReprTransaction
LeanGtk.EditCommands.instReprTransaction.repr
```

### `LeanGtk.Text.EditorLayout`

```text
LeanGtk.EditorLayout
LeanGtk.EditorLayout.affinity
LeanGtk.EditorLayout.buffer
LeanGtk.EditorLayout.caret
LeanGtk.EditorLayout.hit
LeanGtk.EditorLayout.make
LeanGtk.EditorLayout.mk
LeanGtk.EditorLayout.move
LeanGtk.EditorLayout.paragraph
LeanGtk.EditorLayout.resize
LeanGtk.EditorLayout.reveal
LeanGtk.EditorLayout.reveal_contains
LeanGtk.EditorLayout.scroll
LeanGtk.EditorLayout.selection
LeanGtk.EditorLayout.spans
LeanGtk.EditorLayout.viewport
```

### `LeanGtk.Text.Font.Cmap`

```text
LeanGtk.Sfnt.Cmap
LeanGtk.Sfnt.Cmap.bytes
LeanGtk.Sfnt.Cmap.count_le
LeanGtk.Sfnt.Cmap.firstOf
LeanGtk.Sfnt.Cmap.firstOf_lt
LeanGtk.Sfnt.Cmap.glyphOfUnicode
LeanGtk.Sfnt.Cmap.glyphOfUnicode_lt
LeanGtk.Sfnt.Cmap.lookupIn
LeanGtk.Sfnt.Cmap.lookupIn_lt
LeanGtk.Sfnt.Cmap.mk
LeanGtk.Sfnt.Cmap.numGlyphs
LeanGtk.Sfnt.Cmap.ranges
LeanGtk.Sfnt.Cmap.records
LeanGtk.Sfnt.CmapRecord
LeanGtk.Sfnt.CmapRecord.base
LeanGtk.Sfnt.CmapRecord.encoding
LeanGtk.Sfnt.CmapRecord.inBounds
LeanGtk.Sfnt.CmapRecord.length
LeanGtk.Sfnt.CmapRecord.mk
LeanGtk.Sfnt.CmapRecord.platform
LeanGtk.Sfnt.CmapRecord.sub
LeanGtk.Sfnt.CmapSub
LeanGtk.Sfnt.CmapSub.f12
LeanGtk.Sfnt.CmapSub.f4
LeanGtk.Sfnt.CmapSub.f6
LeanGtk.Sfnt.CmapSub.minimum
LeanGtk.Sfnt.Directory.cmap
LeanGtk.Sfnt.Directory.cmap_glyphs
LeanGtk.Sfnt.glyphAddress
LeanGtk.Sfnt.glyphAddress_bounds
LeanGtk.Sfnt.group12Find
LeanGtk.Sfnt.instInhabitedCmapSub
LeanGtk.Sfnt.instReprCmapRecord
LeanGtk.Sfnt.instReprCmapRecord.repr
LeanGtk.Sfnt.instReprCmapSub
LeanGtk.Sfnt.instReprCmapSub.repr
LeanGtk.Sfnt.lookup4
LeanGtk.Sfnt.maxCmaps
LeanGtk.Sfnt.parseCmap
LeanGtk.Sfnt.parseCmap_info
LeanGtk.Sfnt.seg4Find
LeanGtk.Sfnt.seg4Find_lt
```

### `LeanGtk.Text.Font.Discovery`

```text
LeanGtk.FontDiscovery.Catalog
LeanGtk.FontDiscovery.Catalog.entries
LeanGtk.FontDiscovery.Catalog.find?
LeanGtk.FontDiscovery.Catalog.forChar
LeanGtk.FontDiscovery.Catalog.forScript
LeanGtk.FontDiscovery.Catalog.order
LeanGtk.FontDiscovery.Catalog.rejected
LeanGtk.FontDiscovery.Entry
LeanGtk.FontDiscovery.Entry.face
LeanGtk.FontDiscovery.Entry.forTag
LeanGtk.FontDiscovery.Entry.id
LeanGtk.FontDiscovery.Entry.mk
LeanGtk.FontDiscovery.Entry.names
LeanGtk.FontDiscovery.Grant
LeanGtk.FontDiscovery.Grant.bytes
LeanGtk.FontDiscovery.Grant.id
LeanGtk.FontDiscovery.Grant.mk
LeanGtk.FontDiscovery.Names
LeanGtk.FontDiscovery.Names.family
LeanGtk.FontDiscovery.Names.fromTable
LeanGtk.FontDiscovery.Names.full
LeanGtk.FontDiscovery.Names.legacyFamily
LeanGtk.FontDiscovery.Names.legacyStyle
LeanGtk.FontDiscovery.Names.matches
LeanGtk.FontDiscovery.Names.mk
LeanGtk.FontDiscovery.Names.postScript
LeanGtk.FontDiscovery.Names.style
LeanGtk.FontDiscovery.Preferences
LeanGtk.FontDiscovery.Preferences.mk
LeanGtk.FontDiscovery.Preferences.prefer
LeanGtk.FontDiscovery.Preferences.rules
LeanGtk.FontDiscovery.Request
LeanGtk.FontDiscovery.Request.mk
LeanGtk.FontDiscovery.Request.name
LeanGtk.FontDiscovery.Request.style
LeanGtk.FontDiscovery.Rule
LeanGtk.FontDiscovery.Rule.mk
LeanGtk.FontDiscovery.Rule.prefer
LeanGtk.FontDiscovery.Rule.script
LeanGtk.FontDiscovery.Rule.tag
LeanGtk.FontDiscovery.defaultTag
LeanGtk.FontDiscovery.instDecidableEqNames
LeanGtk.FontDiscovery.instDecidableEqNames.decEq
LeanGtk.FontDiscovery.instDecidableEqRequest
LeanGtk.FontDiscovery.instDecidableEqRequest.decEq
LeanGtk.FontDiscovery.instReprNames
LeanGtk.FontDiscovery.instReprNames.repr
LeanGtk.FontDiscovery.instReprPreferences
LeanGtk.FontDiscovery.instReprPreferences.repr
LeanGtk.FontDiscovery.instReprRequest
LeanGtk.FontDiscovery.instReprRequest.repr
LeanGtk.FontDiscovery.instReprRule
LeanGtk.FontDiscovery.instReprRule.repr
LeanGtk.FontDiscovery.load
```

### `LeanGtk.Text.Font.Face`

```text
LeanGtk.Face
LeanGtk.Face.advanceOfGlyph
LeanGtk.Face.glyphOfUnicode
LeanGtk.Face.kern
LeanGtk.Face.kerning
LeanGtk.Face.kerning_ok
LeanGtk.Face.line
LeanGtk.Face.mapped
LeanGtk.Face.mk
LeanGtk.Face.numGlyphs
LeanGtk.Face.outline
LeanGtk.Face.outlines
LeanGtk.Face.outlines_ok
LeanGtk.Face.parse
LeanGtk.Face.parsed
LeanGtk.Face.script
LeanGtk.Face.size_le
LeanGtk.Face.tables
LeanGtk.Face.unitsPerEm
LeanGtk.Face.unitsPerEm_pos
```

### `LeanGtk.Text.Font.Fallback`

```text
LeanGtk.Fallback
LeanGtk.Fallback.Match
LeanGtk.Fallback.Match.face
LeanGtk.Fallback.Match.faceIndex
LeanGtk.Fallback.Match.gid
LeanGtk.Fallback.Match.missing
LeanGtk.Fallback.Match.mk
LeanGtk.Fallback.lookup
LeanGtk.Fallback.mk
LeanGtk.Fallback.others
LeanGtk.Fallback.primary
```

### `LeanGtk.Text.Font.Glyf`

```text
LeanGtk.Sfnt.Glyf.Component
LeanGtk.Sfnt.Glyf.Component.a
LeanGtk.Sfnt.Glyf.Component.arg1
LeanGtk.Sfnt.Glyf.Component.arg2
LeanGtk.Sfnt.Glyf.Component.b
LeanGtk.Sfnt.Glyf.Component.c
LeanGtk.Sfnt.Glyf.Component.d
LeanGtk.Sfnt.Glyf.Component.flags
LeanGtk.Sfnt.Glyf.Component.glyph
LeanGtk.Sfnt.Glyf.Component.mk
LeanGtk.Sfnt.Glyf.Contour
LeanGtk.Sfnt.Glyf.Font
LeanGtk.Sfnt.Glyf.Font.count
LeanGtk.Sfnt.Glyf.Font.data
LeanGtk.Sfnt.Glyf.Font.glyph
LeanGtk.Sfnt.Glyf.Font.glyph_valid
LeanGtk.Sfnt.Glyf.Font.mk
LeanGtk.Sfnt.Glyf.Font.size_le
LeanGtk.Sfnt.Glyf.Font.slice
LeanGtk.Sfnt.Glyf.Font.slice_bounds
LeanGtk.Sfnt.Glyf.Font.spans
LeanGtk.Sfnt.Glyf.Glyph
LeanGtk.Sfnt.Glyf.Glyph.Valid
LeanGtk.Sfnt.Glyf.Glyph.mk
LeanGtk.Sfnt.Glyf.Glyph.shape
LeanGtk.Sfnt.Glyf.Glyph.xMax
LeanGtk.Sfnt.Glyf.Glyph.xMin
LeanGtk.Sfnt.Glyf.Glyph.yMax
LeanGtk.Sfnt.Glyf.Glyph.yMin
LeanGtk.Sfnt.Glyf.Point
LeanGtk.Sfnt.Glyf.Point.mk
LeanGtk.Sfnt.Glyf.Point.onCurve
LeanGtk.Sfnt.Glyf.Point.x
LeanGtk.Sfnt.Glyf.Point.y
LeanGtk.Sfnt.Glyf.Shape
LeanGtk.Sfnt.Glyf.Shape.composite
LeanGtk.Sfnt.Glyf.Shape.empty
LeanGtk.Sfnt.Glyf.Shape.simple
LeanGtk.Sfnt.Glyf.Span
LeanGtk.Sfnt.Glyf.Span.mk
LeanGtk.Sfnt.Glyf.Span.start
LeanGtk.Sfnt.Glyf.Span.stop
LeanGtk.Sfnt.Glyf.Span.valid
LeanGtk.Sfnt.Glyf.decodeComponents
LeanGtk.Sfnt.Glyf.decodeCoords
LeanGtk.Sfnt.Glyf.decodeFlags
LeanGtk.Sfnt.Glyf.decodeSimple
LeanGtk.Sfnt.Glyf.endPoints
LeanGtk.Sfnt.Glyf.instBEqComponent
LeanGtk.Sfnt.Glyf.instBEqComponent.beq
LeanGtk.Sfnt.Glyf.instBEqPoint
LeanGtk.Sfnt.Glyf.instBEqPoint.beq
LeanGtk.Sfnt.Glyf.instDecidableEqPoint
LeanGtk.Sfnt.Glyf.instDecidableEqPoint.decEq
LeanGtk.Sfnt.Glyf.instInhabitedComponent
LeanGtk.Sfnt.Glyf.instInhabitedGlyph
LeanGtk.Sfnt.Glyf.instInhabitedPoint
LeanGtk.Sfnt.Glyf.instInhabitedShape
LeanGtk.Sfnt.Glyf.instReprComponent
LeanGtk.Sfnt.Glyf.instReprComponent.repr
LeanGtk.Sfnt.Glyf.instReprGlyph
LeanGtk.Sfnt.Glyf.instReprGlyph.repr
LeanGtk.Sfnt.Glyf.instReprPoint
LeanGtk.Sfnt.Glyf.instReprPoint.repr
LeanGtk.Sfnt.Glyf.instReprShape
LeanGtk.Sfnt.Glyf.instReprShape.repr
LeanGtk.Sfnt.Glyf.locaAt
LeanGtk.Sfnt.Glyf.locaAt_bounds
LeanGtk.Sfnt.Glyf.numPoints
LeanGtk.Sfnt.Glyf.readGlyphs
LeanGtk.Sfnt.Glyf.splitContours
LeanGtk.Sfnt.Glyf.validateGlyph
LeanGtk.Sfnt.Tables.glyf
```

### `LeanGtk.Text.Font.Gpos`

```text
LeanGtk.Sfnt.Adjustment
LeanGtk.Sfnt.Adjustment.mk
LeanGtk.Sfnt.Adjustment.xAdvance
LeanGtk.Sfnt.Adjustment.xPlacement
LeanGtk.Sfnt.Adjustment.yAdvance
LeanGtk.Sfnt.Adjustment.yPlacement
LeanGtk.Sfnt.Gpos
LeanGtk.Sfnt.Gpos.bytes
LeanGtk.Sfnt.Gpos.lookups
LeanGtk.Sfnt.Gpos.matrixIndex
LeanGtk.Sfnt.Gpos.matrixIndex_lt
LeanGtk.Sfnt.Gpos.mk
LeanGtk.Sfnt.Gpos.pair
LeanGtk.Sfnt.Gpos.pairAt
LeanGtk.Sfnt.Gpos.pairAt_bounds
LeanGtk.Sfnt.Gpos.parse
LeanGtk.Sfnt.Gpos.target
LeanGtk.Sfnt.Gpos.target_bounds
LeanGtk.Sfnt.Gpos.work
LeanGtk.Sfnt.Kerning
LeanGtk.Sfnt.Kerning.absent
LeanGtk.Sfnt.Kerning.gpos
LeanGtk.Sfnt.Kerning.kern
LeanGtk.Sfnt.Kerning.legacy
LeanGtk.Sfnt.Kerning.pair
LeanGtk.Sfnt.Kerning.pair_bounds
LeanGtk.Sfnt.PairAdjustment
LeanGtk.Sfnt.PairAdjustment.first
LeanGtk.Sfnt.PairAdjustment.mk
LeanGtk.Sfnt.PairAdjustment.second
LeanGtk.Sfnt.PairLookup
LeanGtk.Sfnt.PairLookup.base
LeanGtk.Sfnt.PairLookup.extension
LeanGtk.Sfnt.PairLookup.mk
LeanGtk.Sfnt.PairLookup.offsets
LeanGtk.Sfnt.PairLookup.stride
LeanGtk.Sfnt.Tables.kerning
LeanGtk.Sfnt.instAddAdjustment
LeanGtk.Sfnt.instAddPairAdjustment
LeanGtk.Sfnt.instBEqAdjustment
LeanGtk.Sfnt.instBEqAdjustment.beq
LeanGtk.Sfnt.instBEqPairAdjustment
LeanGtk.Sfnt.instBEqPairAdjustment.beq
LeanGtk.Sfnt.instReprAdjustment
LeanGtk.Sfnt.instReprAdjustment.repr
LeanGtk.Sfnt.instReprPairAdjustment
LeanGtk.Sfnt.instReprPairAdjustment.repr
```

### `LeanGtk.Text.Font.GposMarks`

```text
LeanGtk.Sfnt.GposMarks.Anchor
LeanGtk.Sfnt.GposMarks.Anchor.mk
LeanGtk.Sfnt.GposMarks.Anchor.x
LeanGtk.Sfnt.GposMarks.Anchor.y
LeanGtk.Sfnt.GposMarks.Attachment
LeanGtk.Sfnt.GposMarks.Attachment.aligns
LeanGtk.Sfnt.GposMarks.Attachment.dx
LeanGtk.Sfnt.GposMarks.Attachment.dy
LeanGtk.Sfnt.GposMarks.Attachment.lookup
LeanGtk.Sfnt.GposMarks.Attachment.mark
LeanGtk.Sfnt.GposMarks.Attachment.markClass
LeanGtk.Sfnt.GposMarks.Attachment.mk
LeanGtk.Sfnt.GposMarks.Attachment.parent
LeanGtk.Sfnt.GposMarks.Parent
LeanGtk.Sfnt.GposMarks.Parent.base
LeanGtk.Sfnt.GposMarks.Parent.ligature
LeanGtk.Sfnt.GposMarks.Parent.mark
LeanGtk.Sfnt.GposMarks.Plan
LeanGtk.Sfnt.GposMarks.Plan.attach
LeanGtk.Sfnt.GposMarks.Plan.size
LeanGtk.Sfnt.GposMarks.Plan.work
LeanGtk.Sfnt.GposMarks.compile
LeanGtk.Sfnt.GposMarks.instDecidableEqAnchor
LeanGtk.Sfnt.GposMarks.instDecidableEqAnchor.decEq
LeanGtk.Sfnt.GposMarks.instDecidableEqAttachment
LeanGtk.Sfnt.GposMarks.instDecidableEqAttachment.decEq
LeanGtk.Sfnt.GposMarks.instDecidableEqParent
LeanGtk.Sfnt.GposMarks.instDecidableEqParent.decEq
LeanGtk.Sfnt.GposMarks.instReprAnchor
LeanGtk.Sfnt.GposMarks.instReprAnchor.repr
LeanGtk.Sfnt.GposMarks.instReprAttachment
LeanGtk.Sfnt.GposMarks.instReprAttachment.repr
LeanGtk.Sfnt.GposMarks.instReprParent
LeanGtk.Sfnt.GposMarks.instReprParent.repr
LeanGtk.Sfnt.GposMarks.load
```

### `LeanGtk.Text.Font.Gsub`

```text
LeanGtk.Sfnt.Gsub.Output
LeanGtk.Sfnt.Gsub.Output.glyphs
LeanGtk.Sfnt.Gsub.Output.mk
LeanGtk.Sfnt.Gsub.Output.ordered
LeanGtk.Sfnt.Gsub.Output.size_le
LeanGtk.Sfnt.Gsub.Partition
LeanGtk.Sfnt.Gsub.Partition.bound
LeanGtk.Sfnt.Gsub.Partition.cons
LeanGtk.Sfnt.Gsub.Partition.nil
LeanGtk.Sfnt.Gsub.Slot
LeanGtk.Sfnt.Gsub.Slot.first
LeanGtk.Sfnt.Gsub.Slot.gid
LeanGtk.Sfnt.Gsub.Slot.mk
LeanGtk.Sfnt.Gsub.Slot.stop
LeanGtk.Sfnt.Gsub.Slot.valid
LeanGtk.Sfnt.Gsub.apply
LeanGtk.Sfnt.Gsub.applyBudget
LeanGtk.Sfnt.Gsub.instDecidableEqSlot
LeanGtk.Sfnt.Gsub.instDecidableEqSlot.decEq
LeanGtk.Sfnt.Gsub.instReprSlot
LeanGtk.Sfnt.Gsub.instReprSlot.repr
```

### `LeanGtk.Text.Font.Kern`

```text
LeanGtk.Sfnt.Kern
LeanGtk.Sfnt.Kern.bytes
LeanGtk.Sfnt.Kern.lookup
LeanGtk.Sfnt.Kern.lookup_bounds
LeanGtk.Sfnt.Kern.mk
LeanGtk.Sfnt.Kern.parse
LeanGtk.Sfnt.Kern.subs
LeanGtk.Sfnt.KernSub
LeanGtk.Sfnt.KernSub.mk
LeanGtk.Sfnt.KernSub.override
LeanGtk.Sfnt.KernSub.records
LeanGtk.Sfnt.KernSub.stride
LeanGtk.Sfnt.RecordSpan
LeanGtk.Sfnt.RecordSpan.bounds
LeanGtk.Sfnt.RecordSpan.check
LeanGtk.Sfnt.RecordSpan.count
LeanGtk.Sfnt.RecordSpan.fits
LeanGtk.Sfnt.RecordSpan.lowerBound
LeanGtk.Sfnt.RecordSpan.mk
LeanGtk.Sfnt.RecordSpan.start
LeanGtk.Sfnt.RecordSpan.stride
```

### `LeanGtk.Text.Font.Metrics`

```text
LeanGtk.Sfnt.Directory.metrics
LeanGtk.Sfnt.Hhea
LeanGtk.Sfnt.Hhea.advanceWidthMax
LeanGtk.Sfnt.Hhea.line
LeanGtk.Sfnt.Hhea.minLeftSideBearing
LeanGtk.Sfnt.Hhea.minRightSideBearing
LeanGtk.Sfnt.Hhea.mk
LeanGtk.Sfnt.Hhea.numberOfHMetrics
LeanGtk.Sfnt.Hhea.xMaxExtent
LeanGtk.Sfnt.LineMetrics
LeanGtk.Sfnt.LineMetrics.ascender
LeanGtk.Sfnt.LineMetrics.descender
LeanGtk.Sfnt.LineMetrics.lineGap
LeanGtk.Sfnt.LineMetrics.mk
LeanGtk.Sfnt.Metrics
LeanGtk.Sfnt.Metrics.advanceOfGlyph
LeanGtk.Sfnt.Metrics.advanceOfGlyph_lt
LeanGtk.Sfnt.Metrics.advances
LeanGtk.Sfnt.Metrics.bearingCount
LeanGtk.Sfnt.Metrics.bearings
LeanGtk.Sfnt.Metrics.count
LeanGtk.Sfnt.Metrics.header
LeanGtk.Sfnt.Metrics.line
LeanGtk.Sfnt.Metrics.metric_exists
LeanGtk.Sfnt.Metrics.mk
LeanGtk.Sfnt.Metrics.os2
LeanGtk.Sfnt.Metrics.range
LeanGtk.Sfnt.OS2
LeanGtk.Sfnt.OS2.averageWidth
LeanGtk.Sfnt.OS2.capHeight
LeanGtk.Sfnt.OS2.embedding
LeanGtk.Sfnt.OS2.mk
LeanGtk.Sfnt.OS2.selection
LeanGtk.Sfnt.OS2.strikePosition
LeanGtk.Sfnt.OS2.strikeSize
LeanGtk.Sfnt.OS2.typo
LeanGtk.Sfnt.OS2.version
LeanGtk.Sfnt.OS2.weightClass
LeanGtk.Sfnt.OS2.widthClass
LeanGtk.Sfnt.OS2.winAscent
LeanGtk.Sfnt.OS2.winDescent
LeanGtk.Sfnt.OS2.xHeight
LeanGtk.Sfnt.bearingOffset
LeanGtk.Sfnt.bearingOffset_bounds
LeanGtk.Sfnt.instDecidableEqLineMetrics
LeanGtk.Sfnt.instDecidableEqLineMetrics.decEq
LeanGtk.Sfnt.instReprHhea
LeanGtk.Sfnt.instReprHhea.repr
LeanGtk.Sfnt.instReprLineMetrics
LeanGtk.Sfnt.instReprLineMetrics.repr
LeanGtk.Sfnt.instReprOS2
LeanGtk.Sfnt.instReprOS2.repr
LeanGtk.Sfnt.parseAdvances
LeanGtk.Sfnt.parseHhea
LeanGtk.Sfnt.parseMetrics
LeanGtk.Sfnt.parseOS2
```

### `LeanGtk.Text.Font.Name`

```text
LeanGtk.Sfnt.Directory.names
LeanGtk.Sfnt.NameRecord
LeanGtk.Sfnt.NameRecord.encoding
LeanGtk.Sfnt.NameRecord.language
LeanGtk.Sfnt.NameRecord.mk
LeanGtk.Sfnt.NameRecord.nameId
LeanGtk.Sfnt.NameRecord.platform
LeanGtk.Sfnt.NameRecord.span
LeanGtk.Sfnt.NameSpan
LeanGtk.Sfnt.NameSpan.extract
LeanGtk.Sfnt.NameSpan.extract_size
LeanGtk.Sfnt.NameSpan.inBounds
LeanGtk.Sfnt.NameSpan.length
LeanGtk.Sfnt.NameSpan.mk
LeanGtk.Sfnt.NameSpan.offset
LeanGtk.Sfnt.NameTable
LeanGtk.Sfnt.NameTable.bytes
LeanGtk.Sfnt.NameTable.counts
LeanGtk.Sfnt.NameTable.decode
LeanGtk.Sfnt.NameTable.languageTag
LeanGtk.Sfnt.NameTable.languages
LeanGtk.Sfnt.NameTable.lookup
LeanGtk.Sfnt.NameTable.mk
LeanGtk.Sfnt.NameTable.postScriptName
LeanGtk.Sfnt.NameTable.records
LeanGtk.Sfnt.instReprNameRecord
LeanGtk.Sfnt.instReprNameRecord.repr
LeanGtk.Sfnt.instReprNameSpan
LeanGtk.Sfnt.instReprNameSpan.repr
LeanGtk.Sfnt.nameUtf16
LeanGtk.Sfnt.parseName
```

### `LeanGtk.Text.Font.OpenTypeLayout`

```text
LeanGtk.Sfnt.OpenTypeLayout.Coverage
LeanGtk.Sfnt.OpenTypeLayout.Coverage.bytes
LeanGtk.Sfnt.OpenTypeLayout.Coverage.count
LeanGtk.Sfnt.OpenTypeLayout.Coverage.count_le
LeanGtk.Sfnt.OpenTypeLayout.Coverage.entries
LeanGtk.Sfnt.OpenTypeLayout.Coverage.index?
LeanGtk.Sfnt.OpenTypeLayout.Coverage.index_lt
LeanGtk.Sfnt.OpenTypeLayout.Coverage.kind
LeanGtk.Sfnt.OpenTypeLayout.Coverage.ranges
LeanGtk.Sfnt.OpenTypeLayout.Directory
LeanGtk.Sfnt.OpenTypeLayout.Directory.bytes
LeanGtk.Sfnt.OpenTypeLayout.Directory.coverage
LeanGtk.Sfnt.OpenTypeLayout.Directory.coverageAt
LeanGtk.Sfnt.OpenTypeLayout.Directory.features
LeanGtk.Sfnt.OpenTypeLayout.Directory.glyph_range
LeanGtk.Sfnt.OpenTypeLayout.Directory.kind
LeanGtk.Sfnt.OpenTypeLayout.Directory.longWord
LeanGtk.Sfnt.OpenTypeLayout.Directory.lookup
LeanGtk.Sfnt.OpenTypeLayout.Directory.lookups
LeanGtk.Sfnt.OpenTypeLayout.Directory.records
LeanGtk.Sfnt.OpenTypeLayout.Directory.relative
LeanGtk.Sfnt.OpenTypeLayout.Directory.relative_bounds
LeanGtk.Sfnt.OpenTypeLayout.Directory.scripts
LeanGtk.Sfnt.OpenTypeLayout.Directory.select
LeanGtk.Sfnt.OpenTypeLayout.Directory.size_le
LeanGtk.Sfnt.OpenTypeLayout.Directory.subtable
LeanGtk.Sfnt.OpenTypeLayout.Directory.subtable_bounds
LeanGtk.Sfnt.OpenTypeLayout.Directory.variations
LeanGtk.Sfnt.OpenTypeLayout.Directory.word
LeanGtk.Sfnt.OpenTypeLayout.Feature
LeanGtk.Sfnt.OpenTypeLayout.Feature.index
LeanGtk.Sfnt.OpenTypeLayout.Feature.lookups
LeanGtk.Sfnt.OpenTypeLayout.Feature.mk
LeanGtk.Sfnt.OpenTypeLayout.Feature.required
LeanGtk.Sfnt.OpenTypeLayout.Feature.tag
LeanGtk.Sfnt.OpenTypeLayout.Kind
LeanGtk.Sfnt.OpenTypeLayout.Kind.gpos
LeanGtk.Sfnt.OpenTypeLayout.Kind.gsub
LeanGtk.Sfnt.OpenTypeLayout.Kind.tag
LeanGtk.Sfnt.OpenTypeLayout.Lookup
LeanGtk.Sfnt.OpenTypeLayout.Lookup.base
LeanGtk.Sfnt.OpenTypeLayout.Lookup.extension
LeanGtk.Sfnt.OpenTypeLayout.Lookup.flags
LeanGtk.Sfnt.OpenTypeLayout.Lookup.index
LeanGtk.Sfnt.OpenTypeLayout.Lookup.lookupType
LeanGtk.Sfnt.OpenTypeLayout.Lookup.markFilteringSet
LeanGtk.Sfnt.OpenTypeLayout.Lookup.offsets
LeanGtk.Sfnt.OpenTypeLayout.Lookup.stride
LeanGtk.Sfnt.OpenTypeLayout.Selection
LeanGtk.Sfnt.OpenTypeLayout.Selection.features
LeanGtk.Sfnt.OpenTypeLayout.Selection.language
LeanGtk.Sfnt.OpenTypeLayout.Selection.lookups
LeanGtk.Sfnt.OpenTypeLayout.Selection.pairs
LeanGtk.Sfnt.OpenTypeLayout.Selection.script
LeanGtk.Sfnt.OpenTypeLayout.Selection.work
LeanGtk.Sfnt.OpenTypeLayout.Selector
LeanGtk.Sfnt.OpenTypeLayout.Selector.features
LeanGtk.Sfnt.OpenTypeLayout.Selector.language
LeanGtk.Sfnt.OpenTypeLayout.Selector.mk
LeanGtk.Sfnt.OpenTypeLayout.Selector.script
LeanGtk.Sfnt.OpenTypeLayout.instDecidableEqKind
LeanGtk.Sfnt.OpenTypeLayout.instReprFeature
LeanGtk.Sfnt.OpenTypeLayout.instReprFeature.repr
LeanGtk.Sfnt.OpenTypeLayout.instReprKind
LeanGtk.Sfnt.OpenTypeLayout.instReprKind.repr
LeanGtk.Sfnt.OpenTypeLayout.instReprSelector
LeanGtk.Sfnt.OpenTypeLayout.instReprSelector.repr
LeanGtk.Sfnt.OpenTypeLayout.load
LeanGtk.Sfnt.OpenTypeLayout.parse
LeanGtk.Sfnt.OpenTypeLayout.target
LeanGtk.Sfnt.OpenTypeLayout.target_bounds
```

### `LeanGtk.Text.Font.Outline`

```text
LeanGtk.Sfnt.Glyf.Component.apply
LeanGtk.Sfnt.Glyf.Component.offset
LeanGtk.Sfnt.Glyf.Expansion
LeanGtk.Sfnt.Glyf.Expansion.contours
LeanGtk.Sfnt.Glyf.Expansion.flat
LeanGtk.Sfnt.Glyf.Expansion.mk
LeanGtk.Sfnt.Glyf.Expansion.work
LeanGtk.Sfnt.Glyf.Font.glyphOutline
LeanGtk.Sfnt.Glyf.Font.outline
LeanGtk.Sfnt.Glyf.Outline
LeanGtk.Sfnt.Glyf.Outline.bounded
LeanGtk.Sfnt.Glyf.Outline.bytes
LeanGtk.Sfnt.Glyf.Outline.calls
LeanGtk.Sfnt.Glyf.Outline.contours
LeanGtk.Sfnt.Glyf.Outline.exactPath
LeanGtk.Sfnt.Glyf.Outline.mk
LeanGtk.Sfnt.Glyf.Outline.path
LeanGtk.Sfnt.Glyf.Outline.points
LeanGtk.Sfnt.Glyf.Outline.segments
LeanGtk.Sfnt.Glyf.Outline.validId
LeanGtk.Sfnt.Glyf.Outline.work
LeanGtk.Sfnt.Glyf.Point.toPt
LeanGtk.Sfnt.Glyf.Work
LeanGtk.Sfnt.Glyf.Work.bytes
LeanGtk.Sfnt.Glyf.Work.calls
LeanGtk.Sfnt.Glyf.Work.mk
LeanGtk.Sfnt.Glyf.Work.points
LeanGtk.Sfnt.Glyf.componentsFit
LeanGtk.Sfnt.Glyf.contourSegs
LeanGtk.Sfnt.Glyf.instInhabitedWork
LeanGtk.Sfnt.Glyf.instReprWork
LeanGtk.Sfnt.Glyf.instReprWork.repr
LeanGtk.Sfnt.Glyf.maxOutlineCalls
LeanGtk.Sfnt.Glyf.midPt
LeanGtk.Sfnt.Glyf.outlineAux
LeanGtk.Sfnt.Glyf.outlineAux_exhausted
LeanGtk.Sfnt.Glyf.outlineAux_visited
LeanGtk.Sfnt.Glyf.outlineAux_zero
```

### `LeanGtk.Text.Font.Post`

```text
LeanGtk.Sfnt.Directory.post
LeanGtk.Sfnt.Post
LeanGtk.Sfnt.Post.fixedPitch
LeanGtk.Sfnt.Post.glyphName?
LeanGtk.Sfnt.Post.glyphName_lt
LeanGtk.Sfnt.Post.glyphOfName
LeanGtk.Sfnt.Post.glyphOfName_lt
LeanGtk.Sfnt.Post.italicAngle
LeanGtk.Sfnt.Post.mk
LeanGtk.Sfnt.Post.nameCount
LeanGtk.Sfnt.Post.names
LeanGtk.Sfnt.Post.underlinePosition
LeanGtk.Sfnt.Post.underlineThickness
LeanGtk.Sfnt.Post.version
LeanGtk.Sfnt.parsePost
LeanGtk.Sfnt.readPostName
LeanGtk.Sfnt.readPostName_bounds
LeanGtk.Sfnt.stdMacNames
```

### `LeanGtk.Text.Font.Sfnt`

```text
LeanGtk.Sfnt.Directory
LeanGtk.Sfnt.Directory.bytes
LeanGtk.Sfnt.Directory.count_le
LeanGtk.Sfnt.Directory.glyph_range
LeanGtk.Sfnt.Directory.head
LeanGtk.Sfnt.Directory.mk
LeanGtk.Sfnt.Directory.numGlyphs
LeanGtk.Sfnt.Directory.ranges
LeanGtk.Sfnt.Directory.records
LeanGtk.Sfnt.Directory.requireTable
LeanGtk.Sfnt.Directory.table
LeanGtk.Sfnt.Directory.table_bounds
LeanGtk.Sfnt.Head
LeanGtk.Sfnt.Head.em_range
LeanGtk.Sfnt.Head.longLoca
LeanGtk.Sfnt.Head.mk
LeanGtk.Sfnt.Head.unitsPerEm
LeanGtk.Sfnt.Head.xMax
LeanGtk.Sfnt.Head.xMin
LeanGtk.Sfnt.Head.yMax
LeanGtk.Sfnt.Head.yMin
LeanGtk.Sfnt.TableRec
LeanGtk.Sfnt.TableRec.inBounds
LeanGtk.Sfnt.TableRec.length
LeanGtk.Sfnt.TableRec.mk
LeanGtk.Sfnt.TableRec.offset
LeanGtk.Sfnt.TableRec.tag
LeanGtk.Sfnt.findTable
LeanGtk.Sfnt.findTable_bounds
LeanGtk.Sfnt.i16At
LeanGtk.Sfnt.i16At_some_lt
LeanGtk.Sfnt.instBEqTableRec
LeanGtk.Sfnt.instBEqTableRec.beq
LeanGtk.Sfnt.instInhabitedTableRec
LeanGtk.Sfnt.instReprHead
LeanGtk.Sfnt.instReprHead.repr
LeanGtk.Sfnt.instReprTableRec
LeanGtk.Sfnt.instReprTableRec.repr
LeanGtk.Sfnt.maxTables
LeanGtk.Sfnt.need
LeanGtk.Sfnt.parse
LeanGtk.Sfnt.parseAt
LeanGtk.Sfnt.parseAt_bytes
LeanGtk.Sfnt.parseAt_size
LeanGtk.Sfnt.parseHead
LeanGtk.Sfnt.parseMaxp
LeanGtk.Sfnt.readRec
LeanGtk.Sfnt.readRecAt
LeanGtk.Sfnt.readRecAt_bounds
LeanGtk.Sfnt.tableBytes
LeanGtk.Sfnt.tableBytes_size
LeanGtk.Sfnt.tagName
LeanGtk.Sfnt.tagOf
LeanGtk.Sfnt.toI16
LeanGtk.Sfnt.toI8
LeanGtk.Sfnt.u16At
LeanGtk.Sfnt.u16At_lt
LeanGtk.Sfnt.u16At_some_lt
LeanGtk.Sfnt.u32At
LeanGtk.Sfnt.u32At_some_lt
LeanGtk.Sfnt.u8At
LeanGtk.Sfnt.u8At_some_lt
```

### `LeanGtk.Text.Font.Tables`

```text
LeanGtk.Sfnt.Directory.tables
LeanGtk.Sfnt.Directory.tables_directory
LeanGtk.Sfnt.Tables
LeanGtk.Sfnt.Tables.advanceOfGlyph
LeanGtk.Sfnt.Tables.advance_iff
LeanGtk.Sfnt.Tables.cmap
LeanGtk.Sfnt.Tables.cmap_bytes
LeanGtk.Sfnt.Tables.cmap_ok
LeanGtk.Sfnt.Tables.directory
LeanGtk.Sfnt.Tables.glyphOfName
LeanGtk.Sfnt.Tables.glyphOfUnicode
LeanGtk.Sfnt.Tables.glyph_lt
LeanGtk.Sfnt.Tables.metrics
LeanGtk.Sfnt.Tables.mk
LeanGtk.Sfnt.Tables.names
LeanGtk.Sfnt.Tables.numGlyphs
LeanGtk.Sfnt.Tables.post
LeanGtk.Sfnt.Tables.unitsPerEm
LeanGtk.Sfnt.parseTables
LeanGtk.Sfnt.parseTablesAt
LeanGtk.Sfnt.parseTablesAt_directory
```

### `LeanGtk.Text.FontAsset`

```text
LeanGtk.Driver.FontAsset
LeanGtk.Driver.FontAsset.all
LeanGtk.Driver.FontAsset.fileName
LeanGtk.Driver.FontAsset.interBold
LeanGtk.Driver.FontAsset.interItalic
LeanGtk.Driver.FontAsset.interMedium
LeanGtk.Driver.FontAsset.interRegular
LeanGtk.Driver.FontAsset.interSemiBold
LeanGtk.Driver.FontAsset.jetBrainsMono
LeanGtk.Driver.instDecidableEqFontAsset
LeanGtk.Driver.instReprFontAsset
LeanGtk.Driver.instReprFontAsset.repr
```

### `LeanGtk.Text.History`

```text
LeanGtk.EditHistory
LeanGtk.EditHistory.apply
LeanGtk.EditHistory.bounded
LeanGtk.EditHistory.current
LeanGtk.EditHistory.evictions
LeanGtk.EditHistory.future
LeanGtk.EditHistory.length
LeanGtk.EditHistory.mk
LeanGtk.EditHistory.past
LeanGtk.EditHistory.record
LeanGtk.EditHistory.redo
LeanGtk.EditHistory.redo_undo
LeanGtk.EditHistory.start
LeanGtk.EditHistory.undo
LeanGtk.EditHistory.undo_apply
LeanGtk.EditHistory.undo_redo
```

### `LeanGtk.Text.Markdown`

```text
LeanGtk.Markdown.Options
LeanGtk.Markdown.Options.base
LeanGtk.Markdown.Options.linkColor
LeanGtk.Markdown.Options.mk
LeanGtk.Markdown.parse
```

### `LeanGtk.Text.Measure`

```text
LeanGtk.ShapedCluster.hardBreak
LeanGtk.ShapedCluster.measured
LeanGtk.ShapedCluster.width_glyphs
LeanGtk.ShapedRun.advance
LeanGtk.ShapedRun.advance_glyphs
LeanGtk.ShapedRun.metrics
LeanGtk.ShapedRun.metrics_bounds
LeanGtk.ShapedRun.minWidth
LeanGtk.ShapedRun.segments
LeanGtk.ShapedRun.segments_flatten
LeanGtk.ShapedRun.segments_spec
LeanGtk.TextMetrics
LeanGtk.TextMetrics.baseline
LeanGtk.TextMetrics.height
LeanGtk.TextMetrics.mk
LeanGtk.instDecidableEqTextMetrics
LeanGtk.instDecidableEqTextMetrics.decEq
LeanGtk.instReprTextMetrics
LeanGtk.instReprTextMetrics.repr
```

### `LeanGtk.Text.Navigate`

```text
LeanGtk.Navigate.Motion
LeanGtk.Navigate.Motion.cluster
LeanGtk.Navigate.Motion.document
LeanGtk.Navigate.Motion.lineEdge
LeanGtk.Navigate.Motion.page
LeanGtk.Navigate.Motion.selectAll
LeanGtk.Navigate.Motion.vertical
LeanGtk.Navigate.Motion.word
LeanGtk.Navigate.ResultPosition
LeanGtk.Navigate.ResultPosition.affinity
LeanGtk.Navigate.ResultPosition.anchor
LeanGtk.Navigate.ResultPosition.caret
LeanGtk.Navigate.ResultPosition.column
LeanGtk.Navigate.ResultPosition.edit
LeanGtk.Navigate.ResultPosition.mk
LeanGtk.Navigate.instDecidableEqGroup
LeanGtk.Navigate.instDecidableEqMotion
LeanGtk.Navigate.instDecidableEqMotion.decEq
LeanGtk.Navigate.instDecidableEqResultPosition
LeanGtk.Navigate.instDecidableEqResultPosition.decEq
LeanGtk.Navigate.instReprMotion
LeanGtk.Navigate.instReprMotion.repr
LeanGtk.Navigate.instReprResultPosition
LeanGtk.Navigate.instReprResultPosition.repr
LeanGtk.Navigate.lineAt
LeanGtk.Navigate.lineRange
LeanGtk.Navigate.select
LeanGtk.Navigate.select_valid
LeanGtk.Navigate.target
LeanGtk.Navigate.wordRange
LeanGtk.Navigate.wordRangeAt
```

### `LeanGtk.Text.Paragraph`

```text
LeanGtk.Paragraph
LeanGtk.Paragraph.Positioned
LeanGtk.Paragraph.Positioned.cons
LeanGtk.Paragraph.Positioned.nil
LeanGtk.Paragraph.advance
LeanGtk.Paragraph.contentWidth
LeanGtk.Paragraph.empty
LeanGtk.Paragraph.layout
LeanGtk.Paragraph.limit
LeanGtk.Paragraph.lines
LeanGtk.Paragraph.mandatory
LeanGtk.Paragraph.metrics
LeanGtk.Paragraph.mk
LeanGtk.Paragraph.offset
LeanGtk.Paragraph.partition
LeanGtk.Paragraph.positioned
LeanGtk.Paragraph.run
LeanGtk.Paragraph.size
LeanGtk.Paragraph.style
LeanGtk.Paragraph.wrapped
LeanGtk.ParagraphStyle
LeanGtk.ParagraphStyle.alignment
LeanGtk.ParagraphStyle.lineHeight
LeanGtk.ParagraphStyle.mk
LeanGtk.ParagraphStyle.width
LeanGtk.TextAlignment
LeanGtk.TextAlignment.center
LeanGtk.TextAlignment.leading
LeanGtk.TextAlignment.trailing
LeanGtk.TextLine
LeanGtk.TextLine.advance
LeanGtk.TextLine.advance_glyphs
LeanGtk.TextLine.baseline
LeanGtk.TextLine.clusters
LeanGtk.TextLine.glyphs
LeanGtk.TextLine.mk
LeanGtk.TextLine.start
LeanGtk.TextLine.width
LeanGtk.TextLine.x
LeanGtk.instDecidableEqParagraphStyle
LeanGtk.instDecidableEqParagraphStyle.decEq
LeanGtk.instDecidableEqTextAlignment
LeanGtk.instInhabitedParagraphStyle
LeanGtk.instInhabitedTextAlignment
LeanGtk.instReprParagraphStyle
LeanGtk.instReprParagraphStyle.repr
LeanGtk.instReprTextAlignment
LeanGtk.instReprTextAlignment.repr
```

### `LeanGtk.Text.Render`

```text
LeanGtk.Paragraph.paint
LeanGtk.ShapedGlyph.placement
LeanGtk.ShapedRun.paint
LeanGtk.TextLine.placeGlyphs
LeanGtk.TextLine.placeGlyphs_end
LeanGtk.TextPaint
LeanGtk.TextPaint.bounds_eq
LeanGtk.TextPaint.displayList
LeanGtk.TextPaint.glyphMask
LeanGtk.TextPaint.glyphMask_eq
LeanGtk.TextPaint.glyphs
LeanGtk.TextPaint.inkBounds
LeanGtk.TextPaint.mk
LeanGtk.TextPaint.outside
LeanGtk.TextPaint.paint
LeanGtk.TextPaint.render
LeanGtk.TextPaint.renderMasks
LeanGtk.TextPaint.renderMasks_eq
LeanGtk.TextPaint.render_eq_renderMasks
```

### `LeanGtk.Text.Search`

```text
LeanGtk.TextSearch.Matches
LeanGtk.TextSearch.Mode
LeanGtk.TextSearch.Mode.exact
LeanGtk.TextSearch.Mode.ignoreAsciiCase
LeanGtk.TextSearch.Mode.key
LeanGtk.TextSearch.Range
LeanGtk.TextSearch.Range.mk
LeanGtk.TextSearch.Range.start
LeanGtk.TextSearch.Range.stop
LeanGtk.TextSearch.Results
LeanGtk.TextSearch.Results.comparisons
LeanGtk.TextSearch.Results.hitBound
LeanGtk.TextSearch.Results.hits
LeanGtk.TextSearch.Results.mode
LeanGtk.TextSearch.Results.query
LeanGtk.TextSearch.Results.queryBound
LeanGtk.TextSearch.Results.source
LeanGtk.TextSearch.Results.valid
LeanGtk.TextSearch.Results.work
LeanGtk.TextSearch.exact_selected
LeanGtk.TextSearch.find
LeanGtk.TextSearch.inString
LeanGtk.TextSearch.instDecidableEqMode
LeanGtk.TextSearch.instDecidableEqRange
LeanGtk.TextSearch.instDecidableEqRange.decEq
LeanGtk.TextSearch.instReprMode
LeanGtk.TextSearch.instReprMode.repr
LeanGtk.TextSearch.instReprRange
LeanGtk.TextSearch.instReprRange.repr
LeanGtk.TextSearch.sound
```

### `LeanGtk.Text.Shape`

```text
LeanGtk.GlyphPosition
LeanGtk.GlyphPosition.advanceAt
LeanGtk.GlyphPosition.back
LeanGtk.GlyphPosition.dx
LeanGtk.GlyphPosition.dy
LeanGtk.GlyphPosition.mk
LeanGtk.GlyphPosition.part
LeanGtk.GlyphPosition.parts
LeanGtk.GlyphPosition.scaled
LeanGtk.GlyphPosition.share
LeanGtk.GlyphPosition.shares_sum
LeanGtk.GlyphPosition.width
LeanGtk.ShapedCluster
LeanGtk.ShapedCluster.advance
LeanGtk.ShapedCluster.chars
LeanGtk.ShapedCluster.glyphs
LeanGtk.ShapedCluster.mk
LeanGtk.ShapedCluster.text
LeanGtk.ShapedGlyph
LeanGtk.ShapedGlyph.advance
LeanGtk.ShapedGlyph.char
LeanGtk.ShapedGlyph.kern
LeanGtk.ShapedGlyph.mk
LeanGtk.ShapedGlyph.position
LeanGtk.ShapedGlyph.toMatch
LeanGtk.ShapedGlyph.visible
LeanGtk.ShapedRun
LeanGtk.ShapedRun.clusters
LeanGtk.ShapedRun.fontSize
LeanGtk.ShapedRun.fonts
LeanGtk.ShapedRun.glyphs
LeanGtk.ShapedRun.mk
LeanGtk.shape
LeanGtk.shape_chars
LeanGtk.shape_clusters
LeanGtk.shape_count
```

### `LeanGtk.Text.Shape2`

```text
LeanGtk.Shape2.Options
LeanGtk.Shape2.Options.budget
LeanGtk.Shape2.Options.features
LeanGtk.Shape2.Options.language
LeanGtk.Shape2.Options.marks
LeanGtk.Shape2.Options.mk
LeanGtk.Shape2.Options.singleLine
LeanGtk.shape2
LeanGtk.shape2_clusters
```

### `LeanGtk.Text.Truncate`

```text
LeanGtk.ShapedRun.truncate
LeanGtk.TextLine.truncate
LeanGtk.TextLine.truncate_spec
LeanGtk.Truncate.append
LeanGtk.Truncate.append_spec
LeanGtk.Truncate.count
LeanGtk.Truncate.count_spec
LeanGtk.Truncate.tooNarrow
LeanGtk.Truncate.width
```

### `LeanGtk.Text.Unicode.Bidi`

```text
LeanGtk.Bidi.FinalLevel
LeanGtk.Bidi.Line
LeanGtk.Bidi.Line.first
LeanGtk.Bidi.Line.levelAt
LeanGtk.Bidi.Line.level_bound
LeanGtk.Bidi.Line.levels
LeanGtk.Bidi.Line.logical
LeanGtk.Bidi.Line.mk
LeanGtk.Bidi.Line.order
LeanGtk.Bidi.Line.order_perm
LeanGtk.Bidi.Paragraph.resolve
LeanGtk.Bidi.Resolved
LeanGtk.Bidi.Resolved.levels
LeanGtk.Bidi.Resolved.line
LeanGtk.Bidi.Resolved.mk
LeanGtk.Bidi.Resolved.source
LeanGtk.Bidi.implicitLevel
LeanGtk.Bidi.instDecidableEqLine
LeanGtk.Bidi.instDecidableEqLine.decEq
LeanGtk.Bidi.instDecidableEqResolved
LeanGtk.Bidi.instDecidableEqResolved.decEq
LeanGtk.Bidi.instReprLine
LeanGtk.Bidi.instReprLine.repr
LeanGtk.Bidi.instReprResolved
LeanGtk.Bidi.instReprResolved.repr
LeanGtk.Bidi.reorder
LeanGtk.Bidi.reorder_perm
LeanGtk.Bidi.resolveChars
LeanGtk.Bidi.resolveClasses
LeanGtk.Bidi.resolveString
```

### `LeanGtk.Text.Unicode.BidiExplicit`

```text
LeanGtk.Bidi.Class
LeanGtk.Bidi.Class.AL
LeanGtk.Bidi.Class.AN
LeanGtk.Bidi.Class.B
LeanGtk.Bidi.Class.BN
LeanGtk.Bidi.Class.CS
LeanGtk.Bidi.Class.EN
LeanGtk.Bidi.Class.ES
LeanGtk.Bidi.Class.ET
LeanGtk.Bidi.Class.FSI
LeanGtk.Bidi.Class.L
LeanGtk.Bidi.Class.LRE
LeanGtk.Bidi.Class.LRI
LeanGtk.Bidi.Class.LRO
LeanGtk.Bidi.Class.NSM
LeanGtk.Bidi.Class.ON
LeanGtk.Bidi.Class.PDF
LeanGtk.Bidi.Class.PDI
LeanGtk.Bidi.Class.R
LeanGtk.Bidi.Class.RLE
LeanGtk.Bidi.Class.RLI
LeanGtk.Bidi.Class.RLO
LeanGtk.Bidi.Class.S
LeanGtk.Bidi.Class.WS
LeanGtk.Bidi.Class.initiator
LeanGtk.Bidi.Class.ofChar
LeanGtk.Bidi.Class.parse
LeanGtk.Bidi.Class.removed
LeanGtk.Bidi.Direction
LeanGtk.Bidi.Direction.auto
LeanGtk.Bidi.Direction.ltr
LeanGtk.Bidi.Direction.rtl
LeanGtk.Bidi.Item
LeanGtk.Bidi.Item.index
LeanGtk.Bidi.Item.kind
LeanGtk.Bidi.Item.level
LeanGtk.Bidi.Item.mate
LeanGtk.Bidi.Item.mk
LeanGtk.Bidi.Item.original
LeanGtk.Bidi.Level
LeanGtk.Bidi.Paragraph
LeanGtk.Bidi.Paragraph.base
LeanGtk.Bidi.Paragraph.items
LeanGtk.Bidi.Paragraph.mk
LeanGtk.Bidi.Paragraph.retained
LeanGtk.Bidi.Paragraph.sequences
LeanGtk.Bidi.Paragraph.start
LeanGtk.Bidi.Sequence
LeanGtk.Bidi.Sequence.eos
LeanGtk.Bidi.Sequence.indices
LeanGtk.Bidi.Sequence.level
LeanGtk.Bidi.Sequence.mk
LeanGtk.Bidi.Sequence.runStarts
LeanGtk.Bidi.Sequence.sos
LeanGtk.Bidi.directionOf
LeanGtk.Bidi.explicit
LeanGtk.Bidi.explicit_bound
LeanGtk.Bidi.instDecidableEqClass
LeanGtk.Bidi.instDecidableEqDirection
LeanGtk.Bidi.instDecidableEqItem
LeanGtk.Bidi.instDecidableEqItem.decEq
LeanGtk.Bidi.instDecidableEqParagraph
LeanGtk.Bidi.instDecidableEqParagraph.decEq
LeanGtk.Bidi.instDecidableEqSequence
LeanGtk.Bidi.instDecidableEqSequence.decEq
LeanGtk.Bidi.instInhabitedClass
LeanGtk.Bidi.instInhabitedDirection
LeanGtk.Bidi.instInhabitedItem
LeanGtk.Bidi.instInhabitedSequence
LeanGtk.Bidi.instReprClass
LeanGtk.Bidi.instReprClass.repr
LeanGtk.Bidi.instReprDirection
LeanGtk.Bidi.instReprDirection.repr
LeanGtk.Bidi.instReprItem
LeanGtk.Bidi.instReprItem.repr
LeanGtk.Bidi.instReprParagraph
LeanGtk.Bidi.instReprParagraph.repr
LeanGtk.Bidi.instReprSequence
LeanGtk.Bidi.instReprSequence.repr
LeanGtk.Bidi.ofString
LeanGtk.Bidi.sequence_bound
```

### `LeanGtk.Text.Unicode.BidiPairs`

```text
LeanGtk.Bidi.Bracket
LeanGtk.Bidi.Bracket.closing
LeanGtk.Bidi.Bracket.opening
LeanGtk.Bidi.bracket
LeanGtk.Bidi.instDecidableEqBracket
LeanGtk.Bidi.instDecidableEqBracket.decEq
LeanGtk.Bidi.instReprBracket
LeanGtk.Bidi.instReprBracket.repr
```

### `LeanGtk.Text.Unicode.Grapheme`

```text
LeanGtk.Grapheme.clusters
LeanGtk.Grapheme.partition
```

### `LeanGtk.Text.Unicode.LineBreak`

```text
LeanGtk.Unicode.LineBreak.boundaries
```

### `LeanGtk.Text.Unicode.Mirroring`

```text
LeanGtk.Bidi.Mirror
LeanGtk.Bidi.Mirror.partner
LeanGtk.Bidi.Mirror.reflect
LeanGtk.Bidi.instDecidableEqMirror
LeanGtk.Bidi.instDecidableEqMirror.decEq
LeanGtk.Bidi.instReprMirror
LeanGtk.Bidi.instReprMirror.repr
LeanGtk.Bidi.mirror
```

### `LeanGtk.Text.Unicode.Tables.Lookup`

```text
LeanGtk.Unicode.RangeTable
LeanGtk.Unicode.RangeTable.fallback
LeanGtk.Unicode.RangeTable.labels
LeanGtk.Unicode.RangeTable.lookup
LeanGtk.Unicode.RangeTable.mk
LeanGtk.Unicode.RangeTable.ranges
```

### `LeanGtk.Text.Unicode.Tables.Properties`

```text
LeanGtk.Unicode.bidiClass
LeanGtk.Unicode.eastAsianWidth
LeanGtk.Unicode.extendedPictographic
LeanGtk.Unicode.generalCategory
LeanGtk.Unicode.graphemeBreak
LeanGtk.Unicode.indicConjunctBreak
LeanGtk.Unicode.lineBreak
LeanGtk.Unicode.script
```

### `LeanGtk.Text.Unicode.Utf8`

```text
LeanGtk.Utf8.Malformed
LeanGtk.Utf8.Malformed.badLead
LeanGtk.Utf8.Malformed.rejected
LeanGtk.Utf8.Malformed.truncated
LeanGtk.Utf8.Prefix
LeanGtk.Utf8.Prefix.extend
LeanGtk.Utf8.Prefix.four
LeanGtk.Utf8.Prefix.three
LeanGtk.Utf8.Prefix.two
LeanGtk.Utf8.State
LeanGtk.Utf8.State.pending
LeanGtk.Utf8.State.ready
LeanGtk.Utf8.decode
LeanGtk.Utf8.decodeParagraph
LeanGtk.Utf8.decode_encode
LeanGtk.Utf8.decode_malformed
LeanGtk.Utf8.decode_size
LeanGtk.Utf8.encode
LeanGtk.Utf8.feed
LeanGtk.Utf8.finish
LeanGtk.Utf8.paragraph_size
LeanGtk.Utf8.replace_malformed
LeanGtk.Utf8.step
LeanGtk.Utf8.validate
LeanGtk.Utf8.validate_iff
```

### `LeanGtk.Tree.BundledFonts`

```text
LeanGtk.Driver.bundledFonts
```

### `LeanGtk.Tree.ControlMotion`

```text
LeanGtk.ControlMotion.Motion
LeanGtk.ControlMotion.Motion.active
LeanGtk.ControlMotion.Motion.deadlines
LeanGtk.ControlMotion.Motion.diagnostics
LeanGtk.ControlMotion.Motion.focus
LeanGtk.ControlMotion.Motion.hover
LeanGtk.ControlMotion.Motion.mk
LeanGtk.ControlMotion.Motion.press
LeanGtk.ControlMotion.Motion.retain
LeanGtk.ControlMotion.Motion.sample
LeanGtk.ControlMotion.Motion.sample?
LeanGtk.ControlMotion.Motion.sample_end
LeanGtk.ControlMotion.Motion.sample_owner
LeanGtk.ControlMotion.Motion.target
LeanGtk.ControlMotion.Motion.toggle
LeanGtk.ControlMotion.Target
LeanGtk.ControlMotion.Target.checked
LeanGtk.ControlMotion.Target.colors_eq
LeanGtk.ControlMotion.Target.hidden
LeanGtk.ControlMotion.Target.mk
LeanGtk.ControlMotion.Target.owner
LeanGtk.ControlMotion.Target.reduced
LeanGtk.ControlMotion.Target.role
LeanGtk.ControlMotion.Target.state
LeanGtk.ControlMotion.Target.values
LeanGtk.ControlMotion.Timing
LeanGtk.ControlMotion.Timing.focus
LeanGtk.ControlMotion.Timing.hover
LeanGtk.ControlMotion.Timing.mk
LeanGtk.ControlMotion.Timing.press
LeanGtk.ControlMotion.Timing.toggle
LeanGtk.ControlMotion.Values
LeanGtk.ControlMotion.Values.colors
LeanGtk.ControlMotion.Values.focus
LeanGtk.ControlMotion.Values.hover
LeanGtk.ControlMotion.Values.mk
LeanGtk.ControlMotion.Values.position
LeanGtk.ControlMotion.Values.position_bounds
LeanGtk.ControlMotion.Values.press
LeanGtk.ControlMotion.Values.ring
LeanGtk.ControlMotion.Values.toggle
LeanGtk.ControlMotion.candidates
LeanGtk.ControlMotion.instDecidableEqMotion
LeanGtk.ControlMotion.instDecidableEqMotion.decEq
LeanGtk.ControlMotion.instDecidableEqTarget
LeanGtk.ControlMotion.instDecidableEqTarget.decEq
LeanGtk.ControlMotion.instDecidableEqTiming
LeanGtk.ControlMotion.instDecidableEqTiming.decEq
LeanGtk.ControlMotion.instDecidableEqValues
LeanGtk.ControlMotion.instDecidableEqValues.decEq
LeanGtk.ControlMotion.instReprMotion
LeanGtk.ControlMotion.instReprMotion.repr
LeanGtk.ControlMotion.instReprTarget
LeanGtk.ControlMotion.instReprTarget.repr
LeanGtk.ControlMotion.instReprTiming
LeanGtk.ControlMotion.instReprTiming.repr
LeanGtk.ControlMotion.instReprValues
LeanGtk.ControlMotion.instReprValues.repr
LeanGtk.ControlMotion.lookup
LeanGtk.ControlMotion.lookup_live
LeanGtk.ControlMotion.read
LeanGtk.ControlMotion.reduced
LeanGtk.ControlMotion.update
LeanGtk.ControlMotion.wakeAt
```

### `LeanGtk.Tree.ControlState`

```text
LeanGtk.ControlInput
LeanGtk.ControlInput.editors
LeanGtk.ControlInput.focused
LeanGtk.ControlInput.hovered
LeanGtk.ControlInput.keyboard
LeanGtk.ControlInput.mk
LeanGtk.ControlInput.pressed
LeanGtk.ControlInput.resolve
LeanGtk.ControlInput.selection
LeanGtk.ControlState
LeanGtk.ControlState.colors
LeanGtk.ControlState.disabled
LeanGtk.ControlState.focused
LeanGtk.ControlState.hovered
LeanGtk.ControlState.mk
LeanGtk.ControlState.pressed
LeanGtk.instDecidableEqControlInput
LeanGtk.instDecidableEqControlInput.decEq
LeanGtk.instDecidableEqControlState
LeanGtk.instDecidableEqControlState.decEq
LeanGtk.instInhabitedControlInput
LeanGtk.instInhabitedControlState
LeanGtk.instReprControlInput
LeanGtk.instReprControlInput.repr
LeanGtk.instReprControlState
LeanGtk.instReprControlState.repr
```

### `LeanGtk.Tree.Env`

```text
LeanGtk.ColorScheme
LeanGtk.ColorScheme.dark
LeanGtk.ColorScheme.light
LeanGtk.Contrast
LeanGtk.Contrast.increased
LeanGtk.Contrast.standard
LeanGtk.Env
LeanGtk.Env.bindings
LeanGtk.Env.enter
LeanGtk.Env.mk
LeanGtk.Env.read
LeanGtk.Env.read_other
LeanGtk.Env.read_set
LeanGtk.Env.set
LeanGtk.Env.toLayout
LeanGtk.EnvKey
LeanGtk.EnvKey.colorScheme
LeanGtk.EnvKey.contrast
LeanGtk.EnvKey.defaultValue
LeanGtk.EnvKey.layoutDirection
LeanGtk.EnvKey.locale
LeanGtk.EnvKey.mk
LeanGtk.EnvKey.name
LeanGtk.EnvKey.reduceMotion
LeanGtk.EnvKey.textScale
LeanGtk.EnvTree
LeanGtk.EnvTree.children
LeanGtk.EnvTree.here
LeanGtk.EnvTree.locate
LeanGtk.EnvTree.mk
LeanGtk.LayoutDirection
LeanGtk.LayoutDirection.ltr
LeanGtk.LayoutDirection.rtl
LeanGtk.Node.overridesAt
LeanGtk.Node.propagate
LeanGtk.Node.propagate_locate
LeanGtk.Retained.propagate
LeanGtk.instDecidableEqColorScheme
LeanGtk.instDecidableEqContrast
LeanGtk.instDecidableEqLayoutDirection
LeanGtk.instInhabitedColorScheme
LeanGtk.instInhabitedContrast
LeanGtk.instInhabitedEnv
LeanGtk.instInhabitedLayoutDirection
LeanGtk.instReprColorScheme
LeanGtk.instReprColorScheme.repr
LeanGtk.instReprContrast
LeanGtk.instReprContrast.repr
LeanGtk.instReprLayoutDirection
LeanGtk.instReprLayoutDirection.repr
LeanGtk.instStorableColorScheme
LeanGtk.instStorableContrast
LeanGtk.instStorableLayoutDirection
LeanGtk.instStorableRat
```

### `LeanGtk.Tree.Field`

```text
LeanGtk.Field.hit
LeanGtk.Field.paint
LeanGtk.Field.paragraph
LeanGtk.Field.singleLine
LeanGtk.Field.textOrigin
```

### `LeanGtk.Tree.FontDiscovery`

```text
LeanGtk.FontDirectory
LeanGtk.FontDirectory.byteLimit
LeanGtk.FontDirectory.catalog
LeanGtk.FontDirectory.entryLimit
LeanGtk.FontDirectory.install
LeanGtk.FontDirectory.maxBytes
LeanGtk.FontDirectory.maxEntries
LeanGtk.FontDirectory.mk
LeanGtk.FontDirectory.path
LeanGtk.FontDirectory.prefer
LeanGtk.FontDirectory.suffix
LeanGtk.FontDirectory.validate
```

### `LeanGtk.Tree.Id`

```text
LeanGtk.IdPart
LeanGtk.IdPart.key
LeanGtk.IdPart.position
LeanGtk.IdPath
LeanGtk.IdPath.child
LeanGtk.IdPath.key_eq
LeanGtk.IdPath.key_ne_position
LeanGtk.IdPath.keyed
LeanGtk.IdPath.mk
LeanGtk.IdPath.parent?
LeanGtk.IdPath.parent_child
LeanGtk.IdPath.parts
LeanGtk.IdPath.position_eq
LeanGtk.IdPath.reversed
LeanGtk.IdPath.root
LeanGtk.instDecidableEqIdPart
LeanGtk.instDecidableEqIdPart.decEq
LeanGtk.instDecidableEqIdPath
LeanGtk.instDecidableEqIdPath.decEq
LeanGtk.instInhabitedIdPart
LeanGtk.instInhabitedIdPath
LeanGtk.instReprIdPart
LeanGtk.instReprIdPart.repr
LeanGtk.instReprIdPath
LeanGtk.instReprIdPath.repr
```

### `LeanGtk.Tree.Keyed`

```text
LeanGtk.Keyed.Duplicate
LeanGtk.Keyed.Duplicate.key
LeanGtk.Keyed.Duplicate.mk
LeanGtk.Keyed.Duplicate.parent
LeanGtk.Keyed.Output
LeanGtk.Keyed.Output.mk
LeanGtk.Keyed.Output.tree
LeanGtk.Keyed.Output.warnings
LeanGtk.Keyed.checked
LeanGtk.Keyed.collect
LeanGtk.Keyed.conflict?
LeanGtk.Keyed.conflict_atPath
LeanGtk.Keyed.diagnostic_mem
LeanGtk.Keyed.diagnostics
LeanGtk.Keyed.duplicate?
LeanGtk.Keyed.duplicate_none
LeanGtk.Keyed.entries
LeanGtk.Keyed.instDecidableEqDuplicate
LeanGtk.Keyed.instDecidableEqDuplicate.decEq
LeanGtk.Keyed.instHashableValue
LeanGtk.Keyed.instReprDuplicate
LeanGtk.Keyed.instReprDuplicate.repr
LeanGtk.Keyed.keys
LeanGtk.Keyed.resolve
LeanGtk.Keyed.resolve_keep
LeanGtk.Keyed.run
```

### `LeanGtk.Tree.Lifecycle`

```text
LeanGtk.Lifecycle.Alternates
LeanGtk.Lifecycle.Alternates.enter
LeanGtk.Lifecycle.Alternates.leave
LeanGtk.Lifecycle.Alternates.nil
LeanGtk.Lifecycle.Change
LeanGtk.Lifecycle.Change.appear
LeanGtk.Lifecycle.Change.disappear
LeanGtk.Lifecycle.Event
LeanGtk.Lifecycle.Event.change
LeanGtk.Lifecycle.Event.id
LeanGtk.Lifecycle.Event.message
LeanGtk.Lifecycle.Event.mk
LeanGtk.Lifecycle.Owner
LeanGtk.Lifecycle.Owner.birth
LeanGtk.Lifecycle.Owner.id
LeanGtk.Lifecycle.Owner.mk
LeanGtk.Lifecycle.Roster
LeanGtk.Lifecycle.Roster.callbacks
LeanGtk.Lifecycle.Roster.distinct
LeanGtk.Lifecycle.Roster.ids
LeanGtk.Lifecycle.Roster.indexed
LeanGtk.Lifecycle.Roster.mk
LeanGtk.Lifecycle.Session
LeanGtk.Lifecycle.Session.births
LeanGtk.Lifecycle.Session.current
LeanGtk.Lifecycle.Session.frame
LeanGtk.Lifecycle.Session.mk
LeanGtk.Lifecycle.Ticket
LeanGtk.Lifecycle.Ticket.mk
LeanGtk.Lifecycle.Ticket.owner
LeanGtk.Lifecycle.Ticket.taskId
LeanGtk.Lifecycle.advance
LeanGtk.Lifecycle.alive
LeanGtk.Lifecycle.alive_iff
LeanGtk.Lifecycle.birth
LeanGtk.Lifecycle.birth_advance
LeanGtk.Lifecycle.deliver
LeanGtk.Lifecycle.empty
LeanGtk.Lifecycle.event
LeanGtk.Lifecycle.events
LeanGtk.Lifecycle.events_one
LeanGtk.Lifecycle.forId
LeanGtk.Lifecycle.gather
LeanGtk.Lifecycle.history
LeanGtk.Lifecycle.history_alternates
LeanGtk.Lifecycle.instDecidableEqChange
LeanGtk.Lifecycle.instDecidableEqOwner
LeanGtk.Lifecycle.instDecidableEqOwner.decEq
LeanGtk.Lifecycle.instDecidableEqTicket
LeanGtk.Lifecycle.instDecidableEqTicket.decEq
LeanGtk.Lifecycle.instHashableNodeId
LeanGtk.Lifecycle.instReprChange
LeanGtk.Lifecycle.instReprChange.repr
LeanGtk.Lifecycle.instReprEvent
LeanGtk.Lifecycle.instReprEvent.repr
LeanGtk.Lifecycle.instReprOwner
LeanGtk.Lifecycle.instReprOwner.repr
LeanGtk.Lifecycle.instReprTicket
LeanGtk.Lifecycle.instReprTicket.repr
LeanGtk.Lifecycle.invalid_forever
LeanGtk.Lifecycle.owner?
LeanGtk.Lifecycle.owner_bound
LeanGtk.Lifecycle.roster
LeanGtk.Lifecycle.step
```

### `LeanGtk.Tree.Node`

```text
LeanGtk.A11y.Role
LeanGtk.A11y.Role.button
LeanGtk.A11y.Role.checkBox
LeanGtk.A11y.Role.comboBox
LeanGtk.A11y.Role.disclosure
LeanGtk.A11y.Role.group
LeanGtk.A11y.Role.heading
LeanGtk.A11y.Role.image
LeanGtk.A11y.Role.link
LeanGtk.A11y.Role.list
LeanGtk.A11y.Role.listItem
LeanGtk.A11y.Role.menu
LeanGtk.A11y.Role.menuItem
LeanGtk.A11y.Role.progressBar
LeanGtk.A11y.Role.radioButton
LeanGtk.A11y.Role.scrollView
LeanGtk.A11y.Role.secureField
LeanGtk.A11y.Role.separator
LeanGtk.A11y.Role.slider
LeanGtk.A11y.Role.spinButton
LeanGtk.A11y.Role.staticText
LeanGtk.A11y.Role.switch
LeanGtk.A11y.Role.tab
LeanGtk.A11y.Role.tabGroup
LeanGtk.A11y.Role.textField
LeanGtk.A11y.Role.toolbar
LeanGtk.A11y.Role.window
LeanGtk.A11y.instDecidableEqRole
LeanGtk.A11y.instInhabitedRole
LeanGtk.A11y.instReprRole
LeanGtk.A11y.instReprRole.repr
LeanGtk.Adjustment
LeanGtk.Adjustment.decrement
LeanGtk.Adjustment.increment
LeanGtk.Adjustment.maximum
LeanGtk.Adjustment.minimum
LeanGtk.Adjustment.pageDown
LeanGtk.Adjustment.pageUp
LeanGtk.Adjustment.point
LeanGtk.Adjustment.wheel
LeanGtk.AnimationTrigger
LeanGtk.AnimationTrigger.animation
LeanGtk.AnimationTrigger.mk
LeanGtk.AnimationTrigger.value
LeanGtk.DragGesture
LeanGtk.DragGesture.changed
LeanGtk.DragGesture.ended
LeanGtk.DragGesture.minimumDistance
LeanGtk.DragGesture.mk
LeanGtk.DroppedFiles
LeanGtk.DroppedFiles.files
LeanGtk.DroppedFiles.mk
LeanGtk.DroppedFiles.position
LeanGtk.DroppedFiles.target
LeanGtk.EditorControl
LeanGtk.EditorControl.bidi
LeanGtk.EditorControl.layout
LeanGtk.EditorControl.mk
LeanGtk.EditorControl.paint
LeanGtk.EditorVisual
LeanGtk.EditorVisual.affinity
LeanGtk.EditorVisual.anchor
LeanGtk.EditorVisual.caret
LeanGtk.EditorVisual.mk
LeanGtk.EditorVisual.preedit
LeanGtk.EditorVisual.reflow
LeanGtk.EditorVisual.scroll
LeanGtk.EditorVisual.text
LeanGtk.Font
LeanGtk.Font.body
LeanGtk.Font.caption
LeanGtk.Font.headline
LeanGtk.Font.monospaced
LeanGtk.Font.title
LeanGtk.Handlers
LeanGtk.Handlers.drag
LeanGtk.Handlers.mk
LeanGtk.Handlers.onAdjust
LeanGtk.Handlers.onAppear
LeanGtk.Handlers.onChange
LeanGtk.Handlers.onDisappear
LeanGtk.Handlers.onDrop
LeanGtk.Handlers.onFileDrop
LeanGtk.Handlers.onHover
LeanGtk.Handlers.onResolve
LeanGtk.Handlers.onTap
LeanGtk.Handlers.secretInput
LeanGtk.Node
LeanGtk.Node.children
LeanGtk.Node.group
LeanGtk.Node.handlers
LeanGtk.Node.identity
LeanGtk.Node.identity_keyed
LeanGtk.Node.initialState
LeanGtk.Node.instInhabited
LeanGtk.Node.key
LeanGtk.Node.keyed
LeanGtk.Node.kind
LeanGtk.Node.mk
LeanGtk.Node.props
LeanGtk.Node.stateTag
LeanGtk.Node.validate
LeanGtk.NodeId
LeanGtk.NodeId.kind
LeanGtk.NodeId.mk
LeanGtk.NodeId.path
LeanGtk.NodeId.secureDefault
LeanGtk.NodeId.stateTag
LeanGtk.NodeKind
LeanGtk.NodeKind.background
LeanGtk.NodeKind.button
LeanGtk.NodeKind.custom
LeanGtk.NodeKind.environment
LeanGtk.NodeKind.forEach
LeanGtk.NodeKind.frame
LeanGtk.NodeKind.grid
LeanGtk.NodeKind.group
LeanGtk.NodeKind.hstack
LeanGtk.NodeKind.image
LeanGtk.NodeKind.overlay
LeanGtk.NodeKind.padding
LeanGtk.NodeKind.scrollView
LeanGtk.NodeKind.spacer
LeanGtk.NodeKind.stateful
LeanGtk.NodeKind.text
LeanGtk.NodeKind.textField
LeanGtk.NodeKind.vstack
LeanGtk.NodeKind.zstack
LeanGtk.NodeProps
LeanGtk.NodeProps.accessibilityLabel
LeanGtk.NodeProps.accessibilityRole
LeanGtk.NodeProps.accessibilityValue
LeanGtk.NodeProps.alignment
LeanGtk.NodeProps.animations
LeanGtk.NodeProps.background
LeanGtk.NodeProps.backgroundToken
LeanGtk.NodeProps.buttonStyle
LeanGtk.NodeProps.checked
LeanGtk.NodeProps.clipped
LeanGtk.NodeProps.disabled
LeanGtk.NodeProps.draw
LeanGtk.NodeProps.editor
LeanGtk.NodeProps.environment
LeanGtk.NodeProps.expanded
LeanGtk.NodeProps.flex
LeanGtk.NodeProps.font
LeanGtk.NodeProps.foreground
LeanGtk.NodeProps.foregroundToken
LeanGtk.NodeProps.frame
LeanGtk.NodeProps.grid
LeanGtk.NodeProps.hidden
LeanGtk.NodeProps.image
LeanGtk.NodeProps.label
LeanGtk.NodeProps.minimum
LeanGtk.NodeProps.mk
LeanGtk.NodeProps.monospacedDigits
LeanGtk.NodeProps.offset
LeanGtk.NodeProps.opacity
LeanGtk.NodeProps.padding
LeanGtk.NodeProps.spacing
LeanGtk.NodeProps.tapAnimation
LeanGtk.NodeProps.text
LeanGtk.NodeProps.tint
LeanGtk.NodeProps.transition
LeanGtk.TextDrop
LeanGtk.TextDrop.mk
LeanGtk.TextDrop.position
LeanGtk.TextDrop.source
LeanGtk.TextDrop.target
LeanGtk.TextDrop.text
LeanGtk.instDecidableEqAdjustment
LeanGtk.instDecidableEqAdjustment.decEq
LeanGtk.instDecidableEqAnimationTrigger
LeanGtk.instDecidableEqAnimationTrigger.decEq
LeanGtk.instDecidableEqDroppedFiles
LeanGtk.instDecidableEqDroppedFiles.decEq
LeanGtk.instDecidableEqEditorVisual
LeanGtk.instDecidableEqEditorVisual.decEq
LeanGtk.instDecidableEqFont
LeanGtk.instDecidableEqNodeId
LeanGtk.instDecidableEqNodeId.decEq
LeanGtk.instDecidableEqNodeKind
LeanGtk.instDecidableEqNodeKind.decEq
LeanGtk.instDecidableEqTextDrop
LeanGtk.instDecidableEqTextDrop.decEq
LeanGtk.instInhabitedFont
LeanGtk.instInhabitedHandlers
LeanGtk.instInhabitedNodeId
LeanGtk.instInhabitedNodeKind
LeanGtk.instInhabitedNodeProps
LeanGtk.instReprAdjustment
LeanGtk.instReprAdjustment.repr
LeanGtk.instReprAnimationTrigger
LeanGtk.instReprAnimationTrigger.repr
LeanGtk.instReprDroppedFiles
LeanGtk.instReprDroppedFiles.repr
LeanGtk.instReprEditorVisual
LeanGtk.instReprEditorVisual.repr
LeanGtk.instReprFont
LeanGtk.instReprFont.repr
LeanGtk.instReprNodeId
LeanGtk.instReprNodeId.repr
LeanGtk.instReprNodeKind
LeanGtk.instReprNodeKind.repr
LeanGtk.instReprTextDrop
LeanGtk.instReprTextDrop.repr
```

### `LeanGtk.Tree.Paint`

```text
LeanGtk.LaidOut.buildPaint
LeanGtk.LaidOut.paint
LeanGtk.LaidOut.paint_inactive
LeanGtk.LaidOut.paint_spec
LeanGtk.PaintNode
LeanGtk.PaintNode.children
LeanGtk.PaintNode.clips
LeanGtk.PaintNode.extent
LeanGtk.PaintNode.frame
LeanGtk.PaintNode.id
LeanGtk.PaintNode.mk
LeanGtk.PaintNode.opacity
LeanGtk.PaintNode.own
LeanGtk.PaintedTree
LeanGtk.PaintedTree.ancestor
LeanGtk.PaintedTree.contains_ink
LeanGtk.PaintedTree.contains_pixel
LeanGtk.PaintedTree.displayList
LeanGtk.PaintedTree.displayList_eq
LeanGtk.PaintedTree.group
LeanGtk.PaintedTree.inside
LeanGtk.PaintedTree.inside_ancestor
LeanGtk.PaintedTree.inside_frame
LeanGtk.PaintedTree.locate
LeanGtk.PaintedTree.mk
LeanGtk.PaintedTree.nearest_id
LeanGtk.PaintedTree.render
LeanGtk.PaintedTree.render_eq
LeanGtk.PaintedTree.root
LeanGtk.PaintedTree.visualBounds
```

### `LeanGtk.Tree.PixelStore`

```text
LeanGtk.PixelBuffer
LeanGtk.PixelBuffer.decode
LeanGtk.PixelBuffer.decode_premul
LeanGtk.PixelBuffer.indexed
LeanGtk.PixelBuffer.rgb24
LeanGtk.PixelBuffer.rgba
LeanGtk.PixelStore
LeanGtk.PixelStore.copy
LeanGtk.PixelStore.copy_get
LeanGtk.PixelStore.decode
LeanGtk.PixelStore.image
LeanGtk.PixelStore.premul
```

### `LeanGtk.Tree.Presentation`

```text
LeanGtk.LaidOut.Consistent
LeanGtk.LaidOut.Samples
LeanGtk.LaidOut.present
LeanGtk.LaidOut.present_boxes
LeanGtk.LaidOut.present_consistent
LeanGtk.LaidOut.present_id
```

### `LeanGtk.Tree.Reconcile`

```text
LeanGtk.Node.ownerAt
LeanGtk.Reconcile.Resolver
LeanGtk.Reconcile.Slot
LeanGtk.Reconcile.Slot.key
LeanGtk.Reconcile.Slot.mk
LeanGtk.Reconcile.Slot.old
LeanGtk.Reconcile.atPath
LeanGtk.Reconcile.atPath_child
LeanGtk.Reconcile.atPath_empty
LeanGtk.Reconcile.atPath_id
LeanGtk.Reconcile.atPath_locate
LeanGtk.Reconcile.atPath_shape
LeanGtk.Reconcile.atPath_state
LeanGtk.Reconcile.atPath_stateAt
LeanGtk.Reconcile.nextState
LeanGtk.Reconcile.positional
LeanGtk.Reconcile.withResolver
LeanGtk.reconcile
LeanGtk.reconcileChecked
LeanGtk.reconcile_empty
LeanGtk.reconcile_shape
LeanGtk.reconcile_stateAt
```

### `LeanGtk.Tree.Retained`

```text
LeanGtk.Node.idAt
LeanGtk.Node.locate
LeanGtk.Retained
LeanGtk.Retained.buildAt
LeanGtk.Retained.children
LeanGtk.Retained.empty
LeanGtk.Retained.handlers
LeanGtk.Retained.id
LeanGtk.Retained.initialState
LeanGtk.Retained.key
LeanGtk.Retained.kind
LeanGtk.Retained.locate
LeanGtk.Retained.mk
LeanGtk.Retained.ofNode
LeanGtk.Retained.previous
LeanGtk.Retained.prior
LeanGtk.Retained.prior_cons
LeanGtk.Retained.props
LeanGtk.Retained.shape
LeanGtk.Retained.shape_children
LeanGtk.Retained.state
LeanGtk.Retained.stateAt
LeanGtk.Retained.stateTag
LeanGtk.build
```

### `LeanGtk.Tree.Scroll`

```text
LeanGtk.Scroll.bar
LeanGtk.Scroll.barDrag
LeanGtk.Scroll.barDrag_bounds
LeanGtk.Scroll.barHit
LeanGtk.Scroll.barPaint
LeanGtk.Scroll.track
```

### `LeanGtk.Tree.State`

```text
LeanGtk.LocalMsg
LeanGtk.LocalMsg.app
LeanGtk.LocalMsg.body
LeanGtk.LocalMsg.invalid
LeanGtk.LocalMsg.set
LeanGtk.LocalState.body
LeanGtk.LocalState.dispatch
LeanGtk.LocalState.preserved
LeanGtk.LocalState.read
LeanGtk.LocalState.reset
LeanGtk.LocalState.setter
LeanGtk.LocalState.write
LeanGtk.LocalState.write_read
```

### `LeanGtk.Tree.ToLayout`

```text
LeanGtk.LaidOut
LeanGtk.LaidOut.box
LeanGtk.LaidOut.children
LeanGtk.LaidOut.clip
LeanGtk.LaidOut.env
LeanGtk.LaidOut.frame
LeanGtk.LaidOut.id
LeanGtk.LaidOut.locate
LeanGtk.LaidOut.matchesTree
LeanGtk.LaidOut.mk
LeanGtk.LaidOut.origin
LeanGtk.LaidOut.paragraph
LeanGtk.LaidOut.source
LeanGtk.LaidOut.style
LeanGtk.LaidOut.textOrigin
LeanGtk.LaidOut.visibleFrame
LeanGtk.LayoutFonts
LeanGtk.LayoutFonts.face
LeanGtk.LayoutFonts.mk
LeanGtk.LayoutFonts.single
LeanGtk.LayoutFonts.size
LeanGtk.LayoutResult
LeanGtk.LayoutResult.constraints
LeanGtk.LayoutResult.mk
LeanGtk.LayoutResult.pass
LeanGtk.LayoutResult.root
LeanGtk.MeasuredTree
LeanGtk.MeasuredTree.attach
LeanGtk.MeasuredTree.attach_geometry
LeanGtk.MeasuredTree.children
LeanGtk.MeasuredTree.control
LeanGtk.MeasuredTree.controlOffset
LeanGtk.MeasuredTree.controlParagraph
LeanGtk.MeasuredTree.control_fits
LeanGtk.MeasuredTree.control_padding
LeanGtk.MeasuredTree.control_target
LeanGtk.MeasuredTree.control_tight
LeanGtk.MeasuredTree.displace
LeanGtk.MeasuredTree.env
LeanGtk.MeasuredTree.layoutEnv
LeanGtk.MeasuredTree.mk
LeanGtk.MeasuredTree.node
LeanGtk.MeasuredTree.place
LeanGtk.MeasuredTree.place_geometry
LeanGtk.MeasuredTree.place_matches
LeanGtk.MeasuredTree.prepare
LeanGtk.MeasuredTree.source
LeanGtk.MeasuredTree.style
LeanGtk.MeasuredTree.text
LeanGtk.Retained.toLayout
LeanGtk.TreeStyle
LeanGtk.TreeStyle.buttonStyle
LeanGtk.TreeStyle.disabled
LeanGtk.TreeStyle.enter
LeanGtk.TreeStyle.font
LeanGtk.TreeStyle.foreground
LeanGtk.TreeStyle.foregroundToken
LeanGtk.TreeStyle.hidden
LeanGtk.TreeStyle.mk
LeanGtk.TreeStyle.monospacedDigits
LeanGtk.TreeStyle.tint
LeanGtk.Typography.font
LeanGtk.instInhabitedTreeStyle
```

### `LeanGtk.Tree.Transaction`

```text
LeanGtk.Transactions.Entry
LeanGtk.Transactions.Entry.lineage
LeanGtk.Transactions.Entry.mk
LeanGtk.Transactions.Entry.parents
LeanGtk.Transactions.Entry.reduceMotion
LeanGtk.Transactions.Entry.scope
LeanGtk.Transactions.Entry.values
LeanGtk.Transactions.Match
LeanGtk.Transactions.Occurs
LeanGtk.Transactions.Occurs.descend
LeanGtk.Transactions.Occurs.here
LeanGtk.Transactions.Scope
LeanGtk.Transactions.Scope.mk
LeanGtk.Transactions.Scope.owner
LeanGtk.Transactions.Scope.triggers
LeanGtk.Transactions.Snapshot
LeanGtk.Transactions.Snapshot.entries
LeanGtk.Transactions.Snapshot.exactIndex
LeanGtk.Transactions.Snapshot.index
LeanGtk.Transactions.Snapshot.lookup
LeanGtk.Transactions.Snapshot.lookup_iff
LeanGtk.Transactions.Snapshot.mk
LeanGtk.Transactions.Snapshot.reversed
LeanGtk.Transactions.attributes
LeanGtk.Transactions.compute
LeanGtk.Transactions.implicitRequest
LeanGtk.Transactions.implicit_iff
LeanGtk.Transactions.instDecidableEqEntry
LeanGtk.Transactions.instDecidableEqEntry.decEq
LeanGtk.Transactions.instDecidableEqScope
LeanGtk.Transactions.instDecidableEqScope.decEq
LeanGtk.Transactions.instHashableNodeId
LeanGtk.Transactions.instReprEntry
LeanGtk.Transactions.instReprEntry.repr
LeanGtk.Transactions.instReprScope
LeanGtk.Transactions.instReprScope.repr
LeanGtk.Transactions.mem_compute
LeanGtk.Transactions.read
LeanGtk.Transactions.requested
LeanGtk.Transactions.slots
LeanGtk.Transactions.snapshot
LeanGtk.Transactions.snapshot_entries
LeanGtk.Transactions.transaction
```

### `LeanGtk.Tree.Transition`

```text
LeanGtk.Transitions.Ghost
LeanGtk.Transitions.Ghost.ancestorAlpha
LeanGtk.Transitions.Ghost.base
LeanGtk.Transitions.Ghost.clip
LeanGtk.Transitions.Ghost.draw
LeanGtk.Transitions.Ghost.drawing
LeanGtk.Transitions.Ghost.expired
LeanGtk.Transitions.Ghost.mk
LeanGtk.Transitions.Ghost.motion
LeanGtk.Transitions.Ghost.scale
LeanGtk.Transitions.Incoming
LeanGtk.Transitions.Incoming.lineage
LeanGtk.Transitions.Incoming.mk
LeanGtk.Transitions.Incoming.motion
LeanGtk.Transitions.Incoming.owner
LeanGtk.Transitions.Motion
LeanGtk.Transitions.Motion.effect
LeanGtk.Transitions.Motion.mk
LeanGtk.Transitions.Motion.pose
LeanGtk.Transitions.Motion.rtl
LeanGtk.Transitions.Motion.timeline
LeanGtk.Transitions.Source
LeanGtk.Transitions.Source.clip
LeanGtk.Transitions.Source.insertion
LeanGtk.Transitions.Source.mk
LeanGtk.Transitions.Source.painted
LeanGtk.Transitions.Source.root
LeanGtk.Transitions.Source.scale
LeanGtk.Transitions.Source.snapshot
LeanGtk.Transitions.State
LeanGtk.Transitions.State.active
LeanGtk.Transitions.State.advance
LeanGtk.Transitions.State.capture
LeanGtk.Transitions.State.checked
LeanGtk.Transitions.State.checked_bound
LeanGtk.Transitions.State.ghosts
LeanGtk.Transitions.State.incoming
LeanGtk.Transitions.State.live
LeanGtk.Transitions.State.live_id
LeanGtk.Transitions.State.live_without_ghosts
LeanGtk.Transitions.State.mem_advance
LeanGtk.Transitions.State.mk
LeanGtk.Transitions.State.paint
LeanGtk.Transitions.State.paint_expired
LeanGtk.Transitions.State.samples
LeanGtk.Transitions.insertions
LeanGtk.Transitions.instHashableNodeId
LeanGtk.Transitions.schedule
LeanGtk.Transitions.source
LeanGtk.Transitions.survives
LeanGtk.Transitions.update
LeanGtk.Transitions.update_bound
LeanGtk.Transitions.update_reduced
```

### `LeanGtk.View.Animation`

```text
LeanGtk.AnimatedAction
LeanGtk.AnimatedAction.animation
LeanGtk.AnimatedAction.message
LeanGtk.AnimatedAction.mk
LeanGtk.AnimationTrigger.changed
LeanGtk.AnimationTrigger.changed_iff
LeanGtk.Node.mapMessages_animation
LeanGtk.Node.withTap
LeanGtk.Node.withTap_plain
LeanGtk.Reconcile.atPath_animation
LeanGtk.TapAction
LeanGtk.TapAction.animation
LeanGtk.TapAction.message
LeanGtk.TapAction.mk
LeanGtk.ViewM.animation
LeanGtk.instTapAction
LeanGtk.instTapActionAnimatedAction
LeanGtk.withAnimation
```

### `LeanGtk.View.Basic`

```text
LeanGtk.Group
LeanGtk.View
LeanGtk.ViewM
LeanGtk.ViewM.checked
LeanGtk.ViewM.emit
LeanGtk.ViewM.mapNodes
LeanGtk.ViewM.mk
LeanGtk.ViewM.nodes
LeanGtk.ViewM.nodes_mapNodes
LeanGtk.ViewM.one
LeanGtk.ViewM.one_emit
LeanGtk.ViewM.run
LeanGtk.instMonadViewM
```

### `LeanGtk.View.Binding`

```text
LeanGtk.Binding
LeanGtk.Binding.Checked
LeanGtk.Binding.Iso
LeanGtk.Binding.Iso.forward
LeanGtk.Binding.Iso.inverse
LeanGtk.Binding.Iso.left
LeanGtk.Binding.Iso.lens
LeanGtk.Binding.Iso.mk
LeanGtk.Binding.Iso.right
LeanGtk.Binding.LawfulChecked
LeanGtk.Binding.LawfulChecked.get_set
LeanGtk.Binding.LawfulChecked.lens
LeanGtk.Binding.LawfulChecked.mk
LeanGtk.Binding.LawfulChecked.set_get
LeanGtk.Binding.LawfulChecked.set_set
LeanGtk.Binding.Present
LeanGtk.Binding.current?
LeanGtk.Binding.field
LeanGtk.Binding.get
LeanGtk.Binding.index
LeanGtk.Binding.instLawfulLensLens
LeanGtk.Binding.instLawfulLensLensOfLens
LeanGtk.Binding.instLawfulLensPresentLens
LeanGtk.Binding.lawful_field
LeanGtk.Binding.lawful_index
LeanGtk.Binding.lawful_map
LeanGtk.Binding.lawful_some
LeanGtk.Binding.lens
LeanGtk.Binding.lens_field
LeanGtk.Binding.lens_ofLens
LeanGtk.Binding.map
LeanGtk.Binding.mk
LeanGtk.Binding.ofLens
LeanGtk.Binding.read?
LeanGtk.Binding.read_index
LeanGtk.Binding.read_some
LeanGtk.Binding.set
LeanGtk.Binding.some
LeanGtk.Binding.write
LeanGtk.Binding.write_missing
LeanGtk.Update
```

### `LeanGtk.View.Builder`

```text
LeanGtk.HStack
LeanGtk.ScrollView
LeanGtk.VStack
LeanGtk.View.Grid
LeanGtk.ZStack
```

### `LeanGtk.View.DragDrop`

```text
LeanGtk.Node.mapMessages_onDrop
LeanGtk.Node.mapMessages_onFileDrop
LeanGtk.Reconcile.atPath_onDrop
LeanGtk.Reconcile.atPath_onFileDrop
LeanGtk.View.onDrop
LeanGtk.View.onDropFiles
LeanGtk.View.onDropText
LeanGtk.View.onFileDrop
LeanGtk.ViewM.onDrop
LeanGtk.ViewM.onDropFiles
LeanGtk.ViewM.onDropText
LeanGtk.ViewM.onFileDrop
```

### `LeanGtk.View.Environment`

```text
LeanGtk.Node.environment
LeanGtk.Node.environment_enter
LeanGtk.ViewM.environment
LeanGtk.ViewM.environment_read
```

### `LeanGtk.View.ForEach`

```text
LeanGtk.ForEach
```

### `LeanGtk.View.Gesture`

```text
LeanGtk.Drag.onChanged
LeanGtk.DragGesture.onEnded
LeanGtk.Node.mapMessages_drag
LeanGtk.Reconcile.atPath_drag
LeanGtk.View.gesture
LeanGtk.ViewM.gesture
```

### `LeanGtk.View.Macros`

```text
LeanGtk.Binding.ofField
```

### `LeanGtk.View.Map`

```text
LeanGtk.DragGesture.map
LeanGtk.Handlers.mapMessages
LeanGtk.Handlers.mapMessages_comp
LeanGtk.Handlers.mapMessages_id
LeanGtk.Node.mapMessages
LeanGtk.Node.mapMessages_comp
LeanGtk.Node.mapMessages_eq
LeanGtk.Node.mapMessages_id
LeanGtk.View.map
LeanGtk.View.map_comp
LeanGtk.View.map_id
LeanGtk.View.map_nodes
```

### `LeanGtk.View.Memo`

```text
LeanGtk.Memo
LeanGtk.Memo.append
LeanGtk.Memo.checked_eq
LeanGtk.Memo.hit
LeanGtk.Memo.key
LeanGtk.Memo.lookup
LeanGtk.Memo.mk
LeanGtk.Memo.nodes
LeanGtk.Memo.nodes_eq
LeanGtk.Memo.one_eq
LeanGtk.Memo.retained_eq
LeanGtk.Memo.valid
LeanGtk.Memo.view
LeanGtk.memo
```

### `LeanGtk.View.Modifiers`

```text
LeanGtk.ViewM.accessibilityLabel
LeanGtk.ViewM.background
LeanGtk.ViewM.backgroundView
LeanGtk.ViewM.clipped
LeanGtk.ViewM.disabled
LeanGtk.ViewM.font
LeanGtk.ViewM.foreground
LeanGtk.ViewM.frame
LeanGtk.ViewM.hidden
LeanGtk.ViewM.id
LeanGtk.ViewM.insets
LeanGtk.ViewM.monospacedDigits
LeanGtk.ViewM.onHover
LeanGtk.ViewM.onTap
LeanGtk.ViewM.opacity
LeanGtk.ViewM.overlay
LeanGtk.ViewM.padding
```

### `LeanGtk.View.Offset`

```text
LeanGtk.Node.mapMessages_offset
LeanGtk.Reconcile.atPath_offset
LeanGtk.View.offset
LeanGtk.ViewM.offset
```

### `LeanGtk.View.Primitives`

```text
LeanGtk.Button
LeanGtk.Text
LeanGtk.TextField
LeanGtk.View.Image
LeanGtk.View.Spacer
```

### `LeanGtk.View.Stateful`

```text
LeanGtk.LocalState.render
LeanGtk.LocalState.render_state
LeanGtk.View.withLocalState
LeanGtk.stateful
LeanGtk.stateful_body
```

### `LeanGtk.View.Theme`

```text
LeanGtk.Env.theme
LeanGtk.Env.theme_withTheme
LeanGtk.Env.withTheme
LeanGtk.TextLeaf.scaled_fontSize
LeanGtk.Theme.colorScheme
LeanGtk.Theme.contrast
LeanGtk.ViewM.buttonStyle
LeanGtk.ViewM.theme
LeanGtk.ViewM.theme_read
LeanGtk.ViewM.tint
```

### `LeanGtk.View.Transition`

```text
LeanGtk.Node.mapMessages_transition
LeanGtk.Reconcile.atPath_transition
LeanGtk.View.transition
LeanGtk.ViewM.transition
LeanGtk.«term_|>.combined_»
```

### `LeanGtk.Widgets.Alert`

```text
LeanGtk.Alert
LeanGtk.Alert.Action
LeanGtk.Alert.Action.destructive
LeanGtk.Alert.Action.enabled
LeanGtk.Alert.Action.message
LeanGtk.Alert.Action.mk
LeanGtk.Alert.Action.title
LeanGtk.Alert.primary
LeanGtk.ConfirmationDialog
```

### `LeanGtk.Widgets.Button`

```text
LeanGtk.Button.destructive
LeanGtk.Button.plain
LeanGtk.Button.prominent
LeanGtk.Button.standard
LeanGtk.Button.styled
LeanGtk.Button.styled_node
LeanGtk.Button.title
LeanGtk.Button.title_named
LeanGtk.IconButton
LeanGtk.IconButton.semantics
```

### `LeanGtk.Widgets.Canvas`

```text
LeanGtk.Canvas
LeanGtk.Canvas.place
LeanGtk.Canvas.render_outside
```

### `LeanGtk.Widgets.ContentOverlay`

```text
LeanGtk.ContentOverlay
LeanGtk.ContentOverlay.Mark
LeanGtk.ContentOverlay.Mark.bands
LeanGtk.ContentOverlay.Mark.draw
LeanGtk.ContentOverlay.Mark.highlight
LeanGtk.ContentOverlay.Mark.ink
LeanGtk.ContentOverlay.Mark.note
LeanGtk.ContentOverlay.Note
LeanGtk.ContentOverlay.Note.anchor
LeanGtk.ContentOverlay.Note.drawing
LeanGtk.ContentOverlay.Note.id
LeanGtk.ContentOverlay.Note.mk
LeanGtk.ContentOverlay.Note.size
LeanGtk.ContentOverlay.Placement
LeanGtk.ContentOverlay.Placement.clip
LeanGtk.ContentOverlay.Placement.density
LeanGtk.ContentOverlay.Placement.draw
LeanGtk.ContentOverlay.Placement.mk
LeanGtk.ContentOverlay.Placement.nonsingular
LeanGtk.ContentOverlay.Placement.noteAt
LeanGtk.ContentOverlay.Placement.origin
LeanGtk.ContentOverlay.Placement.toContent
LeanGtk.ContentOverlay.Placement.toScreen
LeanGtk.ContentOverlay.Placement.transform
LeanGtk.ContentOverlay.placement
```

### `LeanGtk.Widgets.ControlState`

```text
LeanGtk.ControlState.disabled_colors
LeanGtk.ControlState.idle_colors
```

### `LeanGtk.Widgets.Disclosure`

```text
LeanGtk.DisclosureGroup
LeanGtk.DisclosureGroup.collapsed
LeanGtk.DisclosureGroup.header
LeanGtk.DisclosureGroup.snapshot
LeanGtk.OutlineGroup
LeanGtk.OutlineGroup.row
LeanGtk.OutlineGroup.rows
LeanGtk.OutlineNode
LeanGtk.OutlineNode.children
LeanGtk.OutlineNode.mk
LeanGtk.OutlineNode.value
```

### `LeanGtk.Widgets.Divider`

```text
LeanGtk.Divider
LeanGtk.DividerAxis
LeanGtk.DividerAxis.horizontal
LeanGtk.DividerAxis.vertical
LeanGtk.instDecidableEqDividerAxis
LeanGtk.instInhabitedDividerAxis
LeanGtk.instReprDividerAxis
LeanGtk.instReprDividerAxis.repr
```

### `LeanGtk.Widgets.FileChooser`

```text
LeanGtk.FileChooser.Action
LeanGtk.FileChooser.Action.cancel
LeanGtk.FileChooser.Action.confirm
LeanGtk.FileChooser.Action.edit
LeanGtk.FileChooser.Action.parent
LeanGtk.FileChooser.Action.retry
LeanGtk.FileChooser.Action.select
LeanGtk.FileChooser.Entry
LeanGtk.FileChooser.Entry.kind
LeanGtk.FileChooser.Entry.mk
LeanGtk.FileChooser.Entry.name
LeanGtk.FileChooser.Kind
LeanGtk.FileChooser.Kind.directory
LeanGtk.FileChooser.Kind.file
LeanGtk.FileChooser.Listing
LeanGtk.FileChooser.Listing.failed
LeanGtk.FileChooser.Listing.loading
LeanGtk.FileChooser.Listing.ready
LeanGtk.FileChooser.Model
LeanGtk.FileChooser.Model.accept
LeanGtk.FileChooser.Model.canConfirm
LeanGtk.FileChooser.Model.canGoUp
LeanGtk.FileChooser.Model.directoriesOnly
LeanGtk.FileChooser.Model.directory
LeanGtk.FileChooser.Model.listing
LeanGtk.FileChooser.Model.mk
LeanGtk.FileChooser.Model.name
LeanGtk.FileChooser.Model.save
LeanGtk.FileChooser.Model.title
LeanGtk.FileChooser.instDecidableEqAction
LeanGtk.FileChooser.instDecidableEqAction.decEq
LeanGtk.FileChooser.instDecidableEqEntry
LeanGtk.FileChooser.instDecidableEqEntry.decEq
LeanGtk.FileChooser.instDecidableEqKind
LeanGtk.FileChooser.instDecidableEqListing
LeanGtk.FileChooser.instDecidableEqListing.decEq
LeanGtk.FileChooser.instReprAction
LeanGtk.FileChooser.instReprAction.repr
LeanGtk.FileChooser.instReprEntry
LeanGtk.FileChooser.instReprEntry.repr
LeanGtk.FileChooser.instReprKind
LeanGtk.FileChooser.instReprKind.repr
LeanGtk.FileChooser.instReprListing
LeanGtk.FileChooser.instReprListing.repr
LeanGtk.FileChooser.view
```

### `LeanGtk.Widgets.FindBar`

```text
LeanGtk.FindBar
LeanGtk.FindBar.Action
LeanGtk.FindBar.Action.change
LeanGtk.FindBar.Action.close
LeanGtk.FindBar.Action.matchCase
LeanGtk.FindBar.Action.next
LeanGtk.FindBar.Action.open
LeanGtk.FindBar.Action.previous
LeanGtk.FindBar.Action.refresh
LeanGtk.FindBar.Highlight
LeanGtk.FindBar.Highlight.box
LeanGtk.FindBar.Highlight.hit
LeanGtk.FindBar.Highlight.mk
LeanGtk.FindBar.State
LeanGtk.FindBar.State.current
LeanGtk.FindBar.State.editor
LeanGtk.FindBar.State.highlights
LeanGtk.FindBar.State.index
LeanGtk.FindBar.State.mk
LeanGtk.FindBar.State.paint
LeanGtk.FindBar.State.results
LeanGtk.FindBar.State.reveal
LeanGtk.FindBar.State.status
LeanGtk.FindBar.State.update
LeanGtk.FindBar.State.visible
LeanGtk.FindBar.Style
LeanGtk.FindBar.Style.current
LeanGtk.FindBar.Style.mk
LeanGtk.FindBar.Style.other
LeanGtk.FindBar.instDecidableEqAction
LeanGtk.FindBar.instDecidableEqAction.decEq
LeanGtk.FindBar.instDecidableEqHighlight
LeanGtk.FindBar.instDecidableEqHighlight.decEq
LeanGtk.FindBar.instReprAction
LeanGtk.FindBar.instReprAction.repr
LeanGtk.FindBar.instReprHighlight
LeanGtk.FindBar.instReprHighlight.repr
LeanGtk.FindBar.overlay
LeanGtk.FindBar.start
```

### `LeanGtk.Widgets.Form`

```text
LeanGtk.Form
LeanGtk.Form.entry
LeanGtk.Form.keys
LeanGtk.Section
```

### `LeanGtk.Widgets.Icon`

```text
LeanGtk.Icon
LeanGtk.Symbol.draw
```

### `LeanGtk.Widgets.Image`

```text
LeanGtk.Image.fitted
LeanGtk.Image.placement
LeanGtk.ImageSizing
LeanGtk.ImageSizing.fill
LeanGtk.ImageSizing.fit
LeanGtk.ImageSizing.stretch
LeanGtk.instDecidableEqImageSizing
LeanGtk.instInhabitedImageSizing
LeanGtk.instReprImageSizing
LeanGtk.instReprImageSizing.repr
```

### `LeanGtk.Widgets.Layer`

```text
LeanGtk.Layer
LeanGtk.Layer.frame
LeanGtk.Layer.hit
LeanGtk.Layer.hit_split
LeanGtk.Layer.popover
LeanGtk.Layer.stack
LeanGtk.Layer.targets
LeanGtk.Layer.tooltip
```

### `LeanGtk.Widgets.Lazy`

```text
LeanGtk.LazyGrid
LeanGtk.LazyRows.Layout
LeanGtk.LazyRows.Layout.band
LeanGtk.LazyRows.Layout.cols
LeanGtk.LazyRows.Layout.columns
LeanGtk.LazyRows.Layout.count
LeanGtk.LazyRows.Layout.draw
LeanGtk.LazyRows.Layout.draw_eq
LeanGtk.LazyRows.Layout.eager
LeanGtk.LazyRows.Layout.first
LeanGtk.LazyRows.Layout.frame
LeanGtk.LazyRows.Layout.mk
LeanGtk.LazyRows.Layout.offset
LeanGtk.LazyRows.Layout.pitch
LeanGtk.LazyRows.Layout.row
LeanGtk.LazyRows.Layout.rows
LeanGtk.LazyRows.Layout.scroll
LeanGtk.LazyRows.Layout.stop
LeanGtk.LazyRows.Layout.stride
LeanGtk.LazyRows.Layout.top
LeanGtk.LazyRows.Layout.visible
LeanGtk.LazyRows.Painter
LeanGtk.LazyVStack
```

### `LeanGtk.Widgets.List`

```text
LeanGtk.ListRow
LeanGtk.ListView
LeanGtk.ListView.rows
LeanGtk.ListView.rows_eq
LeanGtk.ListView.selectable
LeanGtk.View.List
```

### `LeanGtk.Widgets.Menu`

```text
LeanGtk.ContextMenu
LeanGtk.Menu
LeanGtk.Menu.Item
LeanGtk.Menu.Item.enabled
LeanGtk.Menu.Item.key
LeanGtk.Menu.Item.message
LeanGtk.Menu.Item.mk
LeanGtk.Menu.Item.node
LeanGtk.Menu.Item.shortcut
LeanGtk.Menu.Item.title
LeanGtk.Menu.hint
```

### `LeanGtk.Widgets.MenuBar`

```text
LeanGtk.MenuBar
LeanGtk.MenuBar.Group
LeanGtk.MenuBar.Group.items
LeanGtk.MenuBar.Group.key
LeanGtk.MenuBar.Group.mk
LeanGtk.MenuBar.Group.title
LeanGtk.MenuBar.heading
LeanGtk.MenuBar.popup
```

### `LeanGtk.Widgets.Navigation`

```text
LeanGtk.NavigationLink
LeanGtk.NavigationStack
LeanGtk.NavigationStack.pop_push
```

### `LeanGtk.Widgets.Picker`

```text
LeanGtk.Picker
LeanGtk.Picker.choice_at
LeanGtk.Picker.choices
LeanGtk.Picker.exclusive
LeanGtk.Picker.selected
LeanGtk.Picker.selected_iff
LeanGtk.PickerStyle
LeanGtk.PickerStyle.inline
LeanGtk.PickerStyle.segmented
LeanGtk.instDecidableEqPickerStyle
LeanGtk.instInhabitedPickerStyle
LeanGtk.instReprPickerStyle
LeanGtk.instReprPickerStyle.repr
```

### `LeanGtk.Widgets.PixelView`

```text
LeanGtk.PixelScaling
LeanGtk.PixelScaling.integerNearest
LeanGtk.PixelScaling.letterboxNearest
LeanGtk.PixelScaling.nearest
LeanGtk.PixelView
LeanGtk.PixelView.checked
LeanGtk.PixelView.draw
LeanGtk.PixelView.ofImage
LeanGtk.PixelView.ofStore
LeanGtk.instDecidableEqPixelScaling
LeanGtk.instInhabitedPixelScaling
LeanGtk.instReprPixelScaling
LeanGtk.instReprPixelScaling.repr
```

### `LeanGtk.Widgets.Progress`

```text
LeanGtk.Gauge
LeanGtk.ProgressView
LeanGtk.ProgressView.fraction
LeanGtk.ProgressView.fraction_bounds
```

### `LeanGtk.Widgets.ScrollView`

```text
LeanGtk.ScrollView.named
LeanGtk.ScrollView.named_children
LeanGtk.ScrollView.reveal
LeanGtk.ScrollView.reveal_visible
```

### `LeanGtk.Widgets.Scrollbar`

```text
LeanGtk.Scrollbar
LeanGtk.Scrollbar.adjust
LeanGtk.Scrollbar.down
LeanGtk.Scrollbar.wheel
```

### `LeanGtk.Widgets.SecureField`

```text
LeanGtk.SecureField
LeanGtk.SecureField.debug
LeanGtk.SecureField.initial
LeanGtk.SecureField.masked
LeanGtk.SecureField.observe
```

### `LeanGtk.Widgets.Sheet`

```text
LeanGtk.Sheet
LeanGtk.Sheet.focusable
LeanGtk.Sheet.front
LeanGtk.Sheet.scope
```

### `LeanGtk.Widgets.Slider`

```text
LeanGtk.Adjustment.steps
LeanGtk.Slider
LeanGtk.Slider.Range
LeanGtk.Slider.Range.adjust
LeanGtk.Slider.Range.adjust_bounds
LeanGtk.Slider.Range.clamp
LeanGtk.Slider.Range.fraction
LeanGtk.Slider.Range.high
LeanGtk.Slider.Range.low
LeanGtk.Slider.Range.mk
LeanGtk.Slider.Range.ordered
LeanGtk.Slider.Range.positive
LeanGtk.Slider.Range.step
LeanGtk.Slider.range
```

### `LeanGtk.Widgets.SplitView`

```text
LeanGtk.NavigationSplitView
LeanGtk.NavigationSplitView.Panes
LeanGtk.NavigationSplitView.Panes.detail
LeanGtk.NavigationSplitView.Panes.mk
LeanGtk.NavigationSplitView.Panes.sidebar
LeanGtk.NavigationSplitView.instDecidableEqPanes
LeanGtk.NavigationSplitView.instDecidableEqPanes.decEq
LeanGtk.NavigationSplitView.instReprPanes
LeanGtk.NavigationSplitView.instReprPanes.repr
LeanGtk.NavigationSplitView.panes
LeanGtk.NavigationSplitView.widths
```

### `LeanGtk.Widgets.Stepper`

```text
LeanGtk.Stepper
LeanGtk.Stepper.adjust
```

### `LeanGtk.Widgets.TabView`

```text
LeanGtk.TabView
```

### `LeanGtk.Widgets.Text`

```text
LeanGtk.Chip
LeanGtk.Label
LeanGtk.Link
LeanGtk.Link.named
```

### `LeanGtk.Widgets.TextEditor`

```text
LeanGtk.TextEditor
LeanGtk.TextEditor.Style
LeanGtk.TextEditor.Style.mk
LeanGtk.TextEditor.Style.selection
LeanGtk.TextEditor.Style.showCaret
LeanGtk.TextEditor.draw
LeanGtk.TextEditor.editable
LeanGtk.TextEditor.paint
LeanGtk.TextEditor.point
LeanGtk.TextEditor.retained
```

### `LeanGtk.Widgets.TextField`

```text
LeanGtk.TextField.Action
LeanGtk.TextField.Action.copy
LeanGtk.TextField.Action.cut
LeanGtk.TextField.Action.paste
LeanGtk.TextField.copy
LeanGtk.TextField.copy_empty
LeanGtk.TextField.copy_secret
LeanGtk.TextField.cut
LeanGtk.TextField.cut_secret
LeanGtk.TextField.insert
LeanGtk.TextField.insert_text
LeanGtk.TextField.instDecidableEqAction
LeanGtk.TextField.instReprAction
LeanGtk.TextField.instReprAction.repr
LeanGtk.TextField.paste
LeanGtk.TextField.shortcut
LeanGtk.TextField.singleLine
LeanGtk.TextField.singleLine_change
```

### `LeanGtk.Widgets.TextSelection`

```text
LeanGtk.TextSelection.bindings
LeanGtk.TextSelection.handler
LeanGtk.ViewM.selectable
```

### `LeanGtk.Widgets.TileCache`

```text
LeanGtk.TileCache.Entry
LeanGtk.TileCache.Entry.image
LeanGtk.TileCache.Entry.mk
LeanGtk.TileCache.Entry.request
LeanGtk.TileCache.Key
LeanGtk.TileCache.Key.col
LeanGtk.TileCache.Key.mk
LeanGtk.TileCache.Key.page
LeanGtk.TileCache.Key.row
LeanGtk.TileCache.Request
LeanGtk.TileCache.Request.generation
LeanGtk.TileCache.Request.height
LeanGtk.TileCache.Request.key
LeanGtk.TileCache.Request.mk
LeanGtk.TileCache.Request.serial
LeanGtk.TileCache.Request.width
LeanGtk.TileCache.State
LeanGtk.TileCache.State.byteBound
LeanGtk.TileCache.State.cancel
LeanGtk.TileCache.State.countBound
LeanGtk.TileCache.State.entries
LeanGtk.TileCache.State.generation
LeanGtk.TileCache.State.invalidate
LeanGtk.TileCache.State.lookup
LeanGtk.TileCache.State.pending
LeanGtk.TileCache.State.pendingBound
LeanGtk.TileCache.State.receive
LeanGtk.TileCache.State.request
LeanGtk.TileCache.bytes
LeanGtk.TileCache.empty
LeanGtk.TileCache.instDecidableEqKey
LeanGtk.TileCache.instDecidableEqKey.decEq
LeanGtk.TileCache.instDecidableEqRequest
LeanGtk.TileCache.instDecidableEqRequest.decEq
LeanGtk.TileCache.instReprKey
LeanGtk.TileCache.instReprKey.repr
LeanGtk.TileCache.instReprRequest
LeanGtk.TileCache.instReprRequest.repr
LeanGtk.TileCache.side
```

### `LeanGtk.Widgets.TiledCanvas`

```text
LeanGtk.TiledCanvas
LeanGtk.TiledCanvas.Job
LeanGtk.TiledCanvas.Job.density
LeanGtk.TiledCanvas.Job.mk
LeanGtk.TiledCanvas.Job.request
LeanGtk.TiledCanvas.Job.revision
LeanGtk.TiledCanvas.Layout
LeanGtk.TiledCanvas.Layout.clamped
LeanGtk.TiledCanvas.Layout.content
LeanGtk.TiledCanvas.Layout.density
LeanGtk.TiledCanvas.Layout.mk
LeanGtk.TiledCanvas.Layout.offset
LeanGtk.TiledCanvas.Layout.page
LeanGtk.TiledCanvas.Layout.pan
LeanGtk.TiledCanvas.Layout.revision
LeanGtk.TiledCanvas.Layout.scale
LeanGtk.TiledCanvas.Layout.viewport
LeanGtk.TiledCanvas.Layout.visible
LeanGtk.TiledCanvas.Layout.zoom
LeanGtk.TiledCanvas.Layout.zoomAt
LeanGtk.TiledCanvas.State
LeanGtk.TiledCanvas.State.cache
LeanGtk.TiledCanvas.State.cancel
LeanGtk.TiledCanvas.State.layout
LeanGtk.TiledCanvas.State.painter
LeanGtk.TiledCanvas.State.receive
LeanGtk.TiledCanvas.State.tiles
LeanGtk.TiledCanvas.State.update
LeanGtk.TiledCanvas.Tile
LeanGtk.TiledCanvas.Tile.height
LeanGtk.TiledCanvas.Tile.key
LeanGtk.TiledCanvas.Tile.mk
LeanGtk.TiledCanvas.Tile.origin
LeanGtk.TiledCanvas.Tile.width
LeanGtk.TiledCanvas.instDecidableEqJob
LeanGtk.TiledCanvas.instDecidableEqJob.decEq
LeanGtk.TiledCanvas.instDecidableEqTile
LeanGtk.TiledCanvas.instDecidableEqTile.decEq
LeanGtk.TiledCanvas.instReprJob
LeanGtk.TiledCanvas.instReprJob.repr
LeanGtk.TiledCanvas.instReprTile
LeanGtk.TiledCanvas.instReprTile.repr
LeanGtk.TiledCanvas.start
```

### `LeanGtk.Widgets.Toggle`

```text
LeanGtk.Checkbox
LeanGtk.Checkbox.snapshot
LeanGtk.RadioGroup
LeanGtk.RadioGroup.selected
LeanGtk.Toggle
LeanGtk.Toggle.snapshot
```

### `LeanGtk.Widgets.Toolbar`

```text
LeanGtk.Toolbar
LeanGtk.Toolbar.Measured
LeanGtk.Toolbar.Measured.count
LeanGtk.Toolbar.Measured.items
LeanGtk.Toolbar.Measured.mk
LeanGtk.Toolbar.Measured.more
LeanGtk.Toolbar.Measured.overflow
LeanGtk.Toolbar.Measured.partition
LeanGtk.Toolbar.Measured.visible
LeanGtk.Toolbar.measure
LeanGtk.Toolbar.popup
LeanGtk.Toolbar.window
```

### `LeanGtk.Widgets.Tooltip`

```text
LeanGtk.Tooltip.State
LeanGtk.Tooltip.State.advance
LeanGtk.Tooltip.State.handle
LeanGtk.Tooltip.State.hover
LeanGtk.Tooltip.State.layer
LeanGtk.Tooltip.State.mk
LeanGtk.Tooltip.State.now
LeanGtk.Tooltip.State.visible
LeanGtk.Tooltip.State.visible_live
LeanGtk.Tooltip.State.visit
LeanGtk.Tooltip.State.wakeAt
LeanGtk.Tooltip.State.wake_future
LeanGtk.Tooltip.Target
LeanGtk.Tooltip.Target.anchor
LeanGtk.Tooltip.Target.gap
LeanGtk.Tooltip.Target.id
LeanGtk.Tooltip.Target.key
LeanGtk.Tooltip.Target.mk
LeanGtk.Tooltip.Target.side
LeanGtk.Tooltip.Target.size
LeanGtk.Tooltip.Target.title
LeanGtk.Tooltip.Timing
LeanGtk.Tooltip.Timing.delay
LeanGtk.Tooltip.Timing.duration
LeanGtk.Tooltip.Timing.mk
LeanGtk.Tooltip.Visit
LeanGtk.Tooltip.Visit.expires
LeanGtk.Tooltip.Visit.mk
LeanGtk.Tooltip.Visit.opens
LeanGtk.Tooltip.Visit.owner
LeanGtk.Tooltip.Visit.target
LeanGtk.Tooltip.instDecidableEqState
LeanGtk.Tooltip.instDecidableEqState.decEq
LeanGtk.Tooltip.instDecidableEqTarget
LeanGtk.Tooltip.instDecidableEqTarget.decEq
LeanGtk.Tooltip.instDecidableEqTiming
LeanGtk.Tooltip.instDecidableEqTiming.decEq
LeanGtk.Tooltip.instDecidableEqVisit
LeanGtk.Tooltip.instDecidableEqVisit.decEq
LeanGtk.Tooltip.instReprState
LeanGtk.Tooltip.instReprState.repr
LeanGtk.Tooltip.instReprTarget
LeanGtk.Tooltip.instReprTarget.repr
LeanGtk.Tooltip.instReprTiming
LeanGtk.Tooltip.instReprTiming.repr
LeanGtk.Tooltip.instReprVisit
LeanGtk.Tooltip.instReprVisit.repr
```

### `LeanGtk.Widgets.WindowChrome`

```text
LeanGtk.StatusLine
LeanGtk.WindowChrome
LeanGtk.WindowChrome.bars
LeanGtk.WindowChrome.body
LeanGtk.WindowChrome.body_ink
LeanGtk.WindowChrome.composite
LeanGtk.WindowChrome.composite_strip
LeanGtk.WindowChrome.excludes_body
LeanGtk.WindowChrome.fullScreen
LeanGtk.WindowChrome.hit
LeanGtk.WindowChrome.hit_strip
LeanGtk.WindowChrome.identity
LeanGtk.WindowChrome.mk
LeanGtk.WindowChrome.separate
LeanGtk.WindowChrome.size
LeanGtk.WindowChrome.status
LeanGtk.WindowChrome.statusFrame
LeanGtk.WindowChrome.status_separate
LeanGtk.WindowChrome.strip
LeanGtk.WindowChrome.view
LeanGtk.instDecidableEqWindowChrome
LeanGtk.instDecidableEqWindowChrome.decEq
LeanGtk.instReprWindowChrome
LeanGtk.instReprWindowChrome.repr
```

### `LeanGtk.Widgets.WindowControls`

```text
LeanGtk.WindowControls
LeanGtk.WindowControls.Action
LeanGtk.WindowControls.Action.close
LeanGtk.WindowControls.Action.maximize
LeanGtk.WindowControls.Action.minimize
LeanGtk.WindowControls.Action.restore
LeanGtk.WindowControls.actions
LeanGtk.WindowControls.actions_hidden
LeanGtk.WindowControls.bar
LeanGtk.WindowControls.body
LeanGtk.WindowControls.canMaximize
LeanGtk.WindowControls.canMinimize
LeanGtk.WindowControls.dragRegion
LeanGtk.WindowControls.fullscreen
LeanGtk.WindowControls.instDecidableEqAction
LeanGtk.WindowControls.instReprAction
LeanGtk.WindowControls.instReprAction.repr
LeanGtk.WindowControls.maximized
LeanGtk.WindowControls.mk
LeanGtk.WindowControls.separate
LeanGtk.WindowControls.serverDecorated
LeanGtk.WindowControls.size
LeanGtk.WindowControls.view
LeanGtk.instDecidableEqWindowControls
LeanGtk.instDecidableEqWindowControls.decEq
LeanGtk.instReprWindowControls
LeanGtk.instReprWindowControls.repr
```
