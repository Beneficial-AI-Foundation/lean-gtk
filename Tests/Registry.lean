import Tests.Kit.Suite
import Tests.Smoke
import Tests.KitTests
import Tests.Core.Numbers
import Tests.Core.Bytes
import Tests.Core.Storable
import Tests.Core.Geometry
import Tests.Core.Affine
import Tests.Graphics.Composite
import Tests.Graphics.Surface
import Tests.Graphics.Flatten
import Tests.Graphics.Png
import Tests.Graphics.Coverage
import Tests.Graphics.Stroke
import Tests.Graphics.Sampling
import Tests.Graphics.Fill
import Tests.Graphics.Clip
import Tests.Graphics.Blur
import Tests.Graphics.Inflate
import Tests.Graphics.PngChunks
import Tests.Graphics.PngPixels
import Tests.Graphics.Denotation
import Tests.Unicode.Utf8
import Tests.Graphics.PngDecode
import Tests.Graphics.Render
import Tests.Graphics.Culling
import Tests.Unicode.Tables
import Tests.Font.Sfnt
import Tests.Graphics.Damage
import Tests.Graphics.RenderWork
import Tests.Unicode.GraphemeConformance
import Tests.Font.Cmap
import Tests.Font.Metrics
import Tests.Graphics.PngRoundTrip
import Tests.Text.Editing
import Tests.Font.Tables
import Tests.Text.LineBreak
import Tests.Font.Glyf
import Tests.Font.Kerning
import Tests.Layout.Constraints
import Tests.Font.Outline
import Tests.Font.Assets
import Tests.Layout.Scroll
import Tests.Layout.Protocol
import Tests.Font.Face
import Tests.Layout.Overlay
import Tests.Layout.Distribution
import Tests.Layout.DebugPaint
import Tests.Layout.Frame
import Tests.Layout.Snapping
import Tests.Core.EdgeInt
import Tests.Font.OutlineInt
import Tests.Text.Shaping
import Tests.Layout.Stacks
import Tests.Text.Paragraph
import Tests.Layout.Grid
import Tests.Text.Caret
import Tests.Text.Truncation
import Tests.Text.Render
import Tests.Layout.TextLeaf
import Tests.Layout.Mirror
import Tests.Layout.Check
import Tests.View.Basic
import Tests.View.Binding
import Tests.Layout.Target
import Tests.Api.Dsl
import Tests.Tree.Reconcile
import Tests.View.Modifiers
import Tests.Event.Input
import Tests.Tree.Environment
import Tests.App.Program
import Tests.App.ActivationHistory
import Tests.App.Bounds
import Tests.X11.Waiting
import Tests.X11.Total
import Tests.App.Authentication
import Tests.Wayland.Late
import Tests.Backend.Authentication
import Tests.Backend.AuthKeys
import Tests.Backend.AuthElsewhere
import Tests.Backend.AuthReach
import Tests.Core.LimitTriples
import Tests.App.Login
import Tests.App.LoginRelation
import Tests.App.LoginFrame
import Tests.App.LoginOrigin
import Tests.App.SingleLine
import Tests.App.OldView
import Tests.App.SecretTrace
import Tests.App.WithdrawnView
import Tests.App.LoginObserver
import Tests.Wayland.DisplayBounds
import Tests.Core.Recursion
import Tests.Backend.NativeRequest
import Tests.Event.HitWork
import Tests.Tree.Depth
import Tests.X11.DisplayBounds
import Tests.Tree.Keyed
import Tests.Tree.ToLayout
import Tests.View.Stateful
import Tests.View.Memo
import Tests.Tree.Lifecycle
import Tests.Event.Focus
import Tests.Event.Gesture.Drag
import Tests.Event.Press
import Tests.Tree.Paint
import Tests.Event.TextInput
import Tests.Event.Shortcut
import Tests.App.Snapshot
import Tests.Event.Gestures
import Tests.Api.PlanExamples
import Tests.Dev.Preview
import Tests.App.Queue
import Tests.Event.HitTest
import Tests.App.Scheduler
import Tests.App.Frames
import Tests.X11.Wire
import Tests.Event.Dispatch
import Tests.Event.SecureAction
import Tests.App.Commands
import Tests.X11.Setup
import Tests.App.Route
import Tests.X11.Requests
import Tests.X11.Decode
import Tests.App.Host
import Tests.X11.Event
import Tests.App.Runtime
import Tests.X11.Windows
import Tests.X11.Graphics
import Tests.Backend.Headless
import Tests.X11.Keymap
import Tests.X11.FieldPaste
import Tests.X11.Xkb
import Tests.X11.XkbWire
import Tests.X11.XkbMap
import Tests.X11.Present
import Tests.X11.Ids
import Tests.X11.Sequence
import Tests.Apps.Counter
import Tests.Apps.Form
import Tests.Apps.Todo
import Tests.X11.Resources
import Tests.Style.Theme
import Tests.Widgets.Icon
import Tests.X11.Client
import Tests.A11y.Tree
import Tests.Widgets.Canvas
import Tests.X11.Wm
import Tests.X11.Cursor
import Tests.X11.Translate
import Tests.Widgets.Button
import Tests.Widgets.Text
import Tests.Style.Contrast
import Tests.Widgets.TextField
import Tests.Widgets.Adjustment
import Tests.X11.Session
import Tests.Widgets.Toggle
import Tests.Widgets.ScrollView
import Tests.Widgets.Picker
import Tests.Widgets.SecureField
import Tests.Widgets.Collections
import Tests.Driver.Posix
import Tests.X11.Backend
import Tests.Widgets.ControlLayout
import Tests.Widgets.ControlAudit
import Tests.Driver.Display
import Tests.Widgets.Keyboard
import Tests.Apps.Gallery
import Tests.Anim.Curve
import Tests.Anim.Spring
import Tests.Anim.Animatable
import Tests.Anim.Timeline
import Tests.Widgets.Layer
import Tests.App.Scene
import Tests.Event.DragDrop
import Tests.Widgets.FileChooser
import Tests.X11.Selection
import Tests.App.MenuCommands
import Tests.App.AnimationClock
import Tests.View.Animation
import Tests.Widgets.Modal
import Tests.Anim.ReduceMotion
import Tests.App.Storage
import Tests.Widgets.Navigation
import Tests.Anim.Transaction
import Tests.Anim.Presentation
import Tests.Tree.Presentation
import Tests.Anim.Transition
import Tests.App.Animation
import Tests.Anim.ScrollPhysics
import Tests.Tree.Transition
import Tests.App.AnimationRuntime
import Tests.App.ScrollMotion
import Tests.Tree.ControlMotion
import Tests.App.TransitionRuntime
import Tests.App.WindowRoster
import Tests.View.Gesture
import Tests.View.Offset
import Tests.App.Windows
import Tests.App.WindowRuntime
import Tests.App.WindowSubs
import Tests.App.ScaleReport
import Tests.App.ScaleResize
import Tests.App.PointerShape
import Tests.App.MenuActivationKeys
import Tests.App.Magnify
import Tests.App.LateEffects
import Tests.Driver.Late
import Tests.X11.LateLoop
import Tests.X11.ClaimLoop
import Tests.X11.PortalLoop
import Tests.X11.ScopedClipboard
import Tests.X11.WmState
import Tests.Anim.Demos
import Tests.Widgets.WindowChrome
import Tests.X11.MultiSession
import Tests.Event.Compose
import Tests.App.DragDrop
import Tests.Unicode.BidiExplicit
import Tests.X11.Multi
import Tests.Widgets.TextEditor
import Tests.Text.Attributed
import Tests.Backend.SelectionPeer
import Tests.Unicode.Bidi
import Tests.Widgets.FindBar
import Tests.Widgets.TextSelection
import Tests.Unicode.BidiConformance
import Tests.Text.BidiLayout
import Tests.Unicode.LineBreakConformance
import Tests.Backend.SelectionWire
import Tests.Text.EditCommands
import Tests.Font.OpenTypeLayout
import Tests.X11.Xdnd
import Tests.Font.Gsub
import Tests.Font.GposMarks
import Tests.App.FieldClipboard
import Tests.App.Capabilities
import Tests.App.ClipboardPermissions
import Tests.App.FileDrop
import Tests.Text.Shape2
import Tests.X11.XdndPeer
import Tests.Text.BidiPaint
import Tests.Event.EditorInput
import Tests.X11.XdndWire
import Tests.App.Editor
import Tests.Apps.Notes
import Tests.DBus.Frame
import Tests.DBus.Signature
import Tests.Font.Discovery
import Tests.X11.RandR
import Tests.Apps.Editor
import Tests.DBus.Value
import Tests.Wayland.Frame
import Tests.Font.Directory
import Tests.App.MonitorScale
import Tests.Backend.Conformance
import Tests.DBus.Message
import Tests.Wayland.Arguments
import Tests.X11.RandRSession
import Tests.DBus.Auth
import Tests.Mac.Event
import Tests.Win.Event
import Tests.DBus.Client
import Tests.Wayland.XkbKeymap
import Tests.Wayland.Registry
import Tests.DBus.Session
import Tests.Wayland.Client
import Tests.Wayland.Shm
import Tests.Wayland.Seat
import Tests.DBus.Pump
import Tests.Driver.BusTransport
import Tests.Wayland.Presentation
import Tests.Driver.BusRun
import Tests.X11.XSettings
import Tests.Portal.Settings
import Tests.AtSpi.Accessible
import Tests.Portal.Requests
import Tests.Portal.FileChooser
import Tests.IBus.Wire
import Tests.AtSpi.Interfaces
import Tests.App.Appearance
import Tests.Portal.Commands
import Tests.IBus.Service
import Tests.Portal.Appearance
import Tests.IBus.Adapter
import Tests.Portal.Dispatch
import Tests.AtSpi.Bridge
import Tests.X11.SettingsWatch
import Tests.AtSpi.Gallery
import Tests.Driver.Portal
import Tests.X11.InputMethod
import Tests.Portal.Live
import Tests.Mac.Loop
import Tests.Win.Clipboard
import Tests.Win.Appearance
import Tests.Win.Ime
import Tests.Win.Uia
import Tests.Win.Dialog
import Tests.Win.Drop
import Tests.Win.Loop
import Tests.Mac.Surfaces
import Tests.Wayland.Loop
import Tests.Wayland.Clipboard
import Tests.Wayland.Cursor
import Tests.Wayland.DataDevice
import Tests.Wayland.Session
import Tests.Wayland.Transfer
import Tests.Wayland.KeyRepeat
import Tests.Portal.SettingsLive
import Tests.Portal.DialogLoop
import Tests.Portal.DialogLive
import Tests.Mac.Menu
import Tests.Mac.Merge
import Tests.Mac.Ax
import Tests.Widgets.WindowControls
import Tests.Mac.Transfers
import Tests.Mac.Files
import Tests.Mac.Ime
import Tests.App.GameLoop
import Tests.Apps.NesShell
import Tests.Apps.SoundBoard
import Tests.Apps.PdfShell
import Tests.App.Embed
import Tests.Widgets.TileCache
import Tests.Widgets.TiledCanvas
import Tests.Widgets.Lazy
import Tests.Widgets.ContentOverlay
import Tests.Runtime.Ownership
import Tests.Audio.Format
import Tests.Audio.Time
import Tests.Pulse.Frame
import Tests.Audio.Pcm
import Tests.Audio.Convert
import Tests.Audio.Gain
import Tests.Audio.Mix
import Tests.Audio.Resample
import Tests.Audio.Wav
import Tests.Audio.Queue
import Tests.Pulse.Value
import Tests.Audio.Stream
import Tests.Pulse.Request
import Tests.Pulse.Message
import Tests.Audio.Fast
import Tests.Audio.Session
import Tests.Audio.Voices
import Tests.Pulse.Address
import Tests.Pulse.Client
import Tests.Pulse.Stream
import Tests.Pulse.Loop
import Tests.Driver.Sound
import Tests.Backend.AudioNull
import Tests.Backend.MacAudio
import Tests.Core.FastInt
import Tests.Text.ShapeCache
import Tests.Layout.Cache
import Tests.Graphics.FastImage
import Tests.Tree.FastPixelBuffer
import Tests.Graphics.FastNearest
import Tests.App.FastBlit
import Tests.Graphics.FastBilinear
import Tests.Graphics.FastBlend
import Tests.Graphics.FastTriple
import Tests.Graphics.FastSolid
import Tests.Graphics.FastBlendRows
import Tests.App.FastSurface
import Tests.Graphics.FastFill
import Tests.Text.ParagraphCache
import Tests.Tree.SpanRender
import Tests.Graphics.GridDraw
import Tests.Text.CachedLayout
import Tests.Tree.FreshSpans
import Tests.Graphics.FastPaint
import Tests.Text.GlyphCache
import Tests.App.BlitOpacity
import Tests.Tree.IndexedCursor
import Tests.Text.Atlas
import Tests.Text.AtlasRead
import Tests.Graphics.FastRounded
import Tests.Graphics.FastFilters
import Tests.Text.AtlasRender
import Tests.Graphics.FastBorder
import Tests.Graphics.FastFlatten
import Tests.Graphics.TripleCursor
import Tests.Graphics.FastPath
import Tests.Graphics.FastInflate
import Tests.Graphics.RowReuse
import Tests.App.FrontZoom
import Tests.Tree.IncrementalPaint
import Tests.App.ReuseZoom
import Tests.App.RestrictedTargets
import Tests.Tree.IncrementalPaintFrame
import Tests.Event.Coalescing
import Tests.App.IncrementalFrame
import Tests.Layout.Relayout
import Tests.Text.IncrementalText
import Tests.X11.PartialPresent
import Tests.Text.IncrementalShape
import Tests.Graphics.Scroll
import Tests.Graphics.Tiles
import Tests.Graphics.PageShift
import Tests.Tree.IncrementalReconcile
import Tests.App.ScrollFrame
import Tests.Text.IncrementalEditor
import Tests.A11y.IncrementalA11y
import Tests.Graphics.Layers
import Tests.Tree.KeyedMoves
import Tests.Widgets.LazyWork
import Tests.App.LayerFrame
import Tests.Tree.EditorReflow
import Tests.Graphics.Occlusion
import Tests.Text.FastGrapheme
import Tests.Text.AppendEdit
import Tests.Widgets.PreparedControl
import Tests.Text.FastBoundaries
import Tests.Text.FastSegments
import Tests.Text.PropertyStartup
import Tests.Graphics.PackedTransfer
import Tests.Graphics.RowBlocks
import Tests.Layout.LayoutSession
import Tests.Tree.UpdateSession
import Tests.App.IncrementalInput
import Tests.Tree.Arena
import Tests.Text.Rope
import Tests.Core.FastRegion
import Tests.Core.Sharing
import Tests.Graphics.Parallel
import Tests.X11.Shm
import Tests.X11.ShmLoop
import Tests.X11.RestingPointer
import Tests.X11.PresentExt
import Tests.App.Vsync
import Tests.X11.VsyncLoop
import Tests.X11.PointerLoop
import Tests.X11.LatencyLoop
import Tests.App.Cadence
import Tests.Graphics.PixelFormat
import Tests.Graphics.PathInt
import Tests.Graphics.SpansRow
import Tests.Graphics.SpansRowReuse
import Tests.Graphics.FillSmall
import Tests.App.CanvasTasks
import Tests.App.Latency
import Tests.Backend.WaylandPool
import Tests.Graphics.Scratch
import Tests.Layout.Scratch
import Tests.Core.Intern
import Tests.Core.Decimal
import Tests.Core.Stress
import Tests.Text.LazyFace
import Tests.Tree.Columns
import Tests.GoldenScenes
import Tests.Tutorial.Suite
import Tests.Docs.Gallery
import Tests.Fuzz.Corpus
import Tests.Backend.Refusal

/-!
# Test registry

The list of suites `lake exe tests` runs. The orchestrator maintains this file; tasks report
the lines they need added.
-/

namespace Tests

/-- Every registered suite, in running order. -/
def registry : List Suite := [
  Smoke.suite,
  KitTests.suite,
  Core.Numbers.suite,
  Core.Bytes.suite,
  Core.Storable.suite,
  Core.Geometry.suite,
  Core.Affine.suite,
  Graphics.Composite.suite,
  Graphics.Surface.suite,
  Graphics.Flatten.suite,
  Graphics.Png.suite,
  Graphics.Coverage.suite,
  Graphics.Stroke.suite,
  Graphics.Sampling.suite,
  Graphics.Fill.suite,
  Graphics.Clip.suite,
  Graphics.Blur.suite,
  Graphics.Inflate.suite,
  Graphics.PngChunks.suite,
  Graphics.PngPixels.suite,
  Graphics.Denotation.suite,
  Unicode.Utf8.suite,
  Graphics.PngDecode.suite,
  Graphics.Render.suite,
  Graphics.Culling.suite,
  Unicode.Tables.suite,
  Font.Sfnt.suite,
  Graphics.Damage.suite,
  Graphics.RenderWork.suite,
  Unicode.GraphemeConformance.suite,
  Font.Cmap.suite,
  Font.Metrics.suite,
  Graphics.PngRoundTrip.suite,
  Text.Editing.suite,
  Font.Tables.suite,
  Text.LineBreak.suite,
  Font.Glyf.suite,
  Font.Kerning.suite,
  Layout.Constraints.suite,
  Font.Outline.suite,
  Font.Assets.suite,
  Layout.Scroll.suite,
  Layout.Protocol.suite,
  Font.Face.suite,
  Layout.Overlay.suite,
  Layout.Distribution.suite,
  Layout.DebugPaint.suite,
  Layout.Frame.suite,
  Layout.Snapping.suite,
  Core.EdgeInt.suite,
  Font.OutlineInt.suite,
  Text.Shaping.suite,
  Layout.Stacks.suite,
  Text.Paragraph.suite,
  Layout.Grid.suite,
  Text.Caret.suite,
  Text.Truncation.suite,
  Text.Render.suite,
  Layout.TextLeaf.suite,
  Layout.Mirror.suite,
  Layout.Check.suite,
  View.Basic.suite,
  View.Binding.suite,
  Layout.Target.suite,
  Api.Dsl.suite,
  Tree.Reconcile.suite,
  View.Modifiers.suite,
  Event.Input.suite,
  Tree.Environment.suite,
  App.Program.suite,
  App.ActivationHistory.suite,
  App.Bounds.suite,
  X11.Waiting.suite,
  X11.Total.suite,
  App.Authentication.suite,
  Wayland.Late.suite,
  Backend.Authentication.suite, Backend.AuthKeys.suite, Backend.AuthElsewhere.suite, Backend.AuthReach.suite,
  Core.LimitTriples.suite,
  App.Login.suite,
  App.LoginRelation.suite,
  App.LoginFrame.suite,
  App.LoginOrigin.suite,
  App.SingleLine.suite, App.OldView.suite, App.SecretTrace.suite,
  App.WithdrawnView.suite,
  App.Login.Channels.suite,
  App.LoginObserver.suite,
  Wayland.DisplayBounds.suite,
  Core.Recursion.suite,
  Tests.Backend.NativeRequest.suite,
  Event.HitWork.suite,
  Tree.Depth.suite,
  X11.DisplayBounds.suite,
  Tree.Keyed.suite,
  Tree.ToLayout.suite,
  View.Stateful.suite,
  View.Memo.suite,
  Tree.Lifecycle.suite,
  Event.Focus.suite,
  Event.Gesture.Drag.suite,
  Event.Press.suite,
  Tree.Paint.suite,
  Event.TextInput.suite,
  Event.Shortcut.suite,
  App.Snapshot.suite,
  Event.Gestures.suite,
  Api.PlanExamples.suite,
  Dev.Preview.suite,
  App.Queue.suite,
  Event.HitTest.suite,
  App.Scheduler.suite,
  App.Frames.suite,
  X11.Wire.suite,
  Event.Dispatch.suite,
  Event.SecureAction.suite,
  App.Commands.suite,
  X11.Setup.suite,
  App.Route.suite,
  X11.Requests.suite,
  X11.Decode.suite,
  App.Host.suite,
  X11.Event.suite,
  App.Runtime.suite,
  X11.Windows.suite,
  X11.Graphics.suite,
  Backend.Headless.suite,
  X11.Keymap.suite,
  X11.Present.suite,
  X11.Ids.suite,
  X11.Sequence.suite,
  Apps.Counter.suite,
  Apps.Form.suite,
  Apps.Todo.suite,
  X11.Resources.suite,
  Style.Theme.suite,
  Widgets.Icon.suite,
  X11.Client.suite,
  A11y.Tree.suite,
  Widgets.Canvas.suite,
  X11.Wm.suite,
  X11.Cursor.suite,
  X11.Translate.suite,
  Widgets.Button.suite,
  Widgets.Text.suite,
  Style.Contrast.suite,
  Widgets.TextField.suite,
  Widgets.Adjustment.suite,
  X11.Session.suite,
  Widgets.Toggle.suite,
  Widgets.ScrollView.suite,
  Widgets.Picker.suite,
  Widgets.SecureField.suite,
  Widgets.Collections.suite,
  Driver.Posix.suite,
  X11.Backend.suite,
  Widgets.ControlLayout.suite,
  Widgets.ControlAudit.suite,
  Driver.Display.suite,
  Widgets.Keyboard.suite,
  Apps.Gallery.suite,
  Anim.Curve.suite,
  Anim.Spring.suite,
  Anim.Animatable.suite,
  Anim.Timeline.suite,
  Widgets.Layer.suite,
  App.Scene.suite,
  Event.DragDrop.suite,
  Widgets.FileChooser.suite,
  X11.Selection.suite,
  App.MenuCommands.suite,
  App.AnimationClock.suite,
  View.Animation.suite,
  Widgets.Modal.suite,
  Anim.ReduceMotion.suite,
  App.Storage.suite,
  Widgets.Navigation.suite,
  Anim.Transaction.suite,
  Anim.Presentation.suite,
  Tree.Presentation.suite,
  Anim.Transition.suite,
  App.Animation.suite,
  Anim.ScrollPhysics.suite,
  Tree.Transition.suite,
  App.AnimationRuntime.suite,
  App.ScrollMotion.suite,
  Tree.ControlMotion.suite,
  App.TransitionRuntime.suite,
  App.WindowRoster.suite,
  View.Gesture.suite,
  View.Offset.suite,
  App.Windows.suite,
  App.WindowRuntime.suite, App.WindowSubs.suite, App.ScaleReport.suite, App.ScaleResize.suite,
  App.PointerShape.suite,
  App.MenuActivationKeys.suite,
  App.Magnify.suite, App.LateEffects.suite, Driver.Late.suite, X11.LateLoop.suite, X11.ClaimLoop.suite,
  X11.PortalLoop.suite, X11.ScopedClipboard.suite, App.WindowRuntime.Scoped.suite, App.RestrictedTargets.suite,
  X11.WmState.suite,
  Anim.Demos.suite,
  Widgets.WindowChrome.suite,
  X11.MultiSession.suite,
  Event.Compose.suite,
  App.DragDrop.suite,
  Unicode.BidiExplicit.suite,
  X11.Multi.suite,
  Widgets.TextEditor.suite,
  Text.Attributed.suite,
  Backend.SelectionPeer.suite,
  Unicode.Bidi.suite,
  Widgets.FindBar.suite,
  Widgets.TextSelection.suite,
  Unicode.BidiConformance.suite,
  Text.BidiLayout.suite,
  Unicode.LineBreakConformance.suite,
  Backend.SelectionWire.suite,
  Text.EditCommands.suite,
  Font.OpenTypeLayout.suite,
  X11.Xdnd.suite,
  Font.Gsub.suite,
  Font.GposMarks.suite,
  App.FileDrop.suite,
  Text.Shape2.suite,
  X11.XdndPeer.suite,
  Text.BidiPaint.suite,
  Event.EditorInput.suite,
  X11.XdndWire.suite,
  App.Editor.suite,
  Apps.Notes.suite,
  DBus.Frame.suite,
  DBus.Signature.suite,
  Font.Discovery.suite,
  X11.RandR.suite,
  Apps.Editor.suite,
  DBus.Value.suite,
  Wayland.Frame.suite,
  Font.Directory.suite,
  App.MonitorScale.suite,
  Backend.Conformance.suite,
  DBus.Message.suite,
  Wayland.Arguments.suite,
  X11.RandRSession.suite,
  DBus.Auth.suite,
  Mac.Event.suite,
  Win.Event.suite,
  DBus.Client.suite,
  Wayland.XkbKeymap.suite,
  Wayland.Registry.suite,
  DBus.Session.suite,
  Wayland.Client.suite,
  Wayland.Shm.suite,
  Wayland.Seat.suite,
  DBus.Pump.suite,
  Driver.BusTransport.suite,
  Wayland.Presentation.suite,
  Driver.BusRun.suite,
  X11.XSettings.suite,
  Portal.Settings.suite,
  AtSpi.Accessible.suite,
  Portal.Requests.suite,
  Portal.FileChooser.suite,
  IBus.Wire.suite,
  AtSpi.Interfaces.suite,
  App.Appearance.suite,
  Portal.Commands.suite,
  IBus.Service.suite,
  Portal.Appearance.suite,
  IBus.Adapter.suite,
  Portal.Dispatch.suite,
  AtSpi.Bridge.suite,
  X11.SettingsWatch.suite,
  AtSpi.Gallery.suite,
  Driver.Portal.suite,
  X11.InputMethod.suite,
  Portal.Live.suite,
  Mac.Loop.suite, Win.Clipboard.suite, Win.Appearance.suite, Win.Ime.suite, Win.Uia.suite, Win.Dialog.suite, Win.Drop.suite, Win.Loop.suite, Backend.Refusal.suite,
  Mac.Surfaces.suite,
  Wayland.Loop.suite,
  Wayland.Clipboard.suite,
  Wayland.Cursor.suite,
  Wayland.DataDevice.suite,
  Wayland.Session.suite,
  Wayland.Transfer.suite, Wayland.KeyRepeat.suite,
  Portal.SettingsLive.suite,
  Portal.DialogLoop.suite,
  Portal.DialogLive.suite,
  Mac.Menu.suite, Mac.Merge.suite,
  Mac.Ax.suite,
  Widgets.WindowControls.suite,
  Mac.Transfers.suite, Mac.Files.suite, Mac.Ime.suite,
  App.GameLoop.suite,
  Apps.NesShell.suite,
  Apps.SoundBoard.suite,
  Apps.PdfShell.suite,
  App.Embed.suite,
  Widgets.TileCache.suite,
  Widgets.TiledCanvas.suite,
  Widgets.Lazy.suite,
  Widgets.ContentOverlay.suite,
  Runtime.Ownership.suite,
  Audio.Format.suite,
  Audio.Time.suite,
  Pulse.Frame.suite,
  Audio.Pcm.suite,
  Audio.Convert.suite,
  Audio.Gain.suite,
  Audio.Mix.suite,
  Audio.Resample.suite,
  Audio.Wav.suite,
  Audio.Queue.suite,
  Pulse.Value.suite,
  Audio.Stream.suite,
  Pulse.Request.suite,
  Pulse.Message.suite,
  Audio.Fast.suite,
  Audio.Session.suite,
  Audio.Voices.suite,
  Pulse.Address.suite,
  Pulse.Client.suite,
  Pulse.Stream.suite,
  Pulse.Loop.suite,
  Driver.Sound.suite,
  Backend.AudioNull.suite,
  Backend.MacAudio.suite,
  Core.FastInt.suite,
  Text.ShapeCache.suite,
  Layout.Cache.suite,
  Graphics.FastImage.suite,
  Tree.FastPixelBuffer.suite,
  Graphics.FastNearest.suite,
  App.FastBlit.suite,
  Graphics.FastBilinear.suite,
  Graphics.FastBlend.suite,
  Graphics.FastTriple.suite,
  Graphics.FastSolid.suite,
  Graphics.FastBlendRows.suite,
  App.FastSurface.suite,
  Graphics.FastFill.suite,
  Text.ParagraphCache.suite,
  Tree.SpanRender.suite,
  Graphics.GridDraw.suite,
  Text.CachedLayout.suite,
  Tree.FreshSpans.suite,
  Graphics.FastPaint.suite,
  Text.GlyphCache.suite,
  App.BlitOpacity.suite,
  Tree.IndexedCursor.suite,
  Text.Atlas.suite,
  Text.AtlasRead.suite,
  Graphics.FastRounded.suite,
  Graphics.FastFilters.suite,
  Text.AtlasRender.suite,
  Graphics.FastBorder.suite,
  Graphics.FastFlatten.suite,
  Graphics.TripleCursor.suite,
  Graphics.FastPath.suite,
  Graphics.FastInflate.suite,
  Graphics.RowReuse.suite,
  App.FrontZoom.suite,
  Tree.IncrementalPaint.suite,
  App.ReuseZoom.suite,
  Tree.IncrementalPaintFrame.suite,
  Event.Coalescing.suite,
  App.IncrementalFrame.suite,
  Layout.Relayout.suite,
  Text.IncrementalText.suite,
  X11.PartialPresent.suite,
  Text.IncrementalShape.suite,
  Graphics.Scroll.suite,
  Graphics.Tiles.suite,
  Graphics.PageShift.suite,
  Tree.IncrementalReconcile.suite,
  App.ScrollFrame.suite,
  Text.IncrementalEditor.suite,
  A11y.IncrementalA11y.suite,
  Graphics.Layers.suite,
  Tree.KeyedMoves.suite,
  Widgets.LazyWork.suite,
  App.LayerFrame.suite,
  Tree.EditorReflow.suite,
  Graphics.Occlusion.suite,
  Text.FastGrapheme.suite,
  Text.AppendEdit.suite,
  Widgets.PreparedControl.suite,
  Text.FastBoundaries.suite,
  Text.FastSegments.suite,
  Text.PropertyStartup.suite,
  Graphics.PackedTransfer.suite,
  Graphics.RowBlocks.suite,
  Layout.LayoutSession.suite,
  Tree.UpdateSession.suite,
  App.IncrementalInput.suite,
  Tree.Arena.suite,
  Text.Rope.suite,
  Core.FastRegion.suite,
  Core.Sharing.suite,
  Core.Stress.suite,
  Graphics.Parallel.suite,
  X11.Shm.suite,
  X11.ShmLoop.suite,
  X11.RestingPointer.suite,
  X11.PresentExt.suite,
  App.Vsync.suite,
  X11.VsyncLoop.suite, X11.PointerLoop.suite,
  X11.LatencyLoop.suite,
  X11.XkbWire.suite, X11.XkbMap.suite, X11.Xkb.suite, X11.FieldPaste.suite,
  App.FieldClipboard.suite,
  App.Capabilities.suite,
  App.ClipboardPermissions.suite,
  App.Cadence.suite,
  Graphics.PixelFormat.suite,
  Graphics.PathInt.suite,
  Graphics.SpansRow.suite,
  Graphics.SpansRowReuse.suite,
  Graphics.FillSmall.suite,
  App.CanvasTasks.suite,
  App.Latency.suite,
  Backend.WaylandPool.suite,
  Graphics.Scratch.suite,
  Layout.Scratch.suite,
  Core.Intern.suite,
  Core.Decimal.suite,
  Text.LazyFace.suite,
  Tree.Columns.suite,
  GoldenScenes.suite, Tutorial.suite, Docs.Gallery.suite, Fuzz.Corpus.suite
]

end Tests
