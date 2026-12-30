import LeanGtk
import LeanGtk.A11y.Actions
import LeanGtk.A11y.Fast.Diff
import LeanGtk.A11y.Roles
import LeanGtk.A11y.Tree
import LeanGtk.Anim.Animatable
import LeanGtk.Anim.Curve
import LeanGtk.Anim.Presentation
import LeanGtk.Anim.ReduceMotion
import LeanGtk.Anim.ScrollPhysics
import LeanGtk.Anim.Spring
import LeanGtk.Anim.Timeline
import LeanGtk.Anim.Transaction
import LeanGtk.Anim.Transition
import LeanGtk.App.Activation
import LeanGtk.App.ActivationReplay
import LeanGtk.App.Animation
import LeanGtk.App.Appearance
import LeanGtk.App.Arrivals
import LeanGtk.App.Audio
import LeanGtk.App.Capabilities
import LeanGtk.App.CapabilityPolicy
import LeanGtk.App.Clipboard
import LeanGtk.App.ClipboardPermissions
import LeanGtk.App.Cmd
import LeanGtk.App.Commands
import LeanGtk.App.ControlState
import LeanGtk.App.Deliveries
import LeanGtk.App.Embed
import LeanGtk.App.EmbedHistory
import LeanGtk.App.Fast.Accessibility
import LeanGtk.App.Fast.Blit
import LeanGtk.App.Fast.Frame
import LeanGtk.App.Fast.Input
import LeanGtk.App.Fast.Latency
import LeanGtk.App.Fast.LayerFrame
import LeanGtk.App.Fast.Reuse
import LeanGtk.App.Fast.Scroll
import LeanGtk.App.Fast.Surface
import LeanGtk.App.Fast.Update
import LeanGtk.App.Fast.Vsync
import LeanGtk.App.Field
import LeanGtk.App.Frame
import LeanGtk.App.Fs
import LeanGtk.App.GameLoop
import LeanGtk.App.Hello
import LeanGtk.App.History
import LeanGtk.App.HistoryAdmission
import LeanGtk.App.HistoryFresh
import LeanGtk.App.HistoryInput
import LeanGtk.App.HistoryIssue
import LeanGtk.App.HistoryLedger
import LeanGtk.App.HistoryOwners
import LeanGtk.App.HistoryReplay
import LeanGtk.App.HistoryUnique
import LeanGtk.App.Host
import LeanGtk.App.MenuCommands
import LeanGtk.App.NativeHistory
import LeanGtk.App.NativePastes
import LeanGtk.App.NesShell
import LeanGtk.App.PdfShell
import LeanGtk.App.Program
import LeanGtk.App.Publication
import LeanGtk.App.Queue
import LeanGtk.App.Restricted
import LeanGtk.App.Route
import LeanGtk.App.Runtime
import LeanGtk.App.Samples
import LeanGtk.App.Scene
import LeanGtk.App.Scheduler
import LeanGtk.App.ScopedHistory
import LeanGtk.App.ScopedPresented
import LeanGtk.App.ScrollMotion
import LeanGtk.App.SingleHistory
import LeanGtk.App.Snapshot
import LeanGtk.App.SoundBoard
import LeanGtk.App.Storage
import LeanGtk.App.Stored
import LeanGtk.App.Sub
import LeanGtk.App.Tasks
import LeanGtk.App.WindowRoster
import LeanGtk.App.Windows
import LeanGtk.Audio.Clip
import LeanGtk.Audio.Convert
import LeanGtk.Audio.Fast.All
import LeanGtk.Audio.Fast.Convert
import LeanGtk.Audio.Fast.Gain
import LeanGtk.Audio.Fast.Mix
import LeanGtk.Audio.Fast.Resample
import LeanGtk.Audio.Fast.Sample
import LeanGtk.Audio.Format
import LeanGtk.Audio.Gain
import LeanGtk.Audio.Mix
import LeanGtk.Audio.Pcm
import LeanGtk.Audio.Queue
import LeanGtk.Audio.Request
import LeanGtk.Audio.Resample
import LeanGtk.Audio.Session
import LeanGtk.Audio.Stream
import LeanGtk.Audio.Time
import LeanGtk.Audio.Voices
import LeanGtk.Audio.Wav
import LeanGtk.Backend.AtSpi.Accessible
import LeanGtk.Backend.AtSpi.Bridge
import LeanGtk.Backend.AtSpi.Interfaces
import LeanGtk.Backend.Audio.Mac
import LeanGtk.Backend.Audio.Null
import LeanGtk.Backend.Authentication.Compositor
import LeanGtk.Backend.Authentication.Desk
import LeanGtk.Backend.Authentication.Link
import LeanGtk.Backend.Authentication.Polkit
import LeanGtk.Backend.DBus.Address
import LeanGtk.Backend.DBus.Auth
import LeanGtk.Backend.DBus.Client
import LeanGtk.Backend.DBus.Export
import LeanGtk.Backend.DBus.Pump
import LeanGtk.Backend.DBus.PumpHistory
import LeanGtk.Backend.DBus.Session
import LeanGtk.Backend.DBus.Wire.Frame
import LeanGtk.Backend.DBus.Wire.Message
import LeanGtk.Backend.DBus.Wire.Signature
import LeanGtk.Backend.DBus.Wire.Value
import LeanGtk.Backend.Headless
import LeanGtk.Backend.HeadlessHistory
import LeanGtk.Backend.IBus.Adapter
import LeanGtk.Backend.IBus.History
import LeanGtk.Backend.IBus.Service
import LeanGtk.Backend.IBus.Wire
import LeanGtk.Backend.IBus.Work
import LeanGtk.Backend.Interface
import LeanGtk.Backend.Jobs
import LeanGtk.Backend.LateQueue
import LeanGtk.Backend.Mac.Ax
import LeanGtk.Backend.Mac.AxWork
import LeanGtk.Backend.Mac.Backend
import LeanGtk.Backend.Mac.Event
import LeanGtk.Backend.Mac.Files
import LeanGtk.Backend.Mac.Framing
import LeanGtk.Backend.Mac.History
import LeanGtk.Backend.Mac.Ime
import LeanGtk.Backend.Mac.Loop
import LeanGtk.Backend.Mac.Magnify
import LeanGtk.Backend.Mac.Menu
import LeanGtk.Backend.Mac.Merge
import LeanGtk.Backend.Mac.Panels
import LeanGtk.Backend.Mac.Pasteboard
import LeanGtk.Backend.Mac.PasteboardWork
import LeanGtk.Backend.Mac.Pointer
import LeanGtk.Backend.Mac.Presented
import LeanGtk.Backend.Mac.Screen
import LeanGtk.Backend.Mac.Service
import LeanGtk.Backend.Mac.ServiceWork
import LeanGtk.Backend.Mac.Surfaces
import LeanGtk.Backend.Mac.TransferHistory
import LeanGtk.Backend.PlatformCapabilities
import LeanGtk.Backend.Portal.Appearance
import LeanGtk.Backend.Portal.Commands
import LeanGtk.Backend.Portal.Dispatch
import LeanGtk.Backend.Portal.FileChooser
import LeanGtk.Backend.Portal.History
import LeanGtk.Backend.Portal.Notify
import LeanGtk.Backend.Portal.OpenUri
import LeanGtk.Backend.Portal.PumpHistory
import LeanGtk.Backend.Portal.Settings
import LeanGtk.Backend.Posix
import LeanGtk.Backend.Pulse.Address
import LeanGtk.Backend.Pulse.Client
import LeanGtk.Backend.Pulse.Loop
import LeanGtk.Backend.Pulse.Stream
import LeanGtk.Backend.Pulse.Wire.Frame
import LeanGtk.Backend.Pulse.Wire.Message
import LeanGtk.Backend.Pulse.Wire.Request
import LeanGtk.Backend.Pulse.Wire.RequestModel
import LeanGtk.Backend.Pulse.Wire.Value
import LeanGtk.Backend.Wayland.Backend
import LeanGtk.Backend.Wayland.Client
import LeanGtk.Backend.Wayland.Cursor
import LeanGtk.Backend.Wayland.DataDevice
import LeanGtk.Backend.Wayland.History
import LeanGtk.Backend.Wayland.KeyRepeat
import LeanGtk.Backend.Wayland.Loop
import LeanGtk.Backend.Wayland.LoopHistory
import LeanGtk.Backend.Wayland.Presentation
import LeanGtk.Backend.Wayland.Presented
import LeanGtk.Backend.Wayland.Registry
import LeanGtk.Backend.Wayland.Seat
import LeanGtk.Backend.Wayland.Session
import LeanGtk.Backend.Wayland.Shm
import LeanGtk.Backend.Wayland.Source
import LeanGtk.Backend.Wayland.Transfer
import LeanGtk.Backend.Wayland.TransferHistory
import LeanGtk.Backend.Wayland.Wire.Arguments
import LeanGtk.Backend.Wayland.Wire.ArgumentsWork
import LeanGtk.Backend.Wayland.Wire.Frame
import LeanGtk.Backend.Wayland.XkbKeymap
import LeanGtk.Backend.Win.Appearance
import LeanGtk.Backend.Win.Backend
import LeanGtk.Backend.Win.Clipboard
import LeanGtk.Backend.Win.Dialog
import LeanGtk.Backend.Win.Drop
import LeanGtk.Backend.Win.Event
import LeanGtk.Backend.Win.History
import LeanGtk.Backend.Win.Ime
import LeanGtk.Backend.Win.Keymap
import LeanGtk.Backend.Win.Loop
import LeanGtk.Backend.Win.Pointer
import LeanGtk.Backend.Win.Presented
import LeanGtk.Backend.Win.TransferHistory
import LeanGtk.Backend.Win.Uia
import LeanGtk.Backend.X11.Atoms
import LeanGtk.Backend.X11.AuthorizedHistory
import LeanGtk.Backend.X11.Backend
import LeanGtk.Backend.X11.BatchHistory
import LeanGtk.Backend.X11.ClaimHistory
import LeanGtk.Backend.X11.Client
import LeanGtk.Backend.X11.Cursor
import LeanGtk.Backend.X11.FrameHistory
import LeanGtk.Backend.X11.HandoffHistory
import LeanGtk.Backend.X11.History
import LeanGtk.Backend.X11.Host
import LeanGtk.Backend.X11.Icon
import LeanGtk.Backend.X11.Ids
import LeanGtk.Backend.X11.InputMethod
import LeanGtk.Backend.X11.Keymap
import LeanGtk.Backend.X11.Keysym
import LeanGtk.Backend.X11.Loop
import LeanGtk.Backend.X11.Multi
import LeanGtk.Backend.X11.NativeRequest
import LeanGtk.Backend.X11.Pointer
import LeanGtk.Backend.X11.Portal
import LeanGtk.Backend.X11.PortalHistory
import LeanGtk.Backend.X11.Present
import LeanGtk.Backend.X11.PresentExt
import LeanGtk.Backend.X11.RandR
import LeanGtk.Backend.X11.RandRCaller
import LeanGtk.Backend.X11.Resources
import LeanGtk.Backend.X11.Restricted
import LeanGtk.Backend.X11.Scale
import LeanGtk.Backend.X11.Scoped
import LeanGtk.Backend.X11.Segments
import LeanGtk.Backend.X11.Selection
import LeanGtk.Backend.X11.SelectionPeer
import LeanGtk.Backend.X11.SelectionWire
import LeanGtk.Backend.X11.Sequence
import LeanGtk.Backend.X11.ServiceHistory
import LeanGtk.Backend.X11.Session
import LeanGtk.Backend.X11.SettingsWatch
import LeanGtk.Backend.X11.Shm
import LeanGtk.Backend.X11.SingleHistory
import LeanGtk.Backend.X11.SourceHistory
import LeanGtk.Backend.X11.Startup
import LeanGtk.Backend.X11.Translate
import LeanGtk.Backend.X11.Windows
import LeanGtk.Backend.X11.Wire.Error
import LeanGtk.Backend.X11.Wire.Event
import LeanGtk.Backend.X11.Wire.GraphicsRequest
import LeanGtk.Backend.X11.Wire.PresentEvent
import LeanGtk.Backend.X11.Wire.PresentReply
import LeanGtk.Backend.X11.Wire.PresentRequest
import LeanGtk.Backend.X11.Wire.RandRReply
import LeanGtk.Backend.X11.Wire.Reply
import LeanGtk.Backend.X11.Wire.Request
import LeanGtk.Backend.X11.Wire.RequestModel
import LeanGtk.Backend.X11.Wire.Setup
import LeanGtk.Backend.X11.Wire.Shm
import LeanGtk.Backend.X11.Wire.ShmReply
import LeanGtk.Backend.X11.Wire.Types
import LeanGtk.Backend.X11.Wire.WindowRequest
import LeanGtk.Backend.X11.Wire.Xauth
import LeanGtk.Backend.X11.Wire.Xkb
import LeanGtk.Backend.X11.Wm
import LeanGtk.Backend.X11.WmState
import LeanGtk.Backend.X11.XSettings
import LeanGtk.Backend.X11.XSettingsWork
import LeanGtk.Backend.X11.Xdnd
import LeanGtk.Backend.X11.XdndPeer
import LeanGtk.Backend.X11.XdndRoute
import LeanGtk.Backend.X11.XdndWire
import LeanGtk.Backend.X11.XkbMap
import LeanGtk.Core.Affine
import LeanGtk.Core.Basic
import LeanGtk.Core.Bytes.Lemmas
import LeanGtk.Core.Bytes.Reader
import LeanGtk.Core.Bytes.Writer
import LeanGtk.Core.Color
import LeanGtk.Core.Decimal
import LeanGtk.Core.Depth
import LeanGtk.Core.Error
import LeanGtk.Core.Fast.EdgeInt
import LeanGtk.Core.Fast.Region
import LeanGtk.Core.FastInt
import LeanGtk.Core.FileDrop
import LeanGtk.Core.Fold
import LeanGtk.Core.Geom
import LeanGtk.Core.Intern
import LeanGtk.Core.Lawful
import LeanGtk.Core.Len
import LeanGtk.Core.Limits
import LeanGtk.Core.Magnify
import LeanGtk.Core.PointerShape
import LeanGtk.Core.Region
import LeanGtk.Core.Scale
import LeanGtk.Core.Storable
import LeanGtk.Core.TreeWork
import LeanGtk.Core.Utf16
import LeanGtk.Core.Value
import LeanGtk.Core.Walk
import LeanGtk.Event.Arrival
import LeanGtk.Event.Check
import LeanGtk.Event.Compose
import LeanGtk.Event.Dispatch
import LeanGtk.Event.DragDrop
import LeanGtk.Event.EditorInput
import LeanGtk.Event.Fast.Coalesce
import LeanGtk.Event.FileDrop
import LeanGtk.Event.Focus
import LeanGtk.Event.Gesture.Arena
import LeanGtk.Event.Gesture.Drag
import LeanGtk.Event.Gesture.Press
import LeanGtk.Event.Grab
import LeanGtk.Event.HitTest
import LeanGtk.Event.HitWork
import LeanGtk.Event.Input
import LeanGtk.Event.KeyState
import LeanGtk.Event.Keys
import LeanGtk.Event.Magnify
import LeanGtk.Event.ModalScope
import LeanGtk.Event.Pointing
import LeanGtk.Event.Scroll
import LeanGtk.Event.SecureAction
import LeanGtk.Event.Shortcut
import LeanGtk.Event.TextInput
import LeanGtk.Event.TextSelection
import LeanGtk.Event.Validate
import LeanGtk.Graphics.Blur
import LeanGtk.Graphics.Bounds
import LeanGtk.Graphics.Checksum
import LeanGtk.Graphics.Clip
import LeanGtk.Graphics.Composite
import LeanGtk.Graphics.Coverage
import LeanGtk.Graphics.Cull
import LeanGtk.Graphics.Damage
import LeanGtk.Graphics.Deflate
import LeanGtk.Graphics.Denote
import LeanGtk.Graphics.DisplayList
import LeanGtk.Graphics.Fast.Bilinear
import LeanGtk.Graphics.Fast.Blend
import LeanGtk.Graphics.Fast.BlendRows
import LeanGtk.Graphics.Fast.Border
import LeanGtk.Graphics.Fast.DenseRow
import LeanGtk.Graphics.Fast.Fill
import LeanGtk.Graphics.Fast.Filters
import LeanGtk.Graphics.Fast.Flatten
import LeanGtk.Graphics.Fast.GridDraw
import LeanGtk.Graphics.Fast.Image
import LeanGtk.Graphics.Fast.ImageRow
import LeanGtk.Graphics.Fast.Inflate
import LeanGtk.Graphics.Fast.Layers
import LeanGtk.Graphics.Fast.Nearest
import LeanGtk.Graphics.Fast.Occlusion
import LeanGtk.Graphics.Fast.PageShift
import LeanGtk.Graphics.Fast.Paint
import LeanGtk.Graphics.Fast.Parallel
import LeanGtk.Graphics.Fast.PathInt
import LeanGtk.Graphics.Fast.PathIntRect
import LeanGtk.Graphics.Fast.PixelFormat
import LeanGtk.Graphics.Fast.Rounded
import LeanGtk.Graphics.Fast.RowBlocks
import LeanGtk.Graphics.Fast.RowReuse
import LeanGtk.Graphics.Fast.Scratch
import LeanGtk.Graphics.Fast.Scroll
import LeanGtk.Graphics.Fast.SmallSort
import LeanGtk.Graphics.Fast.Solid
import LeanGtk.Graphics.Fast.SolidRow
import LeanGtk.Graphics.Fast.Stroke
import LeanGtk.Graphics.Fast.Tiles
import LeanGtk.Graphics.Fast.Transfer
import LeanGtk.Graphics.Fast.Triple
import LeanGtk.Graphics.Fast.TripleCursor
import LeanGtk.Graphics.Fill
import LeanGtk.Graphics.FillLemmas
import LeanGtk.Graphics.Flatten
import LeanGtk.Graphics.FlattenClosed
import LeanGtk.Graphics.Fuel
import LeanGtk.Graphics.Image
import LeanGtk.Graphics.Inflate
import LeanGtk.Graphics.Mask
import LeanGtk.Graphics.Notation
import LeanGtk.Graphics.Opaque
import LeanGtk.Graphics.Paint
import LeanGtk.Graphics.Path
import LeanGtk.Graphics.PixelFormat
import LeanGtk.Graphics.Png.ChunkLemmas
import LeanGtk.Graphics.Png.Chunks
import LeanGtk.Graphics.Png.Decode
import LeanGtk.Graphics.Png.Encode
import LeanGtk.Graphics.Png.Fuel
import LeanGtk.Graphics.Png.ParseLemmas
import LeanGtk.Graphics.Png.PixelLemmas
import LeanGtk.Graphics.Png.Pixels
import LeanGtk.Graphics.Png.RoundTrip
import LeanGtk.Graphics.Render
import LeanGtk.Graphics.RenderCounted
import LeanGtk.Graphics.Stroke
import LeanGtk.Graphics.StrokeLemmas
import LeanGtk.Graphics.Surface
import LeanGtk.Layout.Align
import LeanGtk.Layout.Box
import LeanGtk.Layout.Check
import LeanGtk.Layout.Constraints
import LeanGtk.Layout.DebugPaint
import LeanGtk.Layout.Distribute
import LeanGtk.Layout.Fast.Boundaries
import LeanGtk.Layout.Fast.Cache
import LeanGtk.Layout.Fast.Scratch
import LeanGtk.Layout.Fast.Session
import LeanGtk.Layout.Frame
import LeanGtk.Layout.Grid
import LeanGtk.Layout.Lawful
import LeanGtk.Layout.Mirror
import LeanGtk.Layout.Node
import LeanGtk.Layout.Overlay
import LeanGtk.Layout.Place
import LeanGtk.Layout.Protocol
import LeanGtk.Layout.Scroll
import LeanGtk.Layout.Snap
import LeanGtk.Layout.Stack
import LeanGtk.Layout.Target
import LeanGtk.Layout.TextLeaf
import LeanGtk.Layout.Viewport
import LeanGtk.Style.Contrast
import LeanGtk.Style.Fast.LazyIcon
import LeanGtk.Style.Symbols
import LeanGtk.Style.Theme
import LeanGtk.Style.Tokens
import LeanGtk.Style.Typography
import LeanGtk.Test.Audio
import LeanGtk.Test.Harness
import LeanGtk.Test.Trace
import LeanGtk.Text.Attributed
import LeanGtk.Text.BidiLayout
import LeanGtk.Text.BidiPaint
import LeanGtk.Text.Break
import LeanGtk.Text.Buffer
import LeanGtk.Text.Caret
import LeanGtk.Text.Edit
import LeanGtk.Text.EditCommands
import LeanGtk.Text.EditorLayout
import LeanGtk.Text.Fast.Atlas
import LeanGtk.Text.Fast.AtlasRead
import LeanGtk.Text.Fast.AtlasRender
import LeanGtk.Text.Fast.Boundaries
import LeanGtk.Text.Fast.CachedLayout
import LeanGtk.Text.Fast.Editor
import LeanGtk.Text.Fast.GlyphCache
import LeanGtk.Text.Fast.Grapheme
import LeanGtk.Text.Fast.Insert
import LeanGtk.Text.Fast.LazyFace
import LeanGtk.Text.Fast.ParagraphCache
import LeanGtk.Text.Fast.Relayout
import LeanGtk.Text.Fast.Reshape
import LeanGtk.Text.Fast.Rope
import LeanGtk.Text.Fast.Segments
import LeanGtk.Text.Fast.ShapeCache
import LeanGtk.Text.Font.Cmap
import LeanGtk.Text.Font.Discovery
import LeanGtk.Text.Font.Face
import LeanGtk.Text.Font.Fallback
import LeanGtk.Text.Font.Glyf
import LeanGtk.Text.Font.Gpos
import LeanGtk.Text.Font.GposMarks
import LeanGtk.Text.Font.Gsub
import LeanGtk.Text.Font.Kern
import LeanGtk.Text.Font.Metrics
import LeanGtk.Text.Font.Name
import LeanGtk.Text.Font.OpenTypeLayout
import LeanGtk.Text.Font.Outline
import LeanGtk.Text.Font.Post
import LeanGtk.Text.Font.Sfnt
import LeanGtk.Text.Font.Tables
import LeanGtk.Text.FontAsset
import LeanGtk.Text.History
import LeanGtk.Text.Markdown
import LeanGtk.Text.Measure
import LeanGtk.Text.Navigate
import LeanGtk.Text.Paragraph
import LeanGtk.Text.Render
import LeanGtk.Text.Search
import LeanGtk.Text.Shape
import LeanGtk.Text.Shape2
import LeanGtk.Text.Truncate
import LeanGtk.Text.Unicode.Bidi
import LeanGtk.Text.Unicode.BidiExplicit
import LeanGtk.Text.Unicode.BidiPairs
import LeanGtk.Text.Unicode.Grapheme
import LeanGtk.Text.Unicode.LineBreak
import LeanGtk.Text.Unicode.Mirroring
import LeanGtk.Text.Unicode.Tables.Lookup
import LeanGtk.Text.Unicode.Tables.Properties
import LeanGtk.Text.Unicode.Utf8
import LeanGtk.Tree.BundledFonts
import LeanGtk.Tree.ControlMotion
import LeanGtk.Tree.ControlState
import LeanGtk.Tree.Env
import LeanGtk.Tree.Fast.Arena
import LeanGtk.Tree.Fast.Columns
import LeanGtk.Tree.Fast.Cull
import LeanGtk.Tree.Fast.LayoutSession
import LeanGtk.Tree.Fast.LazyFonts
import LeanGtk.Tree.Fast.Moves
import LeanGtk.Tree.Fast.Paint
import LeanGtk.Tree.Fast.PaintFrame
import LeanGtk.Tree.Fast.PixelBuffer
import LeanGtk.Tree.Fast.Reconcile
import LeanGtk.Tree.Fast.Reflow
import LeanGtk.Tree.Fast.Spans
import LeanGtk.Tree.Fast.Update
import LeanGtk.Tree.Field
import LeanGtk.Tree.FontDiscovery
import LeanGtk.Tree.Id
import LeanGtk.Tree.Keyed
import LeanGtk.Tree.KeyedCounted
import LeanGtk.Tree.Lifecycle
import LeanGtk.Tree.Node
import LeanGtk.Tree.Paint
import LeanGtk.Tree.PixelStore
import LeanGtk.Tree.Presentation
import LeanGtk.Tree.Reconcile
import LeanGtk.Tree.Retained
import LeanGtk.Tree.Scroll
import LeanGtk.Tree.State
import LeanGtk.Tree.ToLayout
import LeanGtk.Tree.Transaction
import LeanGtk.Tree.Transition
import LeanGtk.View.Animation
import LeanGtk.View.Basic
import LeanGtk.View.Binding
import LeanGtk.View.Builder
import LeanGtk.View.DragDrop
import LeanGtk.View.Environment
import LeanGtk.View.ForEach
import LeanGtk.View.Gesture
import LeanGtk.View.Macros
import LeanGtk.View.Map
import LeanGtk.View.Memo
import LeanGtk.View.Modifiers
import LeanGtk.View.Offset
import LeanGtk.View.Primitives
import LeanGtk.View.Stateful
import LeanGtk.View.Theme
import LeanGtk.View.Transition
import LeanGtk.Widgets.Alert
import LeanGtk.Widgets.Button
import LeanGtk.Widgets.Canvas
import LeanGtk.Widgets.ContentOverlay
import LeanGtk.Widgets.ControlState
import LeanGtk.Widgets.Disclosure
import LeanGtk.Widgets.Divider
import LeanGtk.Widgets.Fast.Editor
import LeanGtk.Widgets.Fast.Lazy
import LeanGtk.Widgets.FileChooser
import LeanGtk.Widgets.FindBar
import LeanGtk.Widgets.Form
import LeanGtk.Widgets.Icon
import LeanGtk.Widgets.Image
import LeanGtk.Widgets.Layer
import LeanGtk.Widgets.Lazy
import LeanGtk.Widgets.List
import LeanGtk.Widgets.Menu
import LeanGtk.Widgets.MenuBar
import LeanGtk.Widgets.Navigation
import LeanGtk.Widgets.Picker
import LeanGtk.Widgets.PixelView
import LeanGtk.Widgets.Progress
import LeanGtk.Widgets.ScrollView
import LeanGtk.Widgets.Scrollbar
import LeanGtk.Widgets.SecureField
import LeanGtk.Widgets.Sheet
import LeanGtk.Widgets.Slider
import LeanGtk.Widgets.SplitView
import LeanGtk.Widgets.Stepper
import LeanGtk.Widgets.TabView
import LeanGtk.Widgets.Text
import LeanGtk.Widgets.TextEditor
import LeanGtk.Widgets.TextField
import LeanGtk.Widgets.TextSelection
import LeanGtk.Widgets.TileCache
import LeanGtk.Widgets.TiledCanvas
import LeanGtk.Widgets.Toggle
import LeanGtk.Widgets.Toolbar
import LeanGtk.Widgets.Tooltip
import LeanGtk.Widgets.WindowChrome
import LeanGtk.Widgets.WindowControls
import Tests.Kit.DeepCalls
import Tests.Kit.DeepControl
import Tests.Kit.Suite

/-! # Which compiled functions use stack for each round (Plan.md §4.1 S-4, §6.3, review/PLAN.md §7c)

The lists below are complete for their modules: `deepCalls%` reads them from the compiled declarations. A new
function that calls itself inside another call makes this suite fail until its bound is known. Then it gets a
line here and one in `docs/resource-bounds.md`. The suite also compares the loops with the plain recursions on
trees whose order and shape matter. -/

namespace Tests.Core.Recursion
open LeanGtk

/-- What bounds the stack of a function. -/
private inductive Bound where
  /-- The tree was checked, or each level is checked before the function descends into it. -/
  | levels
  /-- Compiled code runs a loop with the same result instead (`@[csimp]`). -/
  | replaced
  /-- It occurs in statements, proofs and tests only. No program that a user starts calls it. -/
  | statement
  /-- A step of a test script, one call for each change that the script names. -/
  | script
  /-- A hash table updates the bucket of one key, one call for each earlier key of the same bucket. The table has
  at most one key for each node of an accepted tree. -/
  | bucket
  /-- One call for each band of a parallel frame, `parallel_bands_bounded`. -/
  | bands
  /-- A glyph made of glyphs: at most `Limits.glyphDepth` + 1 levels, and `outline_levels_suffice`. -/
  | visits
  /-- Insertion into a balanced tree, one call for each of its levels. -/
  | balanced
  /-- One call for each bit of a code of the fixed Huffman table, at most 9. It fills the table once. -/
  | bits
  /-- The library's loop over the commands of one step calls itself through the monad: one command for each stream,
  at most `Limits.audioStreams`. At most three levels, `sound_reply_rounds_suffice`. -/
  | replies
  /-- At most 64 levels: the reader and the writer of a bus count them, and the value comes from one of them.
  `bus_values_bounded`. -/
  | busLevels
  /-- One call for each byte of a signature, at most 255. `bus_signature_levels`. -/
  | signature
  /-- One call for each record that waited or for each output of a step, at most `Limits.eventQueue`.
  `mac_wait_bounded`, `display_output_bounded`. -/
  | queue
  /-- One call for each segment, area, try or request of this side, at most 16. `segment_plan_bounded` and
  `mac_areas_bounded` state it for the first two. The others are fixed in the source. -/
  | few
  deriving Repr

/-- The name of an area, the modules that were read, the functions found in them, and what is known. -/
private abbrev Area := String × List String × List String × List (String × Bound)

/-- `area% "name" [A, B] known` reads the modules `A`, `A.…`, `B`, `B.…`. -/
local macro "area% " name:str "[" roots:ident,* "]" known:term : term =>
  `((($name,modulesRead% [$roots,*],(deepCalls% [$roots,*]).2,$known) : Area))

private def compare : Area → IO Nat := fun (area,read,found,known) => do
  let names := known.map (·.1)
  let mut bad := 0
  for f in found do
    unless names.contains f do bad := bad + (← expect s!"{area}: {f} uses stack for each round" false)
  for f in names do
    unless found.contains f do bad := bad + (← expect s!"{area}: {f} is a loop now, or gone" false)
  return bad + (← expect s!"{area}: something was read" (!read.isEmpty))

/-- The reader finds each planted kind, and no loop. -/
private def control : IO Nat := do
  let (count,found) := deepCalls% [Tests.Kit.DeepControl]
  return (← expect "planted functions" (found == ["Tests.Kit.DeepControl.Tree.count",
      "Tests.Kit.DeepControl.Tree.countAll","Tests.Kit.DeepControl.adds","Tests.Kit.DeepControl.sums"])) +
    (← expect "planted loops were read" (count > 6))

private def core : List (String × Bound) := [
  ("Nested.depth",.statement),("Nested.nodes",.statement),("Value.decEq",.replaced),("Value.decEqFields",.replaced),
  ("Value.decEqList",.replaced),("Value.fieldsText",.replaced),("Value.listText",.replaced),
  ("Value.toText",.replaced),("Walk.fold",.replaced),
  -- The counted twins of the balanced tree.
  ("TreeWork.containsW",.statement),("TreeWork.depth",.statement),
  ("TreeWork.eraseW",.statement),("TreeWork.erased",.statement),("TreeWork.getW",.statement),
  ("TreeWork.insertW",.statement),("TreeWork.maxViewW",.statement),("TreeWork.minViewW",.statement),
  ("TreeWork.placed",.statement),("TreeWork.sought",.statement)]

private def text : List (String × Bound) := [
  ("Sfnt.RecordSpan.searchW",.statement),("Sfnt.groupSearchW",.statement),("Sfnt.Glyf.outlineAux",.visits),("Sfnt.Gsub.coverage",.balanced)]

private def view : List (String × Bound) := [
  ("LocalState.visit",.levels),("Node.mapMessages",.replaced),("Node.overridesAt",.statement),
  ("Node.propagate",.replaced),("OutlineGroup.visit",.replaced),("Walk.fold",.replaced)]

private def tree : List (String × Bound) := [
  ("IncrementalPaint.sameDraw",.levels),("IncrementalPaint.sameList",.levels),("IncrementalPaint.visit",.levels),
  ("Keyed.atPathCounted",.statement),("Keyed.collect",.levels),("Keyed.resolve",.levels),
  ("Keyed.scanCounted",.statement),("LaidOut.buildPaint",.levels),("LaidOut.matchesTree",.levels),
  ("LaidOut.cover",.statement),("LaidOut.project",.levels),("Lifecycle.gather",.levels),("Lifecycle.history",.statement),
  ("Lifecycle.roster",.bucket),("LocalState.descend",.levels),("MeasuredTree.attach",.levels),
  ("MeasuredTree.cover",.statement),("MeasuredTree.prepare",.levels),("Node.check",.levels),("Node.count",.statement),
  ("Node.cover",.statement),("Node.cut",.statement),
  ("Node.mixed",.statement),("Node.overridesAt",.statement),("Node.propagate",.replaced),
  ("PaintedTree.compile",.levels),("PaintedTree.prepare",.levels),("PaintedTree.seek",.levels),("PaintedTree.after",.levels),("Reconcile.atPath",.levels),
  ("Retained.buildAt",.levels),("Retained.count",.statement),("Retained.cover",.statement),
  ("Retained.secretsOnto",.levels),
  ("Retained.shape",.levels),
  ("Spans.layered",.levels),("Spans.run",.levels),
  ("Transactions.collect",.levels),("Transactions.presented",.statement),("Transitions.entering",.levels),
  ("Transitions.scan",.levels),("TreeArena.pack",.levels)]

private def app : List (String × Bound) := [
  ("LaidOut.veil",.statement),("Latency.play",.statement),("Login.changes",.statement),("Login.stripped",.statement),
  ("Node.veil",.statement),
  ("Retained.veil",.statement),
  ("Route.dealt",.statement),("Route.tellKeys",.replaced),
  ("Runtime.needsCapture",.levels),("ScrollMotion.install",.levels),("Storage.Memory.run",.bucket),
  ("Vsync.run",.statement),("Vsync.timerRun",.statement),("WindowAnimation.Controls.stage",.bucket),
  ("WindowRoster.sole",.bucket),("Windows.Machine.restrain",.bucket),("Windows.absorb",.bucket)]

private def events : List (String × Bound) := [
  ("A11y.collect",.levels),("A11y.preorder",.statement),("Box.snap",.levels),("DebugPaint.visit",.levels),
  ("HitTarget.chain",.statement),("HitTarget.collect",.levels),("HitTarget.gather",.statement),
  ("HitTarget.paintOrder",.levels),("HitTarget.search",.statement),("KeyState.update",.bucket),
  -- One call for each level of a placed tree (`layout_depth`). The children of a node are a loop (`List.flatMapTR`).
  ("LaidOut.words",.levels),
  ("LayoutCheck.tree",.statement),("LayoutNode.count",.statement),("LayoutNode.prepare",.levels),
  ("LayoutScratch.prepare",.levels),("Magnify.run",.statement),("Pointing.anywhere",.levels),
  ("UITest.App.magnify",.script),("Validator.loopW",.statement),("mirror",.statement),
  ("mirrorFrames",.statement)]

private def raster : List (String × Bound) := [
  ("Clip.bounds",.levels),("Clip.cov",.levels),("Damage.nested",.levels),("Damage.same",.levels),
  ("Damage.sameChildren",.levels),("Damage.siblings",.levels),("Deflate.Ref.rev",.bits),
  ("Deflate.deflateStoredFrom",.replaced),("DisplayList.Bounds.atMap",.levels),
  ("DisplayList.Bounds.children",.levels),("DisplayList.checkChildren",.levels),
  ("DisplayList.checkClip",.levels),("DisplayList.checkNode",.levels),("DisplayList.cull",.levels),
  ("DisplayList.cullChildren",.levels),("DisplayList.depth",.statement),("DisplayList.eval",.levels),
  ("DisplayList.evalChildren",.levels),("DisplayList.nodes",.statement),("DisplayList.spares",.levels),
  ("DisplayList.sparesAll",.levels),("Inflate.blocksW",.statement),
  ("Inflate.codesW",.statement),("Inflate.decodeGoW",.statement),("Inflate.readLengthsW",.statement),
  ("Occlusion.select?",.levels),("Parallel.bands",.bands),("Parallel.run",.levels),("Parallel.start",.bands),
  ("Raster.Coverage.natSum",.statement),("Raster.FillProof.psum",.statement),
  ("Raster.SmallSort.before",.statement),("Raster.SmallSort.behind",.statement),
  ("RenderWork.clipNodes",.statement),("RenderWork.measure",.statement),
  ("RenderWork.measureChildren",.statement),("RenderWork.visit",.statement),
  ("RenderWork.visitChildren",.statement),("instDecidableEqClip.decEq",.levels)]

private def audio : List (String × Bound) := [
  ("Audio.Mac.carry",.replies),("Audio.Wav.chunksBytes",.statement),("Audio.decodePairs",.replaced),
  ("Pulse.Client.frames",.statement)]

private def bus : List (String × Bound) := [
  ("AtSpi.keyText",.replaced),("AtSpi.visit",.bucket),("DBus.Client.State.cancel",.balanced),
  ("DBus.Client.hello",.balanced),("DBus.Export.build",.balanced),("DBus.Export.invoke",.balanced),
  ("DBus.Wire.Message.indices",.busLevels),("DBus.Wire.Message.unique",.balanced),
  ("DBus.Wire.Signature.Stack.size",.statement),("DBus.Wire.Ty.bounded",.signature),
  ("DBus.Wire.Ty.codes",.signature),("DBus.Wire.Value.nodes",.statement),("DBus.Wire.Value.pairs",.balanced),
  ("DBus.Wire.Value.putAt",.busLevels),("DBus.Wire.Value.putAt._boxed",.busLevels),
  ("DBus.Wire.Value.readAt",.busLevels),("DBus.Wire.Value.readAt._boxed",.busLevels),
  ("DBus.Wire.Value.same",.busLevels),("DBus.Wire.Value.sameEntries",.busLevels),
  ("DBus.Wire.Value.sameList",.busLevels),("DBus.Wire.Value.within",.busLevels),
  ("DBus.Wire.typeCodes",.signature),("IBus.Wire.Text.decodeW",.statement)]

private def x11 : List (String × Bound) := [
  ("Driver.XHost.commands",.queue),("Driver.XHost.copies",.few),("Driver.XHost.farewell",.few),
  ("X11.RandR.Work.ids",.statement),("X11.RandR.Work.rows",.statement),("X11.RandR.records",.balanced),
  ("X11.Shm.Pool.planAll",.few),("X11.XSettings.records",.balanced),("X11.XSettings.recordsW",.statement)]

private def wayland : List (String × Bound) := [
  ("Wayland.Backend.History.applied",.statement),("Wayland.DataDevice.Request.encodeAll",.few),
  ("Wayland.Registry.State.globals",.balanced),("Wayland.Registry.State.retire",.balanced),
  ("Wayland.Registry.clients",.statement),("Wayland.Seat.Work.keysW",.statement),
  ("Wayland.Seat.Work.strikeW",.statement),("Wayland.Seat.words",.statement),
  ("Wayland.Wire.Arguments.parseW",.statement),("Wayland.XkbKeymap.Work.actionsW",.statement),
  ("Wayland.XkbKeymap.Work.decodeW",.statement),("Wayland.XkbKeymap.Work.keycodesW",.statement),
  ("Wayland.XkbKeymap.Work.levelsW",.statement),("Wayland.XkbKeymap.Work.splitW",.statement),
  ("Wayland.XkbKeymap.Work.symbolW",.statement),("Wayland.XkbKeymap.Work.symbolsW",.statement),
  ("Wayland.XkbKeymap.Work.tokenizeW",.statement),("Wayland.XkbKeymap.cells",.statement),
  ("Wayland.XkbKeymap.keycode",.balanced),
  ("Wayland.XkbKeymap.keycodes",.balanced)]

private def desktop : List (String × Bound) := [
  ("Mac.Ax.Snapshot.prepare",.bucket),("Mac.Loop.readOn",.queue),("Mac.Menu.Build.add",.bucket),
  ("Mac.Merge.Held.run",.replaced),("Mac.Surfaces.upload",.few),("Win.Clipboard.lines",.replaced)]

private def leaf (label : String) (n : Nat) : Node Nat :=
  {kind := .text, props := {label}, handlers := {onTap := some n}}

/-- A tree with different numbers of children, so that a wrong order or a lost child shows. -/
private def bush : Nat → Nat → Node Nat
  | 0,k => leaf s!"{k}" k
  | d+1,k => {kind := .vstack, key := some (.int k), handlers := {onTap := some k}
              props := {label := s!"{d}-{k}", environment := if k % 2 = 0 then #[("k",.int k)] else #[]}
              children := (Array.range (k % 4)).map fun i => bush d (3 * k + i + 1)}

private def texts : Nat → Node Nat → List String
  | 0,_ => []
  | d+1,n => s!"{n.props.label} {repr n.handlers.onTap} {repr n.key}" :: n.children.toList.flatMap (texts d)

private def contexts : Nat → EnvTree → List String
  | 0,_ => []
  | d+1,t => s!"{repr t.here.bindings}" :: t.children.toList.flatMap (contexts d)

-- The recursions again, because compiled code of the library uses the loops.
private def mapped (f : Nat → Nat) : Nat → Node Nat → Node Nat
  | 0,n => n
  | d+1,n => {n with handlers := n.handlers.mapMessages f, children := n.children.map (mapped f d)}

private def spread : Nat → Env → Node Nat → EnvTree
  | 0,e,_ => ⟨e,#[]⟩
  | d+1,e,n => ⟨e.enter n.props,n.children.map (spread d (e.enter n.props))⟩

private def outline : Nat → Nat → OutlineNode Nat
  | 0,k => {value := k}
  | d+1,k => {value := k, children := (Array.range (k % 4)).map fun i => outline d (3 * k + i + 1)}

-- An entry that divides by five is closed.
private def visible : Nat → Nat → OutlineNode Nat → List (Nat × Nat)
  | 0,_,_ => []
  | fuel+1,depth,n => (n.value,depth) ::
    if n.value % 5 = 0 then [] else n.children.toList.flatMap (visible fuel (depth + 1))

private def loops : IO Nat := do
  let mut bad := 0
  for k in [0,1,2,3,7,11] do
    let n := bush 5 k
    bad := bad + (← expect s!"mapped messages {k}"
      (texts 9 (n.mapMessages (· * 2)) == texts 9 (mapped (· * 2) 9 n)))
    bad := bad + (← expect s!"environments {k}"
      (contexts 9 (n.propagate ⟨[("root",.unit)]⟩) == contexts 9 (spread 9 ⟨[("root",.unit)]⟩ n)))
    let roots := #[outline 4 k,outline 3 (k + 1)]
    let rows := OutlineGroup.rows (μ := Nat) roots id toString (fun x => ⟨x % 5 != 0,fun _ => x⟩) id
    let shown := roots.toList.flatMap (visible 9 0)
    bad := bad + (← expect s!"outline {k}" (rows.toList.map (·.key) == shown.map fun x => some (.int x.1)))
  return bad + (← expect "the trees differ" (texts 9 (bush 5 7) != texts 9 (bush 5 11) &&
    (texts 9 (bush 5 7)).length > 20))

/-- Values of every kind, with an order and a depth that matter. -/
private def values : Nat → List Value
  | 0 => [.unit,.bool true,.bool false,.int 3,.int (-3),.string "a\"b",.string "",.bytes ⟨#[1,2]⟩,.list [],.record []]
  | n+1 =>
    let xs := values n
    let some := xs.take 4 ++ xs.drop (xs.length - 3)
    xs ++ some.map (fun v => .list [v]) ++ some.map (fun v => .list [v,.unit]) ++ some.map (fun v => .list [.unit,v]) ++
      some.map (fun v => .record [("x",v),("y",.int 1)]) ++ some.map (fun v => .record [("y",v),("x",.int 1)]) ++
      some.map (.variant "x") ++ some.map (.variant "y")

-- The recursions again, because compiled code of the library uses the loops.
private def alike : Nat → Value → Value → Bool
  | 0,_,_ => false
  | d+1,a,b => match a, b with
    | .unit,.unit => true
    | .bool x,.bool y => x == y
    | .int x,.int y => x == y
    | .string x,.string y => x == y
    | .bytes x,.bytes y => x == y
    | .list xs,.list ys => xs.length == ys.length && (xs.zip ys).all fun p => alike d p.1 p.2
    | .record xs,.record ys => xs.length == ys.length &&
      (xs.zip ys).all fun p => p.1.1 == p.2.1 && alike d p.1.2 p.2.2
    | .variant s x,.variant t y => s == t && alike d x y
    | _,_ => false

private def printed : Nat → Value → String
  | 0,_ => ""
  | d+1,v => match v with
    | .unit => "Value.unit"
    | .bool b => s!"(Value.bool {b})"
    | .int i => s!"(Value.int {i})"
    | .string t => s!"(Value.string {t.quote})"
    | .bytes b => s!"(Value.bytes {b.data.toList})"
    | .list xs => s!"(Value.list [{", ".intercalate (xs.map (printed d))}])"
    | .record fs => s!"(Value.record [{", ".intercalate (fs.map fun f => s!"({f.1.quote}, {printed d f.2})")}])"
    | .variant t p => s!"(Value.variant {t.quote} {printed d p})"

private def valueLoops : IO Nat := do
  let vs := values 3
  let wrong := vs.flatMap fun a => (vs.filter fun b => (a == b) != alike 9 a b).map fun b => (a,b)
  let texts := vs.filter fun v => v.toText != printed 9 v
  return (← expect s!"{vs.length} values, {vs.eraseDups.length} different" (vs.eraseDups.length ≥ 100)) +
    (← expect s!"comparison, {wrong.length} wrong" wrong.isEmpty) +
    (← expect s!"text, {texts.length} wrong" texts.isEmpty)

/-- What bounds the stack of a function of Lean's library. -/
private inductive LibraryBound where
  /-- One call for each halving of the input, or for each level of a balanced tree. -/
  | halving
  /-- A short input: tables of a font (256), characters of a replacement (`TextEvent.replaceable`), pressed buttons
  and the path from the root to one view. -/
  | short
  /-- The loop calls itself through the monad. Here the monad is `Id` or `Option`, and the call is the last action.
  Cases of `core.stress` run it for 1,000,000 rounds. -/
  | monad
  /-- A bucket of a hash table. -/
  | bucket
  /-- `Mac.carry`, one round for each command of one step of a sound device. -/
  | commands
  /-- The text of an error or a value of this side, for a message to a developer. -/
  | message
  /-- In statements and checks of tests only. -/
  | statement
  deriving Repr

private def library : List (String × LibraryBound) := [
  ("Array.foldlMUnsafe.fold",.monad),("Array.foldrMUnsafe.fold",.monad),("Array.forIn'Unsafe.loop",.monad),
  ("Array.mapFinIdxMUnsafe.map",.monad),
  ("Array.mapMUnsafe.map",.monad),("List.MergeSort.Internal.mergeSortTR₂.run",.halving),
  ("List.MergeSort.Internal.mergeSortTR₂.run'",.halving),("List.decidableBAll",.short),
  ("List.decidableBEx",.statement),("List.foldlM",.commands),("List.foldr",.statement),("List.instDecidablePairwise",.short),
  ("List.forIn'.loop",.monad),("List.mapM.loop",.monad),("Std.DHashMap.Internal.AssocList.foldlM",.bucket),
  ("Std.DHashMap.Internal.AssocList.replace",.bucket),("Std.DTreeMap.Internal.Impl.maxView",.halving),
  ("Std.DTreeMap.Internal.Impl.minView",.halving),
  ("Std.Format.spaceUptoLine",.message),("Std.Format.spaceUptoLine'",.message),("Subarray.mergeSort",.halving)]

private def libraryUse : IO Nat := do
  let found := libraryCalls% [LeanGtk.Core,LeanGtk.Tree,LeanGtk.View,LeanGtk.Event,LeanGtk.Widgets,LeanGtk.Layout,
    LeanGtk.Style,LeanGtk.Anim,LeanGtk.A11y,LeanGtk.Text,LeanGtk.Graphics,LeanGtk.Audio,LeanGtk.App,LeanGtk.Test,
    LeanGtk.Backend]
  let planted := libraryCalls% [Tests.Kit.DeepControl]
  let names := library.map (·.1)
  let new := found.filter (!names.contains ·)
  let gone := names.filter (!found.contains ·)
  return (← expect s!"library functions without a reason: {new}" new.isEmpty) +
    (← expect s!"library functions that are gone: {gone}" gone.isEmpty) +
    (← expect s!"planted library call, {planted}" (planted == ["List.zip"]))

/-- A dashed line has all its edges after the rounds that the stroker allows. Half of them are not enough, so the
check can fail. -/
private def rounds : IO Nat := do
  let pen := Raster.Stroke.Pen.make (Raster.Stroke.userToSub Aff.id) (1/2) {}
  let mut bad := 0
  for (name,dash,offset) in [("even",#[3,2],0),("odd",#[1,2,5],-7),("dots",#[0,4],0),("late",#[2,9,1,1],12)] do
    let some (arr,per,ph) := Raster.Stroke.dashSetup {dash, dashOffset := offset} |
      return ← expect s!"dash pattern {name}" false
    let points := #[(⟨0,0⟩,false),(⟨9000,300⟩,false),(⟨9000,300⟩,true),(⟨40,7000⟩,false)]
    let segs := Raster.Stroke.mkSegs pen .pen points
    let st := Raster.Stroke.dashStartGo arr ph arr.size 0 0
    let walk (n : Nat) := Raster.Stroke.dashLoop {cap := .round} 0 pen segs arr n {idx := st.1, rem := st.2} #[]
    let most := segs.size + Raster.Stroke.dashEstimate arr per segs + 1
    bad := bad + (← expect s!"dash pattern {name}, all rounds"
      ((walk most).size > 20 && (walk most).size == (walk (4 * most)).size))
    bad := bad + (← expect s!"dash pattern {name}, half the rounds" ((walk (most / 2)).size < (walk most).size))
  return bad

private def areas : List Area := [
  area% "core" [LeanGtk.Core] core,
  -- Both are functions of fonts. Nothing uses stack for a unit of a text.
  area% "text" [LeanGtk.Text] text,
  area% "view" [LeanGtk.View,LeanGtk.Widgets,LeanGtk.Tree.Env,LeanGtk.Core.Walk] view,
  area% "tree" [LeanGtk.Tree] tree,
  area% "app" [LeanGtk.App] app,
  area% "layout and events" [LeanGtk.Layout,LeanGtk.Event,LeanGtk.Style,LeanGtk.Anim,LeanGtk.A11y,LeanGtk.Test] events,
  area% "raster" [LeanGtk.Graphics,LeanGtk.App.Fast.Blit] raster,
  area% "audio" [LeanGtk.Audio,LeanGtk.Backend.Pulse,LeanGtk.Backend.Audio] audio,
  area% "bus" [LeanGtk.Backend.DBus,LeanGtk.Backend.IBus,LeanGtk.Backend.AtSpi,LeanGtk.Backend.Portal] bus,
  area% "X11" [LeanGtk.Backend.X11] x11,
  area% "Wayland" [LeanGtk.Backend.Wayland] wayland,
  area% "macOS and Windows" [LeanGtk.Backend.Win,LeanGtk.Backend.Mac] desktop,
  area% "other parts of a backend" [LeanGtk.Backend.Headless,LeanGtk.Backend.HeadlessHistory,
    LeanGtk.Backend.Interface,LeanGtk.Backend.Jobs,LeanGtk.Backend.LateQueue,LeanGtk.Backend.PlatformCapabilities,
    LeanGtk.Backend.Posix,LeanGtk.Backend.Authentication] [("Authentication.Hold.event",.balanced)]]

-- The modules of the files below a directory.
private def modulesOf (dir : System.FilePath) : IO (List String) := do
  let files ← dir.walkDir
  return files.toList.filterMap fun f =>
    if f.extension == some "lean" then some (".".intercalate (f.withExtension "").components) else none

/-- The files whose module no area has read. The files in `Tests/Core/RecursionUnlinked.lean` are checked there when
it is compiled, because the test program must not link the drivers of all systems. A statement or a proof is in no
program. -/
private def missing (files read unlinked : List String) : List String :=
  files.filter fun m => !["LeanGtk.Spec.","LeanGtk.Proofs."].any (m.startsWith ·) && !read.contains m &&
    !unlinked.contains m

private def unread : IO Nat := do
  let files ← modulesOf "LeanGtk"
  let read := areas.flatMap (·.2.1)
  let text ← IO.FS.readFile "Tests/Core/RecursionUnlinked.lean"
  let unlinked := (text.splitOn "\n").filterMap fun l =>
    if l.startsWith "import LeanGtk." then some (l.drop 7).toString else none
  let new := missing files read unlinked
  return (← expect s!"modules that no list reads: {new}" new.isEmpty) +
    (← expect "files were found" (files.length > 500)) +
    (← expect "a new module is noticed" (missing ["LeanGtk.App.New","LeanGtk.Spec.New","LeanGtk.App.Route"] read unlinked ==
      ["LeanGtk.App.New"])) +
    (← expect "a driver that is not read is noticed" ((missing files read []).contains "LeanGtk.Driver.Mac"))

/-- Functions that use stack, and the loops that replaced some of them. -/
def suite : Suite where
  name := "core.recursion"
  run := do
    return (← control) + (← loops) + (← rounds) + (← valueLoops) + (← libraryUse) +
      (← areas.foldlM (fun n a => return n + (← compare a)) 0) + (← unread)

end Tests.Core.Recursion
