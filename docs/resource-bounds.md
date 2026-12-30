# Resource inventory

This is the §7a coverage table for [the verification plan](../review/PLAN.md).
It covers the production toolkit including the Wayland clipboard and repeat changes
in #55. It groups fields with a common lifetime. Each source name is relative to
`LeanGtk/`, with the `.lean` suffix omitted. The owner column names the object
that keeps a reference across calls. A check on a value supplied to a function
happens **after** its producer has allocated that value.

* Q means `Limits.eventQueue` entries, D means `displayReply` bytes, C means
  `clipboard` bytes, P means `paragraphBytes` UTF-8 bytes, S means `side` pixels,
  N means `nodes`, K means `children` and H means `treeDepth` levels.
* **Reject** means a pure operation returns an error without a successor.
  The caller may still own the entire prior state and argument. **Replace**
  releases the old reference on success. No suffix survives replacement
  unless listed. Neither convention implies native cleanup or unique ownership.
* Names in the last column identify existing results in `Spec` and `Proofs`
  or local structure invariants. A check alone is implementation evidence.
  **Open** means no end-to-end bound is established here. A count says nothing
  about captured functions, model sizes, heap bytes, work or resident memory.
  The task names in that column identify follow-up work.

## Application and per-window storage

| Owner and source | Admission and unit | Drain, suffix and failure | Coverage and remaining work |
|---|---|---|---|
| Raw events, `App/Queue.EventQueue.offerRaw` | Q events, test space or coalesce adjacent motion | Consume FIFO. If no merge fits, return the offered event unchanged | `event_queue`. Open producer retry storage |
| Messages, `App/Queue.MsgQueue.offer`, `drainFrame` | Q messages before append | Take oldest up to `msgsPerFrame`, leave suffix. Full returns the message | `message_queue`, `message_drain`. Open message bytes |
| Per-window host, `App/Host.offer`, `drain`, `App/Runtime.finish` | Q pending items in queue. Fan-out from routing or subscription callbacks already materialized | Budgeted portion, stale owner checks on delivery, overflow list returned in `retry` | `runtime_bounds` covers `stepWith`. What is left over in `retry` is at most `nodes` messages: `native_lists_bounded`, `embed_lists_bounded`, `window_lists_bounded` |
| Host timers, `App/Scheduler.offer`, `App/Host.reconcile`, `clock` | Q timer entries before insertion, subscriptions supplied as lists | Cancel or fire, periodic timers rearm. Blocked registrations produce slots and diagnostics | `Timers.bounded`, `Host.due_limit`. `subscription_total`, `blocked_slots_bounded`, `menu_rows_bounded` and the limits for lists of 7b.lists |
| Shared model, `App/Windows.start`, `capture`, `absorb`, `register` | One model, program environment, subscriptions, policy grants and config. No generic byte metric for σ, μ, ε, ρ, callbacks or lists | Updates replace shared model and subscriptions. Failed publication can retain old window data alongside newer model | Subscriptions and their shortcuts have the limit `nodes` (7b.lists). **Open** and not measurable: the model, messages and captured values |
| Roster, `App/Scene.Scene.checked`, `App/WindowRoster.advance`, `App/Windows.arrange`, `publishWith` | K declarations including primary, P per checked name/title, S per device axis. Scene exists before checks | Rebuild order, births, suppression and window map, preserve surviving owners, drop omitted keys. Invalid scene keeps committed roster | Local checks. `window_roster_bounded` for old and new windows, `added`, `reopen` and `pointed` |
| Window driver, `App/Windows.absorb`, `drain`, `again`, `resume` | `Machine.todo` includes owner-qualified retry and publication inputs outside the host cap | Drain a prefix, retain tail and generated retries through pumps. Retired destinations need disposal | `window_runtime_kept`, `window_runtime_progress` for one input. `window_roster_bounded` for the turns in `todo`, `window_lists_bounded` for the messages in them. The size of a message cannot be measured |
| Command producer, `App/Windows.Machine.waiting`, `issueAll`, `flush`, `App/Windows.Restricted.checkedFlush` | X11: `commands` waiting and decided in one turn, `commandBytes` of their text, checked by `Machine.allow` before the turn is kept. Stored count `Machine.weight`. Lists built by init and update exist before that | Consume ordered prefix, keep blocked command and suffix, deny unauthorized records. Over the limit the turn is a typed error | `turn_admission`, `window_backlog_bounded`, `window_backlog_progress`, `window_runtime_run`, `restricted_queue_order`. The other hosts ask the same: `native_backlog_bounded`, `embed_backlog_bounded`, `headless_backlog_bounded` |
| Clipboard slot, `App/Windows.place`, `queuePaste`, `App/Clipboard.request` | One serialized owner/receipt, field tickets in `pastes`, C per checked payload. Original command can retain source text or continuation | Busy holds suffix, completion releases slot, refusal returns denial. Replacement tickets keyed by owner | `field_pastes_bounded`, `restricted_paste_denied`, `selection_observation`. The slot is one command more than `commands`. Open: bytes of its original with the text that arrives |
| Task registrations, `App/Commands.builtin`, `taskDone`, `cancelDead`, `cancelAll` | Check Q jobs before inserting. Task closure already supplied | Finish or cancel by identity. Blocked issue leaves command at producer | `jobsBound`, and `Commands.issue_full` for the reason of a wait |
| Effect registrations, `App/Commands.issue`, `run`, `effectDone`, `acknowledge` | Check Q effects before insertion. Payload and receipt constructed separately | Complete by ID, preserve unissued suffix. Stale completion must not release newer work | `effectsBound`, and `Commands.issue_full` for the reason of a wait |
| Activation per route, `App/Activation.issue`, `observe`, `choose`, `tick` | One serial/time per accepted gesture or menu choice, stored count `size`. X11: at most `activations` in each window, checked by `Machine.allow` | Filter strictly expired records on tick. Failed use does not free a record. Over the limit the turn is a typed error, no live record is dropped | `activation_ledger_bounded`, `deadline_recorded`, and for the other hosts `native_activation_ledger_bounded`, `embed_backlog_bounded`, `headless_backlog_bounded` |
| Worker registry, `Backend/Jobs.State.issue`, `probe`, `deliver`, `pop`, `forget` | Q active plus waiting task replies. Q parked effects, and 2Q parked plus queued effect replies including the empty ones of refused effects. Host handles opaque | Pop answers or retire owner. An effect over Q is refused with an empty reply, and with Q effect replies queued it is an error | `task_registry_bounded`, `late_effect_bounded`. Open: a cancelled thread may run on without a handle |
| Late replies, `Backend/LateQueue.put`, `take`, `stop`, `Driver/Late` | Q before FIFO append to front/back representation | Reject overflow, reverse back when needed, end clears queue. Thread may still own reply | `late_queue_bounded` for the queue. Open concurrent ownership and wakeup retries |
| Tile scheduler, `App/Tasks.State.replan`, `finish`, `plan`, `complete`, `retain` | Q waiting, `workers` running. Resident images subject to slot and cost budget. Wants built before planning | Replan cancels obsolete tasks, fill free slots, evict outside fit, keep failed cells in current plan | `Core.Valid` invariants. Open producer wants, transient decoded images and cancellation overlap |
| Window output and embedding, `App/Windows.Output`, `App/Runtime.finish`, `App/Embed`, `Backend/Headless` | Processed messages, events, receipts, errors, refusals, frames and present ops, no batch byte cap. Headless pumps at most Q rounds | Caller owns transcript, deferred commands, blocked slots, surfaces and step history. Exhausted pump can reject | **Open** output lifetime and retained user histories, 7b.OutputBytes |
| Optional client state, `App/Storage.Memory.run`, `App/Fs`, `App/PdfShell`, `App/NesShell`, `App/SoundBoard` | Key/value entries, directories, undo/redo, frames, drops, sounds and playing lists under program control | Replace/remove on program action, otherwise persist including after a failed action | **Open** application data. Exclude or meter explicitly in 7b.app |

## X11 connection, host and services

Paths here start at `Backend/X11/` unless qualified. Separate the server-facing
byte batches from the logical receipts delivered to the host.

| Owner and source | Admission and unit | Drain, suffix and failure | Coverage and remaining work |
|---|---|---|---|
| Multi input, `Multi.State.enqueue`, `take`, `turn` | Check expanded cost against Q before appending across all windows, including each key in a batch | Empty/closing offer unchanged, over-cap reject. Delivery, replacement and shutdown remove work | `multi_input_initial`, `multi_input_admission`, `multi_pending_input_bounded` cover the starts specified in `Spec/Stability/WindowBounds`. Open payload sizes and independent restricted startup |
| Reader, `Multi.State.accept`, `read`, `need`, `tail`, `Loop.State.localInput`, `Host.readDisplay` | D incomplete bytes checked by need, host read limit. Native read and supplied display bytes exist first | Keep partial packet and unread suffix, stage read around clock, protocol error rejects, EOF disconnects | `x11_unread_bounded` for the whole array of the reader. Open host `buf`, staged input and decode temporaries |
| `Multi.State.commit`, `stage`, `ahead` | Check removed plus added ≤ Q and frames ≤ Q **separately** before building actions. Up to 2Q from those tests | Stage one remove/create/metadata in order, retain rest behind wire work. Exit clears actions, errors reject | `display_changes_bounded`, `display_changes_ordered`, `display_changes_progress`. `x11_frame_pixels_bounded` for the bytes of the frames |
| `Windows.State.add`, `advance`, `openWindow`, `closeWindow`, `close` | Q pending jobs checked on add, Q tickets, Q recent keys. Packet operations, auth handles, slots, opening, refresh and retirement state separately owned | Poll transmits jobs, replies discharge tickets, removal waits on retirement, close queues cleanup. Reject invalid/overfull requests | `display_changes_bounded` for jobs, tickets and deferred events over whole runs. `x11_request_bytes_bounded` for their bytes, `x11_session_bounded` after the end |
| `Windows.State.receiveBatches`, `resume`, `reload`, `install`, `randr` | Q deferred messages and Q expanded events checked separately. Keep keymap, pending refresh and monitor snapshot decoded from replies | Replay after mapping, replace successful snapshot, superseded query can trigger reread. Rejected map may retain fallback | `display_changes_bounded` for the deferred events. `x11_xkbmap_bounds`, `randr_reply_consumed` are local. `x11_tables_bounded` for the kept tables, in bytes on the wire |
| `Multi.iteration`, `completeBatch`, `Session.frameRequests`, `Present` | At most min(Q, quantum) iterations. Packet already constructed when checked against D. Check byte sum before selected appends. Frame op and split packet counts checked separately | Stop at byte boundary with unconsumed wire work. Oversize packet rejects. Batch also owns uploaded owners, outputs, attach, fills, released and refused arrays | `display_output_bounded` for every step, `display_output_waits`, `frame_pixels_bounded`. `x11_frame_pixels_bounded` for the pixels of the copies |
| `Loop.State.sent`, `plan`, `Host.exchange`, `farewell` | Host holds display bytes and offset plus service/IME writes. A short write can retain the **entire** original buffer | Advance by confirmed prefix only, stall deadline or failure terminates transport, farewell has separate retries | `partial_write_bounded`, `partial_write_ordered`, `partial_write_stall`, `partial_write_reads`. The bytes that the socket holds belong to the system |
| `Shm.Pool.create`, `Share.plan`, `Windows.State.prepare`, `Host.submit`, `copies` | ≤3 slots per pool. Slots × bytes ≤ 4S² and < 2³¹. Host mappings, pending ops and fill arrays distinct | Busy until completion. Detach/release or abandon and fall back on refusal. Host memory can outlive window | `Pool.count`, `Pool.budget`, `shared_memory_bounded`, `shared_memory_step`, `shared_memory_unanswered`. `x11_request_bytes_bounded` for the bytes of the fallback copies |
| `Sequence.State.issue`, `read`, `Ids.insert`, `acknowledge`, `Resources`, `Atoms.checked` | Sequence capacity min(Q,65535), Q ID rows, Q atom entries and Q pending queries with D total name bytes | Barrier or reject when full. Replies retire serial prefixes, destroy waits for acknowledgement. Atom cache lives with connection | Local `Delivery.Valid`, ID and atom structure fields. Open ancestor/ref lists, operation payloads and allocation peaks |
| `Pointer.State.point`, `forget`, `poll`, `SettingsWatch.State.poll`, `delivered`, `WmState`, `Startup` | Cursor cache, per-window wishes, refused requests, properties, icons and settings. D settings packet check. Icon arrays supplied by host | Replace wishes/preferences, forget window, release cursor resources, recover/refuse stale settings | `x11_cursors_bounded`. Pending properties are among the requests, `x11_request_bytes_bounded`. The rest has types of fixed size |
| `SelectionWire.State.submit`, `tick`, `SelectionPeer`, `Selection`, `Windows.State.takeSelection` | One task/completion/cleanup transaction. Held clipboard and primary, sender and receiver bytes cost separately, C per checked payload | Finish, timeout or local result leaves completion until taken. Incremental transfers retain suffix. Disconnect resets state | `submit_busy` covers occupancy. `x11_contents_bounded` for all contents together |
| `XdndWire.State`, `XdndPeer`, `Windows.State.setXdnd`, `driveXdnd`, `xdndTick` | Wanted, posted and enabled windows, one drag protocol, file payloads and auth handles | Update advertised windows, finish or expire transfer, disconnect. Failed actions can retain prior advertisement | `x11_drop_windows_bounded`, `x11_contents_bounded`. Open URI expansion |
| Legacy `Backend.State.offer`, `commit`, `Session.State.add`, `receive`, `step` | Q input items, checks for jobs/tickets/deferred events, D packet batches. Separate commands, retries and uploads | Advance input or poll, defer on keymap refresh, retain blocked suffix, reject overflow | Open legacy producer and aggregate. Multi theorem does not cover this path |
| `InputMethod.State.filter`, `drain`, `retire`, `Backend/IBus/{Adapter,Service,Wire}` | Pending keys, fallback events and text attributes. Wire checks P, D and attribute counts against K/N | Consume matching answer, timeout/retirement drains fallback. Pending key copies can coexist with bus buffers | `x11_input_method_bounded` for the keys and texts |
| `Loop.Service.collect`, `State.serviceStep`, `orphans`, `Host.replies` | Q queued receipts and D capture charge checked with defaults. The batch that goes over is kept whole for failure answers, at most `commands` receipts through `Machine.allow`. A service that is over takes no later batch, whose commands are answered at once through `State.tooLate` | Service work removes head, disconnect turns leftovers into answers. Notices, replies, entropy and staged input have separate lifetimes | `service_queue_bounded`. Open: more than Q answers at the end are one typed `busError` and no single answers |

## Other transports and native ownership

| Owner and source | Admission and unit | Drain, suffix and failure | Coverage and remaining work |
|---|---|---|---|
| Wayland objects, `Backend/Wayland/Registry.State.allocate`, `server`, `announce`, `Client.State.openWindow` | N entries and N offers, D aggregate name bytes on announcement, Q windows | Retire waits for delete_id before client ID reuse, withdraw global, close window. Reject stale or excessive allocation | `wayland_registry_retirement`, `wayland_objects_bounded` for objects, free IDs, globals and their names |
| Wayland reader, `Backend/Wayland/Backend.accept`, `inspect`, `Loop.State.recv` | D before concatenation, host capacity min(65536, remaining), descriptor depth ≤28 after native receive | Keep unread tail and one ancillary frame, consume descriptors in order, EOF with outstanding work can fail | `wayland_input_bounded`, `wayland_descriptors_bounded`. Open: the buffers of the C code and of the socket |
| Wayland seat and repeat (#55), `Seat.keyboardEvent`, `Output.check`, `KeyRepeat.press`, `step`, `Backend.receive` in `Backend/Wayland` | Q held keys on new press, keymap ≤ min(D,262144) bytes. Q aggregate events checked after expansion. One repeat key, effective rate ≤200 Hz | Release/blur/stop, one due repeat advances from now. Hold `pointerRev` until frame then deliver `pending` groups, reject excess | `wayland_input_bounded` for the events. Open keymap tables and callback amplification. Test same-clock and no-frame cases |
| Wayland clipboard (#55), `Backend/Wayland/DataDevice.State.follow`, `copy`, `read`, `unfocus`, `release` | Registry owns handles. Offer flags, active source payload C, selection and drag offers retained across events | End old offers, replace/release sources, reject invalid references. Outstanding sends can retain old payloads | `wayland_offers_bounded`: three offers. One source with one payload. Older payloads are held by the writes, see the next row |
| Wayland pipes (#55), `Backend/Wayland/Transfer.Incoming.step`, `Outgoing.step`, `Waiting.add`, `Sinks.add` | C before appending a read, C backing per send, ≤16 waiting readers, ≤8 sinks | Read through EOF, write from offset, idle retains transfer, refusal or timeout ends it. Pop next reader, remove ended sinks | `wayland_transfer_bounded`, `wayland_transfer_ends`, structure bounds, `wayland_descriptors_bounded`, `wayland_descriptor_once` for the cleanup. Open callback bytes |
| Wayland output, `Backend/Wayland/Session.append`, `enqueue`, `flush`, `Loop.batch`, `Batch.next`, `sent` | Check D aggregate display bytes after packet creation. Frame, operations, anchors, mutations, driver work and staged input separate | Retain waiting damage and byte suffix, split at descriptor anchors and 64 KiB. Reject bad offset, wait or timeout on stall | `wayland_changes_bounded`, `wayland_output_bounded`, `wayland_write_stall` |
| Wayland buffers, `Backend/Wayland/Shm.Binding.create`, `Pool.refresh`, `Loop.Draft.add`, `c/lgtk_wl.c` | Double buffer 8wh ≤ 0x7fffffff, w,h ≤ S, damage area cap min(16,Q). Before scheduling allocation check at most two live pools and total ≤ poolBudget bytes | Busy until release, merge missed areas, destroy pool when allowed. Resizing may overlap old pools | `upload_bounds`, `patches_bounded`, `wayland_memory_bounded`, `wayland_buffer_unreleased`. Open: no proof connects the model of the mappings with the C code |
| D-Bus, `Backend/DBus/{Auth,Client,Session,Pump,Export}` | Pending ≤ Q and <65536. Auth chunks, replies and writes checked against D, pump commands/messages against Q, export methods against N | Keep incomplete input, staged sends, rules, controls and serial table until dispatch/reply or disconnect. Reject failed checks | `dbus_client_replies`, `bus_connection_bounded` for every service and every run. Open: what one decoded message builds in memory |
| Portal and accessibility, `Backend/Portal/{Dispatch,Appearance,FileChooser,Notify}`, `Backend/AtSpi/Accessible` | Early appearance signals checked against Q and D, dialog paths C, notification strings P/D, derived object/child/path tables built from tree | Replace snapshot, consume signals and answers, clear on teardown. Refusal may retain current snapshot | `accessibility_table_bounded`, `portal_settings_bounded`. The dialog service keeps one request, one early answer and one dialog on the screen, by its type |
| Win32 and AppKit, `Backend/{Win,Mac}/{Backend,Loop}` | Check Q events on decoded batches. Commands, pending events, launch, work, replies, pasted text and pixel copies retained separately | Consume one input then pump tail, close clears pending events. Reject malformed batch | Open host queue and cross-thread aggregate including IME, menu and accessibility, 7b.Display |
| Mac surfaces and service, `Backend/Mac/{Surfaces,Ax,Ime,Menu}`, `c/macos/lgtk_appkit.m` | Three surface slots. Event admission checks LGTK_MAC_EVENTS and action bytes against LGTK_TRANSFER_CAP. IME waiting, AX IDs/targets and commands cost separately | Pick nonbusy slot, advance damage or forget failed slot. Consume native actions or set ENOBUFS, preserve existing content until release | Native inspection only. Open backing surfaces, transfer buffers and framework ownership |
| Windows native, `c/win/{lgtk_win,lgtk_uia}.c`, `Backend/Win/{Event,Ime,Keymap}` | Ring 4096 events, DEAD 4, ACTIONS 256. UTF-16 units, file names, UIA data and bitmaps have distinct allocations | Coalesce or queue, fault on ring overflow. Pop event/take text, retire window and references. Queued actions may outlive destination | `win_utf16_bounded` covers Lean data. Open native byte totals and stale action cleanup |
| Startup, sockets and mappings, `Driver/{Assets,Fonts,Display,Posix,Shm,Worker}`, `c/lgtk_{assets,posix,shm}.c` | File paths, font directory and authority data, sockets, temporary reads, worker handles, SHM segments and native copies | Per-call buffers end after transfer, handles retained until close/unmap/join. Read or allocation failure can leave earlier handles live | See [native calls](native-calls.md). Open aggregate, release on partial acquisition and OS buffering |
| Audio, `Audio/{Queue,Stream,Session,Voices,Wav}` | `audioQueue` frames/stream, `audioWrite` bytes/write, `audioClip` bytes/clip, `audioStreams` streams and `audioVoices` voices. Supplied clip already allocated | Consume frames, overflow policy, flush or drain, close and remove streams, retire voices. Pending actions and device slots separate | `audio_queue_memory_is_bounded`, `audio_session_is_bounded`, `wav_decode_bounded`. `audio_queues_bounded` for all streams together, `audio_copies_bounded` for conversion, resampling and voices |
| Pulse, `Backend/Pulse/{Client,Stream,Loop}` | `audioReply` bytes/frame, `Loop.maxUnsent` bytes unsent. Events, write requests, cookie paths, silent slots, alarms and stream logs separate | Offer prefix, advance on write, retain partial reply, disconnect or shutdown on failure | `pulse_client_bounded`, `pulse_loop_queue_bounded`. Open marshalled and native overlap |
| Device audio, `Driver/{Audio,DeviceAudio}`, `Backend/Audio/{Null,Mac}`, `c/{macos/lgtk_audio,win/lgtk_wasapi}.c` | Commands, chunks, notes, queues and sample lines. Native ring and period checked in frames against platform MAX_RING and MAX_PERIOD | Drain and account device demand, flush/close. Failure and callback teardown can overlap caller state | Open per-device totals including OS buffers. Native limits are implementation checks |

## Per-frame trees, caches and editing

| Owner and source | Admission and unit | Drain, suffix and failure | Coverage and remaining work |
|---|---|---|---|
| View, `View/{Basic,Builder,Memo,Stateful}`, `Tree/Node.check` | Node arrays built before validation. Check H levels, N nodes and K children. Stateful body evaluated during expansion | Reject invalid build, prior frame may survive. Memo entry holds key and all nodes until replacement | `deep_tree_refused`, `accepted_tree_depth`. Before validation: `mapped_view_refused`, `unchecked_walks`, `outline_rows_bounded` |
| Reuse, `Tree/{Retained,Reconcile,Keyed,Lifecycle,ControlState}`, `Tree/Fast/{Arena,Columns,Moves,Reconcile,Spans}` | Retained nodes, IDs, parent paths, local state, editors, callback maps, old-child indices, warnings and moves. Input trees exist before matching | Replace at successful publication, transfer reused state, remove retired owners. Prior state can remain on failure | `reconcile_steps` counts work. `reconcile_depth` bounds the levels. Open path copying, node payloads and old/new overlap |
| Layout, `Tree/Env`, `Tree/ToLayout.prepare`, `attach`, `Layout/{Protocol,Grid,Snap}`, `Layout/Fast/{Boundaries,Session}` | H/N/K checks in ToLayout preparation. Environment bindings, measured nodes, proposals, boxes, grid tracks, cached hits and diagnostics cost separately | Recompute or reuse subtree, reject invalid input, preserve previous publication on failure | `layout_linear` counts operations under its model. Open grid, closure and diagnostic bytes, 7c.Layout |
| Layout cache and scratch, `Layout/Fast/Cache.Bounded.access`, `Scratch` | Capacity in complete passes. Pool ≤ N peak slots retained, temporary pass built first | Hit leaves cache unchanged, evict oldest on miss, discard excessive buffers, reset on environment change | Structure bounds. Open byte cost per proposal and simultaneous scratch |
| Animation and transactions, `App/{Animation,ScrollMotion}`, `Tree/{Transaction,Transition,Presentation}`, `Anim/Timeline` | Current and captured snapshots, parent/lineage paths, tracks, control targets, scroll corrections, incoming and ghost arrays. Check combined incoming + ghosts against N | Advance/expire tracks, replace prior snapshot, reject overfull transitions. Duration and settle times cap time only | Open retained subtrees per ghost and repeated updates with stationary time |
| Input and focus, `App/Route`, `Event/{Validate,KeyState,Focus,Grab,Shortcut,HitTest,Pointing}`, `Event/Gesture` | Q physical keys checked before insertion. Held buttons, repairs, bindings, conflicts, focus entries, gesture state, ancestor paths and deliveries additional | Release, blur, repair, cancel or revalidate against next tree. Refused input can emit repair events | `hit_depth`, `hit_work_bound`. Open aggregate paths and expansion |
| Accessibility tree, `A11y/Tree`, `A11y/Fast/Diff`, `App/Fast/Accessibility` | Derived nodes, labels, actions, entries and child lists. Diff holds old/new values and insertions | Publish or patch then replace. Rejected update can keep previous snapshot | Open bytes, descendant paths and backend copies, 7c.Event |
| Presented front, `App/{Snapshot,Runtime,Frame}`, `Tree/{PixelStore,Paint}`, `Tree/Fast/{Paint,PaintFrame}` | Display commands, paint tree, surface 4wh, sides ≤ S on checked allocation, image sides ≤ imageSide where checked | Replace after publication. Retain prior front on failure. Damage, capture, converted pixels and exports may coexist | `surface_new_respects_side_limit`, `surface_size_bounded`, `surface_ops_keep_size`. `stored_frames_bounded` and `x11_total_bounded` for the sum |
| Layers and raster, `App/Fast/LayerFrame.layerRaster?`, `Graphics/Fast/{Tiles,Scratch}` | Target sides checked before fast canvas. Layer budget per target, tile capacity in entries, release retains ≤64S scratch bytes | Fallback on miss, evict oldest excess tiles, drop oversized scratch **after** rendering | `layer_frame_bound`. Open temporary masks, edges, gradient stops, paths, region bands and concurrent workers, 7c.Graphics |
| Page tiles, `Widgets/{TileCache,TiledCanvas}` | `request` and `receive`, Q pending and Q resident, resident pixel sum ≤ budget | Cancel/invalidate, evict to fit on receive. Stale response ignored, image supplied before validation | `tile_cache_bounds`, `tile_cache_stale`. Open total across canvases |
| Editor, `Text/{Buffer,History,EditCommands}`, `Text/Fast/Rope`, `Tree/Field` | P per checked buffer, undo budget in steps, rope size and splice checks. Stored source pieces, past, future, preedit and paste text separate | Edit clears redo, undo/redo move snapshots, trim history. Reject invalid edits preserving previous buffer | `field_texts_bounded`: at most N + 1 editors in a window, each with at most 2 · undo + 3 texts of P bytes. The clipboard has its own rows. No driver uses the rope |
| Paragraph, `Text/{Attributed,Shape,Shape2,Paragraph,BidiLayout,Search,Markdown}`, `Text/Fast/{Relayout,Reshape}` | Source bytes, clusters, spans, glyphs, lines, bidi levels/runs, search hits, segments and replacement tables. P for checked paragraphs | Rebuild changed range, reuse suffix where valid, failed parse leaves caller's prior value | `screen_text_bounded`, `screen_text_bounded_hosts`: at most P glyph records in a paragraph on the screen, shared by its lines. Open: what one layout builds before the frame is accepted |
| Fonts, `Text/Font/{Discovery,Fallback,Sfnt,Cmap,Glyf,Gpos,Gsub,Kern,Metrics,Outline}` | `fontBytes` per checked file, `glyphPoints` and `glyphDepth` per glyph. Directory results, rejection list, fallback chain, table slices and decoded tables distinct | Reuse while chain lives, reject bad font or glyph, retain alternatives | `font_directory_bounds`, `font_tables_bounds`, `outline_bounds`. Open file count and decoded lookup expansion |
| Text caches, `Text/Fast/{ShapeCache,ParagraphCache,GlyphCache,Atlas,AtlasRender}` | Shape/paragraph slots × maxBytes counts source only. Glyph slots, mask byte budget and maxCommands. Atlas page and region slots | On miss compute before retaining, skip oversized entries, trim or reset on change. Failed compute can keep old entries | Structure bounds. No driver keeps one |
| Interning, widget data, `Core/Intern.Table.intern`, `Widgets/{Disclosure,MenuBar,Toolbar,FileChooser}` | Unique values and index, outline children, menu items, directory listing, type filters already supplied | Intern table grows until dropped, widget data persists until replacement. Failed action may keep old values | **Open** application-owned count/size and recursive outline, 7b.app |

## Recursion, traversal and work

Each row identifies a separate proof boundary for §7c. Scratch belongs to
the invoking stage until return or rejection, including partial child
results on the way back up. Returned trees and slices enter the preceding
inventory. A structural decrease proves termination without providing a
uniform depth bound. Count siblings separately from nesting. A check at
the entry to a child can already use **one extra call frame** on rejection.

| Follow-up and traversal sites | Measure, admission and retained work | Current evidence and next check |
|---|---|---|
| 7c, `Tree/Node.validate`, `View/Stateful.visit` | Root level 1. Check H/N/K at current node, accumulate used count across siblings. Stateful expansion uses remaining depth | `deep_tree_refused`, `reconcile_depth`, `accepted_tree_depth`, `accepted_tree_depth_hosts`, `kept_tree_depth`. See [levels of every tree](#levels-of-every-tree-7c) |
| 7c.rec.view, `Widgets/Disclosure.visit`, `View/Map`, `Tree/Env`, `Core/Fold` | Outline height, raw mapped nodes, inherited bindings, builder iteration count. These can run before validation | `unchecked_walks`, `mapped_view_refused`, `outline_rows_bounded`, `builder_loops`. The answer for each site is in [Recursion outside the checked trees](#recursion-outside-the-checked-trees-7crec) |
| 7c.Reconcile, `Tree/Reconcile.atPath`, `withResolver`, `Tree/{Keyed,KeyedCounted,Retained,Lifecycle}` and fast equivalents | Recurse along new tree, match old children, gather callbacks, retain paths and duplicate reports | `reconcile_linear` excludes nested mixed-key reuse. `reconcile_steps` allows a factor of two per mixed block. `reconcile_depth` bounds the levels. A keyed and a positional child can select the same old child. Count table operations separately from hash/key byte work |
| 7c.Layout, `Tree/ToLayout.prepare`, `attach`, `Layout/{Protocol,Check,Mirror,Snap,DebugPaint}`, `Layout/Fast/Scratch` | Source height, prepared layout, boxes and snapped children, sibling folds and grid row/column counts. Preparation checks H/N/K at entry | `layout_depth`. See [levels of every tree](#levels-of-every-tree-7c). `layout_linear` is a step model. Fast paths are compared with the plain ones by tests |
| 7c.rec.frame, `App/{Runtime,ScrollMotion}`, `Tree/{Transaction,Transition,Presentation,PixelStore}`, `Tree/Fast/{Paint,PaintFrame}` | Snapshot walks, interpolated and outgoing trees, per-node tracks and pixel lists. Bound both previous and next tree and synthetic wrappers | `stored_frames_bounded`, `stored_frames_bounded_hosts`, `transitions_bounded`. The answer for each site is in [Between two frames](#between-two-frames-7crecframe) |
| 7c.Graphics, `Tree/Paint.buildPaint`, `compile`, `Graphics/{DisplayList,Bounds,Cull,Damage,Denote,RenderCounted}` | Display and clip nodes share N, H and K checked by `DisplayList.validate`. Group/clip/transform can expand one view into several levels | `paint_depth`. See [levels of every tree](#levels-of-every-tree-7c). `render_work_bound` covers counted rendering |
| 7c.rec.raster, `Graphics/{Fill,Flatten,Stroke,Checksum}`, `Graphics/Fast/{DenseRow,Image,Parallel,PixelFormat,SmallSort,Solid,SolidRow,Triple,TripleCursor}`, `App/Fast/Blit` | Pixels, scan rows, edges, active spans, path commands, samples, dash steps and segments per curve. Input path length separate from per-curve caps | `fill_work_bound`, `stroke_work_bound`, `dash_rounds_suffice`, `raster_rounds_suffice`, `parallel_bands_bounded`. The answer for each site is in [Loops of the rasterizer](#loops-of-the-rasterizer-7crecraster) |
| 7c.Event, `Event/{Pointing,Focus,Validate}`, `A11y/Tree`, `Backend/AtSpi/Accessible` | Presented tree depth, ordered children, accessibility projection, ancestor paths, repair list length | `hit_depth`, and `accepted_tree_depth` and `kept_tree_depth` for the tree that all of them walk. See [levels of every tree](#levels-of-every-tree-7c). `dispatch_route` concerns dispatch. Open list scans of the accessibility diff and the bus |
| 7c.hit and 7c.work, `Event/HitTest.collect`, `frontToBack`, `accepts`, `hitTest` | Build the complete ordered candidate list before find. Charge each visit, ancestor predicate, clip and acceptance call even on a miss | `hit_work_bound`, `hit_work_reachable`, `kept_hit_work`. See [levels of every tree](#levels-of-every-tree-7c). The cost of the acceptance policy itself is not counted, only its calls |
| 7c.rec.text, `Text/{Edit,Navigate,Markdown,Search}`, `Text/Unicode/Tables/Lookup`, `Text/Fast/Rope` | Clusters, pieces, spans and matches are bounded by bytes and `Limits`. Markdown does not nest spans | `text_units_bounded`, `text_results_bounded`. The answer for each site is in [Units of a text](#units-of-a-text-7crectext) |
| 7c.rec.font, `Text/Font/{Glyf,Kern,Outline,Gpos,Gsub}` | Composite depth, point count, component indices, table records and remaining bytes. Keep active composite parents until child returns | `outline_visit`, `outline_levels_suffice`, `cmap_rounds_suffice`. The answer for each site is in [Crafted fonts](#crafted-fonts-7crecfont) |
| 7c.rec.image, `Graphics/{Deflate,Inflate}`, `Graphics/Png/{Chunks,Encode,Pixels}` | Compressed bits, Huffman depth, output bytes, scanlines, chunks and palette entries. Compressed data and decoded pixels may coexist | `inflate_output_bounded`, `inflate_work_bounded`, `codec_rounds_suffice`, `png_chunks_bounded`. The answer for each site is in [Compressed pictures](#compressed-pictures-7crecimage) |
| 7c.rec.audio, `Audio/{Wav,Voices}`, `Backend/Pulse/{Client,Wire/Value}` | Chunk bytes, voices, frames, remaining tagged fields and nested values. No progress from receiving zero bytes | `wav_decode_work_bounded`, `sound_packets_bounded`, `sound_value_rounds_suffice`, `sound_reply_rounds_suffice`, `voices_work_bounded`. The answer for each site is in [Sound](#sound-7crecaudio) |
| 7c.rec.bus, `Backend/DBus/Wire/{Signature,Message,Value}` | Signature arrays/records each default to 32, depth 64 in `Ty.bounded`. Also count values, bytes, array elements and nested variants | `bus_signature_levels`, `bus_values_bounded`, `bus_message_bounded`. The work of a refused message is argued, not proved. The answer for each site is in [Messages of a bus](#messages-of-a-bus-7crecbus) |
| 7c.rec.display, `Backend/X11/{Present,Sequence,Wire/Xauth,Wire/RandRReply,XSettings,XkbMap}`, `Backend/Wayland/{Wire,Seat,XkbKeymap}`, `Backend/{Win,Mac}/Event` | Remaining bytes/records, pending serials, split packets, map entries and text units. Consume, suspend once for more input or fail | `segment_plan_bounded`, `mac_wait_bounded`, `mac_areas_bounded`, `randr_reply_work`, `xsettings_work`, `wayland_keymap_work`, `wayland_tables_work`. The answer for each site is in [Displays](#displays-7crecdisplay). The copies of a prefix when packets come in parts are bounded by `display_parts_copied` |

## Accounting and exit checks

The rule for the sum of 7b.total ([its parts and values](#the-parts-of-the-sum-7btotal)). Use a conservative sum per retained **reference** until identity
and sharing are proved. Charge a verified shared model once per session,
each independent window and generation separately, and each shared mapping
once per live allocation including detached but unreleased segments. Include
retired work, producer suffixes, old and candidate frames, driver batches and
buffers held by tasks or callbacks. Charge a slice for its full backing
allocation if it keeps that allocation alive. Report logical element counts,
encoded bytes, allocated capacities, maximum transient overlap and native
resources separately. Monotone Nat counters, timestamps, IDs and arbitrary
precision coordinates require a bit-size assumption or a bound depending on
run length. A count of slots cannot prove constant heap use over an infinite run.

The next section has the units for commands, activation records, jobs and
effects. Retry items of all windows together have a limit (`window_lists_bounded`), and so
have the unread and unsent bytes of the display and the mapped bytes of a session
(`x11_total_bounded`, `x11_driver_total_bounded`). The rules for a new unit are these. Check
before construction where the toolkit owns allocation. For generic app data,
require a bounded producer representation in the restricted profile. A check
after an arbitrary callback returns only limits retention. On saturation,
reject before side effects or reserve a bounded retry slot and stop accepting
additional work. Prove ordered prefix consumption and retry progress under
explicit service or peer readiness. A stalled peer requires bounded storage
and a defined wait, timeout or failure path.

### What the tests cover (7c.test)

| Asked for in review/PLAN.md §7 | Suites |
|---|---|
| One less, the limit and one more | `core.limit-triples` has an answer for each of the 37 limits, and a new limit does not compile without one. 25 refuse and are tested from both sides, `undo` keeps the newest, 11 bound a time, a quality or a turn. In whole sessions: `app.bounds`, `tree.depth`, `x11.display-bounds`, `wayland.display-bounds` |
| A stalled peer | `x11.display-bounds` and `wayland.display-bounds`: one that stops, one that is slow, one that sends too much. `x11.multi` for a transfer and for IBus. `pulse.loop` for the sound server: it takes no byte, then a few, then all, with one byte less than `maxUnsent`, exactly that and one more |
| Many events at one reading of the clock | `app.bounds` with three, four and five gestures, and `Tests/Kit/Backlog.lean` with the loops of the other platforms |
| Close and open again, many times | `x11.multi`: a hundred times at one reading of the clock, and the session keeps as much as after the first time. `wayland.display-bounds`: all objects given back and taken again five times |
| Partial writes and drains | `app.bounds`: thirty ends of tasks with a full queue. `x11.display-bounds`: one short write each second |
| Deep and wide trees | `tree.depth`: 7, 8 and 9 levels under a limit of 8 at every stage, and 127, 128 and 129 nested views in a window with the default limits. `core.stress`: 2²⁰ children |
| Stack of 1 MiB | `core.stress` in the gate, with every case in a process of its own |
| Memory of the process | `scripts/mem-test.sh`, on Linux, by hand. The gate does not run it |

Parts that still have no bound are in the table "Rows without a bound or without a statement" below. These tests
sample. They do not replace the statements.

## What a program can return (7b.app)

An update function is a value of the host language. It runs to its end and
builds its whole result before the toolkit sees any of it. So no check here
limits what one call allocates. The checks limit what the toolkit **keeps** and
carries out after the call.

| Quantity | Unit | Limit and default | Place of the check | At the limit |
|---|---|---|---|---|
| Commands of a session, all kinds together | commands that wait after a turn plus receipts of the turn | `Limits.commands`, 65 536 (new) | `Windows.Machine.allow`, first step of the X11 `State.commit` | `limitExceeded commands`, the turn is not kept |
| Text in those commands | UTF-8 bytes of clipboard text, addresses, notification fields, dialog title and types, dragged text and announcements | `Limits.commandBytes`, 64 MiB (new) | same | `limitExceeded commandBytes` |
| Live user activations of one window | records younger than `activationWindow` | `Limits.activations`, 65 536 (new) | same | `limitExceeded activations` |
| Messages outside the queues | messages that found no room in the queue of their window, on X11 of all windows together | `Limits.nodes`, 2²⁰ (new check) | same | `limitExceeded nodes` |
| Subscriptions, for the application and for each window | one for each subscription and `.inWindow`, and one for each shortcut, reported conflict and message of a `.commands` (`Sub.total`) | `Limits.nodes`, 2²⁰ (new check) | same | `limitExceeded nodes` |
| Windows of a declaration | windows, the first one included | `children` (as before) | `Scene.checked`, before the declaration is used | the old windows stay, with an error |
| Menu bar of macOS | headings, rows and bytes of the packet | `children`, `nodes` and `displayReply` (as before) | `Menu.Snapshot.publish` | limit error, the menu of before stays |
| Tasks of one window | jobs without a result | `eventQueue` (as before) | `Commands.issue` | the command waits, in order |
| Effects of one window | effects without an answer | `eventQueue` (as before) | `Commands.issue` | the command waits, in order |
| Tasks of a session | handles plus results that wait | `eventQueue` (as before) | `Jobs.State.issue`, before the launch | `limitExceeded eventQueue` |
| Effects of a session | effects that wait for a late answer | `eventQueue` (as before) | `Jobs.State.issue`, before the host is asked | the effect gets an empty reply and is counted as refused |
| Effect replies of a session | replies that wait for delivery, when another effect has to be refused | `eventQueue` (new check) | `Jobs.State.issue` | `limitExceeded eventQueue` |

**Why new fields.** `eventQueue` cannot serve for the commands: with a small
queue a correct program may have more commands waiting than places in one
table (`Tests/App/WindowRuntime.lean` does). The new fields have default
values in the structure, so a full record of the older fields still compiles.
Only `Limits.default` builds one here. No program in the repository comes near
the defaults.

**Why an error and not a shorter list.** The statements about a window session
say that each command is decided or still waits, and that an activation is
accepted exactly while it is young enough. A command or activation that is
dropped at a limit would make them false. Refusing the whole turn keeps them:
the state before the turn is unchanged, nothing of the turn was carried out,
and the run ends with an error that names the limit, as it does for too much
input. Backpressure works below the limit: a command that cannot start waits
at the head of the queue, and nothing behind it overtakes it.

**Lists and messages (7b.lists).** One input can make one message for each node with a handler and one for each
subscription. The first view does so with `onAppear` and `.scale`. What the queue cannot take waits outside it. This is
normal: a list of 5000 rows with `onAppear` works with the default queue of 4096. So `eventQueue` cannot be the limit.
`nodes` can, because it is already the limit for the nodes that can send, and with it no new field is needed.
Subscriptions have the same limit, so an input whose events each send one message to a node or to a subscription
leaves at most twice `nodes` before the check. An input with several events can make more, and nothing bounds
that before the check. The lists with an entry for each window need no check. A declaration has at most
`children` windows, and the rest follows from it in every run (`window_roster_bounded`).

**Activations.** Nothing is evicted, neither the oldest nor the newest record.
Both would refuse a permission that the user gave. That would be safe, but
`live_ledger_replay` and `window_mint_scope` state the exact set. More than
65 536 presses, releases and keys within one `activationWindow` do not come from
a person. A display client that makes synthetic input can cause this error.

**The end.** Only the turn with the last output is not asked, because the end of a run must not fail for a limit.
It hands out what it has, no command waits after it, and the program gets no further turn (`last_output_final`).
All other turns are asked, also those after a lost connection (7b.after). Before that they were not, and that was a
hole: answers to effects still come then, and a program that answered each with two more effects grew without end.
A program that stays within the limits does not notice the question (`x11_turn_checked`, `native_turn_checked`,
`embed_step_admission`), so its last turns are what they were before, after an orderly close and after a loss. An
orderly end carries out its last effects. On X11 a lost connection answers the commands that still wait as denied,
as before. The one case
that behaves differently now: the window is gone while the queue is so full that the farewell of the program does not
fit. With `commands` = 10 that is a queue of 10 commands and one more in the farewell. Such a run ends with the
limit error, as it does without the loss.

**What a count does not bound.** The model σ, an application effect ε, a message
μ, a reply ρ and the values that a function has captured can have any type and
size. A task, an effect or a timer message counts as one command and no bytes.
The counts also say nothing about time: an update function may not end in
reasonable time. For the model there is no limit. Scenes and subscriptions have
`nodes`, `children`, `treeDepth` and `eventQueue` timers. A profile with a
bounded message type would need its own program type. The restricted profile
has the same limits as an ordinary program and no others.

**Cost.** `Machine.weight` and `Activation.State.size` are stored with a proof that
they are exact. A turn counts the commands that it adds and decides, never the
ones that wait. The check for activations looks at one number for each window.
Expiry goes through the records of a window, as before.

**Where it holds.** In the drivers of all four systems. X11 asks
`Windows.Machine.allow` for all windows of a session together, and the loops of
one window ask `Runtime.allow` (7b.native). So do the two hosts that a caller drives
(7b.embed), through `Runtime.permit` and `Windows.Machine.permit`, which leave out the turn with the exit code.

| | `Embed` | `Headless` | `Headless.Multi` |
|---|---|---|---|
| Place of the check | `Session.step` and `startChecked`, before the session is made. `start` has no answer to give and does not ask | every budget of `start` and `send`, and so of `answer` and `fullScreen` | the same |
| Commands and their text | per session, one window | per machine, one window | per machine, all windows together |
| Activations | per window | per window | per window |
| Over a limit | typed error, the caller has the session of before | typed error for the whole round, the caller has the machine of before | the same |
| Not checked | the turn with the exit code | the same | the same |
| Kept by the caller | operations, replies, arrivals and pixels, see [the guide](embedding.md) | `steps` of the last round, at most `eventQueue` + 1 budgets, each with its output and surface. Tasks and effects are data until the test answers | the same. `answer`, `fullScreen` and `replay` join the steps of several rounds, without a limit |
| Messages outside the queue | per session, one window | none when a round returns | per machine, all windows together |
| Subscriptions | the list of the window | the list of the window | each list alone: that of the application and that of each window |
| Proved for every run | `embed_step_admission`, `embed_backlog_bounded`, `embed_lists_bounded`, `embed_backlog_progress` | `headless_admission`, `headless_backlog_bounded`, `headless_lists_bounded` | the same three, and `window_roster_bounded` |

Neither has a restricted start with a session: `Embed.startRestricted` always refuses
(`embed_restricted_refused`), and `Headless` takes no profile.

| | X11 | Wayland | Win32 | AppKit |
|---|---|---|---|---|
| Place of the check | `State.commit` of `Backend/X11/Multi` | `commit` of `Backend/Wayland/Backend` | `commit` of `Backend/Win/Backend` | `commit` of `Backend/Mac/Backend` |
| Commands and their text | per session | per window, the only one | same | same |
| Activations | per window | per window | same | same |
| Not checked | the last output | the last output | the last output | the last output |
| Tasks, effects and empty replies | `Jobs.State.issue` | same code | same code | same code |
| Late answers that wait | `LateQueue` | none, this loop has no late answers | `LateQueue`, same code | `LateQueue`, same code |
| Queue of the bus service | `XHost.Batch` | no bus service | no bus service | no bus service |
| Messages of clipboard reads and dialogs | one read is under way, and the others wait as commands under `commands` (see below) | at most 16 reads wait | `eventQueue`, checked before the read or dialog starts (new) | `eventQueue`, checked at every message |
| Messages outside the queue | per session, and one more for a drop of files if `nodes` is 0 | per window | same | same |
| Subscriptions | each list alone: that of the application and that of each window | the list of the window | same | same |
| Proved for every run of the loop | `window_backlog_bounded`, `activation_ledger_bounded`, `window_lists_bounded`, `window_roster_bounded`, `window_backlog_progress` | `native_backlog_bounded`, `native_activation_ledger_bounded`, `native_lists_bounded`, `native_backlog_progress` | same as Wayland, and `win_messages_bounded` | same as Wayland |

`native_turn_admission` and `native_turn_checked` say what the check allows and
where it stands. The load of the commands that wait is kept beside them. Its type
(`Runtime.Weight`) has only one value for each queue, so it cannot be wrong.

**A quit behind a full queue.** `Cmd.quit` keeps its place in the order. Behind a
command that waits it waits too, and it is not the last output yet. So it counts
like any other command: if the queue is full already, the turn with the quit is over
the limit and the run ends with the limit error, as on X11.

**X11, reads of the clipboard.** The machine has one place for a transfer
(`Machine.clipboard`, an `Option`), and the connection has one task for it (`SelectionWire.State.task`, also an
`Option`, and `submit_busy` refuses a second one). A command that needs the place waits at the head of the
queue, so it counts under `commands`. The answer goes to the program
as its next input and never into a list. So the reads need no limit of their own.
The paste of a text field is no command. It waits in `Machine.pastes`, one for each window. Before
7b.embed the paste of a **closed** window stayed there as long as any command waited. A program with a
command that waits for long, and a user who opens a window, presses the paste key and closes it, made that list
longer each time. Now each finished turn drops the pastes of closed windows (`field_pastes_bounded`).
The start with scoped clipboard permissions runs the same code, but that statement does not cover it.

**Win32, reads and dialogs.** Before 7b.native the messages for the program were a
list without a limit. A read of the clipboard answers at once, so a program that
asks for two reads at every text made that list longer for ever. One read at
every text goes on without end and without growth.

**Measured before the change** with `eventQueue` 2 and one job for each key press or release: after
200 inputs 198 commands waited, and 100 activations were live at one reading of the clock. With
100 effects after a late answer and the same limit, 98 empty replies were queued.

The three loops of one window had the same growth before 7b.native, with one job for each key press.
Win32 and AppKit with `eventQueue` 2: after 200 inputs (100 presses) 98 commands waited, and 100 activations
were live at one reading of the clock. After 50 inputs it was 23 and 25. Wayland with `eventQueue` 12: after 200
presses 188 commands waited and 200 activations were live, and after 50 presses 38 and 50.
Effects do the same: with one effect with a late answer for each press and `eventQueue` 2, Win32 and AppKit
asked the host for 2 of 100, and 98 commands waited.

## What waits for the X11 display (7b.Display)

Q is `eventQueue`. Nothing was limited anew here: the checks existed, and the
statements in `Spec/Stability/DisplayBounds.lean` say that they are enough.

| Quantity | Unit | Bound over every run | Place of the check | At the limit |
|---|---|---|---|---|
| Changes of the windows after a turn, `State.staged` | closed windows, new windows and frames | 2Q | `State.commit`, before the queue is built | `limitExceeded eventQueue`, the turn is not kept |
| Requests of the session that were not sent, `pending` | requests | Q | `Windows.State.add`, before the append | `limitExceeded eventQueue` |
| Requests that wait for an answer, `awaited` | requests | Q | `Windows.State.advance` | `limitExceeded eventQueue` |
| Events that wait for new key tables, `postponed` | events | Q | `Windows.State.receiveBatches` | `limitExceeded eventQueue` |

**Measured** with Q = 128 and one iteration to a step
(`Tests/X11/DisplayBounds.lean`): a turn that replaces 40 windows leaves 121
changes, one that replaces 63 leaves 190, never more than 6 requests are in the
session at once. With 64 windows beside the main one the table of resource names
is full (two names for each window), which is an error. So 2Q is not reached in
practice.

**Backpressure.** The application has no turn while a change of its last turn
waits (`display_changes_ordered`), and a change is handed to the session only when
the session has sent everything else. So the changes of two turns never add up.

## Bytes for the X11 display (7b.OutputBytes)

D is `displayReply`, 16 MiB by default. Nothing was limited anew here either.

| Quantity | Unit | Bound | Place of the check | At the limit |
|---|---|---|---|---|
| Output of one step, `Output.display` | bytes | D | every branch of `Multi.iteration`, with the bytes that the step has already, before the append | the packet stays in the session for the next step. A single packet over D is `limitExceeded displayReply` |
| Batch of the settings watch | bytes | D | `SettingsWatch.State.poll` | `limitExceeded displayReply` |
| Handover of two segments | bytes | 40, not checked | none needed: the setup reply alone needs a larger D | |
| Outputs of the application and finished uploads in one step | entries | Q | the number of iterations | the rest follows in the next step |
| Pixels in the session | bytes of one frame | 4S² | `Session.frameRequests`, before any packet is made | `invalidArgument`, the frame is not kept |

**Measured.** A window of 200 by 200 pixels has 160 000 bytes of pixels. With D =
4096 the largest output has 4024 bytes, and at most 40 requests wait. With the
default one output has 160 328 bytes. With D = 512 the frame needs 400 requests,
which is over Q = 128 and an error. With D = 28 there is no connection at all.

**Backpressure.** The application is asked only when the session has no request
left to send (`display_output_waits`). A step waits until the host has sent the
output of the step before (7b.PartialWrites). So one output and one session is all that
exists for a slow server.

## What is left of a write that was cut short (7b.PartialWrites)

| Quantity | Unit | Bound over every run of the driver | At the limit |
|---|---|---|---|
| Output that waits, `Batch.out.display` | bytes | D, and there is exactly one | the display takes no step, so nothing is added |
| Sent part of it, `Loop.State.off` | bytes | less than the output, or 0 | a count past the end is `protocol "invalid display write count"` |
| Time without a byte sent | time | 10 s after the last byte | `protocol "display write stalled"` |
| Bytes from the server that are read meanwhile | bytes | D with what is not decoded | reading stops. If the server then takes nothing either, `protocol "display input budget"` |

A short write keeps the **whole** output and an offset, not a copy of the rest. So the
memory of a slow server is that of a fast one.

**Measured** with a window of 200 by 200 pixels and a server that takes 4000 bytes
each second: 100 writes, 40 of them short, and the same 23 requests and 160 000 bytes
of pixels as with a fast server. A server that stops in the middle, 84 000 of
160 328 bytes sent, is waited for with the same numbers for nine writes, and the
tenth ends the run. One that goes on before that gets everything.

**A change in the code.** The deadline of the transfer is now put back after the exchange
with the services, as the offset was before. The exchange never changed it, but nothing
said so. Now `partial_write_stall` does not depend on it.

**What is not bounded.** A server that takes one byte every nine seconds is slow and not
stopped. It holds one output for as long as it likes, with the memory of the table. During a
grab of the server the time for all is half a second.

## Shared memory with the X11 server (7b.SharedMemory)

The limits existed. Two segments belong to a window that has kept its size for a while.

| Quantity | Unit | Bound over every run | Place of the check | At the limit |
|---|---|---|---|---|
| Segments that the host has | segments | 2 for each open window | a window asks only when it has none, `Share.wants` | the window goes on with what it has |
| New segments of one step | segments, bytes | 2 and 4S² | `Shm.Pool.create`, before anything is sent | no segments, the connection keeps to PutImage |
| Segments that the server still reads | segments | part of the first row | `Share.plan` takes only free ones | the frame goes out as PutImage in the same step |
| Segments given back | segments | the list is empty after each step | `Multi.completeBatch` | the host closes them when the output was sent |

**Measured** (`Tests/X11/ShmLoop.lean`): two windows, twelve sizes with six frames
each. The host has at most four segments at any time. This is the same for a server that
never says that it has read one. Then 28 frames went through segments and the others
by PutImage, with the right picture after each, against 132 with a server that answers. After
the end the host has none.

**A completion that never comes.** The segment stays with the window. It is given back when
the window changes its size or closes. Nothing waits for the answer. The host may close its side
earlier than the server, which has its own mapping until it has read the detach request.

**What the statements do not say.** They count what the loop asks of the host. That the host
does it is in `turn` of `Backend/X11/Host.lean`, which adds and removes by the same two lists. Closing a file
descriptor, and the mapping of the server, are outside. While an output that hands over
segments is being sent, the host can have the ones of closed windows and the new ones
together: 2 for each window before the step, and 2 more.

## What waits for the Wayland compositor (7b.wl)

Q is `eventQueue`, D is `displayReply`, N is `nodes`, S is `side`, C is `clipboard`. Nothing was limited anew: the
checks existed, and `Spec/Stability/WaylandDisplayBounds.lean` says for every run of the loop that they are
enough. The compositor, the system and other programs may answer anything.

| Quantity | Unit | Bound at every moment | Place of the check | At the limit |
|---|---|---|---|---|
| Work on shared memory, `Loop.State.unfinished` | pieces | 3 + max(1, min(16, Q)) · S, and one pipe | none needed, it follows from one image in a turn | |
| Pixels in that work | bytes | 4S² | `Shm.Binding.create` | `limitExceeded side` |
| Output, `Loop.State.pending` | bytes | D, and there is exactly one | `Session.append`, before the state is kept | `limitExceeded displayReply`, the turn is not kept |
| Time without a byte sent | time | 10 s after the last byte | `Loop.State.plan` | `protocol "startup, write or descriptor timeout"` |
| Bytes read, staged and in the decoder | bytes | D each. What arrived and the next read are at most D together | `Loop.State.capacity`, `Backend.accept` | reading asks for less, more is `protocol "receive exceeded capacity"` |
| Descriptors that came and wait | descriptors | 28 | `Loop.State.recv` | `protocol "invalid descriptor depth"` |
| Events for the runtime | events | Q in a growing group of the pointer, Q + max(1, Q) behind it | `Session.install`, `Backend.receive` | `limitExceeded eventQueue` |
| Pools and their mappings | pools, bytes | 2, `poolBudget` together | `Loop.Draft.add`, before the native call | `protocol "pool budget exceeded"` |
| Images that wait for a buffer | images | 1, both sides at most S | `Session.enqueue` | a newer image takes its place |
| Open descriptors beside the socket | descriptors | 40 = 28 + 2 pools + 2 ends of a pipe + 8 readers | see above, `Transfers.full` | a ninth reader is one refusal |
| Offers and source of the clipboard | objects | 3 and 1 | structure of `DataDevice.State` | `wayland_offers_bounded` |
| Contents of transfers | bytes | C for the read, C for each of 8 writes, C for the source | `Transfer.Incoming.step`, `Session.copy` | `wayland_transfer_bounded` |
| Objects, IDs that can be used again, globals | entries | N each | `Registry.State.allocate`, `server`, `announce` | `limitExceeded nodes` |
| Names of globals | bytes | D | `Registry.State.announce` | `limitExceeded displayReply` |

**A compositor that stops reading.** One output waits, and the run ends 10 s after the last byte. An answer without a
byte does not move that time.

**A compositor that reads slowly.** One that takes a byte before each deadline is not stopped. It costs time and
no more memory than the one output. The loop goes on reading meanwhile.

**A compositor that never releases a buffer.** Two images go out. Then one waits, and each newer one takes its place
(`wayland_buffer_unreleased`). After a change of the size there is a second pool, and no third one before the first
is free. Such a window shows an old picture for as long as the compositor likes. That is not an error.

**Measured** (`Tests/Wayland/DisplayBounds.lean`, 32 by 32 pixels, a new picture each second for a minute): 60
images with a compositor that releases, 2 with one that does not, and in both runs one pool of 8192 bytes,
at most 2 pieces of work and 204 bytes of output.

**What is not bounded.** The buffers of the socket and of the compositor, and what the C code allocates inside one
call. `Loop.Desk` is a model of the C code, and no proof connects the two.

## Levels of every tree (7c)

A recursion over a tree uses stack for each level. H is `Limits.treeDepth`, 256 by default, and N is
`Limits.nodes`. `Nested.depth` counts the levels of every type below and `Nested.nodes` its nodes, the root
included. The statements are in `LeanGtk/Spec/Stability/TreeDepth.lean`.

| Stage | Levels, for a view with `d` levels | Where it is checked | Statement |
|---|---|---|---|
| Declared view, `Node.validate` | d ≤ H, at most N nodes | At the entry of each node, before its children. Nothing below level H+1 is read | `deep_tree_refused` |
| Local state, `LocalState.render` | d ≤ H of the expanded tree | Before the body of a state is evaluated | `reconcile_depth` |
| Retained tree, `Reconcile.atPath`, `LocalState.write`, scrolling | d | Not again, the shape is that of the accepted view | `reconcile_depth`, `accepted_tree_depth` |
| Measured tree, layout nodes, placed tree, `present` | d, at most | At the entry of each node in `prepare` | `layout_depth` |
| Painted nodes | d | Not again | `paint_depth` |
| Display list and clips | 2d to 3d + k ≤ H, where a view itself draws at most k levels | `DisplayList.validate`, after the list is built | `paint_depth` |
| Entering and leaving transitions, full screen | The composite is ≤ H | `DisplayList.validate` again on the composite | `paint_depth` for the transitions, boundary tests in `tree.depth` |
| Input tree and retained tree of a session | 2d ≤ H | Only a tree that was painted is installed | `accepted_tree_depth`, `accepted_tree_depth_hosts`, `kept_tree_depth` |
| Pointer target with its ancestors | At most d | | `hit_depth` |

No view kind adds a level to the layout, neither an overlay nor a scroll view. Painting adds the most: a clip and
a group for each view, and an opacity group where the opacity is partial. **So a window shows at most H/2 = 128
views inside each other with the default limits**, 127 if the innermost has a background. A view of 129 to
256 levels passes the check of the declaration and is refused by the check of the drawing. In both cases the
error is `limitExceeded .treeDepth 257 256`, and the window keeps its last view. A view near the limit can also
be refused only while it is in a transition, because the composite has further levels.

The lists are built before they are checked, but from a layout with at most H levels. A `draw` function of an
application can return a list of any depth. The check stops one level beyond the limit.

The tree that the next view is compared with is `State.tree`. It is in `kept_tree_depth` too. The functions `reconcile`, `build` and `Reconcile.atPath` are
public and check nothing. They are for validated input, and their docstrings say so. `reconcileChecked` checks.

Measured with a stack of 1 MiB (`lake exe tests --stress-probe`, cases "levels"): views, local states, drawings
and clips with 1 000 000 levels are refused without a crash. What an application does with its own description
before the check is in the next section but one.

### Every way to start a program (7c.depth.hosts)

`kept_tree_depth` bounds the tree on the screen and the tree for the next view. `kept_hit_work` bounds the steps of a
hit test. Both are about two sets of states: `KeptWindows`, a set of windows, and `NativeWindow`, the one window of a
native loop. This table has every function that starts a program.

| Start | Function | Statements |
|---|---|---|
| X11, ordinary | `App.run`, `Driver.run`, also on macOS with an X server | `kept_tree_depth`, `kept_hit_work`, by `Multi.Kept.Opened.ordinary` |
| X11 with services of the desktop, portals or accessibility | `Driver.runWithBus`, `Driver.runWithPortals` | The same start of the display. The answers of the services are inputs of a turn |
| X11 with an input method | `Driver.runWithIBus` | The same two, by `Opened.inputMethod` |
| X11, restricted, with a grant for each transfer, the default | `App.runRestricted`, `Driver.runRestricted` | The same two, by `Opened.profile`. `accepted_tree_depth_hosts` does **not** cover it |
| X11, restricted, a kind of request at a time (`.classOnly`) | The same functions | The same two, by `Opened.profile` |
| X11, restricted, in the sandbox | `App.runSealed`, `Driver.runSealed` | The same two. It is the restricted host with another way to the display (`runSealed_x11`) |
| Wayland | `Driver.Wayland.run` | The same two, by `NativeWindow.wayland` |
| Windows | `App.run`, `Driver.run`, `Driver.Win.run`, `Driver.Win.runWith` | The same two, by `NativeWindow.win` |
| macOS, AppKit | `Driver.Mac.run` | The same two, by `NativeWindow.mac` |
| Restricted on a system or adapter without X11, and embedded with a profile | `runRestricted`, `Embed.startRestricted` | Nothing starts (`runRestricted_refused`, `embed_restricted_refused`) |
| Embedded in another program | `Embed.start`, `Embed.startChecked` | `accepted_tree_depth_hosts` and `tree_hit_work` |
| Without a display, one window, also `LeanGtk/Test/Harness.lean` | `Headless.start` | `accepted_tree_depth_hosts` and `tree_hit_work` |
| Without a display, several windows | `Headless.Multi.start`, `Headless.Multi.replay` | The same two as X11, by `headless_windows_kept`. **Not covered:** a test that changes the mode of the runtime between two calls |
| One picture without input, such as a preview | `Snapshot.run`, `Frame.run`, `Preview` | No window is kept. `layout_depth` and `paint_depth` bound the one tree |

`X11.Backend.start`, the older X11 host for one window, is in no driver. `accepted_tree_depth_hosts` and `tree_hit_work`
cover it. The statements are about the loops. That a driver calls its loop as the statement assumes is IO code and is
tested. That such runs do put a tree on the screen is proved for one window (`area_view_exists`), and tested for the
restricted X11 launch, Wayland, Windows and macOS.

### Work of a hit test (7c.hit, 7c.work)

`HitTarget.counted` is `hitTest` with counts, and has the same answer (`hit_work_bound`). For a tree with n nodes
and d levels:

| Step | Hit | Miss |
|---|---|---|
| Nodes put into the list | n | n |
| Nodes tried, and calls of the acceptance policy | At most n | n |
| Questions to a node or an ancestor if it lets the pointer through | At most d for each node tried | The same |
| All steps | At most (d + 2) n | The same |

The factor d is needed. Under a disabled root every node asks its whole chain, which is d(d+1)/2 questions for a
tower of d views. An installed tree has d ≤ H/2 and n ≤ N (`hit_work_reachable`, `kept_hit_work`), so the work is linear in the
nodes with a factor of 130 for the default limits.

**Exception: reconciliation with mixed keys.** `reconcile_linear` holds for views in which no block of siblings has
children with a key beside children without one. In a mixed block two new children can take the same old child, so
the part of the old window doubles with each such block on a path (`reconcile_steps`). `event.hitwork` has an
example that exceeds the linear bound. No general linear bound is claimed.

## Rows without a bound or without a statement (state after 7b.total)

"Total" says whether the row is in the sum of 7b.total. For the rows with "No" this is a judgement from reading the
code, not a proof. The statements called `display_…`, `frame_…`, `partial_…` and
`shared_…` are those of `Spec/Stability/DisplayBounds`.

| Row | What is missing | Total |
|---|---|---|
| Shortcuts and commands of `Route.Config`, given with the configuration | A limit. They are given once at the start, and no input changes them (`settings_never_change`). A typed limit is not simple: Win32, AppKit and the embedded session start without a common step that can fail, and most of the configuration are functions, which have no size. With a menu of AppKit the table is that of the menu, at most `nodes` rows (`Mac/Menu`) | **No.** Exclude them, like the model. Shortcuts from subscriptions count as subscriptions |
| Model, messages, effects, replies, captured values, `Memory`, shells, interned data | Size cannot be measured | **No.** Name them as excluded |
| The state after the last output | Its activations and subscriptions. That turn is not asked, so a last input that brings a press and the end at once can leave one activation more than `activations`. No command and no message waits then, and no turn follows. Turns after a lost connection are checked (7b.after) | **No.** Every state before it is in the sum |
| Driver of X11 | The queue for the bus service has a budget, and a step that exceeds it ends the service in its next turn. Until then the queue also has the commands of that step, up to `commands` for each of its outputs. To check before they are appended is no small change: the answers to these commands are made from the queue, and `Service.gather_queue` says that every command of the step is in it | **No** for the step that exceeds it. The queue within its budget is in the sum, and so is the input that was read (`x11_driver_input_bounded`) |
| Lists that live until the next turn: `claims` and `refused` on Wayland, `requests` and `refused` on AppKit | A statement. Each output or turn empties them. For `released` of the X11 session `released_segments_reported` says so | **No** |
| Indexes made from the tree on the screen: focus order, lifetimes, callbacks. The gesture that is open, the held buttons of the pointer | A statement about the kept state. For the focus of one tree there is one: `focus_scope_size`, an entry for each node and no more stops. The other indexes have entries for nodes of that tree too, and `accepted_tree_depth` bounds the path of a gesture. Read in the code, not proved | **No** |
| Views of the last declaration of the windows (`declared`) | Their nodes. Only the number of windows is stated. The same views were built into the kept trees | **No** |
| Loops of Win32 and AppKit: accessibility tables, input method, pasteboard, pasted texts, decoded events, work lists | A statement. Each single text has a limit when it comes in | **No** |
| Sound loop: timers of the requests (`watch`), alarms, streams on the silent device | A statement. There is one for a request or a stream | **No** |
| Trees and fronts of old windows beside new ones | The number of windows is stated (`window_roster_bounded`), and so is what each keeps (`stored_frames_bounded`) | Yes, by at most 2 · `children` windows |
| Command in the clipboard slot, waiting pastes | Nothing. `windows_kept_bounded`, for every start | Yes, one command with `clipboard` bytes, and `children` + 1 pastes without a text |
| Tasks after `cancel` | A thread may run on without a handle | **No.** Exclude it, or count such threads in the driver |
| Tile scheduler and tile cache | A driver keeps neither. No driver imports `App/Tasks`, and `App/Fast/Scroll` uses only functions of `Fast/Tiles`. A program that keeps one keeps it in its model. The structure bounds each one: slots times the largest tile (`tile_cache_bounds`) | **No.** Exclude them with the model |
| `Windows.Output`, `Embed.Batch` | Receipts are bounded. Events, errors, processed messages and frames of one turn have no common statement | Yes for frames. Errors and events of one turn come from one input and are dropped with the output |
| Transcripts of `Headless.Multi.answer`, `fullScreen` and `replay` | They grow with the script | **No.** Only tests keep them. Exclude them |
| X11: reader, stages, requests, output, partial writes, shared memory | Counts and bytes on the wire are stated in `DisplayBounds`, bytes that wait in `X11Waiting` | Yes |
| X11: key map, monitors, settings, icons, input method, drag and drop, cursors | Nothing. Stated in `X11KeptBounds`. The settings, the size hints and the watch on the settings have types of fixed size. The setup reply and the icons come once, at the start | Yes |
| X11: contents of a transfer | Nothing. At most eight byte strings of `clipboard` bytes (`x11_contents_bounded`) | Yes |
| X11: the older `Backend/X11/Backend` for one window | No driver runs it. Its `Config` is shared with `Multi`. `State`, `step` and `start` are used only by `Backend/X11/SingleHistory`, by parts of the statements in `TreeDepth`, `Recursion`, `PresentedInput` and `ActivationHistory`, and by the tests `X11/Backend` and `Backend/Conformance` | **No.** Exclude it. Retire it in a task of its own, which moves `Config` and drops those parts of the statements |
| Bus service | Queue within its budget stated. More than `eventQueue` answers at the end are one error | Yes |
| Wayland: registry, reader, seat, clipboard, output, buffers | Nothing. Counts and bytes are stated in `WaylandDisplayBounds`, and the keymap, keys and buttons of the seat in `WaylandSeatBounds` | Yes |
| D-Bus, portal, accessibility | Nothing. `bus_connection_bounded` for each connection, `accessibility_table_bounded` and `portal_settings_bounded` for what the services keep | Yes, for at most four connections |
| Win32, AppKit | Commands, activations and messages are stated. The queue of the host and what the system keeps are not | **No** for native memory. Inspection only |
| Startup, files, sockets, mappings | Limits for each call | **No** for buffers of the system |
| Audio, Pulse, device audio | Nothing for the queues and copies (`audio_queues_bounded`, `audio_copies_bounded`, `pulse_client_bounded`, `pulse_loop_queue_bounded`). The buffer for the sound server also has bytes that were sent, at most as many as wait. The operations and log lines that wait for the thread of the sound driver have no limit (`Driver/Audio.Shared.todo`, `Driver/DeviceAudio.Shared.notes`) | Yes, except for the ring of the device and these two lists. They are in `IO` code. The thread empties them |
| Trees, reuse, layout, caches, animation, presented front, layers | Limits for nodes, depth, children and cache entries. What a window keeps between frames is stated (`stored_frames_bounded`, `windows_kept_bounded`, `native_window_kept_bounded`, `transitions_bounded`), with the scroll tracks and the drawn layers. The caches of layout and reuse (`Layout/Fast/{Cache,Session}`, `Tree/Fast/{Update,Reconcile,LayoutSession,Reflow}`, `App/Fast/Update`) are in no driver | Yes for what a window keeps. Exclude the other caches: only a program or a test can hold one |
| Editors and paragraphs of a window | Nothing. `field_texts_bounded` and `kept_screen_bounded`. A text is counted once for each reference and with its graphemes. The only slices with a hidden source are those of `Text/Fast/Rope`, which no driver uses | Yes |
| Fonts | Limits for each file and table (`font_tables_bounds`). They come once, at the start, with the configuration | **No.** Exclude them, like the other settings of the start |
| Text caches (`Text/Fast/{ShapeCache,ParagraphCache,GlyphCache,AtlasRender,CachedLayout,Editor,Reshape,Relayout,Rope}`) | No driver imports one. A program that keeps one keeps it in its model. The structure bounds the entries of each, but counts the source text only, not the run that it keeps | **No.** Exclude them with the model |

## The parts of the sum (7b.total)

Every quantity that a program with one connection keeps between two turns, with its bound. `Spec/Stability/Total.lean`
has the same parts as a list with names, taken from the state itself, and proves that their sum is at most the sum of
the bounds. Q, D, C, P, S, N, K and H are as at the top. W is the number of window states, at
most 2K (`window_roster_bounded`), and 1 for the hosts of one window. A row "for each window" counts W times.
Bytes, records and pixels are different units, so the sum has one line for each. The columns say what is proved, not
how large Lean's objects are.

### Application

| Quantity | At most | Unit | Statement | Shared, or counted elsewhere |
|---|---|---|---|---|
| Window states, turns that wait, new windows, pointer shapes, windows to open again | 2K, 2K + 1, K, K, 1 | records | `window_roster_bounded`, `windows_kept_bounded` | |
| Events and messages in a queue, for each window | Q, Q | records | `event_queue`, `message_queue`, `window_roster_bounded` | A message has no size |
| Messages outside the queues, all windows | max(1, N) | records | `window_lists_bounded`, `native_lists_bounded` | |
| Subscriptions, for the application and for each window | N | total of `Sub.total` | the same two | |
| Timers, jobs, effects without an answer, for each window | Q, Q, Q | records | `runtime_bounds`, for every state because the type has the bounds | |
| Late answers | Q | records | `late_queue_bounded` | |
| Commands that wait | `commands`, `commandBytes` | commands, bytes | `window_backlog_bounded`, `native_backlog_bounded` | Those for the bus service come on top, see there |
| Tasks and effects outside the loop, with their results | Q, 2Q | records | `work_total_bounded` | The same tasks and effects are in the tables of their windows |
| Command in the clipboard slot | 1, C | commands, bytes | `windows_kept_bounded` | Not in the row above |
| Pastes without a text | K + 1 | records | `windows_kept_bounded` | |
| Activations, for each window | `activations` | records | `activation_ledger_bounded`, `native_activation_ledger_bounded` | |
| Messages of reads and dialogs, Win32 | Q | records | `win_messages_bounded` | |
| Kept trees and drawings, for each window: tree for the next view, tree on the screen, drawing, paint of the views and its drawing, departed drawings | 6 trees, each N nodes and H levels | nodes | `windows_kept_bounded`, `native_window_kept_bounded`, `kept_screen_bounded` | The drawings share the commands of the frame. Count them apart |
| Tracks of transitions, animations, controls and scroll views, for each window | N each | records | the same two | |
| Picture on the screen, for each window | 4S² | bytes | `runtime_bounds`, by its type | Presenters may hold the same one |
| Drawn layers, for each window | N, 4S² | layers, bytes | `windows_kept_bounded` | |
| Editors, for each window | (N + 1)(2 · `undo` + 3) P | bytes | `field_texts_bounded` | Every reference counts. Copies of one text usually share it |
| Paragraphs on the screen, for each window | N · P | glyph records | `kept_screen_bounded` | The lines share the records of the run |

### X11

| Quantity | At most | Unit | Statement | Shared, or counted elsewhere |
|---|---|---|---|---|
| Inputs that wait, all windows | Q | records | `multi_pending_input_bounded` | |
| Changes of windows | 2Q | records | `display_changes_bounded` | At most Q of them are frames, see the next row |
| Pixels of the frames that wait, and of the frame that is copied into shared memory now | Q · 4S², 2 · 4S² | bytes | `x11_frame_pixels_bounded` | Copies of the pictures. The copied frame is counted for itself and for its plan |
| Requests not sent, requests without an answer, events that wait for keys | Q, Q, Q | records | `display_changes_bounded`, after the end of the connection `x11_session_bounded` | |
| Bytes of the requests not sent | Q · D | bytes | `x11_request_bytes_bounded` | Texts, properties and pixels. The pixels are copies of the picture |
| Windows of the session, those that wait for the last answer included | 2K | records | `x11_request_bytes_bounded` | |
| Pixels that wait for their request in shared memory | 2K · 4S² | bytes | `x11_request_bytes_bounded` | |
| Pixels in the requests of one frame | 4S² | bytes | `frame_pixels_bounded` | Copies of the picture |
| Output with the rest of a cut write | D | bytes | `partial_write_bounded` | |
| Outputs, finished uploads and new segments of a step | Q, Q, 2 | records | `display_output_bounded` | Gone after the step |
| Array with the unread and half decoded bytes, and with what was decoded from it | D | bytes | `x11_unread_bounded` | |
| Shared memory | 2 segments for each window, together 2K · 4S² | segments, bytes | `shared_memory_bounded`, `x11_total_bounded` | |
| Numbers of objects, serials, names of atoms | Q, 65535, 2Q with D bytes | records, bytes | The types `Ids.State`, `Sequence.State` and `Atoms.Cache` | |
| Key table, answers for the next one, monitors | D, 2D, D | bytes on the wire | `x11_tables_bounded` | One key table for all windows |
| Contents of transfers | 8, 8C | strings, bytes | `x11_contents_bounded` | Not the clipboard slot |
| Remembered keys of windows | Q | records | `x11_tables_bounded` | |
| Windows that take files, their marks, targets of a drag | Q, Q, Q | records | `x11_drop_windows_bounded` | |
| Cursors, shapes of windows | 13, K | records | `x11_cursors_bounded` | |
| Input method: keys, texts and decisions | Q, 2Q | records | `x11_input_method_bounded` | Its connection is one of those below |
| Input that the driver has read for the next steps, from the display and from the input method | D together with what the session has not decoded, 65536 | bytes | `x11_driver_input_bounded` | At most two inputs are ready. The driver does not read what has no place |
| Commands for the bus service, within its budget | Q with D bytes | commands, bytes | `service_queue_bounded` | See the table above for a step that exceeds it |
| Messages of the bus service | Q | records | `x11_driver_total_bounded` | |

### Wayland, Win32 and AppKit

| Quantity | At most | Unit | Statement | Shared, or counted elsewhere |
|---|---|---|---|---|
| Wayland: work on shared memory | 4 + max(1, min(16, Q)) S, 4S² | pieces, bytes of pixels | `wayland_changes_bounded` | Copies of the picture |
| Wayland: output | D | bytes | `wayland_output_bounded` | |
| Wayland: bytes read, read before the clock, kept by the decoder | D each | bytes | `wayland_input_bounded` | |
| Wayland: events not delivered | 2Q + max(1, Q) | records | `wayland_input_bounded` | |
| Wayland: pools | 2, `poolBudget` | pools, bytes | `wayland_memory_bounded` | |
| Wayland: descriptors | 40 | descriptors | `wayland_descriptors_bounded` | The pools and pipes are included |
| Wayland: objects, free numbers, globals and their names | N, N, N, D | records, bytes | `wayland_objects_bounded` | |
| Wayland: seat | Q keys, 256 buttons, 4096 keys with 32768 levels | records | `wayland_seat_bounded` | One keymap |
| Wayland: transfers | One open read and 8 writes with C each, 16 reads that wait | bytes, records | `wayland_transfer_bounded` | Two writes of one source share the text. Count both |
| Wayland: text that was copied | C | bytes | `wayland_offers_bounded` | The writes may hold the same one |
| Wayland: image that waits | 4S² | bytes | `wayland_image_bounded` | Usually the picture of the window |
| AppKit: menus | 5, each K headings, N rows and D bytes, and N messages | menus, rows, bytes, records | `menu_rows_bounded`, `mac_total_bounded` | |

### Connections to other programs, for each of at most four

They are accessibility, dialogs and notifications, settings of the portal, and the input method.

| Quantity | At most | Unit | Statement | Shared, or counted elsewhere |
|---|---|---|---|---|
| Received bytes, batch that is written, bytes read during a write | D each | bytes | `bus_connection_bounded` | |
| Calls without an answer, own requests to the bus | Q, Q | records | `bus_connection_bounded` | The requests are among the calls |
| Rules and their paths | Q, D | records, bytes | `bus_connection_bounded` | The other names of a rule have at most 255 bytes each |
| Exported methods and their declarations | N, D | methods, bytes | `bus_connection_bounded` | Only accessibility has any. They hold the table below |
| Accessibility table, once: objects, identities, links, texts | N, N, 2N, D + P | records, bytes | `accessibility_table_bounded` | The entries are those of the presented tree. Count them apart |
| Settings of the portal, once: early changes | Q, D | records, bytes on the wire | `portal_settings_bounded` | |
| Dialogs, once: request, early answer, dialog on the screen | 1 each | records | The type `Portal.Dispatch.State` | The texts of a request were counted as a command and are at most D |

### Sound, once

| Quantity | At most | Unit | Statement | Shared, or counted elsewhere |
|---|---|---|---|---|
| Streams, with those that end, and ended ones that a device still plays | `audioStreams` each | records | `audio_session_is_bounded` | |
| Sound that waits in them | 8 · `audioQueue` · `audioStreams` | bytes | `audio_queues_bounded` | |
| Pulse: buffer of the bytes to send. At most half of it was sent already | 2 (8 · `audioQueue` · `audioStreams` + 65536) | bytes | `pulse_loop_queue_bounded` | Copies of the sound |
| Pulse: incomplete packet, requests | `audioReply` + 19, max(1, 8 · `audioStreams`) | bytes, records | `pulse_client_bounded` | |
| Voices of a pool | 64 waiting frames and one clip of `audioClip` bytes for each | frames, bytes | `audio_copies_bounded` | A pool is part of the model, so this is not in the sum |

### The sum

| Statement | What is added |
|---|---|
| `x11_total_bounded`, `x11_driver_total_bounded` | All windows of a program, the connection to X11 and what its driver has beside it, after every run from every start |
| `native_total_bounded`, `wayland_total_bounded`, `win_total_bounded`, `mac_total_bounded` | The one window of the other hosts, with their loop, in every state that the loop reaches |
| `work_total_bounded`, `bus_total_bounded`, `sound_total_bounded` | Tasks and effects, the four connections to other programs, the sound |
| `program_total_bounded` | One host with all of the others, for the default limits |

The first two lines hold until the last output, also after the window or the connection is gone. Each sum has one value for each unit. Bytes of
text and protocols and bytes of pictures are apart. With the default limits the bounds are these numbers
(`default_totals`):

| Program | Records | Nodes | Glyph records | Bytes | Bytes of pictures |
|---|---|---|---|---|---|
| Any number of windows on X11 | 19 963 035 545 706 | 13 194 139 533 312 | 36 893 488 147 419 103 232 | 73 897 727 233 647 282 749 459 | 9 011 599 448 735 744 |
| One window alone, on any host | 9 519 104 | 6 291 456 | 17 592 186 044 416 | 35 237 182 251 728 896 | 2 147 483 648 |
| One window on Wayland, without its pools | 22 552 982 | 6 291 456 | 17 592 186 044 416 | 35 237 183 006 900 243 | 4 294 967 296 |
| One window on Win32 | 19 095 632 | 6 291 456 | 17 592 186 044 416 | 35 237 182 755 242 003 | 2 147 483 648 |
| One window on macOS | 30 625 877 | 6 291 456 | 17 592 186 044 416 | 35 237 182 839 128 083 | 2 147 483 648 |

**These numbers are far above what a program uses, and above what any computer has.** They say that the storage does
not grow without end, not how much it is. They are so large because the limits multiply: every one of 2²⁰ nodes may be
an editor with 2003 texts of 16 MiB, and there may be 2²¹ windows. The small program of the suite `x11.total`, with up
to four windows, never has more than about 100 records, 60 nodes, 50 glyph records, 10 000 bytes and 23 000 bytes of
pictures. A program that needs a useful bound has to take smaller limits. The
statements hold for all of them, except `x11_driver_total_bounded`, the third clause of `bus_total_bounded` and
`program_total_bounded`, because the drivers use the default limits.

**The sum is not the size of the process.** A record or a node is a Lean object of some size that is not
counted, and so are the allocator, the stack, the code, mapped libraries and what the system keeps.
`scripts/mem-test.sh` measures the process.

**Counted more than once.** Every reference counts, so the sum can be above the truth and is not below it for the parts
that it has:

* The picture on the screen and the copies that wait for X11, Wayland or shared memory. The frame that is copied on X11
  counts for itself, for its plan and as pending uploads.
* The commands of a drawing, which the paint of the views and the departed drawings share, and the trees, which share
  what did not change.
* The records of a paragraph, once for each line that refers to its run, and the texts of an editor in its history.
* A text copied on Wayland and each write of it.
* Tasks and effects, in the tables of their window and in the registry. Own requests to the bus are among the calls.
* The methods that the accessibility service exports refer to its table.
* Work on shared memory on Wayland, and the memory of the pools.

The suite `x11.total` takes the sums after every step of three random sessions of 200 turns and compares them, and each
part with its own bound.

### Not in the sum

* What the program itself has: model, messages, effects, replies, captured values, `Memory`, shells, interned data,
  settings of the start with shortcuts, fonts and icons, and every cache or tile scheduler that it keeps in its model.
* The rows with "No" in the table [above](#rows-without-a-bound-or-without-a-statement-state-after-7btotal).
* What one call builds before a check, and what ends with the turn: decoded messages, both frames during a turn,
  copies of a conversion.
* What the system keeps: buffers of sockets, the queues of Win32 and AppKit, the ring of a sound device, and what C
  code allocates in a call. A thread of a cancelled task can also run on.
* The operations and log lines that wait for the thread of the sound driver.
* `Backend/X11/Backend` for one window, and the transcripts of `Headless.Multi`.
* Counters, times and numbers without a limit of digits.

## Recursion outside the checked trees (7c.rec)

Whether a call is a tail call is decided by the compiler, not by the source. `deepCalls%`
(`Tests/Kit/DeepCalls.lean`) reads the compiled declarations of whole module trees and lists each function that
calls itself, directly or through others, where the call is not its last action. The suite `core.recursion`
compares the result with a list in which each function has a reason. A new function of this kind makes it fail.
`libraryCalls%` in the same file lists the functions of Lean's precompiled library that are not loops and that a
module tree reaches. The suite has a reason for each of those too.

### Before the check of a view (7c.rec.view)

| Site | Stack | Statement |
|---|---|---|
| `Node.mapMessages`, `View.map` | Constant. Compiled code runs `mapWalk`, with the unfinished nodes in a list | `unchecked_walks`, `mapped_view_refused` |
| `Node.propagate`, `Retained.propagate` | Constant, `propagateWalk`. `Retained.propagate` first runs `Retained.shape`, see below | `unchecked_walks` |
| `OutlineGroup.visit`, `OutlineGroup.rows` | Constant, `rowsWalk`. At most one row for each entry, so the depth of an outline never becomes the depth of a window | `unchecked_walks`, `outline_rows_bounded` |
| `for` in a view builder, over a list, an array or a range | Constant for the loop | `builder_loops` |
| `LocalState.visit` | One level for each level of the expanded view, checked before the body of a state runs | `reconcile_depth` |
| `Core/Fold` | Constant, `Fold.sum` and `Fold.weigh` are the loops that replace `List.sum` and its like | |
| `build`, `Retained.buildAt`, `Reconcile.atPath`, `reconcile`, `Retained.shape` | One call for each level, unchecked. They need a view that `Node.validate` accepted | `accepted_tree_depth` |
| `Node.overridesAt` | One call for each step of a path. In statements only | |
| `Node.veil`, `Retained.veil`, `LaidOut.veil`, `Node.cover`, `Retained.cover`, `LaidOut.cover`, `MeasuredTree.cover` | One call for each level of a tree. In statements and tests only | |

A mapped view beyond the limits is refused with the same typed error as the view itself.

**For authors: use `for` in a view.** `foldlM`, `foldrM` and `Nat.forM` in a view builder are functions of Lean's
library, and lean-gtk cannot make them loops. Each round uses stack, and with 1 MiB they fail somewhere between
5 000 and 100 000 rounds. The process then ends without an error value. `for` with `let mut` does the same work in
constant stack. `for`, `while`, `ForEach`, and `forM` and `mapM` over lists and arrays work for 1 000 000 rounds.

### Inside a key (7c.rec.key)

A key, a local state and an environment value are a `Value`, and a `Value` can contain others to any depth.
`Node.check` counts the levels of the view and not these. No key is refused for its depth, because nothing that the
toolkit does with one uses stack for its levels.

| Site | Stack | Statement |
|---|---|---|
| `Value.decEq`, `decEqList`, `decEqFields` (keys, local state, environment, equality of nodes) | Constant. Compiled code runs `sameLoop`, with the open comparisons in a list | `value_walks` |
| `Value.toText`, `listText`, `fieldsText` (hash of a key, debug text) | Constant, `emit`. Linear in the text, where the recursion copied the inner text at each level | `value_walks` |
| `FileDrop.decode`, sum of the path sizes | Constant, `Fold.sum` | `library_loops` |
| `slots` of a transaction, `Tree/Fast/Moves` | Constant, `Fold.zip`. The `List.zip` of the library uses stack for each pair | `library_loops` |

The time and the memory for a key still grow with its size, and no limit bounds that size (7c.rec.size). That stays
so, for a reason: a key is a value of the program, in its memory before the toolkit sees it, like the model. A check
would have to walk every key of every frame. Each use of a key in a frame is one walk, linear in its text. A program that
makes keys from data of others, such as names of files, has to limit them, for example with an index or a hash.
**A small value can have a large text:** `x₀ = .unit`, `xₙ₊₁ = .list [xₙ, xₙ]` needs n cells of memory, and its text has
2ⁿ parts. So no bound in terms of memory is true.

### Between two frames (7c.rec.frame)

What a window keeps for its next frame is within the limits after every input, failure and retry
(`stored_frames_bounded`, `stored_frames_bounded_hosts`). H and N are the limits for levels and nodes.

| Site | What it walks | Bound |
|---|---|---|
| `Runtime.needsCapture`, `ScrollMotion.install`, `Lifecycle.gather` | `State.tree` or the retained tree of a layout | At most H levels and N nodes |
| `Transactions.collect`, `LaidOut.project`, `LaidOut.buildPaint` | The placed tree of the new frame | `layout_depth`. A snapshot has one entry for each node |
| `PaintedTree.compile`, `PaintedTree.seek`, `PaintedTree.after`, `Transitions.scan`, `Transitions.entering` | The painted tree of the new frame, or the one kept in `State.front` | `paint_depth` |
| `IncrementalPaint.visit`, `sameDraw`, `Spans.run`, `Spans.layered`, `PaintedTree.prepare` | Two display lists: the new one and the one on the screen | `DisplayList.validate` accepted both |
| `TreeArena.pack` | The retained tree | At most H levels |
| Departed views (`Transitions.State.ghosts`) and incoming tracks | The kept drawings of all departed views together | At most H levels and N nodes together, at most N tracks. Checked on each change, or the transition is dropped (`transitions_bounded`) |
| Animation tracks, control targets, live controls (`WindowAnimation.State`) | Arrays, in loops | At most one for each node of the accepted snapshot |
| Tables by identity (`Lifecycle.roster`, `Controls.stage`) | One bucket of a hash table of Lean's library | One call for each earlier key in the same bucket, so at most N |
| `Tree/PixelStore` | Bytes and rows of a picture | Loops, no stack for each round |

A transition adds levels to the drawing. In full screen the bar and the content share a container under another
clip, which is 4 levels more than the content alone in the test. If the composite has too many levels, a transition
is dropped and the window keeps its last drawing until the next frame, and a full screen window refuses the view.
The suite `tree.depth` tests both at one level less than the limit, at the limit and at one more.

The tracks of scroll views in motion are at most N, one for each view (`State.Stored`, and `scroll_tracks_kept` says
that no accepted view loses one). The drawn layers of the front are at most N with 4S² bytes together, where S is
`side`. The sets of windows of every X11 start are in `windows_kept_bounded`, and the one window of Wayland, Win32 and
AppKit is in `native_window_kept_bounded`.

### Units of a text (7c.rec.text)

`deepCalls%` lists no function under `Text/` that uses stack for each round, except in the fonts. The number of
rounds is the number of units, and a text has at most as many clusters as bytes (`text_units_bounded`). The
default limit for a paragraph is 16 MiB. No function outside the fonts has fuel, so there is nothing to show
enough of. Each loop ends by a measure that Lean checked.

| Site | Rounds | Statement |
|---|---|---|
| `Text/Edit`: `leftWhile`, `rightWhile` | At most the clusters between the caret and the end of the word or line | `text_units_bounded` |
| `Text/Navigate`: `firstOf`, `after`, `cell`, `vertical` | At most the clusters of the text, or the rows | `text_units_bounded` |
| `Text/Markdown.scan` | One for each character. Spans do not nest, so the state is one open mark and its text, not a stack | `text_results_bounded` |
| `Text/Search`: `compile`, `scan`, `advance` | At most two comparisons for each cluster of text and query. More matches than the limit give an error, not a shorter list | `text_results_bounded` |
| `Text/Unicode/Tables/Lookup.upperBound` | The interval halves, so at most 14 for a table of 10 000 ranges | |
| `Text/Fast/Rope`: `cut`, `splice`, `contents` | One for each piece. A piece is not empty, so there are at most as many as characters | `rope_pieces_bounded`, in the group `Correctness/Rope` |
| `Unicode/Grapheme`, `LineBreak`, `Utf8` | One for each character or byte | `text_units_bounded` |
| `Unicode/Bidi*`: isolates, embeddings, brackets | Loops with explicit stacks on the heap: open isolates up to the length of the text, levels up to 125, brackets up to 63 | `explicit_bound` |
| `Text/{Shape,Paragraph,Break,Truncate,EditorLayout,BidiLayout}` | One for each cluster, glyph or row | `shape_count` |

The cases "characters" and "glyphs" of `core.stress` run these with texts that make one unit, one nesting or one
table as large as the text: one cluster of 1 000 000 marks, 1 000 000 open isolates or brackets, 1 000 000 pieces.

A piece keeps its whole source array alive. After many deletions a table can hold more memory than its text, until
`Buffer.compact`. The drivers do not use this table.

### Crafted fonts (7c.rec.font)

A font is untrusted input. One recursion in `Text/Font` uses stack for each level, `outlineAux`, for glyphs that are
made of other glyphs. All others are loops or searches that halve an interval.

| Site | Rounds or levels | On more | Statement |
|---|---|---|---|
| `Outline.outlineAux` | At most `Limits.glyphDepth` + 1 levels, 9 by default, and at most 4097 whatever the limit is. At most 4096 visits for one outline, which count repeated and empty glyphs | Typed error for the levels, malformed for a cycle or the visits | `outline_visit`, `outline_levels_suffice` |
| `Outline.componentsFit`, `Glyf.decodeComponents` | One for each component. The visits that are left are the fuel, so a glyph with more components is refused before an array is made | Malformed | `outline_bounds` |
| `Outline.contourSegs`, `OutlineInt.walk` | One for each point, at most `Limits.glyphPoints` | Typed error | `outline_bounds` |
| `Glyf.decodeFlags`, `decodeCoords`, `endPoints`, `readGlyphs` | One for each point, contour or glyph, at most 65 535 | Malformed | `glyph_record_valid`, `glyph_slice_bounds` |
| `Cmap.seg4Find`, `group12Find` | One for each segment or group. The fuel is their number | No glyph | `cmap_rounds_suffice`, `font_cmap_bounds`, `cmap_search_work` |
| `Kern.search`, `Kern.lookup`, `parse` | The interval halves in each table. At most 1024 tables for pairs, `maxPairTables` | Malformed, unsupported for more tables | `font_kerning_tables`, `kerning_work` |
| `Gpos`, `GposMarks`, `OpenTypeLayout` | Counts of 16 bits from the table, checked against its size. The size of the table is the budget for repeated references | Malformed | |
| `Gsub` | One budget for a whole text, at most `Limits.fontBytes` units. A lookup inside another is not followed further | Unsupported | |
| `Gsub.coverage` | One level for each level of a balanced tree | | |

Measured with a stack of 1 MiB: 3 000 levels of glyphs work and 4 000 overflow it. With 8 MiB all 4 096 work. So keep
`Limits.glyphDepth` at 2 000 or less if a font can come from outside. `core.stress` runs crafted fonts at that limit:
a chain of 60 000 glyphs, glyphs that double at each level, 1 000 000 groups, and 65 535 kerning tables, which are refused.

**The time for one character.** `group12Find` reads the groups in order. Compiled code searches by halves, because
the order of the groups is a fact that `Cmap` keeps from the check: at most 21 groups for a character
(`cmap_search_work`). A font with 1 000 000 groups took 21 ms for its last character and takes 0.3 µs. The pinned
Inter has gained too: U+2192 took 36 µs and takes 0.2 µs. `seg4Find` still reads the segments in order. The length of
its table has 16 bits, so it has at most 8 191 segments, and the last one takes about 50 µs.

**The time for the distance of two glyphs.** `Kern.lookup` and `Gpos.pair` look into each table for each pair of a text.
A font could have 65 535 tables in `kern`, 2 ms for each pair, and in `GPOS` one reference for each of its bytes. A font
with more than 1024 is now refused with a typed error when it is read (`kerning_work`). The five pinned Inter fonts have 5
references, the pinned JetBrains Mono has none, and the DejaVu, Noto and Droid fonts of a Debian system have 2 or fewer,
for five scripts each. The worst accepted font takes about 16 µs for a pair with empty tables. A text has at
most as many pairs as bytes, so a paragraph at the limit of 16 MiB in such a font would still take minutes: bounded, not
short. `Shape2` has budgets of its own for substitutions and marks.

### Loops of the rasterizer (7c.rec.raster)

| Site | Rounds | Stack | Statement |
|---|---|---|---|
| `Graphics/Fill`, `Fast/DenseRow`, sparse rows: rows, sample lines, bytes of a row | The number of rows, of samples (`Config.samples`), of columns. The argument is the count itself | Constant | `fill_eq_coverage_spec`, `fill_work_bound` |
| `activate`, `edgeBBox.go` | The number of edges, enough to reach the last one | Constant | `raster_rounds_suffice` |
| `segCount`, `arcCount` | Up to `segCap` and `arcCap`. The result is fine enough or it is the cap | Constant | `raster_rounds_suffice` |
| `cubicLoop`, `cubicLoopFD`, `cubicLoopFDW`, `Stroke.cubicPts` | One for each chord, the last point is the end of the curve | Constant | `raster_rounds_suffice` for `cubicPts` |
| `Stroke.dashStartGo`, `Stroke.dashLoop` | The elements of the pattern, and segments + `dashEstimate` + 1. More rounds change nothing | Constant | `dash_rounds_suffice` |
| `Stroke.strokeDPath`, sum of the dash rounds | One for each subpath | Constant, `Fold.sum` | |
| `Fast/SmallSort`, `sortEdges` | Up to 64 entries by insertion, in loops. Above that `Array.mergeSort` of Lean's library | Constant, or one level for each halving | `sortBy_eq` |
| `Fast/Parallel.bands`, `start` | One for each band | One call for each band, at most the workers and at most the rows of the surface | `parallel_bands_bounded`, in the group `Correctness/Parallel` |
| `Parallel.run`, `Damage`, `Cull`, `Bounds`, `DisplayList.spares`, `Occlusion.select?`, `Clip.cov` | Levels of a drawing or clip | At most H levels, siblings in loops | `paint_depth` |
| `Checksum`, `Fast/{Image,PixelFormat,Solid,SolidRow,Triple,TripleCursor}`, `App/Fast/Blit` | Bytes or pixels, by a measure that falls | Constant | |

**Repaired:** the sum of the dash rounds used `List.sum`, which is not a loop. A dashed path with 40 000 subpaths
overflowed a stack of 1 MiB. The cases "edges" of `core.stress` run 1 000 000 subpaths and edges with this stack.

**Not proved:** the memory of the strips in `Fast/Parallel`. Each band works on a copy of its rows, so together
they hold the drawn rows a second time until they are joined. The runtime does not use this renderer.

### Compressed pictures (7c.rec.image)

A PNG file is untrusted input. No function that the decoder or the encoder runs uses stack for each byte, row, block
or chunk.

| Site | Rounds | Statement |
|---|---|---|
| `Inflate.blocks`, `codes`, `stored`, `copyBack` | Bits of the input, and bytes of the output up to the limit | `inflate_work_bounded`, `inflate_output_bounded` |
| `Inflate.decodeGo`, `decodeSym` | At most 15, one for each bit of a code. More read nothing else | `codec_rounds_suffice` |
| `Inflate.readLengths`, `readClLengths`, `build` | At most 316 code lengths, 19 and 288 symbols | `inflate_work_bounded` |
| `Inflate.{blocksW,codesW,decodeGoW,readLengthsW}` | They count the steps for `inflate_work_bounded` and use stack. Only statements and one test on small input use them | |
| `Deflate.deflateStoredFrom` | The specification, one call for each block of 65 535 bytes. Compiled code runs `storedGo`, a loop | `deflateStored_eq_fast` |
| `Deflate.fixedGo`, `matchLen` | One for each byte. A match has at most 258 bytes, the most that the format has | |
| `Deflate.BitW.flush` | 3, enough for fewer than 32 pending bits. The encoder adds at most 16 bits to at most 7 | `codec_rounds_suffice` |
| `Deflate.Ref.rev` | At most 9 levels, for the codes of the fixed table. Runs once | |
| `Png/Chunks.readRest` | One for each chunk, which has at least 12 bytes. The joined data are not larger than the file | `png_chunks_bounded` |
| `Png/Encode.idatGo`, `scanlines` | One for each chunk of 1 MiB, one for each byte | `png_framing_round_trip` |
| `Png/Pixels.unfilter`, `reconstruct`, `plainRows` | Bytes of a row, rows and pixels. The sides are checked before inflation | `png_stored_round_trip` |

**Memory of one decode:** the file, its joined compressed data (at most as large again), the decompressed rows (at
most what the header promises, after the check of `Limits.imageSide` and `Limits.side`) and the surface (4 bytes for
each pixel) can exist at the same time. The file itself has no limit in `Png.decode`. The caller chose what to read.

The cases "chunks", "blocks", "rows" and "bytes" of `core.stress` run 1 000 000 chunks with one byte each, 1 000 000
empty blocks, 1 000 000 rows and data that expand to 100 MB, with a stack of 1 MiB.

### Sound (7c.rec.audio)

A wave file, the messages of a sound server and the replies of a sound device are untrusted input. No function that
reads them uses stack for each byte, chunk, packet, value or frame.

| Site | Rounds | On more | Statement |
|---|---|---|---|
| `Audio/Wav.walk` | One for each chunk, at most one for 8 bytes of a file. The file is at most `Limits.audioClip` | Typed error, from the size alone | `wav_decode_work_bounded`, `wav_decode_bounded` |
| `Audio/Wav.chunksBytes` | One call for each chunk. It writes reference files for statements and tests | | |
| `Audio/Pcm.decodePairs` | The simple definition. Compiled code runs `decodePairsTR` | | `decodePairs_eq_decodePairsTR` |
| `Audio/Voices`: `render`, `cycleGo` | At most 64 frames read for each voice and each frame asked for, with at most `audioVoices` voices and `audioQueue` frames | Typed error | `voices_work_bounded`, `voices_pool_bounded` |
| `Pulse/Client.scanFrom` | One for each packet, and each takes 21 bytes or more of what was received | A malformed packet ends the session | `sound_packets_bounded` |
| `Pulse/Client.frames` | The simple definition. It uses stack and copies the rest for each packet. Only statements use it | | `sound_packets_bounded` |
| `Pulse/Client.State.receive` | It keeps less than `audioReply` + 20 bytes. Each read copies these and what has arrived | | `sound_packets_bounded`, `pulse_client_bounded` |
| `Pulse/Wire/Value`: `readSeq`, `readProps`, `readWords`, `zeroFrom` | The bytes of the packet, at most `audioReply`. Volumes have at most 255 | Typed error | `sound_value_rounds_suffice`, `pulse_value_progress` |
| `Audio/Mac.carry` | Three levels of replies. One call for each command of a step, and a step has a few for each stream | | `sound_reply_rounds_suffice` |

**Values do not nest.** A property list has entries, and an entry holds bytes. So there are no levels to bound.

**Repaired:** the check of a property list before it is sent used `List.decidableBAll` of Lean's library, which is not
a loop. A list with 100 000 entries overflowed a stack of 1 MiB. `Fold.ball` replaces it in compiled code of
every module that imports `Core/Fold`. Only lists that this side sends were affected.

**The slowest input.** A voice that repeats a clip of one frame at 64 times the speed copies each frame alone. Four such voices take
about 2 s for the largest request, 262 144 frames, which is 5 s of sound at 48 kHz. The speed is a choice of the program,
not of the file. A server that sends one packet byte by byte makes the client copy the kept part for each byte, which
takes less than 10 ms for 65 000 bytes.

The cases "sound" of `core.stress` run 3 000 000 empty chunks, 3 000 000 packets, 10 000 000 values and
1 000 000 entries with a stack of 1 MiB.

### Messages of a bus (7c.rec.bus)

Every byte of a message on a bus can come from another program. Values can have values inside them, and the codec uses
stack for each level. It counts the levels itself.

| Site | Rounds | On more | Statement |
|---|---|---|---|
| `Wire/Signature.scan` | One for each byte, at most 255, without using stack | Typed error before the first byte is read | `bus_signature_levels` |
| `Wire/Signature`: `Ty.codes`, `typeCodes`, `Ty.bounded` | One level for each code of a signature, at most 255 | 32 arrays and 32 records inside each other are the most that is accepted | `bus_signature_levels` |
| `Wire/Value`: `readAt`, `putAt` | At most 64 levels, counted down | Typed error | `bus_values_bounded` |
| `Wire/Value`: `within`, `same`, `sameList`, `sameEntries`, `Message.indices` | They walk an accepted value: at most 64 levels and `Limits.nodes` values | | `bus_values_bounded`, `bus_message_bounded` |
| `Wire/Value`: `elements`, `sequence`, `pairs` | One for each value, and each value counts before it is read | Typed error of `Limits.nodes` | `bus_values_bounded` |
| `DBus/Client` (`hello`, `cancel`), `DBus/Export` (`build`, `invoke`), `Message.unique` | Levels of a balanced tree | | |
| `AtSpi/Accessible.keyText` | The simple definition. Compiled code runs `keyTextLoop` | | private `keyText_eq` |
| `AtSpi.buildWithBirth` | A bucket of a hash table | | |
| `IBus/Wire/Text.decodeW` | A count for statements only | | |

**Not proved:** the statements bound the values of accepted messages. For a refused one the argument is that `readAt`
checks `Limits.nodes` and the levels before it reads a value. No theorem counts the work of a refused message.

**Repaired:** `keyText` writes the key of a view as text and used stack for each value inside another. Such a key
comes from the program, may have any depth, and is written only in the parity mode of the tests. 99 999 levels
overflowed a stack of 1 MiB.

The cases "bus" of `core.stress` run 1 000 000 array elements, 500 000 dictionary entries and header fields,
3 000 000 variants inside each other, which are refused at the 65th, and signatures of 255 open brackets.

### Displays (7c.rec.display)

| Site | Rounds | On more | Statement |
|---|---|---|---|
| `X11/Wire/RandRReply.records` | One for each monitor, without using stack. The names go into a balanced tree | Typed error of `Limits.children` | `randr_reply_work` |
| `X11/XSettings.records` | One for each setting, at most `Limits.eventQueue` | Typed error before the first one | `xsettings_work` |
| `X11/Shm.Pool.planAll` | One for each upload that got a segment, at most 3, and one more | The frame goes through PutImage | `segment_plan_bounded` |
| `X11/Host`: `copies`, `commands` | One for each segment of a step, and one for each output, at most `Limits.eventQueue` | | `shared_memory_step`, `display_output_bounded` |
| `X11/Host.farewell` | At most 4 tries | The rest is dropped | |
| `Wayland/Registry`, `Wayland/XkbKeymap` (`keycode`, `keycodes`) | Levels of a balanced tree | | `wayland_tables_work`, `wayland_keymap_work` |
| `Authentication.Hold.event` | Levels of a balanced tree of the keys that are down | At most `Limits.eventQueue` keys. A press beyond that passes, and its release is lost if it comes after a password prompt | |
| `Wayland/DataDevice.Request.encodeAll` | The requests of one step. The source fixes their number | | |
| `Wayland/Seat.words`, all functions `…W`, `Backend.History.applied` | For statements only | | |
| `Mac/Loop.readOn` | One for each record that waited, at most `Limits.eventQueue` | The rest stays for the next wait | `mac_wait_bounded` |
| `Mac/Surfaces.upload` | At most 16 areas | One write covers all | `mac_areas_bounded` |
| `Mac/Merge.Held.run`, `Win/Clipboard.lines` | The simple definitions. Compiled code runs loops | | `Held.run_eq_fast`, `bytes_fast` |
| `Mac/Ax.prepare`, `Mac/Menu.Build.add` | A bucket of a hash table | | |

The cases "display" of `core.stress` run the longest RandR reply with 699 049 monitors, 4096 settings, a full queue of
moves on macOS and 3 000 000 lines of copied text.

### Files and packets from outside (7c.rec.size)

| Input | What bounds it | Statement |
|---|---|---|
| The file given to `Png.decode` | The caller, who has it in memory already. The decoder keeps less than its size, reads each byte a fixed number of times, and gives a picture within `Limits.imageSide` and `Limits.side` | `png_input_kept`, `inflate_work_bounded` |
| A reply of an X11 server in parts | `Limits.displayReply`, 16 MiB. Each part copies what is there, so p parts copy at most p times the limit | `display_parts_copied` |
| A message of a Wayland compositor in parts | 65 532 bytes, whatever the limit is | `display_parts_copied` |

A limit for the PNG file itself would refuse correct pictures with long comments and save nothing. A program that reads
files of others checks the size before it reads them.

The host reads at most 64 KiB at a time. The largest reply then needs 256 reads and copies about 2 GiB in all. A server
that sends single bytes makes the program copy up to 16 MiB for each, but it has to send each one, and the loop
serves its other work between two reads. The server already sees every key and pixel, so this gives it nothing new.
No change was made: a buffer that grows in place would need the only reference to it, and the state before a turn keeps one.

### The application, the drivers and the rest (7c.rec.app)

| Site | Rounds | Statement |
|---|---|---|
| `App/Route.tellKeys` | The simple definition. Compiled code runs a loop over the shortcuts | private `tellKeys_eq_loop` |
| `Runtime.needsCapture`, `ScrollMotion.install`, `Pointing.anywhere`, `HitTarget.collect`, `LaidOut.words`, `A11y.collect`, `Box.snap`, `LayoutNode.prepare`, `LayoutScratch.prepare`, `DebugPaint.visit` | The levels of an accepted tree | `accepted_tree_depth`, `layout_depth`, `hit_depth` |
| `WindowRoster.advance`, `Windows.absorb`, `Machine.restrain`, `Controls.stage`, `Storage.Memory`, `KeyState.update` | A bucket of a hash table | |
| `Vsync.run`, `Vsync.timerRun`, `Latency.play`, `Route.dealt`, `Magnify.run`, `Validator.loopW`, `LayoutCheck.tree` and the counts of `HitWork` | For statements and tests only | |
| `Driver.drive`, `run` of the drivers for Wayland, Windows and macOS, `serve` of both drivers of sound | They run as long as the program does. The next round is the last action of a round, so it is a jump and uses no stack | |
| `Driver.Audio.serve` | Also calls itself for the time of a connection: at most three levels, since a session connects at most twice | `pulse_loop_connects` |
| `Driver.DeviceAudio.step` | At most three levels of replies | `sound_reply_rounds_suffice` |
| `Driver.Posix.withAll` | Three sockets | |

**Which modules are read.** `Tests/Core/RecursionUnlinked.lean` reads the drivers and the tools for a developer when it
is compiled. The test program does not link them, because the C code of the macOS driver exists only there. The suite
`core.recursion` reads all other modules, and compares the modules read in both places with the files below `LeanGtk/`.
A new file that nobody reads makes it fail. Statements and proofs are left out, because no program contains them.

**Repaired:** `tellKeys` used stack for each shortcut of the program when a key counts as an action of the user.
