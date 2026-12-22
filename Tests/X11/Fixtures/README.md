# Private Xvfb recording

`window.bin` is a server-to-client byte stream from a fresh local Xvfb on
2026-12-14, recorded with `scripts/with-xvfb.sh` at 1280×800, depth 24.
The packages were xvfb 2:21.1.16-1.3+deb13u4+dhi2 and xdotool
1:3.20160805.1-5.1. The 24,612 bytes have SHA-256
`3cd676ac7dcdfd921b06ec6d968edcc63b7697cd2e4a3b5fed114ed9077117bd`.

The capture used the toolkit's Posix socket, Startup.connect and
Session.State.receive. The recorder requested a 200×100 window titled
`Fixture` with default WM settings. It drained Session.State.poll before
each receive. Once visible, xdotool focused the window, moved the pointer to
(20, 10), clicked button 1, typed `a` and resized the window to 240×120.
The recorder stopped after one second idle, at a frame boundary. It saved
only received bytes and checked that neither authorization field appeared
in them. No client requests, credentials or application data were recorded.

| Start byte | Content |
| ---: | --- |
| 0 | Successful setup with screen, format, depth and visual records |
| 2596 | Seven atom replies, BIG-REQUESTS query, resource property and extension enable |
| 2916 | Initial keyboard and modifier mappings |
| 9956 | Property, map, exposure, focus, pointer and button events |
| 10340 | Two mapping notifications followed by a key press before either refresh |
| 10436 | Two pairs of keyboard and modifier replies |
| 24516 | Key release, configure and exposure |

Run `lake exe fuzz x11` at the repository root. The campaign is offline.
It checks the recording first, then starts each mutation from one of 35
packet boundaries with the corresponding pending requests, resource IDs
and translation state. A trial mutates a suffix of whole packets fitting
in 8192 bytes, then splits the input and checks incremental decoding.
Replay an index with `lake exe fuzz x11 1 20261213 INDEX`.

The four stream outcomes distinguish completion (including a terminal
server response), incomplete input at EOF, size-limit errors and other
rejections. Packet counters include valid prefixes of rejected streams.
The checked sizes cover the assembled byte buffer, decoder progress,
wire footprints including nested arrays and padding, requested additional
bytes and bounded queue lengths. They do not measure allocator overhead or
the combined heap usage of retained Lean values.
