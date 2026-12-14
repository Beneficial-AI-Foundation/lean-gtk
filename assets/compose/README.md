# Local Compose input

The source is [libX11 1.8.12, en_US.UTF-8 Compose.pre](https://github.com/mirror/libX11/blob/59917d28a3c41ad22d6fc52e323cafe2cdd596d5/nls/en_US.UTF-8/Compose.pre)
at commit `59917d28a3c41ad22d6fc52e323cafe2cdd596d5`. The file credits
David Monniaux. The upstream [COPYING](https://github.com/mirror/libX11/blob/59917d28a3c41ad22d6fc52e323cafe2cdd596d5/COPYING)
is included with the X.Org MIT-style terms, copyright notices and legacy
licenses. The only change is removal of a trailing blank line. Its original
SHA-256 is
`2e7012a140f000735a7172674a2d314398d79622444fba65d108b029b29ab283`.
The Compose source carries no separate license notice.
The pinned [X11 keysym header](../x11/keysymdef.h) supplies symbol numbers
under the [notices in that directory](../x11/LICENSE).

## Scope

The generator retains 1,593 rules in upstream order. It normalizes spacing,
keeps the exact UTF-8 result and drops result keysym names and comments.

* 961 rules start with Multi_key followed by two printable ASCII symbols.
* 632 rules start with one of 30 dead keysyms and end in a printable ASCII
  symbol (including space) or the same dead keysym.
* Eight results contain two Unicode scalars. Each is one editor commit.

Longer sequences, multiple different dead keys, non-ASCII input symbols,
per-user Compose files and other locales are outside this subset. The table
needs no filesystem access at startup. Its packed key is 128 times the first
symbol plus the last, with zero denoting a repeated dead key. ASCII leaders
follow Multi_key. A dead leader is its own keysym. Generation rejects duplicate
packed keys and sorts only the generated binary-search tables.

## Reproduction

From the repository root, run the following offline checks. Omit `--check`
to update the generated region in `LeanGtk/Event/Compose.lean`.

```sh
(cd assets/compose && sha256sum -c SHA256SUMS)
python3 -I scripts/gen-compose.py --check
```

To verify extraction from upstream, fetch the pinned data into a fresh
temporary directory. The generator verifies the source digest before parsing
and the extracted subset digest before writing. No upstream code runs.

```sh
tmp=$(mktemp -d)
url=https://raw.githubusercontent.com/mirror/libX11/59917d28a3c41ad22d6fc52e323cafe2cdd596d5
curl -fsSL "$url/nls/en_US.UTF-8/Compose.pre" -o "$tmp/Compose.pre"
python3 -I scripts/gen-compose.py --source "$tmp/Compose.pre" --check
```

The source SHA-256 is
`cba1921a6b927218a9d4c2888454ec4970ce976842ba7a6a1dc018220bf55ac0`.
Omit `--check` to restore the vendored subset from that input.

## Integration

Keep one `LeanGtk.Compose.State` per focused editor lifetime. For core X11,
use `state.feed X11.Keymap.text? (.key key)` **in place of** the ordinary
key-plus-text pair in `Translate.key`. Advance state once and queue the
returned events in order, retrying any deferred suffix without retranslation.
Continue to enforce input validation and text limits. Propagate editor errors
and clear any remaining overlay after a rejected commit.

An empty preedit claims the text channel without inserting the prefix.
Physical keys and releases remain observable. Modifiers preserve the prefix.
Command chords and navigation dismiss the overlay before key dispatch.
Escape, Backspace and invalid sequences cancel without insertion. Pending
auto-repeat presses cannot complete the sequence. Normal typing retains
ordinary repeat semantics. Pass external text and window resets through
`feed`. Deliver `state.reset` before changing focus, keyboard maps or input
method. Use a single composition owner so local and platform IMEs never
synthesize text for the same press.
