#!/usr/bin/env python3
"""Write docs/api/ from the compiled environment (Plan.md section 5).

    python3 -I scripts/gen-api-docs.py            write the pages
    python3 -I scripts/gen-api-docs.py --check    fail if the committed pages are stale
    python3 -I scripts/gen-api-docs.py --gaps     list fields and constructors without a docstring

Needs an up-to-date `lake build` and never builds. scripts/api-docs.lean prints the names,
signatures, docstrings, fields and constructors; AREAS below decides which of them get a page.

The rule: a page lists what an application writes in its model, update, view, tests or main.
Theorems, instances and private names are never listed. A module written for applications is
taken whole ("*"), less the helpers named after "-". From any other module only the names given
here are taken. All modules under Fast/, Spec/, Proofs/ and Backend/ are left out, except the
types of Backend/ that a main function has to write. Every listed name must have a docstring;
otherwise the script fails.
"""
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "api"
SOURCE = "../../"

# page: (title, introduction, [(module, "names")]). "*" is the whole module, "-name" leaves one
# out, "Name.*" takes everything below a name.
AREAS = {
    "app": ("Programs, commands and windows", """\
A program is a model, an `update` function, a `scene` and a list of subscriptions. Commands ask
the host for something; subscriptions bring messages in.""", [
        ("App.Program", "*"), ("App.Cmd", "EffectId TaskId Task DialogMode DialogRequest "
         "NotificationPriority NotificationRequest Cmd"),
        ("App.Activation", "Instant Duration UserActivation"), ("App.Sub", "*"),
        ("App.Scene", "WindowKey WindowOptions WindowSpec Scene Window Scene.addWindow"),
        ("App.GameLoop", "*"), ("App.Storage", "*"), ("Core.FileDrop", "FileDrop.Grant"),
        ("App.Fs", "* -FileChooser.child -FileChooser.basename"), ("App.Embed", "*")]),
    "view": ("Views", """\
A view is a block of nodes that send messages of type `μ`. Containers take the block as their
first argument; modifiers wrap or change what stands before them.""", [
        ("View.Basic", "* -ViewM.emit -ViewM.mapNodes -ViewM.nodes -ViewM.one -ViewM.checked"),
        ("View.Builder", "*"), ("View.Primitives", "*"), ("View.ForEach", "*"),
        ("View.Modifiers", "*"), ("View.Offset", "*"), ("View.Theme", "ViewM.*"),
        ("View.Environment", "ViewM.environment"), ("View.Binding", "Update Binding Binding.Iso "
         "Binding.ofLens Binding.field Binding.map Binding.index Binding.some"),
        ("Dev.ViewMacros", "*"), ("Dev.Stateful", "statefulTerm"), ("View.Stateful", "View.withLocalState"),
        ("View.Map", "View.map"), ("View.Memo", "*"), ("Dev.Preview", "«command#preview_»")]),
    "widgets": ("Widgets", """\
Controls show a value and send a message; they keep no copy of the value. Most take a
[`Binding`](view.md#binding) and a title that is also the accessible name.""", [
        ("Widgets." + m, names) for m, names in [
            ("Text", "*"), ("Button", "* -Button.title"), ("Icon", "Icon"),
            ("Toggle", "Toggle Checkbox RadioGroup"), ("Picker", "PickerStyle Picker"),
            ("Slider", "Slider"), ("Stepper", "Stepper"), ("Progress", "ProgressView Gauge"),
            ("TextField", "TextField.singleLine"), ("SecureField", "SecureField"),
            ("TextEditor", "TextEditor.Style TextEditor.editable TextEditor"),
            ("TextSelection", "ViewM.selectable"), ("FindBar", "FindBar.Action FindBar.State "
             "FindBar.start FindBar.State.update FindBar.State.editor FindBar"),
            ("Form", "Section Form"), ("List", "ListRow ListView View.List ListView.selectable"),
            ("Lazy", "LazyRows.Painter LazyGrid LazyVStack"),
            ("Disclosure", "DisclosureGroup DisclosureGroup.header OutlineNode OutlineGroup"),
            ("Divider", "*"), ("ScrollView", "ScrollView.named"), ("TabView", "*"),
            ("Navigation", "*"), ("SplitView", "NavigationSplitView"),
            ("Alert", "Alert.Action Alert ConfirmationDialog"), ("Sheet", "Sheet"),
            ("Layer", "Layer Layer.stack"), ("Menu", "Menu.Item Menu ContextMenu"),
            ("MenuBar", "MenuBar.Group MenuBar MenuBar.popup"),
            ("Toolbar", "Toolbar.Measured Toolbar.measure Toolbar Toolbar.window"),
            ("WindowChrome", "StatusLine WindowChrome WindowChrome.view"),
            ("FileChooser", "*"), ("Image", "ImageSizing Image.fitted"), ("Canvas", "Canvas"),
            ("PixelView", "PixelScaling PixelView PixelView.checked"),
            ("TiledCanvas", "TiledCanvas.Layout TiledCanvas.Layout.pan TiledCanvas.Layout.zoomAt "
             "TiledCanvas.Job TiledCanvas.State TiledCanvas.start TiledCanvas.State.update "
             "TiledCanvas.State.receive TiledCanvas.State.cancel TiledCanvas"),
            ("ContentOverlay", "ContentOverlay.Note ContentOverlay.Mark ContentOverlay")]]),
    "layout": ("Layout", """\
Sizes and positions are exact: a `Len` is a whole number of 1/64 logical pixels. The stacks and
`.frame` of [Views](view.md) cover most needs. A layout of your own is an instance of `Layout`;
`Layout.clamped` makes any layout safe to use without a proof.""", [
        ("Core.Len", "Len Len.ofPx Len.toRat Len.ofRat"),
        ("Core.Geom", "Point Size Rect GPoint GSize GRect"), ("Core.Scale", "Scale Scale.one Scale.ofRat?"),
        ("Layout.Frame", "EdgeInsets EdgeInsets.uniform FrameLimit Frame"),
        ("Layout.Align", "HorizontalAlignment VerticalAlignment Alignment"),
        ("Layout.Grid", "GridTrack GridCell Grid Grid.checked"),
        ("Layout.Constraints", "MaxLen Constraints Constraints.tight Constraints.loose Constraints.unbounded"),
        ("Layout.Box", "Placed Box"), ("Layout.Target", "*"), ("Layout.Node", "*")]),
    "style": ("Colors, themes, fonts and symbols", """\
Views name colors and fonts by role. The theme, the contrast setting and the text scale of the
environment decide what they look like.""", [
        ("Core.Color", "Straight Rgba Rgba.ofRgb Rgba.ofStraight Rgba.transparent"),
        ("Style.Tokens", "ColorToken ColorValue ButtonStyle"),
        ("Style.Theme", "Theme Theme.color Theme.select"), ("Tree.Node", "Font"),
        ("Tree.Env", "EnvKey EnvKey.colorScheme EnvKey.contrast EnvKey.layoutDirection "
         "EnvKey.textScale EnvKey.reduceMotion ColorScheme Contrast LayoutDirection"),
        ("Style.Symbols", "Symbol")]),
    "event": ("Input, gestures and shortcuts", """\
Most programs need only the handlers of the controls. These types appear in raw key and window
subscriptions, drags, drops and shortcuts.""", [
        ("Event.Keys", "*"), ("Event.KeyState", "*"),
        ("Event.Input", "PointerAction PointerEvent ScrollEvent TextEvent WindowEvent RawEvent Event"),
        ("View.Gesture", "*"), ("View.DragDrop", "*"),
        ("Event.Shortcut", "Shortcut.Chord Shortcut.Scope Shortcut.Binding"),
        ("App.MenuCommands", "MenuCommands.Command MenuCommands.build MenuCommands.Table "
         "MenuCommands.Table.groups MenuCommands.Table.items MenuCommands.Table.install")]),
    "anim": ("Animation", """\
`.animation` animates a subtree when a value changes, `withAnimation` animates what one action
changes, and `.transition` says how a view appears and disappears.""", [
        ("Anim.Timeline", "Animation Animation.*"), ("Anim.Curve", "Curve"),
        ("Anim.Spring", "Spring.Config"),
        ("Anim.Transition", "Transition Transition.*"),
        ("View.Animation", "AnimatedAction withAnimation ViewM.animation"),
        ("View.Transition", "ViewM.transition View.transition")]),
    "text": ("Text editing", """\
`TextField` needs none of this. `TextEditor.editable` shows an `EditorLayout`, which an
application builds from its text.""", [
        ("Text.Buffer", "TextBuffer TextBuffer.ofString TextBuffer.length TextBuffer.selected TextBuffer.select"),
        ("Text.EditorLayout", "EditorLayout EditorLayout.make EditorLayout.resize EditorLayout.move"),
        ("Text.Search", "TextSearch.Mode TextSearch.Range TextSearch.Results TextSearch.find")]),
    "graphics": ("Drawing and images", """\
A `Canvas` or a custom painter returns a `DisplayList`. Pictures come from `Png.decode` or from
pixels that the program computes.""", [
        ("Graphics.DisplayList", "ImageFilter DisplayList"),
        ("Graphics.Paint", "GradientShape Gradient Paint Paint.linear Paint.radial"),
        ("Graphics.Path", "PathCmd Path Path.empty Path.moveTo Path.lineTo Path.quadTo Path.cubicTo "
         "Path.close Path.append Path.rect Path.roundedRect Path.ellipse Path.circle"),
        ("Graphics.Stroke", "LineCap LineJoin StrokeStyle"),
        ("Graphics.Image", "Image Image.ofFn Image.generate"), ("Graphics.Png.Decode", "Png.decode"),
        ("Graphics.Png.Encode", "Png.encode"), ("Tree.PixelStore", "PixelBuffer")]),
    "audio": ("Sound", """\
A program asks for sound with values of `Audio.Request`, which it sends through an effect of its
own. [sound.md](../sound.md) is the guide.""", [
        ("Audio.Format", "SampleFormat Channels Spec"),
        ("Audio.Request", "* -Request.id"), ("App.Audio", "*"),
        ("Audio.Pcm", "Pcm Pcm.ofSamples Pcm.silence Pcm.append"),
        ("Audio.Clip", "Clip Clip.ofWav Clip.ofPcm Clip.ofSamples Clip.frames"),
        ("Audio.Voices", "VoiceId PlayConfig Voices Voices.create Voices.play Voices.stop "
         "Voices.stopAll Voices.setGain Voices.setLooping Voices.isPlaying Voices.count Voices.render"),
        ("Driver.AudioSession", "Session Config"), ("Driver.Audio", "withSession"), ("Driver.MacAudio", "withSession")]),
    "driver": ("Running a program", """\
`App.run` opens a program on the local X11 display. The other entry points take effects, other
display systems or desktop services. What each of them may reach is in [safety.md](../safety.md).""", [
        ("Driver.App", "*"), ("Driver.Run", "*"), ("Driver.Late", "*"),
        ("Backend.X11.Loop", "Driver.Config Driver.Stats Driver.Stats.elapsed Driver.settings"),
        ("Tree.FontDiscovery", "FontDirectory"), ("Driver.Mac", "*"), ("Backend.Mac.Loop", "Config Stats"),
        ("Backend.Mac.Service", "Config"),
        ("Driver.Wayland", "*"), ("Backend.Wayland.Loop", "Config Stats")]),
    "test": ("Tests without a display", """\
`UITest` drives a program through the same input, layout and paint code as a window. Controls
are found by role and accessible name.""", [
        ("Test.Harness", "*"), ("Backend.Headless", "Headless.Machine Headless.Step Headless.start "
         "Headless.send Headless.Machine.png Headless.Machine.surface"),
        ("App.Host", "HostInput"), ("Test.Audio", "*")]),
    "core": ("Errors and limits", """\
Failures are values. Every bound of the toolkit is a field of `Limits`.""", [
        ("Core.Error", "Error Result"), ("Core.Limits", "LimitKind Limits Limits.default"),
        ("Core.Storable", "Storable")]),
}

# How the reader writes the syntax that these parsers accept.
SYNTAX = {"«termBind%_»": "bind%", "statefulTerm": "stateful%", "Preview.«command#preview_»": "#preview"}
KINDS = {"syntax": "syntax", "opaque": "def"}


def fail(message):
    print(f"gen-api-docs: {message}", file=sys.stderr)
    raise SystemExit(1)


def load():
    build = subprocess.run(["lake", "build", "--no-build"], cwd=ROOT, capture_output=True, encoding="utf-8")
    if build.returncode:
        fail("the build is not up to date; run lake build first\n" + build.stdout[-2000:] + build.stderr[-2000:])
    run = subprocess.run(["lake", "env", "lean", "scripts/api-docs.lean"], cwd=ROOT, encoding="utf-8",
                         capture_output=True, env={**os.environ, "LGTK_API_DOCS": "1"})
    if run.returncode:
        fail("scripts/api-docs.lean failed\n" + run.stdout[-2000:] + run.stderr[-2000:])
    modules, aliases = {}, []
    for line in run.stdout.splitlines():
        entry = json.loads(line)
        if "alias" in entry:
            aliases.append(entry)
        else:
            modules.setdefault(entry["module"], []).append(entry)
    for entries in modules.values():
        entries.sort(key=lambda e: (e["line"], e["name"]))
    return modules, aliases


def short(name):
    return name.removeprefix("LeanGtk.")


def select(entries, module, names):
    """The entries that a line of AREAS names. Suffixes are enough when they are unambiguous."""
    words = names.split()
    out, chosen = [w[1:] for w in words if w.startswith("-")], set()

    def matches(entry, word):
        name = short(entry["name"])
        if word.endswith(".*"):
            return ("." + name).rpartition("." + word[:-2] + ".")[1] != ""
        return name == word or name.endswith("." + word) and not any(
            short(e["name"]) == word for e in entries)

    for word in words:
        if word.startswith("-"):
            continue
        found = [e["name"] for e in entries if word == "*" or matches(e, word)]
        if not found:
            fail(f"{module}: nothing is called {word}")
        chosen.update(found)
    for word in out:
        if not any(matches(e, word) for e in entries):
            fail(f"{module}: nothing to leave out is called {word}")
    return [e for e in entries if e["name"] in chosen and not any(matches(e, w) for w in out)]


def clean(text):
    return text.replace("LeanGtk.", "").replace("self.", "")


def code(entry):
    name = short(entry["name"])
    if entry["kind"] == "syntax":
        return None
    signature = entry["signature"].replace(entry["name"], name, 1).replace("LeanGtk.", "")
    if len(signature) > 98:
        signature = wrap(signature)
    text = f"{KINDS.get(entry['kind'], entry['kind'])} {signature}"
    if entry.get("value") and len(entry["value"]) < 200:
        text += f" := {clean(entry['value'])}"
    return text


def wrap(signature):
    """Break before binders and the result type, never inside brackets."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(signature):
        if c in "([{⦃":
            if depth == 0 and i and signature[i - 1] == " ":
                parts.append(signature[start:i - 1])
                start = i
            depth += 1
        elif c in ")]}⦄":
            depth -= 1
        elif depth == 0 and signature.startswith(" : ", i):
            parts.append(signature[start:i])
            start = i + 1
    parts.append(signature[start:])
    lines = [""]
    for part in parts:
        if lines[-1] and len(lines[-1]) + len(part) > 90:
            lines.append("    " + part)
        else:
            lines[-1] += (" " if lines[-1] else "") + part
    return "\n".join(lines)


def member(text, doc):
    line = f"- `{text}`"
    return line + (" — " + " ".join(doc.split()) if doc else "")


def members(entry):
    lines = []
    for f in entry.get("fields", []):
        if f["private"]:
            continue
        if f["proof"]:
            lines.append(member(f"{f['name']} : {clean(f['type'])}", f["doc"] or "A proof."))
            continue
        default = f["default"]
        shown = f" := {clean(default)}" if default is not None and len(default) < 80 else (
            " := …" if default is not None else "")
        lines.append(member(f"{f['name']} : {clean(f['type'])}{shown}", f["doc"]))
    ctors = entry.get("constructors", [])
    if ctors and all(not c["args"] and not c["doc"] for c in ctors):
        lines.append(", ".join(f"`.{c['name']}`" for c in ctors))
    else:
        for c in ctors:
            lines.append(member(clean(f".{c['name']} {c['args']}").strip(), c["doc"]))
    return lines


def anchor(name):
    return "".join(c for c in name.lower() if c.isalnum() or c in "-_ ").replace(" ", "-")


def heading(entry):
    if entry["kind"] == "syntax":
        return SYNTAX[short(entry["name"])]
    return short(entry["name"])


HEADER = "<!-- Written by scripts/gen-api-docs.py. Change the docstrings, not this page. -->\n"


def pages(modules, aliases):
    out, missing, index, seen = {}, [], [], {}
    also = {}
    for a in aliases:
        also.setdefault(a["target"], []).append(short(a["alias"]))
    for page, (title, intro, sources) in AREAS.items():
        lines = [HEADER, f"# {title}\n", intro + "\n", "[All pages](README.md)\n"]
        names = []
        for module, wanted in sources:
            full = "LeanGtk." + module
            if full not in modules:
                fail(f"no module {full}")
            entries = select(modules[full], module, wanted)
            path = f"LeanGtk/{module.replace('.', '/')}.lean"
            if not (ROOT / path).exists():
                fail(f"no file {path}")
            lines.append(f"## {full}\n\nDefined in [{path}]({SOURCE}{path}).\n")
            for entry in entries:
                if entry["name"] in seen:
                    fail(f"{entry['name']} is on {seen[entry['name']]} and on {page}")
                seen[entry["name"]] = page
                if not entry["doc"]:
                    missing.append(entry["name"])
                    continue
                name = heading(entry)
                names.append(name)
                lines.append(f"### `{name}`\n")
                if text := code(entry):
                    lines.append(f"```lean\n{text}\n```\n")
                if entry["name"] in also:
                    lines.append("Also written " + ", ".join(f"`{x}`" for x in also[entry["name"]]) + ".\n")
                lines.append(entry["doc"] + "\n")
                if rows := members(entry):
                    lines.append("\n".join(rows) + "\n")
        out[f"{page}.md"] = "\n".join(lines).rstrip() + "\n"
        index.append((page, title, names))
    if missing:
        fail("no docstring on:\n  " + "\n  ".join(missing))
    total = sum(len(n) for _, _, n in index)
    lines = [HEADER, "# API reference\n", f"""\
{total} declarations that applications use, by area. Names are written as after `open LeanGtk`.

**What is listed.** What an application writes in its model, `update`, view, tests or `main`.
Theorems, instances, private names, fast implementations and the insides of the backends are not
here; [api-0.9.md](../api-0.9.md) has every exported name without a description, and
[specs.csv](../../specs.csv) the proved statements. The table `AREAS` in
[gen-api-docs.py](../../scripts/gen-api-docs.py) decides.

**How it is made.** `python3 -I scripts/gen-api-docs.py` writes these pages from the compiled
library after `lake build`; with `--check` it fails when they are stale.
"""]
    for page, title, names in index:
        links = ", ".join(f"[`{n}`]({page}.md#{anchor(n)})" for n in names)
        lines.append(f"## [{title}]({page}.md)\n\n{links}\n")
    out["README.md"] = "\n".join(lines).rstrip() + "\n"
    return out


def main():
    # The same bytes on Windows, where Python would write CRLF in the code page of the system.
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8", newline="\n")
    args = sys.argv[1:]
    if args not in ([], ["--check"], ["--gaps"]):
        print(__doc__, file=sys.stderr)
        raise SystemExit(2)
    modules, aliases = load()
    if args == ["--gaps"]:
        for sources in AREAS.values():
            for module, wanted in sources[2]:
                for e in select(modules["LeanGtk." + module], module, wanted):
                    if not e["doc"]:
                        print(f"{e['name']}: no docstring")
                    rows = [f for f in e.get("fields", []) if not f["private"] and not f["proof"]]
                    bare = [f["name"] for f in rows + e.get("constructors", []) if not f["doc"]]
                    if bare:
                        print(f"{e['name']}: {' '.join(bare)}")
        return
    result = pages(modules, aliases)
    have = {p.name: p.read_text(encoding="utf-8") for p in sorted(OUT.glob("*.md"))} if OUT.exists() else {}
    if args == ["--check"]:
        stale = sorted(n for n in result.keys() | have.keys() if result.get(n) != have.get(n))
        if stale:
            fail("docs/api/ is stale (" + ", ".join(stale) + "); run python3 -I scripts/gen-api-docs.py")
        print(f"gen-api-docs: {len(result)} pages are current.")
        return
    OUT.mkdir(parents=True, exist_ok=True)
    for name in have.keys() - result.keys():
        (OUT / name).unlink()
    for name, text in result.items():
        (OUT / name).write_bytes(text.encode("utf-8"))
    print(f"gen-api-docs: wrote {len(result)} pages.")


if __name__ == "__main__":
    main()
