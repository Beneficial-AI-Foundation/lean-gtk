#!/usr/bin/env python3
"""Independent PNG check (Plan.md section 9: "PNG against an independent decoder"; task 1.8).

Decodes a PNG with Python's standard library only (zlib, struct, hashlib) and checks it
strictly, so that lean-gtk's encoder (LeanGtk/Graphics/Png/Encode.lean) is compared against a
decoder it shares no code with.

Checks: the 8-byte signature; every chunk's length and CRC-32; IHDR first, 13 bytes, bit depth
8, colour type 6 (RGBA), compression 0, filter 0, interlace 0, sides 1 .. 2^31-1; at least one
IDAT, consecutive; IEND last and empty; no bytes after IEND; the concatenated IDAT data is one
complete zlib stream (Adler-32 checked by zlib) with nothing after it; every scanline has a
filter type 0..4, and all five filters are undone (None, Sub, Up, Average, Paeth). Ancillary
chunks are reported and skipped; unknown critical chunks are errors.

Usage:
  python3 -I scripts/png-check.py FILE.png                 # print the summary
  python3 -I scripts/png-check.py FILE.png --compare RAW   # RAW: w*h*4 straight RGBA bytes
  python3 -I scripts/png-check.py FILE.png --compare-png OTHER.png   # same decoded pixels
  python3 -I scripts/png-check.py --self-test              # encode/decode fixtures in memory

Output (one line on success):
  ok WIDTHxHEIGHT idat=N filters=0,1,.. sha256=<SHA-256 of the decoded RGBA pixels>
Exit status: 0 on success, 1 on any check failure or mismatch, 2 on usage errors.

Task 1.11 (lgtk-snap, golden suite) calls it as
  python3 -I scripts/png-check.py Tests/golden/scenes/test-card.png --compare <raw RGBA dump>
where the raw dump holds the straight RGBA bytes the encoder was given (row-major, no filter
bytes).
"""

import hashlib
import struct
import sys
import zlib

SIGNATURE = b"\x89PNG\r\n\x1a\n"


class PngError(Exception):
    pass


def read_chunks(data):
    if data[:8] != SIGNATURE:
        raise PngError("bad signature")
    pos = 8
    chunks = []
    while True:
        if pos + 8 > len(data):
            raise PngError(f"truncated chunk header at byte {pos}")
        length, ctype = struct.unpack(">I4s", data[pos:pos + 8])
        if length > 0x7FFFFFFF:
            raise PngError(f"chunk length {length} too large at byte {pos}")
        end = pos + 8 + length + 4
        if end > len(data):
            raise PngError(f"truncated chunk {ctype!r} at byte {pos}")
        body = data[pos + 8:pos + 8 + length]
        (crc,) = struct.unpack(">I", data[pos + 8 + length:end])
        want = zlib.crc32(ctype + body) & 0xFFFFFFFF
        if crc != want:
            raise PngError(f"CRC mismatch in chunk {ctype!r} at byte {pos}: "
                           f"{crc:08x} != {want:08x}")
        if not all(65 <= c <= 90 or 97 <= c <= 122 for c in ctype):
            raise PngError(f"invalid chunk type {ctype!r} at byte {pos}")
        chunks.append((ctype, body))
        pos = end
        if ctype == b"IEND":
            break
    if pos != len(data):
        raise PngError(f"{len(data) - pos} bytes after IEND")
    return chunks


def paeth(a, b, c):
    p = a + b - c
    pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def unfilter(raw, width, height, bpp=4):
    stride = width * bpp
    if len(raw) != height * (stride + 1):
        raise PngError(f"decompressed size {len(raw)} != {height} * {stride + 1}")
    out = bytearray(height * stride)
    prev = bytearray(stride)
    used = set()
    for y in range(height):
        base = y * (stride + 1)
        ftype = raw[base]
        used.add(ftype)
        line = bytearray(raw[base + 1:base + 1 + stride])
        if ftype == 0:
            pass
        elif ftype == 1:
            for i in range(bpp, stride):
                line[i] = (line[i] + line[i - bpp]) & 0xFF
        elif ftype == 2:
            for i in range(stride):
                line[i] = (line[i] + prev[i]) & 0xFF
        elif ftype == 3:
            for i in range(stride):
                left = line[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + ((left + prev[i]) >> 1)) & 0xFF
        elif ftype == 4:
            for i in range(stride):
                left = line[i - bpp] if i >= bpp else 0
                upleft = prev[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + paeth(left, prev[i], upleft)) & 0xFF
        else:
            raise PngError(f"row {y}: invalid filter type {ftype}")
        out[y * stride:(y + 1) * stride] = line
        prev = line
    return bytes(out), sorted(used)


def decode(data):
    """Return (width, height, rgba_bytes, info) or raise PngError."""
    chunks = read_chunks(data)
    if not chunks or chunks[0][0] != b"IHDR":
        raise PngError("first chunk is not IHDR")
    ihdr = chunks[0][1]
    if len(ihdr) != 13:
        raise PngError(f"IHDR has {len(ihdr)} bytes, not 13")
    width, height, depth, ctype, comp, filt, interlace = struct.unpack(">IIBBBBB", ihdr)
    if not (1 <= width <= 0x7FFFFFFF and 1 <= height <= 0x7FFFFFFF):
        raise PngError(f"invalid size {width}x{height}")
    if (depth, ctype, comp, filt, interlace) != (8, 6, 0, 0, 0):
        raise PngError("not RGBA8 non-interlaced: depth/colour/compression/filter/interlace = "
                       f"{depth}/{ctype}/{comp}/{filt}/{interlace}")
    if chunks[-1][0] != b"IEND" or chunks[-1][1]:
        raise PngError("missing or non-empty IEND")
    idat_idx = [i for i, (t, _) in enumerate(chunks) if t == b"IDAT"]
    if not idat_idx:
        raise PngError("no IDAT")
    if idat_idx != list(range(idat_idx[0], idat_idx[-1] + 1)):
        raise PngError("IDAT chunks are not consecutive")
    ancillary = []
    for t, _ in chunks[1:-1]:
        if t == b"IDAT":
            continue
        if t in (b"IHDR", b"IEND"):
            raise PngError(f"duplicate {t!r}")
        if 65 <= t[0] <= 90:
            raise PngError(f"unknown critical chunk {t!r}")
        ancillary.append(t.decode("ascii"))
    stream = b"".join(chunks[i][1] for i in idat_idx)
    d = zlib.decompressobj()
    try:
        raw = d.decompress(stream)
        raw += d.flush()
    except zlib.error as e:
        raise PngError(f"zlib: {e}") from e
    if not d.eof:
        raise PngError("zlib stream is incomplete")
    if d.unused_data:
        raise PngError(f"{len(d.unused_data)} bytes after the zlib stream")
    rgba, filters = unfilter(raw, width, height)
    info = {"idat": len(idat_idx), "filters": filters, "ancillary": ancillary}
    return width, height, rgba, info


def summary(width, height, rgba, info):
    extra = f" ancillary={','.join(info['ancillary'])}" if info["ancillary"] else ""
    return (f"ok {width}x{height} idat={info['idat']} "
            f"filters={','.join(map(str, info['filters']))}{extra} "
            f"sha256={hashlib.sha256(rgba).hexdigest()}")


def first_diff(a, b, width):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            px = i // 4
            return f"first difference at pixel ({px % width}, {px // width}) channel {i % 4}: {x} != {y}"
    return f"sizes differ: {len(a)} != {len(b)}"


# --- self-test: a minimal independent encoder exercising every filter type -------------

def encode_for_test(width, height, rgba, filters, level):
    stride = width * 4
    raw = bytearray()
    prev = bytes(stride)
    for y in range(height):
        line = rgba[y * stride:(y + 1) * stride]
        f = filters[y % len(filters)]
        out = bytearray(stride)
        for i in range(stride):
            left = line[i - 4] if i >= 4 else 0
            up = prev[i]
            upleft = prev[i - 4] if i >= 4 else 0
            pred = [0, left, up, (left + up) >> 1, paeth(left, up, upleft)][f]
            out[i] = (line[i] - pred) & 0xFF
        raw.append(f)
        raw += out
        prev = line

    def chunk(t, body):
        return struct.pack(">I", len(body)) + t + body + struct.pack(
            ">I", zlib.crc32(t + body) & 0xFFFFFFFF)

    ihdr = struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0)
    z = zlib.compress(bytes(raw), level)
    half = len(z) // 2
    return (SIGNATURE + chunk(b"IHDR", ihdr) + chunk(b"IDAT", z[:half]) +
            chunk(b"IDAT", z[half:]) + chunk(b"IEND", b""))


def self_test():
    failures = 0
    for (w, h) in [(1, 1), (3, 2), (7, 5), (16, 9)]:
        rgba = bytes(((x * 37 + y * 101 + k * 13) * (k + 1)) & 0xFF
                     for y in range(h) for x in range(w) for k in range(4))
        for filters in ([0], [1], [2], [3], [4], [0, 1, 2, 3, 4]):
            for level in (0, 9):
                png = encode_for_test(w, h, rgba, filters, level)
                try:
                    W, H, got, _ = decode(png)
                    ok = (W, H, got) == (w, h, rgba)
                except PngError as e:
                    ok, got = False, str(e)
                if not ok:
                    failures += 1
                    print(f"FAIL decode {w}x{h} filters={filters} level={level}")
    # Corruptions must be rejected.
    good = encode_for_test(4, 4, bytes(range(64)), [4], 9)
    bad_cases = {
        "signature": b"\x00" + good[1:],
        "crc": good[:20] + bytes([good[20] ^ 1]) + good[21:],
        "truncated": good[:-1],
        "trailing": good + b"\x00",
    }
    for name, data in bad_cases.items():
        try:
            decode(data)
            failures += 1
            print(f"FAIL corruption '{name}' was accepted")
        except PngError:
            pass
    print("self-test: ok" if failures == 0 else f"self-test: {failures} failure(s)")
    return 0 if failures == 0 else 1


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    if len(argv) not in (1, 3) or (len(argv) == 3 and argv[1] not in ("--compare", "--compare-png")):
        print(__doc__.split("Output")[0].strip(), file=sys.stderr)
        return 2
    try:
        with open(argv[0], "rb") as f:
            data = f.read()
        width, height, rgba, info = decode(data)
    except (OSError, PngError) as e:
        print(f"error: {argv[0]}: {e}")
        return 1
    print(summary(width, height, rgba, info))
    if len(argv) == 3:
        try:
            with open(argv[2], "rb") as f:
                other = f.read()
            if argv[1] == "--compare-png":
                w2, h2, other, _ = decode(other)
                if (w2, h2) != (width, height):
                    print(f"mismatch: size {width}x{height} != {w2}x{h2}")
                    return 1
        except (OSError, PngError) as e:
            print(f"error: {argv[2]}: {e}")
            return 1
        if other != rgba:
            print(f"mismatch: {first_diff(rgba, other, width)}")
            return 1
        print("match")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
