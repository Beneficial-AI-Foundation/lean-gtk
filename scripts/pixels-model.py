"""An independent model of apps/DemoPixels.lean, so that x11-smoke.sh and win-smoke.sh can name the
animation step on the screen. `step(tick, scale)` gives the straight RGBA bytes of one frame, each
pixel drawn as a square of side `scale`. The waves repeat after 168 steps."""


def wave(k, p):
    return abs(k % (2 * p) - p)


def colour(x, y):
    dx, dy = wave(x + 98, 256), wave(y + 185, 256)
    if y + wave(x, 128) // 4 + wave(x + 40, 32) // 2 > 140:
        return 34, 29, 73
    if y + (wave(x + 64, 64) + wave(x + 16, 16) // 2) // 2 > 121:
        return 81, 49, 114
    if y + wave(x + 39, 128) // 3 + wave(x, 16) // 2 > 117:
        return 154, 77, 133
    if dx * dx + dy * dy < 29 * 29 and (y < 79 or y % 5):
        return 255, 236, 160
    if y < 50 and (x * 811 + y * 173 + x * y) % 887 == 0:
        return 255, 222, 209
    return min(253, 39 + y * 2), 31 + y, 108 + wave(y, 54)


rows = []
for y in range(240):
    row = [colour(x, min(y, 239 - y)) for x in range(256)]
    if y >= 120:
        row = [((3 * r + 21) // 4, (3 * g + 25) // 4, (3 * b + 109) // 4) for r, g, b in row]
    rows.append([bytes((*c, 255)) for c in row + row])


def step(tick, scale):
    out = []
    for y, row in enumerate(rows):
        shift = 0 if y < 120 else (wave(y * y + tick, 12) * (y - 108) // 80
                                   + wave(y * 19 + tick // 2, 7))
        out.append(b"".join(c * scale for c in row[shift:shift + 256]) * scale)
    return b"".join(out)
