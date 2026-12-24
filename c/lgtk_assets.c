/* Plan.md §3.4, §10. Move immutable linked bytes into a Lean-owned ByteArray.
   Parsing and font selection are entirely on the Lean side. The compiler builtin needs no
   <string.h>, which Lean's own clang does not have on Windows. */
#include <lean/lean.h>

struct lgtk_asset {
    const unsigned char *bytes;
    size_t size;
};

#include "lgtk_assets.inc"

LEAN_EXPORT lean_obj_res lgtk_font_bytes(uint8_t index) {
    if (index >= sizeof(fonts) / sizeof(fonts[0]))
        return lean_alloc_sarray(1, 0, 0);
    const struct lgtk_asset *font = &fonts[index];
    lean_obj_res result = lean_alloc_sarray(1, font->size, font->size);
    __builtin_memcpy(lean_sarray_cptr(result), font->bytes, font->size);
    return result;
}
