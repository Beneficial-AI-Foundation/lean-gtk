/* Plan.md §7 phase 2 and §9. Only consumes fixed-size local test records generated
 * by lgtk-snap. Cairo constructs its own paths, flattens them and rasterises to A8. */
#include <cairo.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { SIDE = 32, COUNT = 1000, PIXELS = SIDE * SIDE };
static double coordinate(unsigned char x) { return x * (5.0 / 32.0) - 4.0; }

static void paint(cairo_t *cr, int i, const unsigned char points[24]) {
    double x[12], y[12];
    for (int j = 0; j < 12; ++j) {
        x[j] = coordinate(points[2*j]);
        y[j] = coordinate(points[2*j+1]);
    }
    cairo_set_operator(cr, CAIRO_OPERATOR_CLEAR);
    cairo_paint(cr);
    cairo_set_operator(cr, CAIRO_OPERATOR_OVER);
    cairo_set_source_rgba(cr, 0, 0, 0, 1);
    cairo_set_fill_rule(cr, i % 2 ? CAIRO_FILL_RULE_EVEN_ODD : CAIRO_FILL_RULE_WINDING);
    int split = (i / 2) % 2;
    for (int j = 0; j < 12; j += 6) {
        if (!j || split) cairo_move_to(cr, x[j], y[j]);
        else cairo_line_to(cr, x[j], y[j]);
        if ((i / 4) % 2)
            cairo_curve_to(cr, x[j+1], y[j+1], x[j+2], y[j+2], x[j+3], y[j+3]);
        else
            for (int k = j+1; k <= j+3; ++k) cairo_line_to(cr, x[k], y[k]);
        cairo_line_to(cr, x[j+4], y[j+4]);
        cairo_line_to(cr, x[j+5], y[j+5]);
        if (split || j) cairo_close_path(cr);
    }
    cairo_fill(cr);
}

int main(void) {
    cairo_surface_t *surface = cairo_image_surface_create(CAIRO_FORMAT_A8, SIDE, SIDE);
    cairo_t *cr = cairo_create(surface);
    int result = EXIT_FAILURE;
    uint64_t sum = 0, worst = 0;
    int worst_i = 0;
    for (int i = 0; i < COUNT; ++i) {
        unsigned char points[24], mask[PIXELS];
        if (fread(points, 1, sizeof points, stdin) != sizeof points ||
            fread(mask, 1, sizeof mask, stdin) != sizeof mask) {
            fprintf(stderr, "cairo-diff: missing data for path %d\n", i);
            goto cleanup;
        }
        paint(cr, i, points);
        cairo_surface_flush(surface);
        if (cairo_status(cr) || cairo_surface_status(surface)) {
            fprintf(stderr, "cairo-diff: %s, surface %s\n",
                    cairo_status_to_string(cairo_status(cr)),
                    cairo_status_to_string(cairo_surface_status(surface)));
            goto cleanup;
        }
        unsigned char *data = cairo_image_surface_get_data(surface);
        int stride = cairo_image_surface_get_stride(surface);
        uint64_t err = 0;
        for (int y = 0; y < SIDE; ++y)
            for (int x = 0; x < SIDE; ++x)
                err += abs(data[y*stride+x] - mask[y*SIDE+x]);
        if (err > worst) { worst = err; worst_i = i; }
        sum += err;
    }
    if (fgetc(stdin) != EOF || ferror(stdin)) {
        fprintf(stderr, "cairo-diff: trailing data or read error\n");
        goto cleanup;
    }
    printf("Cairo %s: %d paths, %d pixels, mean absolute error %.6f/255 "
           "(limit 2/255), worst path #%d %.6f/255\n",
           cairo_version_string(), COUNT, COUNT * PIXELS, (double)sum / (COUNT * PIXELS),
           worst_i, (double)worst / PIXELS);
    if (sum <= 2 * COUNT * PIXELS) result = EXIT_SUCCESS;
cleanup:
    cairo_destroy(cr);
    cairo_surface_destroy(surface);
    return result;
}
