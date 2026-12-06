/* Is the target t in the row span of A over Z/p^a (p^a <= 256)?

   Input (stdin):  p a nrows ncols
                   one line per row: len col_1 val_1 ... col_len val_len
                   the target, in the same format
   Output: 'rank R' (number of pivots) and 'in' or 'out'.
   Method: Smith-type elimination, pivoting level by level on entries of least p-adic valuation;
   row operations keep the row span, column operations are applied to the target as well.
   Build: cc -O2 -o span_mod span_mod.c
   Used by symmetry_lattice.py, which also compares it with brute force on small matrices. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(void) {
    int p, a, nr, nc;
    if (scanf("%d %d %d %d", &p, &a, &nr, &nc) != 4) return 1;
    int q = 1; for (int i = 0; i < a; i++) q *= p;
    int val[256], inv[256], pw[9];
    pw[0] = 1; for (int i = 1; i <= a; i++) pw[i] = pw[i-1] * p;
    for (int x = 0; x < q; x++) { int v = 0, y = x; if (!x) v = a; else while (y % p == 0) { y /= p; v++; } val[x] = v; inv[x] = 0;
        if (x % p) for (int z = 1; z < q; z++) if (x * z % q == 1) { inv[x] = z; break; } }
    uint8_t *A = calloc((size_t)nr * nc, 1);
    for (int r = 0; r < nr; r++) { int len; if (scanf("%d", &len) != 1) return 1;
        for (int i = 0; i < len; i++) { int c, x; if (scanf("%d %d", &c, &x) != 2) return 1; uint8_t *e = &A[(size_t)r*nc + c]; *e = ((*e + x) % q + q) % q; } }
    int *t = calloc(nc, sizeof(int));
    { int len; if (scanf("%d", &len) != 1) return 1; for (int i = 0; i < len; i++) { int c, x; if (scanf("%d %d", &c, &x) != 2) return 1; t[c] = ((t[c] + x) % q + q) % q; } }
    char *rowused = calloc(nr, 1), *colused = calloc(nc, 1); int *colval = malloc(sizeof(int) * nc);
    int rank = 0;
    int *nzc = malloc(sizeof(int) * nc);
    for (int v = 0; v < a; v++) {
        for (int i = 0; i < nr; i++) {
            if (rowused[i]) continue;
            uint8_t *ri = &A[(size_t)i*nc];
            int j = -1;
            for (int c = 0; c < nc; c++) if (!colused[c] && ri[c] && val[ri[c]] == v) { j = c; break; }
            if (j < 0) continue;
            int u = inv[ri[j] / pw[v]];
            int nn = 0; for (int c = 0; c < nc; c++) if (!colused[c] && ri[c]) nzc[nn++] = c;
            for (int i2 = 0; i2 < nr; i2++) {
                if (i2 == i || rowused[i2]) continue;
                uint8_t *r2 = &A[(size_t)i2*nc];
                if (!r2[j]) continue;
                int cmul = (r2[j] / pw[v]) * u % q;
                for (int k = 0; k < nn; k++) { int c = nzc[k]; r2[c] = (uint8_t)((r2[c] + (q - cmul) * ri[c]) % q); }
            }
            /* column operations clear row i outside column j, acting on t */
            for (int k = 0; k < nn; k++) { int c = nzc[k]; if (c == j) continue;
                int m = (ri[c] / pw[v]) * u % q; t[c] = ((t[c] - m * t[j]) % q + q) % q; ri[c] = 0; }
            rowused[i] = 1; colused[j] = 1; colval[j] = v; rank++;
        }
    }
    int ok = 1;
    for (int c = 0; c < nc; c++) {
        if (colused[c]) { if (t[c] % pw[colval[c]]) ok = 0; }
        else if (t[c] % q) ok = 0;
    }
    printf("rank %d\n%s\n", rank, ok ? "in" : "out");
    return 0;
}
