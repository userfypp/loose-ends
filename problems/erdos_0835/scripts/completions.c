/* Independent enumerator of the cyclic completions of a pair of disjoint starters (see
   ../cyclic_star_coloring.md, Section 3), written separately from xc.c to check its lists.

   A completion of (M, N) is a set of triples of Z_p with one triple in each translation orbit,
   covering every pair of Z_p outside M and N exactly once. This is an exact cover (items: those
   pairs and the orbits; options: the triples with no pair in M or N), solved here with arrays and
   kill stamps instead of dancing links: choosing an option at depth d stamps d on every live option
   that shares an item with it, and backtracking revives the options stamped d. It branches on the
   uncovered item with the fewest live options. Orbits are identified by the least translate.

   Input (stdin): p, then the (p-1)/2 pairs of M and the (p-1)/2 pairs of N, two numbers each.
   Output: one line per completion, its triples as a,b,c in increasing order separated by spaces;
   then a line "count C nodes X".
   Build: cc -O3 -o completions completions.c */
#include <stdio.h>
#include <stdlib.h>

#define MAXP 23
#define MAXT 1800
#define MAXI 300

static int p, ntri, nitem;
static int tri[MAXT][3], titem[MAXT][4];
static int *iopt[MAXI], nio[MAXI], cnt[MAXI], cov[MAXI], killed[MAXT], chosen[MAXI];
static long long nodes, nsol;

static int cmp_int(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

static void kill(int o, int d) {
    for (int k = 0; k < 4; k++) {
        int i = titem[o][k];
        for (int j = 0; j < nio[i]; j++) {
            int q = iopt[i][j];
            if (killed[q]) continue;
            killed[q] = d;
            for (int m = 0; m < 4; m++) cnt[titem[q][m]]--;
        }
    }
}

static void revive(int o, int d) {
    for (int k = 3; k >= 0; k--) {
        int i = titem[o][k];
        for (int j = nio[i] - 1; j >= 0; j--) {
            int q = iopt[i][j];
            if (killed[q] != d) continue;
            killed[q] = 0;
            for (int m = 0; m < 4; m++) cnt[titem[q][m]]++;
        }
    }
}

static void emit(int d) {
    int idx[MAXI];
    for (int k = 0; k < d; k++) idx[k] = chosen[k];
    qsort(idx, d, sizeof(int), cmp_int);   /* triples are generated in lexicographic order */
    for (int k = 0; k < d; k++)
        printf("%s%d,%d,%d", k ? " " : "", tri[idx[k]][0], tri[idx[k]][1], tri[idx[k]][2]);
    printf("\n");
}

static void search(int d) {
    nodes++;
    int best = -1, bc = 1 << 30;
    for (int i = 0; i < nitem; i++)
        if (!cov[i] && cnt[i] < bc) { bc = cnt[i]; best = i; if (!bc) break; }
    if (best < 0) { emit(d); nsol++; return; }
    if (!bc) return;
    int cand[MAXT], nc = 0;
    for (int j = 0; j < nio[best]; j++) if (!killed[iopt[best][j]]) cand[nc++] = iopt[best][j];
    for (int c = 0; c < nc; c++) {
        int o = cand[c];
        chosen[d] = o;
        for (int k = 0; k < 4; k++) cov[titem[o][k]] = 1;
        kill(o, d + 1);
        search(d + 1);
        revive(o, d + 1);
        for (int k = 0; k < 4; k++) cov[titem[o][k]] = 0;
    }
}

int main(void) {
    static int inU[MAXP][MAXP], pid[MAXP][MAXP], orb[MAXP * MAXP * MAXP];
    if (scanf("%d", &p) != 1 || p < 5 || p > MAXP || p % 2 == 0) { fprintf(stderr, "bad p\n"); return 1; }
    for (int k = 0; k < p - 1; k++) {   /* (p-1)/2 pairs of M, then (p-1)/2 of N */
        int a, b;
        if (scanf("%d %d", &a, &b) != 2 || a < 1 || b < 1 || a >= p || b >= p || a == b) {
            fprintf(stderr, "bad pair\n"); return 1;
        }
        if (inU[a][b]) { fprintf(stderr, "repeated pair\n"); return 1; }
        inU[a][b] = inU[b][a] = 1;
    }
    nitem = 0;
    for (int a = 0; a < p; a++)
        for (int b = a + 1; b < p; b++)
            if (!inU[a][b]) pid[a][b] = pid[b][a] = nitem++;
    int npair = nitem;
    for (int k = 0; k < p * p * p; k++) orb[k] = -1;
    for (int a = 0; a < p; a++)
        for (int b = a + 1; b < p; b++)
            for (int c = b + 1; c < p; c++) {
                int best = 1 << 30;
                for (int s = 0; s < p; s++) {
                    int x[3] = {(a - s + p) % p, (b - s + p) % p, (c - s + p) % p};
                    qsort(x, 3, sizeof(int), cmp_int);
                    int code = (x[0] * p + x[1]) * p + x[2];
                    if (code < best) best = code;
                }
                if (orb[best] < 0) orb[best] = nitem++;
                if (inU[a][b] || inU[a][c] || inU[b][c]) continue;
                tri[ntri][0] = a; tri[ntri][1] = b; tri[ntri][2] = c;
                titem[ntri][0] = pid[a][b]; titem[ntri][1] = pid[a][c]; titem[ntri][2] = pid[b][c];
                titem[ntri][3] = orb[best];
                ntri++;
            }
    if (nitem - npair != (p - 1) * (p - 2) / 6 || 3 * (nitem - npair) != npair) {
        fprintf(stderr, "unexpected counts: %d pairs, %d orbits\n", npair, nitem - npair); return 1;
    }
    for (int o = 0; o < ntri; o++) for (int k = 0; k < 4; k++) nio[titem[o][k]]++;
    for (int i = 0; i < nitem; i++) { iopt[i] = malloc(nio[i] * sizeof(int)); cnt[i] = nio[i]; nio[i] = 0; }
    for (int o = 0; o < ntri; o++) for (int k = 0; k < 4; k++) { int i = titem[o][k]; iopt[i][nio[i]++] = o; }
    search(0);
    printf("count %lld nodes %lld\n", nsol, nodes);
    return 0;
}
