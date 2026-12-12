/* A second, deliberately simple search for the covers of ../cyclic_star_coloring.md, Section 3,
   written separately from star_assemble.c to check it.

   Same input as star_assemble: "V K S", then for each of the S starters its number of blocks and
   the blocks (K vertex ids in [0, V)); then "Q P" and P partitions of Q starter ids. For each
   partition with index j % step == 0, it counts the ways to choose one block of each of its Q
   starters, pairwise disjoint. The starters are taken in a fixed order (fewest blocks first); after
   each choice, every later starter keeps only its blocks disjoint from the chosen ones, and the node
   is cut if one of them has none. There is no other pruning.

   Usage: cover_check step [offset]   Output: "sol j" for each partition j with a solution, then
   "checked N solutions C nodes X". Build: cc -O3 -o cover_check cover_check.c */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define WMAX 16
#define QMAX 32

static int V, K, S, Q, NP, W;
static int *nb;                 /* blocks per starter */
static uint64_t **bm;           /* bm[s][b*W .. b*W+W-1]: bitmask of block b of starter s */
static long long nodes, nsol_part;

static int disjoint(const uint64_t *a, const uint64_t *b) {
    for (int w = 0; w < W; w++) if (a[w] & b[w]) return 0;
    return 1;
}

/* cand[d][t]: list of live block ids of the t-th remaining starter at depth d */
static int *cand[QMAX + 1][QMAX];
static int ncand[QMAX + 1][QMAX];
static int ord[QMAX];

static void search(int d) {
    nodes++;
    if (d == Q) { nsol_part++; return; }
    int s = ord[d];
    for (int c = 0; c < ncand[d][d]; c++) {
        const uint64_t *b = bm[s] + (size_t)cand[d][d][c] * W;
        int ok = 1;
        for (int t = d + 1; t < Q && ok; t++) {
            int u = ord[t], n = 0;
            for (int e = 0; e < ncand[d][t]; e++) {
                int x = cand[d][t][e];
                if (disjoint(b, bm[u] + (size_t)x * W)) cand[d + 1][t][n++] = x;
            }
            ncand[d + 1][t] = n;
            if (!n) ok = 0;
        }
        if (ok) search(d + 1);
    }
}

int main(int argc, char **argv) {
    int step = argc > 1 ? atoi(argv[1]) : 1, off = argc > 2 ? atoi(argv[2]) : 0;
    if (step < 1 || off < 0 || off >= step) { fprintf(stderr, "usage: cover_check step [offset]\n"); return 1; }
    if (scanf("%d %d %d", &V, &K, &S) != 3 || V < 1 || K < 1 || S < 1) { fprintf(stderr, "bad header\n"); return 1; }
    W = (V + 63) / 64;
    if (W > WMAX) { fprintf(stderr, "V too large\n"); return 1; }
    nb = malloc(S * sizeof(int)); bm = malloc(S * sizeof(uint64_t *));
    int maxb = 0;
    for (int s = 0; s < S; s++) {
        if (scanf("%d", &nb[s]) != 1 || nb[s] < 0) { fprintf(stderr, "bad count\n"); return 1; }
        if (nb[s] > maxb) maxb = nb[s];
        bm[s] = calloc((size_t)nb[s] * W + 1, sizeof(uint64_t));
        for (int b = 0; b < nb[s]; b++)
            for (int k = 0; k < K; k++) {
                int v;
                if (scanf("%d", &v) != 1 || v < 0 || v >= V) { fprintf(stderr, "bad block\n"); return 1; }
                uint64_t *m = bm[s] + (size_t)b * W;
                if (m[v / 64] >> (v % 64) & 1) { fprintf(stderr, "repeated vertex\n"); return 1; }
                m[v / 64] |= 1ULL << (v % 64);
            }
    }
    if (scanf("%d %d", &Q, &NP) != 2 || Q < 1 || Q > QMAX || Q * K != V) { fprintf(stderr, "bad partition header\n"); return 1; }
    for (int d = 0; d <= Q; d++) for (int t = 0; t < Q; t++) cand[d][t] = malloc((maxb + 1) * sizeof(int));
    long long checked = 0, withsol = 0;
    for (int j = 0; j < NP; j++) {
        int part[QMAX];
        for (int t = 0; t < Q; t++)
            if (scanf("%d", &part[t]) != 1 || part[t] < 0 || part[t] >= S) { fprintf(stderr, "bad partition\n"); return 1; }
        if (j % step != off) continue;
        for (int t = 0; t < Q; t++) ord[t] = part[t];
        for (int a = 1; a < Q; a++)                 /* fewest blocks first */
            for (int b = a; b > 0 && nb[ord[b]] < nb[ord[b - 1]]; b--) { int x = ord[b]; ord[b] = ord[b - 1]; ord[b - 1] = x; }
        for (int t = 0; t < Q; t++) { ncand[0][t] = nb[ord[t]]; for (int e = 0; e < nb[ord[t]]; e++) cand[0][t][e] = e; }
        nsol_part = 0;
        int empty = 0;
        for (int t = 0; t < Q; t++) if (!nb[ord[t]]) empty = 1;
        if (!empty) search(0);
        checked++;
        if (nsol_part) { withsol++; printf("sol %d %lld\n", j, nsol_part); }
    }
    printf("checked %lld solutions %lld nodes %lld\n", checked, withsol, nodes);
    return 0;
}
