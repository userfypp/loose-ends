/* Exact cover with primary and secondary items (Knuth's Algorithm X, dancing links).

   Input (stdin):  nprim nsec nopt
                   then one line per option: len item_1 ... item_len
   Items 0..nprim-1 must be covered exactly once, items nprim..nprim+nsec-1 at most once.
   Branching picks a primary item with the fewest remaining options.

   Usage: ./xc [max] [dump]
     max   stop after this many solutions (0 = enumerate all, the default)
     dump  print each solution as the list of its option indices (0-based)
   Output: the solutions (with dump), then 'count N'; 'nodes M' goes to stderr.

   Usage: ./xc estimate N SEED
     Knuth's estimator: N random root-to-leaf probes of the same search tree (same branching
     item, uniformly random option). Prints the mean estimates of the number of nodes and of
     solutions, and the standard error of the latter. Unbiased, but heavy-tailed.

   Build: cc -O2 -o xc xc.c
   Checks (run by d17_lsqs20.py controls): n-queens counts 1,0,0,2,10,4,40,92,352,724
   (secondary items for diagonals), perfect matchings of K_2m, and the 30 STS(7) and 840 STS(9)
   on fixed points. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int *L, *R, *U, *D, *C, *S, *ROW;
static long long count = 0, maxsol = 0, nodes = 0;
static int dump = 0, *sol, lev = 0;

static void cover(int c) {
    L[R[c]] = L[c]; R[L[c]] = R[c];
    for (int i = D[c]; i != c; i = D[i])
        for (int j = R[i]; j != i; j = R[j]) { U[D[j]] = U[j]; D[U[j]] = D[j]; S[C[j]]--; }
}

static void uncover(int c) {
    for (int i = U[c]; i != c; i = U[i])
        for (int j = L[i]; j != i; j = L[j]) { S[C[j]]++; U[D[j]] = j; D[U[j]] = j; }
    L[R[c]] = c; R[L[c]] = c;
}

static int search(void) {
    nodes++;
    if (R[0] == 0) {
        count++;
        if (dump) { for (int i = 0; i < lev; i++) printf("%d ", ROW[sol[i]]); printf("\n"); }
        return maxsol && count >= maxsol;
    }
    int c = R[0], best = 1 << 30;
    for (int j = R[0]; j != 0; j = R[j]) if (S[j] < best) { best = S[j]; c = j; }
    if (best == 0) return 0;
    cover(c);
    for (int r = D[c]; r != c; r = D[r]) {
        sol[lev++] = r;
        for (int j = R[r]; j != r; j = R[j]) cover(C[j]);
        if (search()) return 1;
        for (int j = L[r]; j != r; j = L[j]) uncover(C[j]);
        lev--;
    }
    uncover(c);
    return 0;
}

static double pr, nest, sest;
static double root(double x) { double y = x > 1 ? x : 1; for (int i = 0; i < 200; i++) y = (y + x / y) / 2; return x > 0 ? y : 0; }
static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static void probe(void) {
    nest += pr;
    if (R[0] == 0) { sest += pr; return; }
    int c = R[0], best = 1 << 30;
    for (int j = R[0]; j != 0; j = R[j]) if (S[j] < best) { best = S[j]; c = j; }
    if (best == 0) return;
    int k = rnd() % best, r = D[c];
    while (k--) r = D[r];
    pr *= best;
    cover(c);
    for (int j = R[r]; j != r; j = R[j]) cover(C[j]);
    probe();
    for (int j = L[r]; j != r; j = L[j]) uncover(C[j]);
    uncover(c);
}

int main(int argc, char **argv) {
    int nprim, nsec, nopt;
    int est = argc > 3 && !strcmp(argv[1], "estimate");
    if (argc > 1 && !est) maxsol = atoll(argv[1]);
    if (argc > 2 && !strcmp(argv[2], "dump")) dump = 1;
    if (scanf("%d %d %d", &nprim, &nsec, &nopt) != 3) return 1;
    int ni = nprim + nsec;
    long cap = ni + 1, used = ni + 1;
    L = malloc(cap * sizeof *L); R = malloc(cap * sizeof *R); U = malloc(cap * sizeof *U);
    D = malloc(cap * sizeof *D); C = malloc(cap * sizeof *C); S = calloc(cap, sizeof *S);
    ROW = malloc(cap * sizeof *ROW); sol = malloc((nopt + 1) * sizeof *sol);
    L[0] = nprim; R[0] = nprim ? 1 : 0;
    for (int i = 1; i <= ni; i++) {
        U[i] = D[i] = C[i] = i; S[i] = 0;
        if (i <= nprim) { L[i] = i - 1; R[i] = i == nprim ? 0 : i + 1; }
        else L[i] = R[i] = i;                      /* secondary: not in the header ring */
    }
    for (int o = 0; o < nopt; o++) {
        int len, first = -1;
        if (scanf("%d", &len) != 1) return 1;
        if (used + len > cap) {
            cap = 2 * (used + len);
            L = realloc(L, cap * sizeof *L); R = realloc(R, cap * sizeof *R);
            U = realloc(U, cap * sizeof *U); D = realloc(D, cap * sizeof *D);
            C = realloc(C, cap * sizeof *C); S = realloc(S, cap * sizeof *S);
            ROW = realloc(ROW, cap * sizeof *ROW);
        }
        for (int t = 0; t < len; t++) {
            int it, c, x = used++;
            if (scanf("%d", &it) != 1 || it < 0 || it >= ni) return 1;
            c = it + 1; C[x] = c; ROW[x] = o;
            U[x] = U[c]; D[x] = c; D[U[c]] = x; U[c] = x; S[c]++;
            if (first < 0) { first = x; L[x] = R[x] = x; }
            else { L[x] = L[first]; R[x] = first; R[L[first]] = x; L[first] = x; }
        }
    }
    if (est) {
        long np = atol(argv[2]);
        double sn = 0, ss = 0, ss2 = 0;
        rs ^= (unsigned long long)atoll(argv[3]) * 2654435761ULL;
        for (long i = 0; i < np; i++) {
            pr = 1; nest = sest = 0; probe();
            sn += nest; ss += sest; ss2 += sest * sest;
        }
        printf("probes %ld nodes_est %.4g sols_est %.4g sols_se %.3g\n", np, sn / np, ss / np,
               root((ss2 / np - (ss / np) * (ss / np)) / np));
        return 0;
    }
    search();
    printf("count %lld\n", count);
    fprintf(stderr, "nodes %lld\n", nodes);
    return 0;
}
