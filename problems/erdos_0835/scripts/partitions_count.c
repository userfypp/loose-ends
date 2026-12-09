/* Starter partitions of Z_p by least class (Section 5 of ../cyclic_star_coloring.md).

   The classes of starters under the multipliers are ordered: the patterned starter M* = {{x,-x}}
   first, then the classes with a pair {x,-x} by decreasing number of such pairs (ties by least
   member), then the others. Every partition contains a starter with a pair {x,-x} (the one covering
   {1,-1}), so its least class has such a pair. For the class of order i, with least member M_i, the
   program lists the partitions through M_i that use only starters of classes of order >= i: up to
   the multipliers, these are the partitions whose least class is i. A partition avoiding M* has
   trivial stabilizer (a nontrivial multiplier group contains -1, and -1 fixes only M*), and if it
   has k starters of class i, exactly k of its p-1 images go through M_i.

   Usage:
     partitions_count i k K [usedfile]   count, by k, the partitions of class i in the root branches
                                         j with j % K == k; usedfile gets the starters they use
     partitions_count dump i k K         print those partitions, one per line (starter indices)
     partitions_count table              print the starters "index a-b ..." and "class i rep r sym s"
   Output of the first form: "class i rep R sym S classes C allowed A count N bykK:M ... nodes X".
   Build: cc -O3 -o partitions_count partitions_count.c   (-DP=13 for p = 13) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#ifndef P
#define P 17
#endif
#define H ((P - 1) / 2)
#define MAXS 30000
#define MAXI (H * (P - 2))

static int st[MAXS][H][2], nst;
static uint64_t key[MAXS];
static int img[MAXS][P], cls[MAXS], nsym[MAXS], order_of_class[MAXS], reps[MAXS], nrep;
static int opt[MAXS][H], optsid[MAXS], nopt;
static int *iopt[MAXI], nio[MAXI], cnt[MAXI], cov[MAXI], killed[MAXS], chosen[64], nitem;
static int pair_id[P][P], used[MAXS], dump;
static long long nodes, bykk[P];
static int ci, kk, KK;

static int mate[P], used_d[P];
static void gen(void) {            /* perfect matchings of 1..p-1 with one pair of each difference */
    int x = 1;
    while (x < P && mate[x]) x++;
    if (x == P) {
        if (nst >= MAXS) { fprintf(stderr, "too many starters\n"); exit(1); }
        int k = 0;
        for (int a = 1; a < P; a++) if (mate[a] > a) { st[nst][k][0] = a; st[nst][k][1] = mate[a]; k++; }
        nst++;
        return;
    }
    for (int y = x + 1; y < P; y++) {
        if (mate[y]) continue;
        int d = y - x; if (d > P / 2) d = P - d;
        if (used_d[d]) continue;
        used_d[d] = 1; mate[x] = y; mate[y] = x;
        gen();
        used_d[d] = 0; mate[x] = mate[y] = 0;
    }
}

static uint64_t keyof(int pr[H][2]) {    /* for each difference d, the u with {u, u+d} in the starter */
    uint64_t k = 0;
    for (int j = 0; j < H; j++) {
        int a = pr[j][0], b = pr[j][1], d = (b - a + P) % P, u = a;
        if (d > P / 2) { d = P - d; u = b; }
        k |= (uint64_t)u << (5 * (d - 1));
    }
    return k;
}

static int find(uint64_t k) {
    int lo = 0, hi = nst - 1;
    while (lo <= hi) { int m = (lo + hi) / 2; if (key[m] == k) return m; if (key[m] < k) lo = m + 1; else hi = m - 1; }
    return -1;
}

static int cmpkey(const void *a, const void *b) {
    uint64_t x = keyof((int (*)[2])a), y = keyof((int (*)[2])b);
    return x < y ? -1 : x > y;
}

static void kill(int o, int d) {
    for (int k = 0; k < H; k++) {
        int i = opt[o][k];
        for (int j = 0; j < nio[i]; j++) {
            int q = iopt[i][j];
            if (killed[q]) continue;
            killed[q] = d;
            for (int m = 0; m < H; m++) cnt[opt[q][m]]--;
        }
    }
}

static void revive(int o, int d) {
    for (int k = H - 1; k >= 0; k--) {
        int i = opt[o][k];
        for (int j = nio[i] - 1; j >= 0; j--) {
            int q = iopt[i][j];
            if (killed[q] != d) continue;
            killed[q] = 0;
            for (int m = 0; m < H; m++) cnt[opt[q][m]]++;
        }
    }
}

static void search(int d) {
    nodes++;
    int best = -1, bc = 1 << 30;
    for (int i = 0; i < nitem; i++)
        if (!cov[i] && cnt[i] < bc) { bc = cnt[i]; best = i; if (!bc) break; }
    if (best < 0) {
        int k = 1;
        for (int j = 0; j < d; j++) { int s = optsid[chosen[j]]; used[s] = 1; if (cls[s] == cls[ci]) k++; }
        bykk[k]++;
        if (dump) {
            for (int j = 0; j < d; j++) printf("%s%d", j ? " " : "", optsid[chosen[j]]);
            printf("\n");
        }
        return;
    }
    if (!bc) return;
    int *cand = malloc(nio[best] * sizeof(int)), nc = 0;
    for (int j = 0; j < nio[best]; j++) if (!killed[iopt[best][j]]) cand[nc++] = iopt[best][j];
    for (int c = 0; c < nc; c++) {
        if (d == 0 && c % KK != kk) continue;
        int o = cand[c];
        chosen[d] = o;
        for (int k = 0; k < H; k++) cov[opt[o][k]] = 1;
        kill(o, d + 1);
        search(d + 1);
        revive(o, d + 1);
        for (int k = 0; k < H; k++) cov[opt[o][k]] = 0;
    }
    free(cand);
}

static void setup(void) {
    gen();
    qsort(st, nst, sizeof st[0], cmpkey);
    for (int s = 0; s < nst; s++) key[s] = keyof(st[s]);
    for (int s = 1; s < nst; s++) if (key[s] == key[s - 1]) { fprintf(stderr, "duplicate key\n"); exit(1); }
    for (int s = 0; s < nst; s++) {
        nsym[s] = 0;
        for (int j = 0; j < H; j++) if (st[s][j][0] + st[s][j][1] == P) nsym[s]++;
        for (int c = 1; c < P; c++) {
            int pr[H][2];
            for (int j = 0; j < H; j++) {
                int a = st[s][j][0] * c % P, b = st[s][j][1] * c % P;
                pr[j][0] = a < b ? a : b; pr[j][1] = a < b ? b : a;
            }
            img[s][c] = find(keyof(pr));
            if (img[s][c] < 0) { fprintf(stderr, "image not a starter\n"); exit(1); }
        }
        cls[s] = s;
        for (int c = 1; c < P; c++) if (img[s][c] < cls[s]) cls[s] = img[s][c];
    }
    for (int s = 0; s < nst; s++) if (cls[s] == s) reps[nrep++] = s;
    for (int a = 0; a < nrep; a++)        /* order: M* first, then by decreasing nsym, then by rep */
        for (int b = a; b > 0; b--) {
            int x = reps[b - 1], y = reps[b];
            int kx = nsym[x] == H ? 100 : nsym[x], ky = nsym[y] == H ? 100 : nsym[y];
            if (kx < ky || (kx == ky && x > y)) { reps[b - 1] = y; reps[b] = x; } else break;
        }
    for (int a = 0; a < nrep; a++) order_of_class[reps[a]] = a;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "table")) {
        setup();
        for (int s = 0; s < nst; s++) {
            printf("%d", s);
            for (int j = 0; j < H; j++) printf(" %d-%d", st[s][j][0], st[s][j][1]);
            printf("\n");
        }
        for (int a = 0; a < nrep; a++) printf("class %d rep %d sym %d\n", a, reps[a], nsym[reps[a]]);
        return 0;
    }
    int base = 1;
    if (argc > 1 && !strcmp(argv[1], "dump")) { dump = 1; base = 2; }
    if (argc < base + 3) { fprintf(stderr, "usage: partitions_count [dump] i k K [usedfile] | table\n"); return 1; }
    int want = atoi(argv[base]); kk = atoi(argv[base + 1]); KK = atoi(argv[base + 2]);
    if (KK < 1 || kk < 0 || kk >= KK) { fprintf(stderr, "bad k K\n"); return 1; }
    setup();
    if (want < 0 || want >= nrep) { fprintf(stderr, "%d classes\n", nrep); return 1; }
    ci = reps[want];
    int inM[P][P]; memset(inM, 0, sizeof inM);
    for (int j = 0; j < H; j++) inM[st[ci][j][0]][st[ci][j][1]] = 1;
    for (int a = 1; a < P; a++)
        for (int b = a + 1; b < P; b++) pair_id[a][b] = pair_id[b][a] = inM[a][b] ? -1 : nitem++;
    for (int s = 0; s < nst; s++) {
        if (order_of_class[cls[s]] < want || s == ci) continue;
        int ok = 1;
        for (int j = 0; j < H; j++) if (inM[st[s][j][0]][st[s][j][1]]) ok = 0;
        if (!ok) continue;
        for (int j = 0; j < H; j++) opt[nopt][j] = pair_id[st[s][j][0]][st[s][j][1]];
        optsid[nopt++] = s;
    }
    for (int o = 0; o < nopt; o++) for (int k = 0; k < H; k++) nio[opt[o][k]]++;
    for (int i = 0; i < nitem; i++) { iopt[i] = malloc((nio[i] + 1) * sizeof(int)); cnt[i] = nio[i]; nio[i] = 0; }
    for (int o = 0; o < nopt; o++) for (int k = 0; k < H; k++) { int i = opt[o][k]; iopt[i][nio[i]++] = o; }
    search(0);
    if (dump) return 0;
    long long tot = 0;
    for (int k = 0; k < P; k++) tot += bykk[k];
    printf("class %d rep %d sym %d classes %d allowed %d count %lld", want, ci, nsym[ci], nrep, nopt, tot);
    for (int k = 1; k < P; k++) if (bykk[k]) printf(" byk%d:%lld", k, bykk[k]);
    printf(" nodes %lld\n", nodes);
    if (argc > base + 3) {
        FILE *f = fopen(argv[base + 3], "w");
        if (!f) { fprintf(stderr, "cannot write %s\n", argv[base + 3]); return 1; }
        for (int s = 0; s < nst; s++) if (used[s]) fprintf(f, "%d\n", s);
        fclose(f);
    }
    return 0;
}
