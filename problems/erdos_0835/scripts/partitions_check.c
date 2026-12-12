/* Independent check of step 2 of ../cyclic_star_coloring.md, Section 3, written separately from
   starter_factorization.py and xc.c: the starter partitions of Z_17 that contain the patterned
   starter M* = {{x,-x}}.

   It lists the starters of Z_17 (perfect matchings of the nonzero elements with one pair of each
   difference), keeps those disjoint from M*, and counts the exact covers of the 112 pairs outside M*
   by them, with the kill-stamp search of completions.c (branch on the uncovered pair with the fewest
   live starters). For each partition it adds a 64-bit hash of its set of starters, so that the set of
   partitions can be compared with another program's (sum mod 2^64 of h(partition), with
   h(partition) = mix(sum of h(starter)) and h(starter) = mix(sum of 1 + 17a + b over its pairs a < b),
   mix being the splitmix64 finalizer).

   Usage: partitions_check k K   (only the root branches j with j % K == k; 0 1 for all)
   Output: "starters S disjoint D partitions C hash H nodes X".
   Build: cc -O3 -o partitions_check partitions_check.c */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#define P 17
#define MAXS 4000
#define NP 136

static int pair_id[P][P], npair;
static int st[MAXS][8][2], nst;          /* all starters */
static int opt[MAXS][8], nopt;           /* starters disjoint from M*, as item ids */
static uint64_t ohash[MAXS];
static int *iopt[NP], nio[NP], cnt[NP], cov[NP], killed[MAXS], chosen[64], nitem;
static long long nodes, nsol;
static uint64_t hsum;
static int kk, KK;

static uint64_t mix(uint64_t z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static int mate[P], used_d[P];
static void gen(void) {            /* perfect matchings of 1..16 with distinct differences */
    int x = 1;
    while (x < P && mate[x]) x++;
    if (x == P) {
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

static void kill(int o, int d) {
    for (int k = 0; k < 8; k++) {
        int i = opt[o][k];
        for (int j = 0; j < nio[i]; j++) {
            int q = iopt[i][j];
            if (killed[q]) continue;
            killed[q] = d;
            for (int m = 0; m < 8; m++) cnt[opt[q][m]]--;
        }
    }
}

static void revive(int o, int d) {
    for (int k = 7; k >= 0; k--) {
        int i = opt[o][k];
        for (int j = nio[i] - 1; j >= 0; j--) {
            int q = iopt[i][j];
            if (killed[q] != d) continue;
            killed[q] = 0;
            for (int m = 0; m < 8; m++) cnt[opt[q][m]]++;
        }
    }
}

static void search(int d) {
    nodes++;
    int best = -1, bc = 1 << 30;
    for (int i = 0; i < nitem; i++)
        if (!cov[i] && cnt[i] < bc) { bc = cnt[i]; best = i; if (!bc) break; }
    if (best < 0) {
        uint64_t h = 0;
        for (int k = 0; k < d; k++) h += ohash[chosen[k]];
        hsum += mix(h);
        nsol++;
        return;
    }
    if (!bc) return;
    int cand[MAXS], nc = 0;
    for (int j = 0; j < nio[best]; j++) if (!killed[iopt[best][j]]) cand[nc++] = iopt[best][j];
    for (int c = 0; c < nc; c++) {
        if (d == 0 && c % KK != kk) continue;
        int o = cand[c];
        chosen[d] = o;
        for (int k = 0; k < 8; k++) cov[opt[o][k]] = 1;
        kill(o, d + 1);
        search(d + 1);
        revive(o, d + 1);
        for (int k = 0; k < 8; k++) cov[opt[o][k]] = 0;
    }
}

int main(int argc, char **argv) {
    kk = argc > 2 ? atoi(argv[1]) : 0;
    KK = argc > 2 ? atoi(argv[2]) : 1;
    if (KK < 1 || kk < 0 || kk >= KK) { fprintf(stderr, "usage: partitions_check k K\n"); return 1; }
    gen();
    for (int a = 1; a < P; a++)
        for (int b = a + 1; b < P; b++)
            pair_id[a][b] = pair_id[b][a] = (a + b == P) ? -1 : npair++;
    for (int s = 0; s < nst; s++) {
        int ok = 1;
        for (int k = 0; k < 8; k++) if (st[s][k][0] + st[s][k][1] == P) ok = 0;
        if (!ok) continue;
        uint64_t h = 0;
        for (int k = 0; k < 8; k++) {
            opt[nopt][k] = pair_id[st[s][k][0]][st[s][k][1]];
            h += 1 + (uint64_t)(P * st[s][k][0] + st[s][k][1]);
        }
        ohash[nopt++] = mix(h);
    }
    nitem = npair;
    for (int o = 0; o < nopt; o++) for (int k = 0; k < 8; k++) nio[opt[o][k]]++;
    for (int i = 0; i < nitem; i++) { iopt[i] = malloc(nio[i] * sizeof(int)); cnt[i] = nio[i]; nio[i] = 0; }
    for (int o = 0; o < nopt; o++) for (int k = 0; k < 8; k++) { int i = opt[o][k]; iopt[i][nio[i]++] = o; }
    search(0);
    printf("starters %d disjoint %d partitions %lld hash %llu nodes %lld\n",
           nst, nopt, nsol, (unsigned long long)hsum, nodes);
    return 0;
}
