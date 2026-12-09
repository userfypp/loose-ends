/* Last step of Section 3 of ../cyclic_star_coloring.md: for every starter partition through M*, look
 * for one completion of each of its 14 starters, pairwise disjoint (that is, a 14-coloring of G(M*)).
 *
 * Input on stdin, whitespace-separated integers:
 *   V K S              vertices (the triples of V(M*)), vertices per block, number of starters
 *   for each starter:  n, then n blocks of K distinct vertex ids in [0, V)   (its completions)
 *   Q P                starters per partition, number of partitions; Q*K at most V
 *   P lines of Q distinct starter ids
 * Arguments: part nparts (default 0 1): only the partitions whose index is part mod nparts.
 *
 * For a partition it looks for blocks b_1..b_Q, b_j in the list of its j-th starter, pairwise disjoint;
 * they then cover all V vertices. It branches on the starter with the fewest blocks disjoint from those
 * already chosen, and cuts a node as soon as some remaining starter has no such block or some uncovered
 * vertex lies in none of them.
 * If Q*K < V, the partitions list only some of the starters (Section 5: the restricted test). It then
 * looks only for pairwise disjoint blocks, without the last rule; no solution means no cover either.
 * Output: "sol <partition> <index of the chosen block in each starter's list>" for each solution, then
 * "partitions <n> count <solutions> nodes <blocks placed> maxdepth <d>" and "depth <h_0> ... <h_Q>",
 * where h_d is the number of partitions whose deepest node has d blocks placed.
 * Build: cc -O3 -o star_assemble star_assemble.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define QMAX 32
#define WMAX 16

static int V, K, S, Q, NW, relaxed;
static long *first;                 /* blocks of starter s: first[s] .. first[s+1]-1 */
static uint64_t *mask;              /* NW words per block */
static uint64_t full[WMAX];
static long long nodes, count;
static int deepest, cur, *st;       /* current partition: its index and its starters */
static int *buf[QMAX + 1];          /* candidate blocks per level, list after list */
static int off[QMAX + 1][QMAX], cnt[QMAX + 1][QMAX], tag[QMAX + 1][QMAX];
static uint64_t used[QMAX + 1][WMAX];
static long pick[QMAX];

static char *in;
static size_t pos, len;

static long next_int(void)
{
    while (pos < len && (in[pos] < '0' || in[pos] > '9'))
        pos++;
    if (pos >= len) {
        fprintf(stderr, "unexpected end of input\n");
        exit(1);
    }
    long v = 0;
    while (pos < len && in[pos] >= '0' && in[pos] <= '9')
        v = 10 * v + (in[pos++] - '0');
    return v;
}

static void search(int d)
{
    int r = Q - d;
    if (r == 0) {
        for (int w = 0; w < NW && !relaxed; w++)
            if (used[d][w] != full[w]) {
                fprintf(stderr, "internal error: not a cover\n");
                exit(1);
            }
        count++;
        printf("sol %d", cur);
        for (int j = 0; j < Q; j++)
            printf(" %ld", pick[j] - first[st[j]]);
        printf("\n");
        return;
    }
    int best = 0;
    for (int j = 1; j < r; j++)
        if (cnt[d][j] < cnt[d][best])
            best = j;
    const int *L = buf[d] + off[d][best];
    for (int a = 0; a < cnt[d][best]; a++) {
        const uint64_t *mb = mask + (size_t)L[a] * NW;
        uint64_t uni[WMAX];
        nodes++;
        if (d + 1 > deepest)
            deepest = d + 1;
        pick[tag[d][best]] = L[a];
        for (int w = 0; w < NW; w++)
            uni[w] = used[d + 1][w] = used[d][w] | mb[w];
        int p = 0, k = 0, ok = 1;
        for (int j = 0; j < r && ok; j++) {
            if (j == best)
                continue;
            const int *Lj = buf[d] + off[d][j];
            int n = 0;
            off[d + 1][k] = p;
            tag[d + 1][k] = tag[d][j];
            for (int c = 0; c < cnt[d][j]; c++) {
                const uint64_t *mc = mask + (size_t)Lj[c] * NW;
                int w = 0;
                while (w < NW && !(mc[w] & mb[w]))
                    w++;
                if (w == NW) {
                    buf[d + 1][p + n++] = Lj[c];
                    for (w = 0; w < NW; w++)
                        uni[w] |= mc[w];
                }
            }
            ok = n > 0;
            cnt[d + 1][k++] = n;
            p += n;
        }
        for (int w = 0; w < NW && ok && !relaxed; w++)
            ok = uni[w] == full[w];
        if (ok)
            search(d + 1);
    }
}

int main(int argc, char **argv)
{
    int part = argc > 2 ? atoi(argv[1]) : 0, nparts = argc > 2 ? atoi(argv[2]) : 1;
    size_t cap = 1 << 20;
    in = malloc(cap);
    for (size_t r; (r = fread(in + len, 1, cap - len, stdin)) > 0;)
        if ((len += r) == cap)
            in = realloc(in, cap *= 2);
    V = next_int(), K = next_int(), S = next_int();
    NW = (V + 63) / 64;
    if (NW > WMAX || K <= 0 || S <= 0) {
        fprintf(stderr, "bad header\n");
        return 1;
    }
    first = malloc((S + 1) * sizeof *first);
    size_t mcap = 1024, total = 0;
    int maxn = 0;
    mask = malloc(mcap * NW * sizeof *mask);
    for (int s = 0; s < S; s++) {
        int n = next_int();
        first[s] = total;
        if (n > maxn)
            maxn = n;
        for (int i = 0; i < n; i++, total++) {
            if (total == mcap)
                mask = realloc(mask, (mcap *= 2) * NW * sizeof *mask);
            uint64_t *m = mask + total * NW;
            memset(m, 0, NW * sizeof *m);
            for (int k = 0; k < K; k++) {
                long v = next_int();
                if (v >= V || (m[v / 64] >> (v % 64) & 1)) {
                    fprintf(stderr, "bad block %d.%d\n", s, i);
                    return 1;
                }
                m[v / 64] |= 1ULL << (v % 64);
            }
        }
    }
    first[S] = total;
    for (int v = 0; v < V; v++)
        full[v / 64] |= 1ULL << (v % 64);
    Q = next_int();
    int P = next_int();
    if (Q < 1 || Q > QMAX || Q * K > V) {
        fprintf(stderr, "need Q*K <= V and 1 <= Q <= %d\n", QMAX);
        return 1;
    }
    relaxed = Q * K < V;
    for (int d = 0; d <= Q; d++)
        buf[d] = malloc((size_t)Q * (maxn + 1) * sizeof(int));
    st = malloc(Q * sizeof *st);
    long long hist[QMAX + 1] = {0}, done = 0;
    int maxdepth = 0;
    for (cur = 0; cur < P; cur++) {
        for (int j = 0; j < Q; j++) {
            st[j] = next_int();
            if (st[j] >= S) {
                fprintf(stderr, "bad starter in partition %d\n", cur);
                return 1;
            }
            for (int i = 0; i < j; i++)
                if (st[i] == st[j]) {
                    fprintf(stderr, "repeated starter in partition %d\n", cur);
                    return 1;
                }
        }
        if (cur % nparts != part)
            continue;
        int p = 0;
        for (int j = 0; j < Q; j++) {
            off[0][j] = p;
            tag[0][j] = j;
            cnt[0][j] = first[st[j] + 1] - first[st[j]];
            for (long b = first[st[j]]; b < first[st[j] + 1]; b++)
                buf[0][p++] = b;
        }
        memset(used[0], 0, sizeof used[0]);
        deepest = 0;
        search(0);
        hist[deepest]++;
        if (deepest > maxdepth)
            maxdepth = deepest;
        done++;
    }
    printf("partitions %lld count %lld nodes %lld maxdepth %d\ndepth", done, count, nodes, maxdepth);
    for (int d = 0; d <= Q; d++)
        printf(" %lld", hist[d]);
    printf("\n");
    return 0;
}
