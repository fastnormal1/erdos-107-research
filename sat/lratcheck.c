/* Minimal streaming LRAT checker (text format, RUP hints only, as produced by CaDiCaL --lrat --binary=false).
   usage: lratcheck formula.cnf proof.lrat
   Every added lemma must be derivable by unit propagation over exactly its listed hints (in order),
   the last hint giving a conflict.  Prints "s VERIFIED UNSAT" iff the empty clause is derived.            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static FILE *in; static char buf[1 << 22]; static size_t bl = 0, bp = 0;
static int gc(void) { if (bp == bl) { bl = fread(buf, 1, sizeof buf, in); bp = 0; if (!bl) return EOF; } return buf[bp++]; }
static int rd(int64_t *x) {              /* next integer; skips comments 'c ...' and the 'p cnf' line; 'd' -> returns 2 */
    int c, neg = 0; int64_t v = 0;
    for (;;) {
        c = gc(); if (c == EOF) return 0;
        if (c == 'c' || c == 'p') { while (c != '\n' && c != EOF) c = gc(); continue; }
        if (c == 'd') return 2;
        if (c == '-' || (c >= '0' && c <= '9')) break;
    }
    if (c == '-') { neg = 1; c = gc(); }
    while (c >= '0' && c <= '9') { v = v * 10 + (c - '0'); c = gc(); }
    *x = neg ? -v : v; return 1;
}
static int **db; static int64_t cap = 0;
static void put(int64_t id, int *cl) {
    if (id >= cap) { int64_t nc = cap ? cap : 1 << 20; while (nc <= id) nc *= 2;
        db = realloc(db, nc * sizeof *db); memset(db + cap, 0, (nc - cap) * sizeof *db); cap = nc; }
    if (db[id]) free(db[id]); db[id] = cl;
}
static int *val; static int nvars = 0;   /* val[v] = stamp*2 + sign */
static int stamp = 1;
static inline int lv(int l) { int v = l < 0 ? -l : l; int s = val[v]; if (s >> 1 != stamp) return 0; return ((s & 1) == (l > 0)) ? 1 : -1; }
static inline void set(int l) { int v = l < 0 ? -l : l; val[v] = stamp * 2 + (l > 0); }
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: lratcheck f.cnf p.lrat\n"); return 2; }
    int64_t x; int r;
    in = fopen(argv[1], "rb"); if (!in) { perror(argv[1]); return 2; }
    /* read header for nvars */
    { char line[256]; if (!fgets(line, sizeof line, in)) return 2;
      while (line[0] == 'c') if (!fgets(line, sizeof line, in)) return 2;
      long long nv, nc; if (sscanf(line, "p cnf %lld %lld", &nv, &nc) != 2) { fprintf(stderr, "bad header\n"); return 2; }
      nvars = (int)nv; }
    val = calloc(nvars + 2, sizeof *val);
    int tmp[1 << 16]; int n = 0; int64_t id = 1;
    while ((r = rd(&x))) {
        if (x == 0) { int *cl = malloc((n + 1) * sizeof *cl); cl[0] = n; memcpy(cl + 1, tmp, n * sizeof *cl); put(id++, cl); n = 0; }
        else tmp[n++] = (int)x;
    }
    fclose(in); fprintf(stderr, "cnf: %lld clauses\n", (long long)(id - 1));
    in = fopen(argv[2], "rb"); bl = bp = 0; if (!in) { perror(argv[2]); return 2; }
    int64_t nlem = 0, ndel = 0; int empty = 0;
    static int lem[1 << 20];
    for (;;) {
        int64_t cid; r = rd(&cid); if (!r) break;
        r = rd(&x); if (!r) break;
        if (r == 2) { while (rd(&x) == 1 && x) { if (x < cap && db[x]) { free(db[x]); db[x] = 0; } ndel++; } continue; }
        int k = 0;
        while (x) { lem[k++] = (int)x; if (!rd(&x)) { fprintf(stderr, "eof\n"); return 1; } }
        stamp++; if (stamp > (1 << 29)) { memset(val, 0, (nvars + 2) * sizeof *val); stamp = 1; }
        for (int i = 0; i < k; i++) { if (abs(lem[i]) > nvars) { fprintf(stderr, "var out of range\n"); return 1; } set(-lem[i]); }
        int ok = 0;
        while (rd(&x) == 1 && x) {
            if (ok) continue;
            if (x < 0) { fprintf(stderr, "RAT hint in lemma %lld unsupported\n", (long long)cid); return 1; }
            if (x >= cap || !db[x]) { fprintf(stderr, "lemma %lld: missing hint %lld\n", (long long)cid, (long long)x); return 1; }
            int *c = db[x], unit = 0, nun = 0, sat = 0;
            for (int i = 1; i <= c[0]; i++) { int t = lv(c[i]); if (t == 1) { sat = 1; break; } if (t == 0) { nun++; unit = c[i]; } }
            if (sat) { fprintf(stderr, "lemma %lld: hint %lld satisfied\n", (long long)cid, (long long)x); return 1; }
            if (nun == 0) { ok = 1; continue; }
            if (nun > 1) { fprintf(stderr, "lemma %lld: hint %lld not unit\n", (long long)cid, (long long)x); return 1; }
            set(unit);
        }
        if (!ok) { fprintf(stderr, "lemma %lld: no conflict\n", (long long)cid); return 1; }
        int *cl = malloc((k + 1) * sizeof *cl); cl[0] = k; memcpy(cl + 1, lem, k * sizeof *cl); put(cid, cl);
        nlem++; if (k == 0) { empty = 1; break; }
        if ((nlem & ((1 << 22) - 1)) == 0) fprintf(stderr, "  %lld lemmas\n", (long long)nlem);
    }
    printf("%s (%lld lemmas, %lld deletions)\n", empty ? "s VERIFIED UNSAT" : "s NOT VERIFIED", (long long)nlem, (long long)ndel);
    return empty ? 0 : 1;
}
