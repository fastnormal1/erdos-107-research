/* Local search for REAL point sets in the class D7 (no 5-cap, no 7-cup, no convex heptagon, no point that ends a
   5-cup and starts a 4-cap) whose 6-cups need >= 5 points to hit (Schroeder Thm 4.3 is tau <= 5).
   score = -1000 * violations + 100 * min(#6-cup endpoints, 6) + 10 * tau(capped at 5) + small terms.
   usage: d7anneal N seconds seed [out.txt [init.txt]]   (init: fewer points, the rest are added at random)      prints the best D7-valid set found (tau, endpoints) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define MX 40
int N; double X[MX], Y[MX]; int ord[MX]; double px[MX], py[MX];
static unsigned long long rs = 88172645463325252ULL;
static double rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (rs >> 11) * (1.0 / 9007199254740992.0); }
static double gauss(void) { double u = rnd() + 1e-12, v = rnd(); return sqrt(-2 * log(u)) * cos(6.283185307179586 * v); }
static int cmpx(const void *a, const void *b) { double d = X[*(int *)a] - X[*(int *)b]; return d < 0 ? -1 : d > 0; }
static char cup[MX][MX][MX];
static int cupL[MX][MX], capL[MX][MX], capS[MX][MX];
static int c6[20000][6]; static unsigned long long c6m[20000]; static int n6;
static void dfs(int *ch, int k) {
    if (k == 6) { if (n6 < 20000) { unsigned long long m = 0; for (int i = 0; i < 6; i++) { c6[n6][i] = ch[i]; m |= 1ULL << ch[i]; } c6m[n6++] = m; } return; }
    for (int l = ch[k - 1] + 1; l < N; l++) if (k < 2 || cup[ch[k - 2]][ch[k - 1]][l]) { ch[k] = l; dfs(ch, k + 1); }
}
typedef struct { int viol, ends, tau, n6; double score; } Eval;
static Eval eval(void) {
    Eval e = {0, 0, 0, 0, 0};
    for (int i = 0; i < N; i++) ord[i] = i;
    qsort(ord, N, sizeof(int), cmpx);
    for (int i = 0; i < N; i++) { px[i] = X[ord[i]]; py[i] = Y[ord[i]]; }
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) for (int k = j + 1; k < N; k++)
        cup[i][j][k] = ((px[j] - px[i]) * (py[k] - py[i]) - (py[j] - py[i]) * (px[k] - px[i])) > 0;
    for (int j = 0; j < N; j++) for (int l = j + 1; l < N; l++) {
        int a = 2, b = 2;
        for (int i = 0; i < j; i++) { if (cup[i][j][l]) { if (cupL[i][j] + 1 > a) a = cupL[i][j] + 1; } else if (capL[i][j] + 1 > b) b = capL[i][j] + 1; }
        cupL[j][l] = a; capL[j][l] = b;
        if (a >= 7) e.viol++; if (b >= 5) e.viol++;
    }
    for (int j = N - 1; j >= 0; j--) for (int i = j - 1; i >= 0; i--) {        /* longest cap starting with pair (i,j) */
        int b = 2; for (int l = j + 1; l < N; l++) if (!cup[i][j][l] && capS[j][l] + 1 > b) b = capS[j][l] + 1;
        capS[i][j] = b;
    }
    int endsfive[MX] = {0}, startsfour[MX] = {0}, end6[MX] = {0};
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) { if (cupL[i][j] >= 5) endsfive[j] = 1; if (cupL[i][j] >= 6) end6[j] = 1; if (capS[i][j] >= 4) startsfour[i] = 1; }
    for (int v = 0; v < N; v++) if (endsfive[v] && startsfour[v]) e.viol++;
    /* convex heptagon: u < v with (longest cup from u to v) + (longest cap from u to v) >= 9 */
    static int cu[MX][MX], ca[MX][MX];
    for (int u = 0; u < N; u++) {
        int bestcu[MX], bestca[MX];
        for (int v = 0; v < N; v++) bestcu[v] = bestca[v] = (v > u) ? 2 : 0;
        for (int j = u + 1; j < N; j++) { cu[u][j] = 2; ca[u][j] = 2; }
        for (int j = u + 1; j < N; j++) for (int l = j + 1; l < N; l++) {
            /* chains starting at u ending with pair (j,l): extend from pair (i,j) */
            int a = (j == u) ? 2 : 0, b = 0;
            (void)a; (void)b;
        }
        static int CU[MX][MX], CA[MX][MX];   /* CU[i][j]: longest cup from u ending with pair (i,j), 0 if none */
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) CU[i][j] = CA[i][j] = 0;
        for (int j = u + 1; j < N; j++) CU[u][j] = CA[u][j] = 2;
        for (int i = u + 1; i < N; i++) for (int j = i + 1; j < N; j++) {
            int a = 0, b = 0;
            for (int h = u; h < i; h++) {
                if (CU[h][i] && cup[h][i][j] && CU[h][i] + 1 > a) a = CU[h][i] + 1;
                if (CA[h][i] && !cup[h][i][j] && CA[h][i] + 1 > b) b = CA[h][i] + 1;
            }
            CU[i][j] = a; CA[i][j] = b;
            if (a > bestcu[j]) bestcu[j] = a; if (b > bestca[j]) bestca[j] = b;
        }
        for (int v = u + 1; v < N; v++) if (bestcu[v] + bestca[v] >= 9) e.viol++;
    }
    for (int v = 0; v < N; v++) e.ends += end6[v];
    n6 = 0;
    if (e.ends) { int ch[6]; for (int s = 0; s < N; s++) { ch[0] = s; dfs(ch, 1); } }
    e.n6 = n6;
    /* tau: smallest k <= 4 such that some k-set hits every 6-cup; 5 if none */
    int tau = 0;
    if (n6) {
        tau = 5; unsigned long long S;
        for (int k = 1; k <= 4 && tau == 5; k++) {
            int idx[4]; for (int i = 0; i < k; i++) idx[i] = i;
            while (1) {
                S = 0; for (int i = 0; i < k; i++) S |= 1ULL << idx[i];
                int ok = 1; for (int c = 0; c < n6 && ok; c++) if (!(c6m[c] & S)) ok = 0;
                if (ok) { tau = k; break; }
                int i = k - 1; while (i >= 0 && idx[i] == N - k + i) i--;
                if (i < 0) break;
                idx[i]++; for (int t = i + 1; t < k; t++) idx[t] = idx[t - 1] + 1;
            }
        }
    }
    e.tau = tau;
    e.score = -1000.0 * e.viol + 40.0 * (e.ends < 6 ? e.ends : 6) + 100.0 * tau + 0.01 * (n6 < 500 ? n6 : 500);
    return e;
}
int main(int argc, char **argv) {
    N = atoi(argv[1]); double lim = atof(argv[2]); rs ^= (unsigned long long)atoll(argv[3]) * 2654435761ULL; for (int i = 0; i < 20; i++) rnd();
    const char *out = argc > 4 ? argv[4] : NULL;
    for (int i = 0; i < N; i++) { X[i] = i + 0.3 * rnd(); Y[i] = 0.3 * (i - N / 2.0) * (i - N / 2.0) / N + gauss(); }
    if (argc > 5) {                       /* grow: read k points, add N - k near random existing x positions */
        FILE *f = fopen(argv[5], "r"); int k = 0; double xmin = 1e300, xmax = -1e300, ymin = 1e300, ymax = -1e300;
        while (k < N && fscanf(f, "%lf %lf", &X[k], &Y[k]) == 2) { if (X[k] < xmin) xmin = X[k]; if (X[k] > xmax) xmax = X[k]; if (Y[k] < ymin) ymin = Y[k]; if (Y[k] > ymax) ymax = Y[k]; k++; }
        fclose(f);
        for (int i = k; i < N; i++) { X[i] = xmin + (xmax - xmin) * (rnd() * 1.2 - 0.1); Y[i] = ymin + (ymax - ymin) * (rnd() * 1.2 - 0.1); }
    }
    Eval cur = eval(), best = cur; double bx[MX], by[MX]; memcpy(bx, X, sizeof X); memcpy(by, Y, sizeof Y);
    Eval bestv = {0, 0, -1, 0, -1e18}; double vx[MX], vy[MX];
    clock_t t0 = clock(); long it = 0; double T0 = 200;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < lim) {
        double frac = (double)(clock() - t0) / CLOCKS_PER_SEC / lim, T = T0 * pow(0.002, frac);
        int p = (int)(rnd() * N); double ox = X[p], oy = Y[p], sc = pow(10, -2.5 * rnd());
        X[p] += sc * N * 0.1 * gauss(); Y[p] += sc * gauss();
        Eval e = eval(); it++;
        if (e.score >= cur.score || rnd() < exp((e.score - cur.score) / T)) {
            cur = e;
            if (e.score > best.score) { best = e; memcpy(bx, X, sizeof X); memcpy(by, Y, sizeof Y); }
            if (e.viol == 0 && (e.tau > bestv.tau || (e.tau == bestv.tau && e.ends > bestv.ends))) {
                bestv = e; memcpy(vx, X, sizeof X); memcpy(vy, Y, sizeof Y);
                printf("%.0fs it %ld: D7 valid, endpoints %d, 6-cups %d, tau %d\n", (double)(clock() - t0) / CLOCKS_PER_SEC, it, e.ends, e.n6, e.tau); fflush(stdout);
            }
        } else { X[p] = ox; Y[p] = oy; }
        if (it % 20000 == 0 && cur.score < best.score - 300) { memcpy(X, bx, sizeof X); memcpy(Y, by, sizeof Y); cur = eval(); }
    }
    printf("done: %ld iterations; best valid: endpoints %d, tau %d, 6-cups %d\n", it, bestv.ends, bestv.tau, bestv.n6);
    if (out && bestv.tau >= 0) { FILE *f = fopen(out, "w"); for (int i = 0; i < N; i++) fprintf(f, "%.17g %.17g\n", vx[i], vy[i]); fclose(f); }
    return 0;
}
