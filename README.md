# Erdős Problem 107 (Happy Ending / Erdős–Szekeres): computational notes

Research log by **@fastnormal1** for
[Left to Solve](https://lefttosolve.com/p/Erdos107.erdos_107), 27–29 November 2026.
The target is `f(n) = 2^(n-2) + 1` for every n ≥ 3. It is open from n = 7 (33 points).

Nothing here is peer reviewed. Every claim is a computation, and the files below let you rerun it.

**How much is checked.** Only section 1 is checked by the Lean kernel. Everywhere else, "LRAT" means a proof checked by our own C checker `sat/lratcheck.c`, which is not formally verified, and the encodings are argued sound, not proved. "No counterexample found" results without a certificate are marked as such. Large proofs (CNF/LRAT) are not included.

Terminology:
- **Abstract** means a *signotope*: a 2-colouring χ of the triples a<b<c that is monotone on every 4-tuple. These are the pseudo-configurations, i.e. rank-3 acyclic uniform oriented matroids with an x-order.
- **Real** means actual points in the plane.
- A *bits file* lists χ(a,b,c) for all a<b<c in lexicographic order. `1` means (a,b,c) is a cup, i.e. a counter-clockwise turn.
- A *cup* has all consecutive triples χ = 1; a *cap* has all of them χ = 0. A convex k-gon with leftmost point p and rightmost point q is a cup from p to q together with a cap from p to q.

`WORKLOG-sk.md` is the full working log, in Slovak, with every timing and every dead end.

## 1. The finite step `R1.H1.R1.H2.R1.H2` (17-point signotope step, worth 6 points on the site): proved locally, too big to submit

This step of the site's reduction tree says that every signotope on `Fin 17` with apex `g 0 b c = true` has a 6-set with anchored-even parities. Its geometric normalisation (step `...R1.H1`) was merged by @dasante78.

- **SAT encoding:** cup/cap chains with all-triples semantics. Point 0 is the apex at infinity, so the 6-gon is either a 5-cap in 1..16 or a cup_i ∪ cap_j with common ends and i + j = 8. CaDiCaL proves it UNSAT.
  - With mirror lex-leader symmetry the trimmed LRAT has about **16.7 M hints**.
  - Split into 19 cubes (`sat/allcubes.py`), the total is **15.65 M hints**.
- **Verified LRAT checker in the Lean 4 kernel** (core Lean, no Mathlib, no `sorry`):
  - `lean/Checker.lean`: the checker together with its soundness theorem `unsat`.
  - `lean/Sem.lean`: proves that every clause of the encoding holds under the semantic assignment `tau g` when g has no 6-gon.
  - `lean/Base.lean` and `lean/Geo.lean`: cup/cap lemmas.
  - `lean/Sym.lean`: the mirror symmetry, `lex_or : LEX g ∨ LEX (rf g)`.
  - `lean/HexGeom.lean` (Mathlib): the geometric glue.
- **Generators:** `sat/enc.py`, `sat/leaf.py`, `sat/mkbuild.py` and `sat/build.ps1`.
- **Kernel speed:** about 0.3–0.55 ms per hint. Splitting each leaf into 2^D theorems bounds the kernel cache and therefore the memory.
- **Result:** the whole statement compiled locally against the pinned formal-conjectures environment (Lean v4.33.1).
  - The axioms are `[propext, Classical.choice, Quot.sound]` and there is no `sorry`.
  - The statement is identical to `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.lean`.
- **Why it is not submitted:**
  - The site lint allows **512 KiB per file**, and its exceptions (≤ 4 MiB) are for whole problems only.
  - The certificate is about **130 MB**. That would be about 300 leaves and about 100 reductions.
  - One leaf (L0110) also peaked at 8.24 GB of RAM, which is above the 7 GB CI limit, so it would need a further split.


## 2. "Half split" hypothesis (@mattdorman, note #75525): false for signotopes at h = 6

The hypothesis says that a set with no convex h-gon splits into two sets with no (h−1)-gon. For all h it would give ES.

- `sat/halfsplit.py 16` uses CEGAR / 2QBF. It found a **16-point signotope with no convex hexagon in which every one of the 32 768 two-colourings has a monochromatic convex pentagon**.
  - The bits are in `half16_counterexample.txt`.
  - `sat/halfcheck.py` checks it independently.
  - 15 more such signotopes are in `ce16/`.
- No signotope counterexample exists for N = 12 (CEGAR UNSAT after 8 iterations, no certificate). N = 13–15 were undecided after 90 min.
- **Real points:** the best real 16-point set we found is `c2best.txt`. It has 0 good splits but still contains 1 convex hexagon.
  - `sat/bfp.py` (biquadratic final polynomials) was inconclusive, so realizability of the counterexamples is open.
  - The closest hexagon-free signotope is more than 18 triple flips away from `c2best`.

## 3. Flat-decomposition conjectures that would imply ES: refuted

**D(n):** S has no convex n-gon ⇒ S = C_0 ∪ … ∪ C_{n−2}, where C_i has no (n−i)-cup and no (i+2)-cap. Then |C_i| ≤ C(n−2, i), so |S| ≤ 2^(n−2).

- **D(6) fails for real points.** `gdpart/D6ce_real16.txt` is 16 real points with exact rationals and no convex hexagon, which is extremal.
  - It has no D(6) decomposition.
  - `sat/verify_real.py` checks the geometry, and an LRAT proof (`sat/verify_dpart.py`, our checker) shows the non-existence of the decomposition.
- **D(7) fails for signotopes.** `gdpart/D7ce_rev.txt` has 32 points, is 7-gon free and has no D(7) decomposition (LRAT, 6.36 M lemmas).
  - It is built by composing CE16 with its mirror.
  - GD(4,7;7) fails abstractly at N = 15 and N = 16 (`gdpart/4_7_7_15/ce.txt` and `gdpart/4_7_7_16/ce.txt`).
- **D'(n)** allows "flipped" classes (cup and cap bounds swapped). **D'(7) fails for signotopes.**
  - `gdpart/D7prime_ce_cand.txt` is 32 points, minimal (every 31-point deletion has a D' decomposition), with an LRAT-verified non-existence proof.
  - D'(6): no signotope counterexample up to N = 13 (LRAT) and N = 14 (CEGAR only, no certificate).
- **Also refuted** (counterexamples are in the folders named after each script):
  - top cut (`tsplit`);
  - one- and two-sided peeling (`peel`);
  - local class rules, including Baek's Δ labels (`rulesearch`, `grule`);
  - greedy first-fit;
  - x-interval decompositions (`ipart`, fail at n = 6);
  - Pascal vertical cuts (`xcut`).
- **Holds:** decomposable ("A far below B") sets satisfy GD (informal argument in the log, not checked). The Baek–Balko blow-up constructions for k = 7 and k = 8 have D decompositions.

Consequence: none of these decomposition shapes works for signotopes, and D(6) fails even for real points. A decomposition-style proof of ES(7) would need a different shape, and for D'(n) it would have to use geometry.

## 4. The 33-point probe (n = 7)

- `sat/extend1.py`: none of the 7-gon-free 32-point signotopes tested (D7ce_rev, D7prime_ce_cand, x2x2) extends by one point. All 33 x-positions are UNSAT in 20–30 s.
- `sat/lns33.py`: dropping r points and re-adding r + 1, up to r = 10, was always UNSAT.
- **Direct cube-and-conquer estimate for n = 7** with our encoding (53 k variables, 597 k clauses): **roughly 3 281 CPU-days** (a rough extrapolation from sample cubes).

## 5. Toward improving ES(7) ≤ 81 (Schroeder 2026)

Schroeder's bound is ES(7) ≤ C7 + D7 + 2 with C7 ≤ 49 and D7 ≤ M7(5;6) + 5 = 30. Notation: F(a,b) is the largest 7-gon-free signotope with no a-cup and no b-cap; Schroeder's M7(5;6) corresponds to F(6,5).

- **State ("owner") encoding** `sat/own2.py`: points become their down-set states (Moshkovitz–Shapira).
  - **Our state encoding finds no 2-colouring of triples that breaks M7(5;6) ≤ 25 (Schroeder Thm 5.2)**, with no signotope axioms at all (PK=0). In Baek's terms this proves his weak set-theoretic Conjecture 4 at (7,5,6), see §5c. Caveats: soundness for arbitrary colourings is argued and tested (§5c), not formally proved; the LRAT check uses our unverified checker.
  - It is UNSAT in 818 s, with an LRAT proof of 1.30 M lemmas checked by `sat/lratcheck.c`.
  - The 275 MB proof is not included. Regenerate it with `own2.py 6 5 26 ... PK=0`.
  - F(4,7) = 16 abstractly.
- **Schroeder Thm 4.3** says 5 points meet every 6-cup of a D7 set. Proving that **4 points suffice** would give D7 ≤ 29 and **ES(7) ≤ 80**.
  - **This is false for signotopes.** `sat/d7tau5_N22_sig.txt` is a D7 *signotope* on 22 points whose 6-cups need 5 points to pierce. It was found by `sat/d7cegar2.py` and verified by `sat/d7verify.py`.
  - For arbitrary colourings τ = 5 already at N = 19 (`sat/d7tau5_N19.txt`).
  - No signotope with τ = 5 was found up to N = 16 (no certificate).
  - The helper lemmas such a proof would use are refuted too (`sat/d7lemma*.py`, `sat/d7lemE6.py`).
  - **The 22-point witness is not realizable.** `sat/bfp.py` + `sat/bfpmin.py` give biquadratic-final-polynomial certificates on 10 points `[0,1,4,7,8,9,15,19,20,21]` and on 9 points `[1,4,5,6,8,12,14,15,16]` (exact check). `sat/d7real.py` blocks each such core and asks again: a second τ = 5 signotope (endpoints `[14,16,18,20,21]`) has its own non-realizable 9-point core (`sat/d7real_N22_blocks.txt`). The cores are spread over the whole configuration, so this says nothing yet about τ for points.
  - **Structural lemma (holds for signotopes).** Let e1 < e2 < … be the endpoints of 6-cups. They start no 3-cap (Schroeder Lemma 4.1), so (e1,…,e_{6-k}) followed by any k-cup after e_{6-k} is a 6-cup: every k-cup after e_{6-k} ends in E. With |E| ≥ 4 there is at most one non-endpoint after e4, the non-endpoints after e3 form a cap (≤ 4 points), after e2 they have no 4-cup (≤ 10), after e1 no 5-cup (≤ 20). With |E| ≥ 5 the last point is an endpoint.
  - **Reformulation.** D7 ≤ 29 ⇔ no 30-point D7 set has ≥ 5 endpoints of 6-cups (with ≤ 4 endpoints, delete them). `sat/d7e5.py` encodes this; 18–26 points are SAT in ≤ 1 s, 27 points take > 5 min, as hard as plain D7 at 27.
  - **Dead end.** "Removing e2…e5 leaves a set whose 6-cups all start at one right root, so ≤ 25 points" is false even for signotopes: `sat/d7q.py` Q_1(26) is SAT (`sat/d7q1_N26.txt`). The two-root and three-root versions Q_2(27), Q_3(27) time out at 5 min.
  - **Searching real points.** `sat/d7anneal.c` (simulated annealing on coordinates, checked exactly by `sat/pts2bits.py` + `sat/d7verify.py`) finds valid D7 point sets up to 22–24 points but only with τ ≤ 3. `sat/d7lp.py` (fixed abscissae, so realizability is an LP in the ordinates; Farkas certificates block ≤ N+1 triples) found no τ = 5 model within 3 × 280 s.
  - **A real D7 set with τ = 4 exists.** The 16-point signotope `sat/d7tau4_N16_s1.txt` (endpoints `[7,13,14,15]`) is realized by the integer points `sat/d7tau4_N16_points.txt` (`sat/realx.py`: random abscissae, then an LP in the ordinates; `sat/pts2bits.py` gives back the same order type, `sat/d7verify.py`: D7, τ = 4). So for real points the maximum of τ is 4 or 5, and B + τ can give at best D7 ≤ 29. This set is nearly saturated: no D7 extension by a point at either end, and at most 18 points in the interleavings tried.
  - **Open:** does τ ≤ 4 hold for real points? If yes, D7 ≤ 29 and ES(7) ≤ 80.
- **New route: a Move Lemma in Thm 3.2 (joint compatibility of H and R).** Here S avoids a 6-cap and a convex 7-gon, U = {p(x) > x}, L = {p(x) < x}, G ⊆ U are the junction points of U, H = L ∪ G (C7 class) and R = U \ G (D7 class). A move is valid if x ∈ R gives a 6-cup-free H + x, or h ∈ H gives an R + h with no 5-cap and no junction point. Both classes are hereditary for 6-caps and 7-gons.
  - **Move Lemma (conjecture):** every such S has a valid move. Then |S| = 79 is impossible: it forces |H| = 49 and |R| = 30, and a move gives a 50-point C7 set or a 31-point D7 set. So **Move Lemma ⇒ Q7 ≤ 78 ⇒ ES(7) ≤ 80**. Only the case with ≥ 5 six-cup endpoints in R is needed (|R| = 30 > 25 + 4).
  - Failure modes:
    - No 6-cup starts in L or ends in G, and a 6-cup that starts in G ends in R. So x ∈ R fails only through (g,h,h,h,h,x) with g ∈ G, or (x,h,h,h,h,l) with l ∈ L.
    - A 5-cap never ends in U. So h fails only through a 5-cap (r,r,r,r,h) with h ∈ L, or through a junction.
  - **SAT evidence** (`sat/xfer.py`, x-ordered signotopes, exact U/L/G/R, every point forced to fail, checked by `sat/xfercheck.py`):
    - UNSAT for N = 14, 16 and 18 (`ALLR=1 BOTH=1`).
    - UNSAT for N = 20 when R has ≥ 5 endpoints (`E5=1`, four cubes `UFIX`).
    - The general failure test (`RGEN=1`, any 6-cup in H + x) agrees.
    - Already "some x ∈ R or some h ∈ L moves" holds for N ≤ 18 (`HKIND=L`).
  - **One side is enough: the R-Move Lemma (RML, conjecture).** If R has ≥ 5 six-cup endpoints, some x ∈ R can join H (H + x has no 6-cup). This alone gives ES(7) ≤ 80: |S| = 79 forces |R| = 30, hence ≥ 5 endpoints (Thm 4.3: |R| ≤ 25 + min(|E|, 5)), and the move makes a 50-point C7 set. The H side (5-caps, junctions) is not needed.
    - SAT (`ALLR=1 E5=1`, no `BOTH`; about 45k variables at N = 22): UNSAT for **every signotope with N ≤ 22**. N ≤ 21 runs directly (N = 21: 245 s); N = 22 is cubed on the position of max R (`MAXR`), 20 cubes of under 270 s each.
    - The threshold 5 is sharp, and 5 is special. With ≥ k endpoints the statement holds exactly up to N = 15 + k for k = 1, …, 4: it is SAT at N = 16, 17, 18, 19 respectively. The k = 4 counterexample at N = 19 has R = {0..4, 10..13}, G = ∅ and E = {10..13}; no x ∈ R can join H. The same pattern would predict failure at N = 20 for k = 5, but k = 5 holds at N = 20, 21 and 22.
    - Margin with ≥ 5 endpoints: 4 at N = 16, 3 at N = 18, 2 at N = 20. The moving point need not be an endpoint: "only E fails" is SAT at N = 20.
    - In the block pattern R = {0..4, 10..14}, L = rest at N = 20, the failure of 14 = max R together with any one of 3, 4, 10 or 13 is already contradictory.
    - The two-sided version with the mirrored partition (P on S and P' on the mirror image, |R| = |R'|) is in `sat/mirror.py`.
    - **RML is a pure cup/cap statement; the least-slope geometry enters only through the failure types** (`sat/rmln.py`, `sat/rmlmus.py`).
      - Group-MUS on the block pattern R = {0..4, 10..14} at N = 20: none of the 20 least-slope conditions is needed. What remains is no 7-gon, point 4 not being a junction, the failure of 13, and 10–12 being endpoints.
      - **Lemma J (conjecture).** Let S be a signotope with no convex 7-gon and R ⊆ S such that (Z) no point of R ends a 5-cup in R and starts a 4-cap in R, and (B) every point x of R is the first point of a 6-cup (x, h1, …, h5) of S with h1, …, h5 ∉ R. Then at most 4 points of R end a 6-cup contained in R.
      - When G = ∅, R = U has no junction and Schroeder's failure types leave only (x,h,h,h,h,l), so **Lemma J ⇒ RML for G = ∅**.
      - SAT (`PURE=1 TYPEB=1`): UNSAT for all N ≤ 24 (N = 24: 150 s). The threshold is unchanged: 4 endpoints are possible from N = 19.
      - **The out-cups in (B) must avoid R.** With (B) weakened to "x is the first point of some 6-cup of S" (`ANYOUT=1`) the statement holds for N ≤ 22 but is **false at N = 24**: `sat/j24_anyout_counterexample.txt` has R = {0..5, 10..13, 18}, E = {10..13, 18}. The out-cups of 10..13 are (14..17, 18) and pass through the endpoint 18, and the in-cup of 18 is (0, 10, 11, 12, 13). `sat/jcheck.py` checks the instance independently: it is a signotope with no convex 7-gon (it has 6-caps), (Z) holds, and every point of R starts a 6-cup. The first version of this note stated Lemma J with the weak (B). Schroeder's failure type (x,h,h,h,h,l) gives the strong form, so the reduction below is unaffected.
      - Which hypotheses matter:
        - neither "H has no 6-cup" nor "S has no 6-cap" is needed (`NOH=1 NOCAP6=1`: UNSAT for N = 20, 22, 24);
        - (Z) is needed once 6-caps are allowed (`NOZ=1 NOCAP6=1`: SAT at N = 20, with point 4 a junction). If S has no 6-cap and H has no 6-cup (Schroeder's setting), (Z) is not needed up to N = 24 (`NOZ=1`: UNSAT, N = 24 in 167 s);
        - in Schroeder's setting the weak (B) is also enough up to N = 24 (`ANYOUT=1`: UNSAT in 224 s, with or without `NOH=1`), so the N = 24 counterexample below needs 6-caps. Weakening (Z) and (B) at once fails already at N = 22: `sat/j22_weakB_noZ_instance.txt` (R = {0..4, 9, 11, 12, 14, 15}, E = {9, 11, 12, 14, 15}) has no convex 7-gon, no 6-cap and no 6-cup in H (`jcheck.py`: largest polygon 6, longest cap 5). Point 4 is a junction and every point of R starts a 6-cup of S;
        - (B) cannot be restricted to the endpoints (`BE=1`: SAT at N = 20) or to the points from min E on (`BAFTER=1`: SAT at N = 20);
        - (B) for E plus the penultimate points of 6-cups ending in E (`BROLE=1`) is enough for all N ≤ 24 (UNSAT at N = 24 in 122–132 s, with or without `NOH=1 NOCAP6=1`). The SAT instance at N = 24 reported in the first version used the weak (B).
      - With "any 6-cup of H + x" instead of (B) the pure version is SAT already at N = 16, so the geometry is really needed for the failure classification and nowhere else.
      - (Z) can be replaced by Schroeder's Lemma 4.1 in the form "an endpoint e sees every later pair z < w of R as a cup" (`D1=1`: UNSAT for N ≤ 20). Proof: if (b1..b5, e) is a 6-cup of R, then (b5, e, z) is a cap for every z > e (no 7-cup), so a cap (e, z, w) would make (b5, e, z, w) a 4-cap starting at the end b5 of the 5-cup b1..b5.
      - A second proved step: if (b1..b5, e) is a 6-cup of R, every 6-cup (b5, p1..p5) ends at p5 ≤ e. Otherwise it closes a 7-gon with the cap (b5, e, p5), or e = p_i with i < 5 and (b5, e, p_{i+1}) would be a cup.
      - Only two kinds of convex 7-gon are used: forbidding just 7-cups and 6-cup + 3-cap polygons is enough for N ≤ 20, even with the weak (B) (`DROP=cap7,54,45`). Forbidding 7-cups alone is not (SAT at N = 18).
      - **Lemma J2 (local form in Schroeder's setting, `sat/j2.py`).** Let S be a signotope with no convex 7-gon and no 6-cap. Let C1 = (a1, …, a5, e1) and C2 = (b1, …, b5, e2) be 6-cups with e1 < e2, let x1 < x2 < x3 lie after e2, and put R = C1 ∪ C2 ∪ {x1, x2, x3}. If each of a5, b5, x1, x2, x3 is the first point of a 6-cup whose other five points avoid R, we get a contradiction. Neither (Z) nor "H has no 6-cup" is assumed.
        - J2 ⇒ Lemma J in Schroeder's setting. Take any two endpoints as e1 < e2 and three later endpoints as x1, x2, x3. Every point of R satisfies (B), so in particular a5, b5 and the x's do. So **J2 ⇒ RML for G = ∅**.
        - **J2 is a finite statement.** Deleting every point outside R and the five chosen out-cups keeps all hypotheses. So a minimal counterexample has at most 15 + 25 = 40 points, and every point lies in R or on a chosen out-cup (`MIN=1`).
        - **No counterexample has at most 29 points**: `j2.py` gives UNSAT for every N = 6, …, 29. N = 24 takes 4 s, 27 takes 49 s, 28 takes 83 s, 29 takes 195 s.
          - `FACTS=1` adds redundant clauses, each a direct consequence of "no 7-cup" or "no 6-cup + 3-cap polygon": (c5, c6, z) is a cap after every 6-cup (c1..c6); (w, c1, c2) is a cap before it; a point between c1 and c6 with (c1, y, c6) a cap lies on the cup; the out-cups of a5 and b5 end before e1 and e2.
          - **N = 30 and N = 31 are UNSAT as well (231 s, 288 s)**, with the (4,5)-gons dropped (`DROP=45`, see below). Weaker hypotheses give a stronger statement, so **J2 has no counterexample with at most 31 points**. Sizes N = 32, …, 40 remain for J2 as stated. For the application (G = ∅) the question is settled below.
        - **The two blocks.** F4 puts the out-cups of a5 and b5 before e1 and e2. So the left block C1 ∪ C2 ∪ Oa5 ∪ Ob5 (at most 22 points) lies entirely before x1, and the right block X ∪ Ox1 ∪ Ox2 ∪ Ox3 (at most 18 points) lies at or after x1. Each block alone is satisfiable at full size (22 resp. 18 pairwise disjoint points, `BLOCK=L|R`). Dropping one out-cup leaves J2 satisfiable at N = 30. The contradiction therefore comes only from how the two blocks interact.
        - **With (Z).** In Schroeder's setting with G = ∅, R also satisfies (Z), and with it Fact 1 (Schroeder's Lemma 4.1): (e, z, w) is a cup for every end e and z < w in R after e. Adding both (`Z=1`) makes J2 about 3 times faster (N = 26: 6 s). With (Z), any single out-cup of a5, b5 or x2 can be dropped at N = 22, but every such drop is SAT at N = 24, so the bound of 40 stays. **With (Z), N = 28, 30, 31, 32 are UNSAT in 26, 92, 136 and 242 s**, so in the G = ∅ application J2 has no counterexample with at most 32 points. Also with (Z), e1 < e2 < x1 < x2 < x3 is a 5-cup (Fact 1 for e1 and e2), so (e2, x1, f1) and (x_{i-1}, x_i, f_i) are caps for the first point f_i of each out-cup of x_i. Shortening one out-cup to a 5-cup still gives UNSAT for x3 (N = 20, 24) and x2 (N = 22, 25), but not for two of them together, nor for x1, a5 or b5, so this saves at most one point of the bound.
        - **J2 holds in the G = ∅ application, for every size (LRAT-checked).** When G = ∅, U = R and L = S \ R. Schroeder's Thm 3.2 then gives two more hereditary facts: no 5-cap ends at a point of R, and no 6-cup starts outside R. In a minimal counterexample every point outside R lies on an out-cup and so in L (`SCHB=1`).
          - With these facts **x2 needs no out-cup**. The statement J2′ uses the sources a5, b5, x1, x3 only (`SRC=a5,b5,x1,x3 Z=1 SCHB=1 FACTS=1 DROP=45`). Its minimal-counterexample bound is 15 + 4·5 = 35, and **it is UNSAT for every N = 6, …, 35**.
          - Times: N = 31: 87 s, 32: 124 s, 33: 125 s. N = 34 and 35 add `EXACT=1` and take 99 s and 75 s. `EXACT=1` uses that every point lies in at least one of the 35 slots, so Σ(multiplicity − 1) = 35 − N.
          - All 30 instances were rerun with `PROOF=path`, which keeps the CNF and writes a text LRAT proof (CaDiCaL `--lrat --binary=false`). Every proof is VERIFIED UNSAT by `sat/lratcheck.c`. The largest is N = 33: 805k lemmas, 357 MB. The proofs are not included; `PROOF=` regenerates them.
          - F4 is checked separately by `sat/f4check.py`. It uses 11 points: a 6-cup (a1..a5, e1) and a 6-cup (a5, o1..o5) with e1 before o5. Only 7-cups, 6-caps and (6,3)-gons are forbidden, and all 5 orders are UNSAT. The other FACTS follow directly from "no 7-cup" and "no (6,3)-gon".
          - Hence **Lemma J, and with it the RML, hold when G = ∅**: if R = U has ≥ 5 endpoints of 6-cups, some x ∈ R can join H.
        - **General G: reduced to one case.** `SCHG=1` labels the points R, G or L, with U = R ∪ G. It adds Schroeder's facts for general G:
          - no 5-cap ends in U;
          - no 6-cup starts in L or ends in G;
          - a 6-cup that starts in G ends in R;
          - no point of R is a junction of U;
          - Fact 1 holds with z < w in U;
          - the last point of a type-B out-cup is in L.

          Points of G need no junction witnesses here (a weaker hypothesis).
          - **J2′ in which a5, b5, x1, x3 fail by type B is UNSAT for every N = 6, …, 35, for any G.** N = 33 takes 127 s; N = 34 and 35 (`EXACT=1`) take 110 s and 74 s. All 30 instances are LRAT-checked as well (largest N = 33: 830k lemmas).
          - **Lemma EA (`sat/ea.py`): an end of a 6-cup in R never fails by type A.** Let D = (d1..d5, e) be a 6-cup in R, and let A = (g, h1..h4, e) be a 6-cup with g ∈ G and h ∉ R, where g is a junction of U: a 5-cup (w1..w4, g) and a 4-cap (g, v1, v2, v3) in U.
            - In a minimal counterexample every point is named, so N ≤ 18. It is UNSAT for every N = 6, …, 18, and each instance is LRAT-checked.
            - The junction witnesses matter: without them a type-A failure at e1 is SAT at N = 16 (`j2g.py SRC=e1 FORCEA=e1 NOW=1`).
          - So x1 and x3, being ends of 6-cups, always fail by type B. **A counterexample to the general RML therefore needs a5 or b5 to fail only by type A, for every choice of C1 and C2.**
          - **That case is open, and the evidence so far points to UNSAT.**
            - `j2g.py AONLY=a5` encodes "a5 has no type-B out-cup at all". This is hereditary, and needs no extra points.
            - With `NOW=1`, the first point of the in-cup is only labelled G, without junction witnesses. The bound is then 15 + 4·5 = 35.
            - Both of these are UNSAT at N = 20, 22, 24 (≤ 9 s): a5 type-A only with b5, x1, x3 type B, and a5, b5 both type-A only.
            - Without the in-cup of a5 it is SAT at N = 24, so the in-cup is needed.
            - **If this holds up to N = 35, the RML holds for every G, and with it ES(7) ≤ 80.**
          - What does not suffice:
            - Sources at ends of 6-cups only (e1, e2, x1, x2, x3, also with Fact 1 for the x's via `XEND=1`) are SAT at N = 20–24.
            - A penultimate point can fail by type A, even by type A only (a5 with e1 type B, SAT at N = 20).
            - Moving g ∈ G into R fails only if g is a junction of R + g, because R + g ⊆ U has no 5-cap and any junction of it lies in G. So the witnesses of g can be taken in R (`j2g.py WR=1`). Still, the leftmost junction g0 together with failing witnesses gives no contradiction by itself (`sat/gzero.py`, SAT at N = 24).
        - **Failures in either direction.** If each source may instead end a 6-cup whose other points avoid R, the statement is false already at N = 16 (all five sources fail that way). A failure of type A needs the first point of the cup to be a junction; this is not kept under deleting points, so the general RML (G ≠ ∅) needs a different formulation (`sat/j2pm.py`).
        - **Which hypotheses J2 uses** (`DROP`, `ZONE`; "left" = before x1, "right" = at or after x1):
          - (4,5)-gons (4-cup + 5-cap on common ends) are never needed: J2 without them is UNSAT at N = 22, 24, 26, 28, 29, 30 and is faster (N = 28: 55 s instead of 83 s). Each of (6,3), (5,4) and the 7-cup is needed (dropping one gives SAT at N = 22).
          - Up to N = 26 it suffices to forbid 6-caps that start on the left and have their 5th and 6th points on the right, and (5,4)-gons that end on the right. A typical crossing cap piece is (b5, e2, x_k, f_k), a 4-cap for every k, where f_k is the first point of Ox_k.
          - This localisation fails at N = 31 (SAT in 11 s): the model has C2 entirely after e1, many 6-caps inside the left block and (5,4)-gons ending on the left. As with (B) earlier, any fixed small set of hypotheses is eventually not enough.
        - The statement is tight. Each of the following gives SAT at N = 22: dropping any one of the five out-cups; shortening any out-cup to a 5-cup; shortening C1 or C2 to a 5-cup; keeping only (pen, end) of C1 or C2 together with their consequences (`LITE=1`). With 6-caps allowed, J2 is SAT at N = 20.
        - In the older counting encoding (`rmln.py AFTER=3 K=2`) the same statement holds to N = 24 with (B) only for the penultimate points and the points after e2 (`BSET=pen,aft`). With 6-caps allowed it is SAT at N = 24.
        - The right half alone carries no information about one or two points before x1: `sat/jx.py` finds all 8 (resp. 61 of 62) order types. The excluded one is a 5-cap ending in x1 x2 x3. So J2 does not split along e2 through small patterns.
      - **Encoder fix.** Before this change `rmln.py` with `NOCAP6=1` did not forbid the convex 7-gon made of a 3-cup and a 6-cap. All UNSAT results above stand, because they solved a relaxation. The SAT results were rerun with the fixed encoder or in the strict setting (6-caps forbidden).
      - General G (`GEN=1`: G = junction points of U, R = U \ G, failures of type A or B, no least-slope geometry): UNSAT for N = 16, 18, 20, also without "H has no 6-cup" and "S has no 6-cap" (N = 20: 161 s).
    - **n = 6 analogue** (`sat/small.py`, `sat/rmln.py 6 …`): Q6 = 15, so ES(6) = 17 = Q6 + 2 is tight, while C6 = 14 and D6 = 11. RML_6 holds for every N once R has ≥ 2 endpoints; the block pattern gives a counterexample with 1 endpoint at N = 13. For n = 7 the threshold is 5.
    - **Extremal M7(5;6) sets** (`sat/m756.py`: no 5-cap, no 6-cup, no 7-gon): the 25-point sets are not rigid. 300 signotopes share one label sequence (longest cup/cap ending and starting at each point), but blocking label sequences gives ≥ 60 different ones; N = 26 times out at 190 s. Block-pattern ansätze for an RML counterexample (U/L blocks taken from tight models, N = 24–32) are all UNSAT within 22 s.
  - **Margin** (`EXC=k`), the least number of valid moves:
    - 3 for N ≤ 14;
    - 2 for N = 15–17, namely point 0 into H and point N−1 into R;
    - 4 at N = 18 with ≥ 5 endpoints.
  - Restricting the moves fails: x = 0 alone, x = max R alone and h = N−1 alone are each SAT.
  - **Dead end:** moving only endpoints of 6-cups of R fails at N = 20 (`sat/xfer_ALL_N20_caseB.txt`, case B), while other points of R still move there.
  - **Wanted:** a proof of RML for all N, or a counterexample with ≥ 5 endpoints. Useful facts:
    - every point strictly between the ends of a 6-cup lies below its chord (otherwise a 3-cap closes a 7-gon);
    - a 5-cap c1…c4,h admits no 4-cup from c1 to h.
- **Brute force:** re-proving even the known bounds did not finish in about 2 h (own2 D7@31 and C7@50), so D7@30 and C7@49 (new records) are out of reach this way.
- **Refuted proof shapes for the Erdős–Tuza–Valtr maximal layer:**
  - local split rules (`sat/etvrule.py`);
  - a two-level ES split with middle merge (`sat/etvmid.py`);
  - single-cup piercing (`sat/etvpierce.py`);
  - a hitting-set bound (`sat/etvhit.py`);
  - disjoint unoccupiable state circuits (`sat/circuits.py`).

## 5b. Baek's Conjecture 5 (interweaved laced cups): no counterexample up to n = 7

Baek's Conjecture 5 is from his Erdős–Tuza–Valtr paper. It says that every 4-cap-free, n-cup-free set of C(n−1,2)+k points contains k mutually interweaved laced (n−1)-cups (Definitions 4.4 and 4.5). He proved it for k ≤ 2 (Thm 5.10).

- **Tools.** `sat/baek5.py n k` makes one SAT call for "a signotope with no 4-cap, no n-cup and no k such cups". `sat/baekcheck.py` re-checks any witness by brute force.
- **Result: UNSAT for every k ≤ n−1 with n ≤ 7**, up to N = 21 points. So the conjecture holds for signotopes in these cases, and therefore also for real points.
  - All n ≤ 6 and (n,k) = (7,3), (7,4) have LRAT proofs, checked by our checker.
  - (7,5) and (7,6) rely on CaDiCaL alone (97 s and 124 s).
  - Logs are in `sat/baek/`.
- **Sanity check.** Forbidding k+1 cups instead is SAT. The brute-force checker finds exactly k such cups in that witness for (n,k) = (5,2), (5,3), (6,3) and (7,3). So in these cases the size C(n−1,2)+k does not force k+1.
- **Limit.** n = 8, k = 3 (24 points) timed out after 15 min.

## 5c. Baek's set-theoretic Erdős–Tuza–Valtr conjecture (weak gons): holds at (7,5,6), fails at (7,5,7) and (7,6,7)

Setting: an arbitrary red/blue colouring of the triples of [N], with no geometry. A **weak** n-gon is a cap and a cup with the same two endpoints whose sizes sum to n+2 (Baek, arXiv 2206.04260, Def. 2.4). A **strong** n-gon (Peters–Szekeres) also needs disjoint interiors.

Baek's Conjecture 4 says that the largest colouring with no a-cap, no b-cup and no weak n-gon has Σ_{i=n−b}^{a−2} C(n−2,i) points. What was known:
- Baek proved the case (n,4,n) (Thm 2.7).
- Balko–Valtr refuted the strong version, for example strong (7,4,7) = 17 and strong (7,5,6) ≥ 26.
- Baek–Balko (SoCG 2025, Thm 7) showed C_weak(7) > 33, so the weak (7,7,7) case fails.
- The SoCG version of Baek–Balko does not treat the refined weak cases (a,b) ≠ (7,7).

- **(7,5,6) holds: the maximum is 25.** The upper bound is the PK=0 run from §5 (own2 F(6,5)@26 UNSAT, LRAT checked by our checker), read in Baek's setting. 25 points are attained (`sat/etvdirect.py 7 5 6 25`).
  - The strong version fails here (≥ 26), so (7,5,6) separates the weak and the strong definitions.
  - **Why own2 PK=0 covers arbitrary colourings.**
    - Its key lemma, d(u,v) ∉ F(u), only uses two facts: a cup triple w<u<v lengthens the cup ending at uv, and a cap triple lengthens the cap.
    - The label recurrences and corner rules are definitions.
    - The gon flags look for a cup and a cap with common endpoints and never ask for disjoint interiors.
    - Only the signotope packets are geometric, and PK=0 drops them.
  - **Empirical check** (`sat/own2sound.py`).
    - 8 random weak-gon-free colourings on 25 points, none of them signotopes, come from the independent encoding below. All 8 are accepted by own2 PK=0 with A, B and chi fixed to the colouring.
    - 8 colourings that contain weak 7-gons are all rejected.
- **(7,5,7) and (7,6,7) fail.** `sat/etvdirect.py` finds two colourings. Its variables are the triple colours plus exact-length path indicators.
  - **27 points**, no 5-cap, no 7-cup, no weak 7-gon (the conjectured maximum is 26): `sat/etv_ce/w_7_5_7_27.txt`, found in 3.9 s.
  - **32 points**, no 6-cap, no 7-cup, no weak 7-gon (the conjectured maximum is 31): `sat/etv_ce/w_7_6_7_32.txt`, found in 82 s.
  - `sat/weakverify.py` re-checks both by enumerating every monotone path. Neither has a weak (hence also no strong) m-gon for any m ≥ 7.
  - Neither colouring is a signotope, so the point-set cases P(7,5,7) and P(7,6,7) remain open.
  - The sizes equal Balko–Valtr's lower bounds for strong gons (27 and 32). We did not check whether their witnesses are also free of weak gons.
- **Consequence.** P(7,5,7) is the next open point-set case after Baek's (n,4,n). It cannot be proved by any argument that is valid for all colourings: signotope or other geometric axioms are needed. In particular, own2 PK=0 is useless there.
- **Weak set-theoretic boundary at n = 7:**
  - holds: (7,4,7) and (7,5,6);
  - fails: (7,5,7), (7,6,7) and (7,7,7);
  - open: (7,6,6), whose conjectured value is 30. Searches at 31 points timed out after 250 s, as did 28 points for (7,5,7) and 33 points for (7,6,7). Logs are in `sat/etv_ce/logs/`.
- **Sanity check.** The direct encoding reproduces the known values (6,5,5) 14/15, (6,4,6) 11/12 and (7,4,7) 16/17.
- **Novelty.** We checked Baek 2022, Balko–Valtr, the SoCG version of Baek–Balko and Schroeder 2026. We did not check the JCTA version of Baek–Balko.

## 6. Pitfalls we hit (so nobody repeats them)

- The derived anchored orientation r_v(x,y,z) = even(v,x,y,z) is **not** monotone: 16 of the 62 signotopes on 5 points break it. Chain encodings in r_v (`sat/gen2.py`) are therefore unsound.
- Mirror lex-leader symmetry breaking is **invalid** together with a junction constraint, because mirroring swaps "ends a 5-cup" with "starts a 4-cap".
- Killing CaDiCaL child processes can make a driver report a false "SAT/FOUND". Always re-verify witnesses with the verifier scripts.

## Running

The scripts need Python 3 with numpy and scipy, and CaDiCaL 2.1.2. The path to CaDiCaL is hard-coded near the top of each script. CNF, LRAT and large logs are not included (several GB). Every script regenerates its own files.

## Left to Solve leaf `R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`: a kernel-checked resolution certificate

The leaf: on 16 labels, a packet table with `h 6 7 8 = h 7 8 9 = true` whose first five labels form a negative chain always has a 5-cup, a 6-cap, a (4,4) witness or a (3,5) witness.

- `sat/leafcert.py` builds the clause set and runs CaDiCaL (LRAT). It trims the proof to 1718 linear-resolution rows, simulates the Lean checker exactly, and writes `lean/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean` (276 kB).
- The clauses are packet stripes, no 5-cup, no 6-cap, no (4,4), no (3,5) and five fixed values, 146,333 in all.
- **How the Lean file checks the certificate.**
  - Each premise is a 28-bit code. `premise` decodes it, and `premise_sat` proves it sound once.
  - The rows are checked by `decide +kernel`, 24 rows per theorem.
  - The resolution core follows the hinted checker in the sibling proofs `R2.H1.R1.*`.
- **Local check.** Lean v4.33.1 with Mathlib, against the target statement copied from the reduction module. It ran in 4 min with core only and 14 min with Mathlib on a loaded disk. No errors; the only axioms are propext, Classical.choice and Quot.sound.
- **Submission.** Submitted as lefttosolve2/open-math-agents PR 111456. An earlier PR for the same leaf (106479, opened 16:22 UTC) was still waiting for its verdict.
- **Other leaves are out of reach for this method.** `sat/leaf16.py` and `sat/leaf16s.py` measure them after trimming.
  - J1 needs about 1.6k lemmas and 25k hints.
  - The sibling `R1.H2.R1.H2` needs about 75k lemmas and about 1.9M hints, even split into seven cases.
  - The other leaves need 58k to 336k lemmas.

## Left to Solve step J2 (`R1.H1.R1.H2.R1.H2.R1.H2.R1.H2`): a tree of small kernel-checked leaves

- The J2 case (a 16-label packet table with `h 6 7 8 = true`, `h 7 8 9 = true` and both end chains not all false must
  contain a cup-cap witness) has an UNSAT certificate of ~830k resolution hints.
- The Lean kernel keeps every intermediate term of one declaration in its caches: our v8 checker (`sat/leaf8_core.lean`,
  linear resolution on bit masks, ~4.8 bytes per hint) needs ~0.3 MB of memory per hint inside one theorem
  (12k hints = 3.6 GB, 18.7k = 5.1 GB, 46k > 11.7 GB). The site checks each file in a 6 GB cgroup.
- So the case is split into leaves of at most 12k hints: `sat/plan2.py` splits on the most frequent variable of each
  sub-case's own proof (measured with the exact CNF of the leaf), and two binary levels become one reduction with a
  decision list of up to three cubes (four parts). Result: 1 + 50 reductions and 96 leaves (`j2tree/manifest.tsv`),
  generated by `sat/mktree.py`; `sat/mkfull.py` builds one file with a leaf and all reductions above it for a local
  check against Mathlib (axioms: propext, Classical.choice, Quot.sound).
- Level 1 (four parts) is submitted as lefttosolve2/open-math-agents#130067.

## Left to Solve pilot step R_A (`R1.H1.R1.H2.R1.H2.R1.H1.R1`, PR 113147): the same method on its three parts

R_A splits the case h(6,7,8) = h(7,8,9) = false into H1 (h567 = h8910 = true), H2 (h567 ≠ h8910, h456 = h91011 = true)
and H3 (h567 ≠ h8910, h456 = h8910, h91011 = h567). The v8 certificate sizes are 1 876 188, 126 097 and 400 863
hints. `sat/pilotcfg.py` (PILOT=1|2|3) retargets the J2 tools at each part; tails now accept hypotheses
h p ≠ h q and h p = h q (two clauses each). Plans with leaves of at most 12 000 hints:

| part | reductions | leaves | depth |
|---|---|---|---|
| H1 | 101 | 230 | 5 |
| H2 | 7 | 18 | 3 |
| H3 | 23 | 51 | 4 |

Checked locally: every leaf core-only in the kernel (299/299, at most 3.62 GB and 43 s each), all 132 reductions
in one file against Mathlib, and two complete chains (R_A → … → leaf with ≠ and =) against Mathlib, axioms
propext / Classical.choice / Quot.sound. Manifests in `pilottree/`.
