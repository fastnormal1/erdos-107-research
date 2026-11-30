# Hints of the v8 certificate of the pilot steps R_A.H2 / R_A.H3 (hypotheses with ≠ become two clauses).
import tail8, gen8, plan2
t = lambda a, b, c: tail8.turn(a, b, c)
B = [[(t(6, 7, 8), False)], [(t(7, 8, 9), False)]]
ne = lambda x, y: [[(x, True), (y, True)], [(x, False), (y, False)]]
eq = lambda x, y: [[(x, True), (y, False)], [(x, False), (y, True)]]
H2 = B + ne(t(5, 6, 7), t(8, 9, 10)) + [[(t(4, 5, 6), True)], [(t(9, 10, 11), True)]]
H3 = B + ne(t(5, 6, 7), t(8, 9, 10)) + eq(t(4, 5, 6), t(8, 9, 10)) + eq(t(9, 10, 11), t(5, 6, 7))
for n, p in (('H2', H2), ('H3', H3)):
    _, steps, order = gen8.solve(p, 'mx' + n)
    print(n, 'hints', sum(len(steps[c]) for c in order), flush=True)
