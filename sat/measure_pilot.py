# Hints of the v8 certificate for a case of the pilot node (h 6 7 8 = false, h 7 8 9 = false) given extra '+' literals.
# usage: python measure_pilot.py LIT [LIT ...]     e.g. 5.6.7 8.9.10   (prefix - for false)
import sys, time
import plan2, tail8, gen8
tail8.BASE = [('+', [(6, 7, 8, False)]), ('+', [(7, 8, 9, False)])]
conds = [('+', [tail8.lit(t)]) for t in sys.argv[1:]]
t = time.time()
pins = [cl for cl, _ in tail8.pins(conds)]
_, steps, order = gen8.solve(pins, 'pm_' + '_'.join(sys.argv[1:]).replace('-', 'n').replace('.', ''))
print(' '.join(sys.argv[1:]), 'hints', sum(len(steps[c]) for c in order), f'{time.time() - t:.0f}s', flush=True)
