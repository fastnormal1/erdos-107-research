# Solve every cube of the leaf encoding (enc.py) and keep trimmed LRAT proofs.
# Cubes: all 16 patterns of s5..s8; 1010 is split further by s4, s9.
# usage: python allcubes.py outdir [jobs]
import sys, os, subprocess, itertools
from concurrent.futures import ThreadPoolExecutor
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
HERE = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1]; jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
os.makedirs(out, exist_ok=True)
cubes = []
for bits in itertools.product((0, 1), repeat=4):
    name = ''.join(map(str, bits)); base = list(zip((5, 6, 7, 8), bits))
    if name == '1010':
        for a, b in itertools.product((0, 1), repeat=2):
            cubes.append((f'{name}_{a}{b}', base + [(4, a), (9, b)]))
    else:
        cubes.append((name, base))
def run(c):
    name, cube = c; f = os.path.join(out, f'c{name}.cnf')
    spec = ','.join(f'{s}:{v}' for s, v in cube)
    subprocess.run([sys.executable, '-I', os.path.join(HERE, 'enc.py'), f, spec], check=True, capture_output=True)
    subprocess.run([CAD, '-q', f, '--lrat=true', '--binary=false', f + '.lrat'], capture_output=True)
    subprocess.run([sys.executable, '-I', os.path.join(HERE, 'lrat_trim.py'), f + '.lrat', f[:-4] + '.t.lrat'],
                   check=True, capture_output=True)
    os.remove(f + '.lrat')
    h = n = 0
    for line in open(f[:-4] + '.t.lrat'):
        t = line.split(); z = t.index('0', 1); n += 1; h += len(t) - z - 2
    return name, spec, n, h
with ThreadPoolExecutor(jobs) as ex:
    res = list(ex.map(run, cubes))
tot = 0
with open(os.path.join(out, 'cubes.txt'), 'w') as fo:
    for name, spec, n, h in res:
        tot += h; line = f'{name} {spec} lemmas={n} hints={h}'; print(line); fo.write(line + '\n')
print('total hints', tot)
