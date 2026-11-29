# Cube-and-conquer over STATE OCCUPANCY for an own2 dump (DUMP=base.cnf writes base.cnf.own.json with the A variables).
# Cubes: all 2^m assignments of the A variables of m chosen states; a cube that times out is split on the next state.
# All cubes UNSAT => base UNSAT (cubes cover the whole space of the chosen variables).
# usage: python cube_own.py base.cnf m0 workers timeout_s log [order=mid|size]
import sys, os, json, subprocess, time, threading, queue
CAD = 'D:/lean/elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical.exe'
base, M0, W, TO, LOG = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
ORD = sys.argv[6] if len(sys.argv) > 6 else 'mid'
J = json.load(open(base + '.own.json')); ST = [tuple(s) for s in J['ST']]; Av = J['A']; K = len(ST)
txt = open(base).read(); hdr, body = txt.split('\n', 1); nv, nc = map(int, hdr.split()[2:4]); del txt
size = [sum(h) for h in ST]; tot = max(size)
order = sorted(range(K), key=lambda s: (abs(size[s] - tot / 2), s)) if ORD == 'mid' else sorted(range(K), key=lambda s: -size[s])
order = [s for s in order if size[s] > 1]                # the empty and one-cell states are always occupied
lock = threading.Lock(); q = queue.Queue(); st = {'UNSAT': 0, 'SAT': 0, 'TIMEOUT': 0, 'split': 0, 'pending': 0}
stop = threading.Event()
def log(s):
    with lock: open(LOG, 'a').write(time.strftime('%H:%M:%S ') + s + '\n')
def push(c):
    with lock: st['pending'] += 1
    q.put(c)
def worker(w):
    f = f'{base}.c{w}.cnf'
    while not stop.is_set():
        try: cube = q.get(timeout=5)
        except queue.Empty:
            with lock:
                if st['pending'] == 0: return
            continue
        units = [Av[s] if v else -Av[s] for s, v in cube]
        with open(f, 'w') as fh:
            fh.write(f'p cnf {nv} {nc + len(units)}\n'); fh.write(body); fh.write(''.join(f'{u} 0\n' for u in units))
        t0 = time.time()
        try:
            r = subprocess.run([CAD, '-q', f], capture_output=True, text=True, timeout=TO).returncode
            res = {10: 'SAT', 20: 'UNSAT'}.get(r, str(r))
        except subprocess.TimeoutExpired: res = 'TIMEOUT'
        key = ''.join('1' if v else '0' for s, v in cube)
        with lock: st[res] = st.get(res, 0) + 1
        if res == 'SAT': log(f'SAT cube {key}'); stop.set()
        elif res == 'TIMEOUT':
            if len(cube) < len(order):
                s = order[len(cube)]
                with lock: st['split'] += 1
                push(cube + [(s, 1)]); push(cube + [(s, 0)])
            else: log(f'?? unsplittable timeout {key}')
        elif res != 'UNSAT': log(f'?? {res} {key}')
        with lock: st['pending'] -= 1; s_ = dict(st)
        log(f'w{w} {key} {res} {time.time() - t0:.0f}s | {s_}')
    try: os.remove(f)
    except OSError: pass
log(f'start {base} K={K} m0={M0} order={[ST[s] for s in order[:M0 + 6]]} workers={W} timeout={TO}')
t_start = time.time()
def gen(i, cur):
    if i == M0: push(cur); return
    for v in (1, 0): gen(i + 1, cur + [(order[i], v)])
gen(0, [])
ths = [threading.Thread(target=worker, args=(w,)) for w in range(W)]
for t in ths: t.start()
for t in ths: t.join()
for w in range(W):
    try: os.remove(f'{base}.c{w}.cnf')
    except OSError: pass
done = 'SAT FOUND' if st['SAT'] else ('ALL UNSAT' if st['pending'] == 0 and st['TIMEOUT'] == st['split'] else 'INCOMPLETE')
log(f'DONE {done} {st} wall {time.time() - t_start:.0f}s')
