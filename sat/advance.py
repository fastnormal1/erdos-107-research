# Files every tree step whose parent reduction is merged on upstream main, through submit.sh, and repeats.
# A row of TREE/manifest.tsv (round, kind, id, path, hints) is ready when reductions/<parent>.lean is on main, where
# <parent> is the step without its last ".Hk" (the reduction that created it); it is skipped when its own file is
# already on main or it is in TREE/sent.tsv (id, pr url, time).  Desk requests are spaced SPACING seconds apart.
# usage: python advance.py [--once] [--dry] [--every MIN] TREE [TREE ...]
import sys, os, re, subprocess, time, datetime

MAIN = 'D:/lean/open-math-agents'
D = os.path.dirname(os.path.abspath(__file__))
SPACING = 8

def git(*a, timeout=300):
    return subprocess.run(['git', '-C', MAIN, *a], capture_output=True, text=True, timeout=timeout)

def on_main():
    for i in range(3):
        try:
            if git('fetch', '-q', '--no-write-fetch-head', 'upstream', 'main').returncode == 0: break
        except subprocess.TimeoutExpired: pass
        time.sleep(20)
    out = git('ls-tree', '--name-only', 'upstream/main', 'reductions/', 'proofs/').stdout
    return set(out.split())

def rows(tree):
    for l in open(os.path.join(tree, 'manifest.tsv'), encoding='utf-8'):
        r, kind, i = l.rstrip('\n').split('\t')[:3]
        rel = ('reductions/' if kind == 'red' else 'proofs/') + i + '.lean'
        step = i[:-3] if kind == 'red' else i
        yield int(r), rel, step, 'reductions/' + re.sub(r'\.H\d+$', '', step) + '.lean'

def sent(tree):
    f = os.path.join(tree, 'sent.tsv')
    return {l.split('\t')[0] for l in open(f, encoding='utf-8')} if os.path.exists(f) else set()

def log(*a): print(datetime.datetime.now().strftime('%d.%m. %H:%M'), *a, flush=True)

def cycle(trees, dry):
    have = on_main(); n = 0
    for tree in trees:
        done = sent(tree); fails = 0
        for r, rel, step, parent in sorted(rows(tree)):
            if rel in have or rel in done or parent not in have: continue
            env = dict(os.environ, **({'DRY': '1'} if dry else {}))
            p = subprocess.run(['bash', os.path.join(D, 'submit.sh'), rel, tree], capture_output=True, text=True, env=env)
            out = (p.stdout + p.stderr).strip()
            m = re.search(r'https://github\.com/\S+/pull/\d+', out)
            log(f'round {r} {rel}: rc {p.returncode} {m.group(0) if m else out[-300:]}')
            if m and not dry:
                with open(os.path.join(tree, 'sent.tsv'), 'a', encoding='utf-8') as o:
                    o.write(f'{rel}\t{m.group(0)}\t{datetime.datetime.now().isoformat(timespec="minutes")}\n')
                n += 1; fails = 0
            elif not dry:
                fails += 1
                if fails >= 3: log(f'{tree}: 3 failures in a row, next cycle'); break
            time.sleep(SPACING)
    return n

if __name__ == '__main__':
    a = sys.argv[1:]; once = '--once' in a; dry = '--dry' in a; every = 20
    if '--every' in a: every = int(a[a.index('--every') + 1]); a.remove('--every'); a.remove(str(every))
    trees = [t for t in a if not t.startswith('--')]
    while True:
        n = cycle(trees, dry)
        log(f'cycle done, {n} filed')
        if once: break
        time.sleep(60 * every)
