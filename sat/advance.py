# Files every tree step whose parent reduction is merged on main, through submit.sh, and repeats.
# A row of TREE/manifest.tsv (round, kind, id, path, hints) is ready when reductions/<parent>.lean is on main, where
# <parent> is the step without its last ".Hk" (the reduction that created it).  It is skipped when its own file is
# already on main, when it is in TREE/sent.tsv, or when the fork already has its branch oma/<id> (checked again right
# before filing, so the PC and the GitHub Actions run never file the same step twice).  Desk requests are spaced.
# Environment (defaults = this PC): OMA_MAIN git directory, OMA_FETCH fetch arguments, OMA_BASE ref of main,
# OMA_PUSH remote of the fork.  On the PC the loop stops by itself once the GitHub Actions run chain is alive.
# usage: python advance.py [--once] [--dry] [--every MIN] TREE [TREE ...]
import sys, os, re, subprocess, time, datetime, json

MAIN = os.environ.get('OMA_MAIN', 'D:/lean/open-math-agents')
FETCH = os.environ.get('OMA_FETCH', '-q --no-write-fetch-head upstream main').split()
BASE = os.environ.get('OMA_BASE', 'upstream/main')
PUSH = os.environ.get('OMA_PUSH', 'origin')
CI = bool(os.environ.get('OMA_CI'))
RESEARCH = 'fastnormal1/erdos-107-research'
D = os.path.dirname(os.path.abspath(__file__))
SPACING = 8
BASH = os.environ.get('OMA_BASH', 'D:/Git/bin/bash.exe' if os.name == 'nt' else 'bash')   # Git Bash, not WSL's bash.exe

def git(*a, timeout=600):
    return subprocess.run(['git', '-C', MAIN, *a], capture_output=True, text=True, timeout=timeout)

def on_main():
    for i in range(3):
        try:
            if git('fetch', *FETCH).returncode == 0: break
        except subprocess.TimeoutExpired: pass
        time.sleep(20)
    out = git('ls-tree', '--name-only', BASE, 'reductions/', 'proofs/').stdout
    return set(out.split())

def branches(pattern='refs/heads/oma/*'):
    p = git('ls-remote', PUSH, pattern, timeout=120)
    if p.returncode: return None
    return {l.split('refs/heads/oma/', 1)[1] for l in p.stdout.splitlines() if 'refs/heads/oma/' in l}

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

def actions_took_over():
    """PC only: True once the repository secret exists and the Actions chain is alive (a real run is queued or
    running, or one succeeded within the last hour)."""
    try:
        s = subprocess.run(['gh', 'secret', 'list', '-R', RESEARCH], capture_output=True, text=True, timeout=60).stdout
        if 'OMA_TOKEN' not in s: return False
        r = subprocess.run(['gh', 'run', 'list', '-R', RESEARCH, '-w', 'advance.yml', '-L', '5',
                            '--json', 'status,conclusion,updatedAt,displayTitle'], capture_output=True, text=True, timeout=60).stdout
        now = datetime.datetime.now(datetime.timezone.utc)
        for x in json.loads(r or '[]'):
            if x['status'] in ('queued', 'in_progress', 'waiting', 'pending'): return True
            t = datetime.datetime.fromisoformat(x['updatedAt'].replace('Z', '+00:00'))
            if x['conclusion'] == 'success' and now - t < datetime.timedelta(hours=1): return True
        return False
    except Exception: return False

def cycle(trees, dry):
    have = on_main(); onfork = branches(); n = 0; bad = 0
    if dry: have |= set(os.environ.get('OMA_ASSUME', '').split())     # dry test: parents taken as merged
    if onfork is None: log('cannot list fork branches, next cycle'); return 0, 1
    for tree in trees:
        done = sent(tree); fails = 0
        for r, rel, step, parent in sorted(rows(tree)):
            bid = os.path.basename(rel)[:-5]
            if rel in have or rel in done or bid in onfork or parent not in have: continue
            if bid in (branches(f'refs/heads/oma/{bid}') or set()): continue
            env = dict(os.environ, **({'DRY': '1'} if dry else {}))
            p = subprocess.run([BASH, os.path.join(D, 'submit.sh'), rel, tree], capture_output=True, text=True, env=env)
            out = (p.stdout + p.stderr).strip()
            m = re.search(r'https://github\.com/\S+/pull/\d+', out)
            log(f'round {r} {rel}: rc {p.returncode} {m.group(0) if m else out[-300:]}')
            if m and not dry:
                if not CI:
                    with open(os.path.join(tree, 'sent.tsv'), 'a', encoding='utf-8') as o:
                        o.write(f'{rel}\t{m.group(0)}\t{datetime.datetime.now().isoformat(timespec="minutes")}\n')
                n += 1; fails = 0
            elif not dry:
                fails += 1; bad += 1
                if fails >= 3: log(f'{tree}: 3 failures in a row, next cycle'); break
            time.sleep(SPACING)
    return n, bad

if __name__ == '__main__':
    a = sys.argv[1:]; once = '--once' in a; dry = '--dry' in a; every = 20
    if '--every' in a: every = int(a[a.index('--every') + 1]); a.remove('--every'); a.remove(str(every))
    trees = [os.path.abspath(t).replace(os.sep, '/') for t in a if not t.startswith('--')]
    while True:
        if not CI and not once and actions_took_over():
            log('GitHub Actions has taken over (secret set, the run chain is alive): stopping'); break
        n, bad = cycle(trees, dry)
        log(f'cycle done, {n} filed, {bad} failed')
        if once: sys.exit(1 if bad else 0)
        time.sleep(60 * every)
