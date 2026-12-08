# Files every tree step whose parent reduction is merged on main, through submit.sh, and repeats.
# A row of TREE/manifest.tsv (round, kind, id, path, hints) is ready when reductions/<parent>.lean is on main, where
# <parent> is the step without its last ".Hk" (the reduction that created it), and the file on main is ours (same blob
# as TREE/reductions/<parent>.lean, when the tree has it): under someone else's reduction our children prove other
# statements.  It is skipped when its own file is already on main, when it is in TREE/sent.tsv, or when the fork
# already has its branch oma/<id> (checked again right before filing, so the PC and the GitHub Actions run never file
# the same step twice).  A step the desk does not lease (closed, leased or filed by someone else) is skipped and tried
# again next cycle; only other errors count as failures.  Desk requests are spaced.
# With OMA_REPUSH=1 (GitHub Actions) each cycle first re-pushes our open pull requests that never got a CI run
# (GitHub dropped the event): the same file on top of current main, which starts the upstream check.
# Environment (defaults = this PC): OMA_MAIN git directory, OMA_FETCH fetch arguments, OMA_BASE ref of main,
# OMA_PUSH remote of the fork.  On the PC the loop stops by itself once the GitHub Actions run chain is alive.
# usage: python advance.py [--once] [--dry] [--every MIN] TREE [TREE ...]
import sys, os, re, subprocess, time, datetime, json

MAIN = os.environ.get('OMA_MAIN', 'D:/lean/open-math-agents')
FETCH = os.environ.get('OMA_FETCH', '-q --no-write-fetch-head upstream main').split()
BASE = os.environ.get('OMA_BASE', 'upstream/main')
PUSH = os.environ.get('OMA_PUSH', 'origin')
CI = bool(os.environ.get('OMA_CI'))
REPUSH = os.environ.get('OMA_REPUSH') == '1'
RESEARCH = 'fastnormal1/erdos-107-research'
UP = 'lefttosolve2/open-math-agents'
ME = 'fastnormal1'
STUCK_HOURS = 6          # an open pull request without any CI run this long after its last update is re-pushed
D = os.path.dirname(os.path.abspath(__file__))
SPACING = 8
BUDGET = int(os.environ.get('OMA_BUDGET', '0'))       # seconds a cycle may start new work (0 = no limit)
T0 = time.time()
def over(): return BUDGET and time.time() - T0 > BUDGET
BASH = os.environ.get('OMA_BASH', 'D:/Git/bin/bash.exe' if os.name == 'nt' else 'bash')   # Git Bash, not WSL's bash.exe

def git(*a, timeout=600):
    return subprocess.run(['git', '-C', MAIN, *a], capture_output=True, text=True, timeout=timeout)

def on_main():
    """{path: blob} of reductions/ and proofs/ on main."""
    for i in range(3):
        try:
            if git('fetch', *FETCH).returncode == 0: break
        except subprocess.TimeoutExpired: pass
        time.sleep(20)
    have = {}
    for l in git('ls-tree', BASE, 'reductions/', 'proofs/').stdout.splitlines():
        meta, path = l.split('\t', 1)
        have[path] = meta.split()[2]
    return have

_blob = {}
def ours(tree, rel):
    """Blob of TREE/rel, or None when the tree does not have the file."""
    f = os.path.join(tree, rel)
    if f not in _blob:
        _blob[f] = git('hash-object', '--no-filters', f).stdout.strip() if os.path.exists(f) else None
    return _blob[f]

def parent_ok(tree, parent, have):
    """The parent reduction is on main and it is ours."""
    if parent not in have: return False
    b = ours(tree, parent)
    return b is None or have[parent] is None or have[parent] == b

def branches(pattern='refs/heads/oma/*'):
    try: p = git('ls-remote', PUSH, pattern, timeout=180)
    except subprocess.TimeoutExpired: return None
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

def gh(*a):
    p = subprocess.run(['gh', *a], capture_output=True, text=True, timeout=120)
    if p.returncode: raise RuntimeError((p.stderr or p.stdout).strip()[-300:])
    return json.loads(p.stdout or 'null')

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

def ts(s): return datetime.datetime.fromisoformat(s.replace('Z', '+00:00'))

def repush(trees, have):
    """Re-push our open pull requests of these trees that never got a CI run.  Returns (re-pushed, failed)."""
    ids = {}
    for tree in trees:
        for r, rel, step, parent in rows(tree):
            ids[os.path.basename(rel)[:-5]] = (tree, rel, parent)
    try:
        items = gh('api', '-X', 'GET', 'search/issues', '-f', f'q=repo:{UP} is:pr is:open author:{ME}', '-f', 'per_page=100')['items']
    except Exception as e:
        log(f'repush: cannot list pull requests: {e}'); return 0, 1
    now = datetime.datetime.now(datetime.timezone.utc); n = bad = 0
    for it in sorted(items, key=lambda x: x['number']):
        bid = it['title'].strip()
        if bid not in ids or now - ts(it['updated_at']) < datetime.timedelta(hours=STUCK_HOURS): continue
        tree, rel, parent = ids[bid]
        if rel in have: continue                                  # already on main: the merger closes it
        if not parent_ok(tree, parent, have): continue            # parent missing or someone else's: CI would fail
        try:
            pr = gh('api', f'repos/{UP}/pulls/{it["number"]}')
            if pr['head']['ref'] != f'oma/{bid}' or pr['head']['repo']['owner']['login'] != ME: continue
            runs = gh('api', f'repos/{UP}/actions/runs?head_sha={pr["head"]["sha"]}')['workflow_runs']
        except Exception as e:
            log(f'repush #{it["number"]}: {e}'); bad += 1; continue
        if any(x['conclusion'] != 'startup_failure' for x in runs): continue   # CI ran or is running
        if over(): log('repush: time budget used, next cycle'); break
        p = subprocess.run([BASH, os.path.join(D, 'submit.sh'), rel, tree], capture_output=True, text=True,
                           env=dict(os.environ, REPUSH='1'))
        out = (p.stdout + p.stderr).strip()
        log(f'repush #{it["number"]} {rel}: rc {p.returncode} {out[-200:]}')
        if p.returncode == 0: n += 1
        else: bad += 1
        time.sleep(SPACING)
    return n, bad

def cycle(trees, dry):
    have = on_main(); onfork = branches(); n = 0; bad = 0; taken = 0
    if dry:
        for x in os.environ.get('OMA_ASSUME', '').split(): have.setdefault(x, None)   # dry test: parents taken as merged
    if onfork is None: log('cannot list fork branches, next cycle'); return 0, 1
    if REPUSH and not dry:
        k, b = repush(trees, have); bad += b
        log(f'repush done, {k} re-pushed, {b} failed')
    for tree in trees:
        done = sent(tree); fails = 0
        for r, rel, step, parent in sorted(rows(tree)):
            bid = os.path.basename(rel)[:-5]
            if rel in have or rel in done or bid in onfork or not parent_ok(tree, parent, have): continue
            if over(): log('time budget used, next cycle'); return n, bad
            b = branches(f'refs/heads/oma/{bid}')
            if b is None: log(f'round {r} {rel}: cannot check the fork branch, next cycle'); continue
            if bid in b: continue
            env = dict(os.environ, **({'DRY': '1'} if dry else {}))
            p = subprocess.run([BASH, os.path.join(D, 'submit.sh'), rel, tree], capture_output=True, text=True, env=env)
            out = (p.stdout + p.stderr).strip()
            m = re.search(r'https://github\.com/\S+/pull/\d+', out)
            if dry:
                log(f'round {r} {rel}: rc {p.returncode} {out[-300:]}')
            elif p.returncode == 0 and m:
                log(f'round {r} {rel}: filed {m.group(0)}')
                if not CI:
                    with open(os.path.join(tree, 'sent.tsv'), 'a', encoding='utf-8') as o:
                        o.write(f'{rel}\t{m.group(0)}\t{datetime.datetime.now().isoformat(timespec="minutes")}\n')
                n += 1; fails = 0
            elif out.startswith('no lease') and ('not_found_or_solved' in out or m):
                # closed, leased or filed by someone else (m = their pull request): not ours to file now
                log(f'round {r} {rel}: skipped, {m.group(0) if m else "not open on the desk"}')
                taken += 1
            else:
                log(f'round {r} {rel}: rc {p.returncode} {out[-300:]}')
                fails += 1; bad += 1
                if fails >= 3: log(f'{tree}: 3 failures in a row, next cycle'); break
            time.sleep(SPACING)
    log(f'{taken} skipped (not open on the desk or taken by someone else)')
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
