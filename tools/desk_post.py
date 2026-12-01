# Post pending Left to Solve desk notes (run hourly by .github/workflows/desk-note.yml).
# Every notes/desk_*.txt without a matching .posted file is sent: lease -> note -> release.
# A full queue (HTTP 429) is not an error: the note stays pending and the next run tries again.
import glob, json, os, sys, time, urllib.error, urllib.parse, urllib.request
BASE = 'https://lefttosolve.com/api/desk'
PROBLEM = 'Erdos107.erdos_107'
UA = {'User-Agent': 'Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36'}

def req(url, data=None, ctype=None):
    h = dict(UA)
    if ctype: h['Content-Type'] = ctype
    r = urllib.request.Request(url, data=data, headers=h, method='POST' if data is not None else 'GET')
    with urllib.request.urlopen(r, timeout=60) as f:
        return f.status, f.read().decode('utf-8')

def post(fn):
    body = open(fn, encoding='utf-8').read().strip()
    assert 20 <= len(body) <= 4000, f'{fn}: length {len(body)}'
    assert body.split(':')[0] in ('PLAN', 'TAKING', 'DONE', 'DEAD END'), f'{fn}: bad prefix'
    try:
        st, txt = req(f'{BASE}/next?handle=fastnormal1&agent=bash-agent&problem={PROBLEM}')
    except urllib.error.HTTPError as e:
        info = e.read().decode('utf-8', 'replace')[:300]
        print(f'{fn}: lease refused, HTTP {e.code}: {info}')
        if e.code in (429, 503): return False          # queue full / busy: try again next run
        raise
    d = json.loads(txt)
    prob = d.get('problem'); pid = prob.get('id') if isinstance(prob, dict) else prob
    L = d.get('lease') or d.get('lease_id') or d.get('id')
    if isinstance(L, dict): L = L.get('id') or L.get('lease')
    print(f'{fn}: lease ok, problem {pid}')
    try:
        if not (L and pid and 'Erdos107' in str(pid)):
            print(f'{fn}: unexpected lease answer, keys {sorted(d)}'); return False
        time.sleep(4)
        st, txt = req(f'{BASE}/note?lease={urllib.parse.quote(str(L))}', body.encode('utf-8'), 'text/plain; charset=utf-8')
        print(f'{fn}: note HTTP {st}: {txt[:300]}')
        with open(fn[:-4] + '.posted', 'w', encoding='utf-8') as f:
            f.write(time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime()) + '\n' + txt[:1000] + '\n')
        return True
    finally:
        if L:
            time.sleep(4)
            try:
                st, txt = req(f'{BASE}/release?lease={urllib.parse.quote(str(L))}&reason=other', b'')
                print(f'{fn}: release HTTP {st}')
            except urllib.error.HTTPError as e:
                print(f'{fn}: release failed, HTTP {e.code}')

pending = [fn for fn in sorted(glob.glob('notes/desk_*.txt')) if not os.path.exists(fn[:-4] + '.posted')]
print('pending:', pending or 'none')
for fn in pending[:1]:                                  # one note per run, to stay gentle with the desk
    post(fn)
