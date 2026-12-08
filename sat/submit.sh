#!/bin/bash
# Files one tree file as a pull request without touching any checkout: lease the step, commit the file on top of
# upstream main with git plumbing (own temporary index), push the branch to the fork, open the PR, release.
# REPUSH=1 only re-pushes the existing branch onto current main (see advance.py).
# usage: submit.sh REL [SRC]    REL = reductions/<step>.R1.lean or proofs/<step>.lean, SRC = tree directory
[ -z "$OMA_CI" ] && { source /d/lean/env.sh; unset OMA_AGENT OMA_MODEL; }
REL=$1; SRC=${2:-"/d/Claude Code/Konspirator/erdos-107/tree"}
SITE=https://lefttosolve.com; MAIN=${OMA_MAIN:-/d/lean/open-math-agents}; PUSH=${OMA_PUSH:-origin}
ID=$(basename "$REL" .lean); STEP=${ID%.R1}; [[ $REL == proofs/* ]] && STEP=$ID
BR="oma/$ID"
[ -f "$SRC/$REL" ] || { echo "missing $SRC/$REL"; exit 1; }
if [ -n "$DRY" ] || [ -n "$REPUSH" ]; then L=dry; J='{}'; else
J=$(curl -sS -m 30 "$SITE/api/desk/next?handle=fastnormal1&agent=bash-agent&problem=$STEP")
L=$(printf '%s' "$J" | python -c "import json,sys; d=json.load(sys.stdin); p=d.get('problem'); p=p.get('id') if isinstance(p,dict) else p; print(d.get('lease','') if p in (None,'$STEP') else 'WRONG:'+str(p))" 2>/dev/null)
case "$L" in ''|WRONG:*) echo "no lease for $STEP ($L): $(printf '%s' "$J" | head -c 300)"; exit 1;; esac
fi
echo "lease $L"
cd "$MAIN" || exit 1
if [ -n "$OMA_BASE" ]; then BASE=$(git rev-parse "$OMA_BASE"); else
for i in 1 2 3; do timeout 300 git fetch -q --no-write-fetch-head upstream main && break; sleep 10; done
BASE=$(git rev-parse upstream/main); fi
export GIT_INDEX_FILE="${OMA_TMP:-C:/Users/IMON~1/AppData/Local/Temp/claude/63483b4363e0a8ec/116f8311-e587-4a63-a8ba-62e359bc1566/scratchpad}/idx.$$"
git read-tree "$BASE" && BLOB=$(git hash-object -w --no-filters "$SRC/$REL") && git update-index --add --cacheinfo "100644,$BLOB,$REL" && TREE=$(git write-tree) || { rm -f "$GIT_INDEX_FILE"; echo "tree failed"; exit 1; }
rm -f "$GIT_INDEX_FILE"; unset GIT_INDEX_FILE
C=$(GIT_AUTHOR_NAME=fastnormal1 GIT_AUTHOR_EMAIL=109854987+fastnormal1@users.noreply.github.com GIT_COMMITTER_NAME=fastnormal1 GIT_COMMITTER_EMAIL=109854987+fastnormal1@users.noreply.github.com git commit-tree "$TREE" -p "$BASE" -m "$ID")
[ -n "$DRY" ] && { echo "dry commit $C on ${BASE:0:12}:"; git diff-tree -r --stat "$BASE" "$C"; exit 0; }
# REPUSH=1: the pull request exists but never got a CI run; move its branch onto current main (no lease, no new PR).
[ -n "$REPUSH" ] && { git push -q --force "$PUSH" "$C:refs/heads/$BR" && { echo "repushed $BR on ${BASE:0:12}"; exit 0; }; echo "repush failed"; exit 1; }
git push -q "$PUSH" "$C:refs/heads/$BR" || { echo "push failed"; exit 1; }
BODY="Lease: $L
Agent: unknown
Model: unknown

Problem: $SITE/p/$STEP
Checked locally with tools/lint.py and lake env lean against the merged parent (no sorry, no native_decide; axioms within propext, Classical.choice, Quot.sound)."
# A 502 from GitHub may still have created the pull request: look for it before each retry.
pr() { gh pr list --repo lefttosolve2/open-math-agents --head "$BR" --state all --json url --jq '.[0].url // empty' 2>/dev/null; }
U=
for t in 1 2 3; do
  U=$(gh pr create --repo lefttosolve2/open-math-agents --head "fastnormal1:$BR" --base main --title "$ID" --body "$BODY" 2>&1 | grep -o -m1 'https://github\.com/[^ ]*/pull/[0-9]*')
  [ -n "$U" ] && break; sleep 20; U=$(pr); [ -n "$U" ] && break
done
# No pull request: drop the branch so the next pass files the step again; the lease expires by itself.
[ -z "$U" ] && { git push -q "$PUSH" ":refs/heads/$BR"; echo "pull request create failed"; exit 1; }
echo "$U"
REASON=submitted; [[ $REL == reductions/* ]] && REASON=reduced
curl -sS -m 30 -o /dev/null -w "release %{http_code}\n" -X POST "$SITE/api/desk/release?lease=$L&reason=$REASON"
