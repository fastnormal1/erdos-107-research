#!/bin/bash
# GitHub Actions entry point: one pass of advance.py over the trees of this repository.
# A fresh blobless, depth-1 clone of the fork's main (synced to upstream first) is the base of every commit, so a push
# sends only the new commit, its trees and the one file.  DRYRUN=1 needs no token: base from upstream, no lease, no push.
set -u
R=$GITHUB_WORKSPACE; W=$RUNNER_TEMP/oma
FORK=fastnormal1/open-math-agents; UP=lefttosolve2/open-math-agents
if [ "${DRYRUN:-0}" != 1 ] && [ -z "${OMA_TOKEN:-}" ]; then echo "secret OMA_TOKEN is not set: nothing to do"; exit 0; fi
git init -q "$W"
git -C "$W" config user.name fastnormal1
git -C "$W" config user.email 109854987+fastnormal1@users.noreply.github.com
if [ "${DRYRUN:-0}" = 1 ]; then
  git -C "$W" remote add origin "https://github.com/$FORK.git"
  git -C "$W" remote add base "https://github.com/$UP.git"
  export OMA_FETCH="-q --depth 1 --filter=blob:none base +refs/heads/main:refs/remotes/base/main"
else
  export GH_TOKEN=$OMA_TOKEN
  git -C "$W" remote add origin "https://x-access-token:$OMA_TOKEN@github.com/$FORK.git"
  gh api -X POST "repos/$FORK/merge-upstream" -f branch=main --jq .message || { echo "fork sync failed"; exit 1; }
  export OMA_FETCH="-q --depth 1 --filter=blob:none origin +refs/heads/main:refs/remotes/base/main"
fi
export OMA_CI=1 OMA_MAIN=$W OMA_BASE=base/main OMA_PUSH=origin OMA_TMP=$RUNNER_TEMP
echo "site: $(curl -sS -m 30 -o /dev/null -w '%{http_code}' 'https://lefttosolve.com/api/pending?handle=fastnormal1')"
DRY=; [ "${DRYRUN:-0}" = 1 ] && DRY=--dry && export OMA_ASSUME="${ASSUME:-}"
python3 "$R/sat/advance.py" --once $DRY "$R/trees/tree" "$R/trees/tree_pilot" "$R/trees/tree_pilot2" "$R/trees/tree_pilot3"
