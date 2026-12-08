#!/bin/bash
# GitHub Actions entry point: one pass of advance.py over the trees of this repository.
# A fresh blobless, depth-1 clone of the fork's branch oma-base (set to upstream main first) is the base of every commit, so a push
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
  echo "token: $(curl -sS -m 30 -I -H "Authorization: token $OMA_TOKEN" https://api.github.com/user | tr -d '\r' | grep -i -E '^(x-oauth-scopes|github-authentication-token-expiration|x-accepted-github-permissions):' | tr '\n' ' ')"
  git -C "$W" remote add origin "https://x-access-token:$OMA_TOKEN@github.com/$FORK.git"
  # The fork's branch oma-base is set to upstream main (same object network), so a push sends only the new objects.
  # Moving the branch over upstream commits that change .github/workflows needs the token scope "workflow".
  # The fork is huge and GitHub often answers 502 or an empty body here: try several times before giving up.
  S=; E=
  for i in 1 2 3 4 5 6; do
    S=$(gh api "repos/$UP/git/ref/heads/main" --jq .object.sha 2>&1) &&
      { E=$(gh api -X PATCH "repos/$FORK/git/refs/heads/oma-base" -f sha="$S" -F force=true 2>&1 > /dev/null) ||
        gh api -X POST "repos/$FORK/git/refs" -f ref=refs/heads/oma-base -f sha="$S" > /dev/null 2>&1; } && break
    echo "base ref attempt $i failed: ${E:-$S}" | head -c 300; echo
    S=; sleep $((20 * i))
  done
  [ -n "$S" ] || { echo "base ref failed"; exit 1; }
  echo "base $S"
  export OMA_REPUSH=1
  export OMA_FETCH="-q --depth 1 --filter=blob:none origin +refs/heads/oma-base:refs/remotes/base/main"
fi
# The job has 50 minutes: start no new submission after 35, so no step is left with a branch but no pull request.
export OMA_BUDGET=2100 OMA_CI=1 OMA_MAIN=$W OMA_BASE=base/main OMA_PUSH=origin OMA_TMP=$RUNNER_TEMP
echo "site: $(curl -sS -m 30 -o /dev/null -w '%{http_code}' 'https://lefttosolve.com/api/pending?handle=fastnormal1')"
DRY=; [ "${DRYRUN:-0}" = 1 ] && DRY=--dry && export OMA_ASSUME="${ASSUME:-}"
python3 "$R/sat/advance.py" --once $DRY "$R/trees/tree" "$R/trees/tree_pilot" "$R/trees/tree_pilot2" "$R/trees/tree_pilot3"
