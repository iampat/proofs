#!/usr/bin/env bash
# Hydrate a git worktree's `pitower/formal_lean/.lake` from the primary checkout
# using instant copy-on-write cloning (APFS `cp -cR` on macOS, reflink on Linux),
# and materialize `.lake/lean_env.json` for fast single-file Staging checks.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PITOWER_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
FORMAL_DIR="$PITOWER_DIR/formal_lean"
REPO_ROOT="$(git -C "$PITOWER_DIR" rev-parse --show-toplevel)"

# Find the primary git checkout (first entry in `git worktree list --porcelain`).
PRIMARY_ROOT="$(git -C "$REPO_ROOT" worktree list --porcelain | awk '/^worktree / && !found {print substr($0, 10); found=1}')"
PRIMARY_LAKE="$PRIMARY_ROOT/pitower/formal_lean/.lake"
TARGET_LAKE="$FORMAL_DIR/.lake"

if [[ "$REPO_ROOT" != "$PRIMARY_ROOT" ]] && [[ -d "$PRIMARY_LAKE" ]]; then
  mkdir -p "$TARGET_LAKE"
  for sub in packages build config; do
    if [[ -d "$PRIMARY_LAKE/$sub" ]] && [[ ! -d "$TARGET_LAKE/$sub" ]]; then
      echo "[hydrate_lean_cache] Cloning .lake/$sub from primary checkout ($PRIMARY_ROOT)..."
      if [[ "$(uname -s)" == "Darwin" ]]; then
        cp -cR "$PRIMARY_LAKE/$sub" "$TARGET_LAKE/$sub"
      else
        cp --reflink=auto -R "$PRIMARY_LAKE/$sub" "$TARGET_LAKE/$sub"
      fi
    fi
  done
fi

# Refresh `.lake/lean_env.json` so `fast_staging_check.py` bypasses `lake env` startup overhead.
mkdir -p "$TARGET_LAKE"
(
  cd "$FORMAL_DIR"
  lake env python3 -c '
import json, os, pathlib
keys = ["LEAN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_CACHE_DIR", "LAKE_ARTIFACT_CACHE"]
data = {k: os.environ.get(k, "") for k in keys}
data["lakefile_mtime"] = pathlib.Path("lakefile.toml").stat().st_mtime
data["manifest_mtime"] = pathlib.Path("lake-manifest.json").stat().st_mtime
pathlib.Path(".lake/lean_env.json").write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
'
)

echo "[hydrate_lean_cache] Ready: $TARGET_LAKE/lean_env.json"
