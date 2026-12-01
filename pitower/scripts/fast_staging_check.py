"""Fast cached single-file Lean 4 checker for `PiTower/Staging/` probes.

Reuses the pre-built `.lake/build/` oleans and a cached `.lake/lean_env.json`
snapshot of `LEAN` and `LEAN_PATH` to elaborate a single Staging `.lean` file,
reject forbidden tokens, and verify that every declared theorem/lemma uses only
the three standard axioms `{propext, Classical.choice, Quot.sound}` — typically
in 1.5 to 4 seconds instead of invoking `lake build` or full Gate 5 replay.

Usage (from `pitower/`):
    .venv/bin/python scripts/fast_staging_check.py formal_lean/PiTower/Staging/MyProbe.lean
    .venv/bin/python scripts/fast_staging_check.py --json formal_lean/PiTower/Staging/MyProbe.lean
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

PITOWER_DIR = Path(__file__).resolve().parent.parent
FORMAL_DIR = PITOWER_DIR / "formal_lean"
ENV_CACHE_PATH = FORMAL_DIR / ".lake" / "lean_env.json"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_TOKEN_RE = re.compile(
    r"\b(sorry|sorryAx|axiom|admit|admitGoal|unsafe|native_decide|implemented_by|"
    r"ofReduceBool|skipKernelTC|extern|opaque|run_cmd|run_tac|by_elab|addDecl|"
    r"addDeclCore|addDeclWithoutChecking|setEnv|modifyEnv)\b|"
    r"^\s*(local\s+|scoped\s+)?(elab|elab_rules|macro|macro_rules|syntax|"
    r"notation|infix|infixl|infixr|prefix|postfix|#eval|#eval!)\b|"
    r"decide\s*\+\s*native",
    re.MULTILINE,
)

# Match top-level or namespaced theorem/lemma declarations (skipping `private`).
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)", re.MULTILINE)
END_NAMESPACE_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$", re.MULTILINE)
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
AXIOM_BLOCK_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s+\[([^\]]*)\]|'([^']+)'\s+does not depend on any axioms",
    re.DOTALL,
)


def parse_print_axioms_output(output: str) -> dict[str, list[str]]:
    """Parse Lean `#print axioms` blocks, including multi-line wrapped lists."""
    parsed: dict[str, list[str]] = {}
    for m in AXIOM_BLOCK_RE.finditer(output):
        if m.group(1) is not None:
            tname = m.group(1).strip()
            raw_ax = [a.strip() for a in m.group(2).split(",") if a.strip()]
        else:
            tname = m.group(3).strip()
            raw_ax = []
        parsed[tname] = raw_ax
    return parsed


def find_raw_gate4_tokens(source: str) -> list[str]:
    """Scan raw Lean source (including comments) with the exact CI Gate 4 regex."""
    hits: list[str] = []
    for lineno, line in enumerate(source.splitlines(), start=1):
        m = FORBIDDEN_TOKEN_RE.search(line)
        if m:
            hits.append(f"line {lineno}: {m.group(0).strip()}")
    return hits


def strip_lean_comments(source: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def find_forbidden_tokens(source: str) -> list[str]:
    """Scan comment-stripped Lean source for forbidden meta/escape/sorry tokens."""
    cleaned = strip_lean_comments(source)
    hits: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        m = FORBIDDEN_TOKEN_RE.search(line)
        if m:
            hits.append(f"line {lineno}: {m.group(0).strip()}")
    return hits


def extract_public_theorem_names(source: str) -> list[str]:
    """Extract fully-qualified names of non-private `theorem`/`lemma` declarations."""
    cleaned = strip_lean_comments(source)
    ns_stack: list[list[str]] = []
    section_depth = 0
    names: list[str] = []

    for line in cleaned.splitlines():
        stripped = line.strip()
        if re.match(r"^section(?:\s+|$)", stripped):
            section_depth += 1
            ns_stack.append(["__section__"])
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", stripped)
        if m_ns:
            ns_stack.append(m_ns.group(1).split("."))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.']+))?\s*$", stripped)
        if m_end and ns_stack:
            top = ns_stack.pop()
            if top == ["__section__"]:
                section_depth = max(0, section_depth - 1)
            continue
        m_decl = DECL_RE.match(line)
        if m_decl:
            vis, _, name = m_decl.groups()
            if vis == "private":
                continue
            prefix_parts = [p for parts in ns_stack if parts != ["__section__"] for p in parts]
            fq = ".".join(prefix_parts + [name]) if prefix_parts else name
            names.append(fq)
    return names


def load_or_refresh_lean_env(formal_dir: Path = FORMAL_DIR, force_refresh: bool = False) -> dict[str, str]:
    """Load cached `LEAN` and `LEAN_PATH` from `.lake/lean_env.json`, refreshing if stale."""
    cache_path = formal_dir / ".lake" / "lean_env.json"
    lakefile_mtime = (formal_dir / "lakefile.toml").stat().st_mtime
    manifest_mtime = (formal_dir / "lake-manifest.json").stat().st_mtime

    if not force_refresh and cache_path.is_file():
        try:
            data = json.loads(cache_path.read_text(encoding="utf-8"))
            lean_bin = data.get("LEAN", "")
            lean_path = data.get("LEAN_PATH", "")
            if (
                lean_bin
                and Path(lean_bin).is_file()
                and lean_path
                and str(formal_dir / ".lake" / "build" / "lib" / "lean") in lean_path
                and abs(float(data.get("lakefile_mtime", -1)) - lakefile_mtime) < 1e-6
                and abs(float(data.get("manifest_mtime", -1)) - manifest_mtime) < 1e-6
            ):
                return {k: str(v) for k, v in data.items() if isinstance(v, str)}
        except Exception:
            pass

    probe_py = (
        "import json, os, pathlib; "
        "keys = ['LEAN', 'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LAKE_CACHE_DIR', 'LAKE_ARTIFACT_CACHE']; "
        "d = {k: os.environ.get(k, '') for k in keys}; "
        "d['lakefile_mtime'] = pathlib.Path('lakefile.toml').stat().st_mtime; "
        "d['manifest_mtime'] = pathlib.Path('lake-manifest.json').stat().st_mtime; "
        "print(json.dumps(d))"
    )
    proc = subprocess.run(
        ["lake", "env", sys.executable, "-c", probe_py],
        cwd=str(formal_dir),
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout.strip().splitlines()[-1])
    cache_path.parent.mkdir(parents=True, exist_ok=True)
    cache_path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return {k: str(v) for k, v in data.items() if isinstance(v, str)}


def check_lean_source(
    source: str,
    *,
    formal_dir: Path = FORMAL_DIR,
    allow_sorry: bool = False,
    timeout_seconds: int = 60,
    force_refresh_env: bool = False,
) -> dict[str, Any]:
    """Fast-check Lean source using cached `LEAN_PATH` plus `#print axioms` verification."""
    t0 = time.monotonic()
    forbidden = find_forbidden_tokens(source)
    if allow_sorry:
        forbidden = [h for h in forbidden if not re.search(r":\s*(sorry|sorryAx)$", h)]
    if forbidden:
        return {
            "ok": False,
            "stage": "forbidden_tokens",
            "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 1),
            "forbidden_hits": forbidden,
            "theorems": [],
            "axioms_by_theorem": {},
            "forbidden_axioms": [],
            "stderr": "",
            "stdout": "",
        }

    theorems = extract_public_theorem_names(source)
    # Append `#print axioms` for every declared public theorem/lemma to verify zero sorryAx/custom axioms.
    suffix_lines = [""] + [f"#print axioms {name}" for name in theorems]
    wrapped_source = source.rstrip() + "\n" + "\n".join(suffix_lines) + "\n"

    lean_env_vars = load_or_refresh_lean_env(formal_dir=formal_dir, force_refresh=force_refresh_env)
    env = os.environ.copy()
    env.update(lean_env_vars)
    lean_bin = lean_env_vars["LEAN"]

    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=True) as tf:
        tf.write(wrapped_source)
        tf.flush()
        try:
            proc = subprocess.run(
                [lean_bin, tf.name],
                cwd=str(formal_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                check=False,
            )
        except subprocess.TimeoutExpired as exc:
            return {
                "ok": False,
                "stage": "timeout",
                "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 1),
                "forbidden_hits": [],
                "theorems": theorems,
                "axioms_by_theorem": {},
                "forbidden_axioms": [],
                "stderr": f"Lean check exceeded {timeout_seconds}s timeout",
                "stdout": (exc.stdout or "") if isinstance(exc.stdout, str) else "",
            }

    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 1)
    combined_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    axioms_by_theorem = parse_print_axioms_output(combined_out)
    forbidden_axioms: list[str] = []
    for tname, raw_ax in axioms_by_theorem.items():
        for ax in raw_ax:
            if ax not in ALLOWED_AXIOMS:
                if not (allow_sorry and ax == "sorryAx"):
                    forbidden_axioms.append(f"{tname}: {ax}")
    missing_axioms = [t for t in theorems if t not in axioms_by_theorem] if proc.returncode == 0 else []

    ok = proc.returncode == 0 and not forbidden_axioms and not missing_axioms
    if ok:
        stage = "passed"
    elif proc.returncode != 0:
        stage = "elaboration_error"
    elif forbidden_axioms:
        stage = "forbidden_axioms"
    else:
        stage = "missing_axioms"
    return {
        "ok": ok,
        "stage": stage,
        "elapsed_ms": elapsed_ms,
        "forbidden_hits": [],
        "raw_gate4_hits": find_raw_gate4_tokens(source),
        "theorems": theorems,
        "axioms_by_theorem": axioms_by_theorem,
        "forbidden_axioms": forbidden_axioms,
        "missing_axioms": missing_axioms,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


def check_lean_file(
    path: Path,
    *,
    formal_dir: Path = FORMAL_DIR,
    allow_sorry: bool = False,
    timeout_seconds: int = 60,
    force_refresh_env: bool = False,
) -> dict[str, Any]:
    source = path.read_text(encoding="utf-8")
    result = check_lean_source(
        source,
        formal_dir=formal_dir,
        allow_sorry=allow_sorry,
        timeout_seconds=timeout_seconds,
        force_refresh_env=force_refresh_env,
    )
    result["file"] = str(path)
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Fast cached Lean checker for PiTower/Staging probes.")
    parser.add_argument("files", nargs="+", help="Path(s) to .lean file(s) to check")
    parser.add_argument("--allow-sorry", action="store_true", help="Permit sorry / sorryAx for skeleton checks")
    parser.add_argument("--timeout", type=int, default=60, help="Per-file timeout in seconds (default: 60)")
    parser.add_argument("--refresh-env", action="store_true", help="Force refresh of .lake/lean_env.json")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary to stdout")
    args = parser.parse_args(argv)

    results = []
    all_ok = True
    for raw in args.files:
        p = Path(raw).resolve()
        res = check_lean_file(
            p,
            allow_sorry=args.allow_sorry,
            timeout_seconds=args.timeout,
            force_refresh_env=args.refresh_env,
        )
        results.append(res)
        if not res["ok"]:
            all_ok = False

    if args.json:
        print(json.dumps(results if len(results) > 1 else results[0], indent=2))
    else:
        for res in results:
            status = "PASS" if res["ok"] else f"FAIL ({res['stage']})"
            print(f"[{status}] {res['file']} ({res['elapsed_ms']} ms, theorems={len(res['theorems'])})")
            if not res["ok"]:
                if res["forbidden_hits"]:
                    print("  forbidden tokens:", res["forbidden_hits"])
                if res["forbidden_axioms"]:
                    print("  forbidden axioms:", res["forbidden_axioms"])
                if res["stdout"].strip():
                    print(res["stdout"].strip())
                if res["stderr"].strip():
                    print(res["stderr"].strip())
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
