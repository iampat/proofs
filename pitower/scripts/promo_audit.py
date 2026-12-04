#!/usr/bin/env python3
"""Automated pre-promotion and worker self-audit script (Plateau-Breaking Governance Reset).

Checks a Lean staging or Verified file for:
1. fast_staging_check.py --json (kernel build, zero warnings, standard axioms, Gate 4 regex)
2. Line and byte caps (optional --max-lines / --max-bytes)
3. Plain-language hygiene (zero exclamation marks, no bare `import Mathlib`, no intra-wave imports)
4. Public declaration docstrings
5. Public short-name collision check against PiTower/Verified/*.lean
6. Unused-variable linter (`linter.unusedVariables` + `linter.unusedVariables.analyzeTactics`)
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PITOWER_DIR = Path(__file__).resolve().parent.parent
VERIFIED_DIR = PITOWER_DIR / "formal_lean" / "PiTower" / "Verified"
FORMAL_LEAN_DIR = PITOWER_DIR / "formal_lean"

DECL_RE = re.compile(
    r"^(?:(?:noncomputable|protected|partial|unsafe)\s+)*"
    r"(def|theorem|lemma|structure|inductive|abbrev|class)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)
PRIVATE_DECL_RE = re.compile(
    r"^private\s+(?:(?:noncomputable|protected|partial|unsafe)\s+)*"
    r"(def|theorem|lemma|structure|inductive|abbrev|class)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)


def extract_public_decls(text: str) -> list[tuple[int, str, str, bool]]:
    """Return (1-based line_no, kind, name, has_docstring) for top-level public decls."""
    lines = text.splitlines()
    out: list[tuple[int, str, str, bool]] = []
    for idx, line in enumerate(lines):
        if not line or line[0].isspace():
            continue
        if PRIVATE_DECL_RE.match(line):
            continue
        m = DECL_RE.match(line)
        if not m:
            continue
        kind, name = m.group(1), m.group(2)
        # Scan backwards over blank lines and @[...] attributes for a preceding -/ closing a /-- docstring
        j = idx - 1
        while j >= 0 and (lines[j].strip() == "" or lines[j].strip().startswith("@[")):
            j -= 1
        has_doc = False
        if j >= 0 and lines[j].rstrip().endswith("-/"):
            # Find matching /--
            k = j
            while k >= 0:
                s = lines[k].lstrip()
                if s.startswith("/--"):
                    has_doc = True
                    break
                if s.startswith("/-") and not s.startswith("/--"):
                    break
                k -= 1
        out.append((idx + 1, kind, name, has_doc))
    return out


def collect_verified_names(exclude: Path) -> dict[str, str]:
    names: dict[str, str] = {}
    exc_res = exclude.resolve()
    for p in sorted(VERIFIED_DIR.glob("*.lean")):
        if p.resolve() == exc_res:
            continue
        for _, _, name, _ in extract_public_decls(p.read_text(encoding="utf-8")):
            names.setdefault(name, p.name)
    return names


def run_unused_linter(target: Path) -> tuple[list[str], list[str]]:
    """Run Lean with unusedVariables + analyzeTactics enabled on a temp copy.

    Returns (signature_hits, tactic_warnings) so unused theorem/def hypotheses hard-fail
    while implicit `omega`/`linarith` tactic `have` bindings are reported as non-fatal warnings.
    """
    src = target.read_text(encoding="utf-8")
    lines = src.splitlines()
    insert_at = 0
    for i, ln in enumerate(lines):
        if ln.strip().startswith("import "):
            insert_at = i + 1
    header = [
        "set_option linter.unusedVariables true",
        "set_option linter.unusedVariables.analyzeTactics true",
    ]
    patched = "\n".join(lines[:insert_at] + header + lines[insert_at:]) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(patched)
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(FORMAL_LEAN_DIR),
            capture_output=True,
            text=True,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        sig_hits: list[str] = []
        tac_warns: list[str] = []
        # Map 1-based line in patched file back to original lines
        line_re = re.compile(r":(\d+):(\d+):\s*warning:\s*(.*)")
        for raw in combined.splitlines():
            m = line_re.search(raw)
            if not m:
                continue
            msg = m.group(3).strip()
            if "designed for use with the module system" in msg:
                continue
            if "unused variable" not in msg.lower() and "not explicitly referenced" not in msg.lower():
                continue
            pline = int(m.group(1))
            orig_line = pline - len(header) if pline > insert_at else pline
            src_ln = lines[orig_line - 1] if 1 <= orig_line <= len(lines) else ""
            # Heuristic: lines indented with `have `/`let `/`obtain `/`rcases ` are tactic locals
            if re.match(r"^\s+(have|let|obtain|rcases|intro|rintro|set|cases)\b", src_ln):
                tac_warns.append(f"L{orig_line}: {msg} [{src_ln.strip()[:80]}]")
            else:
                sig_hits.append(f"L{orig_line}: {msg} [{src_ln.strip()[:80]}]")
        return sig_hits, tac_warns
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    ap = argparse.ArgumentParser(description="Automated pre-promotion audit for PiTower Lean files.")
    ap.add_argument("path", help="Path to .lean file (relative to pitower/ or absolute)")
    ap.add_argument("--max-lines", type=int, default=None, help="Optional line cap")
    ap.add_argument("--max-bytes", type=int, default=None, help="Optional byte cap")
    ap.add_argument("--skip-unused-linter", action="store_true", help="Skip extra unusedVariables pass")
    ap.add_argument("--json", action="store_true", help="Emit JSON summary")
    args = ap.parse_args()

    target = Path(args.path)
    if not target.is_absolute():
        target = (PITOWER_DIR / target).resolve()
    if not target.exists():
        print(f"File not found: {target}", file=sys.stderr)
        return 2

    txt = target.read_text(encoding="utf-8")
    nlines = len(txt.splitlines())
    nbytes = len(txt.encode("utf-8"))

    # 1. fast_staging_check.py --json
    fast_proc = subprocess.run(
        [sys.executable, str(PITOWER_DIR / "scripts" / "fast_staging_check.py"), "--json", str(target)],
        cwd=str(PITOWER_DIR),
        capture_output=True,
        text=True,
    )
    try:
        fast_res = json.loads(fast_proc.stdout)
    except Exception:
        fast_res = {"ok": False, "raw_stdout": fast_proc.stdout, "raw_stderr": fast_proc.stderr}

    fast_warns = [
        ln for ln in (fast_res.get("stdout") or "").splitlines()
        if "warning:" in ln.lower() and "designed for use with the module system" not in ln
    ]

    # 2. Text hygiene & imports
    bang_lines = [i + 1 for i, ln in enumerate(txt.splitlines()) if "!" in ln]
    imports = [ln.strip() for ln in txt.splitlines() if ln.strip().startswith("import ")]
    bare_mathlib = any(ln == "import Mathlib" for ln in imports)
    intra_wave = [
        ln for ln in imports
        if re.search(r"(wave\d+|Staging\.W\d+|PiTower\.Scratch)", ln)
    ]

    # 3. Docstrings & collisions
    public_decls = extract_public_decls(txt)
    missing_docs = [f"{name} (L{ln})" for ln, _, name, has_doc in public_decls if not has_doc]
    verified_names = collect_verified_names(target)
    collisions = [
        f"{name} (collides with {verified_names[name]})"
        for _, _, name, _ in public_decls
        if name in verified_names
    ]

    # 4. Caps
    cap_errors: list[str] = []
    if args.max_lines is not None and nlines > args.max_lines:
        cap_errors.append(f"lines {nlines} > max_lines {args.max_lines}")
    if args.max_bytes is not None and nbytes > args.max_bytes:
        cap_errors.append(f"bytes {nbytes} > max_bytes {args.max_bytes}")

    # 5. Unused-variable linter
    unused_sig_hits: list[str] = []
    unused_tac_warns: list[str] = []
    if not args.skip_unused_linter and fast_proc.returncode == 0 and fast_res.get("ok"):
        unused_sig_hits, unused_tac_warns = run_unused_linter(target)

    ok = (
        fast_proc.returncode == 0
        and bool(fast_res.get("ok"))
        and not fast_res.get("forbidden_hits")
        and not fast_res.get("raw_gate4_hits")
        and not fast_res.get("forbidden_axioms")
        and not fast_res.get("missing_axioms")
        and not (fast_res.get("stderr") or "").strip()
        and not fast_warns
        and not bang_lines
        and not bare_mathlib
        and not intra_wave
        and not missing_docs
        and not collisions
        and not cap_errors
        and not unused_sig_hits
    )

    summary = {
        "ok": ok,
        "file": str(target),
        "lines": nlines,
        "bytes": nbytes,
        "theorems_checked": len(fast_res.get("theorems") or []),
        "public_decls": len(public_decls),
        "fast_check_ok": bool(fast_res.get("ok")),
        "fast_check_ms": fast_res.get("elapsed_ms"),
        "forbidden_hits": fast_res.get("forbidden_hits") or [],
        "raw_gate4_hits": fast_res.get("raw_gate4_hits") or [],
        "forbidden_axioms": fast_res.get("forbidden_axioms") or [],
        "missing_axioms": fast_res.get("missing_axioms") or [],
        "fast_warnings": fast_warns,
        "bang_lines": bang_lines,
        "bare_mathlib": bare_mathlib,
        "intra_wave_imports": intra_wave,
        "missing_docs": missing_docs,
        "collisions": collisions,
        "cap_errors": cap_errors,
        "unused_signature_hits": unused_sig_hits,
        "unused_tactic_warnings": unused_tac_warns,
    }

    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        status = "PASS" if ok else "FAIL"
        print(f"[PROMO_AUDIT {status}] {target.name}: {nlines} L / {nbytes} B, {summary['theorems_checked']} thms")
        for key in (
            "forbidden_hits", "raw_gate4_hits", "forbidden_axioms", "missing_axioms",
            "fast_warnings", "bang_lines", "intra_wave_imports", "missing_docs",
            "collisions", "cap_errors", "unused_signature_hits",
        ):
            if summary[key]:
                print(f"  {key}: {summary[key]}")
        if unused_tac_warns:
            print(f"  unused_tactic_warnings (non-fatal): {unused_tac_warns}")
        if bare_mathlib:
            print("  bare_mathlib: True")

    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
