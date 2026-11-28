"""Gate 6: O1 Freeze-Tag Chain, Two-Keys Commit Binding & Round Completeness Verifier.

Usage (from `pitower/`):
    .venv/bin/python scripts/verify_round_integrity.py --mode draft
    .venv/bin/python scripts/verify_round_integrity.py --mode final
    .venv/bin/python scripts/verify_round_integrity.py --self-test
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

PITOWER_DIR = Path(__file__).resolve().parent.parent
GIT_ROOT = PITOWER_DIR.parent

FROZEN_LEAN_REL = "pitower/formal_lean/PiTower/Verified/FrozenRound3.lean"
FROZEN_CHECK_REL = "pitower/formal_lean/PiTower/Verified/FrozenRound3Check.lean"
TOOLCHAIN_REL = "pitower/formal_lean/lean-toolchain"
LAKE_MANIFEST_REL = "pitower/formal_lean/lake-manifest.json"
PURPOSES_REL = "pitower/purposes_round3.md"
MANIFEST_REL = "pitower/contracts/frozen_round3.json"
COMPARATOR_REL = "pitower/formal_lean/comparator.json"
SIGNOFF_GEMINI_REL = "pitower/contracts/signoff_gemini.json"
SIGNOFF_CLAUDE_REL = "pitower/contracts/signoff_claude.json"
DISCOVERY_REPORT_REL = "pitower/curriculum_memory/ROUND3_DISCOVERY_REPORT.md"
PURPOSES_R4_REL = "pitower/purposes_round4.md"
PARK_MEMO_REL = "pitower/curriculum_memory/ROUND3_PARK_MEMO.md"

BASE_FREEZE_TAG = "freeze/pitower-round-3"
FOLLOWUP_TAG_RE = re.compile(r"^freeze/pitower-round-3-(staged-[A-Za-z0-9_]+|amend-[0-9]+)$")
SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
SHA64_RE = re.compile(r"^[0-9a-f]{64}$")

VALID_STATUSES = {"open", "proved", "refuted", "staged_freeze"}
VALID_EVIDENCE_CLASSES = {"Lean kernel", "certified computation", "LLM-audited (unrefereed)"}
VALID_NECESSITY = {"proved_witness", "open", "unconditional_no_nontrivial_hyp", "N/A"}


class IntegrityFailure(RuntimeError):
    """Raised when any Gate 6 integrity invariant fails."""


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def extract_purposes_part1_bytes(raw_bytes: bytes) -> bytes:
    """Extract canonical Part I bytes from `purposes_round3.md`."""
    text = raw_bytes.decode("utf-8").replace("\r\n", "\n")
    start_marker = "# PART I — MATHEMATICAL PROBLEM, FRONTIER & GUARDRAILS"
    end_marker = "# PART II — DUAL-MODEL SWARM + CLAUDE FABLE 5.2 PIPELINE & EXECUTION INSTRUCTIONS"
    start_idx = text.find(start_marker)
    end_idx = text.find(end_marker)
    if start_idx == -1 or end_idx == -1 or end_idx <= start_idx:
        raise IntegrityFailure(
            "purposes_round3.md missing canonical `# PART I` or `# PART II` section headers"
        )
    part1 = text[start_idx:end_idx].rstrip()
    if part1.endswith("---"):
        part1 = part1[:-3].rstrip()
    return (part1 + "\n").encode("utf-8")


def run_git(args: list[str], cwd: Path = GIT_ROOT) -> subprocess.CompletedProcess[bytes]:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(cwd),
        capture_output=True,
        check=False,
    )
    return proc


def git_cat_file_at_ref(ref: str, rel_path: str, cwd: Path = GIT_ROOT) -> bytes:
    proc = run_git(["show", f"{ref}:{rel_path}"], cwd=cwd)
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise IntegrityFailure(f"Missing `{rel_path}` at git ref `{ref}`: {err}")
    return proc.stdout


def git_commit_of_ref(ref: str, cwd: Path = GIT_ROOT) -> str:
    proc = run_git(["rev-list", "-n", "1", ref], cwd=cwd)
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise IntegrityFailure(f"Cannot resolve commit for ref `{ref}`: {err}")
    return proc.stdout.decode("utf-8").strip()


def git_is_ancestor(anc: str, desc: str, cwd: Path = GIT_ROOT) -> bool:
    proc = run_git(["merge-base", "--is-ancestor", anc, desc], cwd=cwd)
    return proc.returncode == 0


def load_strict_json_bytes(raw: bytes, label: str) -> dict[str, Any]:
    def _no_bad_const(val: str) -> Any:
        raise IntegrityFailure(f"{label} contains forbidden non-JSON constant `{val}`")

    try:
        parsed = json.loads(raw.decode("utf-8"), parse_constant=_no_bad_const)
    except IntegrityFailure:
        raise
    except Exception as exc:
        raise IntegrityFailure(f"Failed to parse JSON `{label}`: {exc}") from exc
    if not isinstance(parsed, dict):
        raise IntegrityFailure(f"JSON root of `{label}` must be an object")
    return parsed


def get_ordered_freeze_tags(cwd: Path = GIT_ROOT, tag_prefix: str = BASE_FREEZE_TAG) -> list[str]:
    proc = run_git(["tag", "-l", f"{tag_prefix}*"], cwd=cwd)
    if proc.returncode != 0:
        raise IntegrityFailure("Failed to list git freeze tags")
    tags = [t.strip() for t in proc.stdout.decode("utf-8").splitlines() if t.strip()]
    if tag_prefix not in tags:
        raise IntegrityFailure(
            f"Mandatory base freeze tag `{tag_prefix}` does not exist; Phase 0 O1 freeze required"
        )
    for t in tags:
        if t != tag_prefix and not FOLLOWUP_TAG_RE.match(t):
            raise IntegrityFailure(
                f"Malformed freeze tag `{t}`; allowed follow-up tags must match `{FOLLOWUP_TAG_RE.pattern}`"
            )

    tag_commits = {t: git_commit_of_ref(t, cwd=cwd) for t in tags}
    head_sha = git_commit_of_ref("HEAD", cwd=cwd)

    for t, csha in tag_commits.items():
        if not git_is_ancestor(csha, head_sha, cwd=cwd):
            raise IntegrityFailure(
                f"Freeze tag `{t}` ({csha[:12]}) is NOT an ancestor of HEAD ({head_sha[:12]})"
            )

    # Sort tags by topological ancestry: t1 <= t2 iff commit(t1) is ancestor of commit(t2),
    # with `freeze/pitower-round-3` strictly first when two tags share a commit.
    def _ancestry_rank(t: str) -> tuple[int, int, str]:
        c = tag_commits[t]
        anc_count = sum(
            1 for other_t, other_c in tag_commits.items() if other_c != c and git_is_ancestor(other_c, c, cwd=cwd)
        )
        is_followup = 0 if t == tag_prefix else 1
        return (anc_count, is_followup, t)

    ordered = sorted(tags, key=_ancestry_rank)
    if ordered[0] != tag_prefix:
        raise IntegrityFailure(
            f"Base freeze tag `{tag_prefix}` must be the earliest ancestor in the freeze chain (got `{ordered[0]}`)"
        )

    for idx in range(1, len(ordered)):
        prev_t, curr_t = ordered[idx - 1], ordered[idx]
        if not git_is_ancestor(tag_commits[prev_t], tag_commits[curr_t], cwd=cwd):
            raise IntegrityFailure(
                f"Freeze tags `{prev_t}` and `{curr_t}` do not form a linear ancestor chain"
            )
    return ordered


def validate_manifest_dict(manifest: dict[str, Any], label: str) -> dict[str, dict[str, Any]]:
    hashes = manifest.get("hashes")
    if not isinstance(hashes, dict):
        raise IntegrityFailure(f"{label} missing `hashes` object")
    for hkey in (
        "frozen_lean_sha256",
        "lean_toolchain_sha256",
        "lake_manifest_sha256",
        "purposes_part1_sha256",
    ):
        hval = hashes.get(hkey)
        if not isinstance(hval, str) or not SHA64_RE.match(hval):
            raise IntegrityFailure(f"{label} `hashes.{hkey}` missing or invalid SHA-256")

    targets = manifest.get("targets")
    if not isinstance(targets, list) or not targets:
        raise IntegrityFailure(f"{label} `targets` must be a non-empty list")

    by_id: dict[str, dict[str, Any]] = {}
    primary_ids: list[str] = []
    for entry in targets:
        if not isinstance(entry, dict):
            raise IntegrityFailure(f"{label} target entry is not an object")
        tid = entry.get("id")
        if not isinstance(tid, str) or not re.match(r"^[A-Za-z0-9_]+$", tid):
            raise IntegrityFailure(f"{label} target has invalid `id`: {tid!r}")
        if tid in by_id:
            raise IntegrityFailure(f"{label} duplicate target id `{tid}`")

        status = entry.get("status")
        if status not in VALID_STATUSES:
            raise IntegrityFailure(f"{label} target `{tid}` has invalid status `{status}`")

        ev_class = entry.get("evidence_class")
        if ev_class not in VALID_EVIDENCE_CLASSES:
            raise IntegrityFailure(
                f"{label} target `{tid}` has invalid evidence_class `{ev_class}`"
            )

        necessity = entry.get("necessity")
        if necessity not in VALID_NECESSITY:
            raise IntegrityFailure(f"{label} target `{tid}` has invalid necessity `{necessity}`")
        if necessity == "open" and not entry.get("necessity_citation"):
            raise IntegrityFailure(
                f"{label} target `{tid}` has `necessity: \"open\"` without `necessity_citation`"
            )

        if status == "proved" and ev_class == "Lean kernel":
            psym = entry.get("proof_symbol")
            if not isinstance(psym, str) or not psym.strip():
                raise IntegrityFailure(
                    f"{label} proved Lean target `{tid}` must specify non-empty `proof_symbol`"
                )

        if status == "refuted":
            ce = entry.get("counterexample_artifact")
            if not isinstance(ce, str) or not ce.strip():
                raise IntegrityFailure(
                    f"{label} refuted target `{tid}` must record `counterexample_artifact`"
                )

        if entry.get("primary") is True:
            primary_ids.append(tid)

        by_id[tid] = entry

    if primary_ids != ["T2_3d"]:
        raise IntegrityFailure(
            f"{label} must mark exactly `T2_3d` with `\"primary\": true` (got {primary_ids})"
        )
    return by_id


def verify_tag_chain_and_working_tree(git_root: Path = GIT_ROOT) -> dict[str, dict[str, Any]]:
    ordered_tags = get_ordered_freeze_tags(cwd=git_root)

    prev_frozen_bytes: bytes | None = None
    prev_targets: dict[str, dict[str, Any]] | None = None

    for tag in ordered_tags:
        frozen_b = git_cat_file_at_ref(tag, FROZEN_LEAN_REL, cwd=git_root)
        toolchain_b = git_cat_file_at_ref(tag, TOOLCHAIN_REL, cwd=git_root)
        lake_b = git_cat_file_at_ref(tag, LAKE_MANIFEST_REL, cwd=git_root)
        purposes_b = git_cat_file_at_ref(tag, PURPOSES_REL, cwd=git_root)
        manifest_b = git_cat_file_at_ref(tag, MANIFEST_REL, cwd=git_root)

        manifest = load_strict_json_bytes(manifest_b, f"{tag}:{MANIFEST_REL}")
        curr_targets = validate_manifest_dict(manifest, f"{tag}:{MANIFEST_REL}")
        hashes = manifest["hashes"]

        if hashes["frozen_lean_sha256"] != sha256_bytes(frozen_b):
            raise IntegrityFailure(f"FrozenRound3.lean SHA-256 mismatch at tag `{tag}`")
        if hashes["lean_toolchain_sha256"] != sha256_bytes(toolchain_b):
            raise IntegrityFailure(f"lean-toolchain SHA-256 mismatch at tag `{tag}`")
        if hashes["lake_manifest_sha256"] != sha256_bytes(lake_b):
            raise IntegrityFailure(f"lake-manifest.json SHA-256 mismatch at tag `{tag}`")
        if hashes["purposes_part1_sha256"] != sha256_bytes(extract_purposes_part1_bytes(purposes_b)):
            raise IntegrityFailure(f"purposes_round3.md Part I SHA-256 mismatch at tag `{tag}`")

        if prev_frozen_bytes is not None:
            if not frozen_b.startswith(prev_frozen_bytes):
                raise IntegrityFailure(
                    f"O1 VIOLATION: FrozenRound3.lean at `{tag}` is NOT a byte-for-byte prefix extension of previous freeze tag"
                )
        if prev_targets is not None:
            for old_id, old_entry in prev_targets.items():
                if old_id not in curr_targets:
                    raise IntegrityFailure(
                        f"O1 VIOLATION: Target `{old_id}` disappeared between freeze tags at `{tag}`"
                    )
                if old_entry["status"] == "refuted" and curr_targets[old_id]["status"] != "refuted":
                    raise IntegrityFailure(
                        f"O1 VIOLATION: Refuted target `{old_id}` changed status at `{tag}`"
                    )

        prev_frozen_bytes = frozen_b
        prev_targets = curr_targets

    assert prev_frozen_bytes is not None

    # Verify current working tree against latest freeze tag & manifest
    wt_frozen_b = (git_root / FROZEN_LEAN_REL).read_bytes()
    if wt_frozen_b != prev_frozen_bytes:
        raise IntegrityFailure(
            f"Working-tree `{FROZEN_LEAN_REL}` differs from latest freeze tag `{ordered_tags[-1]}` "
            "(any statement addition requires a new append-only freeze tag)"
        )

    wt_manifest_b = (git_root / MANIFEST_REL).read_bytes()
    wt_manifest = load_strict_json_bytes(wt_manifest_b, MANIFEST_REL)
    wt_targets = validate_manifest_dict(wt_manifest, MANIFEST_REL)

    wt_toolchain_b = (git_root / TOOLCHAIN_REL).read_bytes()
    wt_lake_b = (git_root / LAKE_MANIFEST_REL).read_bytes()
    wt_purposes_b = (git_root / PURPOSES_REL).read_bytes()

    wt_hashes = wt_manifest["hashes"]
    if wt_hashes["frozen_lean_sha256"] != sha256_bytes(wt_frozen_b):
        raise IntegrityFailure("Working-tree FrozenRound3.lean does not match frozen_round3.json hash")
    if wt_hashes["lean_toolchain_sha256"] != sha256_bytes(wt_toolchain_b):
        raise IntegrityFailure("Working-tree lean-toolchain does not match frozen_round3.json hash")
    if wt_hashes["lake_manifest_sha256"] != sha256_bytes(wt_lake_b):
        raise IntegrityFailure("Working-tree lake-manifest.json does not match frozen_round3.json hash")
    if wt_hashes["purposes_part1_sha256"] != sha256_bytes(extract_purposes_part1_bytes(wt_purposes_b)):
        raise IntegrityFailure(
            "Working-tree purposes_round3.md Part I differs from frozen_round3.json hash"
        )

    assert prev_targets is not None
    for old_id, old_entry in prev_targets.items():
        if old_id not in wt_targets:
            raise IntegrityFailure(
                f"Working-tree frozen_round3.json removed frozen target `{old_id}`"
            )
        if old_entry["status"] == "refuted" and wt_targets[old_id]["status"] != "refuted":
            raise IntegrityFailure(
                f"Working-tree frozen_round3.json altered `refuted` target `{old_id}`"
            )

    for tid, entry in wt_targets.items():
        if entry["status"] == "refuted":
            ce_path = git_root / "pitower" / entry["counterexample_artifact"]
            if not ce_path.exists():
                raise IntegrityFailure(
                    f"Refuted target `{tid}` counterexample artifact missing: {ce_path}"
                )

    return wt_targets


def verify_gate5_proved_ids_and_comparator(
    wt_targets: dict[str, dict[str, Any]], git_root: Path = GIT_ROOT
) -> None:
    expected_lean_proved = sorted(
        tid
        for tid, entry in wt_targets.items()
        if entry["status"] == "proved" and entry["evidence_class"] == "Lean kernel"
    )

    formal_lean_dir = git_root / "pitower" / "formal_lean"
    proc = subprocess.run(
        ["lake", "env", "lean", "../scripts/audit_axioms.lean"],
        cwd=str(formal_lean_dir),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise IntegrityFailure(
            f"Gate 5 (`audit_axioms.lean`) failed during Gate 6 cross-check:\n{proc.stdout}\n{proc.stderr}"
        )

    marker = "GATE5_VERIFIED_PROVED_IDS_JSON="
    matched_line: str | None = None
    for line in proc.stdout.splitlines():
        if line.startswith(marker):
            matched_line = line[len(marker) :].strip()
    if matched_line is None:
        raise IntegrityFailure("Gate 5 output missing `GATE5_VERIFIED_PROVED_IDS_JSON=` line")

    gate5_ids = sorted(json.loads(matched_line))
    if gate5_ids != expected_lean_proved:
        raise IntegrityFailure(
            f"Manifest `proved` Lean IDs {expected_lean_proved} != Gate 5 verified IDs {gate5_ids}"
        )

    comp_path = git_root / COMPARATOR_REL
    if not comp_path.exists():
        raise IntegrityFailure(f"Missing `{COMPARATOR_REL}`")
    comp = load_strict_json_bytes(comp_path.read_bytes(), COMPARATOR_REL)
    thm_names = comp.get("theorem_names")
    if not isinstance(thm_names, list):
        raise IntegrityFailure(f"`{COMPARATOR_REL}` missing `theorem_names` list")
    for tid in expected_lean_proved:
        short_suffix = f".frozen_{tid}"
        if f"frozen_{tid}" not in thm_names and not any(
            isinstance(n, str) and n.endswith(short_suffix) for n in thm_names
        ):
            raise IntegrityFailure(
                f"Proved Lean target `{tid}` (`frozen_{tid}`) missing from `{COMPARATOR_REL}` theorem_names"
            )


def verify_final_mode_two_keys_and_completeness(
    wt_targets: dict[str, dict[str, Any]], git_root: Path = GIT_ROOT
) -> None:
    # Ensure git working tree has no uncommitted modifications
    status_proc = run_git(["status", "--porcelain"], cwd=git_root)
    if status_proc.returncode != 0:
        raise IntegrityFailure("Failed to inspect `git status --porcelain`")
    dirty_lines = [ln for ln in status_proc.stdout.decode("utf-8").splitlines() if ln.strip()]
    if dirty_lines:
        raise IntegrityFailure(
            f"`--mode final` requires a clean git working tree; found uncommitted changes: {dirty_lines}"
        )

    manifest_sha = sha256_bytes((git_root / MANIFEST_REL).read_bytes())

    gem_path = git_root / SIGNOFF_GEMINI_REL
    cla_path = git_root / SIGNOFF_CLAUDE_REL
    if not gem_path.exists() or not cla_path.exists():
        raise IntegrityFailure(
            f"`--mode final` requires both `{SIGNOFF_GEMINI_REL}` and `{SIGNOFF_CLAUDE_REL}`"
        )

    gem = load_strict_json_bytes(gem_path.read_bytes(), SIGNOFF_GEMINI_REL)
    cla = load_strict_json_bytes(cla_path.read_bytes(), SIGNOFF_CLAUDE_REL)

    for label, doc, expected_family in (
        (SIGNOFF_GEMINI_REL, gem, "gemini"),
        (SIGNOFF_CLAUDE_REL, cla, "claude"),
    ):
        if doc.get("model_family") != expected_family:
            raise IntegrityFailure(
                f"{label} `model_family` must be `{expected_family}` (got {doc.get('model_family')!r})"
            )
        if doc.get("verdict") != "NO FLAW":
            raise IntegrityFailure(
                f"{label} `verdict` must be `\"NO FLAW\"` (got {doc.get('verdict')!r})"
            )
        sha = doc.get("audited_commit_sha")
        if not isinstance(sha, str) or not SHA40_RE.match(sha):
            raise IntegrityFailure(f"{label} `audited_commit_sha` must be a 40-char lowercase hex SHA")
        if doc.get("frozen_manifest_sha256") != manifest_sha:
            raise IntegrityFailure(
                f"{label} `frozen_manifest_sha256` ({doc.get('frozen_manifest_sha256')}) != current `{MANIFEST_REL}` SHA-256 ({manifest_sha})"
            )
        checklist = doc.get("artifact_checklist")
        if not isinstance(checklist, list) or len(checklist) == 0:
            raise IntegrityFailure(f"{label} `artifact_checklist` must be a non-empty list")

    audited_sha = gem["audited_commit_sha"]
    if cla["audited_commit_sha"] != audited_sha:
        raise IntegrityFailure(
            f"Two-Keys commit mismatch: Gemini audited `{audited_sha}` vs Claude audited `{cla['audited_commit_sha']}`"
        )

    if not git_is_ancestor(audited_sha, "HEAD", cwd=git_root):
        raise IntegrityFailure(f"`audited_commit_sha` ({audited_sha}) is not an ancestor of HEAD")

    diff_proc = run_git(["diff", "--name-only", audited_sha, "HEAD"], cwd=git_root)
    if diff_proc.returncode != 0:
        raise IntegrityFailure(f"Failed to run `git diff --name-only {audited_sha} HEAD`")

    touched = {ln.strip() for ln in diff_proc.stdout.decode("utf-8").splitlines() if ln.strip()}
    allowed_touched = {SIGNOFF_GEMINI_REL, SIGNOFF_CLAUDE_REL}
    disallowed = sorted(touched - allowed_touched)
    if disallowed:
        raise IntegrityFailure(
            f"Two-Keys invalidated! Files modified after `audited_commit_sha` ({audited_sha[:12]}): {disallowed}"
        )

    # End-of-round completeness check when primary target `T2_3d` is not proved
    primary_status = wt_targets["T2_3d"]["status"]
    if primary_status != "proved":
        report_path = git_root / DISCOVERY_REPORT_REL
        r4_path = git_root / PURPOSES_R4_REL
        park_path = git_root / PARK_MEMO_REL
        if not report_path.exists() or report_path.stat().st_size < 200:
            raise IntegrityFailure(
                f"Primary target `T2_3d` is `{primary_status}`, so `{DISCOVERY_REPORT_REL}` is required in `--mode final`"
            )
        has_r4 = r4_path.exists() and r4_path.stat().st_size >= 200
        has_park = park_path.exists() and park_path.stat().st_size >= 200
        if not (has_r4 or has_park):
            raise IntegrityFailure(
                f"Primary target `T2_3d` is `{primary_status}`, so either `{PURPOSES_R4_REL}` or `{PARK_MEMO_REL}` is required in `--mode final`"
            )
        if has_r4:
            r4_text = r4_path.read_text(encoding="utf-8")
            if "# PART I" not in r4_text or "# PART II" not in r4_text:
                raise IntegrityFailure(
                    f"`{PURPOSES_R4_REL}` must maintain strict `# PART I` and `# PART II` separation"
                )


def run_self_test() -> None:
    """Hermetic unit test verifying tag-chain prefix enforcement and Two-Keys diff enforcement."""
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp)

        def _g(*args: str) -> None:
            subprocess.run(["git", *args], cwd=str(repo), check=True, capture_output=True)

        _g("init", "-b", "main")
        _g("config", "user.email", "test@example.com")
        _g("config", "user.name", "Gate6 SelfTest")

        for rel in (
            FROZEN_LEAN_REL,
            TOOLCHAIN_REL,
            LAKE_MANIFEST_REL,
            PURPOSES_REL,
            MANIFEST_REL,
            COMPARATOR_REL,
            DISCOVERY_REPORT_REL,
            PURPOSES_R4_REL,
        ):
            (repo / rel).parent.mkdir(parents=True, exist_ok=True)

        frozen_v1 = b"import Mathlib\ndef T_T2_3d : Prop := True\n"
        toolchain_b = b"leanprover/lean4:v4.36.0\n"
        lake_b = b'{"version": 1}\n'
        purposes_b = (
            b"# PART I \xe2\x80\x94 MATHEMATICAL PROBLEM, FRONTIER & GUARDRAILS\nMath.\n---\n"
            b"# PART II \xe2\x80\x94 DUAL-MODEL SWARM + CLAUDE FABLE 5.2 PIPELINE & EXECUTION INSTRUCTIONS\nExec.\n"
        )
        (repo / FROZEN_LEAN_REL).write_bytes(frozen_v1)
        (repo / TOOLCHAIN_REL).write_bytes(toolchain_b)
        (repo / LAKE_MANIFEST_REL).write_bytes(lake_b)
        (repo / PURPOSES_REL).write_bytes(purposes_b)
        (repo / COMPARATOR_REL).write_text('{"theorem_names": []}\n', encoding="utf-8")
        (repo / DISCOVERY_REPORT_REL).write_text("X" * 250 + "\n", encoding="utf-8")
        (repo / PURPOSES_R4_REL).write_text("# PART I\n" + "A" * 150 + "\n# PART II\n" + "B" * 150 + "\n", encoding="utf-8")

        def _make_manifest(fb: bytes) -> bytes:
            doc = {
                "hashes": {
                    "frozen_lean_sha256": sha256_bytes(fb),
                    "lean_toolchain_sha256": sha256_bytes(toolchain_b),
                    "lake_manifest_sha256": sha256_bytes(lake_b),
                    "purposes_part1_sha256": sha256_bytes(extract_purposes_part1_bytes(purposes_b)),
                },
                "targets": [
                    {
                        "id": "T2_3d",
                        "primary": True,
                        "tier": "Breakthrough",
                        "evidence_class": "Lean kernel",
                        "status": "open",
                        "proof_symbol": "",
                        "necessity": "unconditional_no_nontrivial_hyp",
                    }
                ],
            }
            return (json.dumps(doc, indent=2, sort_keys=True) + "\n").encode("utf-8")

        (repo / MANIFEST_REL).write_bytes(_make_manifest(frozen_v1))
        _g("add", ".")
        _g("commit", "-m", "initial freeze")
        _g("tag", BASE_FREEZE_TAG)

        targets = verify_tag_chain_and_working_tree(git_root=repo)
        assert "T2_3d" in targets

        # Valid append-only staged tag
        frozen_v2 = frozen_v1 + b"def T_T4_2 : Prop := True\n"
        (repo / FROZEN_LEAN_REL).write_bytes(frozen_v2)
        (repo / MANIFEST_REL).write_bytes(_make_manifest(frozen_v2))
        _g("add", ".")
        _g("commit", "-m", "staged freeze")
        _g("tag", "freeze/pitower-round-3-staged-t42")
        targets = verify_tag_chain_and_working_tree(git_root=repo)

        # Two-Keys commit binding pass
        audited_sha = git_commit_of_ref("HEAD", cwd=repo)
        m_sha = sha256_bytes((repo / MANIFEST_REL).read_bytes())
        for rel, fam in ((SIGNOFF_GEMINI_REL, "gemini"), (SIGNOFF_CLAUDE_REL, "claude")):
            (repo / rel).parent.mkdir(parents=True, exist_ok=True)
            (repo / rel).write_text(
                json.dumps(
                    {
                        "model_family": fam,
                        "audited_commit_sha": audited_sha,
                        "frozen_manifest_sha256": m_sha,
                        "verdict": "NO FLAW",
                        "artifact_checklist": ["checked all gates"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
        _g("add", SIGNOFF_GEMINI_REL, SIGNOFF_CLAUDE_REL)
        _g("commit", "-m", "two keys signoff")
        verify_final_mode_two_keys_and_completeness(targets, git_root=repo)

        # Tampering after Two Keys MUST fail
        (repo / COMPARATOR_REL).write_text('{"theorem_names": ["tampered"]}\n', encoding="utf-8")
        _g("add", COMPARATOR_REL)
        _g("commit", "-m", "post-signoff tamper")
        try:
            verify_final_mode_two_keys_and_completeness(targets, git_root=repo)
        except IntegrityFailure as exc:
            assert "Two-Keys invalidated" in str(exc)
        else:
            raise AssertionError("Expected IntegrityFailure on post-signoff tamper")

        # Non-prefix freeze edit MUST fail
        frozen_bad = b"-- prepended comment breaking prefix\n" + frozen_v2
        (repo / FROZEN_LEAN_REL).write_bytes(frozen_bad)
        (repo / MANIFEST_REL).write_bytes(_make_manifest(frozen_bad))
        _g("add", ".")
        _g("commit", "-m", "bad non-prefix freeze")
        _g("tag", "freeze/pitower-round-3-amend-1")
        try:
            verify_tag_chain_and_working_tree(git_root=repo)
        except IntegrityFailure as exc:
            assert "prefix extension" in str(exc)
        else:
            raise AssertionError("Expected IntegrityFailure on non-prefix freeze tag")

    print("[GATE 6 SELF-TEST PASS] Prefix tag-chain and commit-bound Two-Keys checks verified.")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify PiTower Round 3 O1 & Two-Keys integrity.")
    parser.add_argument("--mode", choices=["draft", "final"], help="Verification mode")
    parser.add_argument("--self-test", action="store_true", help="Run hermetic self-test")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return 0

    if not args.mode:
        parser.error("--mode <draft|final> is required unless --self-test is passed")

    try:
        wt_targets = verify_tag_chain_and_working_tree(git_root=GIT_ROOT)
        verify_gate5_proved_ids_and_comparator(wt_targets, git_root=GIT_ROOT)
        if args.mode == "final":
            verify_final_mode_two_keys_and_completeness(wt_targets, git_root=GIT_ROOT)
    except IntegrityFailure as exc:
        print(f"[GATE 6 FAIL ({args.mode})] {exc}", file=sys.stderr)
        return 1

    print(
        f"[GATE 6 PASS ({args.mode})] Freeze tag chain, hashes, Gate 5 manifest alignment"
        + (", Two Keys & end-of-round artifacts" if args.mode == "final" else "")
        + " verified."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
