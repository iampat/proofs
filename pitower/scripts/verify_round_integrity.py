"""Gate 6: Hardened O1 Freeze-Tag Chain, Two-Keys Commit Binding & Round Completeness Verifier.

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
CHALLENGE_LEAN_REL = "pitower/formal_lean/PiTower/ComparatorChallenge.lean"
SIGNOFF_GEMINI_REL = "pitower/contracts/signoff_gemini.json"
SIGNOFF_CLAUDE_REL = "pitower/contracts/signoff_claude.json"
DISCOVERY_REPORT_REL = "pitower/curriculum_memory/ROUND3_DISCOVERY_REPORT.md"
PURPOSES_R4_REL = "pitower/purposes_round4.md"
PARK_MEMO_REL = "pitower/curriculum_memory/ROUND3_PARK_MEMO.md"

BASE_FREEZE_TAG = "freeze/pitower-round-3"
FOLLOWUP_TAG_RE = re.compile(r"^freeze/pitower-round-3-(staged-[A-Za-z0-9_]+|amend-[0-9]+)$")
AMEND_TAG_RE = re.compile(r"^freeze/pitower-round-3-amend-[0-9]+$")
SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
SHA64_RE = re.compile(r"^[0-9a-f]{64}$")

PART1_HEADER_RE = re.compile(
    r"^# PART I — MATHEMATICAL PROBLEM, FRONTIER & GUARDRAILS$", re.MULTILINE
)
PART2_HEADER_RE = re.compile(
    r"^# PART II — DUAL-MODEL SWARM \+ CLAUDE FABLE 5\.2 PIPELINE & EXECUTION INSTRUCTIONS$",
    re.MULTILINE,
)

VALID_STATUSES = {"open", "proved", "refuted", "staged_freeze"}
VALID_TIERS = {"Bronze", "Silver", "Gold", "Breakthrough", "Reference"}
VALID_EVIDENCE_CLASSES = {"Lean kernel", "certified computation", "LLM-audited (unrefereed)"}
VALID_STR_NECESSITY = {"proved_witness", "open", "unconditional_no_nontrivial_hyp", "N/A"}
VALID_ITEM_NECESSITY = {"witness", "open", "not_applicable"}
ALLOWED_COMPARATOR_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


class IntegrityFailure(RuntimeError):
    """Raised when any Gate 6 integrity invariant fails."""


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def extract_purposes_part1_bytes(raw_bytes: bytes) -> bytes:
    """Extract canonical Part I bytes from `purposes_round3.md` with anti-spoofing checks."""
    text = raw_bytes.decode("utf-8").replace("\r\n", "\n")
    all_part1 = re.findall(r"^# PART I\b", text, flags=re.MULTILINE)
    all_part2 = re.findall(r"^# PART II\b", text, flags=re.MULTILINE)
    if len(all_part1) != 1 or len(all_part2) != 1:
        raise IntegrityFailure(
            f"purposes_round3.md must contain exactly one `# PART I` and one `# PART II` line (got {len(all_part1)}, {len(all_part2)})"
        )
    m1 = PART1_HEADER_RE.search(text)
    m2 = PART2_HEADER_RE.search(text)
    if m1 is None or m2 is None or m2.start() <= m1.start():
        raise IntegrityFailure(
            "purposes_round3.md missing exact line-anchored `# PART I` or `# PART II` headers in order"
        )
    preamble = text[: m1.start()]
    if len(preamble.encode("utf-8")) > 1000 or "<!--" in preamble or "-->" in text[m1.start() : m2.start()]:
        raise IntegrityFailure(
            "purposes_round3.md contains oversized preamble or HTML comment markers around Part I"
        )
    part1 = text[m1.start() : m2.start()].rstrip()
    if part1.endswith("---"):
        part1 = part1[:-3].rstrip()
    return (part1 + "\n").encode("utf-8")


def run_git(args: list[str], cwd: Path = GIT_ROOT) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", *args],
        cwd=str(cwd),
        capture_output=True,
        check=False,
    )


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
    return run_git(["merge-base", "--is-ancestor", anc, desc], cwd=cwd).returncode == 0


def load_strict_json_bytes(raw: bytes, label: str) -> dict[str, Any]:
    """Parse JSON rejecting NaN/Infinity AND duplicate object keys at every depth."""

    def _no_bad_const(val: str) -> Any:
        raise IntegrityFailure(f"{label} contains forbidden non-JSON constant `{val}`")

    def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise IntegrityFailure(f"{label} contains duplicate JSON key `{k}`")
            out[k] = v
        return out

    try:
        parsed = json.loads(
            raw.decode("utf-8"),
            parse_constant=_no_bad_const,
            object_pairs_hook=_no_duplicate_keys,
        )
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
    raw_tags = [t.strip() for t in proc.stdout.decode("utf-8").splitlines() if t.strip()]
    # Filter to exact `freeze/pitower-round-3` or `freeze/pitower-round-3-*` (avoid matching round-30!)
    tags = [t for t in raw_tags if t == tag_prefix or t.startswith(tag_prefix + "-")]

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

    def _ancestry_rank(t: str) -> tuple[int, int, str]:
        c = tag_commits[t]
        anc_count = sum(
            1 for _, other_c in tag_commits.items() if other_c != c and git_is_ancestor(other_c, c, cwd=cwd)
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


def _is_primary_entry(entry: dict[str, Any]) -> bool:
    return entry.get("primary") is True or entry.get("primary_target") is True


def _validate_necessity_field(nec: Any, tid: str, label: str) -> None:
    if isinstance(nec, str):
        if nec not in VALID_STR_NECESSITY:
            raise IntegrityFailure(f"{label} target `{tid}` has invalid necessity `{nec}`")
        return
    if isinstance(nec, list):
        for item in nec:
            if not isinstance(item, dict):
                raise IntegrityFailure(f"{label} target `{tid}` necessity item must be an object")
            kind = item.get("necessity")
            if kind not in VALID_ITEM_NECESSITY:
                raise IntegrityFailure(
                    f"{label} target `{tid}` necessity item has invalid kind `{kind}`"
                )
            if kind == "witness" and not isinstance(item.get("witness"), str):
                raise IntegrityFailure(
                    f"{label} target `{tid}` necessity witness item missing `witness` name"
                )
            if kind == "open":
                cit = item.get("citation")
                if not isinstance(cit, str) or len(cit.strip()) < 10:
                    raise IntegrityFailure(
                        f"{label} target `{tid}` open necessity item missing substantive `citation`"
                    )
        return
    raise IntegrityFailure(f"{label} target `{tid}` missing valid `necessity` field")


def validate_manifest_dict(
    manifest: dict[str, Any], label: str
) -> tuple[dict[str, str], dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    hashes = manifest.get("hashes")
    if not isinstance(hashes, dict):
        raise IntegrityFailure(f"{label} missing `hashes` object")

    norm_hashes: dict[str, str] = {}
    for hkey in (
        "frozen_lean_sha256",
        "lean_toolchain_sha256",
        "lake_manifest_sha256",
        "purposes_part1_sha256",
    ):
        hval = hashes.get(hkey)
        if not isinstance(hval, str) or not SHA64_RE.match(hval):
            raise IntegrityFailure(f"{label} `hashes.{hkey}` missing or invalid SHA-256")
        norm_hashes[hkey] = hval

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

        tier = entry.get("tier")
        if tier not in VALID_TIERS:
            raise IntegrityFailure(f"{label} target `{tid}` has invalid tier `{tier}`")

        status = entry.get("status")
        if status not in VALID_STATUSES:
            raise IntegrityFailure(f"{label} target `{tid}` has invalid status `{status}`")

        ev_class = entry.get("evidence_class")
        if ev_class not in VALID_EVIDENCE_CLASSES:
            raise IntegrityFailure(
                f"{label} target `{tid}` has invalid evidence_class `{ev_class}`"
            )

        _validate_necessity_field(entry.get("necessity"), tid, label)
        if entry.get("necessity") == "open" and not entry.get("necessity_citation"):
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

        if _is_primary_entry(entry):
            primary_ids.append(tid)

        by_id[tid] = entry

    if primary_ids != ["T2_3d"]:
        raise IntegrityFailure(
            f"{label} must mark exactly `T2_3d` as primary target (got {primary_ids})"
        )
    if by_id["T2_3d"]["evidence_class"] != "Lean kernel" or by_id["T2_3d"]["tier"] != "Breakthrough":
        raise IntegrityFailure(
            f"{label} primary target `T2_3d` MUST retain `evidence_class == \"Lean kernel\"` and `tier == \"Breakthrough\"`"
        )

    wit_by_name: dict[str, dict[str, Any]] = {}
    if "o3_witnesses" in manifest:
        wlist = manifest["o3_witnesses"]
        if not isinstance(wlist, list):
            raise IntegrityFailure(f"{label} `o3_witnesses` must be a list")
        for w in wlist:
            if not isinstance(w, dict):
                raise IntegrityFailure(f"{label} o3_witness entry must be an object")
            wname = w.get("name")
            if not isinstance(wname, str) or not re.match(r"^W_[A-Za-z0-9_]+$", wname):
                raise IntegrityFailure(f"{label} invalid o3_witness name `{wname}`")
            if wname in wit_by_name:
                raise IntegrityFailure(f"{label} duplicate o3_witness `{wname}`")
            if w.get("status") not in {"open", "proved"}:
                raise IntegrityFailure(f"{label} invalid status on o3_witness `{wname}`")
            if w.get("status") == "proved":
                wpsym = w.get("proof_symbol")
                if wpsym is not None and (not isinstance(wpsym, str) or not wpsym.strip()):
                    raise IntegrityFailure(
                        f"{label} proved o3_witness `{wname}` has invalid `proof_symbol`"
                    )
            wit_by_name[wname] = w

    # S7: Every `"witness"` necessity reference MUST resolve in `o3_witnesses`,
    # and if the target has `status == "proved"`, every referenced witness MUST also be `"proved"`.
    for tid, entry in by_id.items():
        nec = entry.get("necessity")
        if isinstance(nec, list):
            for item in nec:
                if item.get("necessity") == "witness":
                    wname = item["witness"]
                    if wname not in wit_by_name:
                        raise IntegrityFailure(
                            f"{label} target `{tid}` references missing o3_witness `{wname}`"
                        )
                    if entry["status"] == "proved" and wit_by_name[wname].get("status") != "proved":
                        raise IntegrityFailure(
                            f"{label} O3 VIOLATION: target `{tid}` is `proved`, but required witness `{wname}` has status `{wit_by_name[wname].get('status')}`"
                        )

    return norm_hashes, by_id, wit_by_name


def _enforce_target_evolution(
    old_targets: dict[str, dict[str, Any]],
    new_targets: dict[str, dict[str, Any]],
    ctx_label: str,
) -> None:
    for old_id, old_entry in old_targets.items():
        if old_id not in new_targets:
            raise IntegrityFailure(f"O1 VIOLATION ({ctx_label}): Frozen target `{old_id}` was deleted")
        new_entry = new_targets[old_id]
        for imm_key in ("tier", "evidence_class", "expected_novelty_tag", "external_human_gate"):
            if old_entry.get(imm_key) != new_entry.get(imm_key):
                raise IntegrityFailure(
                    f"O1 VIOLATION ({ctx_label}): Target `{old_id}` mutated immutable field `{imm_key}` "
                    f"({old_entry.get(imm_key)!r} -> {new_entry.get(imm_key)!r})"
                )
        if _is_primary_entry(old_entry) != _is_primary_entry(new_entry):
            raise IntegrityFailure(
                f"O1 VIOLATION ({ctx_label}): Target `{old_id}` mutated primary status"
            )
        old_st = old_entry["status"]
        new_st = new_entry["status"]
        if old_st == "refuted" and new_st != "refuted":
            raise IntegrityFailure(
                f"O1 VIOLATION ({ctx_label}): Refuted target `{old_id}` changed status to `{new_st}`"
            )
        if old_st in {"open", "proved"} and new_st == "staged_freeze":
            raise IntegrityFailure(
                f"O1 VIOLATION ({ctx_label}): Frozen target `{old_id}` demoted from `{old_st}` to `staged_freeze`"
            )
        if old_st == "proved" and new_st != "proved":
            raise IntegrityFailure(
                f"O1 VIOLATION ({ctx_label}): Proved target `{old_id}` regressed to `{new_st}`"
            )
        # S9: Once a target leaves `staged_freeze`, its `lean_def`, `frozen_check_name`, and frozen
        # `necessity` items are immutable (new items may only be appended, never deleted or weakened).
        if old_st != "staged_freeze":
            for imm_lean_key in ("lean_def", "frozen_check_name"):
                if old_entry.get(imm_lean_key) != new_entry.get(imm_lean_key):
                    raise IntegrityFailure(
                        f"O1 VIOLATION ({ctx_label}): Target `{old_id}` mutated `{imm_lean_key}`"
                    )
            old_nec = old_entry.get("necessity")
            new_nec = new_entry.get("necessity")
            if isinstance(old_nec, list):
                if (
                    not isinstance(new_nec, list)
                    or len(new_nec) < len(old_nec)
                    or new_nec[: len(old_nec)] != old_nec
                ):
                    raise IntegrityFailure(
                        f"O1/O3 VIOLATION ({ctx_label}): Target `{old_id}` deleted or weakened frozen `necessity` obligations"
                    )
            elif old_nec != new_nec:
                raise IntegrityFailure(
                    f"O1/O3 VIOLATION ({ctx_label}): Target `{old_id}` mutated frozen `necessity` field"
                )


def _enforce_witness_evolution(
    old_wits: dict[str, dict[str, Any]],
    new_wits: dict[str, dict[str, Any]],
    ctx_label: str,
) -> None:
    """S8: Frozen `o3_witnesses` entries are append-only and cannot be deleted or weakened."""
    for wname, old_w in old_wits.items():
        if wname not in new_wits:
            raise IntegrityFailure(
                f"O3 VIOLATION ({ctx_label}): Frozen witness `{wname}` was deleted"
            )
        new_w = new_wits[wname]
        for imm_wkey in ("lean_def", "target", "hypothesis", "level"):
            if old_w.get(imm_wkey) != new_w.get(imm_wkey):
                raise IntegrityFailure(
                    f"O3 VIOLATION ({ctx_label}): Witness `{wname}` mutated immutable field `{imm_wkey}`"
                )
        if old_w.get("status") == "proved" and new_w.get("status") != "proved":
            raise IntegrityFailure(
                f"O3 VIOLATION ({ctx_label}): Proved witness `{wname}` regressed to `{new_w.get('status')}`"
            )


def verify_tag_chain_and_working_tree(
    git_root: Path = GIT_ROOT,
) -> dict[str, dict[str, Any]]:
    ordered_tags = get_ordered_freeze_tags(cwd=git_root)

    base_immut_hashes: dict[str, str] | None = None
    prev_frozen_bytes: bytes | None = None
    prev_targets: dict[str, dict[str, Any]] | None = None
    prev_wits: dict[str, dict[str, Any]] | None = None

    for tag in ordered_tags:
        frozen_b = git_cat_file_at_ref(tag, FROZEN_LEAN_REL, cwd=git_root)
        toolchain_b = git_cat_file_at_ref(tag, TOOLCHAIN_REL, cwd=git_root)
        lake_b = git_cat_file_at_ref(tag, LAKE_MANIFEST_REL, cwd=git_root)
        purposes_b = git_cat_file_at_ref(tag, PURPOSES_REL, cwd=git_root)
        manifest_b = git_cat_file_at_ref(tag, MANIFEST_REL, cwd=git_root)

        manifest = load_strict_json_bytes(manifest_b, f"{tag}:{MANIFEST_REL}")
        hashes, curr_targets, curr_wits = validate_manifest_dict(manifest, f"{tag}:{MANIFEST_REL}")

        if hashes["frozen_lean_sha256"] != sha256_bytes(frozen_b):
            raise IntegrityFailure(f"FrozenRound3.lean SHA-256 mismatch at tag `{tag}`")
        if hashes["lean_toolchain_sha256"] != sha256_bytes(toolchain_b):
            raise IntegrityFailure(f"lean-toolchain SHA-256 mismatch at tag `{tag}`")
        if hashes["lake_manifest_sha256"] != sha256_bytes(lake_b):
            raise IntegrityFailure(f"lake-manifest.json SHA-256 mismatch at tag `{tag}`")
        if hashes["purposes_part1_sha256"] != sha256_bytes(extract_purposes_part1_bytes(purposes_b)):
            raise IntegrityFailure(f"purposes_round3.md Part I SHA-256 mismatch at tag `{tag}`")

        if base_immut_hashes is None:
            base_immut_hashes = {
                "lean_toolchain_sha256": hashes["lean_toolchain_sha256"],
                "lake_manifest_sha256": hashes["lake_manifest_sha256"],
                "purposes_part1_sha256": hashes["purposes_part1_sha256"],
            }
        else:
            for ikey, expected_sha in base_immut_hashes.items():
                if hashes[ikey] != expected_sha:
                    raise IntegrityFailure(
                        f"O1 VIOLATION: `{ikey}` drifted at follow-up tag `{tag}` relative to `{BASE_FREEZE_TAG}`"
                    )

        if prev_frozen_bytes is not None:
            if not frozen_b.startswith(prev_frozen_bytes):
                raise IntegrityFailure(
                    f"O1 VIOLATION: FrozenRound3.lean at `{tag}` is NOT a byte-for-byte prefix extension of previous freeze tag"
                )
        if prev_targets is not None:
            _enforce_target_evolution(prev_targets, curr_targets, f"tag {tag}")
        if prev_wits is not None:
            _enforce_witness_evolution(prev_wits, curr_wits, f"tag {tag}")

        prev_frozen_bytes = frozen_b
        prev_targets = curr_targets
        prev_wits = curr_wits

    assert prev_frozen_bytes is not None
    assert prev_targets is not None
    assert prev_wits is not None
    assert base_immut_hashes is not None

    # Verify working tree against latest freeze tag AND base immutable hashes
    wt_frozen_b = (git_root / FROZEN_LEAN_REL).read_bytes()
    if wt_frozen_b != prev_frozen_bytes:
        raise IntegrityFailure(
            f"Working-tree `{FROZEN_LEAN_REL}` differs from latest freeze tag `{ordered_tags[-1]}` "
            "(any statement addition requires a new append-only freeze tag)"
        )

    wt_manifest_b = (git_root / MANIFEST_REL).read_bytes()
    wt_manifest = load_strict_json_bytes(wt_manifest_b, MANIFEST_REL)
    wt_hashes, wt_targets, wt_witnesses = validate_manifest_dict(wt_manifest, MANIFEST_REL)

    wt_toolchain_b = (git_root / TOOLCHAIN_REL).read_bytes()
    wt_lake_b = (git_root / LAKE_MANIFEST_REL).read_bytes()
    wt_purposes_b = (git_root / PURPOSES_REL).read_bytes()

    if wt_hashes["frozen_lean_sha256"] != sha256_bytes(wt_frozen_b):
        raise IntegrityFailure("Working-tree FrozenRound3.lean does not match frozen_round3.json hash")
    if sha256_bytes(wt_toolchain_b) != base_immut_hashes["lean_toolchain_sha256"] or (
        wt_hashes["lean_toolchain_sha256"] != base_immut_hashes["lean_toolchain_sha256"]
    ):
        raise IntegrityFailure("Working-tree lean-toolchain drifted after Phase 0 O1 freeze")
    if sha256_bytes(wt_lake_b) != base_immut_hashes["lake_manifest_sha256"] or (
        wt_hashes["lake_manifest_sha256"] != base_immut_hashes["lake_manifest_sha256"]
    ):
        raise IntegrityFailure("Working-tree lake-manifest.json drifted after Phase 0 O1 freeze")
    if sha256_bytes(extract_purposes_part1_bytes(wt_purposes_b)) != base_immut_hashes["purposes_part1_sha256"] or (
        wt_hashes["purposes_part1_sha256"] != base_immut_hashes["purposes_part1_sha256"]
    ):
        raise IntegrityFailure("Working-tree purposes_round3.md Part I drifted after Phase 0 O1 freeze")

    _enforce_target_evolution(prev_targets, wt_targets, "working tree")
    _enforce_witness_evolution(prev_wits, wt_witnesses, "working tree")

    pitower_resolved = (git_root / "pitower").resolve()
    has_amend_tag = any(AMEND_TAG_RE.match(t) for t in ordered_tags)
    for tid, entry in wt_targets.items():
        if entry["status"] == "refuted":
            raw_ce = entry["counterexample_artifact"]
            if Path(raw_ce).is_absolute():
                raise IntegrityFailure(
                    f"Refuted target `{tid}` `counterexample_artifact` must be a relative path inside `pitower/`"
                )
            ce_path = (git_root / "pitower" / raw_ce).resolve()
            if not ce_path.is_relative_to(pitower_resolved) or not ce_path.is_file():
                raise IntegrityFailure(
                    f"Refuted target `{tid}` counterexample artifact invalid or outside `pitower/`: {raw_ce}"
                )
            rel_to_git = str(ce_path.relative_to(git_root.resolve()))
            if run_git(["ls-files", "--error-unmatch", rel_to_git], cwd=git_root).returncode != 0:
                raise IntegrityFailure(
                    f"Refuted target `{tid}` counterexample artifact `{rel_to_git}` must be tracked in git"
                )
            if f"{tid}_v2" not in wt_targets:
                raise IntegrityFailure(
                    f"Refuted target `{tid}` must append replacement target `{tid}_v2` in frozen_round3.json"
                )
            if not has_amend_tag:
                raise IntegrityFailure(
                    f"Refuted target `{tid}` requires an append-only `freeze/pitower-round-3-amend-<k>` tag"
                )

    return wt_targets


def validate_comparator_config(
    expected_lean_proved: list[str],
    git_root: Path = GIT_ROOT,
    expected_r4_lean_proved: list[str] | None = None,
    expected_r5_lean_proved: list[str] | None = None,
) -> None:
    comp_path = git_root / COMPARATOR_REL
    if not comp_path.exists():
        raise IntegrityFailure(f"Missing `{COMPARATOR_REL}`")
    comp = load_strict_json_bytes(comp_path.read_bytes(), COMPARATOR_REL)

    if comp.get("challenge_module") != "PiTower.ComparatorChallenge":
        raise IntegrityFailure(
            f"`{COMPARATOR_REL}` `challenge_module` must be exact `\"PiTower.ComparatorChallenge\"`"
        )
    if comp.get("solution_module") != "PiTower":
        raise IntegrityFailure(f"`{COMPARATOR_REL}` `solution_module` must be exact `\"PiTower\"`")
    if comp.get("definition_names", []) != []:
        raise IntegrityFailure(f"`{COMPARATOR_REL}` `definition_names` must be `[]`")

    perm_ax = comp.get("permitted_axioms")
    if not isinstance(perm_ax, list) or not perm_ax or not set(perm_ax).issubset(ALLOWED_COMPARATOR_AXIOMS):
        raise IntegrityFailure(
            f"`{COMPARATOR_REL}` `permitted_axioms` must be a non-empty subset of {sorted(ALLOWED_COMPARATOR_AXIOMS)}"
        )

    thm_names = comp.get("theorem_names")
    if not isinstance(thm_names, list) or not all(isinstance(x, str) for x in thm_names):
        raise IntegrityFailure(f"`{COMPARATOR_REL}` `theorem_names` must be a list of strings")

    for tid in expected_lean_proved:
        exact_name = f"PiTower.FrozenRound3.frozen_{tid}"
        if exact_name not in thm_names:
            raise IntegrityFailure(
                f"Proved Lean target `{tid}` missing exact `{exact_name}` in `{COMPARATOR_REL}` theorem_names"
            )

    if expected_r4_lean_proved is not None:
        for tid in expected_r4_lean_proved:
            exact_name = f"PiTower.FrozenRound4.frozen_{tid}"
            if exact_name not in thm_names:
                raise IntegrityFailure(
                    f"Proved R4 Lean target `{tid}` missing exact `{exact_name}` in `{COMPARATOR_REL}` theorem_names"
                )

    if expected_r5_lean_proved is not None:
        for tid in expected_r5_lean_proved:
            exact_name = f"PiTower.FrozenRound5.frozen_{tid}"
            if exact_name not in thm_names:
                raise IntegrityFailure(
                    f"Proved R5 Lean target `{tid}` missing exact `{exact_name}` in `{COMPARATOR_REL}` theorem_names"
                )

    chal_path = git_root / CHALLENGE_LEAN_REL
    if not chal_path.exists():
        raise IntegrityFailure(f"Missing `{CHALLENGE_LEAN_REL}`")
    chal_text = chal_path.read_text(encoding="utf-8")
    for line in chal_text.splitlines():
        stripped = line.strip()
        if stripped.startswith("import "):
            imp_mod = stripped[len("import ") :].strip()
            if imp_mod not in {
                "PiTower.Verified.Defs",
                "PiTower.Verified.MinimalHypotheses",
                "PiTower.Verified.FrozenRound3",
                "PiTower.Verified.FrozenRound4",
                "PiTower.Verified.FrozenRound5",
            }:
                raise IntegrityFailure(
                    f"`{CHALLENGE_LEAN_REL}` has unauthorized import `{imp_mod}` (must never import proof modules)"
                )


def verify_round4_freeze_and_manifest(
    git_root: Path = GIT_ROOT,
) -> tuple[list[str], list[str]] | None:
    """When `pitower/contracts/frozen_round4.json` exists, verify `freeze/pitower-round-4` O1 hashes and evolution."""
    r4_manifest_rel = "pitower/contracts/frozen_round4.json"
    r4_frozen_rel = "pitower/formal_lean/PiTower/Verified/FrozenRound4.lean"
    r4_manifest_path = git_root / r4_manifest_rel
    if not r4_manifest_path.is_file():
        return None

    r4_tag = "freeze/pitower-round-4"
    tag_sha = git_commit_of_ref(r4_tag, cwd=git_root)
    head_sha = git_commit_of_ref("HEAD", cwd=git_root)
    if not git_is_ancestor(tag_sha, head_sha, cwd=git_root):
        raise IntegrityFailure(f"Round 4 freeze tag `{r4_tag}` ({tag_sha[:12]}) is NOT an ancestor of HEAD")

    tag_frozen_b = git_cat_file_at_ref(r4_tag, r4_frozen_rel, cwd=git_root)
    wt_frozen_b = (git_root / r4_frozen_rel).read_bytes()
    if wt_frozen_b != tag_frozen_b:
        raise IntegrityFailure(
            f"Working-tree `{r4_frozen_rel}` drifted from `{r4_tag}` (O1 violation)"
        )

    r4_doc = load_strict_json_bytes(r4_manifest_path.read_bytes(), r4_manifest_rel)
    hashes = r4_doc.get("hashes", {})
    if hashes.get("frozen_lean_sha256") != sha256_bytes(wt_frozen_b):
        raise IntegrityFailure("FrozenRound4.lean SHA-256 mismatch against frozen_round4.json")
    if hashes.get("lean_toolchain_sha256") != sha256_bytes((git_root / TOOLCHAIN_REL).read_bytes()):
        raise IntegrityFailure("lean-toolchain SHA-256 mismatch against frozen_round4.json")
    if hashes.get("lake_manifest_sha256") != sha256_bytes((git_root / LAKE_MANIFEST_REL).read_bytes()):
        raise IntegrityFailure("lake-manifest.json SHA-256 mismatch against frozen_round4.json")

    proved_ids = sorted(
        t["id"]
        for t in r4_doc.get("targets", [])
        if t.get("status") == "proved" and t.get("evidence_class") == "Lean kernel"
    )
    proved_wits = sorted(
        w["name"] for w in r4_doc.get("o3_witnesses", []) if w.get("status") == "proved"
    )
    return proved_ids, proved_wits


def extract_generic_purposes_part1_bytes(raw_bytes: bytes, label: str) -> bytes:
    """Extract canonical Part I bytes from `purposes_round{N}.md` (`N >= 4`) with anti-spoofing checks."""
    text = raw_bytes.decode("utf-8").replace("\r\n", "\n")
    m1_list = list(re.finditer(r"^# PART I\b[^\n]*$", text, flags=re.MULTILINE))
    m2_list = list(re.finditer(r"^# PART II\b[^\n]*$", text, flags=re.MULTILINE))
    if len(m1_list) != 1 or len(m2_list) != 1 or m2_list[0].start() <= m1_list[0].start():
        raise IntegrityFailure(
            f"{label} must contain exactly one `# PART I` followed by `# PART II` line"
        )
    preamble = text[: m1_list[0].start()]
    if len(preamble.encode("utf-8")) > 1000 or "<!--" in preamble or "-->" in text[m1_list[0].start() : m2_list[0].start()]:
        raise IntegrityFailure(f"{label} contains oversized preamble or HTML comment markers around Part I")
    part1 = text[m1_list[0].start() : m2_list[0].start()].rstrip()
    if part1.endswith("---"):
        part1 = part1[:-3].rstrip()
    return (part1 + "\n").encode("utf-8")


def verify_round5_freeze_and_manifest(
    git_root: Path = GIT_ROOT,
) -> tuple[list[str], list[str], dict[str, dict[str, Any]]] | None:
    """When `pitower/contracts/frozen_round5.json` exists, verify `freeze/pitower-round-5` O1 hashes and monotonic evolution."""
    r5_manifest_rel = "pitower/contracts/frozen_round5.json"
    r5_frozen_rel = "pitower/formal_lean/PiTower/Verified/FrozenRound5.lean"
    r5_purposes_rel = "pitower/purposes_round5.md"
    r5_manifest_path = git_root / r5_manifest_rel
    if not r5_manifest_path.is_file():
        return None

    r5_tag = "freeze/pitower-round-5"
    tag_sha = git_commit_of_ref(r5_tag, cwd=git_root)
    head_sha = git_commit_of_ref("HEAD", cwd=git_root)
    if not git_is_ancestor(tag_sha, head_sha, cwd=git_root):
        raise IntegrityFailure(f"Round 5 freeze tag `{r5_tag}` ({tag_sha[:12]}) is NOT an ancestor of HEAD")

    tag_frozen_b = git_cat_file_at_ref(r5_tag, r5_frozen_rel, cwd=git_root)
    wt_frozen_b = (git_root / r5_frozen_rel).read_bytes()
    if wt_frozen_b != tag_frozen_b:
        raise IntegrityFailure(
            f"Working-tree `{r5_frozen_rel}` drifted from `{r5_tag}` (O1 violation)"
        )

    tag_manifest_doc = load_strict_json_bytes(
        git_cat_file_at_ref(r5_tag, r5_manifest_rel, cwd=git_root), f"{r5_tag}:{r5_manifest_rel}"
    )
    r5_doc = load_strict_json_bytes(r5_manifest_path.read_bytes(), r5_manifest_rel)
    hashes = r5_doc.get("hashes", {})
    if hashes.get("frozen_lean_sha256") != sha256_bytes(wt_frozen_b):
        raise IntegrityFailure("FrozenRound5.lean SHA-256 mismatch against frozen_round5.json")
    if hashes.get("lean_toolchain_sha256") != sha256_bytes((git_root / TOOLCHAIN_REL).read_bytes()):
        raise IntegrityFailure("lean-toolchain SHA-256 mismatch against frozen_round5.json")
    if hashes.get("lake_manifest_sha256") != sha256_bytes((git_root / LAKE_MANIFEST_REL).read_bytes()):
        raise IntegrityFailure("lake-manifest.json SHA-256 mismatch against frozen_round5.json")
    wt_p5_part1_sha = sha256_bytes(
        extract_generic_purposes_part1_bytes((git_root / r5_purposes_rel).read_bytes(), r5_purposes_rel)
    )
    if hashes.get("purposes_part1_sha256") != wt_p5_part1_sha:
        raise IntegrityFailure("purposes_round5.md Part I SHA-256 mismatch against frozen_round5.json")

    tag_targets = {t["id"]: t for t in tag_manifest_doc.get("targets", [])}
    wt_r5_targets = {t["id"]: t for t in r5_doc.get("targets", [])}
    for tid, t_old in tag_targets.items():
        if tid not in wt_r5_targets:
            raise IntegrityFailure(f"O1 VIOLATION: frozen R5 target `{tid}` deleted from `{r5_manifest_rel}`")
        t_new = wt_r5_targets[tid]
        if t_old.get("lean_def") != t_new.get("lean_def"):
            raise IntegrityFailure(f"O1 VIOLATION: frozen R5 target `{tid}` changed `lean_def`")
        if t_old.get("status") == "proved" and t_new.get("status") != "proved":
            raise IntegrityFailure(f"O1 VIOLATION: proved R5 target `{tid}` regressed from `proved`")

    tag_wits = {w["name"]: w for w in tag_manifest_doc.get("o3_witnesses", [])}
    wt_r5_wits = {w["name"]: w for w in r5_doc.get("o3_witnesses", [])}
    for wname, w_old in tag_wits.items():
        if wname not in wt_r5_wits:
            raise IntegrityFailure(f"O3 VIOLATION: frozen R5 witness `{wname}` deleted from `{r5_manifest_rel}`")
        if w_old.get("status") == "proved" and wt_r5_wits[wname].get("status") != "proved":
            raise IntegrityFailure(f"O3 VIOLATION: proved R5 witness `{wname}` regressed from `proved`")

    proved_ids = sorted(
        t["id"]
        for t in r5_doc.get("targets", [])
        if t.get("status") == "proved" and t.get("evidence_class") == "Lean kernel"
    )
    proved_wits = sorted(
        w["name"] for w in r5_doc.get("o3_witnesses", []) if w.get("status") == "proved"
    )
    return proved_ids, proved_wits, wt_r5_targets


def verify_gate5_proved_ids_and_comparator(
    wt_targets: dict[str, dict[str, Any]],
    git_root: Path = GIT_ROOT,
) -> None:
    expected_lean_proved = sorted(
        tid
        for tid, entry in wt_targets.items()
        if entry["status"] == "proved" and entry["evidence_class"] == "Lean kernel"
    )
    wt_manifest_path = git_root / MANIFEST_REL
    wt_witnesses: dict[str, dict[str, Any]] = {}
    if wt_manifest_path.is_file():
        _, _, wt_witnesses = validate_manifest_dict(
            load_strict_json_bytes(wt_manifest_path.read_bytes(), MANIFEST_REL), MANIFEST_REL
        )
    expected_wit_proved = sorted(
        wname for wname, w in wt_witnesses.items() if w.get("status") == "proved"
    )
    r4_expected = verify_round4_freeze_and_manifest(git_root=git_root)
    r5_expected = verify_round5_freeze_and_manifest(git_root=git_root)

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

    proved_marker = "GATE5_VERIFIED_PROVED_IDS_JSON="
    wit_marker = "GATE5_VERIFIED_WITNESSES_JSON="
    r4_proved_marker = "GATE5_VERIFIED_R4_PROVED_IDS_JSON="
    r4_wit_marker = "GATE5_VERIFIED_R4_WITNESSES_JSON="
    r5_proved_marker = "GATE5_VERIFIED_R5_PROVED_IDS_JSON="
    r5_wit_marker = "GATE5_VERIFIED_R5_WITNESSES_JSON="
    matched_proved: str | None = None
    matched_wits: str | None = None
    matched_r4_proved: str | None = None
    matched_r4_wits: str | None = None
    matched_r5_proved: str | None = None
    matched_r5_wits: str | None = None
    for line in proc.stdout.splitlines():
        if line.startswith(proved_marker):
            matched_proved = line[len(proved_marker) :].strip()
        elif line.startswith(wit_marker):
            matched_wits = line[len(wit_marker) :].strip()
        elif line.startswith(r4_proved_marker):
            matched_r4_proved = line[len(r4_proved_marker) :].strip()
        elif line.startswith(r4_wit_marker):
            matched_r4_wits = line[len(r4_wit_marker) :].strip()
        elif line.startswith(r5_proved_marker):
            matched_r5_proved = line[len(r5_proved_marker) :].strip()
        elif line.startswith(r5_wit_marker):
            matched_r5_wits = line[len(r5_wit_marker) :].strip()

    if matched_proved is None:
        raise IntegrityFailure("Gate 5 output missing `GATE5_VERIFIED_PROVED_IDS_JSON=` line")
    gate5_ids = sorted(json.loads(matched_proved))
    if gate5_ids != expected_lean_proved:
        raise IntegrityFailure(
            f"Manifest `proved` Lean IDs {expected_lean_proved} != Gate 5 verified IDs {gate5_ids}"
        )

    if matched_wits is None:
        raise IntegrityFailure("Gate 5 output missing `GATE5_VERIFIED_WITNESSES_JSON=` line")
    gate5_wits = sorted(json.loads(matched_wits))
    if gate5_wits != expected_wit_proved:
        raise IntegrityFailure(
            f"Manifest `proved` O3 witnesses {expected_wit_proved} != Gate 5 verified witnesses {gate5_wits}"
        )

    expected_r4_ids: list[str] | None = None
    if r4_expected is not None:
        expected_r4_ids, expected_r4_wits = r4_expected
        if matched_r4_proved is None or matched_r4_wits is None:
            raise IntegrityFailure("Gate 5 output missing Round 4 markers")
        if sorted(json.loads(matched_r4_proved)) != expected_r4_ids:
            raise IntegrityFailure(
                f"R4 manifest `proved` IDs {expected_r4_ids} != Gate 5 R4 verified IDs {sorted(json.loads(matched_r4_proved))}"
            )
        if sorted(json.loads(matched_r4_wits)) != expected_r4_wits:
            raise IntegrityFailure(
                f"R4 manifest `proved` witnesses {expected_r4_wits} != Gate 5 R4 verified witnesses {sorted(json.loads(matched_r4_wits))}"
            )

    expected_r5_ids: list[str] | None = None
    if r5_expected is not None:
        expected_r5_ids, expected_r5_wits, _ = r5_expected
        if matched_r5_proved is None or matched_r5_wits is None:
            raise IntegrityFailure("Gate 5 output missing Round 5 markers")
        if sorted(json.loads(matched_r5_proved)) != expected_r5_ids:
            raise IntegrityFailure(
                f"R5 manifest `proved` IDs {expected_r5_ids} != Gate 5 R5 verified IDs {sorted(json.loads(matched_r5_proved))}"
            )
        if sorted(json.loads(matched_r5_wits)) != expected_r5_wits:
            raise IntegrityFailure(
                f"R5 manifest `proved` witnesses {expected_r5_wits} != Gate 5 R5 verified witnesses {sorted(json.loads(matched_r5_wits))}"
            )

    validate_comparator_config(
        expected_lean_proved,
        git_root=git_root,
        expected_r4_lean_proved=expected_r4_ids,
        expected_r5_lean_proved=expected_r5_ids,
    )


def verify_final_mode_two_keys_and_completeness(
    wt_targets: dict[str, dict[str, Any]], git_root: Path = GIT_ROOT
) -> None:
    # Hardened clean-tree check (immune to status.showUntrackedFiles=no and --skip-worktree / --assume-unchanged)
    status_proc = run_git(["status", "--porcelain", "--untracked-files=all"], cwd=git_root)
    if status_proc.returncode != 0:
        raise IntegrityFailure("Failed to inspect `git status --porcelain --untracked-files=all`")
    dirty_lines = [ln for ln in status_proc.stdout.decode("utf-8").splitlines() if ln.strip()]
    if dirty_lines:
        raise IntegrityFailure(
            f"`--mode final` requires a completely clean git working tree; found changes: {dirty_lines}"
        )

    ls_proc = run_git(["ls-files", "-v"], cwd=git_root)
    if ls_proc.returncode != 0:
        raise IntegrityFailure("Failed to inspect `git ls-files -v`")
    flagged = [
        ln
        for ln in ls_proc.stdout.decode("utf-8").splitlines()
        if ln and ln[0] in {"S", "s", "h", "m", "C"}
    ]
    if flagged:
        raise IntegrityFailure(
            f"`--mode final` forbids `--skip-worktree` / `--assume-unchanged` index flags: {flagged[:5]}"
        )

    r5_manifest_rel = "pitower/contracts/frozen_round5.json"
    active_manifest_rel = r5_manifest_rel if (git_root / r5_manifest_rel).is_file() else MANIFEST_REL
    manifest_sha = sha256_bytes((git_root / active_manifest_rel).read_bytes())

    gem_path = git_root / SIGNOFF_GEMINI_REL
    cla_path = git_root / SIGNOFF_CLAUDE_REL
    present_signoffs: list[tuple[str, dict[str, Any], str, str]] = []
    if gem_path.exists():
        present_signoffs.append(
            (SIGNOFF_GEMINI_REL, load_strict_json_bytes(gem_path.read_bytes(), SIGNOFF_GEMINI_REL), "gemini", "gemini-")
        )
    if cla_path.exists():
        present_signoffs.append(
            (SIGNOFF_CLAUDE_REL, load_strict_json_bytes(cla_path.read_bytes(), SIGNOFF_CLAUDE_REL), "claude", "claude-")
        )
    if not present_signoffs:
        raise IntegrityFailure(
            f"`--mode final` requires at least one commit-bound sign-off file (`{SIGNOFF_GEMINI_REL}` or `{SIGNOFF_CLAUDE_REL}`)"
        )

    current_manifest_signoffs: list[tuple[str, dict[str, Any]]] = []
    for label, doc, expected_family, model_prefix in present_signoffs:
        if doc.get("model_family") != expected_family:
            raise IntegrityFailure(
                f"{label} `model_family` must be `{expected_family}` (got {doc.get('model_family')!r})"
            )
        mid = doc.get("model_id")
        if mid is not None and (not isinstance(mid, str) or not mid.startswith(model_prefix)):
            raise IntegrityFailure(
                f"{label} `model_id` must start with `{model_prefix}` (got {mid!r})"
            )
        if doc.get("verdict") != "NO FLAW":
            raise IntegrityFailure(
                f"{label} `verdict` must be `\"NO FLAW\"` (got {doc.get('verdict')!r})"
            )
        sha = doc.get("audited_commit_sha")
        if not isinstance(sha, str) or not SHA40_RE.match(sha):
            raise IntegrityFailure(f"{label} `audited_commit_sha` must be a 40-char lowercase hex SHA")
        fm_sha = doc.get("frozen_manifest_sha256")
        if not isinstance(fm_sha, str) or not SHA64_RE.match(fm_sha):
            raise IntegrityFailure(f"{label} `frozen_manifest_sha256` must be a 64-char hex SHA-256")
        checklist = doc.get("artifact_checklist")
        if not isinstance(checklist, list) or len(checklist) == 0:
            raise IntegrityFailure(f"{label} `artifact_checklist` must be a non-empty list")
        if fm_sha == manifest_sha:
            current_manifest_signoffs.append((label, doc))

    if not current_manifest_signoffs:
        raise IntegrityFailure(
            f"`--mode final` requires at least one sign-off file matching current `{active_manifest_rel}` SHA-256 ({manifest_sha})"
        )

    audited_shas = {doc["audited_commit_sha"] for _, doc in current_manifest_signoffs}
    if len(audited_shas) != 1:
        raise IntegrityFailure(
            f"Sign-off commit mismatch across current-manifest sign-offs: {sorted(audited_shas)}"
        )
    audited_sha = next(iter(audited_shas))

    if not git_is_ancestor(audited_sha, "HEAD", cwd=git_root):
        raise IntegrityFailure(f"`audited_commit_sha` ({audited_sha}) is not an ancestor of HEAD")

    # Rename-disabled diff so deletions cannot hide behind git rename pairing (`T3`)
    diff_proc = run_git(
        ["-c", "diff.renames=false", "diff", "--name-only", "--no-renames", audited_sha, "HEAD"],
        cwd=git_root,
    )
    if diff_proc.returncode != 0:
        raise IntegrityFailure(f"Failed to run `git diff --no-renames {audited_sha} HEAD`")

    touched = {ln.strip() for ln in diff_proc.stdout.decode("utf-8").splitlines() if ln.strip()}
    allowed_touched = {SIGNOFF_GEMINI_REL, SIGNOFF_CLAUDE_REL}
    if not touched:
        raise IntegrityFailure(
            "Sign-off file(s) must be committed strictly AFTER `audited_commit_sha` (found empty diff)"
        )
    disallowed = sorted(touched - allowed_touched)
    if disallowed:
        raise IntegrityFailure(
            f"Commit-bound sign-off invalidated! Files modified after `audited_commit_sha` ({audited_sha[:12]}): {disallowed}"
        )

    # When both families sign the same current manifest, enforce separate commits (`T7e`)
    if len(current_manifest_signoffs) == 2:
        gem_last = (
            run_git(["log", "-n", "1", "--format=%H", "--", SIGNOFF_GEMINI_REL], cwd=git_root)
            .stdout.decode("utf-8")
            .strip()
        )
        cla_last = (
            run_git(["log", "-n", "1", "--format=%H", "--", SIGNOFF_CLAUDE_REL], cwd=git_root)
            .stdout.decode("utf-8")
            .strip()
        )
        if not gem_last or not cla_last or gem_last == cla_last:
            raise IntegrityFailure(
                "Dual sign-off files targeting the same commit MUST be recorded in separate commits"
            )

    # Substantive end-of-round completeness check when primary target `T2_3d` is not proved
    primary_status = wt_targets["T2_3d"]["status"]
    if primary_status != "proved":
        report_path = git_root / DISCOVERY_REPORT_REL
        r4_path = git_root / PURPOSES_R4_REL
        park_path = git_root / PARK_MEMO_REL
        if not report_path.is_file():
            raise IntegrityFailure(
                f"Primary target `T2_3d` is `{primary_status}`, so `{DISCOVERY_REPORT_REL}` is required in `--mode final`"
            )
        rep_text = report_path.read_text(encoding="utf-8")
        if (
            len(re.sub(r"\s+", "", rep_text)) < 600
            or not re.search(r"^#+ .*Claims Ledger", rep_text, flags=re.MULTILINE | re.IGNORECASE)
            or not re.search(r"^#+ .*Fooled", rep_text, flags=re.MULTILINE | re.IGNORECASE)
            or not re.search(r"^#+ .*Unresolved Dissent", rep_text, flags=re.MULTILINE | re.IGNORECASE)
        ):
            raise IntegrityFailure(
                f"`{DISCOVERY_REPORT_REL}` missing required substantive Protocol 4 sections (`Claims Ledger`, `Three Ways We Fooled Ourselves`, `Unresolved Dissent`)"
            )

        has_r4 = r4_path.is_file()
        has_park = park_path.is_file()
        if not (has_r4 or has_park):
            raise IntegrityFailure(
                f"Primary target `T2_3d` is `{primary_status}`, so either `{PURPOSES_R4_REL}` or `{PARK_MEMO_REL}` is required in `--mode final`"
            )
        if has_r4:
            r4_text = r4_path.read_text(encoding="utf-8")
            m1_list = list(re.finditer(r"^# PART I\b", r4_text, flags=re.MULTILINE))
            m2_list = list(re.finditer(r"^# PART II\b", r4_text, flags=re.MULTILINE))
            if len(m1_list) != 1 or len(m2_list) != 1 or m2_list[0].start() <= m1_list[0].start():
                raise IntegrityFailure(
                    f"`{PURPOSES_R4_REL}` must have exactly one line-anchored `# PART I` followed by `# PART II`"
                )
            p1_body = re.sub(r"\s+", "", r4_text[m1_list[0].end() : m2_list[0].start()])
            p2_body = re.sub(r"\s+", "", r4_text[m2_list[0].end() :])
            if len(p1_body) < 400 or len(p2_body) < 400:
                raise IntegrityFailure(
                    f"`{PURPOSES_R4_REL}` Part I and Part II sections must each contain substantive content (>=400 non-whitespace chars)"
                )
        if has_park:
            pk_text = park_path.read_text(encoding="utf-8")
            if len(re.sub(r"\s+", "", pk_text)) < 500 or not re.search(
                r"^#+ .*Re-entry", pk_text, flags=re.MULTILINE | re.IGNORECASE
            ):
                raise IntegrityFailure(
                    f"`{PARK_MEMO_REL}` must contain substantive analysis and explicit `# ... Re-entry Triggers`"
                )

    # Round 5 substantive end-of-round completeness check when `frozen_round5.json` exists
    if (git_root / r5_manifest_rel).is_file():
        r5_info = verify_round5_freeze_and_manifest(git_root=git_root)
        assert r5_info is not None
        _, _, wt_r5_targets = r5_info
        r5_primary_status = wt_r5_targets.get("R5_4d", {}).get("status", "open")
        if r5_primary_status != "proved":
            r5_report_rel = "pitower/curriculum_memory/ROUND5_DISCOVERY_REPORT.md"
            r6_purposes_rel = "pitower/purposes_round6.md"
            r5_park_rel = "pitower/curriculum_memory/ROUND5_PARK_MEMO.md"
            r5_report_path = git_root / r5_report_rel
            r6_path = git_root / r6_purposes_rel
            r5_park_path = git_root / r5_park_rel
            if not r5_report_path.is_file():
                raise IntegrityFailure(
                    f"Round 5 primary target `R5_4d` is `{r5_primary_status}`, so `{r5_report_rel}` is required in `--mode final`"
                )
            r5_rep_text = r5_report_path.read_text(encoding="utf-8")
            if (
                len(re.sub(r"\s+", "", r5_rep_text)) < 600
                or not re.search(r"^#+ .*Claims Ledger", r5_rep_text, flags=re.MULTILINE | re.IGNORECASE)
                or not re.search(r"^#+ .*Fooled", r5_rep_text, flags=re.MULTILINE | re.IGNORECASE)
                or not re.search(r"^#+ .*Unresolved Dissent", r5_rep_text, flags=re.MULTILINE | re.IGNORECASE)
            ):
                raise IntegrityFailure(
                    f"`{r5_report_rel}` missing required substantive Protocol 4 sections (`Claims Ledger`, `Three Ways We Fooled Ourselves`, `Unresolved Dissent`)"
                )
            has_r6 = r6_path.is_file()
            has_r5_park = r5_park_path.is_file()
            if not (has_r6 or has_r5_park):
                raise IntegrityFailure(
                    f"Round 5 primary target `R5_4d` is `{r5_primary_status}`, so either `{r6_purposes_rel}` or `{r5_park_rel}` is required in `--mode final`"
                )
            if has_r6:
                r6_text = r6_path.read_text(encoding="utf-8")
                m1_list = list(re.finditer(r"^# PART I\b", r6_text, flags=re.MULTILINE))
                m2_list = list(re.finditer(r"^# PART II\b", r6_text, flags=re.MULTILINE))
                if len(m1_list) != 1 or len(m2_list) != 1 or m2_list[0].start() <= m1_list[0].start():
                    raise IntegrityFailure(
                        f"`{r6_purposes_rel}` must have exactly one line-anchored `# PART I` followed by `# PART II`"
                    )
                p1_b = re.sub(r"\s+", "", r6_text[m1_list[0].end() : m2_list[0].start()])
                p2_b = re.sub(r"\s+", "", r6_text[m2_list[0].end() :])
                if len(p1_b) < 400 or len(p2_b) < 400:
                    raise IntegrityFailure(
                        f"`{r6_purposes_rel}` Part I and Part II sections must each contain substantive content (>=400 non-whitespace chars)"
                    )
            if has_r5_park:
                pk5_text = r5_park_path.read_text(encoding="utf-8")
                if len(re.sub(r"\s+", "", pk5_text)) < 500 or not re.search(
                    r"^#+ .*Re-entry", pk5_text, flags=re.MULTILINE | re.IGNORECASE
                ):
                    raise IntegrityFailure(
                        f"`{r5_park_rel}` must contain substantive analysis and explicit `# ... Re-entry Triggers`"
                    )


def run_self_test() -> None:
    """Hermetic unit test suite covering prefix tags, hash drift, rename deletion, duplicate keys, and Two Keys."""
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
            CHALLENGE_LEAN_REL,
            DISCOVERY_REPORT_REL,
            PURPOSES_R4_REL,
        ):
            (repo / rel).parent.mkdir(parents=True, exist_ok=True)

        frozen_v1 = b"import Mathlib.Data.Real.Basic\ndef T_T2_3d : Prop := True\n"
        toolchain_b = b"leanprover/lean4:v4.36.0\n"
        lake_b = b'{"version": 1}\n'
        purposes_b = (
            b"/swarm test\n---\n"
            b"# PART I \xe2\x80\x94 MATHEMATICAL PROBLEM, FRONTIER & GUARDRAILS\nMath body.\n---\n"
            b"# PART II \xe2\x80\x94 DUAL-MODEL SWARM + CLAUDE FABLE 5.2 PIPELINE & EXECUTION INSTRUCTIONS\nExec body.\n"
        )
        (repo / FROZEN_LEAN_REL).write_bytes(frozen_v1)
        (repo / TOOLCHAIN_REL).write_bytes(toolchain_b)
        (repo / LAKE_MANIFEST_REL).write_bytes(lake_b)
        (repo / PURPOSES_REL).write_bytes(purposes_b)
        (repo / COMPARATOR_REL).write_text(
            json.dumps(
                {
                    "challenge_module": "PiTower.ComparatorChallenge",
                    "solution_module": "PiTower",
                    "theorem_names": [],
                    "definition_names": [],
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        (repo / CHALLENGE_LEAN_REL).write_text("import PiTower.Verified.Defs\n", encoding="utf-8")
        (repo / DISCOVERY_REPORT_REL).write_text(
            "## O5 Claims Ledger\n" + ("A" * 250) + "\n## Three Ways We Fooled Ourselves\n" + ("B" * 250) + "\n## Unresolved Dissent\n" + ("C" * 250) + "\n",
            encoding="utf-8",
        )
        (repo / PURPOSES_R4_REL).write_text(
            "# PART I — Math\n" + ("M" * 500) + "\n# PART II — Exec\n" + ("E" * 500) + "\n",
            encoding="utf-8",
        )

        def _make_manifest(fb: bytes, tc: bytes = toolchain_b, lk: bytes = lake_b) -> bytes:
            doc = {
                "hashes": {
                    "frozen_lean_sha256": sha256_bytes(fb),
                    "lean_toolchain_sha256": sha256_bytes(tc),
                    "lake_manifest_sha256": sha256_bytes(lk),
                    "purposes_part1_sha256": sha256_bytes(extract_purposes_part1_bytes(purposes_b)),
                },
                "targets": [
                    {
                        "id": "T2_3d",
                        "primary_target": True,
                        "tier": "Breakthrough",
                        "evidence_class": "Lean kernel",
                        "expected_novelty_tag": "new mathematics",
                        "external_human_gate": "yes",
                        "status": "open",
                        "proof_symbol": None,
                        "lean_def": "PiTower.FrozenRound3.T_T2_3d",
                        "frozen_check_name": "frozen_T2_3d",
                        "necessity": [
                            {"hypothesis": "none", "necessity": "not_applicable"},
                            {"hypothesis": "decoy", "necessity": "witness", "witness": "W_T2_3d_decoy"},
                        ],
                    }
                ],
                "o3_witnesses": [
                    {
                        "name": "W_T2_3d_decoy",
                        "lean_def": "PiTower.FrozenRound3.W_T2_3d_decoy",
                        "target": "T2_3d",
                        "hypothesis": "decoy",
                        "level": "true-negative",
                        "status": "open",
                        "proof_symbol": None,
                    }
                ],
            }
            return (json.dumps(doc, indent=2, sort_keys=True) + "\n").encode("utf-8")

        (repo / MANIFEST_REL).write_bytes(_make_manifest(frozen_v1))
        _g("add", ".")
        _g("commit", "-m", "initial freeze")
        _g("tag", BASE_FREEZE_TAG)
        _g("tag", "freeze/pitower-round-30")  # must be ignored (`T6e`)

        targets = verify_tag_chain_and_working_tree(git_root=repo)
        validate_comparator_config([], git_root=repo)
        assert "T2_3d" in targets

        # Valid append-only staged tag
        frozen_v2 = frozen_v1 + b"def T_T4_2 : Prop := True\n"
        (repo / FROZEN_LEAN_REL).write_bytes(frozen_v2)
        (repo / MANIFEST_REL).write_bytes(_make_manifest(frozen_v2))
        _g("add", ".")
        _g("commit", "-m", "staged freeze")
        _g("tag", "freeze/pitower-round-3-staged-T4_2")
        targets = verify_tag_chain_and_working_tree(git_root=repo)

        # Duplicate JSON key must fail (`T7b`)
        try:
            load_strict_json_bytes(b'{"verdict": "PROOF GAP", "verdict": "NO FLAW"}', "dup")
        except IntegrityFailure:
            pass
        else:
            raise AssertionError("Expected duplicate JSON key failure")

        # S7: Marking target `proved` while its witness is `open` MUST fail
        s7_doc = json.loads(_make_manifest(frozen_v2).decode("utf-8"))
        s7_doc["targets"][0]["status"] = "proved"
        s7_doc["targets"][0]["proof_symbol"] = "fake"
        try:
            validate_manifest_dict(s7_doc, "s7_test")
        except IntegrityFailure as exc:
            assert "O3 VIOLATION" in str(exc)
        else:
            raise AssertionError("Expected S7 unproved-witness failure")

        # S8 & S9: Deleting a frozen witness or frozen necessity item MUST fail
        _, base_t, base_w = validate_manifest_dict(
            json.loads(_make_manifest(frozen_v2).decode("utf-8")), "base"
        )
        try:
            _enforce_witness_evolution(base_w, {}, "s8_test")
        except IntegrityFailure as exc:
            assert "O3 VIOLATION" in str(exc)
        else:
            raise AssertionError("Expected S8 deleted-witness failure")
        weakened_t = json.loads(json.dumps(base_t))
        weakened_t["T2_3d"]["necessity"] = [{"hypothesis": "none", "necessity": "not_applicable"}]
        try:
            _enforce_target_evolution(base_t, weakened_t, "s9_test")
        except IntegrityFailure as exc:
            assert "O1/O3 VIOLATION" in str(exc)
        else:
            raise AssertionError("Expected S9 weakened-necessity failure")

        # Separate-commit Two-Keys pass
        audited_sha = git_commit_of_ref("HEAD", cwd=repo)
        m_sha = sha256_bytes((repo / MANIFEST_REL).read_bytes())
        for rel, fam, mid in (
            (SIGNOFF_CLAUDE_REL, "claude", "claude-fable-5-2"),
            (SIGNOFF_GEMINI_REL, "gemini", "gemini-4-carbon-high"),
        ):
            (repo / rel).parent.mkdir(parents=True, exist_ok=True)
            (repo / rel).write_text(
                json.dumps(
                    {
                        "model_family": fam,
                        "model_id": mid,
                        "audited_commit_sha": audited_sha,
                        "frozen_manifest_sha256": m_sha,
                        "verdict": "NO FLAW",
                        "artifact_checklist": ["checked all 6 gates"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
            _g("add", rel)
            _g("commit", "-m", f"signoff {fam}")

        verify_final_mode_two_keys_and_completeness(targets, git_root=repo)

        # Post-freeze lake-manifest drift MUST fail even if re-hashed (`T1`)
        bad_lake = b'{"version": 999}\n'
        (repo / LAKE_MANIFEST_REL).write_bytes(bad_lake)
        (repo / MANIFEST_REL).write_bytes(_make_manifest(frozen_v2, lk=bad_lake))
        try:
            verify_tag_chain_and_working_tree(git_root=repo)
        except IntegrityFailure as exc:
            assert "drifted" in str(exc)
        else:
            raise AssertionError("Expected lake-manifest drift failure")

    print("[GATE 6 SELF-TEST PASS] All hardened tag-chain, hash-pinning, comparator, and Two-Keys checks verified.")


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
        f"[GATE 6 PASS ({args.mode})] Freeze tag chain, pinned hashes, Gate 5 manifest/witness alignment"
        + (", Two Keys & end-of-round artifacts" if args.mode == "final" else "")
        + " verified."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
