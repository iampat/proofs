.PHONY: setup schemas test-python test-self build-lean audit-lean audit-axioms verify-integrity verify verify-final run-curriculum

VENV_PY := .venv/bin/python
VENV_PYTEST := .venv/bin/pytest
VERIFY_MODE ?= draft

setup:
	uv venv --python 3.12 .venv
	uv pip install --python $(VENV_PY) mpmath sympy numpy pydantic pytest gmpy2

schemas:
	$(VENV_PY) -W ignore::RuntimeWarning -m contracts.schemas

# Gate 1: Project test suites (strict deps including gmpy2, no silent `|| true`)
test-python:
	$(VENV_PYTEST) witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ irrationality_lab/ compute_frontier/ prm_search/ scripts/ -v

# Gate 2: O3 True-negative / red-team self-test
test-self:
	$(VENV_PY) -m redteam_filter.self_test

# Gate 3: Lean 4 + Mathlib build
build-lean:
	cd formal_lean && lake build

# Gate 4: Hardened forbidden-token grep across Verified/ (fails on BOTH match=0 AND error=2)
audit-lean:
	set +e; grep -rnE "\b(sorry|sorryAx|axiom|admit|admitGoal|unsafe|native_decide|implemented_by|ofReduceBool|skipKernelTC|extern|opaque|run_cmd|run_tac|by_elab|addDecl|addDeclCore|addDeclWithoutChecking|setEnv|modifyEnv)\b|^\s*(local\s+|scoped\s+)?(elab|elab_rules|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|#eval|#eval!)\b|decide\s*\+\s*native" formal_lean/PiTower/Verified/; rc=$$?; set -e; test "$$rc" -eq 1

# Gate 5: Lean environment audit (`collectAxioms`, imports, root coverage & manifest proof types)
audit-axioms:
	cd formal_lean && lake env lean ../scripts/audit_axioms.lean

# Gate 6: O1 Freeze-tag chain, Two-Keys commit binding & end-of-round completeness check
verify-integrity:
	$(VENV_PY) scripts/verify_round_integrity.py --mode $(VERIFY_MODE)

run-curriculum:
	$(VENV_PY) -m curriculum_memory.runner

verify: test-python test-self build-lean audit-lean audit-axioms verify-integrity
	@echo "ALL 6 @verifier ACCEPTANCE GATES PASSED (mode=$(VERIFY_MODE))"

verify-final:
	$(MAKE) verify VERIFY_MODE=final
