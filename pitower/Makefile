.PHONY: setup schemas test-python test-self build-lean audit-lean verify run-curriculum

VENV_PY := .venv/bin/python
VENV_PYTEST := .venv/bin/pytest

setup:
	uv venv --python 3.12 .venv
	uv pip install --python $(VENV_PY) mpmath sympy numpy pydantic pytest
	uv pip install --python $(VENV_PY) gmpy2 || true

schemas:
	$(VENV_PY) -W ignore::RuntimeWarning -m contracts.schemas

test-python:
	$(VENV_PYTEST) witness_search/ redteam_filter/ curriculum_memory/ contracts/ diophantine_lab/ -v

test-self:
	$(VENV_PY) -m redteam_filter.self_test

build-lean:
	cd formal_lean && lake build

audit-lean:
	! grep -rnE "\b(sorry|axiom|admit|unsafe|native_decide|implemented_by)\b" formal_lean/PiTower/Verified/

run-curriculum:
	$(VENV_PY) -m curriculum_memory.runner

verify: test-python test-self build-lean audit-lean
	@echo "ALL @verifier ACCEPTANCE GATES PASSED"
