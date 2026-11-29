"""Phase 0 smoke test for compute_frontier package discovery in Gate 1."""

import compute_frontier


def test_compute_frontier_package_imports() -> None:
    assert compute_frontier.__doc__ is not None
