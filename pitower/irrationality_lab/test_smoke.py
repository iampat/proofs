"""Phase 0 smoke test for irrationality_lab package discovery in Gate 1."""

import irrationality_lab


def test_irrationality_lab_package_imports() -> None:
    assert irrationality_lab.__doc__ is not None
