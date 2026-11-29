"""Blind O4 audit of the Track III benchmark reproductions (T3.1).

Owned by the Claude peer (statement / oracle side of Track III). Nothing in this package
imports from ``irrationality_lab`` outside ``blind_audit``: the audit recomputes every
number from the published integrand parameters, so that agreement with the Builder's
engine is evidence and not an echo.

Entry points live in :mod:`irrationality_lab.blind_audit.verify_t3_1_blind`:

* ``blind_bound(name)`` and ``blind_report()``: the three benchmark bounds, each by a
  saddle-point enclosure and by the characteristic roots of a recurrence fitted to exact data;
* ``padic_audit(name, n)``: exact denominators against each paper's integer multiplier;
* ``cross_check_report(path)``: fail-closed validation of a ``t3_1_benchmarks.json`` file.
"""

__all__ = ["verify_t3_1_blind"]
