"""Track III: Orthogonal Irrationality-Measure Engine (T3.1-T3.3)."""

from irrationality_lab.degeneracy_guard import (
    LinearFormDecomposition,
    ThreeTermDegeneracyError,
    assert_two_term_pi_form,
)
from irrationality_lab.hata_benchmark import certify_hata_asymptotics, verify_hata_exact_forms
from irrationality_lab.szzb_family import (
    SZZBParams,
    certify_szzb_asymptotics,
    verify_szzb_exact_forms,
)

__all__ = [
    "LinearFormDecomposition",
    "SZZBParams",
    "ThreeTermDegeneracyError",
    "assert_two_term_pi_form",
    "certify_hata_asymptotics",
    "certify_szzb_asymptotics",
    "verify_hata_exact_forms",
    "verify_szzb_exact_forms",
]
