"""Comprehensive pytest suite (positive, adversarial negative, AST, constant-sync, hygiene)."""

import re
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import hp_check  # noqa: E402
import verify_zero_float as vzf  # noqa: E402


# ---------------------------------------------------------------------------
# 1. AST (0, 0, 0) zero-float audit + adversarial negative AST tests
# ---------------------------------------------------------------------------

def test_ast_zero_float_clean():
    counts = vzf.audit_ast_zero_float(REPO_ROOT / "verify" / "verify_zero_float.py")
    assert counts == (0, 0, 0), f"Expected (0, 0, 0), got {counts}"


def test_ast_adversarial_catches_violations():
    samples = [
        ("x = 1.5\n", (1, 0, 0)),
        ("x = float(3)\n", (0, 1, 0)),
        ("import numpy as np\n", (0, 0, 1)),
        ("from math import sin\n", (0, 0, 1)),
        ("import math\n", (0, 0, 1)),
    ]
    for code, expected in samples:
        with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8") as f:
            f.write(code)
            tmp_path = Path(f.name)
        try:
            assert vzf.audit_ast_zero_float(tmp_path) == expected
        finally:
            tmp_path.unlink(missing_ok=True)


# ---------------------------------------------------------------------------
# 2. Transcendental guardrails: assert |y| < 1 enforced
# ---------------------------------------------------------------------------

def test_transcendental_domain_guards():
    with pytest.raises(AssertionError):
        vzf.exp_small_iv(Fraction(1, 1))
    with pytest.raises(AssertionError):
        vzf.exp_small_iv(Fraction(-3, 2))
    with pytest.raises(AssertionError):
        vzf.sin_cos_small_iv(Fraction(1, 1))
    with pytest.raises(AssertionError):
        vzf.arctan_small_iv(Fraction(1, 1))
    with pytest.raises(AssertionError):
        vzf.artanh_rat_iv(Fraction(1, 1))


# ---------------------------------------------------------------------------
# 3. Full zero-float certificates & 50-digit mpmath cross-check
# ---------------------------------------------------------------------------

def test_hp_check_50_digits():
    hp_check.main()


def test_all_zero_float_certificates_and_box_counts():
    res = vzf.run_all_certificates()
    assert res["ast"] == (0, 0, 0)
    assert res["c1"]["lb_lo"] > Fraction(1664, 1000)
    assert res["c2"]["psi_lo"] > Fraction(1707, 1000)
    assert res["c3_49"]["max_hi"] < Fraction(160398244, 10**8) < Fraction(1604, 1000)
    assert res["c3_99"]["max_hi"] < Fraction(158798486, 10**8) < Fraction(1588, 1000)
    assert res["c4_49"]["max_hi"] < Fraction(162099528, 10**8) < Fraction(1621, 1000)
    assert res["c4_99"]["max_hi"] < Fraction(160499313, 10**8) < Fraction(1605, 1000)
    assert res["c5"]["strip_f0_lo"] > Fraction(1587659298, 10**9)
    assert res["c5"]["strip_f0_hi"] < Fraction(158765930, 10**8)
    assert res["c5"]["rect_lo"] > Fraction(171268, 100000)
    # Verify exact box counts and outward-rounded 8-digit upper bounds match paper/main.tex
    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    for count in [
        res["c1"]["boxes"],
        res["c2"]["boxes"],
        res["c3_49"]["boxes"],
        res["c3_99"]["boxes"],
        res["c4_49"]["boxes"],
        res["c4_99"]["boxes"],
    ]:
        assert str(count) in tex, f"Box count {count} not synchronized in paper/main.tex"
    for ub in ("1.60398244", "1.58798486", "1.62099528", "1.60499313", "1.47703297"):
        assert ub in tex, f"Outward-rounded upper bound {ub} missing from paper/main.tex"


# ---------------------------------------------------------------------------
# 4. Adversarial negative controls (out-of-domain witness & symmetric regimes)
# ---------------------------------------------------------------------------

def test_adversarial_out_of_domain_witness_rejected():
    """Verify an ellipse extending outside Omega_{99/100} fails boundary containment."""
    mp.mp.dps = 30
    rho = mp.mpf(99) / 100
    eps = (1 - rho ** 2) / (1 + rho ** 2)
    # Invalid oversized s = 1558/1000 violates cos(2x) > eps*cosh(2y)
    y1, y2, s = mp.mpf("2.338"), mp.mpf("1.130"), mp.mpf("1.558")
    yc = (y1 + y2) / 2
    ax = s / 2
    ay = mp.sqrt((y1 - y2) ** 2 + s ** 2) / 2
    th = mp.mpf("1.1")
    g = mp.cos(2 * ax * mp.sin(th)) - eps * mp.cosh(2 * (yc + ay * mp.cos(th)))
    assert g < mp.mpf("-0.2"), f"Expected strict violation, got {g}"


def test_positive_symmetry_regimes_disk_and_sector():
    """Verify C_R(D, 2) = 2 and C_R(S_{pi/4}, 2) = sqrt(2) attained by real witnesses."""
    mp.mp.dps = 40
    # Disk: A = [[0, 2], [0, 0]] -> r = 0, t = 2 -> Psi = 2
    assert hp_check.psi_formula(mp.mpf(0), mp.mpf(2)) == mp.mpf(2)
    # Right-angle sector S_{pi/4}: phi(z) = (z^2 - 1)/(z^2 + 1), A = [[1, sqrt(2)], [0, 1]]
    # phi(1) = 0, phi'(1) = 1 -> r = 0, t = sqrt(2) -> Psi = sqrt(2)
    assert abs(hp_check.psi_formula(mp.mpf(0), mp.sqrt(2)) - mp.sqrt(2)) < mp.mpf("1e-35")


# ---------------------------------------------------------------------------
# 5. Manuscript constant-sync, branding, dash-hygiene, and Lean audit
# ---------------------------------------------------------------------------

def test_manuscript_hygiene_and_constant_sync():
    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    vzf_src = (REPO_ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
    lean_src = (REPO_ROOT / "lean" / "CrouzeixRealVsComplex.lean").read_text(encoding="utf-8")

    # Canonical author branding: Lluis Eriksson, ZERO accented i
    assert "Lluis Eriksson" in tex
    assert "í" not in tex
    assert r"\'i" not in tex
    assert r"\'\i" not in tex

    # Zero prose dashes (--, en-dash, em-dash)
    assert "--" not in tex, "Found '--' in paper/main.tex"
    assert "\u2013" not in tex, "Found en-dash in paper/main.tex"
    assert "\u2014" not in tex, "Found em-dash in paper/main.tex"

    # Zero prose exclamation marks (allow math \! and factorials like 18! or (2j+1)!)
    cleaned = re.sub(r"\\!|[\d)]!", "", tex)
    assert "!" not in cleaned, "Found prose exclamation mark in paper/main.tex"

    # Digit-for-digit constant synchronization between paper/main.tex and verify_zero_float.py
    key_numbers = [
        "1664", "1707", "1604", "1588", "1621", "1605", "1478",
        "1587659298", "158765930", "6035325698", "6035325699", "171268",
        "627", "2339", "1124", "1341", "9801", "19801",
    ]
    for num in key_numbers:
        assert num in tex, f"Constant {num} missing from paper/main.tex"
        assert num in vzf_src, f"Constant {num} missing from verify/verify_zero_float.py"

    # Lean hygiene: zero sorry/admit/native_decide/Classical.choice
    # Strip comments first
    lean_no_comments = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    lean_no_comments = re.sub(r"--.*", "", lean_no_comments)
    for forbidden in ("sorry", "admit", "native_decide", "Classical.choice"):
        assert forbidden not in lean_no_comments, f"Forbidden token {forbidden} in Lean file"
