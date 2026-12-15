"""Zero-float exact rational interval verifier for Crouzeix (2016) Open Problem 14.

All arithmetic uses Python int and fractions.Fraction exclusively:
- Zero float literals, zero float() calls, zero float-producing modules.
- Built-in self-AST audit verifying (0, 0, 0) violations.
- Every transcendental evaluation enforces assert abs(y) < 1 on the reduced
  argument with explicit rigorous alternating or geometric remainder bounds.

Certificates verified:
  1. Uniform complex disk witness A_rho in Omega_rho for ALL rho in [49/50, 1):
     psi_{Omega_rho}(A_rho) > 1664/1000.
  2. Benchmark complex vertical ellipse witness A_ell in Omega_{99/100}:
     psi_{Omega_{99/100}}(A_ell) > 1707/1000.
  3. Uniform real Branch 1 upper bound (real eigenvalues):
     <= 1604/1000 for ALL rho in [49/50, 1); <= 1588/1000 for ALL rho in [99/100, 1).
  4. Uniform real Branch 2 upper bound (conjugate eigenvalues):
     tail sigma >= 5/2: <= (2 + sqrt(29))/5 < 1478/1000 for ALL rho in (0, 1);
     compact wedge [0, pi/4] x [0, 5/2]:
     <= 1621/1000 for ALL rho in [49/50, 1); <= 1605/1000 for ALL rho in [99/100, 1).
  5. Exact strip constant enclosure F_0(y_*) in [1587659298/10^9, 158765930/10^8]
     and 2D global bound C(S_0, 2) < 1588/1000, plus vertical-rectangle lower
     bound pi / (2 * tanh(pi/2)) > 171268/100000.
"""

import ast
import time
from fractions import Fraction
from pathlib import Path

# Note: ONLY integer math.isqrt is imported/used; AST audit verifies zero float calls.
from math import isqrt


# ---------------------------------------------------------------------------
# Self-AST (0, 0, 0) audit: no float literals, no float() calls, no float libs
# ---------------------------------------------------------------------------

FORBIDDEN_IMPORTS = {
    "numpy", "scipy", "mpmath", "cmath", "decimal", "statistics", "random"
}
ALLOWED_MATH_ATTRS = {"isqrt"}


def audit_ast_zero_float(filepath: Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, forbidden_imports)."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS or root == "math":
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                bad_imports += 1
            elif root == "math":
                for alias in node.names:
                    if alias.name not in ALLOWED_MATH_ATTRS:
                        bad_imports += 1
    return (float_lits, float_calls, bad_imports)


# Remove top-level `import math` so AST audit has strictly 0 forbidden imports!
# (We keep only `from math import isqrt`.)


# ---------------------------------------------------------------------------
# Directed-rounding exact rational interval arithmetic
# ---------------------------------------------------------------------------

ROUND_BITS = 64  # Outward rounding denominator 2^64 (~19 decimal digits)


def _round_down(q: Fraction, bits: int = ROUND_BITS) -> Fraction:
    scale = 1 << bits
    n = (q.numerator * scale) // q.denominator
    return Fraction(n, scale)


def _round_up(q: Fraction, bits: int = ROUND_BITS) -> Fraction:
    scale = 1 << bits
    n = -((-q.numerator * scale) // q.denominator)
    return Fraction(n, scale)


class IV:
    """Closed exact rational interval [lo, hi] with lo <= hi."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction | None = None, round_bits: int | None = None):
        if hi is None:
            hi = lo
        if not isinstance(lo, Fraction):
            lo = Fraction(lo)
        if not isinstance(hi, Fraction):
            hi = Fraction(hi)
        assert lo <= hi, f"Invalid interval [{lo}, {hi}]"
        if round_bits is not None:
            lo = _round_down(lo, round_bits)
            hi = _round_up(hi, round_bits)
        self.lo = lo
        self.hi = hi

    def round(self, bits: int = ROUND_BITS) -> "IV":
        return IV(_round_down(self.lo, bits), _round_up(self.hi, bits))

    def __add__(self, other: "IV | Fraction | int") -> "IV":
        o = other if isinstance(other, IV) else IV(other)
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other: "Fraction | int") -> "IV":
        return IV(other) + self

    def __sub__(self, other: "IV | Fraction | int") -> "IV":
        o = other if isinstance(other, IV) else IV(other)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other: "Fraction | int") -> "IV":
        return IV(other) - self

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def __mul__(self, other: "IV | Fraction | int") -> "IV":
        o = other if isinstance(other, IV) else IV(other)
        prods = (
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        )
        return IV(min(prods), max(prods))

    def __rmul__(self, other: "Fraction | int") -> "IV":
        return IV(other) * self

    def __truediv__(self, other: "IV | Fraction | int") -> "IV":
        o = other if isinstance(other, IV) else IV(other)
        assert o.lo > 0 or o.hi < 0, f"Division by interval containing zero: [{o.lo}, {o.hi}]"
        inv = IV(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)
        return self * inv

    def __rtruediv__(self, other: "Fraction | int") -> "IV":
        return IV(other) / self

    def sq(self) -> "IV":
        if self.lo >= 0:
            return IV(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return IV(self.hi * self.hi, self.lo * self.lo)
        m = max(-self.lo, self.hi)
        return IV(Fraction(0), m * m)

    def __repr__(self) -> str:
        return f"IV({self.lo}, {self.hi})"


def sqrt_rat_iv(q: Fraction, bits: int = ROUND_BITS) -> IV:
    """Exact enclosure of sqrt(q) for q >= 0 using integer isqrt."""
    assert q >= 0, f"sqrt of negative rational {q}"
    if q == 0:
        return IV(Fraction(0), Fraction(0))
    scale = 1 << bits
    # k = floor(sqrt(q) * scale) = isqrt((q.numerator * scale^2) // q.denominator)
    num_scaled = q.numerator * (scale * scale)
    m = num_scaled // q.denominator
    k = isqrt(m)
    lo = Fraction(k, scale)
    # Check exactness: k^2 * q.denominator == num_scaled
    if k * k * q.denominator == num_scaled:
        hi = lo
    else:
        hi = Fraction(k + 1, scale)
    assert lo * lo <= q <= hi * hi
    return IV(lo, hi)


def sqrt_iv(x: IV, bits: int = ROUND_BITS) -> IV:
    assert x.lo >= 0, f"sqrt_iv on negative interval [{x.lo}, {x.hi}]"
    lo = sqrt_rat_iv(x.lo, bits).lo
    hi = sqrt_rat_iv(x.hi, bits).hi
    return IV(lo, hi)


def hull(a: IV, b: IV) -> IV:
    return IV(min(a.lo, b.lo), max(a.hi, b.hi))


# ---------------------------------------------------------------------------
# Rigorous rational transcendental enclosures (every series enforces |y| < 1)
# ---------------------------------------------------------------------------

def arctan_small_iv(y: Fraction, terms: int = 24) -> IV:
    """Enclosure of arctan(y) for 0 <= y < 1 via alternating Maclaurin series."""
    assert Fraction(0) <= y < Fraction(1), f"arctan_small_iv requires 0 <= y < 1, got {y}"
    if y == 0:
        return IV(Fraction(0), Fraction(0))
    y2 = y * y
    p = y
    s = Fraction(0)
    for k in range(terms):
        term = p / (2 * k + 1)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        p *= y2
    # Next omitted term has magnitude <= p / (2*terms + 1)
    rem = p / (2 * terms + 1)
    if terms % 2 == 0:
        # Next term is positive -> partial sum s <= arctan(y) <= s + rem
        return IV(s, s + rem)
    else:
        # Next term is negative -> s - rem <= arctan(y) <= s
        return IV(s - rem, s)


def pi_iv(bits: int = 120) -> IV:
    """Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    a = arctan_small_iv(Fraction(1, 5), terms=34)
    b = arctan_small_iv(Fraction(1, 239), terms=12)
    return (IV(16) * a - IV(4) * b).round(bits)


PI_IV = pi_iv(120)
PI_HALF_IV = PI_IV * Fraction(1, 2)
PI_QUARTER_IV = PI_IV * Fraction(1, 4)


def arctan_rat_iv(q: Fraction, bits: int = ROUND_BITS) -> IV:
    """Enclosure of arctan(q) for 0 <= q <= 1."""
    assert Fraction(0) <= q <= Fraction(1)
    if q <= Fraction(1, 2):
        return arctan_small_iv(q, terms=36).round(bits)
    # arctan(q) = pi/4 - arctan((1 - q)/(1 + q))
    y = (Fraction(1) - q) / (Fraction(1) + q)
    assert Fraction(0) <= y < Fraction(1)
    return (PI_QUARTER_IV - arctan_small_iv(y, terms=28)).round(bits)


def ln_rat_iv(u: Fraction, bits: int = 120) -> IV:
    """Enclosure of ln(u) for rational u > 0 via 2^m reduction and atanh series."""
    assert u > 0
    # Compute ln(2) using 2 = (1 + 1/3)/(1 - 1/3) -> ln(2) = 2*atanh(1/3)
    def atanh_small(y: Fraction, terms: int = 36) -> IV:
        assert Fraction(0) <= y < Fraction(1)
        if y == 0:
            return IV(Fraction(0), Fraction(0))
        y2 = y * y
        p = y
        s = Fraction(0)
        for k in range(terms):
            s += p / (2 * k + 1)
            p *= y2
        # Geometric tail: sum_{k>=terms} y^(2k+1)/(2k+1) <= p / ((2*terms+1)*(1 - y^2))
        rem = p / ((2 * terms + 1) * (Fraction(1) - y2))
        return IV(s, s + rem)

    ln2 = (IV(2) * atanh_small(Fraction(1, 3), terms=42)).round(bits)
    m = 0
    v = u
    while v >= 2:
        v /= 2
        m += 1
    while v < 1:
        v *= 2
        m -= 1
    # Now 1 <= v < 2, so y = (v - 1)/(v + 1) in [0, 1/3)
    y = (v - 1) / (v + 1)
    assert Fraction(0) <= y < Fraction(1)
    return (IV(m) * ln2 + IV(2) * atanh_small(y, terms=42)).round(bits)


def artanh_rat_iv(q: Fraction, bits: int = 120) -> IV:
    """Enclosure of artanh(q) = (1/2) ln((1+q)/(1-q)) for 0 <= q < 1."""
    assert Fraction(0) <= q < Fraction(1)
    return (ln_rat_iv((Fraction(1) + q) / (Fraction(1) - q), bits) * Fraction(1, 2)).round(bits)


def exp_small_iv(y: Fraction, terms: int = 18) -> IV:
    """Enclosure of exp(y) for |y| < 1 via Maclaurin series + geometric remainder."""
    assert abs(y) < Fraction(1), f"exp_small_iv requires |y| < 1, got {y}"
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, terms):
        term = term * y / k
        s += term
    # Remainder |R_terms| <= |y|^terms / (terms! * (1 - |y|/(terms + 1)))
    ay = abs(y)
    next_mag = abs(term) * ay / terms
    rem = next_mag / (Fraction(1) - ay / (terms + 1))
    return IV(s - rem, s + rem)


def exp_rat_iv(q: Fraction, bits: int = ROUND_BITS) -> IV:
    """Enclosure of exp(q) for arbitrary rational q via halving to |y| <= 1/2."""
    if q == 0:
        return IV(Fraction(1), Fraction(1))
    k = 0
    y = q
    while abs(y) > Fraction(1, 2):
        y /= 2
        k += 1
    assert abs(y) < Fraction(1)
    res = exp_small_iv(y, terms=18).round(bits + k + 8)
    for _ in range(k):
        res = res.sq().round(bits + k + 8)
    return res.round(bits)


def exp_iv(x: IV, bits: int = ROUND_BITS) -> IV:
    lo = exp_rat_iv(x.lo, bits).lo
    hi = exp_rat_iv(x.hi, bits).hi
    return IV(lo, hi)


def sinh_cosh_rat_iv(q: Fraction, bits: int = ROUND_BITS) -> tuple[IV, IV]:
    ep = exp_rat_iv(q, bits + 8)
    em = IV(Fraction(1), Fraction(1)) / ep
    sh = ((ep - em) * Fraction(1, 2)).round(bits)
    ch = ((ep + em) * Fraction(1, 2)).round(bits)
    return sh, ch


def sinh_iv(x: IV, bits: int = ROUND_BITS) -> IV:
    lo = sinh_cosh_rat_iv(x.lo, bits)[0].lo
    hi = sinh_cosh_rat_iv(x.hi, bits)[0].hi
    return IV(lo, hi)


def cosh_iv(x: IV, bits: int = ROUND_BITS) -> IV:
    if x.lo >= 0:
        return IV(sinh_cosh_rat_iv(x.lo, bits)[1].lo, sinh_cosh_rat_iv(x.hi, bits)[1].hi)
    if x.hi <= 0:
        return IV(sinh_cosh_rat_iv(x.hi, bits)[1].lo, sinh_cosh_rat_iv(x.lo, bits)[1].hi)
    m = max(-x.lo, x.hi)
    return IV(Fraction(1), sinh_cosh_rat_iv(m, bits)[1].hi)


def sinhc_rat_iv(q: Fraction, bits: int = ROUND_BITS) -> IV:
    """Enclosure of sinhc(q) = sinh(q)/q for q >= 0 (strictly increasing)."""
    assert q >= 0
    if q == 0:
        return IV(Fraction(1), Fraction(1))
    if q < Fraction(1):
        assert abs(q) < Fraction(1)
        q2 = q * q
        s = Fraction(1)
        term = Fraction(1)
        terms = 16
        for k in range(1, terms):
            term = term * q2 / ((2 * k) * (2 * k + 1))
            s += term
        next_t = term * q2 / ((2 * terms) * (2 * terms + 1))
        rem = next_t / (Fraction(1) - q2 / ((2 * terms + 2) * (2 * terms + 3)))
        return IV(s, s + rem).round(bits)
    sh = sinh_cosh_rat_iv(q, bits + 8)[0]
    return (sh / q).round(bits)


def sinhc_iv(x: IV, bits: int = ROUND_BITS) -> IV:
    assert x.lo >= 0
    return IV(sinhc_rat_iv(x.lo, bits).lo, sinhc_rat_iv(x.hi, bits).hi)


def sin_cos_small_iv(y: Fraction, terms: int = 12) -> tuple[IV, IV]:
    """Enclosure of (sin(y), cos(y)) for |y| < 1 via alternating Taylor series."""
    assert abs(y) < Fraction(1), f"sin_cos_small_iv requires |y| < 1, got {y}"
    y2 = y * y
    # sin(y) = sum_{k=0}^{terms-1} (-1)^k y^{2k+1}/(2k+1)!
    s_sin = Fraction(0)
    t_sin = y
    for k in range(terms):
        if k % 2 == 0:
            s_sin += t_sin
        else:
            s_sin -= t_sin
        t_sin = t_sin * y2 / ((2 * k + 2) * (2 * k + 3))
    rem_sin = abs(t_sin)
    iv_sin = IV(s_sin - rem_sin, s_sin + rem_sin)

    # cos(y) = sum_{k=0}^{terms-1} (-1)^k y^{2k}/(2k)!
    s_cos = Fraction(0)
    t_cos = Fraction(1)
    for k in range(terms):
        if k % 2 == 0:
            s_cos += t_cos
        else:
            s_cos -= t_cos
        t_cos = t_cos * y2 / ((2 * k + 1) * (2 * k + 2))
    rem_cos = abs(t_cos)
    iv_cos = IV(s_cos - rem_cos, s_cos + rem_cos)
    return iv_sin, iv_cos


def sin_cos_rat_iv(q: Fraction, bits: int = ROUND_BITS) -> tuple[IV, IV]:
    """Enclosure of (sin(q), cos(q)) for rational q via halving to |y| <= 1/2."""
    if q == 0:
        return IV(Fraction(0)), IV(Fraction(1))
    k = 0
    y = q
    while abs(y) > Fraction(1, 2):
        y /= 2
        k += 1
    assert abs(y) < Fraction(1)
    s, c = sin_cos_small_iv(y, terms=12)
    wb = bits + 2 * k + 12
    s = s.round(wb)
    c = c.round(wb)
    for _ in range(k):
        s_new = (IV(2) * s * c).round(wb)
        c_new = (IV(2) * c.sq() - IV(1)).round(wb)
        # Clamp mathematically valid bounds [-1, 1]
        s = IV(max(Fraction(-1), s_new.lo), min(Fraction(1), s_new.hi))
        c = IV(max(Fraction(-1), c_new.lo), min(Fraction(1), c_new.hi))
    return s.round(bits), c.round(bits)


def sin_iv_0_pi(x: IV, bits: int = ROUND_BITS) -> IV:
    """Enclosure of sin(x) for x subset [0, pi]."""
    assert x.lo >= 0 and x.hi <= PI_IV.hi
    s_lo = sin_cos_rat_iv(x.lo, bits)[0]
    s_hi = sin_cos_rat_iv(x.hi, bits)[0]
    lo = min(s_lo.lo, s_hi.lo)
    if x.lo <= PI_HALF_IV.hi and x.hi >= PI_HALF_IV.lo:
        hi = Fraction(1)
    else:
        hi = max(s_lo.hi, s_hi.hi)
    return IV(max(Fraction(0), lo), min(Fraction(1), hi))


def cos_iv_0_pi(x: IV, bits: int = ROUND_BITS) -> IV:
    """Enclosure of cos(x) for x subset [0, pi] (strictly decreasing)."""
    assert x.lo >= 0 and x.hi <= PI_IV.hi
    c_hi = sin_cos_rat_iv(x.lo, bits)[1].hi
    c_lo = sin_cos_rat_iv(x.hi, bits)[1].lo
    return IV(max(Fraction(-1), c_lo), min(Fraction(1), c_hi))


def cos_iv_sym_pi(x: IV, bits: int = ROUND_BITS) -> IV:
    """Enclosure of cos(x) for x subset [-pi, pi]."""
    assert x.lo >= -PI_IV.hi and x.hi <= PI_IV.hi
    if x.lo >= 0:
        return cos_iv_0_pi(x, bits)
    if x.hi <= 0:
        return cos_iv_0_pi(-x, bits)
    m = max(-x.lo, x.hi)
    c_lo = sin_cos_rat_iv(m, bits)[1].lo
    return IV(max(Fraction(-1), c_lo), Fraction(1))


def sinc_rat_iv(q: Fraction, bits: int = ROUND_BITS) -> IV:
    """Enclosure of sinc(q) = sin(q)/q for q in [0, pi]."""
    assert q >= 0 and q <= PI_IV.hi
    if q == 0:
        return IV(Fraction(1), Fraction(1))
    if q < Fraction(1):
        assert abs(q) < Fraction(1)
        q2 = q * q
        s = Fraction(0)
        term = Fraction(1)
        terms = 16
        for k in range(terms):
            if k % 2 == 0:
                s += term
            else:
                s -= term
            term = term * q2 / ((2 * k + 2) * (2 * k + 3))
        rem = abs(term)
        return IV(s - rem, s + rem).round(bits)
    s_q = sin_cos_rat_iv(q, bits + 8)[0]
    return (s_q / q).round(bits)


def sinc_iv(x: IV, bits: int = ROUND_BITS) -> IV:
    """Enclosure of sinc(x) for x subset [0, pi] (strictly decreasing on [0, pi])."""
    assert x.lo >= 0 and x.hi <= PI_IV.hi
    lo = sinc_rat_iv(x.hi, bits).lo
    hi = sinc_rat_iv(x.lo, bits).hi
    return IV(lo, hi)


# ---------------------------------------------------------------------------
# Certificate 1: Uniform Complex Disk Lower Bound for ALL rho in [49/50, 1)
# ---------------------------------------------------------------------------

def verify_cert1_uniform_disk() -> dict:
    rho0 = Fraction(49, 50)
    alpha0 = ((Fraction(1) - rho0) / (Fraction(1) + rho0)) ** 2  # 1/9801
    assert alpha0 == Fraction(1, 9801)
    eta = Fraction(7, 10)
    d = Fraction(627, 1000)

    # 1a. Verify 0 < eta - d < eta + d < H_{rho0} = artanh(49/50) and 2*d < pi/2
    H_rho0 = artanh_rat_iv(rho0)
    assert eta - d == Fraction(73, 1000) > 0
    assert eta + d == Fraction(1327, 1000) < H_rho0.lo
    assert 2 * d < PI_HALF_IV.lo

    # 1b. Verify g(theta) = cos(2*d*sin(theta)) - (exp(-2*s) + alpha0*exp(2*s))/(1+alpha0) > 0
    #     for all theta in [0, pi], where s(theta) = eta + d*cos(theta) > 0.
    pi_hi = PI_IV.hi
    stack = [(Fraction(0), pi_hi)]
    boxes = 0
    min_margin = None
    while stack:
        th_lo, th_hi = stack.pop()
        th = IV(th_lo, th_hi)
        s_iv = IV(eta) + IV(d) * cos_iv_0_pi(th)
        assert s_iv.lo > 0
        x2_iv = IV(2 * d) * sin_iv_0_pi(th)
        assert x2_iv.hi < PI_HALF_IV.lo
        lhs = cos_iv_0_pi(x2_iv)
        em = exp_iv(IV(-2) * s_iv)
        ep = exp_iv(IV(2) * s_iv)
        rhs = (em + IV(alpha0) * ep) / (Fraction(1) + alpha0)
        g = (lhs - rhs).round()
        if g.lo > 0:
            boxes += 1
            if min_margin is None or g.lo < min_margin:
                min_margin = g.lo
        else:
            assert th_hi - th_lo > Fraction(1, 10**6), f"Disk containment failed near [{th_lo}, {th_hi}]"
            mid = (th_lo + th_hi) / 2
            stack.append((th_lo, mid))
            stack.append((mid, th_hi))

    # 1c. Verify uniform lower bound on psi_{Omega_rho}(A_rho) > 1664/1000
    #     Exact identity: psi = (4*d*rho/(1+rho^2)) * (1+alpha_rho)/((1-e^{-2eta}) - alpha_rho*(e^{2eta}-1))
    #     First check denominator > 0 for all alpha_rho <= alpha0:
    em2eta = exp_rat_iv(-2 * eta)
    ep2eta = exp_rat_iv(2 * eta)
    denom_worst = (IV(1) - em2eta) - IV(alpha0) * (ep2eta - IV(1))
    assert denom_worst.lo > 0
    # Since alpha_rho > 0 -> (1 + alpha_rho)/((1-e^{-2eta}) - alpha_rho*(e^{2eta}-1)) > 1/(1-e^{-2eta}),
    # and 4*d*rho/(1+rho^2) >= 4*d*rho0/(1+rho0^2) for all rho in [rho0, 1):
    pref = Fraction(4) * d * rho0 / (Fraction(1) + rho0 * rho0)
    lb_iv = (IV(pref) / (IV(1) - em2eta)).round()
    target = Fraction(1664, 1000)
    assert lb_iv.lo > target, f"Cert 1 lower bound {lb_iv.lo} <= {target}"
    return {
        "boxes": boxes,
        "min_margin_gt": min_margin,
        "lb_lo": lb_iv.lo,
        "lb_hi": lb_iv.hi,
        "target": target,
    }


# ---------------------------------------------------------------------------
# Certificate 2: Benchmark Complex Ellipse Witness at rho = 99/100
# ---------------------------------------------------------------------------

def verify_cert2_benchmark_ellipse() -> dict:
    rho = Fraction(99, 100)
    eps_rho = (Fraction(1) - rho * rho) / (Fraction(1) + rho * rho)  # 199/19801
    assert eps_rho == Fraction(199, 19801)
    y1 = Fraction(2339, 1000)
    y2 = Fraction(1124, 1000)
    s_off = Fraction(1341, 1000)

    yc = (y1 + y2) / 2  # 1734/1000
    ax = s_off / 2      # 779/1000
    ay_iv = sqrt_rat_iv(((y1 - y2) ** 2 + s_off ** 2) / 4)

    # 2a. Verify W(A_ell) subset Omega_{99/100}:
    #     boundary parametrized by x(th) = ax*sin(th), y(th) = yc + ay*cos(th), th in [0, pi].
    assert 2 * ax < PI_HALF_IV.lo
    pi_hi = PI_IV.hi
    stack = [(Fraction(0), pi_hi)]
    boxes = 0
    min_margin = None
    while stack:
        th_lo, th_hi = stack.pop()
        th = IV(th_lo, th_hi)
        x2_iv = IV(2 * ax) * sin_iv_0_pi(th)
        y2_iv = IV(2) * (IV(yc) + ay_iv * cos_iv_0_pi(th))
        lhs = cos_iv_0_pi(x2_iv)
        rhs = IV(eps_rho) * cosh_iv(y2_iv)
        g = (lhs - rhs).round()
        if g.lo > 0:
            boxes += 1
            if min_margin is None or g.lo < min_margin:
                min_margin = g.lo
        else:
            assert th_hi - th_lo > Fraction(1, 10**6), f"Ellipse containment failed near [{th_lo}, {th_hi}]"
            mid = (th_lo + th_hi) / 2
            stack.append((th_lo, mid))
            stack.append((mid, th_hi))

    # 2b. Compute psi_{Omega_{99/100}}(A_ell) = Psi(r, t)
    #     w_k = i * tanh(y_k) / rho = i * v_k, where v_k = tanh(y_k) / rho in (0, 1)
    sh1, ch1 = sinh_cosh_rat_iv(y1)
    sh2, ch2 = sinh_cosh_rat_iv(y2)
    v1 = (sh1 / (ch1 * rho)).round()
    v2 = (sh2 / (ch2 * rho)).round()
    assert v1.hi < 1 and v2.hi < 1 and v1.lo > v2.hi > 0
    # 1 - conj(w1)*w2 = 1 - (-i v1)(i v2) = 1 - v1*v2
    denom = (IV(1) - v1 * v2).round()
    assert denom.lo > 0
    r_iv = ((v1 - v2) / denom).round()
    assert Fraction(0) < r_iv.lo and r_iv.hi < Fraction(1)
    t_iv = (IV(s_off / (y1 - y2)) * r_iv).round()
    # Psi(r, t) = (t + sqrt(t^2 + r^2)) / (1 + sqrt(1 - r^2))
    # Monotone increasing in both r and t -> evaluate at (r_lo, t_lo) for lower bound!
    psi_lo = (
        (IV(t_iv.lo) + sqrt_iv(IV(t_iv.lo).sq() + IV(r_iv.lo).sq()))
        / (IV(1) + sqrt_iv(IV(1) - IV(r_iv.lo).sq()))
    ).round().lo
    psi_hi = (
        (IV(t_iv.hi) + sqrt_iv(IV(t_iv.hi).sq() + IV(r_iv.hi).sq()))
        / (IV(1) + sqrt_iv(IV(1) - IV(r_iv.hi).sq()))
    ).round().hi
    target = Fraction(1707, 1000)
    assert psi_lo > target, f"Cert 2 psi_lo {psi_lo} <= {target}"
    return {
        "boxes": boxes,
        "min_margin_gt": min_margin,
        "psi_lo": psi_lo,
        "psi_hi": psi_hi,
        "target": target,
    }


# ---------------------------------------------------------------------------
# Certificate 3: Uniform Real Branch 1 Upper Bound (Real Eigenvalues)
# ---------------------------------------------------------------------------

def verify_cert3_branch1(rho: Fraction, upper_bound: Fraction) -> dict:
    """Certify Psi_1(s, alpha; rho) < upper_bound on [0, pi/4] x [0, 1]."""
    c_rho = (Fraction(1) - rho * rho) / (Fraction(2) * rho)
    # Domain: s in [0, pi_hi/4], alpha in [0, 1]
    s_max = PI_QUARTER_IV.hi
    stack = [(Fraction(0), s_max, Fraction(0), Fraction(1))]
    boxes = 0
    max_hi = Fraction(0)
    while stack:
        s_lo, s_hi, a_lo, a_hi = stack.pop()
        s_iv = IV(s_lo, s_hi)
        a_iv = IV(a_lo, a_hi)
        # 1 - alpha^2 on [a_lo, a_hi]
        om_a2 = IV(Fraction(1) - a_hi * a_hi, Fraction(1) - a_lo * a_lo)
        # u1 = s*(1+a), u2 = s*(1-a), 2*a*s <= pi/2, 2*s <= pi/2
        two_s = IV(2 * s_lo, 2 * s_hi)
        two_as = IV(2 * a_lo * s_lo, 2 * a_hi * s_hi)
        u1 = IV(s_lo * (1 + a_lo), s_hi * (1 + a_hi))
        u2 = IV(s_lo * (1 - a_hi), s_hi * (1 - a_lo))
        sinc_2s = sinc_iv(two_s)
        sinc_2as = sinc_iv(two_as)
        sinc_u1 = sinc_iv(u1)
        sinc_u2 = sinc_iv(u2)
        D = (sinc_2s - IV(c_rho) * s_iv * om_a2 * sinc_u1 * sinc_u2).round()
        if D.lo <= 0:
            # Subdivide along wider dimension
            if (s_hi - s_lo) >= (a_hi - a_lo):
                mid = (s_lo + s_hi) / 2
                stack.append((s_lo, mid, a_lo, a_hi))
                stack.append((mid, s_hi, a_lo, a_hi))
            else:
                mid = (a_lo + a_hi) / 2
                stack.append((s_lo, s_hi, a_lo, mid))
                stack.append((s_lo, s_hi, mid, a_hi))
            continue
        # r = alpha * sinc(2*alpha*s) / D, t = sqrt(1 - alpha^2) * sinc(2*alpha*s) / D
        # Note: r^2 + t^2 = (sinc(2*alpha*s) / D)^2!
        # Let q = sinc(2*alpha*s) / D > 0. Then:
        #   r = alpha * q,  t = sqrt(1 - alpha^2) * q,  sqrt(t^2 + r^2) = q!
        # OMG! Psi(r, t) = q * (sqrt(1 - alpha^2) + 1) / (1 + sqrt(1 - alpha^2 * q^2))!
        # Let's double check: t + sqrt(t^2 + r^2) = (sqrt(1 - a^2) + 1) * q!
        # And r = a * q, so we only need a_hi * q_hi < 1!
        q_iv = (sinc_2as / D).round()
        r_hi = a_hi * q_iv.hi
        num_hi = q_iv.hi * (Fraction(1) + sqrt_rat_iv(Fraction(1) - a_lo * a_lo).hi)
        if r_hi < Fraction(1):
            den_lo = Fraction(1) + sqrt_rat_iv(Fraction(1) - r_hi * r_hi).lo
        else:
            # Mathematically r in [0, 1), so 1 + sqrt(1 - r^2) >= 1 always holds
            den_lo = Fraction(1)
        psi_hi = (IV(num_hi) / IV(den_lo)).round().hi
        if psi_hi < upper_bound:
            boxes += 1
            if psi_hi > max_hi:
                max_hi = psi_hi
        else:
            assert max(s_hi - s_lo, a_hi - a_lo) > Fraction(1, 10**6), (
                f"Branch 1 bound failed at s=[{s_lo},{s_hi}], a=[{a_lo},{a_hi}], psi_hi={psi_hi}"
            )
            if (s_hi - s_lo) >= (a_hi - a_lo):
                mid = (s_lo + s_hi) / 2
                stack.append((s_lo, mid, a_lo, a_hi))
                stack.append((mid, s_hi, a_lo, a_hi))
            else:
                mid = (a_lo + a_hi) / 2
                stack.append((s_lo, s_hi, a_lo, mid))
                stack.append((s_lo, s_hi, mid, a_hi))
    return {"rho": rho, "boxes": boxes, "max_hi": max_hi, "bound": upper_bound}


# ---------------------------------------------------------------------------
# Certificate 4: Uniform Real Branch 2 Upper Bound (Conjugate Eigenvalues)
# ---------------------------------------------------------------------------

def verify_cert4_branch2(rho: Fraction, upper_bound: Fraction) -> dict:
    """Certify Branch 2 tail (sigma >= 5/2) and compact wedge [0, pi/4] x [0, 5/2]."""
    # 4a. Exact tail bound: for sigma >= 5/2, Psi <= (2 + sqrt(29))/5 < 1478/1000
    tail_bound = Fraction(1478, 1000)
    # Check (5 * 1478 - 2000)^2 > 29 * 1000^2
    assert (5 * 1478 - 2000) ** 2 > 29 * (1000 ** 2)
    assert tail_bound < upper_bound

    # 4b. Compact wedge (u, sigma) in [0, pi_hi/4] x [0, 5/2]
    c_rho = (Fraction(1) - rho * rho) / (Fraction(2) * rho)
    u_max = PI_QUARTER_IV.hi
    sig_max = Fraction(5, 2)
    stack = [(Fraction(0), u_max, Fraction(0), sig_max)]
    boxes = 0
    max_hi = Fraction(0)
    min_p = None
    while stack:
        u_lo, u_hi, g_lo, g_hi = stack.pop()
        u_iv = IV(u_lo, u_hi)
        g_iv = IV(g_lo, g_hi)
        # p(u, g; rho) = (sinc(2u) - c_rho * u * (g^2 * sinhc(g*u)^2 + sinc(u)^2)) / sinhc(2*g*u)
        sinc_2u = sinc_iv(IV(2 * u_lo, 2 * u_hi))
        sinc_u = sinc_iv(u_iv)
        gu_iv = IV(g_lo * u_lo, g_hi * u_hi)
        sinhc_gu = sinhc_iv(gu_iv)
        sinhc_2gu = sinhc_iv(IV(2 * g_lo * u_lo, 2 * g_hi * u_hi))
        num_p = (
            sinc_2u - IV(c_rho) * u_iv * (g_iv.sq() * sinhc_gu.sq() + sinc_u.sq())
        ).round()
        if num_p.lo <= 0:
            # Subdivide
            if (u_hi - u_lo) * 3 >= (g_hi - g_lo):
                mid = (u_lo + u_hi) / 2
                stack.append((u_lo, mid, g_lo, g_hi))
                stack.append((mid, u_hi, g_lo, g_hi))
            else:
                mid = (g_lo + g_hi) / 2
                stack.append((u_lo, u_hi, g_lo, mid))
                stack.append((u_lo, u_hi, mid, g_hi))
            continue
        p_iv = (num_p / sinhc_2gu).round()
        assert p_iv.lo > 0
        # Psi = (1 + sqrt(1 + g^2)) / (p + sqrt(p^2 + g^2))
        # Strictly decreasing in p! For fixed p_lo > 0, check monotonicity in g:
        # Evaluate numerator at g_hi and denominator at (p_lo, g_lo) -> rigorous upper bound!
        num_hi = Fraction(1) + sqrt_rat_iv(Fraction(1) + g_hi * g_hi).hi
        den_lo = p_iv.lo + sqrt_rat_iv(p_iv.lo * p_iv.lo + g_lo * g_lo).lo
        psi_hi = (IV(num_hi) / IV(den_lo)).round().hi
        if psi_hi < upper_bound:
            boxes += 1
            if psi_hi > max_hi:
                max_hi = psi_hi
            if min_p is None or p_iv.lo < min_p:
                min_p = p_iv.lo
        else:
            assert max(u_hi - u_lo, g_hi - g_lo) > Fraction(1, 10**6), (
                f"Branch 2 bound failed at u=[{u_lo},{u_hi}], g=[{g_lo},{g_hi}], psi_hi={psi_hi}"
            )
            if (u_hi - u_lo) * 3 >= (g_hi - g_lo):
                mid = (u_lo + u_hi) / 2
                stack.append((u_lo, mid, g_lo, g_hi))
                stack.append((mid, u_hi, g_lo, g_hi))
            else:
                mid = (g_lo + g_hi) / 2
                stack.append((u_lo, u_hi, g_lo, mid))
                stack.append((u_lo, u_hi, mid, g_hi))
    return {
        "rho": rho,
        "boxes": boxes,
        "max_hi": max_hi,
        "min_p": min_p,
        "bound": upper_bound,
    }


# ---------------------------------------------------------------------------
# Certificate 5: Exact Strip Constant C(S_0, 2) & Vertical-Rectangle Bound
# ---------------------------------------------------------------------------

def verify_cert5_strip_and_rectangle() -> dict:
    # 5a. Exact 1D maximum of F_0(y) = tanh(y)*(pi/(4y) + sqrt(1 + (pi/(4y))^2)):
    #     Logarithmic derivative F_0'(y)/F_0(y) = 2/sinh(2y) - c/(y*sqrt(y^2 + c^2)) (c = pi/4),
    #     so sign(F_0'(y)) = -sign(Q(y)) where Q(y) = sinhc(2y)^2 - 1 - (y/c)^2.
    #     Since Q(y)/y^2 = (4/3 - 16/pi^2) + sum_{k>=2} a_k y^{2k-2} with a_k > 0 for all k>=2
    #     and 4/3 - 16/pi^2 < 0, Q has a unique positive root y_* > 0 and F_0 is strictly
    #     increasing on (0, y_*] and strictly decreasing on [y_*, inf).
    yL = Fraction(6035325698, 10**10)
    yR = Fraction(6035325699, 10**10)
    c_iv = PI_QUARTER_IV
    c_sq = c_iv.sq()
    # Verify 4/3 < 16/pi^2 (i.e. pi^2 < 12)
    assert PI_IV.hi * PI_IV.hi < Fraction(12)
    # Verify Q(yL) < 0 and Q(yR) > 0 -> y_* in (yL, yR)
    QL = (sinhc_rat_iv(2 * yL, bits=110).sq() - IV(1) - IV(yL * yL) / c_sq).round(110)
    QR = (sinhc_rat_iv(2 * yR, bits=110).sq() - IV(1) - IV(yR * yR) / c_sq).round(110)
    assert QL.hi < 0, f"Expected Q(yL) < 0, got {QL}"
    assert QR.lo > 0, f"Expected Q(yR) > 0, got {QR}"
    # Point lower bound at y_pt = 6035325699 / 10^10 (since max_{y>0} F_0(y) >= F_0(y_pt))
    y_pt = Fraction(6035325699, 10**10)
    shP, chP = sinh_cosh_rat_iv(y_pt, bits=110)
    thP = (shP / chP).round(110)
    muP = (c_iv / y_pt).round(110)
    f0_pt_iv = (thP * (muP + sqrt_iv(IV(1) + muP.sq(), bits=110))).round(110)
    # Upper bound on F_0(y_*) over [yL, yR] in a single interval evaluation!
    shL, chL = sinh_cosh_rat_iv(yL, bits=110)
    shR, chR = sinh_cosh_rat_iv(yR, bits=110)
    th_iv = IV((shL / chL).lo, (shR / chR).hi)
    mu_iv = IV((c_iv / yR).lo, (c_iv / yL).hi)
    f0_star_iv = (th_iv * (mu_iv + sqrt_iv(IV(1) + mu_iv.sq(), bits=110))).round(110)
    strip_lb = Fraction(1587659298, 10**9)
    strip_ub_1d = Fraction(158765930, 10**8)
    strip_ub_2d = Fraction(1588, 1000)
    assert f0_pt_iv.lo > strip_lb, f"Strip 1D LB failed: {f0_pt_iv.lo}"
    assert f0_star_iv.hi < strip_ub_1d, f"Strip 1D UB failed: {f0_star_iv.hi}"

    # 5b. Global 2D upper bound on Psi_{S_0}(0, b, y) <= strip_ub_2d for b in [0, pi/2], y >= 0
    #     Tail y >= 5/2: t <= (pi/2)/(2y) <= pi/10, so Psi <= pi/10 + sqrt(1 + (pi/10)^2) < 1364/1000 < strip_ub_2d.
    t_tail = (PI_IV / 10).round()
    psi_tail_hi = (t_tail + sqrt_iv(IV(1) + t_tail.sq())).hi
    assert psi_tail_hi < Fraction(1364, 1000) < strip_ub_2d

    #     Compact box (b, y) in [0, pi/2] x [0, 5/2]:
    #     Exact monotone factorization:
    #       R(b, y)/(cosh(2y) + cos(b))
    #         = [sinhc(2y)/(cosh(2y) + cos(b))]
    #           * sqrt(1 - (b^2/(b^2 + 4*y^2)) * (1 - sinc(b)^2 / sinhc(2y)^2))
    #     Factor 1 is strictly decreasing in y >= 0 and increasing in b in [0, pi/2].
    #     Inside Factor 2: b^2/(b^2 + 4*y^2) >= b_lo^2/(b_lo^2 + 4*y_hi^2), and
    #     sinc(b)/sinhc(2y) <= sinc(b_lo)/sinhc(2*y_lo) <= 1!
    p2_lo = PI_HALF_IV.lo
    p2_hi = PI_HALF_IV.hi
    p2_sq_hi = p2_hi * p2_hi
    stack = [(Fraction(0), p2_hi, Fraction(0), Fraction(5, 2))]
    boxes = 0
    max_hi = Fraction(0)
    while stack:
        b_lo, b_hi, y_lo, y_hi = stack.pop()
        cos_b_lo = Fraction(0) if b_hi >= p2_lo else sin_cos_rat_iv(b_hi)[1].lo
        ch2y_lo = sinh_cosh_rat_iv(2 * y_lo)[1].lo
        den_lo = ch2y_lo + max(Fraction(0), cos_b_lo)
        rem_b2 = max(Fraction(0), p2_sq_hi - b_lo * b_lo)
        num2_hi = sqrt_rat_iv(rem_b2).hi + sqrt_rat_iv(p2_sq_hi + 4 * y_hi * y_hi).hi
        shc_lo_iv = sinhc_rat_iv(2 * y_lo)
        f1_hi = (IV(shc_lo_iv.hi) / IV(den_lo)).round().hi
        if b_lo > 0:
            w_lo = (b_lo * b_lo) / (b_lo * b_lo + 4 * y_hi * y_hi)
            sinc_b_hi = sinc_rat_iv(b_lo).hi
            ratio_s_hi = min(Fraction(1), (IV(sinc_b_hi) / IV(shc_lo_iv.lo)).round().hi)
            rad_hi = max(Fraction(0), Fraction(1) - w_lo * (Fraction(1) - ratio_s_hi * ratio_s_hi))
            f2_hi = sqrt_rat_iv(rad_hi).hi
        else:
            f2_hi = Fraction(1)
        psi_hi = (IV(f1_hi) * IV(f2_hi) * IV(num2_hi)).round().hi
        if psi_hi < strip_ub_2d:
            boxes += 1
            if psi_hi > max_hi:
                max_hi = psi_hi
        else:
            assert max(b_hi - b_lo, y_hi - y_lo) > Fraction(1, 10**6), (
                f"Strip bound failed at b=[{b_lo},{b_hi}], y=[{y_lo},{y_hi}], psi_hi={psi_hi}"
            )
            if (b_hi - b_lo) >= (y_hi - y_lo):
                mid = (b_lo + b_hi) / 2
                stack.append((b_lo, mid, y_lo, y_hi))
                stack.append((mid, b_hi, y_lo, y_hi))
            else:
                mid = (y_lo + y_hi) / 2
                stack.append((b_lo, b_hi, y_lo, mid))
                stack.append((b_lo, b_hi, mid, y_hi))

    assert Fraction(50, 49) * strip_ub_2d < Fraction(1621, 1000)

    # 5c. Vertical-rectangle closed-form constant pi / (2 * tanh(pi/2)) > 171268/100000
    sh_p2 = sinh_iv(PI_HALF_IV)
    ch_p2 = cosh_iv(PI_HALF_IV)
    tanh_p2 = (sh_p2 / ch_p2).round()
    rect_iv = (PI_HALF_IV / tanh_p2).round()
    rect_lb = Fraction(171268, 100000)
    assert rect_iv.lo > rect_lb, f"Rectangle LB failed: {rect_iv.lo}"

    return {
        "strip_yL": yL,
        "strip_yR": yR,
        "strip_f0_lo": f0_pt_iv.lo,
        "strip_f0_hi": f0_star_iv.hi,
        "strip_lb": strip_lb,
        "strip_ub_1d": strip_ub_1d,
        "strip_ub_2d": strip_ub_2d,
        "strip_boxes": boxes,
        "strip_max_hi": max_hi,
        "rect_lo": rect_iv.lo,
        "rect_hi": rect_iv.hi,
        "rect_lb": rect_lb,
    }


def _fmt_dec(q: Fraction, digits: int = 10) -> str:
    """Exact decimal truncation of a non-negative Fraction without using float."""
    scale = 10 ** digits
    v = (q.numerator * scale) // q.denominator
    whole, frac = divmod(v, scale)
    return f"{whole}.{frac:0{digits}d}"


def run_all_certificates() -> dict:
    ast_counts = audit_ast_zero_float(Path(__file__))
    assert ast_counts == (0, 0, 0), f"AST audit failed: {ast_counts}"
    print(f"[AST] Zero-float audit PASS: {ast_counts}")

    c1 = verify_cert1_uniform_disk()
    print(
        f"[Cert 1] Uniform complex disk (rho in [49/50, 1)): "
        f"boxes={c1['boxes']}, lb>{_fmt_dec(c1['lb_lo'], 8)} > {_fmt_dec(c1['target'], 3)} PASS"
    )

    c2 = verify_cert2_benchmark_ellipse()
    print(
        f"[Cert 2] Benchmark complex ellipse (rho = 99/100): "
        f"boxes={c2['boxes']}, psi in [{_fmt_dec(c2['psi_lo'], 8)}, {_fmt_dec(c2['psi_hi'], 8)}] "
        f"> {_fmt_dec(c2['target'], 3)} PASS"
    )

    c3_49 = verify_cert3_branch1(Fraction(49, 50), Fraction(1604, 1000))
    print(
        f"[Cert 3a] Branch 1 uniform (rho in [49/50, 1)): "
        f"boxes={c3_49['boxes']}, max_hi={_fmt_dec(c3_49['max_hi'], 8)} < 1.604 PASS"
    )
    c3_99 = verify_cert3_branch1(Fraction(99, 100), Fraction(1588, 1000))
    print(
        f"[Cert 3b] Branch 1 benchmark (rho in [99/100, 1)): "
        f"boxes={c3_99['boxes']}, max_hi={_fmt_dec(c3_99['max_hi'], 8)} < 1.588 PASS"
    )

    c4_49 = verify_cert4_branch2(Fraction(49, 50), Fraction(1621, 1000))
    print(
        f"[Cert 4a] Branch 2 uniform (rho in [49/50, 1)): "
        f"boxes={c4_49['boxes']}, max_hi={_fmt_dec(c4_49['max_hi'], 8)} < 1.621, "
        f"min_p>{_fmt_dec(c4_49['min_p'], 6)} PASS"
    )
    c4_99 = verify_cert4_branch2(Fraction(99, 100), Fraction(1605, 1000))
    print(
        f"[Cert 4b] Branch 2 benchmark (rho in [99/100, 1)): "
        f"boxes={c4_99['boxes']}, max_hi={_fmt_dec(c4_99['max_hi'], 8)} < 1.605, "
        f"min_p>{_fmt_dec(c4_99['min_p'], 6)} PASS"
    )

    # Check strict separations
    assert Fraction(1604, 1000) < Fraction(1621, 1000) < Fraction(1664, 1000)
    assert Fraction(1588, 1000) < Fraction(1605, 1000) < Fraction(1707, 1000)

    c5 = verify_cert5_strip_and_rectangle()
    print(
        f"[Cert 5] Strip 1D F_0(y_*) in [{_fmt_dec(c5['strip_f0_lo'], 10)}, "
        f"{_fmt_dec(c5['strip_f0_hi'], 10)}] (y_* in [{_fmt_dec(c5['strip_yL'], 10)}, {_fmt_dec(c5['strip_yR'], 10)}]); "
        f"2D C(S_0, 2) <= {_fmt_dec(c5['strip_max_hi'], 10)} < 1.588 (boxes_2d={c5['strip_boxes']}); "
        f"rect pi/(2*tanh(pi/2)) > {_fmt_dec(c5['rect_lo'], 8)} > 1.71268 PASS"
    )

    print("ALL_ZERO_FLOAT_CERTIFICATES_PASS")
    return {
        "ast": ast_counts,
        "c1": c1,
        "c2": c2,
        "c3_49": c3_49,
        "c3_99": c3_99,
        "c4_49": c4_49,
        "c4_99": c4_99,
        "c5": c5,
    }


if __name__ == "__main__":
    run_all_certificates()
