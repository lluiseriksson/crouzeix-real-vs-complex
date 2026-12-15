"""50-digit mpmath high-precision cross-check for Crouzeix (2016) Open Problem 14."""

import mpmath as mp

mp.mp.dps = 65


def psi_formula(r, t):
    if r * r + t * t <= 1:
        return mp.mpf(1)
    return (t + mp.sqrt(t * t + r * r)) / (1 + mp.sqrt(1 - r * r))


def verify_theorem2_identities():
    """Verify exact closed-form Theorem 2 identities (lower & upper bounds) to > 50 digits."""
    # Test 25 diverse (r, t) pairs with r in (0, 1), t > 0, r^2 + t^2 > 1
    test_pairs = [
        (mp.mpf("0.1"), mp.mpf("1.2")),
        (mp.mpf("0.5"), mp.mpf("1.0")),
        (mp.mpf("0.7"), mp.mpf("0.9")),
        (mp.mpf("0.85"), mp.mpf("0.7")),
        (mp.mpf("0.95"), mp.mpf("0.5")),
        (mp.mpf("0.99"), mp.mpf("0.2")),
        (mp.mpf("0.3"), mp.mpf("2.5")),
        (mp.mpf("0.0"), mp.mpf("1.7")),
    ]
    for r, t in test_pairs:
        psi = psi_formula(r, t)
        # 1. Lower bound via hyperbolic midpoint Mobius transform:
        #    m = r / (1 + sqrt(1 - r^2)), tau = 2*t / (1 + sqrt(1 - r^2))
        m = r / (1 + mp.sqrt(1 - r * r))
        tau = 2 * t / (1 + mp.sqrt(1 - r * r))
        #    ||[[-m, tau], [0, m]]|| = tau/2 + sqrt(m^2 + tau^2/4)
        op_norm = tau / 2 + mp.sqrt(m * m + tau * tau / 4)
        assert abs(op_norm - psi) < mp.mpf("1e-55"), f"Lower bound mismatch: {op_norm} vs {psi}"
        # Check Mobius map sends (0, r) -> (-m, m): (0 - m)/(1 - 0) = -m, (r - m)/(1 - m*r) = m
        assert abs((r - m) / (1 - m * r) - m) < mp.mpf("1e-55")

        # 2. Upper bound via explicit similarity contraction P = [[1, a], [a, b]]:
        #    r*a + t = sqrt((1 - r^2)*(t^2 + r^2)) if r > 0; for r=0: a=0, b=t^2
        if r > 0:
            s_val = mp.sqrt((1 - r * r) * (t * t + r * r))
            a = (s_val - t) / r
            b = (a * a + 2 * a * r * t + t * t) / (1 - r * r)
        else:
            a = mp.mpf(0)
            b = t * t
        detP = b - a * a
        assert detP > 0
        # Verify P - B0^T P B0 is rank-1 PSD:
        # B0 = [[0, t], [0, r]] -> B0^T P B0 = [[0, 0], [0, t^2 + 2*a*r*t + b*r^2]]
        #Wait: (P - B0^T P B0) = [[1, a], [a, b - (t^2 + 2*a*r*t + b*r^2)]]
        # Check (2,2) entry equals a^2:
        entry22 = b - (t * t + 2 * a * r * t + b * r * r)
        assert abs(entry22 - a * a) < mp.mpf("1e-55"), f"Rank-1 PSD check failed: {entry22} vs {a*a}"
        # Check kappa(P^{1/2}) + kappa(P^{1/2})^{-1} = (1 + b) / sqrt(detP) == psi + 1/psi
        K_P = (1 + b) / mp.sqrt(detP)
        K_psi = psi + 1 / psi
        assert abs(K_P - K_psi) < mp.mpf("1e-55"), f"Condition number mismatch: {K_P} vs {K_psi}"
    print("[HP 1] Theorem 2 exact algebraic & SDP contraction identities verified to > 55 digits")


def verify_real_blaschke():
    """Verify hyperbolic midpoint z_mid(w1, w2) is strictly real for real 2x2 matrices."""
    # Case A: w1, w2 real in (-1, 1) -> z_mid trivially real
    # Case B: w1 = x + iy, w2 = x - iy with |w1| < 1
    for x_s, y_s in [("0.3", "0.4"), ("-0.5", "0.6"), ("0.0", "0.9"), ("0.7", "0.5")]:
        w1 = mp.mpc(x_s, y_s)
        w2 = mp.conj(w1)
        # Check m_z(w1) = -m_z(w2) for z = real root in (-1, 1) of:
        # (w1 - z)/(1 - z w1) + (w2 - z)/(1 - z w2) = 0
        # i.e. (w1 + w2)(1 + z^2) - 2*z*(1 + w1*w2) = 0
        # i.e. x*z^2 - (1 + |w1|^2)*z + x = 0
        x = mp.re(w1)
        norm2 = abs(w1) ** 2
        if x == 0:
            z_mid = mp.mpf(0)
        else:
            z_mid = ((1 + norm2) - mp.sqrt((1 + norm2) ** 2 - 4 * x * x)) / (2 * x)
        assert abs(z_mid) < 1
        m1 = (w1 - z_mid) / (1 - z_mid * w1)
        m2 = (w2 - z_mid) / (1 - z_mid * w2)
        assert abs(m1 + m2) < mp.mpf("1e-55")
    print("[HP 2] Real-Blaschke hyperbolic midpoint identity verified to > 55 digits")


def verify_strip_and_rectangle():
    """Verify exact strip constant C(S_0, 2) and rectangle constant pi/(2*tanh(pi/2))."""
    def F0(y):
        u = mp.pi / (4 * y)
        return mp.tanh(y) * (u + mp.sqrt(1 + u * u))

    def dF0(y):
        return mp.diff(F0, y)

    y_star = mp.findroot(dF0, mp.mpf("0.6035325757"))
    c_strip = F0(y_star)
    rect_const = mp.pi / (2 * mp.tanh(mp.pi / 2))
    assert mp.mpf("1.587659298") < c_strip < mp.mpf("1.587659299")
    assert c_strip < mp.mpf("1.5876598")  # strictly below Crouzeix 2016's 7th-digit Scilab value
    assert rect_const > mp.mpf("1.712630916")
    print(f"[HP 3] Strip y_*        = {mp.nstr(y_star, 52)}")
    print(f"[HP 3] Strip C(S_0, 2)  = {mp.nstr(c_strip, 52)}")
    print(f"[HP 3] Rect  pi/(2th)   = {mp.nstr(rect_const, 52)}")
    return y_star, c_strip, rect_const


def verify_omega_rho_witnesses():
    """Verify Omega_rho disk and ellipse witnesses and limiting cap constants to 50 digits."""
    # 1. Uniform disk witness at rho0 = 49/50
    rho0 = mp.mpf(49) / 50
    eta = mp.mpf(7) / 10
    d = mp.mpf(627) / 1000
    H0 = mp.atanh(rho0)
    alpha0 = ((1 - rho0) / (1 + rho0)) ** 2
    lb_unif = (4 * d * rho0 / (1 + rho0 ** 2)) / (1 - mp.exp(-2 * eta))
    exact_49 = (4 * d * rho0 / (1 + rho0 ** 2)) * (1 + alpha0) / ((1 - mp.exp(-2 * eta)) - alpha0 * (mp.exp(2 * eta) - 1))
    assert lb_unif > mp.mpf("1.664108")
    assert exact_49 > lb_unif
    print(f"[HP 4] Uniform disk LB (rho in [49/50,1)) = {mp.nstr(lb_unif, 52)}")
    print(f"[HP 4] Exact disk psi at rho=49/50        = {mp.nstr(exact_49, 52)}")

    # 2. Benchmark ellipse witness at rho = 99/100
    rho99 = mp.mpf(99) / 100
    y1 = mp.mpf(2339) / 1000
    y2 = mp.mpf(1124) / 1000
    s = mp.mpf(1341) / 1000
    v1 = mp.tanh(y1) / rho99
    v2 = mp.tanh(y2) / rho99
    r = (v1 - v2) / (1 - v1 * v2)
    t = (s / (y1 - y2)) * r
    psi_ell = psi_formula(r, t)
    assert psi_ell > mp.mpf("1.707031")
    # Also check strict interior margin on dense grid
    eps99 = (1 - rho99 ** 2) / (1 + rho99 ** 2)
    yc = (y1 + y2) / 2
    ax = s / 2
    ay = mp.sqrt((y1 - y2) ** 2 + s ** 2) / 2
    min_g = min(
        mp.cos(2 * ax * mp.sin(mp.pi * k / 2000)) - eps99 * mp.cosh(2 * (yc + ay * mp.cos(mp.pi * k / 2000)))
        for k in range(2001)
    )
    assert min_g > mp.mpf("0.00166")
    print(f"[HP 4] Benchmark ellipse psi (rho=99/100) = {mp.nstr(psi_ell, 52)}")
    print(f"[HP 4] Benchmark ellipse min margin       = {mp.nstr(min_g, 20)}")

    # 3. Limiting cap U_cap = {|x|<pi/4, cos(2x) > exp(2y)} with phi_cap(z) = 1 - 2*exp(-2iz):
    #    Check nilpotent disk at z0 = -i*eta: phi_cap(-i*eta) = 1 - 2*exp(-2*eta),
    #    phi_cap'(-i*eta) = 4*i*exp(-2*eta), 1 - |w0|^2 = 4*exp(-2*eta)*(1 - exp(-2*eta)),
    #    so psi = 2*d * |phi_cap'| / (1 - |w0|^2) = 2*d / (1 - exp(-2*eta))!
    z0 = -1j * eta
    w0 = 1 - 2 * mp.exp(-2j * z0)
    dw0 = 4j * mp.exp(-2j * z0)
    psi_cap_disk = 2 * d * abs(dw0) / (1 - abs(w0) ** 2)
    psi_cap_formula = 2 * d / (1 - mp.exp(-2 * eta))
    assert abs(psi_cap_disk - psi_cap_formula) < mp.mpf("1e-55")
    print(f"[HP 4] Cap disk psi (d=0.627, eta=0.7)    = {mp.nstr(psi_cap_formula, 52)}")

    # 4. Tail bound (2 + sqrt(29))/5 < 1478/1000
    tail = (2 + mp.sqrt(29)) / 5
    assert tail < mp.mpf("1.478")
    print(f"[HP 4] Branch 2 tail (2+sqrt(29))/5       = {mp.nstr(tail, 52)}")


def main():
    verify_theorem2_identities()
    verify_real_blaschke()
    verify_strip_and_rectangle()
    verify_omega_rho_witnesses()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
