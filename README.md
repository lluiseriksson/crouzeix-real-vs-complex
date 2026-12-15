# Real versus Complex Spectral Constants on Symmetric Convex Domains: A Negative Answer to Crouzeix's Open Problem 14 at $d = 2$

Author: **Lluis Eriksson**

Companion verification repository for our $d = 2$ resolution of Michel Crouzeix's Open Problem 14 (*SIAM J. Matrix Anal. Appl.* 37(1), 2016, Section 11) on real versus complex numerical-range spectral constants $C_{\mathbb{R}}(\Omega, d)$ vs $C(\Omega, d)$ and $C_{\mathbb{R}, cb}(\Omega, d)$ vs $C_{cb}(\Omega, d)$ on real-symmetric convex domains $\Omega = \overline{\Omega}$.

## Main Results

1. **Realification and Dimension-Free Equality (Proposition 1.1):** For every convex domain $\Omega = \overline{\Omega}$ and all $d \ge 1$, $C(\Omega, d) \le C_{\mathbb{R}}(\Omega, 2d) \le C(\Omega, 2d)$ and $C_{cb}(\Omega, d) \le C_{\mathbb{R}, cb}(\Omega, 2d) \le C_{cb}(\Omega, 2d)$; hence $C_{\mathbb{R}}(\Omega) = C(\Omega)$ and $C_{\mathbb{R}, cb}(\Omega) = C_{cb}(\Omega)$.
2. **Exact $2 \times 2$ Spectral Constant Identity & Real-Symmetric Blaschke Factor (Proposition 1.2):** Self-contained algebraic proof via a rank-one Stein certificate of $\psi_{\mathbb{D}}(B) = \psi_{cb, \mathbb{D}}(B) = \Psi(r, t) = \max\bigl(1, (t + \sqrt{t^2 + r^2})/(1 + \sqrt{1 - r^2})\bigr)$, yielding $C_{\mathbb{R}}(\Omega, 2) = C_{\mathbb{R}, cb}(\Omega, 2)$, $C(\Omega, 2) = C_{cb}(\Omega, 2)$, and real-symmetric optimal Blaschke factors for real $2 \times 2$ matrices.
3. **Uniform Continuum Separation & Asymmetry of High-Value Matrices (Theorem 1.3 & Corollary 1.4):** On the smooth, real-analytic, strictly convex, doubly symmetric bounded domains $\Omega_\rho = \arctan(\rho\mathbb{D})$, for every $\rho \in [\frac{49}{50}, 1)$,
   $$C_{\mathbb{R}}(\Omega_\rho, 2) = C_{\mathbb{R}, cb}(\Omega_\rho, 2) < \frac{1621}{1000} < \frac{1664}{1000} < C(\Omega_\rho, 2) = C_{cb}(\Omega_\rho, 2),$$
   and at $\rho = \frac{99}{100}$, $C_{\mathbb{R}}(\Omega_{99/100}, 2) < \frac{1605}{1000} < \frac{1707}{1000} < C(\Omega_{99/100}, 2)$. Every $2 \times 2$ matrix with $W(A) \subset \Omega_\rho$ and $\psi_{\Omega_\rho}(A) \ge \frac{1621}{1000}$ satisfies $\overline{W(A)} \ne W(A)$ and $-W(A) \ne W(A)$.
4. **Self-Contained Exact Strip Constant & Computer-Free Vertical-Rectangle Separation (Theorem 1.5):** Analytic proof via Mittag-Leffler series and AM-GM that $C(S_0, 2) = C_{\mathbb{R}}(S_0, 2) = F_0(y_*) \in [\frac{1587659298}{10^9}, \frac{158765930}{10^8}]$ (refining the seventh decimal digit of Crouzeix's 2016 numerical estimate $1.5876598$), combined with Schwarz reflection and Poincaré metric distortion to yield a completely computer-free separation $C_{\mathbb{R}}(R_L, 2) < C(R_L, 2)$ for all sufficiently tall vertical rectangles $R_L = (-1, 1) \times (-L - 1, L + 1)$, with $C(R_L, 2) \ge \frac{\pi}{2\tanh(\pi/2)} > \frac{171268}{100000}$ for all $L > 0$.

## Verification Layers

- `verify/verify_zero_float.py`: Pure `int` / `fractions.Fraction` exact rational interval verifier with built-in AST `(0, 0, 0)` zero-float audit.
- `verify/hp_check.py`: 50-digit `mpmath` cross-check (`HP_ALL_PASS`).
- `lean/CrouzeixRealVsComplex.lean`: Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`/`Classical.choice`, axioms $\subseteq \{\texttt{propext}\}$).
- `tests/test_verify.py`: `pytest -W error` suite with adversarial negative controls, constant synchronization, and hygiene checks.
- `paper/main.tex` & `paper/main.pdf`: Full LaTeX manuscript (0 warnings, 0 overfull/underfull hboxes).

## Reproducing Locally

```bash
python verify/hp_check.py
python verify/verify_zero_float.py
pytest -W error tests/test_verify.py
lean -DwarningAsError=true lean/CrouzeixRealVsComplex.lean
```
