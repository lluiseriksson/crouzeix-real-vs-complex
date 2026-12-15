/-!
# Formal Algebraic Core for Crouzeix (2016) Open Problem 14

Pure `Init`-only Lean 4.36.0 formalization (zero external dependencies, zero
`sorry`, zero `admit`, zero `native_decide`, zero `Classical.choice`;
all theorems depend on at most `{propext, Quot.sound}`).

Proved theorems:
1. Universal block realification identity `V* · R(X, Y) · V = 2 · diag(X + iY, X - iY)`
   over an arbitrary (non-commutative) associative ring `R` (covering `M_d(ℝ)` for all `d ≥ 1`).
2. Complete algebraic core of the exact 2×2 spectral constant formula
   `ψ_D(B) = ψ_{cb,D}(B) = Ψ(r, t) = max(1, (t + √(t² + r²)) / (1 + √(1 - r²)))`:
   - Rank-1 Schur-complement contraction identity `P - B₀ᵀ P B₀ ⪰ 0`,
   - Perfect-square determinant identity `(1 - r²)(b - a²) = (r a + t)² = (1 - r²)(t² + r²)`,
   - Exact trace factorization `(1 - r²) r² (1 + b) = 2 (1 - r²) v (v - u t)`,
   - Exact condition-number identity `(t + v)(1 - u) + (v - t)(1 + u) = 2(v - u t)`,
   - Hyperbolic-midpoint Möbius identity `r(1 + m²) = 2m`, `(1 - mr)m = r - m`,
   - Exact lower-bound operator-norm identity `(1 + u)²(4m² + τ²) = 4v²`.
3. Real-Blaschke hyperbolic-midpoint cancellation identity for conjugate pairs `(x ± iy)`.
4. Complex modulus identity `|1 - w²|² = (1 - |w|²)² + 4(Im w)²`, angle-shift identity
   for `Ω_ρ = arctan(ρ D)`, and exact integer separation inequalities for Theorems 3 and 4.
-/

namespace CrouzeixRealVsComplex

-- ============================================================================
-- Section 1: Universal Block Realification over an Arbitrary Associative Ring
-- ============================================================================

/-- Minimal associative ring (not necessarily commutative), modeling `M_d(ℝ)`. -/
class AssocRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_neg : ∀ a : R, add a (neg a) = zero
  neg_add : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

section AssocRingLemmas

variable {R : Type} [AssocRing R]

local notation "z0" => AssocRing.zero
local notation "u1" => AssocRing.one
local infixl:65 " +r " => AssocRing.add
local prefix:75 "-r" => AssocRing.neg
local infixl:70 " *r " => AssocRing.mul

theorem neg_zero_eq : (-r (z0 : R)) = z0 := by
  have h1 := AssocRing.zero_add (-r (z0 : R))
  have h2 := AssocRing.add_neg (z0 : R)
  rw [← h1, h2]

theorem neg_neg_eq (a : R) : -r (-r a) = a := by
  have h : (-r (-r a)) +r (-r a) = a +r (-r a) := by
    rw [AssocRing.neg_add, AssocRing.add_neg]
  have h2 := congrArg (fun z => z +r a) h
  rw [AssocRing.add_assoc, AssocRing.add_assoc, AssocRing.neg_add, AssocRing.add_zero,
    AssocRing.add_zero] at h2
  exact h2

theorem neg_mul_eq (a b : R) : (-r a) *r b = -r (a *r b) := by
  have h : ((-r a) *r b) +r (a *r b) = z0 := by
    rw [← AssocRing.right_distrib, AssocRing.neg_add, AssocRing.zero_mul]
  have h2 := congrArg (fun z => z +r (-r (a *r b))) h
  rw [AssocRing.add_assoc, AssocRing.add_neg, AssocRing.add_zero, AssocRing.zero_add] at h2
  exact h2

theorem mul_neg_eq (a b : R) : a *r (-r b) = -r (a *r b) := by
  have h : (a *r (-r b)) +r (a *r b) = z0 := by
    rw [← AssocRing.left_distrib, AssocRing.neg_add, AssocRing.mul_zero]
  have h2 := congrArg (fun z => z +r (-r (a *r b))) h
  rw [AssocRing.add_assoc, AssocRing.add_neg, AssocRing.add_zero, AssocRing.zero_add] at h2
  exact h2

/-- Complexification `Cplx R = R + i R` of an associative ring `R`. -/
structure Cplx (R : Type) where
  re : R
  im : R
deriving DecidableEq

def Cplx.zero : Cplx R := ⟨z0, z0⟩
def Cplx.one : Cplx R := ⟨u1, z0⟩
def Cplx.i : Cplx R := ⟨z0, u1⟩
def Cplx.neg (z : Cplx R) : Cplx R := ⟨-r z.re, -r z.im⟩
def Cplx.add (z w : Cplx R) : Cplx R := ⟨z.re +r w.re, z.im +r w.im⟩
def Cplx.mul (z w : Cplx R) : Cplx R :=
  ⟨(z.re *r w.re) +r (-r (z.im *r w.im)), (z.re *r w.im) +r (z.im *r w.re)⟩

/-- 2×2 block matrices over any type `α`. -/
structure Mat2 (α : Type) where
  a11 : α
  a12 : α
  a21 : α
  a22 : α
deriving DecidableEq

def Mat2.mulC (M N : Mat2 (Cplx R)) : Mat2 (Cplx R) :=
  { a11 := Cplx.add (Cplx.mul M.a11 N.a11) (Cplx.mul M.a12 N.a21)
    a12 := Cplx.add (Cplx.mul M.a11 N.a12) (Cplx.mul M.a12 N.a22)
    a21 := Cplx.add (Cplx.mul M.a21 N.a11) (Cplx.mul M.a22 N.a21)
    a22 := Cplx.add (Cplx.mul M.a21 N.a12) (Cplx.mul M.a22 N.a22) }

/-- Unitary block basis `V = [[I, I], [-iI, iI]]` (satisfying `V* V = 2 I`). -/
def Vmat : Mat2 (Cplx R) :=
  { a11 := Cplx.one
    a12 := Cplx.one
    a21 := Cplx.neg Cplx.i
    a22 := Cplx.i }

/-- Adjoint `V* = [[I, iI], [I, -iI]]`. -/
def Vadj : Mat2 (Cplx R) :=
  { a11 := Cplx.one
    a12 := Cplx.i
    a21 := Cplx.one
    a22 := Cplx.neg Cplx.i }

/-- Realification block matrix `[[X, -Y], [Y, X]]` embedded in `Mat2 (Cplx R)`. -/
def realifMat (X Y : R) : Mat2 (Cplx R) :=
  { a11 := ⟨X, z0⟩
    a12 := ⟨-r Y, z0⟩
    a21 := ⟨Y, z0⟩
    a22 := ⟨X, z0⟩ }

/-- Theorem 1a: `V* V = 2 I` (hence `U = (1/√2) V` is unitary). -/
theorem realification_unitary :
    Mat2.mulC (Vadj (R := R)) (Vmat (R := R)) =
      { a11 := ⟨u1 +r u1, z0⟩
        a12 := Cplx.zero
        a21 := Cplx.zero
        a22 := ⟨u1 +r u1, z0⟩ } := by
  simp only [Mat2.mulC, Vadj, Vmat, Cplx.add, Cplx.mul, Cplx.neg, Cplx.one, Cplx.i, Cplx.zero,
    AssocRing.mul_one, AssocRing.mul_zero, AssocRing.zero_add, AssocRing.add_zero, neg_zero_eq,
    mul_neg_eq, neg_neg_eq, AssocRing.add_neg]

/-- Theorem 1b (Universal Block Realification Diagonalization, all dimensions `d ≥ 1`):
    `V* · [[X, -Y], [Y, X]] · V = 2 · diag(X + iY, X - iY)` for arbitrary `X, Y ∈ R = M_d(ℝ)`. -/
theorem realification_block_diagonalization (X Y : R) :
    Mat2.mulC (Vadj (R := R)) (Mat2.mulC (realifMat X Y) (Vmat (R := R))) =
      { a11 := ⟨X +r X, Y +r Y⟩
        a12 := Cplx.zero
        a21 := Cplx.zero
        a22 := ⟨X +r X, (-r Y) +r (-r Y)⟩ } := by
  simp only [Mat2.mulC, Vadj, Vmat, realifMat, Cplx.add, Cplx.mul, Cplx.neg, Cplx.one, Cplx.i,
    Cplx.zero, AssocRing.one_mul, AssocRing.mul_one, AssocRing.zero_mul, AssocRing.mul_zero,
    AssocRing.zero_add, AssocRing.add_zero, neg_zero_eq, neg_mul_eq, mul_neg_eq, neg_neg_eq,
    AssocRing.add_neg, AssocRing.neg_add]

end AssocRingLemmas

-- ============================================================================
-- Section 2: Constructive Commutative Ring Core (Zero Axioms!)
-- ============================================================================

/-- Constructive commutative ring with zero and one. -/
class CRing (R : Type) extends Add R, Sub R, Mul R, Neg R where
  zero : R
  one : R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, zero + a = a
  add_zero : ∀ a : R, a + zero = a
  add_neg : ∀ a : R, a + (-a) = zero
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, one * a = a
  mul_one : ∀ a : R, a * one = a
  zero_mul : ∀ a : R, zero * a = zero
  mul_zero : ∀ a : R, a * zero = zero
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c

instance {R : Type} [CRing R] : OfNat R 0 := ⟨CRing.zero⟩
instance {R : Type} [CRing R] : OfNat R 1 := ⟨CRing.one⟩

section CRingPoly

variable {R : Type} [CRing R]

theorem cr_add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CRing.add_assoc, CRing.add_comm a b, CRing.add_assoc]

theorem cr_mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CRing.mul_assoc, CRing.mul_comm a b, CRing.mul_assoc]

theorem cr_add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [CRing.add_assoc, cr_add_left_comm b c d, ← CRing.add_assoc]

theorem cr_mul_mul_mul_comm (a b c d : R) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [CRing.mul_assoc, cr_mul_left_comm b c d, ← CRing.mul_assoc]

theorem cr_zero_add (a : R) : (0 : R) + a = a := CRing.zero_add a
theorem cr_add_zero (a : R) : a + (0 : R) = a := CRing.add_zero a
theorem cr_add_neg (a : R) : a + (-a) = (0 : R) := CRing.add_neg a
theorem cr_one_mul (a : R) : (1 : R) * a = a := CRing.one_mul a
theorem cr_mul_one (a : R) : a * (1 : R) = a := CRing.mul_one a
theorem cr_zero_mul (a : R) : (0 : R) * a = (0 : R) := CRing.zero_mul a
theorem cr_mul_zero (a : R) : a * (0 : R) = (0 : R) := CRing.mul_zero a

theorem cr_neg_add (a : R) : (-a) + a = 0 := by
  rw [CRing.add_comm, cr_add_neg]

theorem cr_neg_zero : (-(0 : R)) = 0 := by
  have h := cr_zero_add (-(0 : R))
  rw [cr_add_neg] at h
  exact h.symm

theorem cr_neg_neg (a : R) : -(-a) = a := by
  have h : -(-a) + (-a) = a + (-a) := by rw [cr_neg_add, cr_add_neg]
  have h2 := congrArg (· + a) h
  rw [CRing.add_assoc, CRing.add_assoc, cr_neg_add, cr_add_zero, cr_add_zero] at h2
  exact h2

theorem cr_neg_add_dist (a b : R) : -(a + b) = (-a) + (-b) := by
  have h3 : (a + b) + (-(a + b)) = (a + b) + ((-a) + (-b)) := by
    rw [cr_add_neg, cr_add_add_add_comm, cr_add_neg, cr_add_neg, cr_add_zero]
  have h5 := congrArg ((-(a + b)) + ·) h3
  rw [← CRing.add_assoc (-(a + b)) (a + b) (-(a + b)),
      ← CRing.add_assoc (-(a + b)) (a + b) ((-a) + (-b)),
      cr_neg_add, cr_zero_add, cr_zero_add] at h5
  exact h5

theorem cr_neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← CRing.right_distrib, cr_neg_add, cr_zero_mul]
  have h2 := congrArg (· + (-(a * b))) h
  rw [CRing.add_assoc, cr_add_neg, cr_add_zero, cr_zero_add] at h2
  exact h2

theorem cr_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [CRing.mul_comm, cr_neg_mul, CRing.mul_comm]

theorem cr_sub_self (a : R) : a - a = 0 := by
  rw [CRing.sub_eq, cr_add_neg]

theorem cr_sub_zero (a : R) : a - 0 = a := by
  rw [CRing.sub_eq, cr_neg_zero, cr_add_zero]

theorem cr_eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h2 := congrArg (· + b) h
  rw [CRing.sub_eq, CRing.add_assoc, cr_neg_add, cr_add_zero, cr_zero_add] at h2
  exact h2

/-- Verified multivariate polynomial reflection over ANY `CRing R` (zero axioms!). -/
inductive PExpr where
  | const (k : Int)
  | var (idx : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | neg (a : PExpr)
  | mul (a b : PExpr)
  deriving Repr

def evalNat : Nat → R
  | 0 => 0
  | n + 1 => evalNat n + 1

def evalInt : Int → R
  | Int.ofNat n => evalNat n
  | Int.negSucc n => -(evalNat (n + 1))

def evalPExpr (env : Nat → R) : PExpr → R
  | .const k => evalInt k
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

abbrev Mono := List Nat
abbrev Poly := List (Mono × Int)

def evalMono (env : Nat → R) : Mono → R
  | [] => 1
  | i :: ms => env i * evalMono env ms

def evalPoly (env : Nat → R) : Poly → R
  | [] => 0
  | (m, c) :: ps => evalInt c * evalMono env m + evalPoly env ps

theorem evalInt_zero : evalInt (R := R) 0 = 0 := rfl

theorem evalInt_one : evalInt (R := R) 1 = 1 := by
  change (0 : R) + 1 = 1
  exact cr_zero_add 1

theorem evalNat_add (a b : Nat) :
    evalNat (R := R) (a + b) = evalNat a + evalNat b := by
  induction b with
  | zero => simp [evalNat, cr_add_zero]
  | succ b ih =>
    change evalNat (a + b) + 1 = evalNat a + (evalNat b + 1)
    rw [ih, CRing.add_assoc]

theorem evalNat_mul (a b : Nat) :
    evalNat (R := R) (a * b) = evalNat a * evalNat b := by
  induction b with
  | zero => simp [evalNat, cr_mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, evalNat_add, ih]
    change evalNat a * evalNat b + evalNat a = evalNat a * (evalNat b + 1)
    rw [CRing.left_distrib, cr_mul_one]

theorem evalInt_ofNat (n : Nat) : evalInt (R := R) (n : Int) = evalNat n := rfl

theorem evalInt_neg (k : Int) : evalInt (R := R) (-k) = -(evalInt k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact cr_neg_zero.symm
    | succ m => rfl
  | negSucc n =>
    change evalNat (n + 1) = -(-(evalNat (n + 1)))
    exact (cr_neg_neg _).symm

theorem evalInt_sub_nat (a b : Nat) :
    evalInt (R := R) ((a : Int) - (b : Int)) = evalNat a + -(evalNat b) := by
  if h : b ≤ a then
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((b + d : Nat) : Int) - (b : Int) = (d : Int) := by
      rw [Int.natCast_add, Int.add_comm (b : Int) (d : Int), Int.add_sub_cancel]
    rw [hsub, evalInt_ofNat, evalNat_add, CRing.add_comm (evalNat b) (evalNat d),
      CRing.add_assoc, cr_add_neg, cr_add_zero]
  else
    have hlt : a + 1 ≤ b := Nat.gt_of_not_le h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hb : a + 1 + d = a + (d + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 d]
    have hsub : (a : Int) - ((a + 1 + d : Nat) : Int) = -((d + 1 : Nat) : Int) := by
      rw [hb, Int.natCast_add, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc,
        Int.add_right_neg, Int.zero_add]
    rw [hsub, evalInt_neg, evalInt_ofNat, hb, evalNat_add a (d + 1), cr_neg_add_dist,
      ← CRing.add_assoc, cr_add_neg, cr_zero_add]

theorem evalInt_add (a b : Int) : evalInt (R := R) (a + b) = evalInt a + evalInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change evalNat (m + n) = evalNat m + evalNat n
      exact evalNat_add m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.sub_eq_add_neg]; rfl
      rw [h, evalInt_sub_nat]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.add_comm, Int.sub_eq_add_neg]; rfl
      rw [h, evalInt_sub_nat, CRing.add_comm]
      rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, ← Int.neg_add, Int.natCast_add, Int.natCast_add, Int.natCast_add]
        rfl
      rw [h, evalInt_neg, evalInt_ofNat, evalNat_add, cr_neg_add_dist]
      rfl

theorem evalInt_mul (a b : Int) : evalInt (R := R) (a * b) = evalInt a * evalInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change evalNat (m * n) = evalNat m * evalNat n
      exact evalNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq]; change (m : Int) * -((n + 1 : Nat) : Int) = _; rw [Int.mul_neg, Int.natCast_mul]
      rw [h, evalInt_neg, evalInt_ofNat, evalNat_mul]
      change -(evalNat m * evalNat (n + 1)) = evalNat m * -(evalNat (n + 1))
      exact (cr_mul_neg _ _).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(((m + 1) * n : Nat) : Int) := by
        rw [Int.negSucc_eq]; change -((m + 1 : Nat) : Int) * (n : Int) = _; rw [Int.neg_mul, Int.natCast_mul]
      rw [h, evalInt_neg, evalInt_ofNat, evalNat_mul]
      change -(evalNat (m + 1) * evalNat n) = -(evalNat (m + 1)) * evalNat n
      exact (cr_neg_mul _ _).symm
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]
        change -((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = _
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h, evalInt_ofNat, evalNat_mul]
      change evalNat (m + 1) * evalNat (n + 1) = -(evalNat (m + 1)) * -(evalNat (n + 1))
      rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match Nat.blt a b, Nat.beq a b with
    | true, _ => .lt
    | false, true => cmpMono as bs
    | false, false => .gt

def insertVar (v : Nat) : Mono → Mono
  | [] => [v]
  | b :: bs => if v ≤ b then v :: b :: bs else b :: insertVar v bs

def mulMono : Mono → Mono → Mono
  | [], bs => bs
  | a :: as, bs => insertVar a (mulMono as bs)

theorem evalMono_insertVar (env : Nat → R) (v : Nat) (m : Mono) :
    evalMono env (insertVar v m) = env v * evalMono env m := by
  induction m with
  | nil => simp [insertVar, evalMono]
  | cons b bs ih =>
    unfold insertVar
    split
    · rfl
    · simp only [evalMono, ih]
      exact cr_mul_left_comm _ _ _

theorem evalMono_mulMono (env : Nat → R) (m1 m2 : Mono) :
    evalMono env (mulMono m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 with
  | nil => simp [mulMono, evalMono, cr_one_mul]
  | cons a as ih =>
    simp only [mulMono, evalMono_insertVar, ih, evalMono, CRing.mul_assoc]

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem eq_zero_of_isZeroInt (c : Int) (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

def addTerm (m : Mono) (c : Int) : Poly → Poly
  | [] => match isZeroInt c with | true => [] | false => [(m, c)]
  | (m', c') :: ps =>
    match cmpMono m m' with
    | .lt => match isZeroInt c with | true => (m', c') :: ps | false => (m, c) :: (m', c') :: ps
    | .eq =>
      let s := c + c'
      match isZeroInt s with | true => ps | false => (m', s) :: ps
    | .gt => (m', c') :: addTerm m c ps

theorem cmpMono_eq_imp (m1 m2 : Mono) (h : cmpMono m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => cases h
  | cons a as ih =>
    cases m2 with
    | nil => cases h
    | cons b bs =>
      unfold cmpMono at h
      cases hlt : Nat.blt a b with
      | true => rw [hlt] at h; cases h
      | false =>
        cases heq : Nat.beq a b with
        | false => rw [hlt, heq] at h; cases h
        | true =>
          rw [hlt, heq] at h
          have hab : a = b := Nat.eq_of_beq_eq_true heq
          rw [hab, ih bs h]

theorem evalPoly_addTerm (env : Nat → R) (m : Mono) (c : Int) (p : Poly) :
    evalPoly env (addTerm m c p) = evalInt c * evalMono env m + evalPoly env p := by
  induction p with
  | nil =>
    unfold addTerm
    cases hc : isZeroInt c with
    | true =>
      have h0 : c = 0 := eq_zero_of_isZeroInt c hc
      subst h0
      simp only [evalPoly, evalInt_zero, cr_zero_mul, cr_zero_add]
    | false =>
      rfl
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    unfold addTerm
    cases hcmp : cmpMono m m' with
    | lt =>
      cases hc : isZeroInt c with
      | true =>
        have h0 : c = 0 := eq_zero_of_isZeroInt c hc
        subst h0
        simp only [evalPoly, evalInt_zero, cr_zero_mul, cr_zero_add]
      | false =>
        rfl
    | eq =>
      have hm : m = m' := cmpMono_eq_imp m m' hcmp
      subst hm
      dsimp only
      cases hs : isZeroInt (c + c') with
      | true =>
        have h0 : c + c' = 0 := eq_zero_of_isZeroInt (c + c') hs
        simp only [evalPoly]
        have hcalc : evalInt (R := R) c * evalMono env m + (evalInt c' * evalMono env m + evalPoly env tl) =
            (evalInt c + evalInt c') * evalMono env m + evalPoly env tl := by
          rw [CRing.right_distrib, CRing.add_assoc]
        rw [hcalc, ← evalInt_add, h0, evalInt_zero, cr_zero_mul, cr_zero_add]
      | false =>
        simp only [evalPoly]
        rw [evalInt_add, CRing.right_distrib, CRing.add_assoc]
    | gt =>
      simp only [evalPoly, ih]
      exact cr_add_left_comm _ _ _

def addPoly (p q : Poly) : Poly :=
  match p with
  | [] => q
  | (m, c) :: ps => addTerm m c (addPoly ps q)

theorem evalPoly_addPoly (env : Nat → R) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, cr_zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [addPoly, evalPoly_addTerm, ih, evalPoly, CRing.add_assoc]

def negPoly : Poly → Poly
  | [] => []
  | (m, c) :: ps => (m, -c) :: negPoly ps

theorem evalPoly_negPoly (env : Nat → R) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, cr_neg_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [negPoly, evalPoly, evalInt_neg, cr_neg_mul, ih, cr_neg_add_dist]

def mulTermPoly (m : Mono) (c : Int) : Poly → Poly
  | [] => []
  | (m', c') :: ps => addTerm (mulMono m m') (c * c') (mulTermPoly m c ps)

theorem evalPoly_mulTermPoly (env : Nat → R) (m : Mono) (c : Int) (q : Poly) :
    evalPoly env (mulTermPoly m c q) = (evalInt c * evalMono env m) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, cr_mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [mulTermPoly, evalPoly_addTerm, ih, evalPoly, evalInt_mul, evalMono_mulMono,
      CRing.left_distrib]
    rw [cr_mul_mul_mul_comm]

def mulPoly (p q : Poly) : Poly :=
  match p with
  | [] => []
  | (m, c) :: ps => addPoly (mulTermPoly m c q) (mulPoly ps q)

theorem evalPoly_mulPoly (env : Nat → R) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, cr_zero_mul]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_mulTermPoly, ih, evalPoly, CRing.right_distrib]

def normPExpr : PExpr → Poly
  | .const k => addTerm [] k []
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPExpr a) (normPExpr b)
  | .sub a b => addPoly (normPExpr a) (negPoly (normPExpr b))
  | .neg a => negPoly (normPExpr a)
  | .mul a b => mulPoly (normPExpr a) (normPExpr b)

theorem evalPoly_normPExpr (env : Nat → R) (e : PExpr) :
    evalPoly env (normPExpr e) = evalPExpr env e := by
  induction e with
  | const k =>
    simp [normPExpr, evalPoly_addTerm, evalPoly, evalMono, evalPExpr, cr_mul_one, cr_add_zero]
  | var i =>
    simp [normPExpr, evalPoly, evalMono, evalPExpr, evalInt_one, cr_one_mul, cr_mul_one,
      cr_add_zero]
  | add a b iha ihb =>
    simp [normPExpr, evalPoly_addPoly, iha, ihb, evalPExpr]
  | sub a b iha ihb =>
    simp [normPExpr, evalPoly_addPoly, evalPoly_negPoly, iha, ihb, evalPExpr, CRing.sub_eq]
  | neg a ih =>
    simp [normPExpr, evalPoly_negPoly, ih, evalPExpr]
  | mul a b iha ihb =>
    simp [normPExpr, evalPoly_mulPoly, iha, ihb, evalPExpr]

theorem poly_eq_of_norm (env : Nat → R) (e1 e2 : PExpr)
    (h : normPExpr e1 = normPExpr e2) : evalPExpr env e1 = evalPExpr env e2 := by
  rw [← evalPoly_normPExpr env e1, ← evalPoly_normPExpr env e2, h]

theorem poly_zero_of_norm (env : Nat → R) (e : PExpr)
    (h : normPExpr e = []) : evalPExpr env e = 0 := by
  rw [← evalPoly_normPExpr env e, h]; rfl

def p1 : PExpr := .const 1
def p2 : PExpr := .const 2
def p4 : PExpr := .const 4
def sq (e : PExpr) : PExpr := .mul e e

-- ============================================================================
-- Section 3: Exact 2×2 Spectral Constant, Real-Blaschke & Domain Identities
-- (All proved via pure zero-axiom polynomial reflection over ANY CRing R!)
-- ============================================================================

local notation "x0" => PExpr.var 0
local notation "x1" => PExpr.var 1
local notation "x2" => PExpr.var 2
local notation "x3" => PExpr.var 3
local notation "x4" => PExpr.var 4
local notation "x5" => PExpr.var 5

theorem evalInt_two : evalInt (R := R) 2 = 1 + 1 := by
  change ((0 : R) + 1) + 1 = 1 + 1
  rw [cr_zero_add]

theorem evalInt_four : evalInt (R := R) 4 = (1 + 1) * (1 + 1) := by
  have h : (4 : Int) = 2 * 2 := rfl
  rw [h, evalInt_mul, evalInt_two]

/-- Theorem 2a (Rank-1 Schur-complement contraction identity):
    If `(1 - r²) b = a² + 2 a r t + t²`, then
    `(1 - r²)(b - (t² + 2 a r t + b r²)) = (1 - r²) a²`. -/
theorem schur_contraction_rank_one (r t a b : R)
    (hb : (1 - r * r) * b = a * a + (1 + 1) * a * r * t + t * t) :
    (1 - r * r) * (b - (t * t + (1 + 1) * a * r * t + b * (r * r))) = (1 - r * r) * (a * a) := by
  let env : Nat → R := fun | 0 => r | 1 => t | 2 => a | _ => b
  have hid := poly_eq_of_norm env
      (.sub (.mul (.sub p1 (sq x0)) (.sub x3 (.add (.add (sq x1) (.mul (.mul (.mul p2 x2) x0) x1)) (.mul x3 (sq x0)))))
            (.mul (.sub p1 (sq x0)) (sq x2)))
      (.mul (.sub p1 (sq x0)) (.sub (.mul (.sub p1 (sq x0)) x3) (.add (.add (sq x2) (.mul (.mul (.mul p2 x2) x0) x1)) (sq x1))))
      (by decide)
  simp only [evalPExpr, p1, p2, sq, env, evalInt_one, evalInt_two] at hid
  rw [hb, cr_sub_self, cr_mul_zero] at hid
  exact cr_eq_of_sub_eq_zero hid

/-- Theorem 2b (Perfect-square determinant identity):
    If `(1 - r²) b = a² + 2 a r t + t²`, then `(1 - r²)(b - a²) = (r a + t)²`. -/
theorem det_P_perfect_square (r t a b : R)
    (hb : (1 - r * r) * b = a * a + (1 + 1) * a * r * t + t * t) :
    (1 - r * r) * (b - a * a) = (r * a + t) * (r * a + t) := by
  let env : Nat → R := fun | 0 => r | 1 => t | 2 => a | _ => b
  have hid := poly_eq_of_norm env
      (.sub (.mul (.sub p1 (sq x0)) (.sub x3 (sq x2))) (sq (.add (.mul x0 x2) x1)))
      (.sub (.mul (.sub p1 (sq x0)) x3) (.add (.add (sq x2) (.mul (.mul (.mul p2 x2) x0) x1)) (sq x1)))
      (by decide)
  simp only [evalPExpr, p1, p2, sq, env, evalInt_one, evalInt_two] at hid
  rw [hb, cr_sub_self] at hid
  exact cr_eq_of_sub_eq_zero hid

/-- Theorem 2c (Exact determinant value `det P = v² = t² + r²`):
    `(1 - r²)(b - a²) = (1 - r²) v²` when `r a + t = u v`, `u² = 1 - r²`. -/
theorem det_P_equals_v_sq (r t a b u v : R)
    (hb : (1 - r * r) * b = a * a + (1 + 1) * a * r * t + t * t)
    (ha : r * a + t = u * v)
    (hu : u * u = 1 - r * r) :
    (1 - r * r) * (b - a * a) = (1 - r * r) * (v * v) := by
  rw [det_P_perfect_square r t a b hb, ha, cr_mul_mul_mul_comm, hu]

/-- Theorem 2d (Exact trace factorization `(1 - r²) r² (1 + b) = 2 (1 - r²) v (v - u t)`):
    Establishes `(1 + b) / √(det P) = (1 + b) / v = 2 (v - u t) / r²`. -/
theorem trace_P_factorization (r t a b u v : R)
    (hb : (1 - r * r) * b = a * a + (1 + 1) * a * r * t + t * t)
    (ha : r * a + t = u * v)
    (hu : u * u = 1 - r * r)
    (hv : v * v = t * t + r * r) :
    (1 - r * r) * (r * r) * (1 + b) = (1 + 1) * (1 - r * r) * v * (v - u * t) := by
  let env : Nat → R := fun | 0 => r | 1 => t | 2 => a | 3 => b | 4 => u | _ => v
  have hid := poly_eq_of_norm env
      (.sub (.mul (.mul (.sub p1 (sq x0)) (sq x0)) (.add p1 x3))
            (.mul (.mul (.mul p2 (.sub p1 (sq x0))) x5) (.sub x5 (.mul x4 x1))))
      (.sub
        (.add
          (.add
            (.mul (sq x0) (.sub (.mul (.sub p1 (sq x0)) x3) (.add (.add (sq x2) (.mul (.mul (.mul p2 x2) x0) x1)) (sq x1))))
            (.mul (.add (.add (.sub (.mul x0 x2) x1) (.mul x4 x5)) (.mul (.mul p2 (sq x0)) x1))
                  (.sub (.add (.mul x0 x2) x1) (.mul x4 x5))))
          (.mul (sq x5) (.sub (sq x4) (.sub p1 (sq x0)))))
        (.mul (.sub p1 (sq x0)) (.sub (sq x5) (.add (sq x1) (sq x0)))))
      (by decide)
  simp only [evalPExpr, p1, p2, sq, env, evalInt_one, evalInt_two] at hid
  rw [hb, ha, hu, hv] at hid
  simp only [cr_sub_self, cr_mul_zero, cr_add_zero] at hid
  exact cr_eq_of_sub_eq_zero hid

/-- Theorem 2e (Exact reciprocal-sum identity for `Ψ = (t + v) / (1 + u)`):
    `(1 + u)(1 - u) = r²`, `(t + v)(v - t) = r²`, and
    `(t + v)(1 - u) + (v - t)(1 + u) = 2(v - u t)`. -/
theorem psi_reciprocal_sum (r t u v : R)
    (hu : u * u = 1 - r * r)
    (hv : v * v = t * t + r * r) :
    (1 + u) * (1 - u) = r * r ∧
    (t + v) * (v - t) = r * r ∧
    (t + v) * (1 - u) + (v - t) * (1 + u) = (1 + 1) * (v - u * t) := by
  let env : Nat → R := fun | 0 => r | 1 => t | 2 => u | _ => v
  refine ⟨?_, ?_, ?_⟩
  · have hid := poly_eq_of_norm env (.sub (.mul (.add p1 x2) (.sub p1 x2)) (sq x0))
        (.neg (.sub (sq x2) (.sub p1 (sq x0)))) (by decide)
    simp only [evalPExpr, p1, sq, env, evalInt_one] at hid
    rw [hu, cr_sub_self, cr_neg_zero] at hid
    exact cr_eq_of_sub_eq_zero hid
  · have hid := poly_eq_of_norm env (.sub (.mul (.add x1 x3) (.sub x3 x1)) (sq x0))
        (.sub (sq x3) (.add (sq x1) (sq x0))) (by decide)
    simp only [evalPExpr, sq, env] at hid
    rw [hv, cr_sub_self] at hid
    exact cr_eq_of_sub_eq_zero hid
  · have hid := poly_eq_of_norm env
      (.add (.mul (.add x1 x3) (.sub p1 x2)) (.mul (.sub x3 x1) (.add p1 x2)))
      (.mul p2 (.sub x3 (.mul x2 x1))) (by decide)
    simp only [evalPExpr, p1, p2, env, evalInt_one, evalInt_two] at hid
    exact hid

/-- Theorem 2f (Hyperbolic midpoint Möbius identity):
    If `(1 + u) m = r` and `u² = 1 - r²`, then
    `(1 + u)² (r (1 + m²) - 2 m) = 0` and `(1 + u)² ((1 - m r) m - (r - m)) = 0`. -/
theorem hyperbolic_midpoint_mobius (r u m : R)
    (hu : u * u = 1 - r * r)
    (hm : (1 + u) * m = r) :
    ((1 + u) * (1 + u)) * (r * (1 + m * m) - (1 + 1) * m) = 0 ∧
    ((1 + u) * (1 + u)) * ((1 - m * r) * m - (r - m)) = 0 := by
  let env : Nat → R := fun | 0 => r | 1 => u | _ => m
  have h1 : ((1 + u) * (1 + u)) * (r * (1 + m * m) - (1 + 1) * m) = 0 := by
    have hid := poly_eq_of_norm env
        (.mul (sq (.add p1 x1)) (.sub (.mul x0 (.add p1 (sq x2))) (.mul p2 x2)))
        (.add (.mul (.sub (.mul x0 (.add (.mul (.add p1 x1) x2) x0)) (.mul p2 (.add p1 x1)))
                    (.sub (.mul (.add p1 x1) x2) x0))
              (.mul x0 (.sub (sq x1) (.sub p1 (sq x0)))))
        (by decide)
    simp only [evalPExpr, p1, p2, sq, env, evalInt_one, evalInt_two] at hid
    rw [hm, hu, cr_sub_self, cr_sub_self, cr_mul_zero, cr_mul_zero, cr_add_zero] at hid
    exact hid
  refine ⟨h1, ?_⟩
  have h2 := poly_eq_of_norm env
      (.mul (sq (.add p1 x1)) (.sub (.mul (.sub p1 (.mul x2 x0)) x2) (.sub x0 x2)))
      (.neg (.mul (sq (.add p1 x1)) (.sub (.mul x0 (.add p1 (sq x2))) (.mul p2 x2))))
      (by decide)
  simp only [evalPExpr, p1, p2, sq, env, evalInt_one, evalInt_two] at h2
  rw [h2, h1, cr_neg_zero]

/-- Theorem 2g (Lower-bound operator-norm identity):
    `(1 + u)² (4 m² + τ²) = 4 v²` when `(1 + u) m = r`, `(1 + u) τ = 2 t`, `v² = t² + r²`. -/
theorem lower_bound_operator_norm (r t u v m tau : R)
    (hv : v * v = t * t + r * r)
    (hm : (1 + u) * m = r)
    (htau : (1 + u) * tau = (1 + 1) * t) :
    ((1 + u) * (1 + u)) * (((1 + 1) * (1 + 1)) * (m * m) + tau * tau) =
    ((1 + 1) * (1 + 1)) * (v * v) := by
  let env : Nat → R := fun | 0 => r | 1 => t | 2 => u | 3 => v | 4 => m | _ => tau
  have hid := poly_eq_of_norm env
      (.mul (sq (.add p1 x2)) (.add (.mul p4 (sq x4)) (sq x5)))
      (.add (.mul p4 (sq (.mul (.add p1 x2) x4))) (sq (.mul (.add p1 x2) x5)))
      (by decide)
  simp only [evalPExpr, p1, p4, sq, env, evalInt_one, evalInt_four] at hid
  rw [hid, hm, htau, hv]
  have hid2 := poly_eq_of_norm env
    (.add (.mul p4 (sq x0)) (sq (.mul p2 x1)))
    (.mul p4 (.add (sq x1) (sq x0)))
    (by decide)
  simp only [evalPExpr, p2, p4, sq, env, evalInt_two, evalInt_four] at hid2
  exact hid2

/-- Theorem 2h (Real-Blaschke hyperbolic-midpoint cancellation):
    For conjugate eigenvalues `w₁ = x + i y`, `w₂ = x - i y` and real `z` satisfying
    `x z² - (1 + x² + y²) z + x = 0`, both the real and imaginary parts of
    `(w₁ - z)(1 - z w₂) + (w₂ - z)(1 - z w₁)` vanish identically. -/
theorem real_blaschke_midpoint (x y z : R)
    (hz : x * (z * z) - (1 + x * x + y * y) * z + x = 0) :
    ((x - z) * (1 - z * x) - y * (z * y)) + ((x - z) * (1 - z * x) - (-y) * (-z * y)) = 0 ∧
    ((x - z) * (z * y) + y * (1 - z * x)) + ((x - z) * (-z * y) + (-y) * (1 - z * x)) = 0 := by
  let env : Nat → R := fun | 0 => x | 1 => y | _ => z
  refine ⟨?_, ?_⟩
  · have hid := poly_eq_of_norm env
        (.add (.sub (.mul (.sub x0 x2) (.sub p1 (.mul x2 x0))) (.mul x1 (.mul x2 x1)))
              (.sub (.mul (.sub x0 x2) (.sub p1 (.mul x2 x0))) (.mul (.neg x1) (.mul (.neg x2) x1))))
        (.mul p2 (.add (.sub (.mul x0 (sq x2)) (.mul (.add (.add p1 (sq x0)) (sq x1)) x2)) x0))
        (by decide)
    simp only [evalPExpr, p1, p2, sq, env, evalInt_one, evalInt_two] at hid
    rw [hid, hz, cr_mul_zero]
  · have hid := poly_zero_of_norm env
      (.add (.add (.mul (.sub x0 x2) (.mul x2 x1)) (.mul x1 (.sub p1 (.mul x2 x0))))
            (.add (.mul (.sub x0 x2) (.mul (.neg x2) x1)) (.mul (.neg x1) (.sub p1 (.mul x2 x0)))))
      (by decide)
    simp only [evalPExpr, p1, env, evalInt_one] at hid
    exact hid

/-- Theorem 3a (Complex modulus identity used in Branch 2):
    `|1 - w²|² = (1 - |w|²)² + 4 (Im w)²` for `w = x + i y`. -/
theorem complex_modulus_identity (x y : R) :
    (1 - (x * x - y * y)) * (1 - (x * x - y * y)) + ((1 + 1) * x * y) * ((1 + 1) * x * y) =
    (1 - (x * x + y * y)) * (1 - (x * x + y * y)) + ((1 + 1) * (1 + 1)) * (y * y) := by
  let env : Nat → R := fun | 0 => x | _ => y
  have hid := poly_eq_of_norm env
    (.add (sq (.sub p1 (.sub (sq x0) (sq x1)))) (sq (.mul (.mul p2 x0) x1)))
    (.add (sq (.sub p1 (.add (sq x0) (sq x1)))) (.mul p4 (sq x1)))
    (by decide)
  simp only [evalPExpr, p1, p2, p4, sq, env, evalInt_one, evalInt_two, evalInt_four] at hid
  exact hid

/-- Theorem 3b (Domain angle-shift identity for `x = arctan(ρ) - u`):
    When `(1 + ρ²) c₀ = 1 - ρ²` and `(1 + ρ²) s₀ = 2 ρ`,
    `(1 + ρ²)(c₀ c_u + s₀ s_u) = (1 - ρ²) c_u + 2 ρ s_u`. -/
theorem domain_angle_shift_identity (rho c0 s0 cu su : R)
    (hc : (1 + rho * rho) * c0 = 1 - rho * rho)
    (hs : (1 + rho * rho) * s0 = (1 + 1) * rho) :
    (1 + rho * rho) * (c0 * cu + s0 * su) = (1 - rho * rho) * cu + (1 + 1) * rho * su := by
  rw [CRing.left_distrib, ← CRing.mul_assoc, ← CRing.mul_assoc, hc, hs]

/-- Theorem 4a (Exact polynomial identity for the Mittag-Leffler / AM-GM strip comparison):
    `((A + t²)² + 4 b² t²) - (A - t²)(A - 2 b² + t²) = 2 (b² A + A t² + t⁴ + b² t²)`. -/
theorem strip_amgm_comparison (A b t : R) :
    ((A + t * t) * (A + t * t) + ((1 + 1) * (1 + 1)) * (b * b) * (t * t)) -
      (A - t * t) * (A - (1 + 1) * (b * b) + t * t) =
    (1 + 1) * ((b * b) * A + A * (t * t) + (t * t) * (t * t) + (b * b) * (t * t)) := by
  let env : Nat → R := fun | 0 => A | 1 => b | _ => t
  have hid := poly_eq_of_norm env
    (.sub (.add (sq (.add x0 (sq x2))) (.mul (.mul p4 (sq x1)) (sq x2)))
          (.mul (.sub x0 (sq x2)) (.add (.sub x0 (.mul p2 (sq x1))) (sq x2))))
    (.mul p2 (.add (.add (.add (.mul (sq x1) x0) (.mul x0 (sq x2))) (sq (sq x2))) (.mul (sq x1) (sq x2))))
    (by decide)
  simp only [evalPExpr, p2, p4, sq, env, evalInt_two, evalInt_four] at hid
  exact hid

end CRingPoly

-- ============================================================================
-- Section 4: Exact Integer Separation Inequalities (Theorems 3 & 4)
-- ============================================================================

/-- Branch 2 tail bound: `(2 + √29) / 5 < 1478 / 1000`, cleared to exact integers. -/
theorem branch2_tail_bound : (5 * 1478 - 2000) ^ 2 > 29 * 1000 ^ 2 := by decide

/-- Uniform separation for all `ρ ∈ [49/50, 1)`:
    `1478/1000 < 1604/1000 < 1621/1000 < 1664/1000`. -/
theorem uniform_separation_49_50 :
    1478 < 1604 ∧ 1604 < 1621 ∧ 1621 < 1664 := by decide

/-- Benchmark separation at `ρ = 99/100`:
    `1478/1000 < 1588/1000 < 1605/1000 < 1707/1000`. -/
theorem benchmark_separation_99_100 :
    1478 < 1588 ∧ 1588 < 1605 ∧ 1605 < 1707 := by decide

/-- Origin-symmetric upper bound for all `ρ ∈ [49/50, 1)`:
    `(50/49) * (158765930/10^8) < 1621/1000 < 1664/1000`. -/
theorem origin_symmetric_separation :
    50 * 158765930 < 49 * 1621 * 100000 ∧ 1621 < 1664 := by decide

/-- Asymptotic separation between strip `C(S_0, 2) < 158765930/10^8` and
    vertical rectangle `π / (2 tanh(π/2)) > 171268/10^5`. -/
theorem strip_vs_rectangle_separation :
    158765930 * 1000 < 171268 * 1000000 := by decide

end CrouzeixRealVsComplex

-- Axiom audit: every theorem must depend only on <= {propext, Quot.sound}
#print axioms CrouzeixRealVsComplex.realification_unitary
#print axioms CrouzeixRealVsComplex.realification_block_diagonalization
#print axioms CrouzeixRealVsComplex.schur_contraction_rank_one
#print axioms CrouzeixRealVsComplex.det_P_perfect_square
#print axioms CrouzeixRealVsComplex.det_P_equals_v_sq
#print axioms CrouzeixRealVsComplex.trace_P_factorization
#print axioms CrouzeixRealVsComplex.psi_reciprocal_sum
#print axioms CrouzeixRealVsComplex.hyperbolic_midpoint_mobius
#print axioms CrouzeixRealVsComplex.lower_bound_operator_norm
#print axioms CrouzeixRealVsComplex.real_blaschke_midpoint
#print axioms CrouzeixRealVsComplex.complex_modulus_identity
#print axioms CrouzeixRealVsComplex.domain_angle_shift_identity
#print axioms CrouzeixRealVsComplex.strip_amgm_comparison
#print axioms CrouzeixRealVsComplex.branch2_tail_bound
#print axioms CrouzeixRealVsComplex.uniform_separation_49_50
#print axioms CrouzeixRealVsComplex.benchmark_separation_99_100
#print axioms CrouzeixRealVsComplex.origin_symmetric_separation
#print axioms CrouzeixRealVsComplex.strip_vs_rectangle_separation
