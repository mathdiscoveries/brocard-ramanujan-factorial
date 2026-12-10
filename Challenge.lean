/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

/-!
# Palomar Challenge: Brocard–Ramanujan Rising-Factorial Theory, 2-Adic Laurent Trichotomy, Non-Square Cutoff, ABC Barrier, Local Solubility, and Sieve Regimes

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Self-contained problem specification for all 63 compared theorems of `BrocardFactorial`,
covering compared analytical statements for all 8 named theorems (Theorems 1.1, 1.2, 1.3, 2.1, 2.2, 2.3, 3.1, and 3.2):
- Brown witnesses, Euler's `k = 4` identity, and Theorem 1.1 (polynomial square uniqueness),
- Theorem 1.2 (all-even-`k`, `k = 2r`, mod-8 2-adic Laurent denominator trichotomy),
- Theorem 1.3 (Runge residual for `r ≥ 1`, Horner–Taylor exclusion soundness, and complete `ℤ²`
  classifications for all ten even curves `k ∈ {2, 4, 6, 8, 10, 12, 14, 16, 20, 24}`),
- Theorem 2.1 (unconditional Euclid–Jacobi linear non-square cutoff `p_min(A) < 8|A|`),
- Theorem 2.2 (2-adic absorption, Sylvester–Hanson primorial bound `primorial n < 3^n` for `n ≥ 1`,
  and effective cutoff conditional on an admissible `WeakABC` tuple),
- Theorem 2.3 (Reyssat radical comparison, exact minimal Stirling crossover
  `3^(10*n) < n! ↔ 160505 ≤ n`, pure-kernel finite exclusion `NoBrownInInterval 7 161000`
  covering all `8 ≤ n ≤ 161,000`, and the unconditional Reyssat-quality ABC barrier for all `n > 7`),
- Theorem 3.1 (universal local solubility for `n ≥ 4` at `ℝ`, at `ℚ_p`, `ℤ_p`, and `p^e` for
  every prime `p ≤ n`, at `2^e`, and mod every positive modulus supported on primes `≤ n`),
- Theorem 3.2 (zero small-prime filtering, block factorization, forward-difference constancy,
  and defined sieve cost-model bounds: two-regime `Ω(N log N)` lower bound vs. variable-stride
  shared-checkpoint `O(N)` multiplication and `O(N log log N)` `𝔽_p` ring-operation upper
  bounds under stated survivor and pass-count hypotheses).
-/

@[expose] public section

open Finset Polynomial

namespace BrocardFactorial

/-! ## Core Definitions -/

/-- A Brown pair `(n, m)` satisfies Brocard–Ramanujan's equation `n! + 1 = m^2`. -/
def IsBrownPair (n m : ℕ) : Prop :=
  n.factorial + 1 = m ^ 2

/-- The rising-factorial product `P_k(X) = ∏_{j=1}^k (X + j)` in `ℤ[X]`. -/
noncomputable def brocardProd (k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 k, (X + C (j : ℤ))

/-- The Brocard rising-factorial polynomial `F_k(X) = ∏_{j=1}^k (X + j) + 1` in `ℤ[X]`. -/
noncomputable def brocardPoly (k : ℕ) : Polynomial ℤ :=
  brocardProd k + 1

/-- The rising-factorial product `P_k(X) = ∏_{j=1}^k (X + j)` in `ℚ[X]`. -/
noncomputable def brocardProdQ (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.Icc 1 k, (X + C (j : ℚ))

/-- The Brocard rising-factorial polynomial `F_k(X) = ∏_{j=1}^k (X + j) + 1` in `ℚ[X]`. -/
noncomputable def brocardPolyQ (k : ℕ) : Polynomial ℚ :=
  brocardProdQ k + 1

/-- Binary digit sum (popcount) `s₂(n)` of a natural number `n`. -/
def binDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- A natural number `d` clears the denominator of `q : ℚ` iff `d * q ∈ ℤ`. -/
def IsClearedBy (d : ℕ) (q : ℚ) : Prop :=
  ∃ c : ℤ, (d : ℚ) * q = (c : ℚ)

/-- A natural number `d` clears all coefficients of `P : Polynomial ℚ`. -/
def PolyClearedBy (d : ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ i : ℕ, IsClearedBy d (P.coeff i)

/-- Reversed rising-factorial polynomial `Q_k(Y) = ∏_{j=1}^k (1 + j Y)` in `ℚ[Y]`. -/
noncomputable def brocardRevPolyQ (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.Icc 1 k, (1 + Polynomial.C (j : ℚ) * Polynomial.X)

/-- Reversed degree-`r` polynomial truncation of a formal power series `S ∈ ℚ⟦Y⟧`. -/
noncomputable def truncRev (r : ℕ) (S : PowerSeries ℚ) : Polynomial ℚ :=
  ∑ t ∈ Finset.range (r + 1), Polynomial.C (PowerSeries.coeff t S) * Polynomial.X ^ (r - t)

/-- The formal square root `√Q_{2r}(Y) ∈ ℚ⟦Y⟧` with constant term `1`. -/
noncomputable def laurentSeries (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst ((brocardRevPolyQ (2 * r) : PowerSeries ℚ) - 1)
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))

/-- The unique monic degree-`r` Laurent square-root polynomial truncation `A_r(X) ∈ ℚ[X]`. -/
noncomputable def laurentTrunc (r : ℕ) : Polynomial ℚ :=
  truncRev r (laurentSeries r)

/-- Least positive integer denominator `D(2r)` such that `D(2r) • A_r(X) ∈ ℤ[X]`. -/
noncomputable def laurentDenom (r : ℕ) : ℕ :=
  (Finset.range (r + 1)).lcm fun i => ((laurentTrunc r).coeff i).den

/-- Closed-form mod-8 2-adic denominator formula from Theorem 1.2. -/
def laurentDenomFormula (r : ℕ) : ℕ :=
  if r % 4 = 0 then 1
  else if r % 4 = 2 then 2 ^ padicValNat 2 (r / 2).factorial
  else 2 ^ (2 * r - binDigitSum r)

/-- The scaled integer Laurent truncation `A_int(X) = D(2r) A_r(X) ∈ ℤ[X]`. -/
noncomputable def laurentIntPoly (r : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (r + 1),
    Polynomial.C (((laurentTrunc r).coeff i).num *
      ((laurentDenom r / ((laurentTrunc r).coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i

/-- The integer Runge residual `Δ_{2r}(X) = A_int(X)^2 - D(2r)^2 F_{2r}(X) ∈ ℤ[X]`. -/
noncomputable def brocardDelta (r : ℕ) : Polynomial ℤ :=
  (laurentIntPoly r) ^ 2 - Polynomial.C ((laurentDenom r : ℤ) ^ 2) * brocardPoly (2 * r)

/-- A polynomial `P ∈ ℤ[X]` has positive Taylor shift at `X0` iff `P(X0 + h)` has strictly
positive constant term and all nonnegative coefficients in `h`. -/
def PolyPosShift (P : Polynomial ℤ) (X0 : ℤ) : Prop :=
  0 < (P.comp (Polynomial.X + Polynomial.C X0)).coeff 0 ∧
    ∀ i : ℕ, 0 ≤ (P.comp (Polynomial.X + Polynomial.C X0)).coeff i

/-- The primorial `n# = ∏_{p ≤ n, p prime} p`. -/
def primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p

/-- The radical `rad(n) = ∏_{p ∣ n, p prime} p` for `n > 0` (and `radical 0 = 1` via `Nat.primeFactors 0 = ∅`). -/
def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Explicit integer weak-ABC hypothesis: for every coprime positive triple `a + b = c`,
`(K_den * c) ^ q_eps < K_num ^ q_eps * rad(a * b * c) ^ (q_eps + p_eps)`. -/
def WeakABC (K_num K_den p_eps q_eps : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (K_den * c) ^ q_eps < K_num ^ q_eps * radical (a * b * c) ^ (q_eps + p_eps)

/-- Open problem (negation of effective weak-ABC for `ε ∈ (0, 1)`): no effective parameters
`K_num, K_den ≥ 1` and `1 ≤ p_eps < q_eps` satisfy `WeakABC K_num K_den p_eps q_eps`. -/
def WeakABCConjectureFails : Prop :=
  ∀ K_num K_den p_eps q_eps : ℕ, 1 ≤ K_num → 1 ≤ K_den → 1 ≤ p_eps → p_eps < q_eps →
    ¬ WeakABC K_num K_den p_eps q_eps

/-- Explicit zero-hidden-constant Overholt–Dąbrowski cutoff `N_ABC(u, K_num, p_eps, q_eps)`. -/
def weakABCCutoff (u K_num p_eps q_eps : ℕ) : ℕ :=
  let d := q_eps - p_eps
  let e1 := (4 * (q_eps + p_eps) + d - 1) / d
  let e2 := (8 * q_eps + d - 1) / d
  max u (max 2 (2 * 3 ^ e1 * (u * K_num) ^ e2))

/-- Open problem: no Brocard–Ramanujan solution `n! + 1 = m^2` exists with `n ≥ 160505`. -/
def BrocardNoSolutionGe160505 : Prop :=
  ∀ n m : ℕ, 160505 ≤ n → ¬ IsBrownPair n m

/-- Predicate asserting that no Brocard–Ramanujan solution exists in `lo < n ≤ hi`. -/
def NoBrownInInterval (lo hi : ℕ) : Prop :=
  ∀ n m : ℕ, lo < n → n ≤ hi → ¬ IsBrownPair n m

/-- Open problem (Brocard's conjecture given sieve exclusion on `(7, 160504]`):
if no Brown pair exists in `7 < n ≤ 160504`, then none exists for any `n > 7`. -/
def BrocardConjectureGivenSieve : Prop :=
  NoBrownInInterval 7 160504 → ∀ n m : ℕ, 7 < n → ¬ IsBrownPair n m

/-- Stipulated per-pass cost function modeling an unshared two-regime sieve:
`min N (survivors * ⌊√N⌋)` (sequential pass `B = 1` vs. unshared per-survivor stride `B = ⌊√N⌋`).
This is a defined numerical cost model, not an operation count of a formalized algorithm. -/
def twoRegimePassCost (N survivors : ℕ) : ℕ :=
  min N (survivors * Nat.sqrt N)

/-- Total stipulated cost over `K` passes in the defined unshared two-regime cost model
for a survivor-count schedule `S : ℕ → ℕ`. -/
def twoRegimeTotalCost (N K : ℕ) (S : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range K, twoRegimePassCost N (S i)

/-- Single polynomial forward difference `(Δ_h P)(X) = P(X + h) - P(X)` in `ℤ[X]`. -/
noncomputable def polyFwdDiffStep (h : ℤ) (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

/-- Iterated `k`-th polynomial forward difference `Δ_h^k P` in `ℤ[X]`. -/
noncomputable def polyFwdDiff (h : ℤ) : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0, P => P
  | k + 1, P => polyFwdDiffStep h (polyFwdDiff h k P)

/-- Stipulated per-pass cost function modeling an order-`B` forward-difference shared-checkpoint
pass (`Q = N / B + 1` checkpoint prefix products, `B^2` difference-table initializations, and
`survivors * B` baby-step advances). This is a defined numerical cost model, not an operation
count of a formalized algorithm. -/
def sharedCheckpointMulPassCost (N B survivors : ℕ) : ℕ :=
  (N / B + 1) + B ^ 2 + survivors * B

/-- Variable stride schedule `B_i = 2 ^ (i / 2)` for the `O(N)` defined multiplication cost-model bound. -/
def mulStride (i : ℕ) : ℕ :=
  2 ^ (i / 2)

/-- Stipulated per-pass ring-operation cost function modeling Bostan–Gaudry–Schost
shared-checkpoint block shifting with stride `B ≥ 1`: `N` for sequential passes (`B ≤ 1`), and
`(N / B + B) * (⌊log₂ B⌋ + 1)² + survivors * B` for block-shifted passes (`B > 1`).
This is a defined numerical cost model, not an operation count of a formalized algorithm. -/
def sharedCheckpointRingPassCost (N B survivors : ℕ) : ℕ :=
  if B ≤ 1 then N
  else (N / B + B) * (Nat.log 2 B + 1) ^ 2 + survivors * B

/-- Variable stride schedule for the `O(N log log N)` defined ring-operation cost-model bound:
sequential (`B_i = 1`) for the first `i₀ = 3 * (⌊log₂(⌊log₂ N⌋ + 1)⌋ + 1)` passes, then
`B_i = min ⌊√N⌋ (2 ^ (2 * i / 3))`. -/
def ringStride (N i : ℕ) : ℕ :=
  if i < 3 * (Nat.log 2 (Nat.log 2 N + 1) + 1) then 1
  else min (Nat.sqrt N) (2 ^ (2 * i / 3))

/-! ## Compared Theorems (63 Statements Covering Theorems 1.1–3.2) -/

theorem brown_four : IsBrownPair 4 5 := by
  sorry

theorem brown_five : IsBrownPair 5 11 := by
  sorry

theorem brown_seven : IsBrownPair 7 71 := by
  sorry

theorem brown_six_at_one : (brocardPoly 6).eval 1 = 71 ^ 2 := by
  sorry

theorem brown_six_at_neg_eight : (brocardPoly 6).eval (-8) = 71 ^ 2 := by
  sorry

theorem euler_k4_identity :
    brocardPoly 4 = (X ^ 2 + C 5 * X + C 5) ^ 2 := by
  sorry

theorem theorem_1_1_isSquare_brocardPolyQ_iff {k : ℕ} (hk : 1 ≤ k) :
    IsSquare (brocardPolyQ k) ↔ k = 4 := by
  sorry

theorem theorem_1_1_isSquare_brocardPoly_iff {k : ℕ} (hk : 1 ≤ k) :
    IsSquare (brocardPoly k) ↔ k = 4 := by
  sorry

theorem laurentTrunc_monic (r : ℕ) : (laurentTrunc r).Monic := by
  sorry

theorem laurentTrunc_natDegree (r : ℕ) : (laurentTrunc r).natDegree = r := by
  sorry

theorem laurentTrunc_sq_sub_natDegree_le {r : ℕ} (hr : 1 ≤ r) :
    ((laurentTrunc r) ^ 2 - brocardPolyQ (2 * r)).natDegree ≤ r - 1 := by
  sorry

theorem laurentTrunc_unique {r : ℕ} (hr : 1 ≤ r) {P : Polynomial ℚ}
    (hmonic : P.Monic) (hdeg : P.natDegree = r)
    (hsub : (P ^ 2 - brocardPolyQ (2 * r)).natDegree ≤ r - 1) :
    P = laurentTrunc r := by
  sorry

theorem laurentDenom_pos (r : ℕ) : 0 < laurentDenom r := by
  sorry

theorem polyClearedBy_laurentTrunc_iff (r d : ℕ) :
    PolyClearedBy d (laurentTrunc r) ↔ laurentDenom r ∣ d := by
  sorry

theorem laurentDenom_le_of_polyClearedBy {r d : ℕ} (hd : 0 < d)
    (h : PolyClearedBy d (laurentTrunc r)) : laurentDenom r ≤ d := by
  sorry

theorem laurentDenom_mod_four_eq_zero (s : ℕ) : laurentDenom (4 * s) = 1 := by
  sorry

theorem exists_int_poly_laurentTrunc_four_mul (s : ℕ) :
    ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ) = laurentTrunc (4 * s) := by
  sorry

theorem laurentDenom_mod_four_eq_two (s : ℕ) :
    laurentDenom (4 * s + 2) = 2 ^ padicValNat 2 (2 * s + 1).factorial := by
  sorry

theorem laurentDenom_odd (m : ℕ) :
    laurentDenom (2 * m + 1) = 2 ^ (2 * (2 * m + 1) - binDigitSum (2 * m + 1)) := by
  sorry

theorem theorem_1_2_laurent_denom_trichotomy (r : ℕ) :
    laurentDenom r = laurentDenomFormula r := by
  sorry

theorem laurentIntPoly_map (r : ℕ) :
    (laurentIntPoly r).map (Int.castRingHom ℚ) =
      Polynomial.C (laurentDenom r : ℚ) * laurentTrunc r := by
  sorry

theorem theorem_1_3_delta_natDegree_le {r : ℕ} (hr : 1 ≤ r) :
    (brocardDelta r).natDegree ≤ r - 1 := by
  sorry

theorem theorem_1_3_delta_ne_zero {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≠ 2) :
    brocardDelta r ≠ 0 := by
  sorry

theorem abs_sq_sub_sq_ge {X Y : ℤ} (hX : 1 ≤ X) (hY : 0 ≤ Y) (hne : X ≠ Y) :
    2 * X - 1 ≤ |X ^ 2 - Y ^ 2| := by
  sorry

theorem theorem_1_3_horner_taylor_runge_exclusion {k : ℕ} (hk : Even k)
    {D X0 σ : ℤ} (hD : 1 ≤ D) (hσ : σ = 1 ∨ σ = -1)
    {A_int Δ : Polynomial ℤ}
    (hrel : A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ)
    (hA : PolyPosShift A_int X0)
    (hΔ : PolyPosShift (Polynomial.C σ * Δ) X0)
    (hB : PolyPosShift (Polynomial.C 2 * A_int - 1 - Polynomial.C σ * Δ) X0) :
    ∀ x y : ℤ, (brocardPoly k).eval x = y ^ 2 → -(k : ℤ) - X0 ≤ x ∧ x < X0 := by
  sorry

theorem theorem_1_3_horner_taylor_runge_exclusion_both {k : ℕ} (hk : Even k)
    {D X0 σ : ℤ} (hD : 1 ≤ D) (hσ : σ = 1 ∨ σ = -1)
    {A_int Δ : Polynomial ℤ}
    (hrel : A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ)
    (hA : PolyPosShift A_int X0)
    (hΔ : PolyPosShift (Polynomial.C σ * Δ) X0)
    (hPm : PolyPosShift (Polynomial.C 2 * A_int - 1 - Δ) X0)
    (hPp : PolyPosShift (Polynomial.C 2 * A_int - 1 + Δ) X0) :
    ∀ x y : ℤ, (brocardPoly k).eval x = y ^ 2 → -(k : ℤ) - X0 ≤ x ∧ x < X0 := by
  sorry

theorem theorem_1_3_solutions_k2 (x y : ℤ) :
    (brocardPoly 2).eval x = y ^ 2 ↔ (x = -2 ∨ x = -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_1_3_solutions_k4 (x y : ℤ) :
    (brocardPoly 4).eval x = y ^ 2 ↔
      y = x ^ 2 + 5 * x + 5 ∨ y = -(x ^ 2 + 5 * x + 5) := by
  sorry

theorem theorem_1_3_solutions_k6 (x y : ℤ) :
    (brocardPoly 6).eval x = y ^ 2 ↔
      ((-6 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1)) ∨ ((x = 1 ∨ x = -8) ∧ (y = 71 ∨ y = -71)) := by
  sorry

theorem theorem_1_3_solutions_k8 (x y : ℤ) :
    (brocardPoly 8).eval x = y ^ 2 ↔ (-8 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_1_3_solutions_k12 (x y : ℤ) :
    (brocardPoly 12).eval x = y ^ 2 ↔ (-12 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_1_3_solutions_k10 (x y : ℤ) :
    (brocardPoly 10).eval x = y ^ 2 ↔ (-10 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_1_3_solutions_k14 (x y : ℤ) :
    (brocardPoly 14).eval x = y ^ 2 ↔ (-14 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_1_3_solutions_k16 (x y : ℤ) :
    (brocardPoly 16).eval x = y ^ 2 ↔ (-16 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_1_3_solutions_k20 (x y : ℤ) :
    (brocardPoly 20).eval x = y ^ 2 ↔ (-20 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_1_3_solutions_k24 (x y : ℤ) :
    (brocardPoly 24).eval x = y ^ 2 ↔ (-24 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  sorry

theorem theorem_2_1_exists_odd_prime_nonresidue {A : ℤ} (hA0 : A ≠ 0) (hnsq : ¬ IsSquare A) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < 8 * A.natAbs ∧ ¬ (p : ℤ) ∣ A ∧
      jacobiSym A p = -1 ∧ ¬ IsSquare (A : ZMod p) := by
  sorry

theorem theorem_2_1_no_factorial_shift_solution {A : ℤ} (hA0 : A ≠ 0) (hnsq : ¬ IsSquare A) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < 8 * A.natAbs ∧ ¬ (p : ℤ) ∣ A ∧
      jacobiSym A p = -1 ∧ ∀ n : ℕ, p ≤ n → ∀ m : ℤ, (n.factorial : ℤ) + A ≠ m ^ 2 := by
  sorry

theorem theorem_2_2_two_adic_absorption {n u m : ℕ} (hu : 1 ≤ u)
    (hsol : n.factorial + u ^ 2 = m ^ 2)
    (hval : 2 * padicValNat 2 u + 3 ≤ n - binDigitSum n) :
    (padicValNat 2 (m - u) = padicValNat 2 u + 1 ∧
        padicValNat 2 (m + u) = n - binDigitSum n - padicValNat 2 u - 1) ∨
    (padicValNat 2 (m + u) = padicValNat 2 u + 1 ∧
        padicValNat 2 (m - u) = n - binDigitSum n - padicValNat 2 u - 1) := by
  sorry

theorem theorem_2_2_two_adic_absorption_finset {n u m : ℕ} (hu : 1 ≤ u)
    (hsol : n.factorial + u ^ 2 = m ^ 2)
    (hval : 2 * padicValNat 2 u + 3 ≤ n - binDigitSum n) :
    ({padicValNat 2 (m - u), padicValNat 2 (m + u)} : Finset ℕ) =
      {padicValNat 2 u + 1, n - binDigitSum n - padicValNat 2 u - 1} := by
  sorry

theorem theorem_2_2_primorial_lt_three_pow : ∀ n : ℕ, 1 ≤ n → primorial n < 3 ^ n := by
  sorry

theorem theorem_2_2_effective_weak_abc_cutoff
    {u K_num K_den p_eps q_eps : ℕ}
    (hu : 1 ≤ u) (hKn : 1 ≤ K_num) (hKd : 1 ≤ K_den)
    (hp1 : 1 ≤ p_eps) (hpq : p_eps < q_eps)
    (hABC : WeakABC K_num K_den p_eps q_eps)
    {n m : ℕ} (hsol : n.factorial + u ^ 2 = m ^ 2) :
    n < weakABCCutoff u K_num p_eps q_eps := by
  sorry

theorem theorem_2_3_reyssat_below_five_thirds :
    2 + 3 ^ 10 * 109 = 23 ^ 5 ∧
    Nat.Coprime 2 (3 ^ 10 * 109) ∧
    (23 ^ 5 : ℕ) ^ 3 < (2 * 3 * 109 * 23 : ℕ) ^ 5 ∧
    23 ^ 15 < 15042 ^ 5 := by
  sorry

theorem theorem_2_3_reyssat_radical_eq :
    radical (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
  sorry

theorem theorem_2_3_reyssat_radical_below_five_thirds :
    2 + 3 ^ 10 * 109 = 23 ^ 5 ∧
    Nat.Coprime 2 (3 ^ 10 * 109) ∧
    (23 ^ 5 : ℕ) ^ 3 < radical (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 5 := by
  sorry

theorem factorial_gt_59049_pow_base : 59049 ^ 160505 < (160505 : ℕ).factorial := by
  sorry

theorem factorial_lt_59049_pow_pred : (160504 : ℕ).factorial < 59049 ^ 160504 := by
  sorry

theorem factorial_gt_three_pow_ten_mul {n : ℕ} (hn : 160505 ≤ n) :
    3 ^ (10 * n) < n.factorial := by
  sorry

theorem factorial_gt_three_pow_ten_mul_iff (n : ℕ) :
    3 ^ (10 * n) < n.factorial ↔ 160505 ≤ n := by
  sorry

theorem theorem_2_3_reyssat_barrier_of_ge {n m : ℕ} (hn : 160505 ≤ n)
    (hsol : IsBrownPair n m) :
    Nat.Coprime n.factorial 1 ∧
    radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 := by
  sorry

theorem theorem_2_3_of_noBrownInInterval {N : ℕ} (hN : 160504 ≤ N)
    (hsieve : NoBrownInInterval 7 N)
    {n m : ℕ} (hn7 : 7 < n) (hsol : IsBrownPair n m) :
    160505 ≤ n ∧ radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 := by
  sorry

theorem no_brown_solutions_8_to_161000 : NoBrownInInterval 7 161000 := by
  sorry

theorem theorem_2_3_reyssat_barrier_unconditional {n m : ℕ}
    (hn7 : 7 < n) (hsol : IsBrownPair n m) :
    160505 ≤ n ∧ radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 := by
  sorry

theorem theorem_3_1_padic_and_real_solubility {n : ℕ} (hn : 4 ≤ n) :
    IsSquare ((n.factorial + 1 : ℕ) : ℝ) ∧
    (n.factorial + 1 ≡ 1 [MOD 8]) ∧
    (∀ p : ℕ, [Fact p.Prime] → p ≤ n →
      IsSquare ((n.factorial + 1 : ℕ) : ℤ_[p]) ∧ IsSquare ((n.factorial + 1 : ℕ) : ℚ_[p])) := by
  sorry

theorem theorem_3_1_universal_local_solubility {n : ℕ} (hn : 4 ≤ n) :
    (∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD 2 ^ e]) ∧
    (∀ p : ℕ, p.Prime → p ≤ n → ∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD p ^ e]) ∧
    (∀ M : ℕ, 0 < M → (∀ p ∈ M.primeFactors, p ≤ n) →
      ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD M]) := by
  sorry

theorem theorem_3_2_sieve_prime_gt {n p e : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (hreject : ∀ m : ℕ, ¬ (m ^ 2 ≡ n.factorial + 1 [MOD p ^ e])) : n < p := by
  sorry

theorem theorem_3_2_two_regime_lower_bound {N K : ℕ} (hN : 1 ≤ N)
    (hK : Nat.log 2 N / 2 ≤ K) (S : ℕ → ℕ)
    (hS : ∀ i < Nat.log 2 N / 2, N / 2 ^ i ≤ S i) :
    (Nat.log 2 N / 2) * N ≤ twoRegimeTotalCost N K S := by
  sorry

theorem theorem_3_2_two_regime_tail_upper_bound (N K : ℕ) (S : ℕ → ℕ)
    (hS : ∀ i < K, S i ≤ N / 2 ^ i) :
    (∑ i ∈ Finset.Ico (Nat.log 2 N / 2 + 1) K, twoRegimePassCost N (S i)) ≤ 2 * N := by
  sorry

theorem theorem_3_2_block_checkpoint_factorization (B q r : ℕ) :
    (q * B + r).factorial =
      (q * B).factorial * ∏ j ∈ Finset.Icc 1 r, (q * B + j) := by
  sorry

theorem theorem_3_2_checkpoint_step (B q : ℕ) :
    (((q + 1) * B).factorial : ℤ) =
      ((q * B).factorial : ℤ) * (brocardProd B).eval ((q * B : ℕ) : ℤ) := by
  sorry

theorem theorem_3_2_forward_diff_const (B : ℕ) :
    polyFwdDiff (B : ℤ) B (brocardProd B) =
      Polynomial.C ((B.factorial : ℤ) * (B : ℤ) ^ B) := by
  sorry

theorem theorem_3_2_shared_checkpoint_mul_ops {N K : ℕ} (hN : 1 ≤ N)
    (hK : K ≤ Nat.log 2 N + 1) (S : ℕ → ℕ) (hS : ∀ i < K, S i ≤ N / 2 ^ i) :
    (∑ i ∈ Finset.range K, sharedCheckpointMulPassCost N (mulStride i) (S i)) ≤ 12 * N := by
  sorry

theorem theorem_3_2_shared_checkpoint_ring_ops {N K : ℕ} (hN : 1 ≤ N)
    (hK : K ≤ Nat.log 2 N + 1) (S : ℕ → ℕ) (hS : ∀ i < K, S i ≤ N / 2 ^ i) :
    (∑ i ∈ Finset.range K, sharedCheckpointRingPassCost N (ringStride N i) (S i)) ≤
      3 * N * (Nat.log 2 (Nat.log 2 N + 1) + 1) + 266 * N := by
  sorry

end BrocardFactorial
