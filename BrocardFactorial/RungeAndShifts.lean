/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.LaurentTrichotomy
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic

/-!
# Theorem 1.3 & Theorem 2.1 (`BrocardFactorial.RungeAndShifts`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

1. **Theorem 1.3 (General Runge Exclusion & Complete Small-Curve Solutions):**
   * `laurentIntPoly r ∈ ℤ[X]` (`D(2r) • A_r(X)`) and `brocardDelta r = A_int^2 - D^2 F_{2r}`
     with `deg(brocardDelta r) ≤ r - 1` and `brocardDelta r ≠ 0` for all `r ≥ 1, r ≠ 2`.
   * Difference-of-squares concavity (`abs_sq_sub_sq_ge`): for `X ≥ 1, Y ≥ 0, X ≠ Y`,
     `2 * X - 1 ≤ |X^2 - Y^2|`.
   * General Horner-Taylor Runge exclusion (`theorem_1_3_horner_taylor_runge_exclusion`)
     ruling out all `x ≥ X0` and `x ≤ -k - 1 - X0`.
   * Pure-kernel complete `ℤ²` classifications for `k ∈ {2, 4, 6, 8, 12}` (with the
     five larger even curves `k ∈ {10, 14, 16, 20, 24}` also proved unconditionally in
     pure-kernel Lean 4 in `BrocardFactorial.LargeBoxes`).
2. **Theorem 2.1 (Unconditional Linear Non-Square Cutoff `p_min(A) < 8|A|`):**
   * Euclid-Jacobi CRT + quadratic reciprocity proof (no GRH, no Dirichlet) that every
     nonzero non-square integer `A` has an odd prime `p < 8 * A.natAbs` with `¬ (p : ℤ) ∣ A`,
     `jacobiSym A p = -1` (equivalently `legendreSym p A = -1` and `¬ IsSquare (A : ZMod p)`),
     ruling out all solutions to `n! + A = m^2` with `n ≥ p`.
-/

@[expose] public section

open Finset Polynomial

namespace BrocardFactorial

/-! ### 1. General Integer Truncation `A_int`, Residual `Δ_k`, and Theorem 1.3(1) -/

/-- The scaled integer Laurent truncation `A_int(X) = D(2r) A_r(X) ∈ ℤ[X]`, constructed
explicitly in pure term mode by scaling each rational coefficient by `D(2r) / den`. -/
noncomputable def laurentIntPoly (r : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (r + 1),
    Polynomial.C (((laurentTrunc r).coeff i).num *
      ((laurentDenom r / ((laurentTrunc r).coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i

theorem laurentIntPoly_map (r : ℕ) :
    (laurentIntPoly r).map (Int.castRingHom ℚ) =
      Polynomial.C (laurentDenom r : ℚ) * laurentTrunc r := by
  ext i
  rw [laurentIntPoly, Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ r
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdvd : ((laurentTrunc r).coeff i).den ∣ laurentDenom r :=
        (isClearedBy_iff_den_dvd (laurentDenom r) ((laurentTrunc r).coeff i)).mp
          (laurentDenom_clears r i)
      have hq : ((laurentTrunc r).coeff i) * (((laurentTrunc r).coeff i).den : ℚ) =
          (((laurentTrunc r).coeff i).num : ℚ) :=
        Rat.mul_den_eq_num ((laurentTrunc r).coeff i)
      have hmul : ((laurentDenom r : ℕ) : ℚ) =
          (((laurentTrunc r).coeff i).den : ℚ) *
            ((laurentDenom r / ((laurentTrunc r).coeff i).den : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hmul]
      calc (((laurentTrunc r).coeff i).num : ℚ) *
              ((laurentDenom r / ((laurentTrunc r).coeff i).den : ℕ) : ℚ)
          = (((laurentTrunc r).coeff i) * (((laurentTrunc r).coeff i).den : ℚ)) *
              ((laurentDenom r / ((laurentTrunc r).coeff i).den : ℕ) : ℚ) := by rw [hq]
        _ = (((laurentTrunc r).coeff i).den : ℚ) *
              ((laurentDenom r / ((laurentTrunc r).coeff i).den : ℕ) : ℚ) *
              ((laurentTrunc r).coeff i) := by ring
    · intro b _ hne
      rw [ite_eq_right (fun h => hne h.symm), mul_zero]
    · intro hnot; simp only [Finset.mem_range] at hnot; omega
  · rw [Finset.sum_eq_zero]
    · rw [map_zero, laurentTrunc, truncRev_coeff, ite_eq_right hi, mul_zero]
    · intro b hb
      simp only [Finset.mem_range] at hb
      have hne : b ≠ i := by omega
      rw [ite_eq_right (fun h => hne h.symm), mul_zero]

theorem exists_laurentIntPoly (r : ℕ) :
    ∃ P : Polynomial ℤ,
      P.map (Int.castRingHom ℚ) = Polynomial.C (laurentDenom r : ℚ) * laurentTrunc r :=
  ⟨laurentIntPoly r, laurentIntPoly_map r⟩

/-- The integer Runge residual `Δ_{2r}(X) = A_int(X)^2 - D(2r)^2 F_{2r}(X) ∈ ℤ[X]`. -/
noncomputable def brocardDelta (r : ℕ) : Polynomial ℤ :=
  (laurentIntPoly r) ^ 2 - Polynomial.C ((laurentDenom r : ℤ) ^ 2) * brocardPoly (2 * r)

theorem brocardDelta_map (r : ℕ) :
    (brocardDelta r).map (Int.castRingHom ℚ) =
      Polynomial.C ((laurentDenom r : ℚ) ^ 2) * ((laurentTrunc r) ^ 2 - brocardPolyQ (2 * r)) := by
  rw [brocardDelta, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, laurentIntPoly_map, ← brocardPolyQ_eq_map]
  simp only [eq_intCast, Int.cast_pow, Int.cast_natCast]
  rw [mul_pow, ← Polynomial.C_pow]
  ring

/-- **Theorem 1.3(1a):** `deg(Δ_{2r}) ≤ r - 1` for every `r ≥ 1`. -/
theorem theorem_1_3_delta_natDegree_le {r : ℕ} (hr : 1 ≤ r) :
    (brocardDelta r).natDegree ≤ r - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, ← eq_intCast (Int.castRingHom ℚ), ← Polynomial.coeff_map, brocardDelta_map,
    Polynomial.coeff_C_mul, laurentTrunc_sq_sub_coeff_eq_zero hr (by omega), mul_zero]

/-- **Theorem 1.3(1b):** `Δ_{2r} ≠ 0` for every `r ≥ 1` with `r ≠ 2` (every even `k ≠ 4`). -/
theorem theorem_1_3_delta_ne_zero {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≠ 2) :
    brocardDelta r ≠ 0 := by
  intro h0
  have hmap : (brocardDelta r).map (Int.castRingHom ℚ) = 0 := by rw [h0, Polynomial.map_zero]
  rw [brocardDelta_map] at hmap
  have hDne : (Polynomial.C ((laurentDenom r : ℚ) ^ 2) : Polynomial ℚ) ≠ 0 := by
    rw [ne_eq, Polynomial.C_eq_zero]
    have hpos : (0 : ℚ) < (laurentDenom r : ℚ) := Nat.cast_pos.mpr (laurentDenom_pos r)
    positivity
  have hsub : (laurentTrunc r) ^ 2 - brocardPolyQ (2 * r) = 0 :=
    (mul_eq_zero.mp hmap).resolve_left hDne
  have hsq : IsSquare (brocardPolyQ (2 * r)) :=
    ⟨laurentTrunc r, by rw [← sq]; exact (sub_eq_zero.mp hsub).symm⟩
  have hk4 : 2 * r = 4 := (theorem_1_1_isSquare_brocardPolyQ_iff (by omega)).mp hsq
  omega

/-! ### 2. Difference-of-Squares Concavity & Horner-Taylor Runge Exclusion (Theorem 1.3(2)) -/

/-- Integer difference-of-squares concavity: for `X ≥ 1`, `Y ≥ 0`, and `X ≠ Y`,
`2 * X - 1 ≤ |X ^ 2 - Y ^ 2|`. -/
theorem abs_sq_sub_sq_ge {X Y : ℤ} (hX : 1 ≤ X) (hY : 0 ≤ Y) (hne : X ≠ Y) :
    2 * X - 1 ≤ |X ^ 2 - Y ^ 2| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- X < Y, so Y ≥ X + 1 and Y^2 - X^2 ≥ 2*X + 1 > 2*X - 1
    have h1 : X + 1 ≤ Y := by omega
    have h2 : (X + 1) ^ 2 ≤ Y ^ 2 := by nlinarith
    have h3 : X ^ 2 - Y ^ 2 ≤ -(2 * X + 1) := by nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · -- Y < X, so Y ≤ X - 1 and X^2 - Y^2 ≥ 2*X - 1
    have h1 : Y ≤ X - 1 := by omega
    have h2 : Y ^ 2 ≤ (X - 1) ^ 2 := by nlinarith
    have h3 : 2 * X - 1 ≤ X ^ 2 - Y ^ 2 := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    exact h3

/-- A polynomial `P ∈ ℤ[X]` has positive Taylor shift at `X0` iff `P(X0 + h)` has strictly
positive constant term and all nonnegative coefficients in `h`. -/
def PolyPosShift (P : Polynomial ℤ) (X0 : ℤ) : Prop :=
  0 < (P.comp (Polynomial.X + Polynomial.C X0)).coeff 0 ∧
    ∀ i : ℕ, 0 ≤ (P.comp (Polynomial.X + Polynomial.C X0)).coeff i

theorem eval_pos_of_polyPosShift {P : Polynomial ℤ} {X0 x : ℤ}
    (h : PolyPosShift P X0) (hx : X0 ≤ x) : 0 < P.eval x := by
  set Q := P.comp (Polynomial.X + Polynomial.C X0)
  set t := x - X0
  have ht : 0 ≤ t := by omega
  have heval : P.eval x = Q.eval t := by
    simp only [Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, t]
    ring_nf
  rw [heval, Polynomial.eval_eq_sum_range]
  have h0mem : 0 ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  rw [← Finset.add_sum_erase _ _ h0mem]
  have hsum_nonneg : 0 ≤ ∑ i ∈ (Finset.range (Q.natDegree + 1)).erase 0, Q.coeff i * t ^ i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h.2 i) (pow_nonneg ht i)
  have hconst : 0 < Q.coeff 0 * t ^ 0 := by rw [pow_zero, mul_one]; exact h.1
  linarith

/-- **Theorem 1.3(2) (Horner-Taylor Runge Exclusion Soundness):**
If `A_int^2 - D^2 F_k = Δ` for even `k`, `D ≥ 1`, `σ ∈ {1, -1}`, and the Taylor shifts at `X0`
of `A_int`, `σ Δ`, and `2 A_int - 1 - σ Δ` have nonnegative coefficients with positive constant
terms, then every integer solution `(x, y)` to `F_k(x) = y^2` satisfies `-k - X0 ≤ x < X0`. -/
theorem theorem_1_3_horner_taylor_runge_exclusion {k : ℕ} (hk : Even k)
    {D X0 σ : ℤ} (hD : 1 ≤ D) (hσ : σ = 1 ∨ σ = -1)
    {A_int Δ : Polynomial ℤ}
    (hrel : A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ)
    (hA : PolyPosShift A_int X0)
    (hΔ : PolyPosShift (Polynomial.C σ * Δ) X0)
    (hB : PolyPosShift (Polynomial.C 2 * A_int - 1 - Polynomial.C σ * Δ) X0) :
    ∀ x y : ℤ, (brocardPoly k).eval x = y ^ 2 → -(k : ℤ) - X0 ≤ x ∧ x < X0 := by
  have hno_ge : ∀ x y : ℤ, X0 ≤ x → (brocardPoly k).eval x ≠ y ^ 2 := by
    intro x y hx hsol
    set X := A_int.eval x
    set Y := D * |y|
    have hX : 1 ≤ X := by
      have := eval_pos_of_polyPosShift hA hx
      omega
    have hY : 0 ≤ Y := mul_nonneg (by omega) (abs_nonneg y)
    have hσΔ : 0 < σ * Δ.eval x := by
      have := eval_pos_of_polyPosShift hΔ hx
      simpa [Polynomial.eval_mul, Polynomial.eval_C] using this
    have hBval : 0 < 2 * X - 1 - σ * Δ.eval x := by
      have := eval_pos_of_polyPosShift hB hx
      simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, X]
        using this
    have heq : X ^ 2 - Y ^ 2 = Δ.eval x := by
      have hev := congrArg (Polynomial.eval x) hrel
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_C] at hev
      rw [hsol] at hev
      have hYsq : Y ^ 2 = D ^ 2 * y ^ 2 := by
        simp only [Y, mul_pow, sq_abs]
      linarith
    have hΔne : Δ.eval x ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hσΔ; omega
    have hne : X ≠ Y := by
      intro hXY; rw [hXY, sub_self] at heq; exact hΔne heq.symm
    have hconc := abs_sq_sub_sq_ge hX hY hne
    rw [heq] at hconc
    have habs : |Δ.eval x| = σ * Δ.eval x := by
      rcases hσ with rfl | rfl
      · rw [one_mul] at hσΔ ⊢; exact abs_of_pos hσΔ
      · rw [neg_one_mul] at hσΔ ⊢; exact abs_of_neg (by linarith)
    linarith
  intro x y hsol
  constructor
  · by_contra hlt
    have hsym : X0 ≤ -(k : ℤ) - 1 - x := by omega
    have hsol' : (brocardPoly k).eval (-(k : ℤ) - 1 - x) = y ^ 2 := by
      rw [brocardPoly_eval_symm hk x, hsol]
    exact hno_ge (-(k : ℤ) - 1 - x) y hsym hsol'
  · by_contra hge
    exact hno_ge x y (by omega) hsol

/-- Variant taking both `P_- = 2 A_int - 1 - Δ` and `P_+ = 2 A_int - 1 + Δ`. -/
theorem theorem_1_3_horner_taylor_runge_exclusion_both {k : ℕ} (hk : Even k)
    {D X0 σ : ℤ} (hD : 1 ≤ D) (hσ : σ = 1 ∨ σ = -1)
    {A_int Δ : Polynomial ℤ}
    (hrel : A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ)
    (hA : PolyPosShift A_int X0)
    (hΔ : PolyPosShift (Polynomial.C σ * Δ) X0)
    (hPm : PolyPosShift (Polynomial.C 2 * A_int - 1 - Δ) X0)
    (hPp : PolyPosShift (Polynomial.C 2 * A_int - 1 + Δ) X0) :
    ∀ x y : ℤ, (brocardPoly k).eval x = y ^ 2 → -(k : ℤ) - X0 ≤ x ∧ x < X0 := by
  refine theorem_1_3_horner_taylor_runge_exclusion hk hD hσ hrel hA hΔ ?_
  rcases hσ with rfl | rfl
  · simpa using hPm
  · have : Polynomial.C 2 * A_int - 1 - Polynomial.C (-1 : ℤ) * Δ =
        Polynomial.C 2 * A_int - 1 + Δ := by
      simp [map_neg, map_one, sub_neg_eq_add]
    rwa [this]

/-! ### 3. Pure-Kernel Helpers for Small-Curve Classifications (`k = 2, 4, 6, 8, 12`) -/

private lemma polyPosShift_of_deg6 {P : Polynomial ℤ} {X0 c0 c1 c2 c3 c4 c5 c6 : ℤ}
    (heq : P.comp (Polynomial.X + Polynomial.C X0) =
      Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c4 * Polynomial.X ^ 4 +
      Polynomial.C c5 * Polynomial.X ^ 5 + Polynomial.C c6 * Polynomial.X ^ 6)
    (h0 : 0 < c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4)
    (h5 : 0 ≤ c5) (h6 : 0 ≤ c6) : PolyPosShift P X0 := by
  have hcoeff : ∀ i : ℕ, (P.comp (Polynomial.X + Polynomial.C X0)).coeff i =
      match i with
      | 0 => c0
      | 1 => c1
      | 2 => c2
      | 3 => c3
      | 4 => c4
      | 5 => c5
      | 6 => c6
      | _ + 7 => 0 := by
    intro i
    rw [heq]
    rcases i with _ | _ | _ | _ | _ | _ | _ | n <;>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] <;>
      norm_num
  refine ⟨by rw [hcoeff 0]; exact h0, fun i => ?_⟩
  rw [hcoeff i]
  rcases i with _ | _ | _ | _ | _ | _ | _ | n <;> dsimp <;> omega

private lemma sq_eq_one_iff_int (y : ℤ) : y ^ 2 = 1 ↔ y = 1 ∨ y = -1 := by
  constructor
  · intro h
    have : (y - 1) * (y + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> linarith
  · rintro (rfl | rfl) <;> norm_num

private lemma not_sq_of_between_sq {v r : ℕ} (h1 : r ^ 2 < v) (h2 : v < (r + 1) ^ 2) :
    ∀ y : ℤ, (v : ℤ) ≠ y ^ 2 := by
  intro y hy
  have hy_nat : y.natAbs ^ 2 = v := by
    have : (y.natAbs : ℤ) ^ 2 = (v : ℤ) := by rw [Int.natAbs_sq, hy]
    exact_mod_cast this
  have hlt1 : r < y.natAbs := by
    by_contra h
    have hle : y.natAbs ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hlt2 : y.natAbs < r + 1 := by
    by_contra h
    have hle : (r + 1) ^ 2 ≤ y.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  omega

/-- Fast executable evaluator for `F_k(x)` at natural `x : ℕ`. -/
def brocardEvalNat (k x : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j => acc * (x + j + 1)) 1 + 1

private lemma foldl_mul_eq_prod (x : ℕ) :
    ∀ (k : ℕ) (init : ℕ),
      (List.range k).foldl (fun acc j => acc * (x + j + 1)) init =
        init * ∏ j ∈ Finset.Icc 1 k, (x + j) := by
  intro k
  induction k with
  | zero => intro init; simp
  | succ k ih =>
    intro init
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp)]
    ring

theorem brocardPoly_eval_natCast (k x : ℕ) :
    (brocardPoly k).eval (x : ℤ) = (brocardEvalNat k x : ℤ) := by
  rw [brocardPoly_eval, brocardEvalNat, foldl_mul_eq_prod, one_mul]
  push_cast
  rfl

/-- Check that every `(x, r)` in a witness table certifies `r^2 < F_k(x) < (r + 1)^2`. -/
def checkNonSqTable (k : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  tbl.all fun p =>
    let v := brocardEvalNat k p.1
    decide (p.2 * p.2 < v ∧ v < (p.2 + 1) * (p.2 + 1))

private lemma not_sq_of_mem_checkNonSqTable {k : ℕ} {tbl : List (ℕ × ℕ)}
    (hchk : checkNonSqTable k tbl = true) {x r : ℕ} (hmem : (x, r) ∈ tbl) :
    ∀ y : ℤ, (brocardPoly k).eval (x : ℤ) ≠ y ^ 2 := by
  rw [brocardPoly_eval_natCast]
  have hpair := List.all_eq_true.mp hchk (x, r) hmem
  simp only [decide_eq_true_eq] at hpair
  exact not_sq_of_between_sq (by simpa [sq] using hpair.1) (by simpa [sq] using hpair.2)

/-- Complete `ℤ²` classification for `k = 2`: `(x + 1)(x + 2) + 1 = y^2` has only the
trivial zero-product solutions `x ∈ {-2, -1}, y = ±1` (`D(2) = 2, X0 = 0`). -/
theorem theorem_1_3_solutions_k2 (x y : ℤ) :
    (brocardPoly 2).eval x = y ^ 2 ↔ (x = -2 ∨ x = -1) ∧ (y = 1 ∨ y = -1) := by
  have hF2 : brocardPoly 2 = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 3 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [brocardPoly, brocardProd, hIcc, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat,
      map_one, map_ofNat]
    ring
  constructor
  · intro hsol
    let A2 : Polynomial ℤ := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    let Δ2 : Polynomial ℤ := Polynomial.C (-3)
    have hrel : A2 ^ 2 - Polynomial.C ((2 : ℤ) ^ 2) * brocardPoly 2 = Δ2 := by
      rw [hF2]; simp only [A2, Δ2, map_pow, map_ofNat, map_neg]; ring
    have hA : PolyPosShift A2 0 := by
      refine polyPosShift_of_deg6 (c0 := 3) (c1 := 2) (c2 := 0) (c3 := 0) (c4 := 0) (c5 := 0)
        (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [A2, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp]
      simp only [map_ofNat, map_zero]; ring
    have hΔ : PolyPosShift (Polynomial.C (-1 : ℤ) * Δ2) 0 := by
      refine polyPosShift_of_deg6 (c0 := 3) (c1 := 0) (c2 := 0) (c3 := 0) (c4 := 0) (c5 := 0)
        (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [Δ2, Polynomial.mul_comp, Polynomial.C_comp]
      simp only [map_ofNat, map_neg, map_one, map_zero]; ring
    have hB : PolyPosShift (Polynomial.C 2 * A2 - 1 - Polynomial.C (-1 : ℤ) * Δ2) 0 := by
      refine polyPosShift_of_deg6 (c0 := 2) (c1 := 4) (c2 := 0) (c3 := 0) (c4 := 0) (c5 := 0)
        (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [A2, Δ2, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
      simp only [map_ofNat, map_neg, map_one, map_zero]; ring
    have hbox := theorem_1_3_horner_taylor_runge_exclusion ⟨1, rfl⟩ (by omega) (Or.inr rfl)
      hrel hA hΔ hB x y hsol
    have hx : x = -2 ∨ x = -1 := by omega
    refine ⟨hx, (sq_eq_one_iff_int y).mp ?_⟩
    rw [← hsol, brocardPoly_eval_trivial (by omega) (by omega)]
  · rintro ⟨hx, hy⟩
    rw [brocardPoly_eval_trivial (by omega) (by omega), (sq_eq_one_iff_int y).mpr hy]

/-- Complete `ℤ²` classification for `k = 4` (Euler's identity): every `x ∈ ℤ` gives
`y = ±(x^2 + 5x + 5)`. -/
theorem theorem_1_3_solutions_k4 (x y : ℤ) :
    (brocardPoly 4).eval x = y ^ 2 ↔
      y = x ^ 2 + 5 * x + 5 ∨ y = -(x ^ 2 + 5 * x + 5) := by
  rw [euler_k4_eval]
  constructor
  · intro h
    have hprod : (y - (x ^ 2 + 5 * x + 5)) * (y + (x ^ 2 + 5 * x + 5)) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h1 | h2 <;> [left; right] <;> linarith
  · rintro (rfl | rfl) <;> ring

private def nonSqTable6 : List (ℕ × ℕ) :=
  [(0, 26), (2, 141), (3, 245), (4, 388), (5, 576), (6, 815), (7, 1111), (8, 1470),
   (9, 1898), (10, 2401), (11, 2985), (12, 3655), (13, 4419), (14, 5282), (15, 6250),
   (16, 7329), (17, 8525), (18, 9844), (19, 11292), (20, 12874)]

private lemma nonSqTable6_valid : checkNonSqTable 6 nonSqTable6 = true := by
  decide

/-- Complete `ℤ²` classification for `k = 6` (`D(6) = 16, X0 = 21`): every integer solution
is either trivial (`-6 ≤ x ≤ -1, y = ±1`) or one of the four symmetric Ramanujan-Brown points
`(1, ±71), (-8, ±71)`. -/
theorem theorem_1_3_solutions_k6 (x y : ℤ) :
    (brocardPoly 6).eval x = y ^ 2 ↔
      ((-6 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1)) ∨ ((x = 1 ∨ x = -8) ∧ (y = 71 ∨ y = -71)) := by
  have hF6 : brocardPoly 6 = Polynomial.X ^ 6 + Polynomial.C 21 * Polynomial.X ^ 5 +
      Polynomial.C 175 * Polynomial.X ^ 4 + Polynomial.C 735 * Polynomial.X ^ 3 +
      Polynomial.C 1624 * Polynomial.X ^ 2 + Polynomial.C 1764 * Polynomial.X +
      Polynomial.C 721 := by
    have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    simp only [brocardPoly, brocardProd, hIcc, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat]
    ring
  constructor
  · intro hsol
    let A6 : Polynomial ℤ :=
      Polynomial.C 16 * Polynomial.X ^ 3 + Polynomial.C 168 * Polynomial.X ^ 2 +
      Polynomial.C 518 * Polynomial.X + Polynomial.C 441
    let Δ6 : Polynomial ℤ :=
      Polynomial.C 756 * Polynomial.X ^ 2 + Polynomial.C 5292 * Polynomial.X + Polynomial.C 9905
    have hrel : A6 ^ 2 - Polynomial.C ((16 : ℤ) ^ 2) * brocardPoly 6 = Δ6 := by
      rw [hF6]; simp only [A6, Δ6, map_pow, map_ofNat]; ring
    have hA : PolyPosShift A6 21 := by
      refine polyPosShift_of_deg6 (c0 := 233583) (c1 := 28742) (c2 := 1176) (c3 := 16)
        (c4 := 0) (c5 := 0) (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [A6, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      simp only [map_ofNat, map_zero]; ring
    have hΔ : PolyPosShift (Polynomial.C 1 * Δ6) 21 := by
      refine polyPosShift_of_deg6 (c0 := 454433) (c1 := 37044) (c2 := 756) (c3 := 0)
        (c4 := 0) (c5 := 0) (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [Δ6, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      simp only [map_ofNat, map_one, map_zero]; ring
    have hB : PolyPosShift (Polynomial.C 2 * A6 - 1 - Polynomial.C 1 * Δ6) 21 := by
      refine polyPosShift_of_deg6 (c0 := 12732) (c1 := 20440) (c2 := 1596) (c3 := 32)
        (c4 := 0) (c5 := 0) (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [A6, Δ6, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
      simp only [map_ofNat, map_one, map_zero]; ring
    have hbox := theorem_1_3_horner_taylor_runge_exclusion ⟨3, rfl⟩ (by omega) (Or.inl rfl)
      hrel hA hΔ hB x y hsol
    -- Split into trivial range [-6, -1], nonneg box [0, 20], and symmetric box [-27, -7]
    have hnonneg : ∀ n : ℕ, n < 21 → n ≠ 1 → (brocardPoly 6).eval (n : ℤ) ≠ y ^ 2 := by
      intro n hn hn1
      have hmem : ∃ r, (n, r) ∈ nonSqTable6 := by
        have hdom : ∀ m : ℕ, m < 21 → m ≠ 1 → nonSqTable6.any (fun p => p.1 == m) = true := by
          decide
        rcases List.any_eq_true.mp (hdom n hn hn1) with ⟨p, hp, hpeq⟩
        simp only [beq_iff_eq] at hpeq
        exact ⟨p.2, hpeq ▸ hp⟩
      rcases hmem with ⟨r, hr⟩
      exact not_sq_of_mem_checkNonSqTable nonSqTable6_valid hr y
    by_cases htriv : -6 ≤ x ∧ x ≤ -1
    · left
      refine ⟨htriv, (sq_eq_one_iff_int y).mp ?_⟩
      rw [← hsol, brocardPoly_eval_trivial htriv.1 htriv.2]
    · right
      have hsq71 : ∀ z : ℤ, z ^ 2 = 71 ^ 2 → z = 71 ∨ z = -71 := fun z hz => by
        have : (z - 71) * (z + 71) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> linarith
      by_cases hge0 : 0 ≤ x
      · have hx1 : x = 1 := by
          by_contra hne1
          have hnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hge0
          exact hnonneg x.toNat (by omega) (by omega) (by rw [hnat]; exact hsol)
        subst hx1
        exact ⟨Or.inl rfl, hsq71 y (hsol.symm.trans brown_six_at_one)⟩
      · have hsym_pos : 0 ≤ -7 - x := by omega
        have hsol_sym : (brocardPoly 6).eval (-7 - x) = y ^ 2 := by
          have := brocardPoly_eval_symm (k := 6) ⟨3, rfl⟩ x
          simpa [show (-(6 : ℤ) - 1 - x) = -7 - x by omega] using this.trans hsol
        have hsym1 : -7 - x = 1 := by
          by_contra hne1
          have hnat : ((-7 - x).toNat : ℤ) = -7 - x := Int.toNat_of_nonneg hsym_pos
          exact hnonneg (-7 - x).toNat (by omega) (by omega) (by rw [hnat]; exact hsol_sym)
        have hxm8 : x = -8 := by omega
        subst hxm8
        exact ⟨Or.inr rfl, hsq71 y (hsol.symm.trans brown_six_at_neg_eight)⟩
  · rintro (⟨⟨hlo, hhi⟩, hy⟩ | ⟨hx, hy⟩)
    · rw [brocardPoly_eval_trivial hlo hhi, (sq_eq_one_iff_int y).mpr hy]
    · have hysq : y ^ 2 = 71 ^ 2 := by rcases hy with rfl | rfl <;> ring
      rcases hx with rfl | rfl
      · rw [brown_six_at_one, hysq]
      · rw [brown_six_at_neg_eight, hysq]

private def nonSqTable8 : List (ℕ × ℕ) :=
  [(0, 200), (1, 602), (2, 1346)]

private lemma nonSqTable8_valid : checkNonSqTable 8 nonSqTable8 = true := by
  decide

/-- Complete `ℤ²` classification for `k = 8` (`D(8) = 1`, pure integer truncation `A_4 ∈ ℤ[X]`,
tiny Runge cutoff `X0 = 3`): zero non-trivial integer solutions. -/
theorem theorem_1_3_solutions_k8 (x y : ℤ) :
    (brocardPoly 8).eval x = y ^ 2 ↔ (-8 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  have hF8 : brocardPoly 8 = Polynomial.X ^ 8 + Polynomial.C 36 * Polynomial.X ^ 7 +
      Polynomial.C 546 * Polynomial.X ^ 6 + Polynomial.C 4536 * Polynomial.X ^ 5 +
      Polynomial.C 22449 * Polynomial.X ^ 4 + Polynomial.C 67284 * Polynomial.X ^ 3 +
      Polynomial.C 118124 * Polynomial.X ^ 2 + Polynomial.C 109584 * Polynomial.X +
      Polynomial.C 40321 := by
    have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    simp only [brocardPoly, brocardProd, hIcc, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat]
    ring
  constructor
  · intro hsol
    let A8 : Polynomial ℤ :=
      Polynomial.X ^ 4 + Polynomial.C 18 * Polynomial.X ^ 3 + Polynomial.C 111 * Polynomial.X ^ 2 +
      Polynomial.C 270 * Polynomial.X + Polynomial.C 204
    let Δ8 : Polynomial ℤ :=
      Polynomial.C 64 * Polynomial.X ^ 2 + Polynomial.C 576 * Polynomial.X + Polynomial.C 1295
    have hrel : A8 ^ 2 - Polynomial.C ((1 : ℤ) ^ 2) * brocardPoly 8 = Δ8 := by
      rw [hF8]; simp only [A8, Δ8, map_pow, map_ofNat, map_one]; ring
    have hA : PolyPosShift A8 3 := by
      refine polyPosShift_of_deg6 (c0 := 2580) (c1 := 1530) (c2 := 327) (c3 := 30)
        (c4 := 1) (c5 := 0) (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [A8, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      simp only [map_ofNat, map_one, map_zero]; ring
    have hΔ : PolyPosShift (Polynomial.C 1 * Δ8) 3 := by
      refine polyPosShift_of_deg6 (c0 := 3599) (c1 := 960) (c2 := 64) (c3 := 0)
        (c4 := 0) (c5 := 0) (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [Δ8, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      simp only [map_ofNat, map_one, map_zero]; ring
    have hB : PolyPosShift (Polynomial.C 2 * A8 - 1 - Polynomial.C 1 * Δ8) 3 := by
      refine polyPosShift_of_deg6 (c0 := 1560) (c1 := 2100) (c2 := 590) (c3 := 60)
        (c4 := 2) (c5 := 0) (c6 := 0) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [A8, Δ8, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
      simp only [map_ofNat, map_one, map_zero]; ring
    have hbox := theorem_1_3_horner_taylor_runge_exclusion ⟨4, rfl⟩ (by omega) (Or.inl rfl)
      hrel hA hΔ hB x y hsol
    have hnonneg : ∀ n : ℕ, n < 3 → (brocardPoly 8).eval (n : ℤ) ≠ y ^ 2 := by
      intro n hn
      have hdom : ∀ m : ℕ, m < 3 → nonSqTable8.any (fun p => p.1 == m) = true := by decide
      rcases List.any_eq_true.mp (hdom n hn) with ⟨⟨x', r⟩, hp, hpeq⟩
      simp only [beq_iff_eq] at hpeq
      subst hpeq
      exact not_sq_of_mem_checkNonSqTable nonSqTable8_valid hp y
    by_cases htriv : -8 ≤ x ∧ x ≤ -1
    · refine ⟨htriv, (sq_eq_one_iff_int y).mp ?_⟩
      rw [← hsol, brocardPoly_eval_trivial htriv.1 htriv.2]
    · exfalso
      by_cases hge0 : 0 ≤ x
      · have hnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hge0
        exact hnonneg x.toNat (by omega) (by rw [hnat]; exact hsol)
      · have hsym_pos : 0 ≤ -9 - x := by omega
        have hsol_sym : (brocardPoly 8).eval (-9 - x) = y ^ 2 := by
          have := brocardPoly_eval_symm (k := 8) ⟨4, rfl⟩ x
          simpa [show (-(8 : ℤ) - 1 - x) = -9 - x by omega] using this.trans hsol
        have hnat : ((-9 - x).toNat : ℤ) = -9 - x := Int.toNat_of_nonneg hsym_pos
        exact hnonneg (-9 - x).toNat (by omega) (by rw [hnat]; exact hsol_sym)
  · rintro ⟨⟨hlo, hhi⟩, hy⟩
    rw [brocardPoly_eval_trivial hlo hhi, (sq_eq_one_iff_int y).mpr hy]

private def nonSqRoots12 : List ℕ :=
  [21886, 78911, 208780, 466846, 933693,
   1721645, 2981976, 4912833, 7767871, 11865620,
   17599558, 25448919, 35990207, 49909438, 68015099,
   91251831, 120714826, 157664948, 203544572, 259994148,
   328869475, 412259704, 512506060, 632221280, 774309770,
   941988491, 1138808556, 1368677547, 1635882561, 1945113966,
   2301489883, 2710581382, 3178438408, 3711616417, 4317203737,
   5002849648, 5776793183, 6647892644, 7625655848, 8720271083,
   9942638789, 11304403958, 12817989254, 14496628853, 16354403003,
   18406273304, 20668118708, 23156772239, 25890058434, 28886831499,
   32167014195, 35751637434, 39662880600, 43924112589, 48559933569,
   53596217460, 59060155134, 64980298335, 71386604319, 78310481214,
   85784834100, 93844111809, 102524354445, 111863241624, 121900141434,
   132676160115, 144234192459, 156618972930, 169877127504, 184057226229,
   199209836505, 215387577084, 232645172790, 251039509959, 270629692599,
   291477099270, 313645440684, 337200818025, 362211781989, 388749392544,
   416887279410, 446701703259, 478271617635, 511678731594, 547007573064,
   584345552925, 623783029809]

private def checkNonSqList12 (idx : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs =>
    let v := brocardEvalNat 12 idx
    decide (r * r < v ∧ v < (r + 1) * (r + 1)) && checkNonSqList12 (idx + 1) rs

private lemma checkNonSqList12_valid : checkNonSqList12 0 nonSqRoots12 = true := by
  decide

private lemma checkNonSqList12_len : nonSqRoots12.length = 87 := by
  decide

private lemma not_sq_of_checkNonSqList12 {idx : ℕ} {rs : List ℕ}
    (hchk : checkNonSqList12 idx rs = true) {n : ℕ} (hn : n < rs.length) :
    ∀ y : ℤ, (brocardPoly 12).eval ((idx + n : ℕ) : ℤ) ≠ y ^ 2 := by
  induction rs generalizing idx n with
  | nil => simp at hn
  | cons r rs ih =>
    simp only [checkNonSqList12, Bool.and_eq_true, decide_eq_true_eq] at hchk
    cases n with
    | zero =>
      intro y
      rw [Nat.add_zero, brocardPoly_eval_natCast]
      exact not_sq_of_between_sq (by simpa [sq] using hchk.1.1) (by simpa [sq] using hchk.1.2) y
    | succ n' =>
      have hrec := ih hchk.2 (by simpa using hn)
      intro y
      have hidx : idx + (n' + 1) = (idx + 1) + n' := by omega
      rw [hidx]
      exact hrec y

/-- Complete `ℤ²` classification for `k = 12` (`D(12) = 2, X0 = 87`): zero non-trivial
integer solutions. -/
theorem theorem_1_3_solutions_k12 (x y : ℤ) :
    (brocardPoly 12).eval x = y ^ 2 ↔ (-12 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  let A12 : Polynomial ℤ :=
    Polynomial.C 2 * Polynomial.X ^ 6 + Polynomial.C 78 * Polynomial.X ^ 5 +
    Polynomial.C 1196 * Polynomial.X ^ 4 + Polynomial.C 9126 * Polynomial.X ^ 3 +
    Polynomial.C 35945 * Polynomial.X ^ 2 + Polynomial.C 67431 * Polynomial.X +
    Polynomial.C 44343
  let Δ12 : Polynomial ℤ :=
    Polynomial.C 34749 * Polynomial.X ^ 4 + Polynomial.C 903474 * Polynomial.X ^ 3 +
    Polynomial.C 8519823 * Polynomial.X ^ 2 + Polynomial.C 34414146 * Polynomial.X +
    Polynomial.C 50295245
  have hrel : A12 ^ 2 - Polynomial.C ((2 : ℤ) ^ 2) * brocardPoly 12 = Δ12 := by
    have hIcc : Finset.Icc 1 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
    simp only [brocardPoly, brocardProd, hIcc, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Nat.cast_one, Nat.cast_ofNat, A12, Δ12, map_pow, map_one, map_ofNat]
    ring
  constructor
  · intro hsol
    have hA : PolyPosShift A12 87 := by
      refine polyPosShift_of_deg6 (c0 := 1330826751243) (c1 := 85517341569)
        (c2 := 2289058145) (c3 := 32669274) (c4 := 262196) (c5 := 1122) (c6 := 2) ?_
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [A12, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      simp only [map_ofNat]; ring
    have hΔ : PolyPosShift (Polynomial.C 1 * Δ12) 87 := by
      refine polyPosShift_of_deg6 (c0 := 2653233110645) (c1 := 113561330454)
        (c2 := 1822417623) (c3 := 12996126) (c4 := 34749) (c5 := 0) (c6 := 0) ?_
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [Δ12, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      simp only [map_ofNat, map_one, map_zero]; ring
    have hB : PolyPosShift (Polynomial.C 2 * A12 - 1 - Polynomial.C 1 * Δ12) 87 := by
      refine polyPosShift_of_deg6 (c0 := 8420391840) (c1 := 57473352684)
        (c2 := 2755698667) (c3 := 52342422) (c4 := 489643) (c5 := 2244) (c6 := 4) ?_
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [A12, Δ12, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp]
      simp only [map_ofNat, map_one]; ring
    have hbox := theorem_1_3_horner_taylor_runge_exclusion ⟨6, rfl⟩ (by omega) (Or.inl rfl)
      hrel hA hΔ hB x y hsol
    have hnonneg : ∀ n : ℕ, n < 87 → (brocardPoly 12).eval (n : ℤ) ≠ y ^ 2 := by
      intro n hn
      have h := not_sq_of_checkNonSqList12 checkNonSqList12_valid
        (by rw [checkNonSqList12_len]; exact hn) y
      simpa using h
    by_cases htriv : -12 ≤ x ∧ x ≤ -1
    · refine ⟨htriv, (sq_eq_one_iff_int y).mp ?_⟩
      rw [← hsol, brocardPoly_eval_trivial htriv.1 htriv.2]
    · exfalso
      by_cases hge0 : 0 ≤ x
      · have hnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hge0
        exact hnonneg x.toNat (by omega) (by rw [hnat]; exact hsol)
      · have hsym_pos : 0 ≤ -13 - x := by omega
        have hsol_sym : (brocardPoly 12).eval (-13 - x) = y ^ 2 := by
          have := brocardPoly_eval_symm (k := 12) ⟨6, rfl⟩ x
          simpa [show (-(12 : ℤ) - 1 - x) = -13 - x by omega] using this.trans hsol
        have hnat : ((-13 - x).toNat : ℤ) = -13 - x := Int.toNat_of_nonneg hsym_pos
        exact hnonneg (-13 - x).toNat (by omega) (by rw [hnat]; exact hsol_sym)
  · rintro ⟨⟨hlo, hhi⟩, hy⟩
    rw [brocardPoly_eval_trivial hlo hhi, (sq_eq_one_iff_int y).mpr hy]

/-! ### 4. Theorem 2.1: Unconditional Euclid-Jacobi Linear Non-Square Cutoff (`p_min(A) < 8|A|`) -/

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hc : Nat.Coprime b m) :
    Nat.Coprime a m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

private lemma exists_nat_jacobiSym_eq_neg_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ r : ℕ, jacobiSym (r : ℤ) q = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hq2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨a.val, ?_⟩
  have hcast : ((a.val : ℤ) : ZMod q) = a := by simp
  rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, hcast]
  exact ha

private lemma odd_prod_of_primes_ne_two (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    Odd (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_info := hS a (Finset.mem_insert_self a s)
    exact (ha_info.1.odd_of_ne_two ha_info.2).mul
      (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))

private lemma prod_prime_dvd_of_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) : (∏ p ∈ S, p) ∣ n := by
  have hfac := Nat.prod_factorization_pow_eq_self hn
  rw [← hfac, Finsupp.prod]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset S n.primeFactors
    (fun p => p ^ n.factorization p) hS)
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hmem : p ∈ n.primeFactors := hS hp
  have hpos : 1 ≤ n.factorization p :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem)))
  exact dvd_pow_self p (by omega)

/-- **Theorem 2.1 (Part 1 — Unconditional Euclid-Jacobi Linear Non-Square Prime Witness):**
For every nonzero non-square integer `A ∈ ℤ`, there exists an odd prime `p < 8 * |A|` with
`¬ (p : ℤ) ∣ A`, `jacobiSym A p = -1`, and `¬ IsSquare (A : ZMod p)`. -/
theorem theorem_2_1_exists_odd_prime_nonresidue {A : ℤ} (hA0 : A ≠ 0) (hnsq : ¬ IsSquare A) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < 8 * A.natAbs ∧ ¬ (p : ℤ) ∣ A ∧
      jacobiSym A p = -1 ∧ ¬ IsSquare (A : ZMod p) := by
  set a := A.natAbs
  have ha0 : a ≠ 0 := Int.natAbs_ne_zero.mpr hA0
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  set ε : ℤ := if 0 ≤ A then 1 else -1
  have hε_cases : ε = 1 ∨ ε = -1 := by simp only [ε]; split_ifs <;> simp
  have hA_eq_εa : A = ε * (a : ℤ) := by
    simp only [ε, a]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h]
    · rw [neg_one_mul]; omega
  -- Prime-factorization split: a = 2^e * d_odd * s^2
  set SB : Finset ℕ := a.primeFactors.filter (fun p => p ≠ 2)
  set Sd : Finset ℕ := SB.filter (fun p => Odd (a.factorization p))
  set B : ℕ := ∏ p ∈ SB, p
  set d_odd : ℕ := ∏ p ∈ Sd, p
  set e : ℕ := a.factorization 2 % 2
  set s : ℕ := ∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2)
  have hSB_prime : ∀ p ∈ SB, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
  have hB_odd : Odd B := odd_prod_of_primes_ne_two SB hSB_prime
  have hB_pos : 0 < B := by rcases hB_odd with ⟨k, hk⟩; omega
  have hB_dvd : B ∣ a := prod_prime_dvd_of_subset ha0 (Finset.filter_subset _ _)
  have hB_le : B ≤ a := Nat.le_of_dvd ha_pos hB_dvd
  have hd_odd : Odd d_odd :=
    odd_prod_of_primes_ne_two Sd fun p hp => hSB_prime p (Finset.mem_filter.mp hp).1
  have ha_decomp : a = 2 ^ e * d_odd * s ^ 2 := by
    have hfac := Nat.prod_factorization_pow_eq_self ha0
    rw [Finsupp.prod] at hfac
    have hrem : ∏ p ∈ a.primeFactors, p ^ (a.factorization p % 2) = 2 ^ e * d_odd := by
      have hmod_val : ∀ p : ℕ, p ^ (a.factorization p % 2) =
          if Odd (a.factorization p) then p else 1 := by
        intro p
        rcases Nat.even_or_odd (a.factorization p) with hev | hodd
        · have hnot : ¬ Odd (a.factorization p) := Nat.not_odd_iff_even.mpr hev
          have h0 : a.factorization p % 2 = 0 := Nat.even_iff.mp hev
          simp [hnot, h0]
        · have h1 : a.factorization p % 2 = 1 := Nat.odd_iff.mp hodd
          simp [hodd, h1]
      have hpart : a.primeFactors =
          (if 2 ∈ a.primeFactors then {2} else ∅) ∪ SB := by
        ext p
        simp only [SB, Finset.mem_union, Finset.mem_filter]
        split_ifs with h2
        · simp only [Finset.mem_singleton]
          constructor
          · intro hp; by_cases hp2 : p = 2; exact Or.inl hp2; exact Or.inr ⟨hp, hp2⟩
          · rintro (rfl | ⟨hp, _⟩); exact h2; exact hp
        · simp only [Finset.notMem_empty, false_or]
          exact ⟨fun hp => ⟨hp, fun hp2 => h2 (hp2 ▸ hp)⟩, fun h => h.1⟩
      have hdisj : Disjoint (if 2 ∈ a.primeFactors then ({2} : Finset ℕ) else ∅) SB := by
        split_ifs
        · rw [Finset.disjoint_singleton_left]; simp [SB]
        · exact Finset.disjoint_empty_left SB
      rw [hpart, Finset.prod_union hdisj]
      congr 1
      · split_ifs with h2
        · simp [e]
        · have h0 : a.factorization 2 = 0 :=
            Finsupp.notMem_support_iff.mp (Nat.support_factorization a ▸ h2)
          simp [e, h0]
      · simp_rw [hmod_val]
        rw [← Finset.prod_filter]
    calc a = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := hfac.symm
      _ = ∏ p ∈ a.primeFactors, (p ^ (a.factorization p % 2) * (p ^ (a.factorization p / 2)) ^ 2) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, ← pow_add, mul_comm (a.factorization p / 2) 2, Nat.mod_add_div]
      _ = (∏ p ∈ a.primeFactors, p ^ (a.factorization p % 2)) * s ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ = 2 ^ e * d_odd * s ^ 2 := by rw [hrem]
  have hA_decomp : A = ε * ((2 ^ e : ℕ) : ℤ) * (d_odd : ℤ) * (s : ℤ) ^ 2 := by
    rw [hA_eq_εa, ha_decomp]; push_cast; ring
  -- Helper: from ANY odd N < 8*a with Coprime N B and jacobiSym A N = -1, extract the witness prime p
  have hextract : ∀ N : ℕ, 0 < N → N < 8 * a → Odd N → Nat.Coprime N B → jacobiSym A N = -1 →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < 8 * a ∧ ¬ (p : ℤ) ∣ A ∧
        jacobiSym A p = -1 ∧ ¬ IsSquare (A : ZMod p) := by
    intro N hNpos hNlt hNodd hNcopB hJ
    obtain ⟨p, hp, hpN, hJp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      rcases hNodd with ⟨k, hk⟩
      rcases hpN with ⟨t, ht⟩
      omega
    have hplt : p < 8 * a := lt_of_le_of_lt (Nat.le_of_dvd hNpos hpN) hNlt
    have hndvd : ¬ (p : ℤ) ∣ A := by
      intro hdvd
      have hdvd_a : p ∣ a := Int.ofNat_dvd_left.mp hdvd
      have hpSB : p ∈ SB := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd_a, ha0⟩, hp2⟩
      have hpB : p ∣ B := Finset.dvd_prod_of_mem _ hpSB
      exact hp.not_dvd_one (hNcopB.gcd_eq_one ▸ Nat.dvd_gcd hpN hpB)
    have hnsq_mod : ¬ IsSquare (A : ZMod p) :=
      ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hJp
    exact ⟨p, hp, hp2, hplt, hndvd, hJp, hnsq_mod⟩
  -- Helper: Coprime N B and Odd N implies jacobiSym (s^2) N = 1
  have hJs2 : ∀ N : ℕ, Odd N → Nat.Coprime N B → jacobiSym ((s : ℤ) ^ 2) N = 1 := by
    intro N hNodd hNcopB
    have hs_dvd : s ∣ a := by
      have : s ^ 2 ∣ a := ⟨2 ^ e * d_odd, by rw [ha_decomp]; ring⟩
      exact dvd_trans (dvd_pow_self s (by decide)) this
    have hcop_s : Nat.Coprime s N := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpN : p ∣ N := dvd_trans hpdvd (Nat.gcd_dvd_right s N)
      have hps : p ∣ s := dvd_trans hpdvd (Nat.gcd_dvd_left s N)
      have hpa : p ∣ a := dvd_trans hps hs_dvd
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; rcases hNodd with ⟨k, hk⟩; rcases hpN with ⟨t, ht⟩; omega
      have hpB : p ∣ B := Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩, hp2⟩)
      exact hp.not_dvd_one (hNcopB.gcd_eq_one ▸ Nat.dvd_gcd hpN hpB)
    exact jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hcop_s)
  -- Split on whether Sd is empty (Cases 1 & 2) or nonempty (Case 3)
  by_cases hSd : Sd = ∅
  · have hd1 : d_odd = 1 := by simp [d_odd, hSd]
    have he_cases : e = 0 ∨ e = 1 := by simp only [e]; omega
    rcases he_cases with he0 | he1
    · -- Case 1: e = 0, d_odd = 1, so A = ε * s^2; since ¬ IsSquare A, ε = -1!
      have hε_neg : ε = -1 := by
        rcases hε_cases with h1 | hm1
        · exfalso; apply hnsq
          refine ⟨(s : ℤ), ?_⟩
          rw [hA_decomp, h1, he0, hd1]; ring
        · exact hm1
      have hcop4B : Nat.Coprime 4 B := by
        have h2B : Nat.Coprime 2 B := Nat.coprime_two_left.mpr hB_odd
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2B.pow_left 2
      let cr := Nat.chineseRemainder hcop4B 3 1
      have hNlt : cr.1 < 4 * B := Nat.chineseRemainder_lt_mul hcop4B 3 1 (by decide) (by omega)
      have hmod4 : cr.1 % 4 = 3 := cr.2.1
      have hmodB : cr.1 % B = 1 % B := cr.2.2
      have hNpos : 0 < cr.1 := by omega
      have hNodd : Odd cr.1 := Nat.odd_iff.mpr (by omega)
      have hNcopB : Nat.Coprime cr.1 B :=
        coprime_of_modEq hmodB (Nat.coprime_one_left B)
      have hJ : jacobiSym A cr.1 = -1 := by
        rw [hA_decomp, hε_neg, he0, hd1]
        simp only [pow_zero, Nat.cast_one, mul_one, jacobiSym.mul_left, hJs2 cr.1 hNodd hNcopB,
          jacobiSym.at_neg_one hNodd]
        have hχ4 : ZMod.χ₄ (cr.1 : ZMod 4) = -1 := by
          have : (cr.1 : ZMod 4) = (3 : ZMod 4) := by
            rw [← ZMod.natCast_mod cr.1 4, hmod4]; rfl
          rw [this]; decide
        simpa using hχ4
      exact hextract cr.1 hNpos (by omega) hNodd hNcopB hJ
    · -- Case 2: e = 1, d_odd = 1, so 2 ∣ a (hence 2 * B ≤ a) and A = ± 2 * s^2
      have h2dvd : 2 ∣ a := by
        rw [ha_decomp, he1, pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 d_odd) _
      have h2B_dvd : 2 * B ∣ a := (Nat.coprime_two_left.mpr hB_odd).mul_dvd_of_dvd_of_dvd h2dvd hB_dvd
      have h2B_le : 2 * B ≤ a := Nat.le_of_dvd ha_pos h2B_dvd
      have hcop8B : Nat.Coprime 8 B := by
        have h2B : Nat.Coprime 2 B := Nat.coprime_two_left.mpr hB_odd
        simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2B.pow_left 3
      let cr := Nat.chineseRemainder hcop8B 5 1
      have hNlt : cr.1 < 8 * B := Nat.chineseRemainder_lt_mul hcop8B 5 1 (by decide) (by omega)
      have hmod8 : cr.1 % 8 = 5 := cr.2.1
      have hmodB : cr.1 % B = 1 % B := cr.2.2
      have hNpos : 0 < cr.1 := by omega
      have hNodd : Odd cr.1 := Nat.odd_iff.mpr (by omega)
      have hNcopB : Nat.Coprime cr.1 B :=
        coprime_of_modEq hmodB (Nat.coprime_one_left B)
      have hcast8 : (cr.1 : ZMod 8) = (5 : ZMod 8) := by
        rw [← ZMod.natCast_mod cr.1 8, hmod8]; rfl
      have hJ : jacobiSym A cr.1 = -1 := by
        rw [hA_decomp, he1, hd1]
        simp only [pow_one, Nat.cast_ofNat, Nat.cast_one, mul_one, jacobiSym.mul_left,
          hJs2 cr.1 hNodd hNcopB]
        rcases hε_cases with h1 | hm1
        · rw [h1, jacobiSym.one_left, one_mul, jacobiSym.at_two hNodd]
          have : ZMod.χ₈ (cr.1 : ZMod 8) = -1 := by rw [hcast8]; decide
          simpa using this
        · rw [hm1, ← jacobiSym.mul_left, show (-1 : ℤ) * 2 = -2 by norm_num,
            jacobiSym.at_neg_two hNodd]
          have : ZMod.χ₈' (cr.1 : ZMod 8) = -1 := by rw [hcast8]; decide
          simpa using this
      exact hextract cr.1 hNpos (by omega) hNodd hNcopB hJ
  · -- Case 3: Sd is nonempty; pick odd prime q ∈ Sd ⊆ SB
    obtain ⟨q, hqSd⟩ := Finset.nonempty_iff_ne_empty.mpr hSd
    have hqSB : q ∈ SB := (Finset.mem_filter.mp hqSd).1
    obtain ⟨hqPrime, hq2⟩ := hSB_prime q hqSB
    set B' : ℕ := ∏ p ∈ SB.erase q, p
    set d' : ℕ := ∏ p ∈ Sd.erase q, p
    have hB_eq : B = q * B' := (Finset.mul_prod_erase SB _ hqSB).symm
    have hd_eq : d_odd = q * d' := (Finset.mul_prod_erase Sd _ hqSd).symm
    have hd'_dvd_B' : d' ∣ B' :=
      Finset.prod_dvd_prod_of_subset (Sd.erase q) (SB.erase q) id
        (Finset.erase_subset_erase q (Finset.filter_subset _ _))
    have hcop_q_B' : Nat.Coprime q B' := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpSB : p ∈ SB := (Finset.mem_erase.mp hp).2
      have hpne : p ≠ q := (Finset.mem_erase.mp hp).1
      exact (hqPrime.coprime_iff_not_dvd).mpr fun hdvd =>
        hpne ((Nat.prime_dvd_prime_iff_eq hqPrime (hSB_prime p hpSB).1).mp hdvd).symm
    have hcop8B : Nat.Coprime 8 B := by
      have h2B : Nat.Coprime 2 B := Nat.coprime_two_left.mpr hB_odd
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2B.pow_left 3
    obtain ⟨r, hrJ⟩ := exists_nat_jacobiSym_eq_neg_one hqPrime hq2
    let cr1 := Nat.chineseRemainder hcop_q_B' r 1
    let cr2 := Nat.chineseRemainder hcop8B 1 cr1.1
    set N := cr2.1
    have hNlt : N < 8 * B := Nat.chineseRemainder_lt_mul hcop8B 1 cr1.1 (by decide) (by omega)
    have hmod8 : N % 8 = 1 := cr2.2.1
    have hmod4 : N % 4 = 1 := by omega
    have hNpos : 0 < N := by omega
    have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
    have hN_mod_q : N ≡ r [MOD q] :=
      (cr2.2.2.of_dvd (hB_eq ▸ dvd_mul_right q B')).trans cr1.2.1
    have hN_mod_B' : N ≡ 1 [MOD B'] :=
      (cr2.2.2.of_dvd (hB_eq ▸ dvd_mul_left B' q)).trans cr1.2.2
    have hN_mod_d' : N ≡ 1 [MOD d'] := hN_mod_B'.of_dvd hd'_dvd_B'
    have hcop_r_q : Nat.Coprime r q := by
      have hne0 : jacobiSym (r : ℤ) q ≠ 0 := by rw [hrJ]; norm_num
      have hg : (r : ℤ).gcd q = 1 := by
        by_contra hne
        have h0 := (jacobiSym.eq_zero_iff (a := (r : ℤ)) (b := q)).mpr ⟨hqPrime.ne_zero, hne⟩
        exact hne0 h0
      simpa [Int.gcd_natCast_natCast, Nat.Coprime] using hg
    have hcop_N_q : Nat.Coprime N q := coprime_of_modEq hN_mod_q hcop_r_q
    have hcop_N_B' : Nat.Coprime N B' := coprime_of_modEq hN_mod_B' (Nat.coprime_one_left B')
    have hNcopB : Nat.Coprime N B := by
      rw [hB_eq]; exact hcop_N_q.mul_right hcop_N_B'
    have hd'_ne0 : d' ≠ 0 := by
      have : 0 < d_odd := by rcases hd_odd with ⟨k, hk⟩; omega
      rw [hd_eq] at this
      exact Nat.ne_of_gt (Nat.pos_of_mul_pos_left this)
    have hJd_odd : jacobiSym (d_odd : ℤ) N = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hd_odd hmod4]
      rw [hd_eq, jacobiSym.mul_right' (N : ℤ) hqPrime.ne_zero hd'_ne0]
      have h1 : jacobiSym (N : ℤ) q = -1 := by
        rw [jacobiSym.mod_left, show (N : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) by
          exact_mod_cast hN_mod_q, ← jacobiSym.mod_left]
        exact hrJ
      have h2 : jacobiSym (N : ℤ) d' = 1 := by
        rw [jacobiSym.mod_left, show (N : ℤ) % (d' : ℤ) = (1 : ℤ) % (d' : ℤ) by
          exact_mod_cast hN_mod_d', ← jacobiSym.mod_left, jacobiSym.one_left]
      rw [h1, h2, mul_one]
    have hJε : jacobiSym ε N = 1 := by
      rcases hε_cases with h1 | hm1
      · rw [h1, jacobiSym.one_left]
      · rw [hm1, jacobiSym.at_neg_one hNodd]
        have hcast4 : (N : ZMod 4) = (1 : ZMod 4) := by
          rw [← ZMod.natCast_mod N 4, hmod4]; rfl
        have : ZMod.χ₄ (N : ZMod 4) = 1 := by rw [hcast4]; decide
        simpa using this
    have hJ2 : jacobiSym (2 : ℤ) N = 1 := by
      rw [jacobiSym.at_two hNodd]
      have hcast8 : (N : ZMod 8) = (1 : ZMod 8) := by
        rw [← ZMod.natCast_mod N 8, hmod8]; rfl
      have : ZMod.χ₈ (N : ZMod 8) = 1 := by rw [hcast8]; decide
      simpa using this
    have hJ : jacobiSym A N = -1 := by
      rw [hA_decomp]
      simp only [jacobiSym.mul_left, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.pow_left,
        hJε, hJ2, one_pow, hJd_odd, hJs2 N hNodd hNcopB]
      ring
    exact hextract N hNpos (by omega) hNodd hNcopB hJ

/-- **Theorem 2.1 (Part 2 — Unconditional Linear Cutoff for Shifted Factorials `n! + A = m^2`):**
For every nonzero non-square integer `A`, there is an odd prime `p < 8 * |A|` with
`¬ (p : ℤ) ∣ A` and `jacobiSym A p = -1` (equivalently `legendreSym p A = -1`) such that
`n! + A = m^2` has zero integer solutions for all `n ≥ p`. -/
theorem theorem_2_1_no_factorial_shift_solution {A : ℤ} (hA0 : A ≠ 0) (hnsq : ¬ IsSquare A) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < 8 * A.natAbs ∧ ¬ (p : ℤ) ∣ A ∧
      jacobiSym A p = -1 ∧ ∀ n : ℕ, p ≤ n → ∀ m : ℤ, (n.factorial : ℤ) + A ≠ m ^ 2 := by
  obtain ⟨p, hp, hp2, hplt, hndvd, hJ, hnsq_mod⟩ :=
    theorem_2_1_exists_odd_prime_nonresidue hA0 hnsq
  refine ⟨p, hp, hp2, hplt, hndvd, hJ, ?_⟩
  intro n hpn m hsol
  apply hnsq_mod
  refine ⟨(m : ZMod p), ?_⟩
  have hpdvd : p ∣ n.factorial := Nat.dvd_factorial hp.pos hpn
  have hzero : ((n.factorial : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact hpdvd
  have hcast := congrArg (Int.cast (R := ZMod p)) hsol
  simp only [Int.cast_add, hzero, zero_add, Int.cast_pow] at hcast
  simpa [sq] using hcast

end BrocardFactorial
