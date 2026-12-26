/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial

import Mathlib.Tactic

/-!
# Sanity Tests, Non-Vacuity Witnesses, and Open-Problem Receipts (`BrocardFactorial.Sanity`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Exercises 100% of the Trusted Definition Surface of `Challenge.lean` with both affirmative
and negative kernel-checked theorems, supplies exact kernel-bound non-vacuity witnesses
(`∃ ..., True`) for every unconditional binder-bearing compared theorem, and proves exact
open-problem receipts (`L ↔ ¬ D`) for the four compared theorems conditional on open
problems (`WeakABCConjectureFails`, `BrocardNoSolutionGe160505`, `BrocardConjectureGivenSieve`).
-/

@[expose] public section

open Finset Polynomial

namespace BrocardFactorial.Sanity

/-! ## 1. Affirmative and Negative Definition Tests (30 / 30 Non-Sort Definitions) -/

theorem isBrownPair_aff : IsBrownPair 4 5 :=
  brown_four

theorem isBrownPair_neg : ¬ IsBrownPair 3 3 := by
  decide

theorem brocardProd_aff : (brocardProd 2).eval 0 = 2 := by
  rw [brocardProd_eval_zero]
  decide

theorem brocardProd_neg : (brocardProd 2).eval 0 ≠ 1 := by
  rw [brocardProd_eval_zero]
  decide

theorem brocardPoly_aff : (brocardPoly 2).eval 0 = 3 := by
  rw [brocardPoly_eval_zero]
  decide

theorem brocardPoly_neg : (brocardPoly 2).eval 0 ≠ 2 := by
  rw [brocardPoly_eval_zero]
  decide

theorem brocardProdQ_aff : (brocardProdQ 2).natDegree = 2 :=
  brocardProdQ_natDegree 2

theorem brocardProdQ_neg : (brocardProdQ 2).natDegree ≠ 1 := by
  rw [brocardProdQ_natDegree]
  decide

theorem brocardPolyQ_aff : (brocardPolyQ 2).natDegree = 2 :=
  brocardPolyQ_natDegree (by decide)

theorem brocardPolyQ_neg : (brocardPolyQ 2).natDegree ≠ 1 := by
  rw [brocardPolyQ_natDegree (by decide)]
  decide

theorem binDigitSum_aff : binDigitSum 7 = 3 := by
  decide

theorem binDigitSum_neg : binDigitSum 7 ≠ 2 := by
  decide

theorem isClearedBy_aff : IsClearedBy 2 (1 / 2 : ℚ) :=
  ⟨1, by norm_num⟩

theorem isClearedBy_neg : ¬ IsClearedBy 1 (1 / 2 : ℚ) := by
  rintro ⟨c, hc⟩
  have h2 : (2 : ℚ) * (c : ℚ) = 1 := by
    simp only [Nat.cast_one, one_mul] at hc
    linarith
  have h2z : (2 : ℤ) * c = 1 := by exact_mod_cast h2
  omega

theorem polyClearedBy_aff : PolyClearedBy 2 (laurentTrunc 1) := by
  rw [← laurentDenom_one]
  exact laurentDenom_clears 1

theorem polyClearedBy_neg : ¬ PolyClearedBy 1 (laurentTrunc 1) := by
  rw [polyClearedBy_laurentTrunc_iff, laurentDenom_one]
  decide

theorem brocardRevPolyQ_aff :
    PowerSeries.constantCoeff (brocardRevPolyQ 2 : PowerSeries ℚ) = 1 :=
  brocardRevPolyQ_constantCoeff 2

theorem brocardRevPolyQ_neg :
    PowerSeries.constantCoeff (brocardRevPolyQ 2 : PowerSeries ℚ) ≠ 0 := by
  rw [brocardRevPolyQ_constantCoeff]
  norm_num

theorem truncRev_aff : (truncRev 1 (laurentSeries 1)).natDegree = 1 :=
  truncRev_natDegree (laurentSeries_constantCoeff 1)

theorem truncRev_neg : (truncRev 1 (laurentSeries 1)).natDegree ≠ 0 := by
  rw [truncRev_natDegree (laurentSeries_constantCoeff 1)]
  decide

theorem laurentSeries_aff : PowerSeries.constantCoeff (laurentSeries 1) = 1 :=
  laurentSeries_constantCoeff 1

theorem laurentSeries_neg : PowerSeries.constantCoeff (laurentSeries 1) ≠ 0 := by
  rw [laurentSeries_constantCoeff]
  norm_num

theorem laurentTrunc_aff : (laurentTrunc 1).natDegree = 1 :=
  laurentTrunc_natDegree 1

theorem laurentTrunc_neg : (laurentTrunc 1).natDegree ≠ 0 := by
  rw [laurentTrunc_natDegree]
  decide

theorem laurentDenom_aff : laurentDenom 1 = 2 :=
  laurentDenom_one

theorem laurentDenom_neg : laurentDenom 1 ≠ 1 := by
  rw [laurentDenom_one]
  decide

theorem laurentDenomFormula_aff : laurentDenomFormula 1 = 2 := by
  decide

theorem laurentDenomFormula_neg : laurentDenomFormula 1 ≠ 1 := by
  decide

theorem laurentIntPoly_aff :
    (laurentIntPoly 1).map (Int.castRingHom ℚ) = Polynomial.C (2 : ℚ) * laurentTrunc 1 := by
  rw [laurentIntPoly_map, laurentDenom_one]
  simp only [Nat.cast_ofNat]

theorem laurentIntPoly_neg : laurentIntPoly 1 ≠ 0 := by
  intro h
  have hm := laurentIntPoly_map 1
  rw [h, Polynomial.map_zero, laurentDenom_one] at hm
  have hc := congrArg (fun P : Polynomial ℚ => P.coeff 1) hm
  simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul] at hc
  have hlc : (laurentTrunc 1).coeff 1 = 1 := by
    have hmon := (laurentTrunc_monic 1).leadingCoeff
    rw [Polynomial.leadingCoeff, laurentTrunc_natDegree] at hmon
    exact hmon
  rw [hlc] at hc
  norm_num at hc

theorem brocardDelta_aff : (brocardDelta 1).natDegree ≤ 0 :=
  theorem_1_3_delta_natDegree_le le_rfl

theorem brocardDelta_neg : brocardDelta 1 ≠ 0 :=
  theorem_1_3_delta_ne_zero le_rfl (by decide)

theorem polyPosShift_aff : PolyPosShift (Polynomial.X + 1) 0 := by
  have hcomp : (Polynomial.X + (1 : Polynomial ℤ)).comp (Polynomial.X + Polynomial.C 0) =
      Polynomial.X + 1 := by
    simp
  refine ⟨?_, ?_⟩
  · rw [hcomp]; simp
  · intro i
    rw [hcomp, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
    rcases i with _ | _ | _ <;> simp

theorem polyPosShift_neg : ¬ PolyPosShift (-1 : Polynomial ℤ) 0 := by
  intro h
  have h0 := h.1
  simp only [Polynomial.neg_comp, Polynomial.one_comp, Polynomial.coeff_neg,
    Polynomial.coeff_one_zero] at h0
  omega

theorem primorial_aff : primorial 5 = 30 := by
  decide

theorem primorial_neg : primorial 5 ≠ 120 := by
  decide

theorem radical_aff : radical (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 :=
  theorem_2_3_reyssat_radical_eq

theorem radical_neg : radical (2 * (3 ^ 10 * 109) * 23 ^ 5) ≠ 0 := by
  rw [theorem_2_3_reyssat_radical_eq]
  decide

theorem weakABC_aff : WeakABC 1 0 1 1 := by
  intro a b c _ _ _ _
  simp only [zero_mul, one_mul, pow_one]
  exact pow_pos (radical_pos (a * b * c)) 2

theorem weakABC_neg : ¬ WeakABC 1 2 1 2 := by
  intro h
  have h12 := h 1 1 2 (by decide) (by decide) rfl (by decide)
  have hrad : radical (1 * 1 * 2) ≤ 2 := radical_le_self (by decide)
  have hpow : 1 ^ 2 * radical (1 * 1 * 2) ^ (2 + 1) ≤ 1 ^ 2 * 2 ^ (2 + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad (2 + 1))
  have hcontra := lt_of_lt_of_le h12 hpow
  norm_num at hcontra

theorem weakABCCutoff_aff : weakABCCutoff 1 1 1 2 = 2 * 3 ^ 12 := by
  decide

theorem weakABCCutoff_neg : weakABCCutoff 1 1 1 2 ≠ 0 := by
  decide

theorem noBrownInInterval_aff : NoBrownInInterval 7 8 := by
  intro n m h7 h8 hsol
  have hn : n = 8 := by omega
  subst hn
  unfold IsBrownPair at hsol
  have h40321 : (8 : ℕ).factorial + 1 = 40321 := by decide
  rw [h40321] at hsol
  have hlo : 200 < m := by
    by_contra h
    have hle : m ^ 2 ≤ 200 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hhi : m < 201 := by
    by_contra h
    have hge : 201 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  omega

theorem noBrownInInterval_neg : ¬ NoBrownInInterval 3 5 :=
  fun h => h 4 5 (by decide) (by decide) brown_four

theorem twoRegimePassCost_aff : twoRegimePassCost 16 2 = 8 := by
  have hsq : Nat.sqrt 16 = 4 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  unfold twoRegimePassCost
  rw [hsq]
  decide

theorem twoRegimePassCost_neg : twoRegimePassCost 16 2 ≠ 16 := by
  rw [twoRegimePassCost_aff]
  decide

theorem twoRegimeTotalCost_aff :
    twoRegimeTotalCost 16 2 (fun i => 16 / 2 ^ i) = 32 := by
  have hsq : Nat.sqrt 16 = 4 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  unfold twoRegimeTotalCost twoRegimePassCost
  rw [hsq]
  decide

theorem twoRegimeTotalCost_neg :
    twoRegimeTotalCost 16 2 (fun i => 16 / 2 ^ i) ≠ 0 := by
  rw [twoRegimeTotalCost_aff]
  decide

theorem polyFwdDiffStep_aff : polyFwdDiffStep 1 Polynomial.X = 1 := by
  simp only [polyFwdDiffStep, Polynomial.X_comp, map_one]
  ring

theorem polyFwdDiffStep_neg : polyFwdDiffStep 1 Polynomial.X ≠ 0 := by
  rw [polyFwdDiffStep_aff]
  exact one_ne_zero

theorem polyFwdDiff_aff : polyFwdDiff 1 1 Polynomial.X = 1 := by
  simpa [polyFwdDiff] using polyFwdDiffStep_aff

theorem polyFwdDiff_neg : polyFwdDiff 1 1 Polynomial.X ≠ 0 := by
  rw [polyFwdDiff_aff]
  exact one_ne_zero

theorem sharedCheckpointMulPassCost_aff :
    sharedCheckpointMulPassCost 16 2 4 = 21 := by
  decide

theorem sharedCheckpointMulPassCost_neg :
    sharedCheckpointMulPassCost 16 2 4 ≠ 0 := by
  decide

theorem mulStride_aff : mulStride 4 = 4 := by
  decide

theorem mulStride_neg : mulStride 4 ≠ 2 := by
  decide

theorem sharedCheckpointRingPassCost_aff :
    sharedCheckpointRingPassCost 16 1 8 = 16 := by
  decide

theorem sharedCheckpointRingPassCost_neg :
    sharedCheckpointRingPassCost 16 1 8 ≠ 0 := by
  decide

theorem ringStride_aff : ringStride 16 0 = 1 := by
  rw [ringStride, ite_eq_left (by omega)]

theorem ringStride_neg : ringStride 16 0 ≠ 2 := by
  rw [ringStride_aff]
  decide

/-! ## 2. Exact Kernel-Bound Non-Vacuity Witnesses (48 Unconditional Binder-Bearing Theorems) -/

theorem nat_one_binder_nonvacuous :
    ∃ (_r : ℕ), True :=
  ⟨1, trivial⟩

theorem nat_two_binders_nonvacuous :
    ∃ (_r _d : ℕ), True :=
  ⟨1, 2, trivial⟩

theorem nat_three_binders_nonvacuous :
    ∃ (_B _q _r : ℕ), True :=
  ⟨2, 1, 1, trivial⟩

theorem int_two_binders_nonvacuous :
    ∃ (_x _y : ℤ), True :=
  ⟨0, 1, trivial⟩

theorem nat_ge_one_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨4, by decide, trivial⟩

theorem nat_ge_four_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

theorem nat_ge_160505_nonvacuous :
    ∃ (n : ℕ) (_ : 160505 ≤ n), True :=
  ⟨160505, le_rfl, trivial⟩

theorem laurentTrunc_unique_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (P : Polynomial ℚ)
      (_ : P.Monic) (_ : P.natDegree = r)
      (_ : (P ^ 2 - brocardPolyQ (2 * r)).natDegree ≤ r - 1), True :=
  ⟨1, le_rfl, laurentTrunc 1, laurentTrunc_monic 1, laurentTrunc_natDegree 1,
    laurentTrunc_sq_sub_natDegree_le le_rfl, trivial⟩

theorem laurentDenom_le_of_polyClearedBy_nonvacuous :
    ∃ (r d : ℕ) (_ : 0 < d) (_ : PolyClearedBy d (laurentTrunc r)), True :=
  ⟨1, laurentDenom 1, laurentDenom_pos 1, laurentDenom_clears 1, trivial⟩

theorem theorem_1_3_delta_ne_zero_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≠ 2), True :=
  ⟨1, le_rfl, by decide, trivial⟩

theorem abs_sq_sub_sq_ge_nonvacuous :
    ∃ (X Y : ℤ) (_ : 1 ≤ X) (_ : 0 ≤ Y) (_ : X ≠ Y), True :=
  ⟨2, 1, by decide, by decide, by decide, trivial⟩

private lemma polyPosShift_lin {c0 c1 : ℤ} (h0 : 0 < c0) (h1 : 0 ≤ c1) :
    PolyPosShift (Polynomial.C c1 * Polynomial.X + Polynomial.C c0) 0 := by
  have hcomp :
      (Polynomial.C c1 * Polynomial.X + Polynomial.C c0).comp (Polynomial.X + Polynomial.C 0) =
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
    simp
  refine ⟨?_, ?_⟩
  · rw [hcomp]; simpa using h0
  · intro i
    rw [hcomp, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases i with _ | _ | _
    · simp [le_of_lt h0]
    · simp [h1]
    · simp

theorem theorem_1_3_horner_taylor_runge_exclusion_nonvacuous :
    ∃ (k : ℕ) (_ : Even k) (D X0 σ : ℤ) (_ : 1 ≤ D) (_ : σ = 1 ∨ σ = -1)
      (A_int Δ : Polynomial ℤ)
      (_ : A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ)
      (_ : PolyPosShift A_int X0)
      (_ : PolyPosShift (Polynomial.C σ * Δ) X0)
      (_ : PolyPosShift (Polynomial.C 2 * A_int - 1 - Polynomial.C σ * Δ) X0)
      (x y : ℤ) (_ : (brocardPoly k).eval x = y ^ 2), True := by
  let A2 : Polynomial ℤ := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  let Δ2 : Polynomial ℤ := Polynomial.C (-3)
  have hF2 : brocardPoly 2 = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 3 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [brocardPoly, brocardProd, hIcc, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat,
      map_one, map_ofNat]
    ring
  have hrel : A2 ^ 2 - Polynomial.C ((2 : ℤ) ^ 2) * brocardPoly 2 = Δ2 := by
    rw [hF2]; simp only [A2, Δ2, map_pow, map_ofNat, map_neg]; ring
  have hA : PolyPosShift A2 0 := polyPosShift_lin (by decide) (by decide)
  have hΔ : PolyPosShift (Polynomial.C (-1 : ℤ) * Δ2) 0 := by
    have heq : Polynomial.C (-1 : ℤ) * Δ2 = Polynomial.C 0 * Polynomial.X + Polynomial.C 3 := by
      simp only [Δ2, map_neg, map_one, map_zero, map_ofNat]; ring
    rw [heq]
    exact polyPosShift_lin (by decide) (by decide)
  have hB : PolyPosShift (Polynomial.C 2 * A2 - 1 - Polynomial.C (-1 : ℤ) * Δ2) 0 := by
    have heq : Polynomial.C 2 * A2 - 1 - Polynomial.C (-1 : ℤ) * Δ2 =
        Polynomial.C 4 * Polynomial.X + Polynomial.C 2 := by
      simp only [A2, Δ2, map_neg, map_one, map_ofNat]; ring
    rw [heq]
    exact polyPosShift_lin (by decide) (by decide)
  have hsol : (brocardPoly 2).eval (-1) = (1 : ℤ) ^ 2 := by
    rw [brocardPoly_eval_trivial (by omega) (by omega)]
    norm_num
  exact ⟨2, ⟨1, rfl⟩, 2, 0, -1, by decide, Or.inr rfl, A2, Δ2, hrel, hA, hΔ, hB, -1, 1, hsol,
    trivial⟩

theorem theorem_1_3_horner_taylor_runge_exclusion_both_nonvacuous :
    ∃ (k : ℕ) (_ : Even k) (D X0 σ : ℤ) (_ : 1 ≤ D) (_ : σ = 1 ∨ σ = -1)
      (A_int Δ : Polynomial ℤ)
      (_ : A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ)
      (_ : PolyPosShift A_int X0)
      (_ : PolyPosShift (Polynomial.C σ * Δ) X0)
      (_ : PolyPosShift (Polynomial.C 2 * A_int - 1 - Δ) X0)
      (_ : PolyPosShift (Polynomial.C 2 * A_int - 1 + Δ) X0)
      (x y : ℤ) (_ : (brocardPoly k).eval x = y ^ 2), True := by
  let A2 : Polynomial ℤ := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  let Δ2 : Polynomial ℤ := Polynomial.C (-3)
  have hF2 : brocardPoly 2 = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 3 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [brocardPoly, brocardProd, hIcc, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat,
      map_one, map_ofNat]
    ring
  have hrel : A2 ^ 2 - Polynomial.C ((2 : ℤ) ^ 2) * brocardPoly 2 = Δ2 := by
    rw [hF2]; simp only [A2, Δ2, map_pow, map_ofNat, map_neg]; ring
  have hA : PolyPosShift A2 0 := polyPosShift_lin (by decide) (by decide)
  have hΔ : PolyPosShift (Polynomial.C (-1 : ℤ) * Δ2) 0 := by
    have heq : Polynomial.C (-1 : ℤ) * Δ2 = Polynomial.C 0 * Polynomial.X + Polynomial.C 3 := by
      simp only [Δ2, map_neg, map_one, map_zero, map_ofNat]; ring
    rw [heq]
    exact polyPosShift_lin (by decide) (by decide)
  have hPm : PolyPosShift (Polynomial.C 2 * A2 - 1 - Δ2) 0 := by
    have heq : Polynomial.C 2 * A2 - 1 - Δ2 =
        Polynomial.C 4 * Polynomial.X + Polynomial.C 8 := by
      simp only [A2, Δ2, map_neg, map_ofNat]; ring
    rw [heq]
    exact polyPosShift_lin (by decide) (by decide)
  have hPp : PolyPosShift (Polynomial.C 2 * A2 - 1 + Δ2) 0 := by
    have heq : Polynomial.C 2 * A2 - 1 + Δ2 =
        Polynomial.C 4 * Polynomial.X + Polynomial.C 2 := by
      simp only [A2, Δ2, map_neg, map_ofNat]; ring
    rw [heq]
    exact polyPosShift_lin (by decide) (by decide)
  have hsol : (brocardPoly 2).eval (-1) = (1 : ℤ) ^ 2 := by
    rw [brocardPoly_eval_trivial (by omega) (by omega)]
    norm_num
  exact ⟨2, ⟨1, rfl⟩, 2, 0, -1, by decide, Or.inr rfl, A2, Δ2, hrel, hA, hΔ, hPm, hPp, -1, 1, hsol,
    trivial⟩

theorem theorem_2_1_nonvacuous :
    ∃ (A : ℤ) (_ : A ≠ 0) (_ : ¬ IsSquare A), True :=
  ⟨-1, by decide, fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r], trivial⟩

theorem theorem_2_2_two_adic_absorption_nonvacuous :
    ∃ (n u m : ℕ) (_ : 1 ≤ u) (_ : n.factorial + u ^ 2 = m ^ 2)
      (_ : 2 * padicValNat 2 u + 3 ≤ n - binDigitSum n), True := by
  have hval : 2 * padicValNat 2 1 + 3 ≤ 4 - binDigitSum 4 := by
    have h1 : padicValNat 2 1 = 0 := padicValNat_one_right 2
    have h2 : binDigitSum 4 = 1 := by decide
    omega
  exact ⟨4, 1, 5, le_rfl, by decide, hval, trivial⟩

theorem theorem_3_2_sieve_prime_gt_nonvacuous :
    ∃ (n p e : ℕ) (_ : 4 ≤ n) (_ : p.Prime)
      (_ : ∀ m : ℕ, ¬ (m ^ 2 ≡ n.factorial + 1 [MOD p ^ e])), True := by
  refine ⟨6, 11, 1, by decide, by norm_num, ?_, trivial⟩
  intro m hm
  have hlt : m % 11 < 11 := Nat.mod_lt m (by decide)
  have hmod : (m % 11) ^ 2 % 11 = ((6 : ℕ).factorial + 1) % 11 := by
    have h1 : (m % 11) ^ 2 ≡ m ^ 2 [MOD 11] := (Nat.mod_modEq m 11).pow 2
    have h2 : m ^ 2 ≡ (6 : ℕ).factorial + 1 [MOD 11] := by simpa using hm
    exact h1.trans h2
  have hchk : ∀ r : ℕ, r < 11 → r ^ 2 % 11 ≠ ((6 : ℕ).factorial + 1) % 11 := by decide
  exact hchk (m % 11) hlt hmod

theorem theorem_3_2_two_regime_lower_bound_nonvacuous :
    ∃ (N K : ℕ) (_ : 1 ≤ N) (_ : Nat.log 2 N / 2 ≤ K) (S : ℕ → ℕ)
      (_ : ∀ i < Nat.log 2 N / 2, N / 2 ^ i ≤ S i), True := by
  have hlog16 : Nat.log 2 16 = 4 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.log_pow (by decide)]
  exact ⟨16, 4, by decide, by rw [hlog16]; decide, fun i => 16 / 2 ^ i, fun _ _ => le_rfl, trivial⟩

theorem theorem_3_2_two_regime_tail_upper_bound_nonvacuous :
    ∃ (N K : ℕ) (S : ℕ → ℕ) (_ : ∀ i < K, S i ≤ N / 2 ^ i), True :=
  ⟨16, 4, fun i => 16 / 2 ^ i, fun _ _ => le_rfl, trivial⟩

theorem theorem_3_2_shared_checkpoint_ops_nonvacuous :
    ∃ (N K : ℕ) (_ : 1 ≤ N) (_ : K ≤ Nat.log 2 N + 1) (S : ℕ → ℕ)
      (_ : ∀ i < K, S i ≤ N / 2 ^ i), True := by
  have hlog16 : Nat.log 2 16 = 4 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.log_pow (by decide)]
  exact ⟨16, 5, by decide, by rw [hlog16], fun i => 16 / 2 ^ i, fun _ _ => le_rfl, trivial⟩

theorem no_brown_solutions_8_to_161000_nonvacuous :
    ∃ (n m : ℕ) (_ : 7 < n) (_ : n ≤ 161000), True :=
  ⟨8, 0, by decide, by decide, trivial⟩

/-! ## 3. Exact Open-Problem Conditional Receipts (`L ↔ ¬ D`) -/

theorem theorem_2_2_effective_weak_abc_cutoff_conditional :
    (∃ (u K_num K_den p_eps q_eps : ℕ)
      (_ : 1 ≤ u) (_ : 1 ≤ K_num) (_ : 1 ≤ K_den)
      (_ : 1 ≤ p_eps) (_ : p_eps < q_eps)
      (_ : WeakABC K_num K_den p_eps q_eps)
      (n m : ℕ) (_ : n.factorial + u ^ 2 = m ^ 2), True) ↔
      ¬ WeakABCConjectureFails := by
  constructor
  · rintro ⟨_, K_num, K_den, p_eps, q_eps, _, hKn, hKd, hp1, hpq, hABC, _, _, _, _⟩ hFails
    exact hFails K_num K_den p_eps q_eps hKn hKd hp1 hpq hABC
  · intro hnot
    by_contra hnone
    apply hnot
    intro K_num K_den p_eps q_eps hKn hKd hp1 hpq hABC
    exact hnone ⟨1, K_num, K_den, p_eps, q_eps, le_rfl, hKn, hKd, hp1, hpq, hABC,
      4, 5, by decide, trivial⟩

theorem theorem_2_3_reyssat_barrier_of_ge_conditional :
    (∃ (n m : ℕ) (_ : 160505 ≤ n) (_ : IsBrownPair n m), True) ↔
      ¬ BrocardNoSolutionGe160505 := by
  constructor
  · rintro ⟨n, m, hn, hsol, _⟩ hconj
    exact hconj n m hn hsol
  · intro hnot
    by_contra hnone
    apply hnot
    intro n m hn hsol
    exact hnone ⟨n, m, hn, hsol, trivial⟩

theorem theorem_2_3_of_noBrownInInterval_conditional :
    (∃ (N : ℕ) (_ : 160504 ≤ N) (_ : NoBrownInInterval 7 N)
      (n m : ℕ) (_ : 7 < n) (_ : IsBrownPair n m), True) ↔
      ¬ BrocardConjectureGivenSieve := by
  constructor
  · rintro ⟨N, hN, hsieve, n, m, hn7, hsol, _⟩ hconj
    have hs160504 : NoBrownInInterval 7 160504 :=
      fun a b ha7 ha => hsieve a b ha7 (le_trans ha hN)
    exact hconj hs160504 n m hn7 hsol
  · intro hnot
    by_contra hnone
    apply hnot
    intro hs160504 n m hn7 hsol
    exact hnone ⟨160504, le_rfl, hs160504, n, m, hn7, hsol, trivial⟩

theorem theorem_2_3_reyssat_barrier_unconditional_conditional :
    (∃ (n m : ℕ) (_ : 7 < n) (_ : IsBrownPair n m), True) ↔
      ¬ BrocardNoSolutionGe160505 := by
  constructor
  · rintro ⟨n, m, hn7, hsol, _⟩ hconj
    by_cases hle : n ≤ 161000
    · exact no_brown_solutions_8_to_161000 n m hn7 hle hsol
    · exact hconj n m (by omega) hsol
  · intro hnot
    by_contra hnone
    apply hnot
    intro n m hn hsol
    exact hnone ⟨n, m, by omega, hsol, trivial⟩

end BrocardFactorial.Sanity
