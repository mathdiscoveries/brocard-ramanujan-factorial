/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.RungeAndShifts
public import BrocardFactorial.Box10
public import BrocardFactorial.Box14Masks
public import BrocardFactorial.Box14Shard0
public import BrocardFactorial.Box14Shard1
public import BrocardFactorial.Box14Shard2
public import BrocardFactorial.Box14Shard3
public import BrocardFactorial.Box16
public import BrocardFactorial.Box20
public import BrocardFactorial.Box24

import Mathlib.Tactic

/-!
# Complete Pure-Kernel `ℤ²` Classifications for `k ∈ {10, 14, 16, 20, 24}` (`BrocardFactorial.LargeBoxes`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Combines the general Horner–Taylor Runge exclusion theorem (`theorem_1_3_horner_taylor_runge_exclusion`)
with pure-`Nat` polynomial shift certificates and the zero-Mathlib bitwise periodic QR-sieve finite-box
discharges (`Box10`, `Box14Shard0`–`Box14Shard3`, `Box16`, `Box20`, `Box24`) to prove complete
unconditional `ℤ²` classifications for all five remaining even curves of Theorem 1.3:
`k = 10` (`X0 = 20,276`), `k = 14` (`X0 = 20,606,983`), `k = 16` (`X0 = 1,014`),
`k = 20` (`X0 = 56,145`), and `k = 24` (`X0 = 464,066`).
-/

@[expose] public section

open Finset Polynomial

namespace BrocardFactorial

/-! ### 1. Combined `k = 14` Finite-Box Discharge Across Four Parallel Shards -/

/-- Pure-kernel finite-box exclusion for `k = 14` across all `n < 20,606,983`. -/
theorem box14_no_sq (n : Nat) (hn : n < 20606983) (y : Nat) :
    brocardNat 14 n ≠ y * y := by
  by_cases h0 : n < 5242880
  · exact box14_shard0 n h0 y
  by_cases h1 : n < 10485760
  · exact box14_shard1 n (by omega) h1 y
  by_cases h2 : n < 15728640
  · exact box14_shard2 n (by omega) h2 y
  exact box14_shard3 n (by omega) hn y

/-! ### 2. Pure-`Nat` Polynomial Bridge into `Polynomial ℤ` and Unified Runge-Box Soundness -/

private lemma risingNat_eq_prod (x : ℕ) :
    ∀ k : ℕ, risingNat x k = ∏ j ∈ Finset.Icc 1 k, (x + j)
  | 0 => by simp [risingNat]
  | k + 1 => by
    rw [risingNat, risingNat_eq_prod x k]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp)]
    ring

private lemma brocardPoly_eval_nat (k x : ℕ) :
    (brocardPoly k).eval (x : ℤ) = (brocardNat k x : ℤ) := by
  rw [brocardPoly_eval, brocardNat, risingNat_eq_prod]
  push_cast
  rfl

private noncomputable def polyOfNatList : List ℕ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℤ) + Polynomial.X * polyOfNatList cs

private lemma polyOfNatList_add :
    ∀ xs ys : List ℕ, polyOfNatList (natPolyAdd xs ys) = polyOfNatList xs + polyOfNatList ys
  | [], ys => by simp [natPolyAdd, polyOfNatList]
  | x :: xs, [] => by simp [natPolyAdd, polyOfNatList]
  | x :: xs, y :: ys => by
    simp only [natPolyAdd, polyOfNatList, polyOfNatList_add xs ys, Nat.cast_add, map_add]
    ring

private lemma polyOfNatList_scale (a : ℕ) :
    ∀ xs : List ℕ, polyOfNatList (natPolyScale a xs) = Polynomial.C (a : ℤ) * polyOfNatList xs
  | [] => by simp [natPolyScale, polyOfNatList]
  | x :: xs => by
    simp only [natPolyScale, polyOfNatList, polyOfNatList_scale a xs, Nat.cast_mul, map_mul]
    ring

private lemma polyOfNatList_mul :
    ∀ xs ys : List ℕ, polyOfNatList (natPolyMul xs ys) = polyOfNatList xs * polyOfNatList ys
  | [], ys => by simp [natPolyMul, polyOfNatList]
  | x :: xs, ys => by
    simp only [natPolyMul, polyOfNatList_add, polyOfNatList_scale, polyOfNatList,
      polyOfNatList_mul xs ys, Nat.cast_zero, map_zero, zero_add]
    ring

private lemma polyOfNatList_brocardProd :
    ∀ k : ℕ, polyOfNatList (natBrocardProd k) = brocardProd k
  | 0 => by simp [natBrocardProd, polyOfNatList, brocardProd]
  | k + 1 => by
    rw [natBrocardProd, polyOfNatList_mul, polyOfNatList_brocardProd k]
    have hlin : polyOfNatList [k + 1, 1] = Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ) := by
      simp only [polyOfNatList, Nat.cast_one, map_one, mul_zero, add_zero, mul_one]
      ring
    rw [hlin, brocardProd, brocardProd]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp)]
    ring

private lemma polyOfNatList_brocardPoly (k : ℕ) :
    polyOfNatList (natBrocardPoly k) = brocardPoly k := by
  rw [natBrocardPoly, polyOfNatList_add, polyOfNatList_brocardProd, brocardPoly]
  simp [polyOfNatList]

private lemma polyOfNatList_shift (x0 : ℕ) :
    ∀ xs : List ℕ,
      polyOfNatList (natPolyShift x0 xs) =
        (polyOfNatList xs).comp (Polynomial.X + Polynomial.C (x0 : ℤ))
  | [] => by simp [natPolyShift, polyOfNatList]
  | c :: cs => by
    rw [natPolyShift, polyOfNatList_add, polyOfNatList_mul, polyOfNatList_shift x0 cs]
    have hc : polyOfNatList [c] = Polynomial.C (c : ℤ) := by
      simp [polyOfNatList]
    have hlin : polyOfNatList [x0, 1] = Polynomial.X + Polynomial.C (x0 : ℤ) := by
      simp only [polyOfNatList, Nat.cast_one, map_one, mul_zero, add_zero, mul_one]
      ring
    rw [hc, hlin]
    simp only [polyOfNatList, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]

private lemma polyOfNatList_eq_zero_of_allZero :
    ∀ xs : List ℕ, natListAllZero xs = true → polyOfNatList xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [natListAllZero, Bool.and_eq_true, Nat.beq_eq] at h
    rw [polyOfNatList, h.1, polyOfNatList_eq_zero_of_allZero xs h.2]
    simp

private lemma polyOfNatList_eq_of_natPolyEq :
    ∀ xs ys : List ℕ, natPolyEq xs ys = true → polyOfNatList xs = polyOfNatList ys
  | [], ys, h =>
    (polyOfNatList_eq_zero_of_allZero ys h).symm
  | x :: xs, [], h => by
    simp only [natPolyEq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [polyOfNatList, polyOfNatList, h.1, polyOfNatList_eq_zero_of_allZero xs h.2]
    simp
  | x :: xs, y :: ys, h => by
    simp only [natPolyEq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [polyOfNatList, polyOfNatList, h.1, polyOfNatList_eq_of_natPolyEq xs ys h.2]

private lemma coeff_polyOfNatList :
    ∀ (cs : List ℕ) (i : ℕ), (polyOfNatList cs).coeff i = (cs.getD i 0 : ℤ)
  | [], i => by simp [polyOfNatList]
  | c :: cs, 0 => by simp [polyOfNatList]
  | c :: cs, i + 1 => by
    rw [polyOfNatList, Polynomial.coeff_add, Polynomial.coeff_X_mul, List.getD_cons_succ]
    simp [Polynomial.coeff_C, coeff_polyOfNatList cs i]

private lemma polyPosShift_of_shifted_natList {P : Polynomial ℤ} {X0 : ℕ} {cs : List ℕ}
    (hcomp : P.comp (Polynomial.X + Polynomial.C (X0 : ℤ)) = polyOfNatList cs)
    (h0 : 0 < cs.getD 0 0) : PolyPosShift P (X0 : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [hcomp, coeff_polyOfNatList]
    exact_mod_cast h0
  · intro i
    rw [hcomp, coeff_polyOfNatList]
    exact Nat.cast_nonneg _

private lemma sq_eq_one_iff_int_large (y : ℤ) : y ^ 2 = 1 ↔ y = 1 ∨ y = -1 := by
  constructor
  · intro h
    have : (y - 1) * (y + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> linarith
  · rintro (rfl | rfl) <;> norm_num

private lemma solutions_of_runge_and_box {k D X0 : ℕ} (hk : Even k) (hD : 1 ≤ D)
    {A Δ Bshift : List ℕ}
    (hrel_chk :
      natPolyEq (natPolyMul A A) (natPolyAdd (natPolyScale (D * D) (natBrocardPoly k)) Δ) = true)
    (hA0 : 0 < (natPolyShift X0 A).getD 0 0)
    (hΔ0 : 0 < (natPolyShift X0 Δ).getD 0 0)
    (hB0 : 0 < Bshift.getD 0 0)
    (hBrel_chk :
      natPolyEq (natPolyAdd (natPolyAdd Bshift (natPolyShift X0 Δ)) [1])
        (natPolyScale 2 (natPolyShift X0 A)) = true)
    (hbox : ∀ n : ℕ, n < X0 → ∀ y : ℕ, brocardNat k n ≠ y * y) :
    ∀ x y : ℤ, (brocardPoly k).eval x = y ^ 2 ↔
      (-(k : ℤ) ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  let A_int : Polynomial ℤ := polyOfNatList A
  let Δ_int : Polynomial ℤ := polyOfNatList Δ
  have hrel : A_int ^ 2 - Polynomial.C ((D : ℤ) ^ 2) * brocardPoly k = Δ_int := by
    have heq := polyOfNatList_eq_of_natPolyEq _ _ hrel_chk
    rw [polyOfNatList_mul, polyOfNatList_add, polyOfNatList_scale,
      polyOfNatList_brocardPoly] at heq
    have hDsq : Polynomial.C (((D * D : ℕ) : ℤ)) = Polynomial.C ((D : ℤ) ^ 2) := by
      congr 1; push_cast; ring
    rw [hDsq] at heq
    have hsq : A_int ^ 2 = A_int * A_int := sq A_int
    dsimp only [A_int, Δ_int] at hsq ⊢
    rw [hsq, heq]
    ring
  have hA : PolyPosShift A_int (X0 : ℤ) :=
    polyPosShift_of_shifted_natList (polyOfNatList_shift X0 A).symm hA0
  have hΔ : PolyPosShift (Polynomial.C 1 * Δ_int) (X0 : ℤ) := by
    have hcomp : (Polynomial.C 1 * Δ_int).comp (Polynomial.X + Polynomial.C (X0 : ℤ)) =
        polyOfNatList (natPolyShift X0 Δ) := by
      dsimp only [Δ_int]
      rw [map_one, one_mul, ← polyOfNatList_shift]
    exact polyPosShift_of_shifted_natList hcomp hΔ0
  have hB : PolyPosShift (Polynomial.C 2 * A_int - 1 - Polynomial.C 1 * Δ_int) (X0 : ℤ) := by
    have hBeq := polyOfNatList_eq_of_natPolyEq _ _ hBrel_chk
    rw [polyOfNatList_add, polyOfNatList_add, polyOfNatList_scale,
      polyOfNatList_shift, polyOfNatList_shift] at hBeq
    have h1 : polyOfNatList [1] = (1 : Polynomial ℤ) := by simp [polyOfNatList]
    have h2 : Polynomial.C ((2 : ℕ) : ℤ) = (Polynomial.C 2 : Polynomial ℤ) := by norm_num
    rw [h1, h2] at hBeq
    have hcomp :
        (Polynomial.C 2 * A_int - 1 - Polynomial.C 1 * Δ_int).comp
          (Polynomial.X + Polynomial.C (X0 : ℤ)) = polyOfNatList Bshift := by
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.one_comp,
        map_one, one_mul]
      dsimp only [A_int, Δ_int]
      have : polyOfNatList Bshift =
          Polynomial.C 2 * (polyOfNatList A).comp (Polynomial.X + Polynomial.C (X0 : ℤ)) - 1 -
            (polyOfNatList Δ).comp (Polynomial.X + Polynomial.C (X0 : ℤ)) := by
        rw [← hBeq]; ring
      exact this.symm
    exact polyPosShift_of_shifted_natList hcomp hB0
  have hnonneg : ∀ n : ℕ, n < X0 → ∀ y : ℤ, (brocardPoly k).eval (n : ℤ) ≠ y ^ 2 := by
    intro n hn y hy
    rw [brocardPoly_eval_nat] at hy
    have hynat : brocardNat k n = y.natAbs * y.natAbs := by
      have hsqz : (y.natAbs : ℤ) ^ 2 = (brocardNat k n : ℤ) := by
        rw [Int.natAbs_sq, hy]
      have hsqn : y.natAbs ^ 2 = brocardNat k n := by exact_mod_cast hsqz
      rw [← hsqn, sq]
    exact hbox n hn y.natAbs hynat
  intro x y
  have hDz : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  constructor
  · intro hsol
    have hbox_x := theorem_1_3_horner_taylor_runge_exclusion hk hDz (Or.inl rfl)
      hrel hA hΔ hB x y hsol
    by_cases htriv : -(k : ℤ) ≤ x ∧ x ≤ -1
    · refine ⟨htriv, (sq_eq_one_iff_int_large y).mp ?_⟩
      rw [← hsol, brocardPoly_eval_trivial htriv.1 htriv.2]
    · exfalso
      by_cases hge0 : 0 ≤ x
      · have hnat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hge0
        exact hnonneg x.toNat (by omega) y (by rw [hnat]; exact hsol)
      · have hsym_pos : 0 ≤ -(k : ℤ) - 1 - x := by omega
        have hsol_sym : (brocardPoly k).eval (-(k : ℤ) - 1 - x) = y ^ 2 :=
          (brocardPoly_eval_symm hk x).trans hsol
        have hnat : ((-(k : ℤ) - 1 - x).toNat : ℤ) = -(k : ℤ) - 1 - x :=
          Int.toNat_of_nonneg hsym_pos
        exact hnonneg (-(k : ℤ) - 1 - x).toNat (by omega) y (by rw [hnat]; exact hsol_sym)
  · rintro ⟨⟨hlo, hhi⟩, hy⟩
    rw [brocardPoly_eval_trivial hlo hhi, (sq_eq_one_iff_int_large y).mpr hy]

/-! ### 3. Complete `ℤ²` Classifications for `k ∈ {10, 14, 16, 20, 24}` -/

private def polyA10 : List ℕ :=
  [496705, 707894, 338800, 72160, 7040, 256]

private def polyDelta10 : List ℕ :=
  [8898754689, 6670427500, 1862866500, 228448000, 10384000]

private def polyBShift10 : List ℕ :=
  [21578478162618102720, 86634645027565535328, 17085912659637660, 1263644525760, 41536640, 512]

private theorem rel10_ok :
    natPolyEq (natPolyMul polyA10 polyA10)
      (natPolyAdd (natPolyScale (256 * 256) (natBrocardPoly 10)) polyDelta10) = true := rfl

private theorem bShift10_ok :
    natPolyEq (natPolyAdd (natPolyAdd polyBShift10 (natPolyShift 20276 polyDelta10)) [1])
      (natPolyScale 2 (natPolyShift 20276 polyA10)) = true := rfl

private theorem posA10_ok : 0 < (natPolyShift 20276 polyA10).getD 0 0 := by decide

private theorem posDelta10_ok : 0 < (natPolyShift 20276 polyDelta10).getD 0 0 := by decide

private theorem posB10_ok : 0 < polyBShift10.getD 0 0 := by decide

/-- Complete `ℤ²` classification for `k = 10` (`D(10) = 256, X0 = 20276`): zero non-trivial
integer solutions. -/
theorem theorem_1_3_solutions_k10 (x y : ℤ) :
    (brocardPoly 10).eval x = y ^ 2 ↔ (-10 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  simpa using solutions_of_runge_and_box (k := 10) (D := 256) (X0 := 20276)
    ⟨5, rfl⟩ (by decide) rel10_ok posA10_ok posDelta10_ok posB10_ok bShift10_ok
    box10_no_sq x y

private def polyA14 : List ℕ :=
  [613439925, 976901390, 565661880, 162900528, 25872000, 2302720, 107520, 2048]

private def polyDelta14 : List ℕ :=
  [10656286086486521, 9599532243354060, 3510662528655604, 667630188825600, 69732844155520, 3798280362240, 84406230272]

private def polyBShift14 : List ℕ :=
  [215634810541740398725921773148602291672409846908, 313651565980750707506002552912906226553489720120, 91323824123526288708708091810340884046428, 11079228256177214663512800652313696, 716858876315784199912638080, 26090376998953503488, 506437401344, 4096]

private theorem rel14_ok :
    natPolyEq (natPolyMul polyA14 polyA14)
      (natPolyAdd (natPolyScale (2048 * 2048) (natBrocardPoly 14)) polyDelta14) = true := rfl

private theorem bShift14_ok :
    natPolyEq (natPolyAdd (natPolyAdd polyBShift14 (natPolyShift 20606983 polyDelta14)) [1])
      (natPolyScale 2 (natPolyShift 20606983 polyA14)) = true := rfl

private theorem posA14_ok : 0 < (natPolyShift 20606983 polyA14).getD 0 0 := by decide

private theorem posDelta14_ok : 0 < (natPolyShift 20606983 polyDelta14).getD 0 0 := by decide

private theorem posB14_ok : 0 < polyBShift14.getD 0 0 := by decide

/-- Complete `ℤ²` classification for `k = 14` (`D(14) = 2048, X0 = 20606983`): zero non-trivial
integer solutions. -/
theorem theorem_1_3_solutions_k14 (x y : ℤ) :
    (brocardPoly 14).eval x = y ^ 2 ↔ (-14 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  simpa using solutions_of_runge_and_box (k := 14) (D := 2048) (X0 := 20606983)
    ⟨7, rfl⟩ (by decide) rel14_ok posA14_ok posDelta14_ok posB14_ok bShift14_ok
    box14_no_sq x y

private def polyA16 : List ℕ :=
  [4625088, 7689712, 4756124, 1508580, 275281, 30056, 1938, 68, 1]

private def polyDelta16 : List ℕ :=
  [468649119743, 396906995712, 134409883648, 23329226752, 2195427328, 106536960, 2088960]

private def polyBShift16 : List ℕ :=
  [2226230405685496219776, 4687073083401161828000, 29744757042279795000, 80513323026131960, 120268756036594, 106914563200, 56459220, 16360, 2]

private theorem rel16_ok :
    natPolyEq (natPolyMul polyA16 polyA16)
      (natPolyAdd (natPolyScale (1 * 1) (natBrocardPoly 16)) polyDelta16) = true := rfl

private theorem bShift16_ok :
    natPolyEq (natPolyAdd (natPolyAdd polyBShift16 (natPolyShift 1014 polyDelta16)) [1])
      (natPolyScale 2 (natPolyShift 1014 polyA16)) = true := rfl

private theorem posA16_ok : 0 < (natPolyShift 1014 polyA16).getD 0 0 := by decide

private theorem posDelta16_ok : 0 < (natPolyShift 1014 polyDelta16).getD 0 0 := by decide

private theorem posB16_ok : 0 < polyBShift16.getD 0 0 := by decide

/-- Complete `ℤ²` classification for `k = 16` (`D(16) = 1, X0 = 1014`): zero non-trivial
integer solutions. -/
theorem theorem_1_3_solutions_k16 (x y : ℤ) :
    (brocardPoly 16).eval x = y ^ 2 ↔ (-16 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  simpa using solutions_of_runge_and_box (k := 16) (D := 1) (X0 := 1014)
    ⟨8, rfl⟩ (by decide) rel16_ok posA16_ok posDelta16_ok posB16_ok bShift16_ok
    box16_no_sq x y

private def polyA20 : List ℕ :=
  [12600410375, 22346899575, 15287793983, 5584725300, 1235553440, 175544460, 16385684, 999600, 38360, 840, 8]

private def polyDelta20 : List ℕ :=
  [3064613095102680561, 2971536155083781250, 1208252210641671875, 269655256407206250, 36239851977065625, 3012284016000000, 151648415450000, 4238138100000, 50454025000]

private def polyBShift20 : List ℕ :=
  [100520936089627025521913049150363557848217088, 177711548565316275185570342465112502343825040, 26898105619657773327323247532392352451591, 1803240678111466085439455749652102250, 70243505962374476708304672091255, 1751217318678990458257867080, 28957556278500383433368, 317333210078606400, 2220022902120, 8984880, 16]

private theorem rel20_ok :
    natPolyEq (natPolyMul polyA20 polyA20)
      (natPolyAdd (natPolyScale (8 * 8) (natBrocardPoly 20)) polyDelta20) = true := rfl

private theorem bShift20_ok :
    natPolyEq (natPolyAdd (natPolyAdd polyBShift20 (natPolyShift 56145 polyDelta20)) [1])
      (natPolyScale 2 (natPolyShift 56145 polyA20)) = true := rfl

private theorem posA20_ok : 0 < (natPolyShift 56145 polyA20).getD 0 0 := by decide

private theorem posDelta20_ok : 0 < (natPolyShift 56145 polyDelta20).getD 0 0 := by decide

private theorem posB20_ok : 0 < polyBShift20.getD 0 0 := by decide

/-- Complete `ℤ²` classification for `k = 20` (`D(20) = 8, X0 = 56145`): zero non-trivial
integer solutions. -/
theorem theorem_1_3_solutions_k20 (x y : ℤ) :
    (brocardPoly 20).eval x = y ^ 2 ↔ (-20 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  simpa using solutions_of_runge_and_box (k := 20) (D := 8) (X0 := 56145)
    ⟨10, rfl⟩ (by decide) rel20_ok posA20_ok posDelta20_ok posB20_ok bShift20_ok
    box20_no_sq x y

private def polyA24 : List ℕ :=
  [794607628320, 1481539410000, 1092316001400, 441322479000, 111319262080, 18729311250, 2176227275, 177212250, 10092435, 393750, 10025, 150, 1]

private def polyDelta24 : List ℕ :=
  [10952881251095826662399, 11697817286705616000000, 5388904601929980000000, 1413416081753240428800, 234450456761819808576, 25774511381418240000, 1906948613107843200, 93980104332192000, 2958883183321920, 53842190400000, 430737523200]

private def polyBShift24 : List ℕ :=
  [85662100604340202700732802355491205934460641411237526553795776, 860135473354859848872367896728175663633471031730138597842547040, 19460956274417389489183400350646331637662586078862144063856, 199688593340163302815559500082269816664627382986350416, 1226327825896645866382512809273010964666863872624, 5006843116000802736323657293626680249919804, 14265170098198194362920436660357943118, 28930540372848604070907642326484, 41745370797493844065855590, 41978183866715560740, 27997951225642, 11137884, 2]

private theorem rel24_ok :
    natPolyEq (natPolyMul polyA24 polyA24)
      (natPolyAdd (natPolyScale (1 * 1) (natBrocardPoly 24)) polyDelta24) = true := rfl

private theorem bShift24_ok :
    natPolyEq (natPolyAdd (natPolyAdd polyBShift24 (natPolyShift 464066 polyDelta24)) [1])
      (natPolyScale 2 (natPolyShift 464066 polyA24)) = true := rfl

private theorem posA24_ok : 0 < (natPolyShift 464066 polyA24).getD 0 0 := by decide

private theorem posDelta24_ok : 0 < (natPolyShift 464066 polyDelta24).getD 0 0 := by decide

private theorem posB24_ok : 0 < polyBShift24.getD 0 0 := by decide

/-- Complete `ℤ²` classification for `k = 24` (`D(24) = 1, X0 = 464066`): zero non-trivial
integer solutions. -/
theorem theorem_1_3_solutions_k24 (x y : ℤ) :
    (brocardPoly 24).eval x = y ^ 2 ↔ (-24 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1) := by
  simpa using solutions_of_runge_and_box (k := 24) (D := 1) (X0 := 464066)
    ⟨12, rfl⟩ (by decide) rel24_ok posA24_ok posDelta24_ok posB24_ok bShift24_ok
    box24_no_sq x y

end BrocardFactorial
