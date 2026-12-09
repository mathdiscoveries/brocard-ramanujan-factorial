/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.PrimorialAndLocal
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

import Mathlib.Tactic

/-!
# Theorem 3.2: Sieve Complexity Regimes (`BrocardFactorial.SieveComplexity`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Formalizes all three parts of Theorem 3.2 (sieve-wall analysis for Brocard's problem
`n! + 1 = m^2` over `n ∈ [1, N]`):

1. **Part (1) — Zero Small-Prime Filtering (`theorem_3_2_sieve_prime_gt`):**
   Every prime power `p^e` rejecting `n! + 1 = m^2` via quadratic-residue sieving
   for `n ≥ 4` must satisfy `p > n`.
2. **Part (2) — Unshared Two-Regime `Ω(N log N)` Model Wall & Sparse Tail Collapse
   (`theorem_3_2_two_regime_lower_bound`, `theorem_3_2_two_regime_tail_upper_bound`):**
   In the defined unshared two-regime cost model (`twoRegimePassCost N s = min N (s * ⌊√N⌋)`),
   for `N ≥ 1`, `K ≥ ⌊⌊log₂ N⌋ / 2⌋`, and `S(i) ≥ ⌊N / 2^i⌋` on `i < ⌊⌊log₂ N⌋ / 2⌋`,
   `twoRegimeTotalCost N K S ≥ (⌊log₂ N⌋ / 2) * N`, while for any `S(i) ≤ ⌊N / 2^i⌋` on `i < K`
   the sparse tail `⌊log₂ N⌋ / 2 + 1 ≤ i < K` sums to `≤ 2 * N`.
3. **Part (3) — Variable-Stride Shared-Block Algebra & Defined Cost-Model Bounds
   (`theorem_3_2_block_checkpoint_factorization`, `theorem_3_2_checkpoint_step`,
   `theorem_3_2_forward_diff_const`, `theorem_3_2_shared_checkpoint_mul_ops`,
   `theorem_3_2_shared_checkpoint_ring_ops`):**
   Proves the exact block-step factorial factorization `((q + 1)B)! = (qB)! P_B(qB)`,
   the exact order-`B` forward-difference constancy `Δ_B^B P_B = B! B^B`, the `≤ 12 * N`
   cost-model sum bound on `sharedCheckpointMulPassCost` under `mulStride`, and the
   `≤ 3 * N * (⌊log₂(⌊log₂ N⌋ + 1)⌋ + 1) + 266 * N` cost-model sum bound on
   `sharedCheckpointRingPassCost` under `ringStride` (both for `N ≥ 1`, `K ≤ ⌊log₂ N⌋ + 1`, and `S(i) ≤ ⌊N / 2^i⌋`).
-/

@[expose] public section

open Finset Polynomial

namespace BrocardFactorial

/-! ### 1. Theorem 3.2(1): Zero Small-Prime Filtering -/

/-- **Theorem 3.2(1) (Zero Small-Prime Filtering):**
If a prime power `p^e` rejects `n! + 1 = m^2` via quadratic-residue filtering for some
`n ≥ 4`, then necessarily `n < p`. -/
theorem theorem_3_2_sieve_prime_gt {n p e : ℕ} (hn : 4 ≤ n) (hp : p.Prime)
    (hreject : ∀ m : ℕ, ¬ (m ^ 2 ≡ n.factorial + 1 [MOD p ^ e])) : n < p := by
  by_contra hle
  have hpn : p ≤ n := by omega
  obtain ⟨m, hm⟩ := (theorem_3_1_universal_local_solubility hn).2.1 p hp hpn e
  exact hreject m hm

/-! ### 2. Elementary `Nat` Geometric-Sum and `log`/`sqrt` Helpers -/

private lemma div_mul_le_div_of_mul_le {N a b c : ℕ} (hb : 0 < b) (h : a * b ≤ c) :
    (N / c) * a ≤ N / b := by
  refine (Nat.le_div_iff_mul_le hb).mpr ?_
  calc (N / c) * a * b = (N / c) * (a * b) := by ring
    _ ≤ (N / c) * c := Nat.mul_le_mul_left _ h
    _ = c * (N / c) := mul_comm _ _
    _ ≤ N := Nat.mul_div_le N c

private lemma sum_div_two_pow_le (N T : ℕ) :
    (∑ j ∈ Finset.range T, N / 2 ^ j) ≤ 2 * N := by
  induction T generalizing N with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hshift : ∑ k ∈ Finset.range T, N / 2 ^ (k + 1) =
        ∑ k ∈ Finset.range T, (N / 2) / 2 ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hshift]
    have hih := ih (N / 2)
    omega

private lemma sum_div_two_pow_half_two_mul (N m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), N / 2 ^ (i / 2)) =
      2 * ∑ j ∈ Finset.range m, N / 2 ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
    ring

private lemma sum_div_two_pow_half_le (N K : ℕ) :
    (∑ i ∈ Finset.range K, N / 2 ^ (i / 2)) ≤ 4 * N := by
  have hsub : Finset.range K ⊆ Finset.range (2 * K) := Finset.range_mono (by omega)
  calc ∑ i ∈ Finset.range K, N / 2 ^ (i / 2)
      ≤ ∑ i ∈ Finset.range (2 * K), N / 2 ^ (i / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = 2 * ∑ j ∈ Finset.range K, N / 2 ^ j := sum_div_two_pow_half_two_mul N K
    _ ≤ 2 * (2 * N) := Nat.mul_le_mul_left 2 (sum_div_two_pow_le N K)
    _ = 4 * N := by ring

private lemma sum_div_two_pow_third_three_mul (N m : ℕ) :
    (∑ i ∈ Finset.range (3 * m), N / 2 ^ (i / 3)) =
      3 * ∑ j ∈ Finset.range m, N / 2 ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have h1 : (3 * m) / 3 = m := by omega
    have h2 : (3 * m + 1) / 3 = m := by omega
    have h3 : (3 * m + 1 + 1) / 3 = m := by omega
    rw [h1, h2, h3]
    ring

private lemma sum_div_two_pow_third_le (N K : ℕ) :
    (∑ i ∈ Finset.range K, N / 2 ^ (i / 3)) ≤ 6 * N := by
  have hsub : Finset.range K ⊆ Finset.range (3 * K) := Finset.range_mono (by omega)
  calc ∑ i ∈ Finset.range K, N / 2 ^ (i / 3)
      ≤ ∑ i ∈ Finset.range (3 * K), N / 2 ^ (i / 3) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = 3 * ∑ j ∈ Finset.range K, N / 2 ^ j := sum_div_two_pow_third_three_mul N K
    _ ≤ 3 * (2 * N) := Nat.mul_le_mul_left 3 (sum_div_two_pow_le N K)
    _ = 6 * N := by ring

private lemma sum_two_pow_range (K : ℕ) :
    (∑ i ∈ Finset.range K, 2 ^ i) + 1 = 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma log_two_sqrt (N : ℕ) :
    Nat.log 2 (Nat.sqrt N) = Nat.log 2 N / 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    have hsq_ne : Nat.sqrt N ≠ 0 := Nat.ne_of_gt (Nat.sqrt_pos.mpr hpos)
    set k := Nat.log 2 N / 2
    have hge : k ≤ Nat.log 2 (Nat.sqrt N) := by
      rw [Nat.le_log_iff_pow_le (by decide) hsq_ne, Nat.le_sqrt']
      calc (2 ^ k) ^ 2 = 2 ^ (k * 2) := by rw [← pow_mul]
        _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ N := Nat.pow_log_le_self 2 hN
    have hlt : Nat.log 2 (Nat.sqrt N) < k + 1 := by
      rw [Nat.log_lt_iff_lt_pow (by decide) hsq_ne, Nat.sqrt_lt']
      calc N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
        _ ≤ 2 ^ ((k + 1) * 2) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ (k + 1)) ^ 2 := by rw [pow_mul]
    omega

private lemma cube_succ_le_64_pow_half (m : ℕ) :
    (m + 1) ^ 3 ≤ 64 * 2 ^ (m / 2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 10
    · have hsmall : ∀ k : ℕ, k < 10 → (k + 1) ^ 3 ≤ 64 * 2 ^ (k / 2) := by decide
      exact hsmall m hm
    · have hih := ih (m - 2) (by omega)
      have hdiv : m / 2 = (m - 2) / 2 + 1 := by omega
      have hsub : (m - 2) + 1 = m - 1 := by omega
      rw [hsub] at hih
      rw [hdiv, pow_succ]
      have hcube : (m + 1) ^ 3 ≤ 2 * (m - 1) ^ 3 := by
        have hident : (m + 1) ^ 3 + (m - 9) * m ^ 2 + 3 * (m - 1) = 2 * (m - 1) ^ 3 := by
          zify [show 1 ≤ m by omega, show 9 ≤ m by omega]
          ring
        omega
      calc (m + 1) ^ 3 ≤ 2 * (m - 1) ^ 3 := hcube
        _ ≤ 2 * (64 * 2 ^ ((m - 2) / 2)) := Nat.mul_le_mul_left 2 hih
        _ = 64 * (2 ^ ((m - 2) / 2) * 2) := by ring

private lemma sqrt_mul_log_succ_cube_le {N : ℕ} (hN : 1 ≤ N) :
    Nat.sqrt N * (Nat.log 2 N + 1) ^ 3 ≤ 64 * N := by
  set m := Nat.log 2 N
  have hpow_le : 2 ^ (m / 2) ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt']
    calc (2 ^ (m / 2)) ^ 2 = 2 ^ (m / 2 * 2) := by rw [← pow_mul]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  calc Nat.sqrt N * (m + 1) ^ 3
      ≤ Nat.sqrt N * (64 * 2 ^ (m / 2)) := Nat.mul_le_mul_left _ (cube_succ_le_64_pow_half m)
    _ = 64 * (Nat.sqrt N * 2 ^ (m / 2)) := by ring
    _ ≤ 64 * (Nat.sqrt N * Nat.sqrt N) := Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ hpow_le)
    _ ≤ 64 * N := Nat.mul_le_mul_left 64 (Nat.sqrt_le N)

/-! ### 3. Theorem 3.2(2): Unshared Two-Regime `Ω(N log N)` Wall & Sparse Tail Collapse -/

/-- Stipulated per-pass cost function modeling an unshared two-regime sieve:
`min N (survivors * ⌊√N⌋)` (sequential pass `B = 1` vs. unshared per-survivor stride `B = ⌊√N⌋`).
This is a defined numerical cost model, not an operation count of a formalized algorithm. -/
def twoRegimePassCost (N survivors : ℕ) : ℕ :=
  min N (survivors * Nat.sqrt N)

/-- Total stipulated cost over `K` passes in the defined unshared two-regime cost model
for a survivor-count schedule `S : ℕ → ℕ`. -/
def twoRegimeTotalCost (N K : ℕ) (S : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range K, twoRegimePassCost N (S i)

/-- **Theorem 3.2(2a) (Unshared Two-Regime `Ω(N log N)` Defined Cost-Model Wall):**
In the defined unshared two-regime cost model (`twoRegimeTotalCost`), for every `N ≥ 1`,
`K ≥ ⌊log₂ N⌋ / 2`, and survivor schedule `S` satisfying `S i ≥ N / 2^i` across the first
`⌊log₂ N⌋ / 2` passes, the model cost satisfies
`twoRegimeTotalCost N K S ≥ (⌊log₂ N⌋ / 2) * N`. This establishes a lower bound on the
defined cost expression, not an algorithmic complexity lower bound. -/
theorem theorem_3_2_two_regime_lower_bound {N K : ℕ} (hN : 1 ≤ N)
    (hK : Nat.log 2 N / 2 ≤ K) (S : ℕ → ℕ)
    (hS : ∀ i < Nat.log 2 N / 2, N / 2 ^ i ≤ S i) :
    (Nat.log 2 N / 2) * N ≤ twoRegimeTotalCost N K S := by
  set iStar := Nat.log 2 N / 2
  have hsub : Finset.range iStar ⊆ Finset.range K := Finset.range_mono hK
  have hle_sum : ∑ i ∈ Finset.range iStar, twoRegimePassCost N (S i) ≤
      twoRegimeTotalCost N K S := by
    unfold twoRegimeTotalCost
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hterm : ∀ i ∈ Finset.range iStar, N ≤ twoRegimePassCost N (S i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold twoRegimePassCost
    refine le_min le_rfl ?_
    have hi1 : i + 1 ≤ Nat.log 2 (Nat.sqrt N) := by rw [log_two_sqrt]; omega
    have h2pow : 2 ^ (i + 1) ≤ Nat.sqrt N :=
      (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt (Nat.sqrt_pos.mpr (by omega)))).mp hi1
    have h2leN : 2 ^ (i + 1) ≤ N := le_trans h2pow (Nat.sqrt_le_self N)
    have hdivmod : 2 ^ i * (N / 2 ^ i) + N % 2 ^ i = N := Nat.div_add_mod N (2 ^ i)
    have hmodlt : N % 2 ^ i < 2 ^ i := Nat.mod_lt N (by positivity)
    have hSi : N / 2 ^ i ≤ S i := hS i hi
    have hmul1 : (N / 2 ^ i) * 2 ^ (i + 1) ≤ S i * Nat.sqrt N :=
      Nat.mul_le_mul hSi h2pow
    have hmul2 : (N / 2 ^ i) * 2 ^ (i + 1) = 2 * (2 ^ i * (N / 2 ^ i)) := by
      rw [pow_succ]; ring
    have h2pow' : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    omega
  calc iStar * N = ∑ _i ∈ Finset.range iStar, N := by simp
    _ ≤ ∑ i ∈ Finset.range iStar, twoRegimePassCost N (S i) := Finset.sum_le_sum hterm
    _ ≤ twoRegimeTotalCost N K S := hle_sum

/-- **Theorem 3.2(2b) (Sparse Tail Collapse in the Two-Regime Model):**
Under geometric survivor decay `S i ≤ N / 2^i`, the sparse tail `i > ⌊log₂ N⌋ / 2`
in the two-regime model sums to at most `2 * N`. -/
theorem theorem_3_2_two_regime_tail_upper_bound (N K : ℕ) (S : ℕ → ℕ)
    (hS : ∀ i < K, S i ≤ N / 2 ^ i) :
    (∑ i ∈ Finset.Ico (Nat.log 2 N / 2 + 1) K, twoRegimePassCost N (S i)) ≤ 2 * N := by
  set m := Nat.log 2 N / 2 + 1
  by_cases hKm : K ≤ m
  · rw [Finset.Ico_eq_empty_of_le hKm, Finset.sum_empty]
    exact Nat.zero_le _
  · have hsqrt_le : Nat.sqrt N ≤ 2 ^ m := by
      have hlt : Nat.sqrt N < 2 ^ (Nat.log 2 (Nat.sqrt N) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (Nat.sqrt N)
      rw [log_two_sqrt] at hlt
      exact le_of_lt hlt
    have hsum_eq : ∑ i ∈ Finset.Ico m K, twoRegimePassCost N (S i) =
        ∑ j ∈ Finset.range (K - m), twoRegimePassCost N (S (m + j)) := by
      refine Finset.sum_bij (fun i _ => i - m) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨m + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        rw [show m + (i - m) = i by omega]
    rw [hsum_eq]
    calc ∑ j ∈ Finset.range (K - m), twoRegimePassCost N (S (m + j))
        ≤ ∑ j ∈ Finset.range (K - m), N / 2 ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_range] at hj
          have h1 : twoRegimePassCost N (S (m + j)) ≤ S (m + j) * Nat.sqrt N := min_le_right _ _
          have h2 : S (m + j) * Nat.sqrt N ≤ (N / 2 ^ (m + j)) * 2 ^ m :=
            Nat.mul_le_mul (hS (m + j) (by omega)) hsqrt_le
          have h3 : (N / 2 ^ (m + j)) * 2 ^ m ≤ N / 2 ^ j :=
            div_mul_le_div_of_mul_le (by positivity) (le_of_eq (pow_add 2 m j).symm)
          exact le_trans h1 (le_trans h2 h3)
      _ ≤ 2 * N := sum_div_two_pow_le N (K - m)

/-! ### 4. Theorem 3.2(3a): Shared-Checkpoint Block Factorization & Forward-Difference Constancy -/

/-- **Theorem 3.2(3a) (Block-Checkpoint Factorial Factorization):**
For any stride `B`, block index `q`, and baby-step remainder `r`,
`(q * B + r)! = (q * B)! * ∏_{j=1}^r (q * B + j)`. -/
theorem theorem_3_2_block_checkpoint_factorization (B q r : ℕ) :
    (q * B + r).factorial =
      (q * B).factorial * ∏ j ∈ Finset.Icc 1 r, (q * B + j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show q * B + (r + 1) = (q * B + r) + 1 by omega, Nat.factorial_succ, ih]
    rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp)]
    ring

/-- **Theorem 3.2(3b) (Giant-Step Checkpoint Transition via `brocardProd B`):**
For every stride `B` and block index `q`, `((q + 1) * B)! = (q * B)! * P_B(q * B)`. -/
theorem theorem_3_2_checkpoint_step (B q : ℕ) :
    (((q + 1) * B).factorial : ℤ) =
      ((q * B).factorial : ℤ) * (brocardProd B).eval ((q * B : ℕ) : ℤ) := by
  have hfact := theorem_3_2_block_checkpoint_factorization B q B
  have hmul : (q + 1) * B = q * B + B := by ring
  rw [hmul, hfact, brocardProd_eval]
  push_cast
  rfl

/-- Single polynomial forward difference `(Δ_h P)(X) = P(X + h) - P(X)` in `ℤ[X]`. -/
noncomputable def polyFwdDiffStep (h : ℤ) (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + Polynomial.C h) - P

/-- Iterated `k`-th polynomial forward difference `Δ_h^k P` in `ℤ[X]`. -/
noncomputable def polyFwdDiff (h : ℤ) : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0, P => P
  | k + 1, P => polyFwdDiffStep h (polyFwdDiff h k P)

private lemma polyFwdDiffStep_zero (h : ℤ) : polyFwdDiffStep h 0 = 0 := by
  simp [polyFwdDiffStep]

private lemma polyFwdDiffStep_add (h : ℤ) (P Q : Polynomial ℤ) :
    polyFwdDiffStep h (P + Q) = polyFwdDiffStep h P + polyFwdDiffStep h Q := by
  simp only [polyFwdDiffStep, Polynomial.add_comp]
  ring

private lemma polyFwdDiffStep_C_mul (h c : ℤ) (P : Polynomial ℤ) :
    polyFwdDiffStep h (Polynomial.C c * P) = Polynomial.C c * polyFwdDiffStep h P := by
  simp only [polyFwdDiffStep, Polynomial.mul_comp, Polynomial.C_comp]
  ring

private lemma polyFwdDiffStep_sum {ι : Type*} (h : ℤ) (s : Finset ι) (f : ι → Polynomial ℤ) :
    polyFwdDiffStep h (∑ i ∈ s, f i) = ∑ i ∈ s, polyFwdDiffStep h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyFwdDiffStep_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyFwdDiffStep_add, ih]

private lemma polyFwdDiff_succ_right (h : ℤ) (k : ℕ) (P : Polynomial ℤ) :
    polyFwdDiff h (k + 1) P = polyFwdDiff h k (polyFwdDiffStep h P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    change polyFwdDiffStep h (polyFwdDiff h (k + 1) P) =
      polyFwdDiffStep h (polyFwdDiff h k (polyFwdDiffStep h P))
    rw [ih]

private lemma polyFwdDiffStep_X_pow (h : ℤ) (n : ℕ) :
    polyFwdDiffStep h (Polynomial.X ^ n) =
      ∑ j ∈ Finset.range n,
        Polynomial.C (((n.choose j : ℕ) : ℤ) * h ^ (n - j)) * Polynomial.X ^ j := by
  rw [polyFwdDiffStep, Polynomial.pow_comp, Polynomial.X_comp, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, Polynomial.C_pow, Polynomial.C_eq_natCast]
  ring

private lemma polyFwdDiffStep_X_pow_coeff (h : ℤ) (n k : ℕ) :
    (polyFwdDiffStep h (Polynomial.X ^ n)).coeff k =
      if k < n then ((n.choose k : ℕ) : ℤ) * h ^ (n - k) else 0 := by
  rw [polyFwdDiffStep_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < n
  · rw [ite_eq_left hk]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne
      rw [ite_eq_right (fun heq => hne heq.symm), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_range] at hb
    have hne : b ≠ k := by omega
    rw [ite_eq_right (fun heq => hne heq.symm), mul_zero]

private lemma polyFwdDiffStep_natDegree_le (h : ℤ) {d : ℕ} (P : Polynomial ℤ)
    (hdeg : P.natDegree ≤ d + 1) :
    (polyFwdDiffStep h P).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  have hP : P = ∑ j ∈ Finset.range (d + 2), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' P (by omega)
  rw [hP, polyFwdDiffStep_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [polyFwdDiffStep_C_mul, Polynomial.coeff_C_mul, polyFwdDiffStep_X_pow_coeff]
  have hnot : ¬ k < j := by omega
  simp [hnot]

private lemma polyFwdDiffStep_coeff_top (h : ℤ) {d : ℕ} (P : Polynomial ℤ)
    (hdeg : P.natDegree ≤ d + 1) :
    (polyFwdDiffStep h P).coeff d = P.coeff (d + 1) * ((d + 1 : ℕ) : ℤ) * h := by
  have hP : P = ∑ j ∈ Finset.range (d + 2), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' P (by omega)
  conv_lhs => rw [hP]
  rw [polyFwdDiffStep_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (d + 1)]
  · rw [polyFwdDiffStep_C_mul, Polynomial.coeff_C_mul, polyFwdDiffStep_X_pow_coeff]
    have hlt : d < d + 1 := Nat.lt_succ_self d
    have hsub : d + 1 - d = 1 := by omega
    simp only [hlt, ↓reduceIte, Nat.choose_succ_self_right, hsub, pow_one]
    ring
  · intro j hj hne
    simp only [Finset.mem_range] at hj
    rw [polyFwdDiffStep_C_mul, Polynomial.coeff_C_mul, polyFwdDiffStep_X_pow_coeff]
    have hnot : ¬ d < j := by omega
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (d + 1))) hnot

private lemma polyFwdDiff_of_natDegree_le (h : ℤ) :
    ∀ (d : ℕ) (P : Polynomial ℤ), P.natDegree ≤ d →
      polyFwdDiff h d P = Polynomial.C (P.coeff d * (d.factorial : ℤ) * h ^ d) := by
  intro d
  induction d with
  | zero =>
    intro P hdeg
    have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    simp only [polyFwdDiff, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
    exact hC
  | succ d ih =>
    intro P hdeg
    rw [polyFwdDiff_succ_right, ih (polyFwdDiffStep h P) (polyFwdDiffStep_natDegree_le h P hdeg),
      polyFwdDiffStep_coeff_top h P hdeg, Nat.factorial_succ, pow_succ]
    push_cast
    congr 1
    ring

/-- **Theorem 3.2(3c) (Order-`B` Forward-Difference Constancy for `P_B(X)`):**
Because `brocardProd B` is monic of degree `B`, its `B`-th forward difference with step `B`
is identically constant and equals `B! * B^B`. -/
theorem theorem_3_2_forward_diff_const (B : ℕ) :
    polyFwdDiff (B : ℤ) B (brocardProd B) =
      Polynomial.C ((B.factorial : ℤ) * (B : ℤ) ^ B) := by
  have hdeg : (brocardProd B).natDegree = B := brocardProd_natDegree B
  have hlc : (brocardProd B).coeff B = 1 := by
    have hm := (brocardProd_monic B).leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hm
    exact hm
  have hres := polyFwdDiff_of_natDegree_le (B : ℤ) B (brocardProd B) (le_of_eq hdeg)
  simpa [hlc] using hres

/-! ### 5. Theorem 3.2(3d–e): Variable-Stride Shared-Checkpoint `O(N)` Multiplications & `O(N log log N)` Ring Ops -/

/-- Stipulated per-pass cost function modeling an order-`B` forward-difference shared-checkpoint
pass (`Q = N / B + 1` checkpoint prefix products, `B^2` difference-table initializations, and
`survivors * B` baby-step advances). This is a defined numerical cost model, not an operation
count of a formalized algorithm. -/
def sharedCheckpointMulPassCost (N B survivors : ℕ) : ℕ :=
  (N / B + 1) + B ^ 2 + survivors * B

/-- Variable stride schedule `B_i = 2 ^ (i / 2)` for the `O(N)` defined multiplication cost-model bound. -/
def mulStride (i : ℕ) : ℕ :=
  2 ^ (i / 2)

/-- **Theorem 3.2(3d) (`O(N)` Defined Multiplication Cost-Model Bound):**
For `N ≥ 1`, across `K ≤ ⌊log₂ N⌋ + 1` passes with `S i ≤ N / 2^i`, the defined
`sharedCheckpointMulPassCost` sum under `mulStride i = 2 ^ (i / 2)` is at most `12 * N`. -/
theorem theorem_3_2_shared_checkpoint_mul_ops {N K : ℕ} (hN : 1 ≤ N)
    (hK : K ≤ Nat.log 2 N + 1) (S : ℕ → ℕ) (hS : ∀ i < K, S i ≤ N / 2 ^ i) :
    (∑ i ∈ Finset.range K, sharedCheckpointMulPassCost N (mulStride i) (S i)) ≤ 12 * N := by
  have hterm : ∀ i ∈ Finset.range K,
      sharedCheckpointMulPassCost N (mulStride i) (S i) ≤
        N / 2 ^ (i / 2) + 1 + 2 ^ i + N / 2 ^ (i / 2) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold sharedCheckpointMulPassCost mulStride
    have hsq : (2 ^ (i / 2)) ^ 2 ≤ 2 ^ i := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hsurv : S i * 2 ^ (i / 2) ≤ N / 2 ^ (i / 2) := by
      have h1 : S i * 2 ^ (i / 2) ≤ (N / 2 ^ i) * 2 ^ (i / 2) :=
        Nat.mul_le_mul_right _ (hS i hi)
      have h2 : (N / 2 ^ i) * 2 ^ (i / 2) ≤ N / 2 ^ (i / 2) :=
        div_mul_le_div_of_mul_le (by positivity)
          (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      exact le_trans h1 h2
    omega
  have hsum1 : (∑ i ∈ Finset.range K, N / 2 ^ (i / 2)) ≤ 4 * N :=
    sum_div_two_pow_half_le N K
  have hlog_le : Nat.log 2 N < N := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : Nat.log 2 N < 2 ^ Nat.log 2 N := Nat.lt_two_pow_self
    omega
  have hsum2 : (∑ _i ∈ Finset.range K, (1 : ℕ)) ≤ 2 * N := by
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have hsum3 : (∑ i ∈ Finset.range K, 2 ^ i) ≤ 2 * N := by
    have hs := sum_two_pow_range K
    have hpow : 2 ^ K ≤ 2 * N := by
      calc 2 ^ K ≤ 2 ^ (Nat.log 2 N + 1) := Nat.pow_le_pow_right (by decide) hK
        _ = 2 * 2 ^ Nat.log 2 N := by rw [pow_succ']
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    omega
  calc ∑ i ∈ Finset.range K, sharedCheckpointMulPassCost N (mulStride i) (S i)
      ≤ ∑ i ∈ Finset.range K, (N / 2 ^ (i / 2) + 1 + 2 ^ i + N / 2 ^ (i / 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range K, N / 2 ^ (i / 2)) +
        (∑ _i ∈ Finset.range K, (1 : ℕ)) +
        (∑ i ∈ Finset.range K, 2 ^ i) +
        (∑ i ∈ Finset.range K, N / 2 ^ (i / 2)) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ 4 * N + 2 * N + 2 * N + 4 * N :=
          add_le_add (add_le_add (add_le_add hsum1 hsum2) hsum3) hsum1
    _ = 12 * N := by ring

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

/-- **Theorem 3.2(3e) (`O(N log log N)` Defined Ring-Operation Cost-Model Bound):**
For `N ≥ 1`, across `K ≤ ⌊log₂ N⌋ + 1` passes with `S i ≤ N / 2^i`, the defined
`sharedCheckpointRingPassCost` sum under `ringStride N i` is at most
`3 * N * (⌊log₂(⌊log₂ N⌋ + 1)⌋ + 1) + 266 * N`. -/
theorem theorem_3_2_shared_checkpoint_ring_ops {N K : ℕ} (hN : 1 ≤ N)
    (hK : K ≤ Nat.log 2 N + 1) (S : ℕ → ℕ) (hS : ∀ i < K, S i ≤ N / 2 ^ i) :
    (∑ i ∈ Finset.range K, sharedCheckpointRingPassCost N (ringStride N i) (S i)) ≤
      3 * N * (Nat.log 2 (Nat.log 2 N + 1) + 1) + 266 * N := by
  set L := Nat.log 2 N + 1
  set m := Nat.log 2 L + 1
  set i0 := 3 * m
  have hhead_term : ∀ i < i0, sharedCheckpointRingPassCost N (ringStride N i) (S i) = N := by
    intro i hi
    rw [ringStride, ite_eq_left (show i < 3 * (Nat.log 2 (Nat.log 2 N + 1) + 1) from hi),
      sharedCheckpointRingPassCost, ite_eq_left le_rfl]
  by_cases hKi0 : K ≤ i0
  · have hsum_head : ∑ i ∈ Finset.range K, sharedCheckpointRingPassCost N (ringStride N i) (S i) =
        K * N := by
      have hcongr : ∑ i ∈ Finset.range K, sharedCheckpointRingPassCost N (ringStride N i) (S i) =
          ∑ _i ∈ Finset.range K, N := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        exact hhead_term i (by omega)
      rw [hcongr]
      simp
    rw [hsum_head]
    calc K * N ≤ i0 * N := Nat.mul_le_mul_right N hKi0
      _ = 3 * N * m := by simp only [i0]; ring
      _ ≤ 3 * N * m + 266 * N := Nat.le_add_right _ _
  · have hi0_lt : i0 < K := by omega
    have hL_ge : 4 ≤ L := by
      have hm1 : 1 ≤ m := Nat.succ_pos _
      omega
    have hN_ge : 8 ≤ N := by
      have hlog3 : 3 ≤ Nat.log 2 N := by omega
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) hlog3
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hsqrt_ge2 : 2 ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt']; omega
    have hsplit : Finset.range K = Finset.range i0 ∪ Finset.Ico i0 K := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range i0) (Finset.Ico i0 K) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead_sum : ∑ i ∈ Finset.range i0, sharedCheckpointRingPassCost N (ringStride N i) (S i) =
        3 * N * m := by
      have hcongr : ∑ i ∈ Finset.range i0, sharedCheckpointRingPassCost N (ringStride N i) (S i) =
          ∑ _i ∈ Finset.range i0, N := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        exact hhead_term i hi
      rw [hcongr]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, i0]
      ring
    have htail_pointwise : ∀ i ∈ Finset.Ico i0 K,
        sharedCheckpointRingPassCost N (ringStride N i) (S i) ≤
          N / 2 ^ ((i - i0) / 2) + 4 * Nat.sqrt N * L ^ 2 + N / 2 ^ (i / 3) := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      have hnot_lt : ¬ i < i0 := by omega
      have hstride : ringStride N i = min (Nat.sqrt N) (2 ^ (2 * i / 3)) := by
        rw [ringStride, ite_eq_right (show ¬ i < 3 * (Nat.log 2 (Nat.log 2 N + 1) + 1) from hnot_lt)]
      set B := min (Nat.sqrt N) (2 ^ (2 * i / 3))
      have hB_ge2 : 2 ≤ B := by
        refine le_min hsqrt_ge2 ?_
        have h2i : 2 ≤ 2 * i / 3 := by
          have hm1 : 1 ≤ m := Nat.succ_pos _
          have hi3 : 3 ≤ i := by omega
          omega
        calc 2 ≤ 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * i / 3) := Nat.pow_le_pow_right (by decide) h2i
      have hcost : sharedCheckpointRingPassCost N (ringStride N i) (S i) =
          (N / B + B) * (Nat.log 2 B + 1) ^ 2 + S i * B := by
        rw [hstride]
        rw [sharedCheckpointRingPassCost, ite_eq_right (show ¬ B ≤ 1 by omega)]
      rw [hcost, add_mul]
      have hB_le_sqrt : B ≤ Nat.sqrt N := min_le_left _ _
      have hB_le_pow : B ≤ 2 ^ (2 * i / 3) := min_le_right _ _
      have hlogB_le : Nat.log 2 B + 1 ≤ L := by
        have h1 : B ≤ N := le_trans hB_le_sqrt (Nat.sqrt_le_self N)
        have h2 : Nat.log 2 B ≤ Nat.log 2 N := Nat.log_mono_right h1
        omega
      have hpartA : (N / B) * (Nat.log 2 B + 1) ^ 2 ≤
          N / 2 ^ ((i - i0) / 2) + 3 * Nat.sqrt N * L ^ 2 := by
        have hlogsq : (Nat.log 2 B + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hlogB_le 2
        have hstep0 : (N / B) * (Nat.log 2 B + 1) ^ 2 ≤ (N / B) * L ^ 2 :=
          Nat.mul_le_mul_left _ hlogsq
        by_cases hmin : 2 ^ (2 * i / 3) ≤ Nat.sqrt N
        · have hBeq : B = 2 ^ (2 * i / 3) := min_eq_right hmin
          have hL_lt : L < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) L
          have hL2_le : L ^ 2 ≤ 2 ^ (2 * m) := by
            calc L ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left (le_of_lt hL_lt) 2
              _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
          have hexp : 2 * m + (i - i0) / 2 ≤ 2 * i / 3 := by
            have : i0 = 3 * m := rfl
            omega
          have hmul_le : L ^ 2 * 2 ^ ((i - i0) / 2) ≤ B := by
            rw [hBeq]
            calc L ^ 2 * 2 ^ ((i - i0) / 2)
                ≤ 2 ^ (2 * m) * 2 ^ ((i - i0) / 2) := Nat.mul_le_mul_right _ hL2_le
              _ = 2 ^ (2 * m + (i - i0) / 2) := by rw [← pow_add]
              _ ≤ 2 ^ (2 * i / 3) := Nat.pow_le_pow_right (by decide) hexp
          have hdiv := div_mul_le_div_of_mul_le (N := N) (by positivity) hmul_le
          exact le_trans (le_trans hstep0 hdiv) (Nat.le_add_right _ _)
        · have hBeq : B = Nat.sqrt N := min_eq_left (by omega)
          have hN_le : N ≤ Nat.sqrt N * (3 * Nat.sqrt N) := by
            have hadd := Nat.sqrt_le_add N
            have hs1 : 1 ≤ Nat.sqrt N := by omega
            have hle1 : Nat.sqrt N ≤ Nat.sqrt N * Nat.sqrt N := Nat.le_mul_of_pos_right _ hs1
            calc N ≤ Nat.sqrt N * Nat.sqrt N + Nat.sqrt N + Nat.sqrt N := hadd
              _ ≤ Nat.sqrt N * Nat.sqrt N + Nat.sqrt N * Nat.sqrt N + Nat.sqrt N * Nat.sqrt N := by
                    omega
              _ = Nat.sqrt N * (3 * Nat.sqrt N) := by ring
          have hdiv_le : N / B ≤ 3 * Nat.sqrt N := by
            rw [hBeq]
            exact Nat.div_le_of_le_mul hN_le
          have hmul_le : (N / B) * L ^ 2 ≤ 3 * Nat.sqrt N * L ^ 2 :=
            Nat.mul_le_mul_right _ hdiv_le
          exact le_trans (le_trans hstep0 hmul_le) (Nat.le_add_left _ _)
      have hpartB : B * (Nat.log 2 B + 1) ^ 2 ≤ Nat.sqrt N * L ^ 2 :=
        Nat.mul_le_mul hB_le_sqrt (Nat.pow_le_pow_left hlogB_le 2)
      have hpartC : S i * B ≤ N / 2 ^ (i / 3) := by
        have h1 : S i * B ≤ (N / 2 ^ i) * 2 ^ (2 * i / 3) :=
          Nat.mul_le_mul (hS i hi.2) hB_le_pow
        have h2 : (N / 2 ^ i) * 2 ^ (2 * i / 3) ≤ N / 2 ^ (i / 3) :=
          div_mul_le_div_of_mul_le (by positivity)
            (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
        exact le_trans h1 h2
      calc (N / B) * (Nat.log 2 B + 1) ^ 2 + B * (Nat.log 2 B + 1) ^ 2 + S i * B
          ≤ (N / 2 ^ ((i - i0) / 2) + 3 * Nat.sqrt N * L ^ 2) +
              Nat.sqrt N * L ^ 2 + N / 2 ^ (i / 3) :=
            add_le_add (add_le_add hpartA hpartB) hpartC
        _ = N / 2 ^ ((i - i0) / 2) + 4 * Nat.sqrt N * L ^ 2 + N / 2 ^ (i / 3) := by ring
    have htail_sum1 : ∑ i ∈ Finset.Ico i0 K, N / 2 ^ ((i - i0) / 2) ≤ 4 * N := by
      have hbij : ∑ i ∈ Finset.Ico i0 K, N / 2 ^ ((i - i0) / 2) =
          ∑ j ∈ Finset.range (K - i0), N / 2 ^ (j / 2) := by
        refine Finset.sum_bij (fun i _ => i - i0) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          exact ⟨i0 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i _; rfl
      rw [hbij]
      exact sum_div_two_pow_half_le N (K - i0)
    have htail_sum2 : ∑ _i ∈ Finset.Ico i0 K, (4 * Nat.sqrt N * L ^ 2) ≤ 256 * N := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      calc (K - i0) * (4 * Nat.sqrt N * L ^ 2)
          ≤ L * (4 * Nat.sqrt N * L ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * (Nat.sqrt N * L ^ 3) := by ring
        _ ≤ 4 * (64 * N) := Nat.mul_le_mul_left 4 (sqrt_mul_log_succ_cube_le hN)
        _ = 256 * N := by ring
    have htail_sum3 : ∑ i ∈ Finset.Ico i0 K, N / 2 ^ (i / 3) ≤ 6 * N := by
      have hsub : Finset.Ico i0 K ⊆ Finset.range K := by
        intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; exact hi.2
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
        (sum_div_two_pow_third_le N K)
    have htail_sum : ∑ i ∈ Finset.Ico i0 K,
        sharedCheckpointRingPassCost N (ringStride N i) (S i) ≤ 266 * N := by
      calc ∑ i ∈ Finset.Ico i0 K, sharedCheckpointRingPassCost N (ringStride N i) (S i)
          ≤ ∑ i ∈ Finset.Ico i0 K,
              (N / 2 ^ ((i - i0) / 2) + 4 * Nat.sqrt N * L ^ 2 + N / 2 ^ (i / 3)) :=
            Finset.sum_le_sum htail_pointwise
        _ = (∑ i ∈ Finset.Ico i0 K, N / 2 ^ ((i - i0) / 2)) +
            (∑ _i ∈ Finset.Ico i0 K, (4 * Nat.sqrt N * L ^ 2)) +
            (∑ i ∈ Finset.Ico i0 K, N / 2 ^ (i / 3)) := by
              simp only [Finset.sum_add_distrib]
        _ ≤ 4 * N + 256 * N + 6 * N :=
              add_le_add (add_le_add htail_sum1 htail_sum2) htail_sum3
        _ = 266 * N := by ring
    rw [hhead_sum]
    exact Nat.add_le_add_left htail_sum (3 * N * m)

end BrocardFactorial
