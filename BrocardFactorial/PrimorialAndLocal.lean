/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.LaurentTrichotomy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.Hensel

import Mathlib.Tactic

/-!
# Theorems 2.2, 2.3, and 3.1 (`BrocardFactorial.PrimorialAndLocal`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

1. **Theorem 2.2(1) (`theorem_2_2_two_adic_absorption`):**
   Exact 2-adic valuation split `{v₂(m - u), v₂(m + u)} = {v₂(u) + 1, n - s₂(n) - v₂(u) - 1}`
   for `n! + u^2 = m^2` (`u ≥ 1`) whenever `n - s₂(n) ≥ 2 v₂(u) + 3`.
2. **Theorem 2.2(2) (`theorem_2_2_primorial_lt_three_pow`):**
   Self-contained pure-kernel proof of Hanson's Sylvester-sequence primorial bound
   `primorial n < 3 ^ n` for ALL `n ≥ 1`.
3. **Theorem 2.2(3) (`theorem_2_2_effective_weak_abc_cutoff`):**
   Explicit effective Overholt-Dąbrowski upper bound `n < weakABCCutoff u K_num p_eps q_eps`
   for every solution to `n! + u^2 = m^2` under an explicit `WeakABC` hypothesis
   (zero custom axioms).
4. **Theorem 2.3 (`theorem_2_3_reyssat_barrier_of_ge`, `theorem_2_3_reyssat_below_five_thirds`,
   `theorem_2_3_reyssat_radical_below_five_thirds`, `factorial_gt_three_pow_ten_mul_iff`,
   `theorem_2_3_of_noBrownInInterval`):**
   Unconditional pure-kernel proof of the exact minimal Stirling crossover
   `3 ^ (10 * n) < n! ↔ 160505 ≤ n` (via `Stirling.le_factorial_stirling` and
   `Stirling.stirlingSeq'_antitone`), yielding the Reyssat-quality ABC barrier
   `radical (n! * 1 * m^2) ^ 5 < (m^2) ^ 3` (`q > 5/3 > q_Reyssat`, with
   `radical (2 * (3^10 * 109) * 23^5) = 15042` and `(23^5)^3 < 15042^5` certified directly).
5. **Theorem 3.1 (`theorem_3_1_universal_local_solubility`):**
   For every `n ≥ 4`, `n! + 1` is a square in `ℝ`, in `ℤ_[2]` / `ℚ_[2]`, in `ℤ_[p]` / `ℚ_[p]`
   for every prime `p ≤ n`, modulo `p ^ e` for every prime `p ≤ n` and every `e : ℕ`, and
   modulo every positive composite modulus `M` whose prime factors are all `≤ n`.
-/

@[expose] public section

open Finset

namespace BrocardFactorial

/-! ### 1. Theorem 2.2(1): Exact 2-Adic Absorption for `n! + u^2 = m^2` -/

private lemma padicValNat_two_add_of_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : padicValNat 2 x < padicValNat 2 y) :
    padicValNat 2 (x + y) = padicValNat 2 x := by
  set vx := padicValNat 2 x
  have hxy_ne : x + y ≠ 0 := by omega
  have hdvdx : 2 ^ vx ∣ x := pow_padicValNat_dvd
  have hdvdy : 2 ^ (vx + 1) ∣ y :=
    (padicValNat_dvd_iff_le hy).mpr (by omega)
  have hdvdy' : 2 ^ vx ∣ y := dvd_trans (pow_dvd_pow 2 (Nat.le_succ vx)) hdvdy
  have hle : vx ≤ padicValNat 2 (x + y) :=
    (padicValNat_dvd_iff_le hxy_ne).mp (dvd_add hdvdx hdvdy')
  have hnot : ¬ 2 ^ (vx + 1) ∣ x + y := by
    intro hdiv
    have hdvdx1 : 2 ^ (vx + 1) ∣ x := (Nat.dvd_add_left hdvdy).mp hdiv
    have hcontra : vx + 1 ≤ vx := (padicValNat_dvd_iff_le hx).mp hdvdx1
    omega
  have hlt' : padicValNat 2 (x + y) < vx + 1 := by
    by_contra hge
    exact hnot ((padicValNat_dvd_iff_le hxy_ne).mpr (by omega))
  omega

/-- **Theorem 2.2(1) (Exact 2-Adic Absorption):**
If `n! + u^2 = m^2` with `u ≥ 1` and `n - s₂(n) ≥ 2 v₂(u) + 3`, then
`{v₂(m - u), v₂(m + u)} = {v₂(u) + 1, n - s₂(n) - v₂(u) - 1}`. -/
theorem theorem_2_2_two_adic_absorption {n u m : ℕ} (hu : 1 ≤ u)
    (hsol : n.factorial + u ^ 2 = m ^ 2)
    (hval : 2 * padicValNat 2 u + 3 ≤ n - binDigitSum n) :
    (padicValNat 2 (m - u) = padicValNat 2 u + 1 ∧
        padicValNat 2 (m + u) = n - binDigitSum n - padicValNat 2 u - 1) ∨
    (padicValNat 2 (m + u) = padicValNat 2 u + 1 ∧
        padicValNat 2 (m - u) = n - binDigitSum n - padicValNat 2 u - 1) := by
  have hfact_pos : 0 < n.factorial := Nat.factorial_pos n
  have hum : u < m := by nlinarith
  have hsub_ne : m - u ≠ 0 := by omega
  have hadd_ne : m + u ≠ 0 := by omega
  have hprod : (m - u) * (m + u) = n.factorial := by
    zify [le_of_lt hum]
    have hsolZ : (n.factorial : ℤ) + (u : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast hsol
    linarith
  have hsum_val : padicValNat 2 (m - u) + padicValNat 2 (m + u) = n - binDigitSum n := by
    rw [← padicValNat_two_factorial, ← hprod, padicValNat.mul hsub_ne hadd_ne]
  have h2u_ne : 2 * u ≠ 0 := by omega
  have hv2u : padicValNat 2 (2 * u) = padicValNat 2 u + 1 := by
    rw [padicValNat.mul (by decide) (by omega), padicValNat.self (by decide), add_comm]
  set a := padicValNat 2 u
  set x := padicValNat 2 (m - u)
  set y := padicValNat 2 (m + u)
  have hmin_le : min x y ≤ a + 1 := by
    by_contra hgt
    have hx : a + 2 ≤ x := by omega
    have hy : a + 2 ≤ y := by omega
    have hdx : 2 ^ (a + 2) ∣ m - u := (padicValNat_dvd_iff_le hsub_ne).mpr hx
    have hdy : 2 ^ (a + 2) ∣ m + u := (padicValNat_dvd_iff_le hadd_ne).mpr hy
    have h2u_eq : (m + u) - (m - u) = 2 * u := by omega
    have hd2u : 2 ^ (a + 2) ∣ 2 * u := h2u_eq ▸ Nat.dvd_sub hdy hdx
    have hcontra : a + 2 ≤ padicValNat 2 (2 * u) := (padicValNat_dvd_iff_le h2u_ne).mp hd2u
    omega
  have hmin_ge : a + 1 ≤ min x y := by
    by_contra hlt
    have hcases : x < a + 1 ∨ y < a + 1 := by omega
    rcases hcases with hx | hy
    · have hadd_eq : (m - u) + 2 * u = m + u := by omega
      have hy_eq : y = x := by
        simpa [y, x, hadd_eq] using padicValNat_two_add_of_lt hsub_ne h2u_ne (by omega)
      omega
    · have hsub_add : (m + u) = (m - u) + 2 * u := by omega
      have hdvdy : 2 ^ y ∣ m + u := pow_padicValNat_dvd
      have hdv2u : 2 ^ (y + 1) ∣ 2 * u := (padicValNat_dvd_iff_le h2u_ne).mpr (by omega)
      have hdv2u' : 2 ^ y ∣ 2 * u := dvd_trans (pow_dvd_pow 2 (Nat.le_succ y)) hdv2u
      have hsub_eq : (m + u) - 2 * u = m - u := by omega
      have hdvdx : 2 ^ y ∣ m - u := hsub_eq ▸ Nat.dvd_sub hdvdy hdv2u'
      have hx_ge : y ≤ x := (padicValNat_dvd_iff_le hsub_ne).mp hdvdx
      have hnot : ¬ 2 ^ (y + 1) ∣ m - u := by
        intro hdiv
        have hdvdy1 : 2 ^ (y + 1) ∣ m + u := hsub_add ▸ dvd_add hdiv hdv2u
        have hcontra : y + 1 ≤ y := (padicValNat_dvd_iff_le hadd_ne).mp hdvdy1
        omega
      have hx_lt : x < y + 1 := by
        by_contra hge
        exact hnot ((padicValNat_dvd_iff_le hsub_ne).mpr (by omega))
      omega
  have hmin_eq : min x y = a + 1 := le_antisymm hmin_le hmin_ge
  rcases le_total x y with hxy | hyx
  · left
    have hx : x = a + 1 := by rw [min_eq_left hxy] at hmin_eq; exact hmin_eq
    exact ⟨hx, by omega⟩
  · right
    have hy : y = a + 1 := by rw [min_eq_right hyx] at hmin_eq; exact hmin_eq
    exact ⟨hy, by omega⟩

/-- Finset-equality formulation of Theorem 2.2(1). -/
theorem theorem_2_2_two_adic_absorption_finset {n u m : ℕ} (hu : 1 ≤ u)
    (hsol : n.factorial + u ^ 2 = m ^ 2)
    (hval : 2 * padicValNat 2 u + 3 ≤ n - binDigitSum n) :
    ({padicValNat 2 (m - u), padicValNat 2 (m + u)} : Finset ℕ) =
      {padicValNat 2 u + 1, n - binDigitSum n - padicValNat 2 u - 1} := by
  rcases theorem_2_2_two_adic_absorption hu hsol hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.pair_comm]

/-! ### 2. Primorial, Radical, and Theorem 2.2(2): Sylvester-Hanson Bound `primorial n < 3 ^ n` -/

/-- The primorial `n# = ∏_{p ≤ n, p prime} p`. -/
def primorial (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p

/-- The radical `rad(n) = ∏_{p ∣ n, p prime} p` for `n > 0` (and `radical 0 = 1` via `Nat.primeFactors 0 = ∅`). -/
def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

theorem primorial_pos (n : ℕ) : 0 < primorial n :=
  Finset.prod_pos fun _p hp => (Finset.mem_filter.mp hp).2.pos

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n := by
  refine Nat.le_of_dvd hn ?_
  have hfac := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  conv_rhs => rw [← hfac]
  rw [Finsupp.prod, Nat.support_factorization, radical]
  refine Finset.prod_dvd_prod_of_dvd (fun p : ℕ => p) (fun p : ℕ => p ^ n.factorization p) fun p hp => ?_
  have hpos : 1 ≤ n.factorization p := by
    have hne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    omega
  exact dvd_pow_self p (by omega)

theorem radical_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical (a * b) ≤ radical a * radical b := by
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
          (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) :=
        Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
    _ = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
        Finset.prod_union_inter

theorem radical_pow_eq {m k : ℕ} (hk : 1 ≤ k) : radical (m ^ k) = radical m := by
  unfold radical
  rw [Nat.primeFactors_pow m (by omega)]

theorem radical_le_primorial_of_primeFactors_le {x n : ℕ}
    (hx : ∀ p ∈ x.primeFactors, p ≤ n) : radical x ≤ primorial n := by
  unfold radical primorial
  refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun _p hp _ => (Finset.mem_filter.mp hp).2.one_le
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hx p hp⟩, hp_prime⟩

/-- Two-term binomial factorial inequality `(a + b)! * A^a * B^b ≤ a! * b! * (A + B)^(a + b)`. -/
private lemma factorial_add_mul_pow_le (a b A B : ℕ) :
    (a + b).factorial * A ^ a * B ^ b ≤ a.factorial * b.factorial * (A + B) ^ (a + b) := by
  have hterm : (a + b).choose a * A ^ a * B ^ b ≤ (A + B) ^ (a + b) := by
    rw [add_pow]
    have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun m => A ^ m * B ^ (a + b - m) * (a + b).choose m)
      (fun _ _ => Nat.zero_le _) hmem
    have hsub : a + b - a = b := by omega
    rw [hsub] at hle
    calc (a + b).choose a * A ^ a * B ^ b = A ^ a * B ^ b * (a + b).choose a := by ring
      _ ≤ _ := hle
  have hch : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
    have hsub : a + b - a = b := by omega
    rw [hsub] at this
    linarith
  calc (a + b).factorial * A ^ a * B ^ b
      = ((a + b).choose a * (a.factorial * b.factorial)) * A ^ a * B ^ b := by rw [hch]
    _ = a.factorial * b.factorial * ((a + b).choose a * A ^ a * B ^ b) := by ring
    _ ≤ a.factorial * b.factorial * (A + B) ^ (a + b) := Nat.mul_le_mul_left _ hterm

/-- Six-term Sylvester multinomial inequality obtained by chaining `factorial_add_mul_pow_le` 5 times:
`n! * 903^a1 * 602^a2 * 258^a3 * 42^a4 ≤ a1! * a2! * a3! * a4! * a5! * r! * 1807^n`. -/
private lemma sylvester_multinomial_bound {n a1 a2 a3 a4 a5 r : ℕ}
    (hsum : a1 + a2 + a3 + a4 + a5 + r = n) :
    n.factorial * 903 ^ a1 * 602 ^ a2 * 258 ^ a3 * 42 ^ a4 ≤
      a1.factorial * a2.factorial * a3.factorial * a4.factorial * a5.factorial * r.factorial *
        1807 ^ n := by
  have h1 : (a5 + r).factorial ≤ a5.factorial * r.factorial * 2 ^ (a5 + r) := by
    simpa using factorial_add_mul_pow_le a5 r 1 1
  have h2 : (a4 + (a5 + r)).factorial * 42 ^ a4 * 2 ^ (a5 + r) ≤
      a4.factorial * (a5 + r).factorial * 44 ^ (a4 + (a5 + r)) := by
    simpa [show (42 : ℕ) + 2 = 44 by rfl] using factorial_add_mul_pow_le a4 (a5 + r) 42 2
  have h3 : (a3 + (a4 + (a5 + r))).factorial * 258 ^ a3 * 44 ^ (a4 + (a5 + r)) ≤
      a3.factorial * (a4 + (a5 + r)).factorial * 302 ^ (a3 + (a4 + (a5 + r))) := by
    simpa [show (258 : ℕ) + 44 = 302 by rfl] using
      factorial_add_mul_pow_le a3 (a4 + (a5 + r)) 258 44
  have h4 : (a2 + (a3 + (a4 + (a5 + r)))).factorial * 602 ^ a2 * 302 ^ (a3 + (a4 + (a5 + r))) ≤
      a2.factorial * (a3 + (a4 + (a5 + r))).factorial * 904 ^ (a2 + (a3 + (a4 + (a5 + r)))) := by
    simpa [show (602 : ℕ) + 302 = 904 by rfl] using
      factorial_add_mul_pow_le a2 (a3 + (a4 + (a5 + r))) 602 302
  have h5 : (a1 + (a2 + (a3 + (a4 + (a5 + r))))).factorial * 903 ^ a1 *
        904 ^ (a2 + (a3 + (a4 + (a5 + r)))) ≤
      a1.factorial * (a2 + (a3 + (a4 + (a5 + r)))).factorial *
        1807 ^ (a1 + (a2 + (a3 + (a4 + (a5 + r))))) := by
    simpa [show (903 : ℕ) + 904 = 1807 by rfl] using
      factorial_add_mul_pow_le a1 (a2 + (a3 + (a4 + (a5 + r)))) 903 904
  have hnorm2 : (a4 + (a5 + r)).factorial * 42 ^ a4 ≤
      a4.factorial * a5.factorial * r.factorial * 44 ^ (a4 + (a5 + r)) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ (a5 + r))
    calc (a4 + (a5 + r)).factorial * 42 ^ a4 * 2 ^ (a5 + r)
        ≤ a4.factorial * (a5 + r).factorial * 44 ^ (a4 + (a5 + r)) := h2
      _ ≤ a4.factorial * (a5.factorial * r.factorial * 2 ^ (a5 + r)) * 44 ^ (a4 + (a5 + r)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = a4.factorial * a5.factorial * r.factorial * 44 ^ (a4 + (a5 + r)) * 2 ^ (a5 + r) := by ring
  have hnorm3 : (a3 + (a4 + (a5 + r))).factorial * 258 ^ a3 * 42 ^ a4 ≤
      a3.factorial * a4.factorial * a5.factorial * r.factorial * 302 ^ (a3 + (a4 + (a5 + r))) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 44 ^ (a4 + (a5 + r)))
    calc (a3 + (a4 + (a5 + r))).factorial * 258 ^ a3 * 42 ^ a4 * 44 ^ (a4 + (a5 + r))
        = (a3 + (a4 + (a5 + r))).factorial * 258 ^ a3 * 44 ^ (a4 + (a5 + r)) * 42 ^ a4 := by ring
      _ ≤ a3.factorial * (a4 + (a5 + r)).factorial * 302 ^ (a3 + (a4 + (a5 + r))) * 42 ^ a4 :=
          Nat.mul_le_mul_right _ h3
      _ = a3.factorial * ((a4 + (a5 + r)).factorial * 42 ^ a4) *
            302 ^ (a3 + (a4 + (a5 + r))) := by ring
      _ ≤ a3.factorial * (a4.factorial * a5.factorial * r.factorial * 44 ^ (a4 + (a5 + r))) *
            302 ^ (a3 + (a4 + (a5 + r))) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnorm2)
      _ = a3.factorial * a4.factorial * a5.factorial * r.factorial *
            302 ^ (a3 + (a4 + (a5 + r))) * 44 ^ (a4 + (a5 + r)) := by ring
  have hnorm4 : (a2 + (a3 + (a4 + (a5 + r)))).factorial * 602 ^ a2 * 258 ^ a3 * 42 ^ a4 ≤
      a2.factorial * a3.factorial * a4.factorial * a5.factorial * r.factorial *
        904 ^ (a2 + (a3 + (a4 + (a5 + r)))) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 302 ^ (a3 + (a4 + (a5 + r))))
    calc (a2 + (a3 + (a4 + (a5 + r)))).factorial * 602 ^ a2 * 258 ^ a3 * 42 ^ a4 *
          302 ^ (a3 + (a4 + (a5 + r)))
        = (a2 + (a3 + (a4 + (a5 + r)))).factorial * 602 ^ a2 * 302 ^ (a3 + (a4 + (a5 + r))) *
            (258 ^ a3 * 42 ^ a4) := by ring
      _ ≤ a2.factorial * (a3 + (a4 + (a5 + r))).factorial * 904 ^ (a2 + (a3 + (a4 + (a5 + r)))) *
            (258 ^ a3 * 42 ^ a4) := Nat.mul_le_mul_right _ h4
      _ = a2.factorial * ((a3 + (a4 + (a5 + r))).factorial * 258 ^ a3 * 42 ^ a4) *
            904 ^ (a2 + (a3 + (a4 + (a5 + r)))) := by ring
      _ ≤ a2.factorial * (a3.factorial * a4.factorial * a5.factorial * r.factorial *
            302 ^ (a3 + (a4 + (a5 + r)))) * 904 ^ (a2 + (a3 + (a4 + (a5 + r)))) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnorm3)
      _ = a2.factorial * a3.factorial * a4.factorial * a5.factorial * r.factorial *
            904 ^ (a2 + (a3 + (a4 + (a5 + r)))) * 302 ^ (a3 + (a4 + (a5 + r))) := by ring
  have hfin : (a1 + (a2 + (a3 + (a4 + (a5 + r))))).factorial * 903 ^ a1 * 602 ^ a2 * 258 ^ a3 *
      42 ^ a4 ≤
      a1.factorial * a2.factorial * a3.factorial * a4.factorial * a5.factorial * r.factorial *
        1807 ^ (a1 + (a2 + (a3 + (a4 + (a5 + r))))) := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 904 ^ (a2 + (a3 + (a4 + (a5 + r)))))
    calc (a1 + (a2 + (a3 + (a4 + (a5 + r))))).factorial * 903 ^ a1 * 602 ^ a2 * 258 ^ a3 *
          42 ^ a4 * 904 ^ (a2 + (a3 + (a4 + (a5 + r))))
        = (a1 + (a2 + (a3 + (a4 + (a5 + r))))).factorial * 903 ^ a1 *
            904 ^ (a2 + (a3 + (a4 + (a5 + r)))) * (602 ^ a2 * 258 ^ a3 * 42 ^ a4) := by ring
      _ ≤ a1.factorial * (a2 + (a3 + (a4 + (a5 + r)))).factorial *
            1807 ^ (a1 + (a2 + (a3 + (a4 + (a5 + r))))) * (602 ^ a2 * 258 ^ a3 * 42 ^ a4) :=
          Nat.mul_le_mul_right _ h5
      _ = a1.factorial * ((a2 + (a3 + (a4 + (a5 + r)))).factorial * 602 ^ a2 * 258 ^ a3 *
            42 ^ a4) * 1807 ^ (a1 + (a2 + (a3 + (a4 + (a5 + r))))) := by ring
      _ ≤ a1.factorial * (a2.factorial * a3.factorial * a4.factorial * a5.factorial * r.factorial *
            904 ^ (a2 + (a3 + (a4 + (a5 + r))))) *
            1807 ^ (a1 + (a2 + (a3 + (a4 + (a5 + r))))) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnorm4)
      _ = a1.factorial * a2.factorial * a3.factorial * a4.factorial * a5.factorial * r.factorial *
            1807 ^ (a1 + (a2 + (a3 + (a4 + (a5 + r))))) *
            904 ^ (a2 + (a3 + (a4 + (a5 + r)))) := by ring
  have hsum' : a1 + (a2 + (a3 + (a4 + (a5 + r)))) = n := by omega
  rwa [hsum'] at hfin

/-- Divisibility of `n!` by the Sylvester interval primes times the five floor factorials. -/
private lemma sylvester_primes_mul_factorials_dvd (n : ℕ) :
    (∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p) *
      ((n / 2).factorial * (n / 3).factorial * (n / 7).factorial *
        (n / 43).factorial * (n / 1806).factorial) ∣ n.factorial := by
  set P := ∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p
  set F := (n / 2).factorial * (n / 3).factorial * (n / 7).factorial *
      (n / 43).factorial * (n / 1806).factorial
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hF_pos : 0 < F := by positivity
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt (mul_pos hP_pos hF_pos))
    (Nat.factorial_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_mul (Nat.ne_of_gt hP_pos) (Nat.ne_of_gt hF_pos), Finsupp.add_apply]
    simp only [Nat.factorization_def _ hp]
    set b := Nat.log p n + 1
    have hnb : Nat.log p n < b := Nat.lt_succ_self _
    have hval_n : padicValNat p n.factorial = ∑ j ∈ Finset.Ico 1 b, n / p ^ j :=
      padicValNat_factorial hnb
    have hval_div : ∀ d : ℕ, 1 ≤ d →
        padicValNat p (n / d).factorial = ∑ j ∈ Finset.Ico 1 b, (n / p ^ j) / d := by
      intro d hd
      have hlog_le : Nat.log p (n / d) < b :=
        lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n d)) hnb
      rw [padicValNat_factorial hlog_le]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d (p ^ j)]
    have hval_F : padicValNat p F =
        ∑ j ∈ Finset.Ico 1 b,
          ((n / p ^ j) / 2 + (n / p ^ j) / 3 + (n / p ^ j) / 7 +
            (n / p ^ j) / 43 + (n / p ^ j) / 1806) := by
      simp only [F]
      rw [padicValNat.mul (by positivity) (by positivity),
        padicValNat.mul (by positivity) (by positivity),
        padicValNat.mul (by positivity) (by positivity),
        padicValNat.mul (by positivity) (by positivity)]
      rw [hval_div 2 (by decide), hval_div 3 (by decide), hval_div 7 (by decide),
        hval_div 43 (by decide), hval_div 1806 (by decide)]
      simp only [← Finset.sum_add_distrib]
    have hval_P : padicValNat p P = if p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime then 1 else 0 := by
      have hprod_val : ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime) →
          padicValNat p (∏ q ∈ S, q) = if p ∈ S then 1 else 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert q S hq ih =>
          intro hS
          have hqP : q.Prime := hS q (Finset.mem_insert_self q S)
          have hSP : ∀ x ∈ S, x.Prime := fun x hx => hS x (Finset.mem_insert_of_mem hx)
          have hprod_ne : (∏ x ∈ S, x) ≠ 0 :=
            Nat.ne_of_gt (Finset.prod_pos fun x hx => (hSP x hx).pos)
          rw [Finset.prod_insert hq, padicValNat.mul hqP.ne_zero hprod_ne, ih hSP]
          by_cases hpq : p = q
          · subst hpq
            simp [hq]
          · have hndvd : ¬ p ∣ q := fun hdvd =>
              hpq ((Nat.prime_dvd_prime_iff_eq hp hqP).mp hdvd)
            rw [padicValNat.eq_zero_of_not_dvd hndvd, zero_add]
            simp [hpq]
      exact hprod_val _ fun q hq => (Finset.mem_filter.mp hq).2
    rw [hval_P, hval_F, hval_n]
    have hg_le : ∀ m : ℕ, m / 2 + m / 3 + m / 7 + m / 43 + m / 1806 ≤ m := fun m => by omega
    by_cases hmem : p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime
    · simp only [hmem, ↓reduceIte]
      have hIoc := (Finset.mem_filter.mp hmem).1
      simp only [Finset.mem_Ioc] at hIoc
      have h1mem : 1 ∈ Finset.Ico 1 b := by
        simp only [Finset.mem_Ico, b]
        have hlog : 1 ≤ Nat.log p n := by
          rw [Nat.le_log_iff_pow_le hp.one_lt (by omega)]
          simpa using hIoc.2
        omega
      rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem]
      have htail : ∑ j ∈ (Finset.Ico 1 b).erase 1,
          ((n / p ^ j) / 2 + (n / p ^ j) / 3 + (n / p ^ j) / 7 +
            (n / p ^ j) / 43 + (n / p ^ j) / 1806) ≤
          ∑ j ∈ (Finset.Ico 1 b).erase 1, n / p ^ j :=
        Finset.sum_le_sum fun j _ => hg_le (n / p ^ j)
      have hm_lo : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hIoc.2)
      have hm_hi : n / p < 1806 := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        have : n / 1806 < p := hIoc.1
        have : n < 1806 * p := by
          by_contra hge
          have hle : 1806 * p ≤ n := by omega
          have : p ≤ n / 1806 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
          omega
        linarith
      have hhead : 1 + ((n / p ^ 1) / 2 + (n / p ^ 1) / 3 + (n / p ^ 1) / 7 +
          (n / p ^ 1) / 43 + (n / p ^ 1) / 1806) ≤ n / p ^ 1 := by
        rw [pow_one]; omega
      omega
    · simp only [hmem, ↓reduceIte, zero_add]
      exact Finset.sum_le_sum fun j _ => hg_le (n / p ^ j)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Elementary binomial lower bound `(1 + x)^N ≥ 1 + N * x + N * (N - 1) / 2 * x^2` for `x ≥ 0`. -/
private lemma one_add_pow_ge_quad {x : ℚ} (hx : 0 ≤ x) (N : ℕ) :
    1 + (N : ℚ) * x + ((N.choose 2 : ℕ) : ℚ) * x ^ 2 ≤ (1 + x) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ (1 + x) N, Nat.choose_succ_succ]
    have hch1 : N.choose 1 = N := Nat.choose_one_right N
    rw [hch1]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℚ) ≤ 1 + x)
    have hnonneg : 0 ≤ ((N.choose 2 : ℕ) : ℚ) * x ^ 3 := by positivity
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

private lemma prime_le_of_dvd_factorial {p n : ℕ} (hp : p.Prime) (hdvd : p ∣ n.factorial) :
    p ≤ n := by
  induction n with
  | zero => exact absurd hdvd hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact Nat.le_succ_of_le (ih h2)

private lemma three_le_1001_div_1000_pow : (3 : ℚ) ≤ ((1001 : ℚ) / 1000) ^ 1806 := by
  have hq := one_add_pow_ge_quad (x := (1 : ℚ) / 1000) (by norm_num) 1806
  have hch : (1806 : ℕ).choose 2 = 1629915 := by norm_num [Nat.choose_two_right]
  rw [hch] at hq
  have hval : (3 : ℚ) ≤ 1 + (1806 : ℚ) * (1 / 1000) + (1629915 : ℚ) * (1 / 1000) ^ 2 := by
    norm_num
  have h1001 : (1 : ℚ) + 1 / 1000 = 1001 / 1000 := by norm_num
  rw [h1001] at hq
  exact le_trans hval hq

private lemma pow_109_100_42_le : ((109 : ℚ) / 100) ^ 42 ≤ 188 / 5 := by
  have h7 : ((109 : ℚ) / 100) ^ 7 ≤ 183 / 100 := by norm_num
  have h6 : ((183 : ℚ) / 100) ^ 6 ≤ 188 / 5 := by norm_num
  calc ((109 : ℚ) / 100) ^ 42 = (((109 : ℚ) / 100) ^ 7) ^ 6 := by rw [← pow_mul]
    _ ≤ ((183 : ℚ) / 100) ^ 6 := pow_le_pow_left₀ (by positivity) h7 6
    _ ≤ 188 / 5 := h6

private lemma pow_99_100_mul_lt_one {n : ℕ} (hn : 2100 ≤ n) :
    ((99 : ℚ) / 100) ^ n * 226000000 < 1 := by
  have h99_10 : ((99 : ℚ) / 100) ^ 10 ≤ 10 / 11 := by norm_num
  have h10_10 : ((10 : ℚ) / 11) ^ 10 ≤ 2 / 5 := by norm_num
  have h2_7 : ((2 : ℚ) / 5) ^ 7 ≤ 164 / 100000 := by norm_num
  have h2_21 : ((2 : ℚ) / 5) ^ 21 ≤ ((164 : ℚ) / 100000) ^ 3 := by
    calc ((2 : ℚ) / 5) ^ 21 = (((2 : ℚ) / 5) ^ 7) ^ 3 := by rw [← pow_mul]
      _ ≤ ((164 : ℚ) / 100000) ^ 3 := pow_le_pow_left₀ (by positivity) h2_7 3
  have h2100 : ((99 : ℚ) / 100) ^ 2100 ≤ ((2 : ℚ) / 5) ^ 21 := by
    calc ((99 : ℚ) / 100) ^ 2100
        = ((((99 : ℚ) / 100) ^ 10) ^ 10) ^ 21 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (((10 : ℚ) / 11) ^ 10) ^ 21 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h99_10 10) 21
      _ ≤ ((2 : ℚ) / 5) ^ 21 := pow_le_pow_left₀ (by positivity) h10_10 21
  have hmono : ((99 : ℚ) / 100) ^ n ≤ ((99 : ℚ) / 100) ^ 2100 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  calc ((99 : ℚ) / 100) ^ n * 226000000
      ≤ ((164 : ℚ) / 100000) ^ 3 * 226000000 :=
        mul_le_mul_of_nonneg_right (le_trans (le_trans hmono h2100) h2_21) (by norm_num)
    _ < 1 := by norm_num

private lemma sylvester_interval_prod_nat_bound (n : ℕ) :
    (∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p) *
      903 ^ (n / 2) * 602 ^ (n / 3) * 258 ^ (n / 7) * 42 ^ (n / 43) ≤ 24 * 1807 ^ n := by
  set P := ∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p
  set F := (n / 2).factorial * (n / 3).factorial * (n / 7).factorial *
      (n / 43).factorial * (n / 1806).factorial
  have h2le : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h3le : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
  have h7le : 7 * (n / 7) ≤ n := Nat.mul_div_le n 7
  have h43le : 43 * (n / 43) ≤ n := Nat.mul_div_le n 43
  have h1806le : 1806 * (n / 1806) ≤ n := Nat.mul_div_le n 1806
  have h2ge : n ≤ 2 * (n / 2) + 1 := by have := Nat.div_add_mod n 2; have := Nat.mod_lt n (by decide : 0 < 2); omega
  have h3ge : n ≤ 3 * (n / 3) + 2 := by have := Nat.div_add_mod n 3; have := Nat.mod_lt n (by decide : 0 < 3); omega
  have h7ge : n ≤ 7 * (n / 7) + 6 := by have := Nat.div_add_mod n 7; have := Nat.mod_lt n (by decide : 0 < 7); omega
  have h43ge : n ≤ 43 * (n / 43) + 42 := by have := Nat.div_add_mod n 43; have := Nat.mod_lt n (by decide : 0 < 43); omega
  have h1806ge : n ≤ 1806 * (n / 1806) + 1805 := by
    have := Nat.div_add_mod n 1806; have := Nat.mod_lt n (by decide : 0 < 1806); omega
  have hsum_le : n / 2 + n / 3 + n / 7 + n / 43 + n / 1806 ≤ n := by linarith
  have hsum_ge : n ≤ n / 2 + n / 3 + n / 7 + n / 43 + n / 1806 + 4 := by linarith
  set r := n - (n / 2 + n / 3 + n / 7 + n / 43 + n / 1806)
  have hr_sum : n / 2 + n / 3 + n / 7 + n / 43 + n / 1806 + r = n := Nat.add_sub_of_le hsum_le
  have hr_le : r ≤ 4 := Nat.sub_le_of_le_add (by linarith)
  have hr_fact : r.factorial ≤ 24 := by
    have h4 : ∀ k : ℕ, k ≤ 4 → k.factorial ≤ 24 := by decide
    exact h4 r hr_le
  have hP_le_fact : P * F ≤ n.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos n) (sylvester_primes_mul_factorials_dvd n)
  have hmult := sylvester_multinomial_bound (n := n) (a1 := n / 2) (a2 := n / 3)
    (a3 := n / 7) (a4 := n / 43) (a5 := n / 1806) (r := r) hr_sum
  have hF_pos : 0 < F := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hF_pos
  calc P * 903 ^ (n / 2) * 602 ^ (n / 3) * 258 ^ (n / 7) * 42 ^ (n / 43) * F
      = P * F * (903 ^ (n / 2) * 602 ^ (n / 3) * 258 ^ (n / 7) * 42 ^ (n / 43)) := by ring
    _ ≤ n.factorial * (903 ^ (n / 2) * 602 ^ (n / 3) * 258 ^ (n / 7) * 42 ^ (n / 43)) :=
        Nat.mul_le_mul_right _ hP_le_fact
    _ = n.factorial * 903 ^ (n / 2) * 602 ^ (n / 3) * 258 ^ (n / 7) * 42 ^ (n / 43) := by ring
    _ ≤ F * r.factorial * 1807 ^ n := hmult
    _ ≤ F * 24 * 1807 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left F hr_fact)
    _ = 24 * 1807 ^ n * F := by ring

private lemma sylvester_pow_prod_lb (n : ℕ) :
    ((1218947 : ℚ) / 2000) ^ n ≤
      ((226000000 : ℚ) / 24) *
        ((903 : ℚ) ^ (n / 2) * (602 : ℚ) ^ (n / 3) * (258 : ℚ) ^ (n / 7) * (42 : ℚ) ^ (n / 43)) := by
  have h1 : (30 : ℚ) ^ n ≤ 30 * (903 : ℚ) ^ (n / 2) := by
    have hbase : (30 : ℚ) ^ 2 ≤ 903 := by norm_num
    have hpow : (30 : ℚ) ^ (2 * (n / 2)) ≤ (903 : ℚ) ^ (n / 2) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hbase (n / 2)
    calc (30 : ℚ) ^ n ≤ (30 : ℚ) ^ (2 * (n / 2) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 30 * (30 : ℚ) ^ (2 * (n / 2)) := by rw [pow_succ, mul_comm]
      _ ≤ 30 * (903 : ℚ) ^ (n / 2) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  have h2 : ((211 : ℚ) / 25) ^ n ≤ ((211 : ℚ) / 25) ^ 2 * (602 : ℚ) ^ (n / 3) := by
    have hbase : ((211 : ℚ) / 25) ^ 3 ≤ 602 := by norm_num
    have hpow : ((211 : ℚ) / 25) ^ (3 * (n / 3)) ≤ (602 : ℚ) ^ (n / 3) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hbase (n / 3)
    calc ((211 : ℚ) / 25) ^ n ≤ ((211 : ℚ) / 25) ^ (3 * (n / 3) + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((211 : ℚ) / 25) ^ 2 * ((211 : ℚ) / 25) ^ (3 * (n / 3)) := by rw [pow_add, mul_comm]
      _ ≤ ((211 : ℚ) / 25) ^ 2 * (602 : ℚ) ^ (n / 3) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  have h3 : ((53 : ℚ) / 24) ^ n ≤ ((53 : ℚ) / 24) ^ 6 * (258 : ℚ) ^ (n / 7) := by
    have hbase : ((53 : ℚ) / 24) ^ 7 ≤ 258 := by norm_num
    have hpow : ((53 : ℚ) / 24) ^ (7 * (n / 7)) ≤ (258 : ℚ) ^ (n / 7) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hbase (n / 7)
    calc ((53 : ℚ) / 24) ^ n ≤ ((53 : ℚ) / 24) ^ (7 * (n / 7) + 6) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((53 : ℚ) / 24) ^ 6 * ((53 : ℚ) / 24) ^ (7 * (n / 7)) := by rw [pow_add, mul_comm]
      _ ≤ ((53 : ℚ) / 24) ^ 6 * (258 : ℚ) ^ (n / 7) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  have h4 : ((109 : ℚ) / 100) ^ n ≤ (188 / 5) * (42 : ℚ) ^ (n / 43) := by
    have hbase : ((109 : ℚ) / 100) ^ 43 ≤ 42 := by
      calc ((109 : ℚ) / 100) ^ 43 = ((109 : ℚ) / 100) ^ 42 * (109 / 100) := by rw [pow_succ]
        _ ≤ (188 / 5) * (109 / 100) := mul_le_mul_of_nonneg_right pow_109_100_42_le (by norm_num)
        _ ≤ 42 := by norm_num
    have hpow : ((109 : ℚ) / 100) ^ (43 * (n / 43)) ≤ (42 : ℚ) ^ (n / 43) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hbase (n / 43)
    calc ((109 : ℚ) / 100) ^ n ≤ ((109 : ℚ) / 100) ^ (43 * (n / 43) + 42) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((109 : ℚ) / 100) ^ 42 * ((109 : ℚ) / 100) ^ (43 * (n / 43)) := by rw [pow_add, mul_comm]
      _ ≤ (188 / 5) * (42 : ℚ) ^ (n / 43) :=
          mul_le_mul pow_109_100_42_le hpow (by positivity) (by norm_num)
  have hmul12 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hmul123 := mul_le_mul hmul12 h3 (by positivity) (by positivity)
  have hmul1234 := mul_le_mul hmul123 h4 (by positivity) (by positivity)
  have hbase_eq : ((1218947 : ℚ) / 2000) = 30 * (211 / 25) * (53 / 24) * (109 / 100) := by norm_num
  have hconst_le : (30 : ℚ) * (211 / 25) ^ 2 * (53 / 24) ^ 6 * (188 / 5) ≤ (226000000 : ℚ) / 24 := by
    norm_num
  calc ((1218947 : ℚ) / 2000) ^ n
      = (30 : ℚ) ^ n * ((211 : ℚ) / 25) ^ n * ((53 : ℚ) / 24) ^ n * ((109 : ℚ) / 100) ^ n := by
        rw [hbase_eq, mul_pow, mul_pow, mul_pow]
    _ ≤ 30 * (903 : ℚ) ^ (n / 2) * (((211 : ℚ) / 25) ^ 2 * (602 : ℚ) ^ (n / 3)) *
          (((53 : ℚ) / 24) ^ 6 * (258 : ℚ) ^ (n / 7)) * ((188 / 5) * (42 : ℚ) ^ (n / 43)) := hmul1234
    _ = ((30 : ℚ) * (211 / 25) ^ 2 * (53 / 24) ^ 6 * (188 / 5)) *
          ((903 : ℚ) ^ (n / 2) * (602 : ℚ) ^ (n / 3) * (258 : ℚ) ^ (n / 7) * (42 : ℚ) ^ (n / 43)) := by
        ring
    _ ≤ ((226000000 : ℚ) / 24) *
          ((903 : ℚ) ^ (n / 2) * (602 : ℚ) ^ (n / 3) * (258 : ℚ) ^ (n / 7) * (42 : ℚ) ^ (n / 43)) :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)

/-- Analytic Sylvester-Hanson step: for every `n ≥ 2100`,
`3 ^ (n / 1806) * ∏_{n / 1806 < p ≤ n} p < 3 ^ n`. -/
private lemma sylvester_inductive_step {n : ℕ} (hn : 2100 ≤ n) :
    3 ^ (n / 1806) * (∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p) < 3 ^ n := by
  set P := ∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p
  suffices hQ : ((3 ^ (n / 1806) * P : ℕ) : ℚ) < ((3 ^ n : ℕ) : ℚ) by exact_mod_cast hQ
  have hP_Q : (P : ℚ) * (903 : ℚ) ^ (n / 2) * (602 : ℚ) ^ (n / 3) *
      (258 : ℚ) ^ (n / 7) * (42 : ℚ) ^ (n / 43) ≤ 24 * (1807 : ℚ) ^ n := by
    exact_mod_cast sylvester_interval_prod_nat_bound n
  have h5 : (3 : ℚ) ^ (n / 1806) ≤ ((1001 : ℚ) / 1000) ^ n := by
    calc (3 : ℚ) ^ (n / 1806) ≤ (((1001 : ℚ) / 1000) ^ 1806) ^ (n / 1806) :=
          pow_le_pow_left₀ (by norm_num) three_le_1001_div_1000_pow (n / 1806)
      _ = ((1001 : ℚ) / 1000) ^ (1806 * (n / 1806)) := by rw [← pow_mul]
      _ ≤ ((1001 : ℚ) / 1000) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hP_step : (P : ℚ) * ((1218947 : ℚ) / 2000) ^ n ≤ 226000000 * (1807 : ℚ) ^ n := by
    calc (P : ℚ) * ((1218947 : ℚ) / 2000) ^ n
        ≤ (P : ℚ) * (((226000000 : ℚ) / 24) *
            ((903 : ℚ) ^ (n / 2) * (602 : ℚ) ^ (n / 3) *
              (258 : ℚ) ^ (n / 7) * (42 : ℚ) ^ (n / 43))) :=
          mul_le_mul_of_nonneg_left (sylvester_pow_prod_lb n) (Nat.cast_nonneg P)
      _ = ((226000000 : ℚ) / 24) * ((P : ℚ) * (903 : ℚ) ^ (n / 2) * (602 : ℚ) ^ (n / 3) *
            (258 : ℚ) ^ (n / 7) * (42 : ℚ) ^ (n / 43)) := by ring
      _ ≤ ((226000000 : ℚ) / 24) * (24 * (1807 : ℚ) ^ n) :=
          mul_le_mul_of_nonneg_left hP_Q (by norm_num)
      _ = 226000000 * (1807 : ℚ) ^ n := by ring
  have h3P : (3 : ℚ) ^ (n / 1806) * (P : ℚ) * ((1218947 : ℚ) / 2000) ^ n ≤
      226000000 * (((1001 : ℚ) / 1000) * 1807) ^ n := by
    calc (3 : ℚ) ^ (n / 1806) * (P : ℚ) * ((1218947 : ℚ) / 2000) ^ n
        = (3 : ℚ) ^ (n / 1806) * ((P : ℚ) * ((1218947 : ℚ) / 2000) ^ n) := by ring
      _ ≤ ((1001 : ℚ) / 1000) ^ n * (226000000 * (1807 : ℚ) ^ n) :=
          mul_le_mul h5 hP_step (by positivity) (by positivity)
      _ = 226000000 * (((1001 : ℚ) / 1000) * 1807) ^ n := by rw [mul_pow]; ring
  have hrho : ((1001 : ℚ) / 1000 * 1807) / (((1218947 : ℚ) / 2000) * 3) ≤ 99 / 100 := by norm_num
  have hmain_lt : 226000000 * (((1001 : ℚ) / 1000) * 1807) ^ n <
      (3 : ℚ) ^ n * ((1218947 : ℚ) / 2000) ^ n := by
    have hdiv_le : (((1001 : ℚ) / 1000 * 1807) / (((1218947 : ℚ) / 2000) * 3)) ^ n ≤
        ((99 : ℚ) / 100) ^ n :=
      pow_le_pow_left₀ (by positivity) hrho n
    have hC_lt : 226000000 * (((1001 : ℚ) / 1000 * 1807) / (((1218947 : ℚ) / 2000) * 3)) ^ n < 1 := by
      calc 226000000 * (((1001 : ℚ) / 1000 * 1807) / (((1218947 : ℚ) / 2000) * 3)) ^ n
          ≤ 226000000 * ((99 : ℚ) / 100) ^ n := mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ = ((99 : ℚ) / 100) ^ n * 226000000 := by ring
        _ < 1 := pow_99_100_mul_lt_one hn
    have hden_pos : (0 : ℚ) < (((1218947 : ℚ) / 2000) * 3) ^ n := by positivity
    rw [div_pow, mul_div_assoc', div_lt_one hden_pos] at hC_lt
    calc 226000000 * (((1001 : ℚ) / 1000) * 1807) ^ n
        < (((1218947 : ℚ) / 2000) * 3) ^ n := hC_lt
      _ = (3 : ℚ) ^ n * ((1218947 : ℚ) / 2000) ^ n := by rw [mul_pow, mul_comm]
  have hfin : (3 : ℚ) ^ (n / 1806) * (P : ℚ) * ((1218947 : ℚ) / 2000) ^ n <
      (3 : ℚ) ^ n * ((1218947 : ℚ) / 2000) ^ n :=
    lt_of_le_of_lt h3P hmain_lt
  have hfin' : (3 : ℚ) ^ (n / 1806) * (P : ℚ) < (3 : ℚ) ^ n :=
    lt_of_mul_lt_mul_right hfin (by positivity)
  simpa [Nat.cast_mul, Nat.cast_pow] using hfin'

/-- Upper-bound prime filter using the 14 primes `≤ 43`: every prime `p` passes `isCandPrime p`. -/
private def smallPrimes14 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isCandPrime (k : ℕ) : Bool :=
  decide (2 ≤ k) && (smallPrimes14.contains k || smallPrimes14.all fun q => decide (k % q ≠ 0))

private lemma smallPrimes14_prime : ∀ q ∈ smallPrimes14, q.Prime := by
  intro q hq
  simp only [smallPrimes14, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma isCandPrime_of_prime {p : ℕ} (hp : p.Prime) : isCandPrime p = true := by
  simp only [isCandPrime, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.contains_eq_mem, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  by_cases hmem : p ∈ smallPrimes14
  · exact Or.inl (by simp [hmem])
  · right
    intro q hq
    have hqP : q.Prime := smallPrimes14_prime q hq
    intro hmod
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hp).mp hdvd
    exact hmem (heq ▸ hq)

private def candPrimorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => if isCandPrime (n + 1) then candPrimorial n * (n + 1) else candPrimorial n

private lemma primorial_le_candPrimorial (n : ℕ) : primorial n ≤ candPrimorial n := by
  induction n with
  | zero => simp [primorial, candPrimorial]
  | succ n ih =>
    rw [candPrimorial]
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    unfold primorial
    rw [hsplit, Finset.filter_insert]
    by_cases hp : (n + 1).Prime
    · simp only [hp, ↓reduceIte, isCandPrime_of_prime hp]
      rw [Finset.prod_insert (by simp)]
      have : (n + 1) * primorial n ≤ (n + 1) * candPrimorial n := Nat.mul_le_mul_left _ ih
      simpa [primorial, mul_comm] using this
    · simp only [hp, ↓reduceIte]
      split_ifs
      · exact le_trans ih (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      · exact ih

private def checkCandInner (cur acc pow3 : ℕ) : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => some (cur, acc, pow3)
  | steps + 1 =>
    let nxt := cur + 1
    let acc' := if isCandPrime nxt then acc * nxt else acc
    let pow3' := pow3 * 3
    if acc' < pow3' then checkCandInner nxt acc' pow3' steps else none

private def checkCandOuter (cur acc pow3 : ℕ) : ℕ → Bool
  | 0 => true
  | blocks + 1 =>
    match checkCandInner cur acc pow3 50 with
    | none => false
    | some (cur', acc', pow3') => checkCandOuter cur' acc' pow3' blocks

private lemma checkCandInner_sound :
    ∀ (steps cur : ℕ) (res : ℕ × ℕ × ℕ),
      checkCandInner cur (candPrimorial cur) (3 ^ cur) steps = some res →
      res = (cur + steps, candPrimorial (cur + steps), 3 ^ (cur + steps)) ∧
      ∀ k : ℕ, cur < k → k ≤ cur + steps → candPrimorial k < 3 ^ k := by
  intro steps
  induction steps with
  | zero =>
    intro cur res h
    simp only [checkCandInner, Option.some.injEq] at h
    exact ⟨h.symm, fun k h1 h2 => by omega⟩
  | succ steps ih =>
    intro cur res h
    simp only [checkCandInner] at h
    have hacc : (if isCandPrime (cur + 1) then candPrimorial cur * (cur + 1)
        else candPrimorial cur) = candPrimorial (cur + 1) := rfl
    have hpow : 3 ^ cur * 3 = 3 ^ (cur + 1) := (pow_succ 3 cur).symm
    rw [hacc, hpow] at h
    split_ifs at h with hlt
    obtain ⟨hres, hbound⟩ := ih (cur + 1) res h
    have hadd : cur + 1 + steps = cur + (steps + 1) := by omega
    rw [hadd] at hres
    refine ⟨hres, fun k h1 h2 => ?_⟩
    by_cases hk : k = cur + 1
    · subst hk; exact hlt
    · exact hbound k (by omega) (by omega)

private lemma checkCandOuter_sound :
    ∀ (blocks cur : ℕ),
      checkCandOuter cur (candPrimorial cur) (3 ^ cur) blocks = true →
      ∀ k : ℕ, cur < k → k ≤ cur + 50 * blocks → candPrimorial k < 3 ^ k := by
  intro blocks
  induction blocks with
  | zero => intro cur _ k h1 h2; omega
  | succ blocks ih =>
    intro cur hchk k h1 h2
    simp only [checkCandOuter] at hchk
    cases hinner : checkCandInner cur (candPrimorial cur) (3 ^ cur) 50 with
    | none => rw [hinner] at hchk; simp at hchk
    | some res =>
      rw [hinner] at hchk
      obtain ⟨hres, hfirst⟩ := checkCandInner_sound 50 cur res hinner
      subst hres
      by_cases hk : k ≤ cur + 50
      · exact hfirst k h1 hk
      · exact ih (cur + 50) hchk k (by omega) (by omega)

private lemma checkCandOuter_42 : checkCandOuter 0 1 1 42 = true := by
  decide

private lemma primorial_lt_three_pow_le_2100 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2100) :
    primorial n < 3 ^ n :=
  lt_of_le_of_lt (primorial_le_candPrimorial n)
    (checkCandOuter_sound 42 0 checkCandOuter_42 n (by omega) (by omega))

/-- **Theorem 2.2(2) (Sylvester-Hanson Primorial Bound):**
For every integer `n ≥ 1`, `primorial n = ∏_{p ≤ n} p < 3 ^ n`. -/
theorem theorem_2_2_primorial_lt_three_pow : ∀ n : ℕ, 1 ≤ n → primorial n < 3 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hle : n ≤ 2100
    · exact primorial_lt_three_pow_le_2100 hn1 hle
    · have hge : 2100 ≤ n := by omega
      have hq_pos : 1 ≤ n / 1806 := by omega
      have hq_lt : n / 1806 < n := by omega
      have hlow : primorial (n / 1806) < 3 ^ (n / 1806) := ih (n / 1806) hq_lt hq_pos
      have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
          (Finset.Icc 1 (n / 1806)).filter Nat.Prime ∪
          (Finset.Ioc (n / 1806) n).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hle_q : p ≤ n / 1806
          · exact Or.inl ⟨⟨h1, hle_q⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, by omega⟩, hp⟩
          · exact ⟨⟨by omega, h2⟩, hp⟩
      have hdisj : Disjoint ((Finset.Icc 1 (n / 1806)).filter Nat.Prime)
          ((Finset.Ioc (n / 1806) n).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        omega
      have hprod_eq : primorial n =
          primorial (n / 1806) * ∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p := by
        unfold primorial
        rw [hsplit, Finset.prod_union hdisj]
      rw [hprod_eq]
      have hhi_pos : 0 < ∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
      calc primorial (n / 1806) * ∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p
          < 3 ^ (n / 1806) * ∏ p ∈ (Finset.Ioc (n / 1806) n).filter Nat.Prime, p :=
            Nat.mul_lt_mul_of_pos_right hlow hhi_pos
        _ < 3 ^ n := sylvester_inductive_step hge

/-! ### 3. Theorem 2.2(3): Effective Weak-ABC Cutoff for `n! + u^2 = m^2` -/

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

/-- Explicit zero-hidden-constant Overholt-Dąbrowski cutoff `N_ABC(u, K_num, p_eps, q_eps)`. -/
def weakABCCutoff (u K_num p_eps q_eps : ℕ) : ℕ :=
  let d := q_eps - p_eps
  let e1 := (4 * (q_eps + p_eps) + d - 1) / d
  let e2 := (8 * q_eps + d - 1) / d
  max u (max 2 (2 * 3 ^ e1 * (u * K_num) ^ e2))

/-- Elementary half-range factorial lower bound: `(n / 2 + 1) ^ n ≤ (n!) ^ 2`. -/
theorem half_succ_pow_le_factorial_sq (n : ℕ) :
    (n / 2 + 1) ^ n ≤ n.factorial ^ 2 := by
  have hfact_eq : n.factorial = ∏ j ∈ Finset.Icc 1 n, j := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp), ← ih, Nat.factorial_succ]
  have hsub : Finset.Ioc (n / 2) n ⊆ Finset.Icc 1 n := by
    intro j hj; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢; omega
  have hprod_ge : (n / 2 + 1) ^ (n - n / 2) ≤ n.factorial := by
    rw [hfact_eq]
    calc (n / 2 + 1) ^ (n - n / 2)
        = ∏ _j ∈ Finset.Ioc (n / 2) n, (n / 2 + 1) := by
          rw [Finset.prod_const, Nat.card_Ioc]
      _ ≤ ∏ j ∈ Finset.Ioc (n / 2) n, j :=
          Finset.prod_le_prod fun j hj => by
            simp only [Finset.mem_Ioc] at hj; omega
      _ ≤ ∏ j ∈ Finset.Icc 1 n, j :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun j hj _ => by
            simp only [Finset.mem_Icc] at hj; omega
  calc (n / 2 + 1) ^ n
      ≤ (n / 2 + 1) ^ (2 * (n - n / 2)) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    _ = ((n / 2 + 1) ^ (n - n / 2)) ^ 2 := by rw [mul_comm, pow_mul]
    _ ≤ n.factorial ^ 2 := Nat.pow_le_pow_left hprod_ge 2

/-- **Theorem 2.2(3) (Effective Weak-ABC Cutoff for `n! + u^2 = m^2`):**
Under `WeakABC K_num K_den p_eps q_eps` (with `1 ≤ p_eps < q_eps` and `u, K_num, K_den ≥ 1`),
every solution `(n, m)` to `n! + u^2 = m^2` satisfies `n < weakABCCutoff u K_num p_eps q_eps`. -/
theorem theorem_2_2_effective_weak_abc_cutoff
    {u K_num K_den p_eps q_eps : ℕ}
    (hu : 1 ≤ u) (hKn : 1 ≤ K_num) (hKd : 1 ≤ K_den)
    (hp1 : 1 ≤ p_eps) (hpq : p_eps < q_eps)
    (hABC : WeakABC K_num K_den p_eps q_eps)
    {n m : ℕ} (hsol : n.factorial + u ^ 2 = m ^ 2) :
    n < weakABCCutoff u K_num p_eps q_eps := by
  by_contra hge
  have hn_ge : weakABCCutoff u K_num p_eps q_eps ≤ n := by omega
  set d := q_eps - p_eps
  have hd : 1 ≤ d := by omega
  set e1 := (4 * (q_eps + p_eps) + d - 1) / d
  set e2 := (8 * q_eps + d - 1) / d
  have hnu : u ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
  have hnbig : 2 * 3 ^ e1 * (u * K_num) ^ e2 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
  have hn1 : 1 ≤ n := by omega
  have hm_pos : 0 < m := by
    have : 0 < m ^ 2 := by rw [← hsol]; positivity
    exact Nat.pos_of_ne_zero (by intro h0; subst h0; simp at this)
  -- Reduce to coprime triple (a', b', c') by dividing by g = gcd(n!, u^2)
  set g := Nat.gcd n.factorial (u ^ 2)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n)
  have hg_dvd_f : g ∣ n.factorial := Nat.gcd_dvd_left _ _
  have hg_dvd_u : g ∣ u ^ 2 := Nat.gcd_dvd_right _ _
  have hg_dvd_m : g ∣ m ^ 2 := hsol ▸ dvd_add hg_dvd_f hg_dvd_u
  have hg_le : g ≤ u ^ 2 := Nat.le_of_dvd (by positivity) hg_dvd_u
  set a' := n.factorial / g
  set b' := u ^ 2 / g
  set c' := m ^ 2 / g
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hg_dvd_f) hg_pos
  have hb'_pos : 0 < b' := Nat.div_pos hg_le hg_pos
  have habc' : a' + b' = c' := by
    have h1 := Nat.mul_div_cancel' hg_dvd_f
    have h2 := Nat.mul_div_cancel' hg_dvd_u
    have h3 := Nat.mul_div_cancel' hg_dvd_m
    have hmul : g * (a' + b') = g * c' := by rw [mul_add, h1, h2, h3, hsol]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have habc_ineq := hABC a' b' c' ha'_pos hb'_pos habc' hcop'
  -- Bound rad(a' * b' * c') < m * 3 ^ n
  have hrad_ab : radical (a' * b') ≤ primorial n := by
    refine radical_le_primorial_of_primeFactors_le fun p hp => ?_
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ a' * b' := Nat.dvd_of_mem_primeFactors hp
    rcases hpP.dvd_mul.mp hpdvd with hpa | hpb
    · have hpf : p ∣ n.factorial := dvd_trans hpa (Nat.div_dvd_of_dvd hg_dvd_f)
      exact prime_le_of_dvd_factorial hpP hpf
    · have hpu2 : p ∣ u ^ 2 := dvd_trans hpb (Nat.div_dvd_of_dvd hg_dvd_u)
      have hpu : p ∣ u := hpP.dvd_of_dvd_pow hpu2
      exact le_trans (Nat.le_of_dvd (by omega) hpu) hnu
  have hrad_c : radical c' ≤ m := by
    have hc'_dvd : c' ∣ m ^ 2 := Nat.div_dvd_of_dvd hg_dvd_m
    have hc'_pos : 0 < c' := by omega
    have hsub : c'.primeFactors ⊆ (m ^ 2).primeFactors :=
      Nat.primeFactors_mono hc'_dvd (by positivity)
    calc radical c' ≤ radical (m ^ 2) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun _p hp _ =>
            (Nat.prime_of_mem_primeFactors hp).one_le
      _ = radical m := radical_pow_eq (by decide)
      _ ≤ m := radical_le_self hm_pos
  have hrad_lt : radical (a' * b' * c') < m * 3 ^ n := by
    have hprim := theorem_2_2_primorial_lt_three_pow n hn1
    calc radical (a' * b' * c')
        ≤ radical (a' * b') * radical c' :=
          radical_mul_le (Nat.ne_of_gt (mul_pos ha'_pos hb'_pos)) (by omega)
      _ ≤ primorial n * m := Nat.mul_le_mul hrad_ab hrad_c
      _ < 3 ^ n * m := Nat.mul_lt_mul_of_pos_right hprim hm_pos
      _ = m * 3 ^ n := mul_comm _ _
  -- Deduce m ^ d < u ^ (2 * q_eps) * K_num ^ q_eps * 3 ^ ((q_eps + p_eps) * n)
  have hm2_le : m ^ 2 ≤ u ^ 2 * (K_den * c') := by
    have hmc : m ^ 2 = g * c' := (Nat.mul_div_cancel' hg_dvd_m).symm
    calc m ^ 2 = g * c' := hmc
      _ ≤ u ^ 2 * c' := Nat.mul_le_mul_right c' hg_le
      _ ≤ u ^ 2 * (K_den * c') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left c' (by omega))
  have hm_pow_lt : m ^ (2 * q_eps) <
      u ^ (2 * q_eps) * K_num ^ q_eps * (m * 3 ^ n) ^ (q_eps + p_eps) := by
    have hrad_pow : radical (a' * b' * c') ^ (q_eps + p_eps) < (m * 3 ^ n) ^ (q_eps + p_eps) :=
      Nat.pow_lt_pow_left hrad_lt (by omega)
    calc m ^ (2 * q_eps) = (m ^ 2) ^ q_eps := by rw [pow_mul]
      _ ≤ (u ^ 2 * (K_den * c')) ^ q_eps := Nat.pow_le_pow_left hm2_le q_eps
      _ = u ^ (2 * q_eps) * (K_den * c') ^ q_eps := by rw [mul_pow, ← pow_mul]
      _ < u ^ (2 * q_eps) * (K_num ^ q_eps * radical (a' * b' * c') ^ (q_eps + p_eps)) :=
          Nat.mul_lt_mul_of_pos_left habc_ineq (by positivity)
      _ < u ^ (2 * q_eps) * (K_num ^ q_eps * (m * 3 ^ n) ^ (q_eps + p_eps)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hrad_pow (by positivity))
            (by positivity)
      _ = u ^ (2 * q_eps) * K_num ^ q_eps * (m * 3 ^ n) ^ (q_eps + p_eps) := by ring
  have hmd_lt : m ^ d < u ^ (2 * q_eps) * K_num ^ q_eps * 3 ^ ((q_eps + p_eps) * n) := by
    have hsplit_exp : 2 * q_eps = (q_eps + p_eps) + d := by omega
    have hm_split : m ^ (2 * q_eps) = m ^ (q_eps + p_eps) * m ^ d := by
      rw [← pow_add, hsplit_exp]
    rw [hm_split, mul_pow, ← pow_mul, mul_comm n (q_eps + p_eps)] at hm_pow_lt
    have hrew : m ^ (q_eps + p_eps) * m ^ d <
        m ^ (q_eps + p_eps) * (u ^ (2 * q_eps) * K_num ^ q_eps * 3 ^ ((q_eps + p_eps) * n)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hrew
  -- Raise to 4th power and compare with (n / 2 + 1) ^ (n * d) ≤ (n!) ^ (2 * d) < m ^ (4 * d)
  have hfact_lt : n.factorial ^ (2 * d) <
      u ^ (8 * q_eps) * K_num ^ (4 * q_eps) * 3 ^ (4 * (q_eps + p_eps) * n) := by
    have hf_lt_m2 : n.factorial < m ^ 2 := by omega
    calc n.factorial ^ (2 * d) < (m ^ 2) ^ (2 * d) := Nat.pow_lt_pow_left hf_lt_m2 (by omega)
      _ = (m ^ d) ^ 4 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ < (u ^ (2 * q_eps) * K_num ^ q_eps * 3 ^ ((q_eps + p_eps) * n)) ^ 4 :=
          Nat.pow_lt_pow_left hmd_lt (by decide)
      _ = u ^ (8 * q_eps) * K_num ^ (4 * q_eps) * 3 ^ (4 * (q_eps + p_eps) * n) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1
          · congr 1 <;> congr 1 <;> ring
          · congr 1; ring
  have hceil1 : 4 * (q_eps + p_eps) ≤ e1 * d := by
    have hmod : d * e1 + (4 * (q_eps + p_eps) + d - 1) % d = 4 * (q_eps + p_eps) + d - 1 :=
      Nat.div_add_mod (4 * (q_eps + p_eps) + d - 1) d
    have hlt := Nat.mod_lt (4 * (q_eps + p_eps) + d - 1) (by omega : 0 < d)
    have hcomm : e1 * d = d * e1 := mul_comm e1 d
    omega
  have hceil2 : 8 * q_eps ≤ e2 * d := by
    have hmod : d * e2 + (8 * q_eps + d - 1) % d = 8 * q_eps + d - 1 :=
      Nat.div_add_mod (8 * q_eps + d - 1) d
    have hlt := Nat.mod_lt (8 * q_eps + d - 1) (by omega : 0 < d)
    have hcomm : e2 * d = d * e2 := mul_comm e2 d
    omega
  have hhalf_gt : 3 ^ e1 * (u * K_num) ^ e2 < n / 2 + 1 := by
    have hnbig' : 2 * (3 ^ e1 * (u * K_num) ^ e2) ≤ n := by linarith
    omega
  have hfact_ge : u ^ (8 * q_eps) * K_num ^ (4 * q_eps) * 3 ^ (4 * (q_eps + p_eps) * n) ≤
      n.factorial ^ (2 * d) := by
    have hstep1 : (3 ^ e1 * (u * K_num) ^ e2) ^ (n * d) ≤ n.factorial ^ (2 * d) := by
      calc (3 ^ e1 * (u * K_num) ^ e2) ^ (n * d)
          ≤ (n / 2 + 1) ^ (n * d) := Nat.pow_le_pow_left (le_of_lt hhalf_gt) (n * d)
        _ = ((n / 2 + 1) ^ n) ^ d := by rw [pow_mul]
        _ ≤ (n.factorial ^ 2) ^ d := Nat.pow_le_pow_left (half_succ_pow_le_factorial_sq n) d
        _ = n.factorial ^ (2 * d) := by rw [← pow_mul]
    have hstep2 : u ^ (8 * q_eps) * K_num ^ (4 * q_eps) * 3 ^ (4 * (q_eps + p_eps) * n) ≤
        (3 ^ e1 * (u * K_num) ^ e2) ^ (n * d) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]
      have h3le : 3 ^ (4 * (q_eps + p_eps) * n) ≤ 3 ^ (e1 * (n * d)) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have : 4 * (q_eps + p_eps) * n ≤ e1 * d * n := Nat.mul_le_mul_right n hceil1
        linarith
      have huK_exp : 8 * q_eps ≤ e2 * (n * d) := by
        have h1 : e2 * d ≤ e2 * (n * d) := by
          have : d ≤ n * d := Nat.le_mul_of_pos_left d (by omega)
          exact Nat.mul_le_mul_left e2 this
        omega
      have hule : u ^ (8 * q_eps) ≤ u ^ (e2 * (n * d)) := Nat.pow_le_pow_right hu huK_exp
      have hKle : K_num ^ (4 * q_eps) ≤ K_num ^ (e2 * (n * d)) :=
        Nat.pow_le_pow_right hKn (by omega)
      have hmul12 := Nat.mul_le_mul hule hKle
      have hmul123 := Nat.mul_le_mul hmul12 h3le
      linarith
    exact le_trans hstep2 hstep1
  omega

/-! ### 4. Theorem 2.3: Unconditional Stirling Crossover & Reyssat-Quality ABC Barrier -/

/-- Exact Reyssat ABC record triple `(2, 3^10 * 109, 23^5)` satisfies `c^3 < rad(abc)^5` (`q < 5/3`). -/
theorem theorem_2_3_reyssat_below_five_thirds :
    2 + 3 ^ 10 * 109 = 23 ^ 5 ∧
    Nat.Coprime 2 (3 ^ 10 * 109) ∧
    (23 ^ 5 : ℕ) ^ 3 < (2 * 3 * 109 * 23 : ℕ) ^ 5 ∧
    23 ^ 15 < 15042 ^ 5 := by
  decide

/-- Exact radical computation for Reyssat's ABC triple `(2, 3^10 * 109, 23^5)`:
`radical (2 * (3^10 * 109) * 23^5) = 15042`. -/
theorem theorem_2_3_reyssat_radical_eq :
    radical (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042 := by
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp109 : Nat.Prime 109 := by norm_num
  unfold radical
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 3 (by decide),
    Nat.primeFactors_pow 23 (by decide),
    hp2.primeFactors, hp3.primeFactors, hp109.primeFactors, hp23.primeFactors]
  decide

/-- Exact Reyssat ABC triple inequality expressed directly via `radical`:
`(23^5)^3 < radical (2 * (3^10 * 109) * 23^5) ^ 5`. -/
theorem theorem_2_3_reyssat_radical_below_five_thirds :
    2 + 3 ^ 10 * 109 = 23 ^ 5 ∧
    Nat.Coprime 2 (3 ^ 10 * 109) ∧
    (23 ^ 5 : ℕ) ^ 3 < radical (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 5 := by
  refine ⟨by norm_num, by decide, ?_⟩
  rw [theorem_2_3_reyssat_radical_eq]
  norm_num

/-- Elementary exponential upper bound `exp x ≤ (1 - x)⁻¹` for `x < 1`. -/
private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < 1 - x := by linarith
  have hinv := (one_div_le_one_div (Real.exp_pos (-x)) hpos).mpr h1
  simpa [one_div, Real.exp_neg] using hinv

/-- Unconditional pure-kernel base crossover: `59049 ^ 160505 < 160505!`, proved cleanly via
Mathlib's Stirling lower bound `Stirling.le_factorial_stirling` without computing `160505!`. -/
theorem factorial_gt_59049_pow_base : 59049 ^ 160505 < (160505 : ℕ).factorial := by
  suffices hR : ((59049 : ℝ) ^ 160505) < ((160505 : ℕ).factorial : ℝ) by exact_mod_cast hR
  have hstirl := Stirling.le_factorial_stirling 160505
  have he_lt : Real.exp 1 < (27182818286 : ℝ) / 10 ^ 10 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    exact this
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- Step 1: 981 < √(2 * π * 160505)
  have hsqrt : (981 : ℝ) < Real.sqrt (2 * Real.pi * 160505) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  -- Step 2: (59049 * exp 1 / 160505) ^ 160505 < exp (683 / 100)
  set y : ℝ := (59049 * ((27182818286 : ℝ) / 10 ^ 10) - 160505) / 160505
  have hratio_lt : (59049 : ℝ) * Real.exp 1 / 160505 < Real.exp y := by
    have h1 : (59049 : ℝ) * Real.exp 1 / 160505 < 1 + y := by
      simp only [y]
      have hdiv : 1 + (59049 * ((27182818286 : ℝ) / 10 ^ 10) - 160505) / 160505 =
          59049 * ((27182818286 : ℝ) / 10 ^ 10) / 160505 := by ring
      rw [hdiv]
      linarith
    exact lt_of_lt_of_le h1 (by linarith [Real.add_one_le_exp y])
  have hny_le : (160505 : ℝ) * y ≤ 683 / 100 := by
    simp only [y]; norm_num
  have hpow_lt_exp : ((59049 : ℝ) * Real.exp 1 / 160505) ^ 160505 < Real.exp (683 / 100) := by
    calc ((59049 : ℝ) * Real.exp 1 / 160505) ^ 160505
        < (Real.exp y) ^ 160505 := pow_lt_pow_left₀ hratio_lt (by positivity) (by decide)
      _ = Real.exp ((160505 : ℕ) * y) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (683 / 100) := Real.exp_le_exp.mpr (by simpa using hny_le)
  -- Step 3: exp (683 / 100) = (exp 1)^6 * (exp (83/800))^8 < 981
  have hexp_lt_981 : Real.exp (683 / 100) < 981 := by
    have hsplit : Real.exp (683 / 100) = (Real.exp 1) ^ 6 * (Real.exp (83 / 800)) ^ 8 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; norm_num
    have hpart1 : (Real.exp 1) ^ 6 < ((27182818286 : ℝ) / 10 ^ 10) ^ 6 :=
      pow_lt_pow_left₀ he_lt (le_of_lt he_pos) (by decide)
    have hpart2 : (Real.exp (83 / 800)) ^ 8 ≤ ((800 : ℝ) / 717) ^ 8 := by
      have h1 := exp_le_inv_one_sub (x := (83 : ℝ) / 800) (by norm_num)
      have h2 : (1 - (83 : ℝ) / 800)⁻¹ = 800 / 717 := by norm_num
      rw [h2] at h1
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 8
    have hprod_lt : ((27182818286 : ℝ) / 10 ^ 10) ^ 6 * ((800 : ℝ) / 717) ^ 8 < 981 := by
      norm_num
    rw [hsplit]
    have h1 := mul_lt_mul_of_pos_right hpart1 (by positivity : (0 : ℝ) < (Real.exp (83 / 800)) ^ 8)
    have h2 := mul_le_mul_of_nonneg_left hpart2
      (by positivity : (0 : ℝ) ≤ ((27182818286 : ℝ) / 10 ^ 10) ^ 6)
    linarith
  have hratio_pow_lt : ((59049 : ℝ) * Real.exp 1 / 160505) ^ 160505 <
      Real.sqrt (2 * Real.pi * 160505) :=
    lt_trans (lt_trans hpow_lt_exp hexp_lt_981) hsqrt
  have hpos_rhs : (0 : ℝ) < ((160505 : ℝ) / Real.exp 1) ^ 160505 := by positivity
  have hmul := mul_lt_mul_of_pos_right hratio_pow_lt hpos_rhs
  have hlhs_eq : ((59049 : ℝ) * Real.exp 1 / 160505) ^ 160505 *
      ((160505 : ℝ) / Real.exp 1) ^ 160505 = (59049 : ℝ) ^ 160505 := by
    rw [← mul_pow]
    congr 1
    field_simp [ne_of_gt he_pos]
  rw [hlhs_eq] at hmul
  simp only [Nat.cast_ofNat] at hstirl
  exact lt_of_lt_of_le hmul hstirl

/-- Unconditional pure-kernel minimality side of the Stirling crossover:
`160504! < 59049 ^ 160504`, proved via `Stirling.stirlingSeq'_antitone` without computing `160504!`. -/
theorem factorial_lt_59049_pow_pred : (160504 : ℕ).factorial < 59049 ^ 160504 := by
  suffices hR : ((160504 : ℕ).factorial : ℝ) < ((59049 : ℝ) ^ 160504) by exact_mod_cast hR
  have hstirl : Stirling.stirlingSeq 160504 ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (show (0 : ℕ) ≤ 160503 by decide)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hstirl
  simp only [Nat.cast_ofNat] at hstirl
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hden_pos : (0 : ℝ) < Real.sqrt (2 * 160504) * (160504 / Real.exp 1) ^ 160504 := by
    positivity
  have hfact_le : ((160504 : ℕ).factorial : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * 160504) * (160504 / Real.exp 1) ^ 160504) :=
    (div_le_iff₀ hden_pos).mp hstirl
  have hsqrt_cancel :
      (Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * 160504) =
        Real.exp 1 * Real.sqrt 160504 := by
    have h2 : Real.sqrt (2 * (160504 : ℝ)) = Real.sqrt 2 * Real.sqrt 160504 :=
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) (160504 : ℝ)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [h2]
    field_simp [hne]
  have hfact_le' : ((160504 : ℕ).factorial : ℝ) ≤
      (Real.exp 1 * Real.sqrt 160504) * ((160504 : ℝ) / Real.exp 1) ^ 160504 := by
    calc ((160504 : ℕ).factorial : ℝ)
        ≤ (Real.exp 1 / Real.sqrt 2) *
            (Real.sqrt (2 * 160504) * (160504 / Real.exp 1) ^ 160504) := hfact_le
      _ = ((Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * 160504)) *
            ((160504 : ℝ) / Real.exp 1) ^ 160504 := by ring
      _ = (Real.exp 1 * Real.sqrt 160504) * ((160504 : ℝ) / Real.exp 1) ^ 160504 := by
            rw [hsqrt_cancel]
  -- Step 1: exp 1 * √160504 < 1203
  have hsqrt_lt : Real.sqrt 160504 < 401 := by
    have hsq : (Real.sqrt 160504) ^ 2 = 160504 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 160504 := Real.sqrt_nonneg _
    nlinarith
  have hpref_lt : Real.exp 1 * Real.sqrt 160504 < 1203 := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h1 := mul_lt_mul_of_pos_right he3 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 160504))
    have h2 := mul_lt_mul_of_pos_left hsqrt_lt (by norm_num : (0 : ℝ) < 3)
    linarith
  -- Step 2: 1203 < exp (78 / 10)
  have he_gt : (27182818283 : ℝ) / 10 ^ 10 < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    exact this
  have h1203_lt_exp : (1203 : ℝ) < Real.exp (78 / 10) := by
    have hsplit : Real.exp (78 / 10) = (Real.exp 1) ^ 7 * Real.exp (8 / 10) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; norm_num
    have he27 : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) he_gt
    have hpow7 : ((27 : ℝ) / 10) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ he27 (by norm_num) (by decide)
    have hrem : (18 : ℝ) / 10 ≤ Real.exp (8 / 10) := by
      have := Real.add_one_le_exp ((8 : ℝ) / 10)
      linarith
    have hnum : (1203 : ℝ) < ((27 : ℝ) / 10) ^ 7 * ((18 : ℝ) / 10) := by norm_num
    rw [hsplit]
    have h1 := mul_lt_mul_of_pos_right hpow7 (by norm_num : (0 : ℝ) < 18 / 10)
    have h2 := mul_le_mul_of_nonneg_left hrem (le_of_lt (pow_pos he_pos 7))
    linarith
  -- Step 3: exp (78 / 10) < (59049 * exp 1 / 160504) ^ 160504
  set z : ℝ := 78 / (10 * 160504)
  have hexpz_lt : Real.exp z < (59049 : ℝ) * Real.exp 1 / 160504 := by
    have h1 : Real.exp z ≤ (1 - z)⁻¹ := exp_le_inv_one_sub (by simp only [z]; norm_num)
    have h2 : (1 - z)⁻¹ < 59049 * ((27182818283 : ℝ) / 10 ^ 10) / 160504 := by
      simp only [z]; norm_num
    have h3 : 59049 * ((27182818283 : ℝ) / 10 ^ 10) / 160504 <
        (59049 : ℝ) * Real.exp 1 / 160504 := by
      linarith
    exact lt_of_le_of_lt h1 (lt_trans h2 h3)
  have hexp_lt_pow : Real.exp (78 / 10) < ((59049 : ℝ) * Real.exp 1 / 160504) ^ 160504 := by
    have hnz : ((160504 : ℕ) : ℝ) * z = 78 / 10 := by simp only [z]; norm_num
    calc Real.exp (78 / 10) = Real.exp (((160504 : ℕ) : ℝ) * z) := by rw [hnz]
      _ = (Real.exp z) ^ 160504 := Real.exp_nat_mul z 160504
      _ < ((59049 : ℝ) * Real.exp 1 / 160504) ^ 160504 :=
          pow_lt_pow_left₀ hexpz_lt (le_of_lt (Real.exp_pos z)) (by decide)
  have hpref_lt_pow :
      Real.exp 1 * Real.sqrt 160504 < ((59049 : ℝ) * Real.exp 1 / 160504) ^ 160504 :=
    lt_trans (lt_trans hpref_lt h1203_lt_exp) hexp_lt_pow
  have hpos_rhs : (0 : ℝ) < ((160504 : ℝ) / Real.exp 1) ^ 160504 := by positivity
  have hmul := mul_lt_mul_of_pos_right hpref_lt_pow hpos_rhs
  have hrhs_eq : ((59049 : ℝ) * Real.exp 1 / 160504) ^ 160504 *
      ((160504 : ℝ) / Real.exp 1) ^ 160504 = (59049 : ℝ) ^ 160504 := by
    rw [← mul_pow]
    congr 1
    field_simp [ne_of_gt he_pos]
  rw [hrhs_eq] at hmul
  exact lt_of_le_of_lt hfact_le' hmul

/-- Unconditional factorial crossover for ALL `n ≥ 160505`: `59049 ^ n < n!`, i.e.,
`3 ^ (10 * n) < n!`. -/
theorem factorial_gt_three_pow_ten_mul {n : ℕ} (hn : 160505 ≤ n) :
    3 ^ (10 * n) < n.factorial := by
  have h59 : 59049 ^ n < n.factorial := by
    induction n, hn using Nat.le_induction with
    | base => exact factorial_gt_59049_pow_base
    | succ k hk ih =>
      rw [pow_succ, Nat.factorial_succ, mul_comm (k + 1)]
      have hlt : 59049 < k + 1 := by omega
      exact Nat.mul_lt_mul'' ih hlt
  have hpow : 3 ^ (10 * n) = 59049 ^ n := by
    rw [pow_mul]
    norm_num
  rwa [hpow]

/-- Exact characterization of the minimal Stirling crossover `n_min = 160505`:
for every `n : ℕ`, `3 ^ (10 * n) < n!` if and only if `160505 ≤ n`. -/
theorem factorial_gt_three_pow_ten_mul_iff (n : ℕ) :
    3 ^ (10 * n) < n.factorial ↔ 160505 ≤ n := by
  constructor
  · intro hgt
    by_contra hlt
    have hle : n ≤ 160504 := by omega
    have hpow : 3 ^ (10 * n) = 59049 ^ n := by rw [pow_mul]; norm_num
    rw [hpow] at hgt
    have hle_small : ∀ k : ℕ, 1 ≤ k → k ≤ 59049 → k.factorial < 59049 ^ k := by
      intro k hk1
      induction k, hk1 using Nat.le_induction with
      | base => intro _; decide
      | succ m hm ih =>
        intro hmle
        rw [Nat.factorial_succ, pow_succ, mul_comm (59049 ^ m) 59049]
        calc (m + 1) * m.factorial ≤ 59049 * m.factorial := Nat.mul_le_mul_right _ hmle
          _ < 59049 * 59049 ^ m := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)
    have hle_mid : ∀ d : ℕ, d ≤ 160504 - 59049 →
        (160504 - d).factorial < 59049 ^ (160504 - d) := by
      intro d
      induction d with
      | zero => intro _; exact factorial_lt_59049_pow_pred
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        set k := 160504 - (d + 1)
        have hk1 : 160504 - d = k + 1 := by omega
        rw [hk1, Nat.factorial_succ, pow_succ, mul_comm (59049 ^ k) 59049] at hprev
        have hstep : 59049 * k.factorial < 59049 * 59049 ^ k := by
          have hkge : 59049 ≤ k + 1 := by omega
          exact lt_of_le_of_lt (Nat.mul_le_mul_right k.factorial hkge) hprev
        exact Nat.lt_of_mul_lt_mul_left hstep
    by_cases hn0 : n = 0
    · subst hn0; simp at hgt
    · by_cases hn59 : n ≤ 59049
      · have := hle_small n (by omega) hn59; omega
      · have hd : 160504 - n ≤ 160504 - 59049 := by omega
        have hmid := hle_mid (160504 - n) hd
        have heq : 160504 - (160504 - n) = n := by omega
        rw [heq] at hmid
        omega
  · exact factorial_gt_three_pow_ten_mul

/-- Open problem: no Brocard-Ramanujan solution `n! + 1 = m^2` exists with `n ≥ 160505`. -/
def BrocardNoSolutionGe160505 : Prop :=
  ∀ n m : ℕ, 160505 ≤ n → ¬ IsBrownPair n m

/-- **Theorem 2.3 (Part 1 — Unconditional Reyssat-Quality ABC Barrier for `n ≥ 160505`):**
Every integer solution `(n, m)` to `n! + 1 = m^2` with `n ≥ 160505` defines a coprime ABC
triple `(a, b, c) = (n!, 1, m^2)` satisfying `rad(a * b * c) ^ 5 < c ^ 3` (`q > 5/3 > q_Reyssat`). -/
theorem theorem_2_3_reyssat_barrier_of_ge {n m : ℕ} (hn : 160505 ≤ n)
    (hsol : IsBrownPair n m) :
    Nat.Coprime n.factorial 1 ∧
    radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 := by
  refine ⟨Nat.coprime_one_right _, ?_⟩
  have hfact := factorial_gt_three_pow_ten_mul hn
  have hm_sq : 3 ^ (10 * n) < m ^ 2 := by
    unfold IsBrownPair at hsol; omega
  have hm_gt : 3 ^ (5 * n) < m := by
    by_contra hle
    have h1 : m ^ 2 ≤ (3 ^ (5 * n)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← pow_mul, show 5 * n * 2 = 10 * n by omega] at h1
    omega
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm_gt
  have hrad_f : radical n.factorial ≤ primorial n := by
    refine radical_le_primorial_of_primeFactors_le fun p hp => ?_
    exact prime_le_of_dvd_factorial (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hrad_m2 : radical (m ^ 2) ≤ m := by
    rw [radical_pow_eq (by decide)]
    exact radical_le_self hm_pos
  have hrad_lt : radical (n.factorial * 1 * m ^ 2) < 3 ^ n * m := by
    rw [mul_one]
    have hprim := theorem_2_2_primorial_lt_three_pow n (by omega)
    calc radical (n.factorial * m ^ 2)
        ≤ radical n.factorial * radical (m ^ 2) :=
          radical_mul_le (Nat.factorial_ne_zero n) (by positivity)
      _ ≤ primorial n * m := Nat.mul_le_mul hrad_f hrad_m2
      _ < 3 ^ n * m := Nat.mul_lt_mul_of_pos_right hprim hm_pos
  calc radical (n.factorial * 1 * m ^ 2) ^ 5
      < (3 ^ n * m) ^ 5 := Nat.pow_lt_pow_left hrad_lt (by decide)
    _ = 3 ^ (5 * n) * m ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm n 5]
    _ < m * m ^ 5 := Nat.mul_lt_mul_of_pos_right hm_gt (by positivity)
    _ = (m ^ 2) ^ 3 := by ring

/-- Predicate asserting that no Brocard-Ramanujan solution exists in `lo < n ≤ hi`. -/
def NoBrownInInterval (lo hi : ℕ) : Prop :=
  ∀ n m : ℕ, lo < n → n ≤ hi → ¬ IsBrownPair n m

/-- Open problem (Brocard's conjecture given sieve exclusion on `(7, 160504]`):
if no Brown pair exists in `7 < n ≤ 160504`, then none exists for any `n > 7`. -/
def BrocardConjectureGivenSieve : Prop :=
  NoBrownInInterval 7 160504 → ∀ n m : ℕ, 7 < n → ¬ IsBrownPair n m

/-- Predicate asserting that no Brocard-Ramanujan solution exists in `7 < n ≤ N`
(discharged in pure-kernel Lean 4 for `N = 161000` by `no_brown_solutions_8_to_161000`). -/
def NoBrownInRange (N : ℕ) : Prop :=
  NoBrownInInterval 7 N

/-- **Theorem 2.3 (Part 2 — Full Reyssat-Quality Barrier Given QR Sieve Exclusion up to `160504`):**
Combined with `NoBrownInInterval 7 N` for any `N ≥ 160504` (in particular `N = 161000`), every
hypothetical fourth Brown pair `(n, m)` with `n > 7` satisfies `160505 ≤ n` and
`rad(n! * 1 * m^2)^5 < (m^2)^3`. -/
theorem theorem_2_3_of_noBrownInInterval {N : ℕ} (hN : 160504 ≤ N)
    (hsieve : NoBrownInInterval 7 N)
    {n m : ℕ} (hn7 : 7 < n) (hsol : IsBrownPair n m) :
    160505 ≤ n ∧ radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 := by
  have hn_ge : 160505 ≤ n := by
    by_contra hlt
    exact hsieve n m hn7 (by omega) hsol
  exact ⟨hn_ge, (theorem_2_3_reyssat_barrier_of_ge hn_ge hsol).2⟩

/-- Alias of `theorem_2_3_of_noBrownInInterval` stated via `NoBrownInRange`. -/
theorem theorem_2_3_of_noBrownInRange {N : ℕ} (hN : 160504 ≤ N) (hsieve : NoBrownInRange N)
    {n m : ℕ} (hn7 : 7 < n) (hsol : IsBrownPair n m) :
    160505 ≤ n ∧ radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 :=
  theorem_2_3_of_noBrownInInterval hN hsieve hn7 hsol

/-! ### 5. Theorem 3.1: Universal Local Hasse-Minkowski Solubility Below `n` -/

/-- Elementary Hensel lifting modulo `2 ^ e`: if `a ≡ 1 [MOD 8]`, then `a` is a square modulo `2 ^ e`
for EVERY `e : ℕ`. -/
theorem hensel_sq_mod_two_pow {a : ℕ} (ha : a ≡ 1 [MOD 8]) :
    ∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ a [MOD 2 ^ e] := by
  have hstrong : ∀ k : ℕ, ∃ m : ℕ, Odd m ∧ m ^ 2 ≡ a [MOD 2 ^ (k + 3)] := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, odd_one, by simpa [Nat.ModEq] using ha.symm⟩
    | succ k ih =>
      rcases ih with ⟨m, hm_odd, hm_mod⟩
      have hdvd : (2 ^ (k + 3) : ℤ) ∣ ((m ^ 2 : ℕ) : ℤ) - (a : ℤ) :=
        (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm_mod.symm))
      rcases hdvd with ⟨q, hq⟩
      by_cases hq_even : Even q
      · rcases hq_even with ⟨t, ht⟩
        refine ⟨m, hm_odd, ?_⟩
        rw [← Int.natCast_modEq_iff]
        symm
        rw [Int.modEq_iff_dvd]
        refine ⟨t, ?_⟩
        rw [hq, ht, pow_succ]
        push_cast; ring
      · rw [Int.not_even_iff_odd] at hq_even
        rcases hq_even with ⟨t, ht⟩
        rcases hm_odd with ⟨u, hu⟩
        refine ⟨m + 2 ^ (k + 2), ⟨u + 2 ^ (k + 1), by rw [hu, pow_succ]; ring⟩, ?_⟩
        rw [← Int.natCast_modEq_iff]
        symm
        rw [Int.modEq_iff_dvd]
        refine ⟨t + (u : ℤ) + 1 + ((2 ^ k : ℕ) : ℤ), ?_⟩
        have hsq : (((m + 2 ^ (k + 2)) ^ 2 : ℕ) : ℤ) - (a : ℤ) =
            (((m ^ 2 : ℕ) : ℤ) - (a : ℤ)) + 2 * (m : ℤ) * ((2 ^ (k + 2) : ℕ) : ℤ) +
              ((2 ^ (k + 2) : ℕ) : ℤ) ^ 2 := by push_cast; ring
        rw [hsq, hq, ht, hu]
        push_cast
        have h1 : (2 : ℤ) ^ (k + 3) = 2 * (2 : ℤ) ^ (k + 2) := by rw [pow_succ]; ring
        have h2 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by
          rw [pow_succ, pow_succ]; ring
        have h3 : (2 : ℤ) ^ (k + 4) = 2 * (2 : ℤ) ^ (k + 3) := by rw [pow_succ]; ring
        rw [h3, h1, h2]
        ring
  intro e
  by_cases he : e ≤ 3
  · obtain ⟨m, _, hm⟩ := hstrong 0
    exact ⟨m, hm.of_dvd (Nat.pow_dvd_pow 2 he)⟩
  · obtain ⟨m, _, hm⟩ := hstrong (e - 3)
    have hsub : e - 3 + 3 = e := by omega
    rw [hsub] at hm
    exact ⟨m, hm⟩

/-- Elementary Hensel lifting modulo `p ^ e` for an odd prime `p`: if `a ≡ 1 [MOD p]`, then
`a` is a square modulo `p ^ e` for EVERY `e : ℕ`. -/
theorem hensel_sq_mod_odd_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≡ 1 [MOD p]) : ∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ a [MOD p ^ e] := by
  have : Fact p.Prime := ⟨hp⟩
  have hstrong : ∀ k : ℕ, ∃ m : ℕ, Nat.Coprime m p ∧ m ^ 2 ≡ a [MOD p ^ (k + 1)] := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, Nat.coprime_one_left p, by simpa using ha.symm⟩
    | succ k ih =>
      rcases ih with ⟨m, hm_cop, hm_mod⟩
      have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (a : ℤ) - ((m ^ 2 : ℕ) : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm_mod)
      rcases hdvd with ⟨q, hq⟩
      have h2m_ne : ((2 * m : ℕ) : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        intro hdiv
        rcases hp.dvd_mul.mp hdiv with h2 | hm
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        · exact hp.not_dvd_one (hm_cop.gcd_eq_one ▸ Nat.dvd_gcd hm dvd_rfl)
      set tZ : ZMod p := (q : ZMod p) * ((2 * m : ℕ) : ZMod p)⁻¹
      set t : ℕ := tZ.val
      have ht_mod : ((2 * m * t : ℕ) : ZMod p) = (q : ZMod p) := by
        have htv : (t : ZMod p) = tZ := ZMod.natCast_zmod_val tZ
        rw [Nat.cast_mul, htv]
        simp only [tZ]
        rw [mul_left_comm, mul_inv_cancel₀ h2m_ne, mul_one]
      have hp_dvd : (p : ℤ) ∣ (q : ℤ) - ((2 * m * t : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_sub, Int.cast_natCast, ht_mod, sub_self]
      rcases hp_dvd with ⟨w, hw⟩
      refine ⟨m + t * p ^ (k + 1), ?_, ?_⟩
      · have hm' : m + t * p ^ (k + 1) ≡ m [MOD p] := by
          have hdvd_p : p ∣ t * p ^ (k + 1) :=
            dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero k)) t
          rcases hdvd_p with ⟨z, hz⟩
          rw [Nat.ModEq, hz, Nat.add_mul_mod_self_left]
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm', ← Nat.gcd_rec, Nat.gcd_comm]
        exact hm_cop
      · rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
        refine ⟨w - ((t ^ 2 * p ^ k : ℕ) : ℤ), ?_⟩
        have hdiff : (a : ℤ) - (((m + t * p ^ (k + 1)) ^ 2 : ℕ) : ℤ) =
            ((a : ℤ) - ((m ^ 2 : ℕ) : ℤ)) -
              ((2 * m * t : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) -
              ((t ^ 2 : ℕ) : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) ^ 2 := by
          push_cast; ring
        rw [hdiff, hq]
        have hqw : (q : ℤ) - ((2 * m * t : ℕ) : ℤ) = (p : ℤ) * w := hw
        have hq' : (q : ℤ) = ((2 * m * t : ℕ) : ℤ) + (p : ℤ) * w := by linarith
        rw [hq']
        have hp2_eq : ((p ^ (k + 1) : ℕ) : ℤ) ^ 2 =
            ((p ^ (k + 2) : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) := by
          push_cast; rw [← pow_mul, ← pow_add]; congr 1; omega
        have hp_succ : ((p ^ (k + 2) : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) * (p : ℤ) := by
          push_cast; rw [pow_succ]
        rw [hp2_eq, hp_succ]
        push_cast; ring
  intro e
  cases e with
  | zero => exact ⟨1, by rw [pow_zero]; exact Nat.modEq_one⟩
  | succ k =>
    obtain ⟨m, _, hm⟩ := hstrong k
    exact ⟨m, hm⟩

/-- **Theorem 3.1 (Part 1 — Local Solubility in `ℝ`, `ℤ_[p]`, and `ℚ_[p]` for `p ≤ n`, `n ≥ 4`):**
For every `n ≥ 4`:
1. `n! + 1` is a square in `ℝ`.
2. `n! + 1 ≡ 1 [MOD 8]`.
3. For every prime `p ≤ n` (including `p = 2`), `n! + 1` is a square in `ℤ_[p]` and in `ℚ_[p]`. -/
theorem theorem_3_1_padic_and_real_solubility {n : ℕ} (hn : 4 ≤ n) :
    IsSquare ((n.factorial + 1 : ℕ) : ℝ) ∧
    (n.factorial + 1 ≡ 1 [MOD 8]) ∧
    (∀ p : ℕ, [Fact p.Prime] → p ≤ n →
      IsSquare ((n.factorial + 1 : ℕ) : ℤ_[p]) ∧ IsSquare ((n.factorial + 1 : ℕ) : ℚ_[p])) := by
  have h8 : 8 ∣ n.factorial := dvd_trans (by decide : 8 ∣ (4 : ℕ).factorial)
    (Nat.factorial_dvd_factorial hn)
  have hmod8 : n.factorial + 1 ≡ 1 [MOD 8] := by
    rcases h8 with ⟨k, hk⟩
    rw [Nat.ModEq, hk, Nat.mul_add_mod]
  refine ⟨⟨Real.sqrt ((n.factorial + 1 : ℕ) : ℝ),
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm⟩, hmod8, ?_⟩
  intro p hp hpn
  have hpP : p.Prime := hp.out
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C ((n.factorial + 1 : ℕ) : ℤ_[p])
  have hF1 : F.aeval (1 : ℤ_[p]) = -((n.factorial : ℕ) : ℤ_[p]) := by
    simp [F]
  have hdF1 : F.derivative.aeval (1 : ℤ_[p]) = (2 : ℤ_[p]) := by
    have hd : F.derivative = Polynomial.C (2 : ℤ_[p]) * Polynomial.X := by
      simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow]
    rw [hd]
    simp
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hF1, hdF1, norm_neg]
    by_cases hp2 : p = 2
    · subst hp2
      have hle : ‖((n.factorial : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) :=
        PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast h8)
      have h2norm : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
        simpa using (PadicInt.norm_p (p := 2))
      have hcast : ((n.factorial : ℕ) : ℤ_[2]) = ((n.factorial : ℤ) : ℤ_[2]) := by simp
      rw [hcast, h2norm]
      have hnum : ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) < ((2 : ℝ)⁻¹) ^ 2 := by norm_num
      exact lt_of_le_of_lt hle hnum
    · have hndvd2 : ¬ p ∣ 2 := fun hdvd =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp hdvd)
      have h2norm : ‖((2 : ℕ) : ℤ_[p])‖ = 1 :=
        PadicInt.norm_natCast_eq_one_iff.mpr (hpP.coprime_iff_not_dvd.mpr hndvd2)
      have hpdvd : p ∣ n.factorial := Nat.dvd_factorial hpP.pos hpn
      have hfnorm : ‖((n.factorial : ℕ) : ℤ_[p])‖ < 1 :=
        PadicInt.norm_natCast_lt_one_iff.mpr hpdvd
      have h2eq : (2 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) := by norm_num
      rw [h2eq, h2norm, one_pow]
      exact hfnorm
  obtain ⟨z, hz, _, _, _⟩ := hensels_lemma hnorm
  have hzsq : z ^ 2 = ((n.factorial + 1 : ℕ) : ℤ_[p]) := by
    simp [F] at hz
    push_cast
    exact sub_eq_zero.mp hz
  refine ⟨⟨z, by rw [← sq]; exact hzsq.symm⟩, ⟨(z : ℚ_[p]), ?_⟩⟩
  have hcast := congrArg ( algebraMap ℤ_[p] ℚ_[p] ) hzsq
  simpa [sq] using hcast.symm

/-- **Theorem 3.1 (Part 2 — Universal Modular Solubility for Every Prime Power `p^e` (`p ≤ n`)
and Every Composite Modulus `M` Supported on Primes `≤ n`):** -/
theorem theorem_3_1_universal_local_solubility {n : ℕ} (hn : 4 ≤ n) :
    (∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD 2 ^ e]) ∧
    (∀ p : ℕ, p.Prime → p ≤ n → ∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD p ^ e]) ∧
    (∀ M : ℕ, 0 < M → (∀ p ∈ M.primeFactors, p ≤ n) →
      ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD M]) := by
  have h8 : 8 ∣ n.factorial := dvd_trans (by decide : 8 ∣ (4 : ℕ).factorial)
    (Nat.factorial_dvd_factorial hn)
  have hmod8 : n.factorial + 1 ≡ 1 [MOD 8] := by
    rcases h8 with ⟨k, hk⟩
    rw [Nat.ModEq, hk, Nat.mul_add_mod]
  have h2pow : ∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD 2 ^ e] :=
    hensel_sq_mod_two_pow hmod8
  have hppow : ∀ p : ℕ, p.Prime → p ≤ n → ∀ e : ℕ, ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD p ^ e] := by
    intro p hp hpn e
    by_cases hp2 : p = 2
    · subst hp2; exact h2pow e
    · have hpdvd : p ∣ n.factorial := Nat.dvd_factorial hp.pos hpn
      have hmodp : n.factorial + 1 ≡ 1 [MOD p] := by
        rcases hpdvd with ⟨k, hk⟩
        rw [Nat.ModEq, hk, Nat.mul_add_mod]
      exact hensel_sq_mod_odd_prime_pow hp hp2 hmodp e
  refine ⟨h2pow, hppow, ?_⟩
  intro M hM hMprimes
  -- CRT induction over S ⊆ M.primeFactors on ∏ p ∈ S, p ^ (M.factorization p)
  have hcrt : ∀ S : Finset ℕ, S ⊆ M.primeFactors →
      ∃ m : ℕ, m ^ 2 ≡ n.factorial + 1 [MOD ∏ p ∈ S, p ^ M.factorization p] := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨1, by rw [Finset.prod_empty]; exact Nat.modEq_one⟩
    | @insert q S hq ih =>
      intro hsub
      have hqM : q ∈ M.primeFactors := hsub (Finset.mem_insert_self q S)
      have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqM
      have hqn : q ≤ n := hMprimes q hqM
      obtain ⟨m1, hm1⟩ := hppow q hqP hqn (M.factorization q)
      obtain ⟨m2, hm2⟩ := ih fun p hp => hsub (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (q ^ M.factorization q) (∏ p ∈ S, p ^ M.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hp))
        have hpne : p ≠ q := fun h => hq (h ▸ hp)
        have hqp : Nat.Coprime q p :=
          hqP.coprime_iff_not_dvd.mpr fun hdvd =>
            hpne ((Nat.prime_dvd_prime_iff_eq hqP hpP).mp hdvd).symm
        exact (hqp.pow_left _).pow_right _
      let cr := Nat.chineseRemainder hcop m1 m2
      refine ⟨cr.1, ?_⟩
      rw [Finset.prod_insert hq]
      have hc1 : cr.1 ^ 2 ≡ n.factorial + 1 [MOD q ^ M.factorization q] :=
        (cr.2.1.pow 2).trans hm1
      have hc2 : cr.1 ^ 2 ≡ n.factorial + 1 [MOD ∏ p ∈ S, p ^ M.factorization p] :=
        (cr.2.2.pow 2).trans hm2
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc1, hc2⟩
  have hfac := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hM)
  rw [Finsupp.prod] at hfac
  rw [← hfac]
  exact hcrt M.primeFactors Subset.rfl

end BrocardFactorial
