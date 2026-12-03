/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic

/-!
# Theorem 1.2: All-`r` Mod-8 2-Adic Laurent Denominator Trichotomy (`BrocardFactorial.LaurentTrichotomy`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Constructs `laurentTrunc r ∈ ℚ[X]` (the unique monic degree-`r` Laurent square-root truncation
of `brocardPolyQ (2 * r)` for `r ≥ 1`, with product convention `A_0 = 1, D(0) = 1` at `r = 0`)
and proves the exact all-`r` mod-8 2-adic denominator trichotomy (Theorem 1.2):

* `r ≡ 0 (mod 4)` (`k = 8s`):     `laurentDenom r = 1` (`laurentTrunc (4 * s) ∈ ℤ[X]`),
* `r ≡ 2 (mod 4)` (`k = 8s + 4`): `laurentDenom r = 2 ^ padicValNat 2 (r / 2).factorial`,
* `r ≡ 1 (mod 2)` (`k = 4m + 2`): `laurentDenom r = 2 ^ (2 * r - binDigitSum r)`.
-/

@[expose] public section

open Finset

namespace BrocardFactorial

/-! ### 1. Binary Digit Sum & 2-Adic Factorial Valuation Helpers -/

/-- Binary digit sum (popcount) `s₂(n)` of a natural number `n`. -/
def binDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

private lemma list_sum_le_ofDigits_two (l : List ℕ) :
    l.sum ≤ Nat.ofDigits 2 l := by
  induction l with
  | nil => simp
  | cons d t ih =>
    simp only [List.sum_cons, Nat.ofDigits_cons]
    omega

theorem binDigitSum_le (n : ℕ) : binDigitSum n ≤ n := by
  unfold binDigitSum
  calc (Nat.digits 2 n).sum ≤ Nat.ofDigits 2 (Nat.digits 2 n) :=
        list_sum_le_ofDigits_two (Nat.digits 2 n)
    _ = n := Nat.ofDigits_digits 2 n

/-- Legendre's 2-adic factorial valuation identity `v₂(n!) = n - s₂(n)`. -/
theorem padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial = n - binDigitSum n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  simpa [binDigitSum] using h

theorem add_padicValNat_two_factorial (n : ℕ) :
    n + padicValNat 2 n.factorial = 2 * n - binDigitSum n := by
  rw [padicValNat_two_factorial]
  have hle := binDigitSum_le n
  omega

theorem padicValNat_two_factorial_mono {a b : ℕ} (h : a ≤ b) :
    padicValNat 2 a.factorial ≤ padicValNat 2 b.factorial := by
  have hdvd : a.factorial ∣ b.factorial := Nat.factorial_dvd_factorial h
  exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).mp
    (dvd_trans (pow_padicValNat_dvd (p := 2) (n := a.factorial)) hdvd)

theorem padicValNat_two_factorial_add_le (a b : ℕ) :
    padicValNat 2 a.factorial + padicValNat 2 b.factorial ≤
      padicValNat 2 (a + b).factorial := by
  have hdvd : a.factorial * b.factorial ∣ (a + b).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add a b
  have hmul : padicValNat 2 (a.factorial * b.factorial) =
      padicValNat 2 a.factorial + padicValNat 2 b.factorial :=
    padicValNat.mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)
  rw [← hmul]
  exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (a + b))).mp
    (dvd_trans (pow_padicValNat_dvd (p := 2) (n := a.factorial * b.factorial)) hdvd)

private lemma exists_odd_mul_two_pow_padicValNat_factorial (n : ℕ) :
    ∃ o : ℕ, Odd o ∧ n.factorial = 2 ^ padicValNat 2 n.factorial * o := by
  have hdvd : 2 ^ padicValNat 2 n.factorial ∣ n.factorial := pow_padicValNat_dvd
  rcases hdvd with ⟨o, ho⟩
  refine ⟨o, ?_, ho⟩
  by_contra hnotodd
  rw [Nat.not_odd_iff_even] at hnotodd
  rcases hnotodd with ⟨t, ht⟩
  have hsucc : 2 ^ (padicValNat 2 n.factorial + 1) ∣ n.factorial := by
    refine ⟨t, ?_⟩
    calc n.factorial = 2 ^ padicValNat 2 n.factorial * o := ho
      _ = 2 ^ padicValNat 2 n.factorial * (t + t) := by rw [ht]
      _ = 2 ^ (padicValNat 2 n.factorial + 1) * t := by rw [pow_succ]; ring
  have hle : padicValNat 2 n.factorial + 1 ≤ padicValNat 2 n.factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp hsucc
  omega

private lemma odd_prod_int {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ S, Odd (f i)) : Odd (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. Rational Denominator Clearing and Dyadic Exactness -/

/-- A positive natural number `d` clears the denominator of `q : ℚ` iff `d * q ∈ ℤ`. -/
def IsClearedBy (d : ℕ) (q : ℚ) : Prop :=
  ∃ c : ℤ, (d : ℚ) * q = (c : ℚ)

/-- A positive natural number `d` clears all coefficients of `P : Polynomial ℚ`. -/
def PolyClearedBy (d : ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ i : ℕ, IsClearedBy d (P.coeff i)

theorem isClearedBy_iff_den_dvd (d : ℕ) (q : ℚ) :
    IsClearedBy d q ↔ q.den ∣ d := by
  constructor
  · rintro ⟨c, hc⟩
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num q
    have hmul : (((d : ℤ) * q.num : ℤ) : ℚ) = ((c * (q.den : ℤ) : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      calc (d : ℚ) * (q.num : ℚ) = (d : ℚ) * ((q.den : ℚ) * q) := by rw [hq]
        _ = (q.den : ℚ) * ((d : ℚ) * q) := by ring
        _ = (q.den : ℚ) * (c : ℚ) := by rw [hc]
        _ = (c : ℚ) * (q.den : ℚ) := by ring
    have hint : (d : ℤ) * q.num = c * (q.den : ℤ) := Int.cast_injective hmul
    have hnat : d * q.num.natAbs = c.natAbs * q.den := by
      have := congrArg Int.natAbs hint
      simpa [Int.natAbs_mul] using this
    have hdvd_mul : q.den ∣ d * q.num.natAbs := ⟨c.natAbs, by linarith⟩
    exact (q.reduced.symm).dvd_of_dvd_mul_right hdvd_mul
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ) * q.num, ?_⟩
    have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    rw [hk]
    push_cast
    calc (q.den : ℚ) * (k : ℚ) * q = (k : ℚ) * (q * (q.den : ℚ)) := by ring
      _ = (k : ℚ) * (q.num : ℚ) := by rw [hq]

lemma rat_den_eq_two_pow_of_odd {E : ℕ} {q : ℚ} {c : ℤ} (hodd : Odd c)
    (hc : ((2 ^ E : ℕ) : ℚ) * q = (c : ℚ)) : q.den = 2 ^ E := by
  have hq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hmul : ((((2 ^ E : ℕ) : ℤ) * q.num : ℤ) : ℚ) = ((c * (q.den : ℤ) : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    calc ((2 ^ E : ℕ) : ℚ) * (q.num : ℚ) = ((2 ^ E : ℕ) : ℚ) * (q * (q.den : ℚ)) := by rw [hq]
      _ = (((2 ^ E : ℕ) : ℚ) * q) * (q.den : ℚ) := by ring
      _ = (c : ℚ) * (q.den : ℚ) := by rw [hc]
  have hint : ((2 ^ E : ℕ) : ℤ) * q.num = c * (q.den : ℤ) := Int.cast_injective hmul
  have hnat : 2 ^ E * q.num.natAbs = c.natAbs * q.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using this
  have h1 : q.den ∣ 2 ^ E :=
    (q.reduced.symm).dvd_of_dvd_mul_right ⟨c.natAbs, by linarith⟩
  have hodd_abs : Odd c.natAbs := by
    rcases hodd with ⟨t, ht⟩
    have h2 : ¬ (2 : ℤ) ∣ c := by omega
    have h2nat : ¬ 2 ∣ c.natAbs := fun hdiv => h2 (Int.ofNat_dvd_left.mpr hdiv)
    exact Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ E) c.natAbs :=
    (Nat.Coprime.symm (Nat.coprime_two_right.mpr hodd_abs)).pow_left E
  have h2 : 2 ^ E ∣ q.den :=
    hcop.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
  exact Nat.dvd_antisymm h1 h2

/-- Master dyadic lifting lemma: if `2 ^ K * q ∈ ℤ` and `o * (2 ^ E * q) = N ∈ ℤ` with `Odd o`,
then `2 ^ E * q` is itself an integer `c`, and `Odd N → Odd c`. -/
private lemma dyadic_int_of_odd_mul {E K o : ℕ} {q : ℚ} {N : ℤ}
    (ho : Odd o) (hK : IsClearedBy (2 ^ K) q)
    (hN : (o : ℚ) * (((2 ^ E : ℕ) : ℚ) * q) = (N : ℚ)) :
    ∃ c : ℤ, ((2 ^ E : ℕ) : ℚ) * q = (c : ℚ) ∧ (Odd N → Odd c) := by
  set r : ℚ := ((2 ^ E : ℕ) : ℚ) * q
  have hrK : IsClearedBy (2 ^ K) r := by
    rcases hK with ⟨a, ha⟩
    refine ⟨((2 ^ E : ℕ) : ℤ) * a, ?_⟩
    push_cast
    calc (2 : ℚ) ^ K * r = ((2 ^ E : ℕ) : ℚ) * (((2 ^ K : ℕ) : ℚ) * q) := by
          simp only [r]; push_cast; ring
      _ = ((2 ^ E : ℕ) : ℚ) * (a : ℚ) := by rw [ha]
      _ = (2 : ℚ) ^ E * (a : ℚ) := by push_cast; rfl
  have hrO : IsClearedBy o r := ⟨N, hN⟩
  have hdvd1 : r.den ∣ 2 ^ K := (isClearedBy_iff_den_dvd (2 ^ K) r).mp hrK
  have hdvd2 : r.den ∣ o := (isClearedBy_iff_den_dvd o r).mp hrO
  have hcop : Nat.Coprime (2 ^ K) o :=
    (Nat.Coprime.symm (Nat.coprime_two_right.mpr ho)).pow_left K
  have hden1 : r.den = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
  have hr_int : r = (r.num : ℚ) := by
    have hq := Rat.mul_den_eq_num r
    rw [hden1, Nat.cast_one, mul_one] at hq
    exact hq
  refine ⟨r.num, hr_int, ?_⟩
  intro hoddN
  have hmul : (((o : ℤ) * r.num : ℤ) : ℚ) = (N : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, ← hr_int]
    exact hN
  have hint : (o : ℤ) * r.num = N := Int.cast_injective hmul
  by_contra hnotodd
  rw [Int.not_odd_iff_even] at hnotodd
  rcases hnotodd with ⟨t, ht⟩
  rcases hoddN with ⟨u, hu⟩
  have h2 : 2 * ((o : ℤ) * t) = 2 * u + 1 := by
    have : (o : ℤ) * (t + t) = 2 * u + 1 := by rw [← ht, ← hu, hint]
    linarith
  omega

/-! ### 3. Catalan Binomial Identity & Integer Power Series `√(1 + 4X)` -/

private lemma succ_succ_mul_catalan (k : ℕ) :
    (k + 2) * catalan (k + 1) = (4 * k + 2) * catalan k := by
  have h1 : (k + 2) * catalan (k + 1) = (2 * (k + 1)).choose (k + 1) := by
    have := Nat.eq_mul_of_div_eq_right (k + 1).succ_dvd_centralBinom
      (catalan_eq_centralBinom_div (k + 1)).symm
    simpa [Nat.centralBinom, mul_comm] using this.symm
  have h2 : (k + 1) * catalan k = (2 * k).choose k := by
    have := Nat.eq_mul_of_div_eq_right k.succ_dvd_centralBinom
      (catalan_eq_centralBinom_div k).symm
    simpa [Nat.centralBinom, mul_comm] using this.symm
  have hstep1 : (k + 1) * (2 * k + 2).choose (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
    have hP : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
      Nat.choose_succ_succ (2 * k + 1) k
    have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k :=
      Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + 1 + k by omega)
    rw [hP, hsymm]
    ring
  have hstep2 : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
    have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k :=
      Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + 1 + k by omega)
    have hP : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
      Nat.choose_succ_succ (2 * k) k
    have hD := Nat.choose_succ_right_eq (2 * k) k
    rw [← hsymm, hP, mul_add]
    have hD' : (k + 1) * (2 * k).choose (k + 1) = k * (2 * k).choose k := by
      have : 2 * k - k = k := by omega
      rw [this] at hD; linarith
    rw [hD']; ring
  have hmul : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * ((4 * k + 2) * catalan k) := by
    rw [h1, show 2 * (k + 1) = 2 * k + 2 by omega, hstep1]
    calc (2 * k + 2) * (2 * k + 1).choose k
        = 2 * ((k + 1) * (2 * k + 1).choose k) := by ring
      _ = 2 * ((2 * k + 1) * (2 * k).choose k) := by rw [hstep2]
      _ = (4 * k + 2) * ((k + 1) * catalan k) := by rw [h2]; ring
      _ = (k + 1) * ((4 * k + 2) * catalan k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma descPochhammer_int_smeval_eq_prod {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    (descPochhammer ℤ n).smeval α = ∏ i ∈ Finset.range n, (α - (i : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, Polynomial.smeval_mul, ih]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma factorial_mul_choose_eq_prod (α : ℚ) (n : ℕ) :
    (n.factorial : ℚ) * Ring.choose α n = ∏ i ∈ Finset.range n, (α - (i : ℚ)) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose α n
  rw [descPochhammer_int_smeval_eq_prod] at h
  simpa [nsmul_eq_mul] using h.symm

private lemma choose_succ_recurrence (α : ℚ) (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * Ring.choose α (n + 1) = (α - (n : ℚ)) * Ring.choose α n := by
  have h1 := factorial_mul_choose_eq_prod α (n + 1)
  have h2 := factorial_mul_choose_eq_prod α n
  rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← h2] at h1
  have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hne
  linarith

/-- Exact Catalan formula `4 ^ n * Ring.choose (1/2) n = (-1)^(n-1) * 2 * C_{n-1}` for `n ≥ 1`. -/
theorem four_pow_mul_choose_half {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℚ) ^ n * Ring.choose (1 / 2 : ℚ) n =
      (-1 : ℚ) ^ (n - 1) * 2 * (catalan (n - 1) : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
    simp [catalan_zero]
    norm_num
  | succ k ih =>
    have hrec := choose_succ_recurrence (1 / 2 : ℚ) (k + 1)
    have hcat : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) =
        ((4 * k + 2 : ℕ) : ℚ) * (catalan k : ℚ) := by
      exact_mod_cast succ_succ_mul_catalan k
    have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk2
    have h1 : ((k + 2 : ℕ) : ℚ) * ((4 : ℚ) ^ (k + 2) * Ring.choose (1 / 2 : ℚ) (k + 2)) =
        (4 : ℚ) ^ (k + 2) * (((k + 2 : ℕ) : ℚ) * Ring.choose (1 / 2 : ℚ) (k + 2)) := by ring
    rw [h1, show (k + 2 : ℕ) = (k + 1) + 1 by omega, hrec]
    have h2 : (4 : ℚ) ^ (k + 1 + 1) * ((1 / 2 - ((k + 1 : ℕ) : ℚ)) * Ring.choose (1 / 2 : ℚ) (k + 1)) =
        (4 * (1 / 2 - ((k + 1 : ℕ) : ℚ))) * ((4 : ℚ) ^ (k + 1) * Ring.choose (1 / 2 : ℚ) (k + 1)) := by
      rw [pow_succ]; ring
    rw [h2, ih (by omega)]
    have hsub : k + 1 + 1 - 1 = k + 1 := by omega
    have hsub0 : k + 1 - 1 = k := by omega
    rw [hsub, hsub0]
    have hmul : ((k + 1 + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k + 1) * 2 * (catalan (k + 1) : ℚ)) =
        (-1 : ℚ) ^ (k + 1) * 2 * (((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ)) := by
      push_cast; ring
    rw [hmul, hcat, pow_succ]
    push_cast
    ring

/-- Integer formal power series `√(1 + 4X) = 1 + ∑_{n ≥ 1} (-1)^{n-1} 2 C_{n-1} X^n ∈ ℤ⟦X⟧`. -/
def sqrtOneAddFourX : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else (-1 : ℤ) ^ (n - 1) * 2 * (catalan (n - 1) : ℤ)

private lemma sqrtOneAddFourX_map_eq :
    sqrtOneAddFourX.map (Int.castRingHom ℚ) =
      PowerSeries.rescale (4 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff]
  simp only [sqrtOneAddFourX, PowerSeries.coeff_mk, smul_eq_mul, mul_one]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    rw [four_pow_mul_choose_half (n := n) (by omega)]
    simp [eq_intCast]

theorem sqrtOneAddFourX_sq :
    sqrtOneAddFourX ^ 2 = 1 + 4 * PowerSeries.X := by
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_pow, sqrtOneAddFourX_map_eq, ← map_pow, sq, ← PowerSeries.binomialSeries_add]
  have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℕ) := by norm_num
  rw [hhalf, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, PowerSeries.rescale_X]
  simp only [map_add, map_one, map_mul, map_ofNat, PowerSeries.map_X]

private lemma sqrtOneAddFourX_eq_one_add_two_mul :
    ∃ T : PowerSeries ℤ, PowerSeries.constantCoeff T = 0 ∧ sqrtOneAddFourX = 1 + 2 * T := by
  refine ⟨PowerSeries.mk fun n =>
      if n = 0 then 0 else (-1 : ℤ) ^ (n - 1) * (catalan (n - 1) : ℤ), ?_, ?_⟩
  · simp [PowerSeries.constantCoeff_mk]
  · ext n
    simp only [sqrtOneAddFourX, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul]
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]; ring

/-! ### 4. PowerSeries Convenience Lemmas -/

private lemma constantCoeff_subst_zero {R : Type*} [CommRing R] {a f : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst a f) = PowerSeries.constantCoeff f := by
  change MvPowerSeries.constantCoeff (PowerSeries.subst a f) = PowerSeries.constantCoeff f
  have ha' : MvPowerSeries.constantCoeff a = 0 := ha
  simpa using PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha' f

private lemma constantCoeff_map' {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.constantCoeff (f.map φ) = φ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map]

private lemma constantCoeff_rescale' {R : Type*} [CommSemiring R] (a : R) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul]

private lemma subst_X_eq {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (PowerSeries.X : PowerSeries R) = a := by
  rw [← PowerSeries.coe_substAlgHom ha]
  exact PowerSeries.substAlgHom_X ha

private lemma map_coe_polynomial {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : Polynomial R) :
    PowerSeries.map φ (P : PowerSeries R) = ((P.map φ : Polynomial S) : PowerSeries S) := by
  ext n
  simp [PowerSeries.coeff_map]

/-! ### 5. Reversal Connection, Uniqueness & Existence of `laurentTrunc r` -/

/-- Reversed rising-factorial polynomial `Q_k(Y) = ∏_{j=1}^k (1 + j Y)` in `ℤ[Y]`. -/
noncomputable def brocardRevPoly (k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 k, (1 + Polynomial.C (j : ℤ) * Polynomial.X)

/-- Reversed rising-factorial polynomial `Q_k(Y) = ∏_{j=1}^k (1 + j Y)` in `ℚ[Y]`. -/
noncomputable def brocardRevPolyQ (k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.Icc 1 k, (1 + Polynomial.C (j : ℚ) * Polynomial.X)

theorem brocardRevPolyQ_eq_map (k : ℕ) :
    brocardRevPolyQ k = (brocardRevPoly k).map (Int.castRingHom ℚ) := by
  simp [brocardRevPoly, brocardRevPolyQ, Polynomial.map_prod]

private lemma coeff_prod_X_add_C_rev {R : Type*} [CommRing R] (S : Finset ℕ) :
    (∀ s, S.card < s → (∏ j ∈ S, (1 + Polynomial.C (j : R) * Polynomial.X)).coeff s = 0) ∧
    (∀ s ≤ S.card, (∏ j ∈ S, (Polynomial.X + Polynomial.C (j : R))).coeff (S.card - s) =
      (∏ j ∈ S, (1 + Polynomial.C (j : R) * Polynomial.X)).coeff s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · intro s hs
      have hne : s ≠ 0 := by simp at hs; omega
      simp [Polynomial.coeff_one, hne]
    · intro s hs
      have hs0 : s = 0 := by simpa using hs
      subst hs0; simp
  | @insert a S ha ih =>
    rcases ih with ⟨ih0, ihrev⟩
    have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [Finset.prod_insert ha, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
        Polynomial.coeff_C_mul]
      rw [hcard] at hs
      have h1 : (∏ j ∈ S, (1 + Polynomial.C (j : R) * Polynomial.X)).coeff s = 0 :=
        ih0 s (by omega)
      cases s with
      | zero => omega
      | succ s' =>
        rw [h1, zero_add, Polynomial.coeff_X_mul, ih0 s' (by omega), mul_zero]
    · intro s hs
      rw [Finset.prod_insert ha, Finset.prod_insert ha, hcard]
      set P := ∏ j ∈ S, (Polynomial.X + Polynomial.C (j : R))
      set Q := ∏ j ∈ S, (1 + Polynomial.C (j : R) * Polynomial.X)
      have hLHS : ((Polynomial.X + Polynomial.C (a : R)) * P).coeff (S.card + 1 - s) =
          (Polynomial.X * P).coeff (S.card + 1 - s) + (a : R) * P.coeff (S.card + 1 - s) := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hRHS : ((1 + Polynomial.C (a : R) * Polynomial.X) * Q).coeff s =
          Q.coeff s + (a : R) * (Polynomial.X * Q).coeff s := by
        rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
      rw [hLHS, hRHS]
      cases s with
      | zero =>
        simp only [Nat.sub_zero, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, mul_zero,
          add_zero]
        have hPdeg : P.coeff (S.card + 1) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hsum : ∑ j ∈ S, (Polynomial.X + Polynomial.C (j : R)).natDegree ≤ ∑ _j ∈ S, 1 :=
            Finset.sum_le_sum fun j _ =>
              le_trans (Polynomial.natDegree_add_le _ _) (by simp [Polynomial.natDegree_X_le])
          calc P.natDegree ≤ ∑ j ∈ S, (Polynomial.X + Polynomial.C (j : R)).natDegree :=
                Polynomial.natDegree_prod_le S (fun j => Polynomial.X + Polynomial.C (j : R))
            _ ≤ ∑ _j ∈ S, 1 := hsum
            _ = S.card := by simp
            _ < S.card + 1 := Nat.lt_succ_self _
        rw [hPdeg, mul_zero, add_zero]
        simpa using ihrev 0 (Nat.zero_le _)
      | succ s' =>
        have hs'le : s' ≤ S.card := by omega
        rw [Polynomial.coeff_X_mul]
        by_cases hlast : s' = S.card
        · subst hlast
          have hsub : S.card + 1 - (S.card + 1) = 0 := by omega
          rw [hsub, Polynomial.coeff_X_mul_zero, zero_add, ih0 (S.card + 1) (Nat.lt_succ_self _),
            zero_add]
          congr 1
          simpa using ihrev S.card le_rfl
        · have hs'lt : s' < S.card := by omega
          have hsub : S.card + 1 - (s' + 1) = (S.card - (s' + 1)) + 1 := by omega
          have hsub2 : S.card + 1 - (s' + 1) = S.card - s' := by omega
          rw [hsub, Polynomial.coeff_X_mul, ← hsub, hsub2, ihrev (s' + 1) (by omega), ihrev s' hs'le]

theorem brocardProdQ_coeff_rev (k s : ℕ) (hs : s ≤ k) :
    (brocardProdQ k).coeff (k - s) = (brocardRevPolyQ k).coeff s := by
  have h := (coeff_prod_X_add_C_rev (R := ℚ) (Finset.Icc 1 k)).2
  have hcard : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  rw [hcard] at h
  exact h s hs

theorem brocardRevPoly_constantCoeff (k : ℕ) :
    PowerSeries.constantCoeff (brocardRevPoly k : PowerSeries ℤ) = 1 := by
  rw [Polynomial.constantCoeff_coe, brocardRevPoly, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod]
  simp

theorem brocardRevPolyQ_constantCoeff (k : ℕ) :
    PowerSeries.constantCoeff (brocardRevPolyQ k : PowerSeries ℚ) = 1 := by
  rw [brocardRevPolyQ_eq_map, ← map_coe_polynomial, constantCoeff_map',
    brocardRevPoly_constantCoeff, map_one]

/-- Uniqueness of formal power series square root with constant term `1` over `ℚ`. -/
theorem powerSeries_sqrt_unique {S₁ S₂ : PowerSeries ℚ}
    (h1 : PowerSeries.constantCoeff S₁ = 1) (h2 : PowerSeries.constantCoeff S₂ = 1)
    (hsq : S₁ ^ 2 = S₂ ^ 2) : S₁ = S₂ := by
  have hprod : (S₁ - S₂) * (S₁ + S₂) = 0 := by
    calc (S₁ - S₂) * (S₁ + S₂) = S₁ ^ 2 - S₂ ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hunit : IsUnit (S₁ + S₂) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, h1, h2]
    norm_num
  have hzero : S₁ - S₂ = 0 := (hunit.mul_left_eq_zero).mp hprod
  exact sub_eq_zero.mp hzero

/-- Reversed degree-`r` polynomial truncation of a formal power series `S ∈ ℚ⟦Y⟧`. -/
noncomputable def truncRev (r : ℕ) (S : PowerSeries ℚ) : Polynomial ℚ :=
  ∑ t ∈ Finset.range (r + 1), Polynomial.C (PowerSeries.coeff t S) * Polynomial.X ^ (r - t)

theorem truncRev_coeff (r : ℕ) (S : PowerSeries ℚ) (i : ℕ) :
    (truncRev r S).coeff i = if i ≤ r then PowerSeries.coeff (r - i) S else 0 := by
  rw [truncRev, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ r
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (r - i)]
    · have : r - (r - i) = i := by omega
      simp [this]
    · intro b hb hne
      simp only [Finset.mem_range] at hb
      have hne' : r - b ≠ i := by omega
      rw [ite_eq_right (fun h => absurd h.symm hne'), mul_zero]
    · intro hnot
      simp only [Finset.mem_range] at hnot
      omega
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_range] at hb
    have hne' : r - b ≠ i := by omega
    rw [ite_eq_right (fun h => absurd h.symm hne'), mul_zero]

theorem truncRev_coeff_zero (r : ℕ) (S : PowerSeries ℚ) :
    (truncRev r S).coeff 0 = PowerSeries.coeff r S := by
  simp [truncRev_coeff]

theorem truncRev_natDegree {r : ℕ} {S : PowerSeries ℚ}
    (hc0 : PowerSeries.constantCoeff S = 1) : (truncRev r S).natDegree = r := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [truncRev_coeff]
    have : ¬ n ≤ r := by omega
    simp [this]
  · rw [truncRev_coeff]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hc0]

theorem truncRev_monic {r : ℕ} {S : PowerSeries ℚ}
    (hc0 : PowerSeries.constantCoeff S = 1) : (truncRev r S).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, truncRev_natDegree hc0, truncRev_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hc0]

/-- The formal square root `√Q_{2r}(Y) ∈ ℚ⟦Y⟧` with constant term `1`. -/
noncomputable def laurentSeries (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst ((brocardRevPolyQ (2 * r) : PowerSeries ℚ) - 1)
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))

theorem laurentSeries_constantCoeff (r : ℕ) :
    PowerSeries.constantCoeff (laurentSeries r) = 1 := by
  have hsub : PowerSeries.constantCoeff ((brocardRevPolyQ (2 * r) : PowerSeries ℚ) - 1) = 0 := by
    rw [map_sub, brocardRevPolyQ_constantCoeff, map_one, sub_self]
  rw [laurentSeries, constantCoeff_subst_zero hsub]
  simp

theorem laurentSeries_sq (r : ℕ) :
    (laurentSeries r) ^ 2 = (brocardRevPolyQ (2 * r) : PowerSeries ℚ) := by
  set F : PowerSeries ℚ := (brocardRevPolyQ (2 * r) : PowerSeries ℚ) - 1
  have hF : PowerSeries.constantCoeff F = 0 := by
    rw [map_sub, brocardRevPolyQ_constantCoeff, map_one, sub_self]
  have hhas : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF
  rw [laurentSeries, ← PowerSeries.subst_pow hhas, sq, ← PowerSeries.binomialSeries_add]
  have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℕ) := by norm_num
  rw [hhalf, PowerSeries.binomialSeries_nat, pow_one, PowerSeries.subst_add hhas]
  have h1 : PowerSeries.subst F (1 : PowerSeries ℚ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hhas, map_one]
  rw [h1, subst_X_eq hhas]
  simp [F]

/-- Degree-`r` monic Laurent square-root truncation `A_r(X) ∈ ℚ[X]` (for `r ≥ 1`; `A_0 = 1` at `r = 0`). -/
noncomputable def laurentTrunc (r : ℕ) : Polynomial ℚ :=
  truncRev r (laurentSeries r)

theorem laurentTrunc_monic (r : ℕ) : (laurentTrunc r).Monic :=
  truncRev_monic (laurentSeries_constantCoeff r)

theorem laurentTrunc_natDegree (r : ℕ) : (laurentTrunc r).natDegree = r :=
  truncRev_natDegree (laurentSeries_constantCoeff r)

/-- Key truncation identity (for `r ≥ 1`): `A_r(X)^2` agrees with `F_{2r}(X)` in all degrees `≥ r`. -/
theorem laurentTrunc_sq_sub_coeff_eq_zero {r : ℕ} (hr : 1 ≤ r) {i : ℕ} (hi : r ≤ i) :
    ((laurentTrunc r) ^ 2 - brocardPolyQ (2 * r)).coeff i = 0 := by
  by_cases hi2 : 2 * r < i
  · rw [Polynomial.coeff_sub]
    have hA2 : ((laurentTrunc r) ^ 2).coeff i = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have : ((laurentTrunc r) ^ 2).natDegree ≤ 2 * (laurentTrunc r).natDegree :=
        Polynomial.natDegree_pow_le
      rw [laurentTrunc_natDegree] at this
      omega
    have hF : (brocardPolyQ (2 * r)).coeff i = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [brocardPolyQ_natDegree (by omega)]
      exact hi2
    rw [hA2, hF, sub_self]
  · set s := 2 * r - i
    have hs : s ≤ r := by omega
    have hi_eq : i = 2 * r - s := by omega
    rw [Polynomial.coeff_sub, hi_eq]
    have hF : (brocardPolyQ (2 * r)).coeff (2 * r - s) = (brocardRevPolyQ (2 * r)).coeff s := by
      rw [brocardPolyQ, Polynomial.coeff_add, Polynomial.coeff_one]
      have hne : 2 * r - s ≠ 0 := by omega
      simp only [hne, ↓reduceIte, add_zero]
      exact brocardProdQ_coeff_rev (2 * r) s (by omega)
    have hA2 : ((laurentTrunc r) ^ 2).coeff (2 * r - s) =
        PowerSeries.coeff s ((laurentSeries r) ^ 2) := by
      rw [sq, sq, Polynomial.coeff_mul, PowerSeries.coeff_mul]
      set Fset := (Finset.antidiagonal (2 * r - s)).filter (fun ab => ab.1 ≤ r ∧ ab.2 ≤ r)
      have hsub : ∑ ab ∈ Finset.antidiagonal (2 * r - s),
          (laurentTrunc r).coeff ab.1 * (laurentTrunc r).coeff ab.2 =
          ∑ ab ∈ Fset, (laurentTrunc r).coeff ab.1 * (laurentTrunc r).coeff ab.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
        simp only [Fset, Finset.mem_filter, not_and_or, not_le] at hnot
        have hlt : r < ab.1 ∨ r < ab.2 := hnot.resolve_left (fun h => h hab)
        rcases hlt with h1 | h2
        · have hne1 : ¬ ab.1 ≤ r := by omega
          have hz : (laurentTrunc r).coeff ab.1 = 0 := by
            rw [laurentTrunc, truncRev_coeff, ite_eq_right (fun h => absurd h hne1)]
          rw [hz, zero_mul]
        · have hne2 : ¬ ab.2 ≤ r := by omega
          have hz : (laurentTrunc r).coeff ab.2 = 0 := by
            rw [laurentTrunc, truncRev_coeff, ite_eq_right (fun h => absurd h hne2)]
          rw [hz, mul_zero]
      rw [hsub]
      refine Finset.sum_bij (fun ab _ => (r - ab.1, r - ab.2)) ?_ ?_ ?_ ?_
      · intro ab hab
        simp only [Fset, Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
        omega
      · intro a ha b hb hab
        simp only [Fset, Finset.mem_filter, Finset.mem_antidiagonal] at ha hb
        simp only [Prod.mk.injEq] at hab
        ext <;> omega
      · intro uv huv
        rw [Finset.mem_antidiagonal] at huv
        refine ⟨(r - uv.1, r - uv.2), ?_, ?_⟩
        · simp only [Fset, Finset.mem_filter, Finset.mem_antidiagonal]
          omega
        · ext <;> dsimp <;> omega
      · intro ab hab
        simp only [Fset, Finset.mem_filter] at hab
        rw [laurentTrunc, truncRev_coeff, truncRev_coeff]
        simp only [hab.2.1, hab.2.2, ↓reduceIte]
    rw [hA2, laurentSeries_sq, Polynomial.coeff_coe, hF, sub_self]

theorem laurentTrunc_sq_sub_natDegree_le {r : ℕ} (hr : 1 ≤ r) :
    ((laurentTrunc r) ^ 2 - brocardPolyQ (2 * r)).natDegree ≤ r - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  exact laurentTrunc_sq_sub_coeff_eq_zero hr (by omega)

/-- Uniqueness of the monic degree-`r` Laurent truncation `A_r(X)`. -/
theorem laurentTrunc_unique {r : ℕ} (hr : 1 ≤ r) {P : Polynomial ℚ}
    (hmonic : P.Monic) (hdeg : P.natDegree = r)
    (hsub : (P ^ 2 - brocardPolyQ (2 * r)).natDegree ≤ r - 1) :
    P = laurentTrunc r := by
  by_contra hne
  have hdiff_ne : P - laurentTrunc r ≠ 0 := sub_ne_zero.mpr hne
  have hsum_coeff : (P + laurentTrunc r).coeff r = 2 := by
    rw [Polynomial.coeff_add]
    have hP : P.coeff r = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
    have hA : (laurentTrunc r).coeff r = 1 := by
      have hm := (laurentTrunc_monic r).leadingCoeff
      rw [Polynomial.leadingCoeff, laurentTrunc_natDegree] at hm
      exact hm
    rw [hP, hA]; norm_num
  have hsum_le : (P + laurentTrunc r).natDegree ≤ r := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    rw [hdeg, laurentTrunc_natDegree]
    exact max_le le_rfl le_rfl
  have hsum_deg : (P + laurentTrunc r).natDegree = r :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hsum_le (by rw [hsum_coeff]; norm_num)
  have hsum_ne : P + laurentTrunc r ≠ 0 := by
    intro h0; rw [h0] at hsum_coeff; simp at hsum_coeff
  have hprod_eq : (P - laurentTrunc r) * (P + laurentTrunc r) =
      (P ^ 2 - brocardPolyQ (2 * r)) - ((laurentTrunc r) ^ 2 - brocardPolyQ (2 * r)) := by ring
  have hprod_deg : ((P - laurentTrunc r) * (P + laurentTrunc r)).natDegree ≥ r := by
    rw [Polynomial.natDegree_mul hdiff_ne hsum_ne, hsum_deg]
    omega
  have hrhs_deg : ((P ^ 2 - brocardPolyQ (2 * r)) -
      ((laurentTrunc r) ^ 2 - brocardPolyQ (2 * r))).natDegree ≤ r - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    exact max_le hsub (laurentTrunc_sq_sub_natDegree_le hr)
  rw [hprod_eq] at hprod_deg
  omega

/-! ### 6. Power-Series Pairing & Substitution Coefficient Formula -/

/-- Pairing identity `Q_{2r}(Y) = u^r * ∏_{j=1}^r (1 + c_j z)` in `ℤ⟦Y⟧`, where
`u = 1 + (2r + 1) Y`, `z = Y^2 u^{-1}`, and `c_j = j (2r + 1 - j)`. -/
private lemma brocardRevPoly_pair_factorization (r : ℕ) :
    let u : PowerSeries ℤ := 1 + PowerSeries.C ((2 * r + 1 : ℕ) : ℤ) * PowerSeries.X
    let uinv : PowerSeries ℤ := PowerSeries.invOfUnit u 1
    let z : PowerSeries ℤ := PowerSeries.X ^ 2 * uinv
    (brocardRevPoly (2 * r) : PowerSeries ℤ) =
      u ^ r * ∏ j ∈ Finset.Icc 1 r,
        (1 + PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℤ) * z) := by
  intro u uinv z
  have hu0 : PowerSeries.constantCoeff u = (1 : ℤˣ) := by simp [u]
  have huinv : u * uinv = 1 := PowerSeries.mul_invOfUnit u 1 hu0
  have hsplit : Finset.Icc 1 (2 * r) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (2 * r) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (2 * r)) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hrev_prod : (brocardRevPoly (2 * r) : PowerSeries ℤ) =
      ∏ j ∈ Finset.Icc 1 (2 * r), (1 + PowerSeries.C (j : ℤ) * PowerSeries.X) := by
    rw [brocardRevPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  rw [hrev_prod, hsplit, Finset.prod_union hdisj]
  have hupper : ∏ j ∈ Finset.Icc (r + 1) (2 * r), (1 + PowerSeries.C (j : ℤ) * PowerSeries.X) =
      ∏ j ∈ Finset.Icc 1 r, (1 + PowerSeries.C ((2 * r + 1 - j : ℕ) : ℤ) * PowerSeries.X) := by
    refine Finset.prod_bij (fun j _ => 2 * r + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro b hb
      refine ⟨2 * r + 1 - b, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hb ⊢; omega
      · simp only [Finset.mem_Icc] at hb; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsub : 2 * r + 1 - (2 * r + 1 - j) = j := by omega
      rw [hsub]
  rw [hupper, ← Finset.prod_mul_distrib]
  have hcard : (Finset.Icc 1 r).card = r := by rw [Nat.card_Icc]; omega
  have hur : u ^ r = ∏ _j ∈ Finset.Icc 1 r, u := by rw [Finset.prod_const, hcard]
  rw [hur, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have hsum : (j : ℤ) + ((2 * r + 1 - j : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by omega
  have hmul_eq : u * z = PowerSeries.X ^ 2 := by
    simp only [z]
    calc u * (PowerSeries.X ^ 2 * uinv) = PowerSeries.X ^ 2 * (u * uinv) := by ring
      _ = PowerSeries.X ^ 2 := by rw [huinv, mul_one]
  calc (1 + PowerSeries.C (j : ℤ) * PowerSeries.X) *
        (1 + PowerSeries.C ((2 * r + 1 - j : ℕ) : ℤ) * PowerSeries.X)
      = 1 + (PowerSeries.C (j : ℤ) + PowerSeries.C ((2 * r + 1 - j : ℕ) : ℤ)) * PowerSeries.X +
        PowerSeries.C ((j : ℤ) * ((2 * r + 1 - j : ℕ) : ℤ)) * PowerSeries.X ^ 2 := by
        rw [map_mul]; ring
    _ = 1 + PowerSeries.C ((2 * r + 1 : ℕ) : ℤ) * PowerSeries.X +
        PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℤ) * (u * z) := by
        rw [← map_add, hsum, hmul_eq]; push_cast; rfl
    _ = u * (1 + PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℤ) * z) := by
        simp only [u]; ring

/-- Helper: multiplying `F` by `G(X^2 * w)` expands as a finite sum over `d ≤ t / 2`. -/
private lemma coeff_mul_subst_X_sq_mul (F G w : PowerSeries ℚ) (t : ℕ) :
    PowerSeries.coeff t (F * PowerSeries.subst (PowerSeries.X ^ 2 * w) G) =
      ∑ d ∈ Finset.range (t / 2 + 1),
        PowerSeries.coeff d G * PowerSeries.coeff t (F * (PowerSeries.X ^ 2 * w) ^ d) := by
  set z : PowerSeries ℚ := PowerSeries.X ^ 2 * w
  have hz0 : PowerSeries.constantCoeff z = 0 := by simp [z, map_mul, map_pow]
  have hz_subst : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero' hz0
  have hcoeff_zpow_zero : ∀ d e : ℕ, e < 2 * d → PowerSeries.coeff e (z ^ d) = 0 := by
    intro d e he
    have hpow : z ^ d = PowerSeries.X ^ (2 * d) * w ^ d := by
      simp only [z, mul_pow, ← pow_mul]
    rw [hpow, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [PowerSeries.coeff_X_pow]
    have hne : ab.1 ≠ 2 * d := by omega
    simp [hne]
  have hsubst_fin : ∀ e ≤ t, PowerSeries.coeff e (PowerSeries.subst z G) =
      ∑ d ∈ Finset.range (t / 2 + 1), PowerSeries.coeff d G * PowerSeries.coeff e (z ^ d) := by
    intro e he
    rw [PowerSeries.coeff_subst' hz_subst G e]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (t / 2 + 1))]
    · refine Finset.sum_congr rfl fun d _ => by simp [smul_eq_mul]
    · intro d hd
      simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hnot
      have hlt : e < 2 * d := by omega
      exact hd (by rw [hcoeff_zpow_zero d e hlt, mul_zero])
  rw [PowerSeries.coeff_mul]
  have hrewrite : ∑ ab ∈ Finset.antidiagonal t,
      PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 (PowerSeries.subst z G) =
      ∑ ab ∈ Finset.antidiagonal t,
        ∑ d ∈ Finset.range (t / 2 + 1),
          PowerSeries.coeff ab.1 F * (PowerSeries.coeff d G * PowerSeries.coeff ab.2 (z ^ d)) := by
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [hsubst_fin ab.2 (by omega), Finset.mul_sum]
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => by ring

/-! ### 7. Grouping Four-Blocks Mod 4 for Even `r` -/

private lemma four_block_mod_four (m : ℕ) (z : PowerSeries ℤ) (hz : PowerSeries.constantCoeff z = 0)
    (s : ℕ) :
    ∃ W : PowerSeries ℤ, PowerSeries.constantCoeff W = 0 ∧
      ∏ j ∈ Finset.Icc 1 (4 * s),
        (1 + PowerSeries.C ((j * (4 * m + 1 - j) : ℕ) : ℤ) * z) = 1 + 4 * W := by
  induction s with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simp
  | succ s ih =>
    obtain ⟨W0, hW0, hprod0⟩ := ih
    have hsplit : Finset.Icc 1 (4 * (s + 1)) =
        Finset.Icc 1 (4 * s) ∪ {4 * s + 1, 4 * s + 2, 4 * s + 3, 4 * s + 4} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (4 * s)) {4 * s + 1, 4 * s + 2, 4 * s + 3, 4 * s + 4} := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj, hprod0]
    set g : ℕ → PowerSeries ℤ := fun j =>
      1 + PowerSeries.C ((j * (4 * m + 1 - j) : ℕ) : ℤ) * z
    have hblk : ∏ j ∈ ({4 * s + 1, 4 * s + 2, 4 * s + 3, 4 * s + 4} : Finset ℕ), g j =
        g (4 * s + 1) * (g (4 * s + 2) * g (4 * s + 3)) * g (4 * s + 4) := by
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_insert (by simp), Finset.prod_singleton]
      ring
    rw [hblk]
    have h1 : ∃ W : PowerSeries ℤ, PowerSeries.constantCoeff W = 0 ∧ g (4 * s + 1) = 1 + 4 * W := by
      have hdvd : 4 ∣ (4 * s + 1) * (4 * m + 1 - (4 * s + 1)) := by
        have : 4 ∣ (4 * m + 1 - (4 * s + 1)) := by omega
        exact dvd_mul_of_dvd_right this _
      rcases hdvd with ⟨q, hq⟩
      refine ⟨PowerSeries.C (q : ℤ) * z, by simp [hz], ?_⟩
      simp only [g]
      rw [hq]
      simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have h4 : ∃ W : PowerSeries ℤ, PowerSeries.constantCoeff W = 0 ∧ g (4 * s + 4) = 1 + 4 * W := by
      have hdvd : 4 ∣ (4 * s + 4) * (4 * m + 1 - (4 * s + 4)) :=
        dvd_mul_of_dvd_left ⟨s + 1, by omega⟩ _
      rcases hdvd with ⟨q, hq⟩
      refine ⟨PowerSeries.C (q : ℤ) * z, by simp [hz], ?_⟩
      simp only [g]
      rw [hq]
      simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have h23 : ∃ W : PowerSeries ℤ, PowerSeries.constantCoeff W = 0 ∧
        g (4 * s + 2) * g (4 * s + 3) = 1 + 4 * W := by
      set c2 := (4 * s + 2) * (4 * m + 1 - (4 * s + 2))
      set c3 := (4 * s + 3) * (4 * m + 1 - (4 * s + 3))
      have hc2_even : 2 ∣ c2 := dvd_mul_of_dvd_left ⟨2 * s + 1, by omega⟩ _
      have hc3_even : 2 ∣ c3 := by
        have : 2 ∣ (4 * m + 1 - (4 * s + 3)) := by omega
        exact dvd_mul_of_dvd_right this _
      have hprod4 : 4 ∣ c2 * c3 := by
        rcases hc2_even with ⟨a, ha⟩; rcases hc3_even with ⟨b, hb⟩
        exact ⟨a * b, by rw [ha, hb]; ring⟩
      have hsum4 : 4 ∣ c2 + c3 := by
        by_cases hle : 4 * s + 3 ≤ 4 * m + 1
        · have hm2 : c2 % 4 = 2 := by
            have h1' : (4 * s + 2) % 4 = 2 := by omega
            have h2' : (4 * m + 1 - (4 * s + 2)) % 4 = 3 := by omega
            rw [show c2 = (4 * s + 2) * (4 * m + 1 - (4 * s + 2)) from rfl, Nat.mul_mod, h1', h2']
          have hm3 : c3 % 4 = 2 := by
            have h1' : (4 * s + 3) % 4 = 3 := by omega
            have h2' : (4 * m + 1 - (4 * s + 3)) % 4 = 2 := by omega
            rw [show c3 = (4 * s + 3) * (4 * m + 1 - (4 * s + 3)) from rfl, Nat.mul_mod, h1', h2']
          exact Nat.dvd_of_mod_eq_zero (by omega)
        · have hc30 : c3 = 0 := by
            simp only [c3]; rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
          have hc20 : c2 = 0 := by
            simp only [c2]; rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
          simp [hc20, hc30]
      rcases hsum4 with ⟨q1, hq1⟩
      rcases hprod4 with ⟨q2, hq2⟩
      refine ⟨PowerSeries.C (q1 : ℤ) * z + PowerSeries.C (q2 : ℤ) * z ^ 2, by simp [hz], ?_⟩
      change (1 + PowerSeries.C (c2 : ℤ) * z) * (1 + PowerSeries.C (c3 : ℤ) * z) = _
      have hq1' : (c2 : ℤ) + (c3 : ℤ) = 4 * (q1 : ℤ) := by exact_mod_cast hq1
      have hq2' : (c2 : ℤ) * (c3 : ℤ) = 4 * (q2 : ℤ) := by exact_mod_cast hq2
      calc (1 + PowerSeries.C (c2 : ℤ) * z) * (1 + PowerSeries.C (c3 : ℤ) * z)
          = 1 + (PowerSeries.C (c2 : ℤ) + PowerSeries.C (c3 : ℤ)) * z +
              PowerSeries.C ((c2 : ℤ) * (c3 : ℤ)) * z ^ 2 := by rw [map_mul]; ring
        _ = 1 + PowerSeries.C (4 * (q1 : ℤ)) * z + PowerSeries.C (4 * (q2 : ℤ)) * z ^ 2 := by
            rw [← map_add, hq1', hq2']
        _ = 1 + 4 * (PowerSeries.C (q1 : ℤ) * z + PowerSeries.C (q2 : ℤ) * z ^ 2) := by
            simp only [map_mul, map_ofNat]; ring
    rcases h1 with ⟨W1, hW1, hg1⟩
    rcases h23 with ⟨W23, hW23, hg23⟩
    rcases h4 with ⟨W4, hW4, hg4⟩
    rw [hg1, hg23, hg4]
    have hmul_form : ∀ A B : PowerSeries ℤ, PowerSeries.constantCoeff A = 0 →
        PowerSeries.constantCoeff B = 0 →
        ∃ W : PowerSeries ℤ, PowerSeries.constantCoeff W = 0 ∧
          (1 + 4 * A) * (1 + 4 * B) = 1 + 4 * W := fun A B hA hB =>
      ⟨A + B + 4 * A * B, by simp [map_add, map_mul, hA, hB], by ring⟩
    obtain ⟨Wa, hWa, hpa⟩ := hmul_form W0 W1 hW0 hW1
    obtain ⟨Wb, hWb, hpb⟩ := hmul_form Wa W23 hWa hW23
    obtain ⟨Wc, hWc, hpc⟩ := hmul_form Wb W4 hWb hW4
    refine ⟨Wc, hWc, ?_⟩
    calc (1 + 4 * W0) * ((1 + 4 * W1) * (1 + 4 * W23) * (1 + 4 * W4))
        = ((1 + 4 * W0) * (1 + 4 * W1)) * (1 + 4 * W23) * (1 + 4 * W4) := by ring
      _ = ((1 + 4 * Wa) * (1 + 4 * W23)) * (1 + 4 * W4) := by rw [hpa]
      _ = (1 + 4 * Wb) * (1 + 4 * W4) := by rw [hpb]
      _ = 1 + 4 * Wc := hpc

/-! ### 8. Dyadic Valuation of Half-Integer Binomial Coefficients -/

/-- For every `t : ℕ`, `2 ^ v₂(t!) * (2 ^ t * Ring.choose (1/2) t)` is an odd integer. -/
private lemma two_pow_val_mul_two_pow_choose_half_odd (t : ℕ) :
    ∃ c : ℤ, Odd c ∧
      ((2 ^ padicValNat 2 t.factorial : ℕ) : ℚ) * ((2 : ℚ) ^ t * Ring.choose (1 / 2 : ℚ) t) =
        (c : ℚ) := by
  set q : ℚ := (2 : ℚ) ^ t * Ring.choose (1 / 2 : ℚ) t
  have hK : IsClearedBy (2 ^ t) q := by
    by_cases ht : t = 0
    · subst ht; exact ⟨1, by simp [q]⟩
    · have hcat := four_pow_mul_choose_half (n := t) (by omega)
      refine ⟨(-1 : ℤ) ^ (t - 1) * 2 * (catalan (t - 1) : ℤ), ?_⟩
      calc ((2 ^ t : ℕ) : ℚ) * q = (4 : ℚ) ^ t * Ring.choose (1 / 2 : ℚ) t := by
            simp only [q]; push_cast
            rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]; ring
        _ = (-1 : ℚ) ^ (t - 1) * 2 * (catalan (t - 1) : ℚ) := hcat
        _ = (((-1 : ℤ) ^ (t - 1) * 2 * (catalan (t - 1) : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  obtain ⟨o, ho, hfact⟩ := exists_odd_mul_two_pow_padicValNat_factorial t
  set N : ℤ := ∏ i ∈ Finset.range t, (1 - 2 * (i : ℤ))
  have hoddN : Odd N :=
    odd_prod_int (Finset.range t) _ fun i _ => ⟨-(i : ℤ), by ring⟩
  have hN : (o : ℚ) * (((2 ^ padicValNat 2 t.factorial : ℕ) : ℚ) * q) = (N : ℚ) := by
    have hprod := factorial_mul_choose_eq_prod (1 / 2 : ℚ) t
    have hmul2 : (2 : ℚ) ^ t * ((t.factorial : ℚ) * Ring.choose (1 / 2 : ℚ) t) = (N : ℚ) := by
      rw [hprod, show (2 : ℚ) ^ t = ∏ _i ∈ Finset.range t, (2 : ℚ) by simp,
        ← Finset.prod_mul_distrib]
      simp only [N, Int.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    calc (o : ℚ) * (((2 ^ padicValNat 2 t.factorial : ℕ) : ℚ) * q)
        = (2 : ℚ) ^ t * (((2 ^ padicValNat 2 t.factorial * o : ℕ) : ℚ) *
            Ring.choose (1 / 2 : ℚ) t) := by simp only [q]; push_cast; ring
      _ = (2 : ℚ) ^ t * ((t.factorial : ℚ) * Ring.choose (1 / 2 : ℚ) t) := by rw [← hfact]
      _ = (N : ℚ) := hmul2
  obtain ⟨c, hc, hodd⟩ := dyadic_int_of_odd_mul ho hK hN
  exact ⟨c, hodd hoddN, hc⟩

/-- For any odd integer `a` and `s : ℕ`, `2 ^ (s + v₂(s!)) * Ring.choose (a/2) s` is an odd integer. -/
private lemma two_pow_mul_choose_odd_half_odd {a : ℤ} (ha : Odd a) (s : ℕ) :
    ∃ c : ℤ, Odd c ∧
      ((2 ^ (s + padicValNat 2 s.factorial) : ℕ) : ℚ) * Ring.choose ((a : ℚ) / 2) s = (c : ℚ) := by
  rcases ha with ⟨k, rfl⟩
  have hK : IsClearedBy (2 ^ (2 * s)) (Ring.choose (((2 * k + 1 : ℤ) : ℚ) / 2) s) := by
    have hsplit : (((2 * k + 1 : ℤ) : ℚ) / 2) = (1 / 2 : ℚ) + (k : ℚ) := by push_cast; ring
    have hadd : Ring.choose ((1 / 2 : ℚ) + (k : ℚ)) s =
        ∑ ab ∈ Finset.antidiagonal s, Ring.choose (1 / 2 : ℚ) ab.1 * Ring.choose (k : ℚ) ab.2 := by
      have h := congrArg (PowerSeries.coeff s)
        (PowerSeries.binomialSeries_add (A := ℚ) (1 / 2 : ℚ) (k : ℚ))
      simp only [PowerSeries.binomialSeries_coeff, PowerSeries.coeff_mul, smul_eq_mul,
        mul_one] at h
      exact h
    rw [hsplit, hadd]
    have hterm : ∀ ab ∈ Finset.antidiagonal s,
        ∃ c : ℤ, ((2 ^ (2 * s) : ℕ) : ℚ) *
          (Ring.choose (1 / 2 : ℚ) ab.1 * Ring.choose (k : ℚ) ab.2) = (c : ℚ) := by
      intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      have hzk : Ring.choose (k : ℚ) ab.2 = ((Ring.choose k ab.2 : ℤ) : ℚ) := by
        have h1 := factorial_mul_choose_eq_prod (k : ℚ) ab.2
        have h2 := Ring.descPochhammer_eq_factorial_smul_choose k ab.2
        rw [descPochhammer_int_smeval_eq_prod] at h2
        have h2q : ((ab.2.factorial : ℕ) : ℚ) * ((Ring.choose k ab.2 : ℤ) : ℚ) =
            ∏ i ∈ Finset.range ab.2, ((k : ℚ) - (i : ℚ)) := by
          have := congrArg (Int.cast (R := ℚ)) h2
          simp only [Int.cast_prod, Int.cast_sub, Int.cast_natCast, nsmul_eq_mul,
            Int.cast_mul] at this
          exact this.symm
        have hne : (ab.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        exact mul_left_cancel₀ hne (h1.trans h2q.symm)
      have h4a : ∃ c1 : ℤ, (4 : ℚ) ^ ab.1 * Ring.choose (1 / 2 : ℚ) ab.1 = (c1 : ℚ) := by
        by_cases h0 : ab.1 = 0
        · rw [h0]; exact ⟨1, by simp⟩
        · exact ⟨(-1 : ℤ) ^ (ab.1 - 1) * 2 * (catalan (ab.1 - 1) : ℤ), by
            rw [four_pow_mul_choose_half (by omega)]; push_cast; rfl⟩
      rcases h4a with ⟨c1, hc1⟩
      refine ⟨((4 : ℤ) ^ ab.2) * c1 * Ring.choose k ab.2, ?_⟩
      have hpow : ((2 ^ (2 * s) : ℕ) : ℚ) = (4 : ℚ) ^ ab.2 * (4 : ℚ) ^ ab.1 := by
        push_cast
        rw [pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num, ← pow_add, add_comm, hab]
      rw [hpow, hzk]
      calc (4 : ℚ) ^ ab.2 * (4 : ℚ) ^ ab.1 *
            (Ring.choose (1 / 2 : ℚ) ab.1 * ((Ring.choose k ab.2 : ℤ) : ℚ))
          = (4 : ℚ) ^ ab.2 * ((4 : ℚ) ^ ab.1 * Ring.choose (1 / 2 : ℚ) ab.1) *
              ((Ring.choose k ab.2 : ℤ) : ℚ) := by ring
        _ = (4 : ℚ) ^ ab.2 * (c1 : ℚ) * ((Ring.choose k ab.2 : ℤ) : ℚ) := by rw [hc1]
        _ = (((4 : ℤ) ^ ab.2 * c1 * Ring.choose k ab.2 : ℤ) : ℚ) := by push_cast; rfl
    classical
    choose c_fn hc_fn using hterm
    refine ⟨∑ ab ∈ (Finset.antidiagonal s).attach, c_fn ab.1 ab.2, ?_⟩
    rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach (Finset.antidiagonal s)]
    refine Finset.sum_congr rfl fun ab _ => hc_fn ab.1 ab.2
  obtain ⟨o, ho, hfact⟩ := exists_odd_mul_two_pow_padicValNat_factorial s
  set N : ℤ := ∏ i ∈ Finset.range s, (2 * k + 1 - 2 * (i : ℤ))
  have hoddN : Odd N :=
    odd_prod_int (Finset.range s) _ fun i _ => ⟨k - (i : ℤ), by ring⟩
  have hN : (o : ℚ) * (((2 ^ (s + padicValNat 2 s.factorial) : ℕ) : ℚ) *
      Ring.choose (((2 * k + 1 : ℤ) : ℚ) / 2) s) = (N : ℚ) := by
    have hprod := factorial_mul_choose_eq_prod (((2 * k + 1 : ℤ) : ℚ) / 2) s
    have hmul2 : (2 : ℚ) ^ s * ((s.factorial : ℚ) * Ring.choose (((2 * k + 1 : ℤ) : ℚ) / 2) s) =
        (N : ℚ) := by
      rw [hprod, show (2 : ℚ) ^ s = ∏ _i ∈ Finset.range s, (2 : ℚ) by simp,
        ← Finset.prod_mul_distrib]
      simp only [N, Int.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; ring
    calc (o : ℚ) * (((2 ^ (s + padicValNat 2 s.factorial) : ℕ) : ℚ) *
            Ring.choose (((2 * k + 1 : ℤ) : ℚ) / 2) s)
        = (2 : ℚ) ^ s * (((2 ^ padicValNat 2 s.factorial * o : ℕ) : ℚ) *
            Ring.choose (((2 * k + 1 : ℤ) : ℚ) / 2) s) := by
          push_cast; rw [pow_add]; ring
      _ = (2 : ℚ) ^ s * ((s.factorial : ℚ) * Ring.choose (((2 * k + 1 : ℤ) : ℚ) / 2) s) := by
          rw [← hfact]
      _ = (N : ℚ) := hmul2
  obtain ⟨c, hc, hodd⟩ := dyadic_int_of_odd_mul ho hK hN
  exact ⟨c, hodd hoddN, hc⟩

/-! ### 9. Minimal Denominator `laurentDenom` and the Three Branches of Theorem 1.2 -/

/-- Least positive integer denominator `D(2r)` such that `D(2r) • A_r(X) ∈ ℤ[X]`. -/
noncomputable def laurentDenom (r : ℕ) : ℕ :=
  (Finset.range (r + 1)).lcm fun i => ((laurentTrunc r).coeff i).den

/-- Closed-form mod-8 2-adic denominator formula from Theorem 1.2. -/
def laurentDenomFormula (r : ℕ) : ℕ :=
  if r % 4 = 0 then 1
  else if r % 4 = 2 then 2 ^ padicValNat 2 (r / 2).factorial
  else 2 ^ (2 * r - binDigitSum r)

theorem laurentDenom_pos (r : ℕ) : 0 < laurentDenom r := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [laurentDenom, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi⟩
  exact ((laurentTrunc r).coeff i).den_nz hi

theorem polyClearedBy_laurentTrunc_iff (r d : ℕ) :
    PolyClearedBy d (laurentTrunc r) ↔ laurentDenom r ∣ d := by
  constructor
  · intro h
    rw [laurentDenom, Finset.lcm_dvd_iff]
    intro i _
    exact (isClearedBy_iff_den_dvd d _).mp (h i)
  · intro hdvd i
    rw [isClearedBy_iff_den_dvd d]
    by_cases hi : i ≤ r
    · have hmem : i ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have hdiv : ((laurentTrunc r).coeff i).den ∣ laurentDenom r := Finset.dvd_lcm hmem
      exact dvd_trans hdiv hdvd
    · rw [laurentTrunc, truncRev_coeff, ite_eq_right (fun h => absurd h hi)]
      simp

theorem laurentDenom_clears (r : ℕ) : PolyClearedBy (laurentDenom r) (laurentTrunc r) :=
  (polyClearedBy_laurentTrunc_iff r (laurentDenom r)).mpr dvd_rfl

theorem laurentDenom_le_of_polyClearedBy {r d : ℕ} (hd : 0 < d)
    (h : PolyClearedBy d (laurentTrunc r)) : laurentDenom r ≤ d :=
  Nat.le_of_dvd hd ((polyClearedBy_laurentTrunc_iff r d).mp h)

/-- **Theorem 1.2 — Branch 1a (`r = 4s`, `k = 8s`):**
`laurentTrunc (4 * s)` has pure integer coefficients (`laurentDenom (4 * s) = 1`). -/
theorem laurentDenom_mod_four_eq_zero (s : ℕ) : laurentDenom (4 * s) = 1 := by
  set r := 4 * s
  set u : PowerSeries ℤ := 1 + PowerSeries.C ((2 * r + 1 : ℕ) : ℤ) * PowerSeries.X
  set uinv : PowerSeries ℤ := PowerSeries.invOfUnit u 1
  set z : PowerSeries ℤ := PowerSeries.X ^ 2 * uinv
  have hz0 : PowerSeries.constantCoeff z = 0 := by simp [z, map_mul, map_pow]
  have hfac := brocardRevPoly_pair_factorization r
  dsimp only at hfac
  obtain ⟨W, hW0, hW⟩ := four_block_mod_four (2 * s) z hz0 s
  have h2r : 2 * r = 4 * (2 * s) := by omega
  have hfac' : (brocardRevPoly (2 * r) : PowerSeries ℤ) = u ^ r * (1 + 4 * W) := by
    rw [hfac]
    congr 1
    have hprod_eq : (∏ j ∈ Finset.Icc 1 r,
        (1 + PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℤ) * z)) = 1 + 4 * W := by
      simpa only [r, h2r] using hW
    exact hprod_eq
  have hWsubst : PowerSeries.HasSubst W := PowerSeries.HasSubst.of_constantCoeff_zero' hW0
  set Sint : PowerSeries ℤ := u ^ (2 * s) * PowerSeries.subst W sqrtOneAddFourX
  have hSint0 : PowerSeries.constantCoeff Sint = 1 := by
    rw [map_mul, map_pow, constantCoeff_subst_zero hW0]
    simp [u, sqrtOneAddFourX]
  have hSint_sq : Sint ^ 2 = (brocardRevPoly (2 * r) : PowerSeries ℤ) := by
    rw [hfac', mul_pow, ← pow_mul, show 2 * s * 2 = r by omega]
    congr 1
    rw [← PowerSeries.subst_pow hWsubst, sqrtOneAddFourX_sq, PowerSeries.subst_add hWsubst]
    have h1 : PowerSeries.subst W (1 : PowerSeries ℤ) = 1 := by
      rw [← PowerSeries.coe_substAlgHom hWsubst, map_one]
    have h4 : PowerSeries.subst W ((4 : PowerSeries ℤ) * PowerSeries.X) = 4 * W := by
      rw [← PowerSeries.coe_substAlgHom hWsubst, map_mul, map_ofNat, PowerSeries.coe_substAlgHom,
        subst_X_eq hWsubst]
    rw [h1, h4]
  have hSeq : Sint.map (Int.castRingHom ℚ) = laurentSeries r := by
    refine powerSeries_sqrt_unique ?_ (laurentSeries_constantCoeff r) ?_
    · rw [constantCoeff_map', hSint0, map_one]
    · rw [← map_pow, hSint_sq, laurentSeries_sq, brocardRevPolyQ_eq_map, map_coe_polynomial]
  have hclear : PolyClearedBy 1 (laurentTrunc r) := by
    intro i
    rw [laurentTrunc, truncRev_coeff]
    by_cases hi : i ≤ r
    · simp only [hi, ↓reduceIte, ← hSeq, PowerSeries.coeff_map]
      exact ⟨PowerSeries.coeff (r - i) Sint, by simp⟩
    · simp only [hi, ↓reduceIte]; exact ⟨0, by simp⟩
  exact Nat.dvd_one.mp ((polyClearedBy_laurentTrunc_iff r 1).mp hclear)

/-- Corollary of Branch 1a: for every `s : ℕ`, `laurentTrunc (4 * s)` is in the image of `ℤ[X]`. -/
theorem exists_int_poly_laurentTrunc_four_mul (s : ℕ) :
    ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ) = laurentTrunc (4 * s) := by
  have hclear := laurentDenom_clears (4 * s)
  rw [laurentDenom_mod_four_eq_zero] at hclear
  have hcoeff : ∀ i : ℕ, ∃ c : ℤ, (laurentTrunc (4 * s)).coeff i = (c : ℚ) := by
    intro i
    rcases hclear i with ⟨c, hc⟩
    exact ⟨c, by simpa using hc⟩
  classical
  choose c_fn hc_fn using hcoeff
  refine ⟨∑ i ∈ Finset.range (4 * s + 1), Polynomial.C (c_fn i) * Polynomial.X ^ i, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hi : i ≤ 4 * s
  · rw [Finset.sum_eq_single i]
    · simp [hc_fn i]
    · intro b _ hne; simp [hne.symm]
    · intro hnot; simp only [Finset.mem_range] at hnot; omega
  · rw [Finset.sum_eq_zero]
    · rw [map_zero, laurentTrunc, truncRev_coeff, ite_eq_right (fun h => absurd h hi)]
    · intro b hb
      simp only [Finset.mem_range] at hb
      have hne : b ≠ i := by omega
      rw [ite_eq_right (fun h => absurd h.symm hne), mul_zero]

/-- **Theorem 1.2 — Branch 1b (`r = 4s + 2`, `k = 8s + 4`):**
`laurentDenom (4 * s + 2) = 2 ^ padicValNat 2 (2 * s + 1).factorial`. -/
theorem laurentDenom_mod_four_eq_two (s : ℕ) :
    laurentDenom (4 * s + 2) = 2 ^ padicValNat 2 (2 * s + 1).factorial := by
  set r := 4 * s + 2
  set m := 2 * s + 1
  set E := padicValNat 2 m.factorial
  set u : PowerSeries ℤ := 1 + PowerSeries.C ((2 * r + 1 : ℕ) : ℤ) * PowerSeries.X
  set uinv : PowerSeries ℤ := PowerSeries.invOfUnit u 1
  set z : PowerSeries ℤ := PowerSeries.X ^ 2 * uinv
  set uQ : PowerSeries ℚ := u.map (Int.castRingHom ℚ)
  set uinvQ : PowerSeries ℚ := uinv.map (Int.castRingHom ℚ)
  set zQ : PowerSeries ℚ := PowerSeries.X ^ 2 * uinvQ
  have hzQ_eq : zQ = z.map (Int.castRingHom ℚ) := by
    simp [z, zQ, uinvQ, map_mul, map_pow]
  have huinv : u * uinv = 1 := PowerSeries.mul_invOfUnit u 1 (by simp [u])
  have huinvQ : uQ * uinvQ = 1 := by
    rw [← map_mul, huinv, map_one]
  set T : PowerSeries ℤ := PowerSeries.X
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T]
  obtain ⟨W0, hW0, hblk⟩ := four_block_mod_four m T hT0 s
  have hsplit : Finset.Icc 1 r = Finset.Icc 1 (4 * s) ∪ {4 * s + 1, 4 * s + 2} := by
    ext j; simp only [r, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (4 * s)) {4 * s + 1, 4 * s + 2} := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  have hc1_dvd : 4 ∣ (4 * s + 1) * (2 * r + 1 - (4 * s + 1)) := by
    have : 4 ∣ (2 * r + 1 - (4 * s + 1)) := by omega
    exact dvd_mul_of_dvd_right this _
  rcases hc1_dvd with ⟨q1, hq1⟩
  set W1 : PowerSeries ℤ := PowerSeries.C (q1 : ℤ) * T
  have hW1 : PowerSeries.constantCoeff W1 = 0 := by simp [W1, T]
  set W : PowerSeries ℤ := W0 + W1 + 4 * W0 * W1
  have hW : PowerSeries.constantCoeff W = 0 := by simp [W, map_add, map_mul, hW0, hW1]
  set dstar : ℕ := (2 * s + 1) * (4 * s + 3)
  have hdstar_odd : Odd (dstar : ℤ) := by
    refine ⟨(4 * s ^ 2 + 5 * s + 1 : ℤ), ?_⟩
    simp only [dstar]; push_cast; ring
  have hc2_eq : (4 * s + 2) * (2 * r + 1 - (4 * s + 2)) = 2 * dstar := by
    have : 2 * r + 1 - (4 * s + 2) = 4 * s + 3 := by omega
    rw [this]; simp only [dstar]; ring
  have hprod_T : ∏ j ∈ Finset.Icc 1 r,
      (1 + PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℤ) * T) =
      (1 + PowerSeries.C ((2 * dstar : ℕ) : ℤ) * T) * (1 + 4 * W) := by
    rw [hsplit, Finset.prod_union hdisj]
    have h4m : 4 * m = 2 * r := by omega
    rw [← h4m, hblk, Finset.prod_insert (by simp), Finset.prod_singleton]
    have hf1 : (1 + PowerSeries.C (((4 * s + 1) * (4 * m + 1 - (4 * s + 1)) : ℕ) : ℤ) * T) =
        1 + 4 * W1 := by
      rw [h4m, hq1]; simp only [W1, Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat]
      change 1 + (4 : PowerSeries ℤ) * PowerSeries.C (q1 : ℤ) * T = 1 + 4 * (PowerSeries.C (q1 : ℤ) * T)
      ring
    have hf2 : (1 + PowerSeries.C (((4 * s + 2) * (4 * m + 1 - (4 * s + 2)) : ℕ) : ℤ) * T) =
        1 + PowerSeries.C ((2 * dstar : ℕ) : ℤ) * T := by
      rw [h4m, hc2_eq]
    rw [hf1, hf2]
    simp only [W]; ring
  set α : PowerSeries ℚ :=
    PowerSeries.rescale ((2 * dstar : ℕ) : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  have hWsubst : PowerSeries.HasSubst W := PowerSeries.HasSubst.of_constantCoeff_zero' hW
  set Bint : PowerSeries ℤ := PowerSeries.subst W sqrtOneAddFourX
  set B : PowerSeries ℚ := Bint.map (Int.castRingHom ℚ)
  set H : PowerSeries ℚ := α * B
  have hα0 : PowerSeries.constantCoeff α = 1 := by
    rw [constantCoeff_rescale', PowerSeries.binomialSeries_constantCoeff]
  have hα_sq : α ^ 2 = 1 + PowerSeries.C ((2 * dstar : ℕ) : ℚ) * PowerSeries.X := by
    rw [sq, ← map_mul, ← PowerSeries.binomialSeries_add]
    have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℕ) := by norm_num
    rw [hhalf, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, PowerSeries.rescale_X]
  have hBint0 : PowerSeries.constantCoeff Bint = 1 := by
    rw [show Bint = PowerSeries.subst W sqrtOneAddFourX from rfl, constantCoeff_subst_zero hW]
    simp [sqrtOneAddFourX]
  have hBint_sq : Bint ^ 2 = 1 + 4 * W := by
    rw [← PowerSeries.subst_pow hWsubst, sqrtOneAddFourX_sq, PowerSeries.subst_add hWsubst]
    have h1 : PowerSeries.subst W (1 : PowerSeries ℤ) = 1 := by
      rw [← PowerSeries.coe_substAlgHom hWsubst, map_one]
    have h4 : PowerSeries.subst W ((4 : PowerSeries ℤ) * PowerSeries.X) = 4 * W := by
      rw [← PowerSeries.coe_substAlgHom hWsubst, map_mul, map_ofNat, PowerSeries.coe_substAlgHom,
        subst_X_eq hWsubst]
    rw [h1, h4]
  have hH0 : PowerSeries.constantCoeff H = 1 := by
    rw [show H = α * B from rfl, map_mul, hα0, one_mul,
      show B = Bint.map (Int.castRingHom ℚ) from rfl, constantCoeff_map', hBint0, map_one]
  have hH_sq : H ^ 2 = (∏ j ∈ Finset.Icc 1 r,
      (1 + PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℤ) * T)).map (Int.castRingHom ℚ) := by
    rw [hprod_T, map_mul, mul_pow, hα_sq]
    congr 1
    · rw [map_add, map_one, map_mul, PowerSeries.map_C, show T = PowerSeries.X from rfl,
        PowerSeries.map_X]
      simp [eq_intCast]
    · simp only [B, ← map_pow, hBint_sq, map_add, map_one, map_mul, map_ofNat]
  have hzQ0 : PowerSeries.constantCoeff zQ = 0 := by simp [zQ, map_mul, map_pow]
  have hzQ_subst : PowerSeries.HasSubst zQ := PowerSeries.HasSubst.of_constantCoeff_zero' hzQ0
  set S : PowerSeries ℚ := uQ ^ m * PowerSeries.subst zQ H
  have hS0 : PowerSeries.constantCoeff S = 1 := by
    rw [show S = uQ ^ m * PowerSeries.subst zQ H from rfl, map_mul, map_pow,
      constantCoeff_subst_zero hzQ0, hH0, mul_one,
      show uQ = u.map (Int.castRingHom ℚ) from rfl, constantCoeff_map']
    simp [u]
  have hS_sq : S ^ 2 = (brocardRevPolyQ (2 * r) : PowerSeries ℚ) := by
    rw [brocardRevPolyQ_eq_map, ← map_coe_polynomial, brocardRevPoly_pair_factorization r]
    rw [mul_pow, ← pow_mul, show m * 2 = r by omega, map_mul, map_pow]
    congr 1
    rw [← PowerSeries.subst_pow hzQ_subst, hH_sq]
    rw [map_prod, map_prod, ← PowerSeries.coe_substAlgHom hzQ_subst, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, T,
      PowerSeries.coe_substAlgHom, subst_X_eq hzQ_subst]
    have hc : PowerSeries.subst zQ (PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℚ)) =
        PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℚ) := by
      rw [← PowerSeries.coe_substAlgHom hzQ_subst]
      exact AlgHom.commutes (PowerSeries.substAlgHom hzQ_subst) _
    rw [show (Int.castRingHom ℚ) ↑(j * (2 * r + 1 - j)) = ((j * (2 * r + 1 - j) : ℕ) : ℚ) by
      simp [eq_intCast], hc, hzQ_eq, ← map_mul]
  have hSeq : S = laurentSeries r :=
    powerSeries_sqrt_unique hS0 (laurentSeries_constantCoeff r)
      (hS_sq.trans (laurentSeries_sq r).symm)
  obtain ⟨T_even, hTeven0, hsqrt_even⟩ := sqrtOneAddFourX_eq_one_add_two_mul
  set Tev : PowerSeries ℤ := PowerSeries.subst W T_even
  have hTev0 : PowerSeries.constantCoeff Tev = 0 := by
    rw [show Tev = PowerSeries.subst W T_even from rfl, constantCoeff_subst_zero hW, hTeven0]
  have hBint_even : Bint = 1 + 2 * Tev := by
    simp only [Bint, Tev, hsqrt_even, PowerSeries.subst_add hWsubst]
    have h1 : PowerSeries.subst W (1 : PowerSeries ℤ) = 1 := by
      rw [← PowerSeries.coe_substAlgHom hWsubst, map_one]
    have h2 : PowerSeries.subst W ((2 : PowerSeries ℤ) * T_even) =
        2 * PowerSeries.subst W T_even := by
      rw [← PowerSeries.coe_substAlgHom hWsubst, map_mul, map_ofNat]
    rw [h1, h2]
  have hα_exact : ∀ t : ℕ, ∃ c : ℤ, Odd c ∧
      ((2 ^ padicValNat 2 t.factorial : ℕ) : ℚ) * PowerSeries.coeff t α = (c : ℚ) := by
    intro t
    obtain ⟨c₀, hc₀odd, hc₀⟩ := two_pow_val_mul_two_pow_choose_half_odd t
    refine ⟨(dstar : ℤ) ^ t * c₀, hdstar_odd.pow.mul hc₀odd, ?_⟩
    simp only [α, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    push_cast
    calc (2 : ℚ) ^ padicValNat 2 t.factorial *
          ((2 * (dstar : ℚ)) ^ t * Ring.choose (1 / 2 : ℚ) t)
        = (dstar : ℚ) ^ t * (((2 ^ padicValNat 2 t.factorial : ℕ) : ℚ) *
            ((2 : ℚ) ^ t * Ring.choose (1 / 2 : ℚ) t)) := by
          rw [mul_pow]; push_cast; ring
      _ = (dstar : ℚ) ^ t * (c₀ : ℚ) := by rw [hc₀]
  have hH_props : ∀ n ≤ m, ∃ c : ℤ,
      ((2 ^ E : ℕ) : ℚ) * PowerSeries.coeff n H = (c : ℚ) ∧ (n = m → Odd c) := by
    intro n hn
    have hcoeffH : PowerSeries.coeff n H = PowerSeries.coeff n α +
        2 * ∑ ab ∈ Finset.antidiagonal n,
          PowerSeries.coeff ab.1 α * ((PowerSeries.coeff ab.2 Tev : ℤ) : ℚ) := by
      have hBmap : B = 1 + 2 * Tev.map (Int.castRingHom ℚ) := by
        simp [B, hBint_even, map_add, map_one, map_mul, map_ofNat]
      rw [show H = α * (1 + 2 * Tev.map (Int.castRingHom ℚ)) from by rw [← hBmap]]
      rw [mul_add, mul_one, map_add, mul_left_comm, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_mul]
      simp_rw [PowerSeries.coeff_map, eq_intCast]
    obtain ⟨cn, hcn_odd, hcn⟩ := hα_exact n
    have hvn : padicValNat 2 n.factorial ≤ E := padicValNat_two_factorial_mono hn
    have hmain : ((2 ^ E : ℕ) : ℚ) * PowerSeries.coeff n α =
        ((((2 ^ (E - padicValNat 2 n.factorial) : ℕ) : ℤ) * cn : ℤ) : ℚ) := by
      have hpow : ((2 ^ E : ℕ) : ℚ) = ((2 ^ (E - padicValNat 2 n.factorial) : ℕ) : ℚ) *
          ((2 ^ padicValNat 2 n.factorial : ℕ) : ℚ) := by
        push_cast; rw [← pow_add, Nat.sub_add_cancel hvn]
      rw [hpow, mul_assoc, hcn]
      push_cast; rfl
    have htail : ∀ ab ∈ Finset.antidiagonal n, ∃ t : ℤ,
        ((2 ^ E : ℕ) : ℚ) * (PowerSeries.coeff ab.1 α * ((PowerSeries.coeff ab.2 Tev : ℤ) : ℚ)) =
          (t : ℚ) := by
      intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      obtain ⟨ca, _, hca⟩ := hα_exact ab.1
      have hva : padicValNat 2 ab.1.factorial ≤ E := padicValNat_two_factorial_mono (by omega)
      set tv : ℤ := PowerSeries.coeff ab.2 Tev
      refine ⟨((2 ^ (E - padicValNat 2 ab.1.factorial) : ℕ) : ℤ) * ca * tv, ?_⟩
      have hpow : ((2 ^ E : ℕ) : ℚ) = ((2 ^ (E - padicValNat 2 ab.1.factorial) : ℕ) : ℚ) *
          ((2 ^ padicValNat 2 ab.1.factorial : ℕ) : ℚ) := by
        push_cast; rw [← pow_add, Nat.sub_add_cancel hva]
      rw [hpow]
      push_cast
      calc (2 : ℚ) ^ (E - padicValNat 2 ab.1.factorial) * (2 : ℚ) ^ padicValNat 2 ab.1.factorial *
            (PowerSeries.coeff ab.1 α * (tv : ℚ))
          = (2 : ℚ) ^ (E - padicValNat 2 ab.1.factorial) *
              (((2 ^ padicValNat 2 ab.1.factorial : ℕ) : ℚ) * PowerSeries.coeff ab.1 α) *
              (tv : ℚ) := by push_cast; ring
        _ = (2 : ℚ) ^ (E - padicValNat 2 ab.1.factorial) * (ca : ℚ) * (tv : ℚ) := by rw [hca]
    classical
    choose t_fn ht_fn using htail
    set Tsum : ℤ := ∑ ab ∈ (Finset.antidiagonal n).attach, t_fn ab.1 ab.2
    refine ⟨((2 ^ (E - padicValNat 2 n.factorial) : ℕ) : ℤ) * cn + 2 * Tsum, ?_, ?_⟩
    · rw [hcoeffH, mul_add, hmain]
      have hts : ((2 ^ E : ℕ) : ℚ) * (2 * ∑ ab ∈ Finset.antidiagonal n,
            PowerSeries.coeff ab.1 α * ((PowerSeries.coeff ab.2 Tev : ℤ) : ℚ)) =
          2 * (Tsum : ℚ) := by
        rw [mul_left_comm, Finset.mul_sum, ← Finset.sum_attach (Finset.antidiagonal n)]
        simp only [Tsum, Int.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun ab _ => ht_fn ab.1 ab.2
      rw [hts]
      push_cast; rfl
    · intro hnm
      subst hnm
      simp only [E, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
      rcases hcn_odd with ⟨k, hk⟩
      exact ⟨k + Tsum, by omega⟩
  have hpow_int : ∀ d ≤ m, uQ ^ m * zQ ^ d =
      ((PowerSeries.X ^ (2 * d) * u ^ (m - d) : PowerSeries ℤ).map (Int.castRingHom ℚ)) := by
    intro d hd
    have hzpow : zQ ^ d = PowerSeries.X ^ (2 * d) * uinvQ ^ d := by
      simp only [zQ, mul_pow, ← pow_mul]
    rw [hzpow, map_mul, map_pow, map_pow, PowerSeries.map_X]
    have hsplit_u : uQ ^ m = uQ ^ (m - d) * uQ ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [hsplit_u]
    calc uQ ^ (m - d) * uQ ^ d * (PowerSeries.X ^ (2 * d) * uinvQ ^ d)
        = PowerSeries.X ^ (2 * d) * uQ ^ (m - d) * (uQ * uinvQ) ^ d := by rw [mul_pow]; ring
      _ = PowerSeries.X ^ (2 * d) * uQ ^ (m - d) := by rw [huinvQ, one_pow, mul_one]
  have hclear : PolyClearedBy (2 ^ E) (laurentTrunc r) := by
    intro i
    rw [laurentTrunc, truncRev_coeff]
    by_cases hi : i ≤ r
    · simp only [hi, ↓reduceIte, ← hSeq]
      set t := r - i
      rw [show S = uQ ^ m * PowerSeries.subst (PowerSeries.X ^ 2 * uinvQ) H from rfl,
        coeff_mul_subst_X_sq_mul]
      have hterm : ∀ d ∈ Finset.range (t / 2 + 1), ∃ c : ℤ,
          ((2 ^ E : ℕ) : ℚ) * (PowerSeries.coeff d H *
            PowerSeries.coeff t (uQ ^ m * zQ ^ d)) = (c : ℚ) := by
        intro d hd
        simp only [Finset.mem_range] at hd
        have hdm : d ≤ m := by omega
        obtain ⟨cd, hcd, _⟩ := hH_props d hdm
        rw [hpow_int d hdm, PowerSeries.coeff_map, eq_intCast]
        refine ⟨cd * PowerSeries.coeff t (PowerSeries.X ^ (2 * d) * u ^ (m - d)), ?_⟩
        rw [Int.cast_mul, ← mul_assoc, hcd]
      classical
      choose c_fn hc_fn using hterm
      refine ⟨∑ d ∈ (Finset.range (t / 2 + 1)).attach, c_fn d.1 d.2, ?_⟩
      rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach (Finset.range (t / 2 + 1))]
      refine Finset.sum_congr rfl fun d _ => hc_fn d.1 d.2
    · simp only [hi, ↓reduceIte]; exact ⟨0, by simp⟩
  have hcoeff0 : (laurentTrunc r).coeff 0 = PowerSeries.coeff m H := by
    rw [laurentTrunc, truncRev_coeff_zero, ← hSeq]
    rw [show S = uQ ^ m * PowerSeries.subst (PowerSeries.X ^ 2 * uinvQ) H from rfl,
      coeff_mul_subst_X_sq_mul]
    have hdiv : r / 2 = m := by omega
    rw [hdiv]
    rw [Finset.sum_eq_single m]
    · rw [hpow_int m le_rfl, Nat.sub_self, pow_zero, mul_one, map_pow, PowerSeries.map_X,
        show 2 * m = r by omega, PowerSeries.coeff_X_pow_self, mul_one]
    · intro d hd hne
      simp only [Finset.mem_range] at hd
      have hdm : d < m := by omega
      rw [hpow_int d (le_of_lt hdm), PowerSeries.coeff_map]
      have hupoly : u = ((1 + Polynomial.C ((2 * r + 1 : ℕ) : ℤ) * Polynomial.X : Polynomial ℤ) :
          PowerSeries ℤ) := by
        rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_X]
      have hzero : PowerSeries.coeff r (PowerSeries.X ^ (2 * d) * u ^ (m - d)) = 0 := by
        rw [hupoly, ← Polynomial.coe_X, ← Polynomial.coe_pow, ← Polynomial.coe_pow,
          ← Polynomial.coe_mul, Polynomial.coeff_coe]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hlin : (1 + Polynomial.C ((2 * r + 1 : ℕ) : ℤ) * Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, true_and]
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        calc (Polynomial.X ^ (2 * d) *
              (1 + Polynomial.C ((2 * r + 1 : ℕ) : ℤ) * Polynomial.X) ^ (m - d)).natDegree
            ≤ (Polynomial.X ^ (2 * d) : Polynomial ℤ).natDegree +
              ((1 + Polynomial.C ((2 * r + 1 : ℕ) : ℤ) * Polynomial.X) ^ (m - d)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 2 * d + (m - d) * (1 + Polynomial.C ((2 * r + 1 : ℕ) : ℤ) * Polynomial.X).natDegree := by
              rw [Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_left Polynomial.natDegree_pow_le _
          _ ≤ 2 * d + (m - d) * 1 :=
              Nat.add_le_add_left (Nat.mul_le_mul_left (m - d) hlin) _
          _ < r := by omega
      rw [hzero, map_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  obtain ⟨cm, hcm, hcm_odd⟩ := hH_props m le_rfl
  have hden0 : ((laurentTrunc r).coeff 0).den = 2 ^ E := by
    rw [hcoeff0]
    exact rat_den_eq_two_pow_of_odd (hcm_odd rfl) hcm
  have h1 : laurentDenom r ∣ 2 ^ E := (polyClearedBy_laurentTrunc_iff r (2 ^ E)).mp hclear
  have h2 : 2 ^ E ∣ laurentDenom r := by
    have hmem : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have hdiv : ((laurentTrunc r).coeff 0).den ∣ laurentDenom r := Finset.dvd_lcm hmem
    rwa [hden0] at hdiv
  exact Nat.dvd_antisymm h1 h2

/-- **Theorem 1.2 — Branch 2 (`r = 2m + 1` odd, `k = 4m + 2`):**
`laurentDenom (2 * m + 1) = 2 ^ (2 * (2 * m + 1) - binDigitSum (2 * m + 1))`. -/
theorem laurentDenom_odd (m : ℕ) :
    laurentDenom (2 * m + 1) = 2 ^ (2 * (2 * m + 1) - binDigitSum (2 * m + 1)) := by
  set r := 2 * m + 1
  set E := r + padicValNat 2 r.factorial
  have hE_eq : E = 2 * r - binDigitSum r := add_padicValNat_two_factorial r
  rw [← hE_eq]
  set c_lin : ℚ := ((2 * r + 1 : ℕ) : ℚ)
  have hc_lin_odd : Odd ((2 * r + 1 : ℕ) : ℤ) := ⟨(r : ℤ), by push_cast; ring⟩
  set u : PowerSeries ℤ := 1 + PowerSeries.C ((2 * r + 1 : ℕ) : ℤ) * PowerSeries.X
  set uinv : PowerSeries ℤ := PowerSeries.invOfUnit u 1
  set z : PowerSeries ℤ := PowerSeries.X ^ 2 * uinv
  set uQ : PowerSeries ℚ := u.map (Int.castRingHom ℚ)
  set uinvQ : PowerSeries ℚ := uinv.map (Int.castRingHom ℚ)
  set zQ : PowerSeries ℚ := PowerSeries.X ^ 2 * uinvQ
  have hzQ_eq : zQ = z.map (Int.castRingHom ℚ) := by simp [z, zQ, uinvQ, map_mul, map_pow]
  have huinv : u * uinv = 1 := PowerSeries.mul_invOfUnit u 1 (by simp [u])
  have huinvQ : uQ * uinvQ = 1 := by rw [← map_mul, huinv, map_one]
  let b : ℚ → PowerSeries ℚ := fun α =>
    PowerSeries.rescale c_lin (PowerSeries.binomialSeries ℚ α)
  have hb_add : ∀ α β : ℚ, b (α + β) = b α * b β := fun α β => by
    simp only [b, PowerSeries.binomialSeries_add, map_mul]
  have hb_zero : b 0 = 1 := by simp [b]
  have hb_one : b 1 = uQ := by
    have h1 : (1 : ℚ) = (1 : ℕ) := by norm_num
    simp only [b, h1, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one,
      PowerSeries.rescale_X, uQ, u, c_lin, map_mul, PowerSeries.map_C, PowerSeries.map_X]
    simp
  have hb_neg_one : b (-1) = uinvQ := by
    have hmul : uQ * b (-1) = 1 := by
      rw [← hb_one, ← hb_add, add_neg_cancel, hb_zero]
    calc b (-1) = 1 * b (-1) := (one_mul _).symm
      _ = (uinvQ * uQ) * b (-1) := by rw [mul_comm uinvQ uQ, huinvQ]
      _ = uinvQ * (uQ * b (-1)) := by ring
      _ = uinvQ := by rw [hmul, mul_one]
  have hb_pow_neg_one : ∀ d : ℕ, b (-1) ^ d = b (-(d : ℚ)) := by
    intro d
    induction d with
    | zero => simp [hb_zero]
    | succ d ih =>
      rw [pow_succ, ih, ← hb_add]
      congr 1; push_cast; ring
  let F_j : ℕ → PowerSeries ℚ := fun j =>
    PowerSeries.rescale ((j * (2 * r + 1 - j) : ℕ) : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  set G : PowerSeries ℚ := ∏ j ∈ Finset.Icc 1 r, F_j j
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [show F_j j = _ from rfl, constantCoeff_rescale', PowerSeries.binomialSeries_constantCoeff]
  have hG_sq : G ^ 2 = (∏ j ∈ Finset.Icc 1 r,
      (1 + PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℤ) * PowerSeries.X)).map
      (Int.castRingHom ℚ) := by
    rw [show G = ∏ j ∈ Finset.Icc 1 r, F_j j from rfl, ← Finset.prod_pow, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [F_j, sq, ← map_mul, ← PowerSeries.binomialSeries_add]
    have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℕ) := by norm_num
    rw [hhalf, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, PowerSeries.rescale_X]
    rw [map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X]
    simp [eq_intCast]
  have hzQ0 : PowerSeries.constantCoeff zQ = 0 := by simp [zQ, map_mul, map_pow]
  have hzQ_subst : PowerSeries.HasSubst zQ := PowerSeries.HasSubst.of_constantCoeff_zero' hzQ0
  set S : PowerSeries ℚ := b ((r : ℚ) / 2) * PowerSeries.subst zQ G
  have hS0 : PowerSeries.constantCoeff S = 1 := by
    rw [show S = b ((r : ℚ) / 2) * PowerSeries.subst zQ G from rfl, map_mul,
      constantCoeff_subst_zero hzQ0, hG0, mul_one,
      show b ((r : ℚ) / 2) = _ from rfl, constantCoeff_rescale',
      PowerSeries.binomialSeries_constantCoeff]
  have hS_sq : S ^ 2 = (brocardRevPolyQ (2 * r) : PowerSeries ℚ) := by
    rw [brocardRevPolyQ_eq_map, ← map_coe_polynomial, brocardRevPoly_pair_factorization r]
    rw [mul_pow, map_mul, map_pow]
    congr 1
    · rw [sq, ← hb_add, show (r : ℚ) / 2 + (r : ℚ) / 2 = (r : ℕ) by ring]
      have hbr : b (r : ℕ) = uQ ^ r := by
        simp only [b, PowerSeries.binomialSeries_nat, map_pow]
        have h1 : PowerSeries.rescale c_lin (1 + PowerSeries.X) = uQ := by
          have hb1 : PowerSeries.rescale c_lin (PowerSeries.binomialSeries ℚ ((1 : ℕ) : ℚ)) = uQ := by
            simpa [b] using hb_one
          rwa [PowerSeries.binomialSeries_nat, pow_one] at hb1
        rw [h1]
      exact hbr
    · rw [← PowerSeries.subst_pow hzQ_subst, hG_sq, map_prod, map_prod,
        ← PowerSeries.coe_substAlgHom hzQ_subst, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
        PowerSeries.coe_substAlgHom, subst_X_eq hzQ_subst]
      have hc : PowerSeries.subst zQ (PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℚ)) =
          PowerSeries.C ((j * (2 * r + 1 - j) : ℕ) : ℚ) := by
        rw [← PowerSeries.coe_substAlgHom hzQ_subst]
        exact AlgHom.commutes (PowerSeries.substAlgHom hzQ_subst) _
      rw [show (Int.castRingHom ℚ) ↑(j * (2 * r + 1 - j)) = ((j * (2 * r + 1 - j) : ℕ) : ℚ) by
        simp [eq_intCast], hc, hzQ_eq, ← map_mul]
  have hSeq : S = laurentSeries r :=
    powerSeries_sqrt_unique hS0 (laurentSeries_constantCoeff r)
      (hS_sq.trans (laurentSeries_sq r).symm)
  have hFj_clear : ∀ j ∈ Finset.Icc 1 r, ∀ t : ℕ,
      IsClearedBy (2 ^ padicValNat 2 t.factorial) (PowerSeries.coeff t (F_j j)) := by
    intro j hj t
    have heven : 2 ∣ j * (2 * r + 1 - j) := by
      simp only [Finset.mem_Icc] at hj
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (2 * r + 1 - j), by rw [hk]; ring⟩
      · have : 2 ∣ (2 * r + 1 - j) := by omega
        exact dvd_mul_of_dvd_right this j
    rcases heven with ⟨dj, hdj⟩
    obtain ⟨c₀, _, hc₀⟩ := two_pow_val_mul_two_pow_choose_half_odd t
    refine ⟨(dj : ℤ) ^ t * c₀, ?_⟩
    simp only [F_j, hdj, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
      smul_eq_mul, mul_one]
    push_cast
    calc (2 : ℚ) ^ padicValNat 2 t.factorial *
          ((2 * (dj : ℚ)) ^ t * Ring.choose (1 / 2 : ℚ) t)
        = (dj : ℚ) ^ t * (((2 ^ padicValNat 2 t.factorial : ℕ) : ℚ) *
            ((2 : ℚ) ^ t * Ring.choose (1 / 2 : ℚ) t)) := by
          rw [mul_pow]; push_cast; ring
      _ = (dj : ℚ) ^ t * (c₀ : ℚ) := by rw [hc₀]
  have hmul_clear : ∀ P₁ P₂ : PowerSeries ℚ,
      (∀ t, IsClearedBy (2 ^ padicValNat 2 t.factorial) (PowerSeries.coeff t P₁)) →
      (∀ t, IsClearedBy (2 ^ padicValNat 2 t.factorial) (PowerSeries.coeff t P₂)) →
      ∀ n, IsClearedBy (2 ^ padicValNat 2 n.factorial) (PowerSeries.coeff n (P₁ * P₂)) := by
    intro P₁ P₂ h1 h2 n
    rw [PowerSeries.coeff_mul]
    have hterm : ∀ ab ∈ Finset.antidiagonal n, ∃ c : ℤ,
        ((2 ^ padicValNat 2 n.factorial : ℕ) : ℚ) *
          (PowerSeries.coeff ab.1 P₁ * PowerSeries.coeff ab.2 P₂) = (c : ℚ) := by
      intro ab hab
      rw [Finset.mem_antidiagonal] at hab
      rcases h1 ab.1 with ⟨c1, hc1⟩
      rcases h2 ab.2 with ⟨c2, hc2⟩
      have hvle : padicValNat 2 ab.1.factorial + padicValNat 2 ab.2.factorial ≤
          padicValNat 2 n.factorial := by
        rw [← hab]; exact padicValNat_two_factorial_add_le ab.1 ab.2
      set rem := padicValNat 2 n.factorial -
          (padicValNat 2 ab.1.factorial + padicValNat 2 ab.2.factorial)
      refine ⟨((2 ^ rem : ℕ) : ℤ) * c1 * c2, ?_⟩
      have hpow : ((2 ^ padicValNat 2 n.factorial : ℕ) : ℚ) =
          ((2 ^ rem : ℕ) : ℚ) * ((2 ^ padicValNat 2 ab.1.factorial : ℕ) : ℚ) *
          ((2 ^ padicValNat 2 ab.2.factorial : ℕ) : ℚ) := by
        push_cast; rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel hvle]
      rw [hpow]
      calc ((2 ^ rem : ℕ) : ℚ) * ((2 ^ padicValNat 2 ab.1.factorial : ℕ) : ℚ) *
            ((2 ^ padicValNat 2 ab.2.factorial : ℕ) : ℚ) *
            (PowerSeries.coeff ab.1 P₁ * PowerSeries.coeff ab.2 P₂)
          = ((2 ^ rem : ℕ) : ℚ) *
            (((2 ^ padicValNat 2 ab.1.factorial : ℕ) : ℚ) * PowerSeries.coeff ab.1 P₁) *
            (((2 ^ padicValNat 2 ab.2.factorial : ℕ) : ℚ) * PowerSeries.coeff ab.2 P₂) := by ring
        _ = ((2 ^ rem : ℕ) : ℚ) * (c1 : ℚ) * (c2 : ℚ) := by rw [hc1, hc2]
        _ = (((2 ^ rem : ℕ) : ℤ) * c1 * c2 : ℤ) := by push_cast; rfl
    classical
    choose c_fn hc_fn using hterm
    refine ⟨∑ ab ∈ (Finset.antidiagonal n).attach, c_fn ab.1 ab.2, ?_⟩
    rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach (Finset.antidiagonal n)]
    refine Finset.sum_congr rfl fun ab _ => hc_fn ab.1 ab.2
  have hG_clear : ∀ n : ℕ, IsClearedBy (2 ^ padicValNat 2 n.factorial) (PowerSeries.coeff n G) := by
    have hprod_ind : ∀ (I : Finset ℕ),
        (∀ j ∈ I, ∀ t, IsClearedBy (2 ^ padicValNat 2 t.factorial) (PowerSeries.coeff t (F_j j))) →
        ∀ n, IsClearedBy (2 ^ padicValNat 2 n.factorial) (PowerSeries.coeff n (∏ j ∈ I, F_j j)) := by
      intro I
      induction I using Finset.induction_on with
      | empty =>
        intro _ n
        by_cases hn : n = 0
        · subst hn; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [PowerSeries.coeff_one, hn]⟩
      | @insert a I ha ih =>
        intro hI n
        rw [Finset.prod_insert ha]
        exact hmul_clear (F_j a) (∏ j ∈ I, F_j j)
          (hI a (Finset.mem_insert_self a I))
          (ih fun j hj => hI j (Finset.mem_insert_of_mem hj)) n
    exact hprod_ind (Finset.Icc 1 r) hFj_clear
  have hshift : ∀ (t d : ℕ), 2 * d ≤ t →
      PowerSeries.coeff t (b ((r : ℚ) / 2) * zQ ^ d) =
        c_lin ^ (t - 2 * d) * Ring.choose ((((r : ℤ) - 2 * (d : ℤ) : ℤ) : ℚ) / 2) (t - 2 * d) := by
    intro t d hd
    have hzpow : b ((r : ℚ) / 2) * zQ ^ d =
        PowerSeries.X ^ (2 * d) * b ((((r : ℤ) - 2 * (d : ℤ) : ℤ) : ℚ) / 2) := by
      have hzpow' : zQ ^ d = PowerSeries.X ^ (2 * d) * b (-1) ^ d := by
        simp only [zQ, mul_pow, ← pow_mul, hb_neg_one]
      rw [hzpow', hb_pow_neg_one]
      calc b ((r : ℚ) / 2) * (PowerSeries.X ^ (2 * d) * b (-(d : ℚ)))
          = PowerSeries.X ^ (2 * d) * (b ((r : ℚ) / 2) * b (-(d : ℚ))) := by ring
        _ = PowerSeries.X ^ (2 * d) * b ((r : ℚ) / 2 + -(d : ℚ)) := by rw [← hb_add]
        _ = PowerSeries.X ^ (2 * d) * b ((((r : ℤ) - 2 * (d : ℤ) : ℤ) : ℚ) / 2) := by
          congr 2; push_cast; ring
    rw [hzpow, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (2 * d, t - 2 * d)]
    · simp only [PowerSeries.coeff_X_pow_self, one_mul, b, PowerSeries.coeff_rescale,
        PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    · intro ab hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hne1 : ab.1 ≠ 2 * d := by
        intro heq
        apply hne
        ext <;> dsimp <;> omega
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h => absurd h hne1), zero_mul]
    · intro hnot
      rw [Finset.mem_antidiagonal] at hnot
      omega
  have hterm_props : ∀ (t : ℕ), t ≤ r → ∀ d ∈ Finset.range (t / 2 + 1),
      ∃ c : ℤ, ((2 ^ E : ℕ) : ℚ) * (PowerSeries.coeff d G *
        PowerSeries.coeff t (b ((r : ℚ) / 2) * zQ ^ d)) = (c : ℚ) ∧
        (t = r → d = 0 → Odd c) ∧ (t = r → 1 ≤ d → Even c) := by
    intro t ht d hd
    simp only [Finset.mem_range] at hd
    have h2d : 2 * d ≤ t := by omega
    set s := t - 2 * d
    rw [hshift t d h2d]
    have hodd_a : Odd ((r : ℤ) - 2 * (d : ℤ)) :=
      ⟨(m : ℤ) - (d : ℤ), by simp only [r]; push_cast; ring⟩
    obtain ⟨cb, hcb_odd, hcb⟩ := two_pow_mul_choose_odd_half_odd hodd_a s
    obtain ⟨cg, hcg⟩ := hG_clear d
    have hds_le : d + s ≤ r := by omega
    have hvle : padicValNat 2 d.factorial + padicValNat 2 s.factorial ≤ padicValNat 2 r.factorial :=
      le_trans (padicValNat_two_factorial_add_le d s) (padicValNat_two_factorial_mono hds_le)
    have hexp_le : padicValNat 2 d.factorial + (s + padicValNat 2 s.factorial) ≤ E := by
      simp only [E]; omega
    set rem := E - (padicValNat 2 d.factorial + (s + padicValNat 2 s.factorial))
    refine ⟨((2 ^ rem : ℕ) : ℤ) * cg * (((2 * r + 1 : ℕ) : ℤ) ^ s * cb), ?_, ?_, ?_⟩
    · have hpow : ((2 ^ E : ℕ) : ℚ) = ((2 ^ rem : ℕ) : ℚ) *
          ((2 ^ padicValNat 2 d.factorial : ℕ) : ℚ) *
          ((2 ^ (s + padicValNat 2 s.factorial) : ℕ) : ℚ) := by
        push_cast; rw [← pow_add, ← pow_add, add_assoc, Nat.sub_add_cancel hexp_le]
      rw [hpow]
      calc ((2 ^ rem : ℕ) : ℚ) * ((2 ^ padicValNat 2 d.factorial : ℕ) : ℚ) *
            ((2 ^ (s + padicValNat 2 s.factorial) : ℕ) : ℚ) *
            (PowerSeries.coeff d G * (c_lin ^ s *
              Ring.choose ((((r : ℤ) - 2 * (d : ℤ) : ℤ) : ℚ) / 2) s))
          = ((2 ^ rem : ℕ) : ℚ) *
            (((2 ^ padicValNat 2 d.factorial : ℕ) : ℚ) * PowerSeries.coeff d G) *
            (c_lin ^ s * (((2 ^ (s + padicValNat 2 s.factorial) : ℕ) : ℚ) *
              Ring.choose ((((r : ℤ) - 2 * (d : ℤ) : ℤ) : ℚ) / 2) s)) := by ring
        _ = ((2 ^ rem : ℕ) : ℚ) * (cg : ℚ) * (c_lin ^ s * (cb : ℚ)) := by rw [hcg, hcb]
        _ = (((2 ^ rem : ℕ) : ℤ) * cg * (((2 * r + 1 : ℕ) : ℤ) ^ s * cb) : ℤ) := by
          simp only [c_lin]; push_cast; rfl
    · intro htr hd0
      subst htr; subst hd0
      have hs_eq : s = r := by omega
      have hrem0 : rem = 0 := by simp only [rem, hs_eq, E]; simp
      have hcg1 : cg = 1 := by
        have h0 : PowerSeries.coeff 0 G = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
        rw [h0, Nat.factorial_zero] at hcg
        have hp1 : padicValNat 2 1 = 0 := by simp
        rw [hp1, pow_zero, Nat.cast_one, mul_one] at hcg
        exact Int.cast_injective hcg.symm
      rw [hrem0, hcg1, pow_zero, Nat.cast_one, one_mul, one_mul]
      exact (hc_lin_odd.pow).mul hcb_odd
    · intro htr hd1
      have hrem_pos : 1 ≤ rem := by simp only [rem, E]; omega
      have h2dvd : (2 : ℤ) ∣ ((2 ^ rem : ℕ) : ℤ) := by
        obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, by omega⟩
        rw [hk, pow_succ]
        exact ⟨((2 ^ k : ℕ) : ℤ), by push_cast; ring⟩
      rcases h2dvd with ⟨q, hq⟩
      exact ⟨q * cg * (((2 * r + 1 : ℕ) : ℤ) ^ s * cb), by rw [hq]; ring⟩
  have hclear : PolyClearedBy (2 ^ E) (laurentTrunc r) := by
    intro i
    rw [laurentTrunc, truncRev_coeff]
    by_cases hi : i ≤ r
    · simp only [hi, ↓reduceIte, ← hSeq]
      set t := r - i
      rw [show S = b ((r : ℚ) / 2) * PowerSeries.subst (PowerSeries.X ^ 2 * uinvQ) G from rfl,
        coeff_mul_subst_X_sq_mul]
      classical
      choose c_fn hc_fn using fun d (hd : d ∈ Finset.range (t / 2 + 1)) =>
        hterm_props t (by omega) d hd
      refine ⟨∑ d ∈ (Finset.range (t / 2 + 1)).attach, c_fn d.1 d.2, ?_⟩
      rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach (Finset.range (t / 2 + 1))]
      refine Finset.sum_congr rfl fun d _ => (hc_fn d.1 d.2).1
    · simp only [hi, ↓reduceIte]; exact ⟨0, by simp⟩
  have hodd0 : ∃ c : ℤ, Odd c ∧ ((2 ^ E : ℕ) : ℚ) * (laurentTrunc r).coeff 0 = (c : ℚ) := by
    rw [laurentTrunc, truncRev_coeff_zero, ← hSeq]
    rw [show S = b ((r : ℚ) / 2) * PowerSeries.subst (PowerSeries.X ^ 2 * uinvQ) G from rfl,
      coeff_mul_subst_X_sq_mul]
    classical
    choose c_fn hc_fn using fun d (hd : d ∈ Finset.range (r / 2 + 1)) =>
      hterm_props r le_rfl d hd
    have hsum_eq : ((2 ^ E : ℕ) : ℚ) * ∑ d ∈ Finset.range (r / 2 + 1),
        PowerSeries.coeff d G * PowerSeries.coeff r (b ((r : ℚ) / 2) * zQ ^ d) =
        ((∑ d ∈ (Finset.range (r / 2 + 1)).attach, c_fn d.1 d.2 : ℤ) : ℚ) := by
      rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach (Finset.range (r / 2 + 1))]
      refine Finset.sum_congr rfl fun d _ => (hc_fn d.1 d.2).1
    refine ⟨∑ d ∈ (Finset.range (r / 2 + 1)).attach, c_fn d.1 d.2, ?_, hsum_eq⟩
    have h0mem : (⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ :
        {d // d ∈ Finset.range (r / 2 + 1)}) ∈ (Finset.range (r / 2 + 1)).attach :=
      Finset.mem_attach _ _
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0odd : Odd (c_fn 0 (Finset.mem_range.mpr (Nat.succ_pos _))) :=
      (hc_fn 0 (Finset.mem_range.mpr (Nat.succ_pos _))).2.1 rfl rfl
    have heven_tail : Even (∑ d ∈ ((Finset.range (r / 2 + 1)).attach).erase
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩, c_fn d.1 d.2) := by
      have heven_sum : ∀ {ι : Type} (I : Finset ι) (f : ι → ℤ),
          (∀ x ∈ I, Even (f x)) → Even (∑ x ∈ I, f x) := by
        intro ι I f hf
        induction I using Finset.induction_on with
        | empty => simp
        | @insert x I hx ih =>
          rw [Finset.sum_insert hx]
          exact (hf x (Finset.mem_insert_self x I)).add
            (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
      refine heven_sum _ _ fun d hd => ?_
      have hdne : d.1 ≠ 0 := by
        intro h0
        have heq : d = ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ := Subtype.ext h0
        exact (Finset.mem_erase.mp hd).1 heq
      exact (hc_fn d.1 d.2).2.2 rfl (by omega)
    rcases h0odd with ⟨a, ha⟩
    rcases heven_tail with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨c0, hc0_odd, hc0⟩ := hodd0
  have hden0 : ((laurentTrunc r).coeff 0).den = 2 ^ E :=
    rat_den_eq_two_pow_of_odd hc0_odd hc0
  have h1 : laurentDenom r ∣ 2 ^ E := (polyClearedBy_laurentTrunc_iff r (2 ^ E)).mp hclear
  have h2 : 2 ^ E ∣ laurentDenom r := by
    have hmem : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have hdiv : ((laurentTrunc r).coeff 0).den ∣ laurentDenom r := Finset.dvd_lcm hmem
    rwa [hden0] at hdiv
  exact Nat.dvd_antisymm h1 h2

/-- **Theorem 1.2 (Exact All-`r` Mod-8 2-Adic Laurent Denominator Trichotomy).**
For every `r ≥ 1`, the least positive integer denominator `D(2r)` of the unique monic
degree-`r` Laurent square-root truncation `A_r(X)` of `F_{2r}(X)` satisfies:
* `D(8s) = 1`,
* `D(8s + 4) = 2 ^ v₂((r / 2)!)`,
* `D(4m + 2) = 2 ^ (2 * r - s₂(r))`. -/
theorem theorem_1_2_laurent_denom_trichotomy (r : ℕ) :
    laurentDenom r = laurentDenomFormula r := by
  unfold laurentDenomFormula
  by_cases h0 : r % 4 = 0
  · simp only [h0, ↓reduceIte]
    have hr : r = 4 * (r / 4) := by omega
    rw [hr]
    exact laurentDenom_mod_four_eq_zero (r / 4)
  · simp only [h0, ↓reduceIte]
    by_cases h2 : r % 4 = 2
    · simp only [h2, ↓reduceIte]
      set s := r / 4
      have hr : r = 4 * s + 2 := by omega
      have hhalf : r / 2 = 2 * s + 1 := by omega
      rw [hhalf, hr]
      exact laurentDenom_mod_four_eq_two s
    · simp only [h2, ↓reduceIte]
      set m := r / 2
      have hr : r = 2 * m + 1 := by omega
      rw [hr]
      exact laurentDenom_odd m

/-! ### 10. Concrete Values Verified Directly from Theorem 1.2 -/

theorem laurentDenom_one : laurentDenom 1 = 2 := by
  rw [theorem_1_2_laurent_denom_trichotomy]; decide

theorem laurentDenom_two : laurentDenom 2 = 1 := by
  rw [theorem_1_2_laurent_denom_trichotomy]
  simp [laurentDenomFormula]

theorem laurentDenom_three : laurentDenom 3 = 16 := by
  rw [theorem_1_2_laurent_denom_trichotomy]; decide

theorem laurentDenom_four : laurentDenom 4 = 1 := by
  rw [theorem_1_2_laurent_denom_trichotomy]; decide

theorem laurentDenom_six : laurentDenom 6 = 2 := by
  rw [theorem_1_2_laurent_denom_trichotomy]
  simp only [laurentDenomFormula, show (6 : ℕ) % 4 ≠ 0 by decide,
    show (6 : ℕ) % 4 = 2 by decide, ↓reduceIte, show (6 : ℕ) / 2 = 3 by decide]
  rw [padicValNat_two_factorial]
  decide

end BrocardFactorial
