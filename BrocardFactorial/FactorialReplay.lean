/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.PrimorialAndLocal
public import BrocardFactorial.FactorialReplayCore
public import BrocardFactorial.FactorialReplayShard00
public import BrocardFactorial.FactorialReplayShard01
public import BrocardFactorial.FactorialReplayShard02
public import BrocardFactorial.FactorialReplayShard03
public import BrocardFactorial.FactorialReplayShard04
public import BrocardFactorial.FactorialReplayShard05
public import BrocardFactorial.FactorialReplayShard06
public import BrocardFactorial.FactorialReplayShard07
public import BrocardFactorial.FactorialReplayShard08
public import BrocardFactorial.FactorialReplayShard09
public import BrocardFactorial.FactorialReplayShard10
public import BrocardFactorial.FactorialReplayShard11
public import BrocardFactorial.FactorialReplayShard12
public import BrocardFactorial.FactorialReplayShard13
public import BrocardFactorial.FactorialReplayShard14
public import BrocardFactorial.FactorialReplayShard15

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Pure-Kernel Exclusion on `8 ≤ n ≤ 161,000` and Unconditional Theorem 2.3 (`BrocardFactorial.FactorialReplay`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Discharges the finite 19-prime quadratic-residue sieve `NoBrownInInterval 7 161000`
(`8 ≤ n ≤ 161,000`, all `160,993` indices) completely inside the pure Lean 4 kernel:
1. Attests primality (`noDivBlocks`), divisibility of `replayModulus`, and quadratic
   non-residuosity (`powModAux` + Fermat's Little Theorem in `ZMod p`) for all 19 primes
   in `[161009, 161233]`.
2. Composes the 16 parallel zero-Mathlib replay shards (`FactorialReplayShard00`–`15`)
   via `SegmentOK.trans` to prove `no_brown_solutions_8_to_161000 : NoBrownInInterval 7 161000`.
3. Applies `theorem_2_3_of_noBrownInInterval` to obtain the unconditional Reyssat-quality
   ABC barrier `theorem_2_3_reyssat_barrier_unconditional` for every Brown pair `(n, m)`
   with `7 < n` (zero external compute barriers remaining).
-/

@[expose] public section

namespace BrocardFactorial

private lemma factNat_eq_factorial : ∀ n : ℕ, factNat n = n.factorial
  | 0 => rfl
  | n + 1 => by
    simp only [factNat, Nat.factorial_succ, factNat_eq_factorial n]

private lemma prime_of_noDivBlocks {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 402 * 402)
    (hchk : noDivBlocks p 25 2 16 = true) : p.Prime := by
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  let r := p.minFac
  have hrp : r.Prime := Nat.minFac_prime h1
  have hrdvd : r ∣ p := Nat.minFac_dvd p
  have hrsq : r * r ≤ p := by
    have h := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using h
  have hr2 : 2 ≤ r := hrp.two_le
  have hrlt : r < 402 := by nlinarith
  have hmod : p % r = 0 := Nat.mod_eq_zero_of_dvd hrdvd
  exact noDivBlocks_sound p 25 2 16 hchk r hr2 (by omega) hmod

private lemma powModAux_zmod (p : ℕ) :
    ∀ (fuel e base acc : ℕ), e < 2 ^ fuel →
      ((powModAux p fuel e base acc : ℕ) : ZMod p) =
        (acc : ZMod p) * (base : ZMod p) ^ e
  | 0, e, base, acc, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp only [powModAux, ZMod.natCast_mod, pow_zero, mul_one]
  | fuel + 1, e, base, acc, he => by
    have hdiv : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    simp only [powModAux]
    cases hbit : Nat.beq (e % 2) 1 with
    | true =>
      dsimp only [pickNat]
      have hmod1 : e % 2 = 1 := Nat.eq_of_beq_eq_true hbit
      have he_eq : e = 2 * (e / 2) + 1 := by omega
      rw [powModAux_zmod p fuel (e / 2) ((base * base) % p) ((acc * base) % p) hdiv]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      conv_rhs => rw [he_eq]
      rw [pow_succ, pow_mul, sq]
      ring
    | false =>
      dsimp only [pickNat]
      have hmod0 : e % 2 = 0 := by
        have hlt2 : e % 2 < 2 := Nat.mod_lt e (by decide)
        have hne1 : e % 2 ≠ 1 := by
          intro h1
          rw [h1] at hbit
          change true = false at hbit
          cases hbit
        omega
      have he_eq : e = 2 * (e / 2) := by omega
      rw [powModAux_zmod p fuel (e / 2) ((base * base) % p) (acc % p) hdiv]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      conv_rhs => rw [he_eq]
      rw [pow_mul, sq]

private lemma not_isSquare_of_powMod {p d : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    (hodd : p % 2 = 1) (hlt : (p - 1) / 2 < 2 ^ 18)
    (hpow : powModAux p 18 ((p - 1) / 2) d 1 = p - 1) :
    ¬ IsSquare (d : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow_z : ((powModAux p 18 ((p - 1) / 2) d 1 : ℕ) : ZMod p) =
      ((1 : ℕ) : ZMod p) * (d : ZMod p) ^ ((p - 1) / 2) :=
    powModAux_zmod p 18 ((p - 1) / 2) d 1 hlt
  rw [hpow, Nat.cast_one, one_mul] at hpow_z
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = (-1 : ZMod p) := by
    rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hd_pow : (d : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [← hpow_z, hpm1]
  have htwo_mul : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hhalf_pos : 0 < (p - 1) / 2 := by
    have := hp.two_le
    omega
  rintro ⟨r, hr⟩
  by_cases hr0 : r = 0
  · subst hr0
    rw [mul_zero] at hr
    rw [hr, zero_pow (Nat.ne_of_gt hhalf_pos)] at hd_pow
    have h10 : (1 : ZMod p) = 0 := by
      calc (1 : ZMod p) = -(-1 : ZMod p) := by ring
        _ = -(0 : ZMod p) := by rw [← hd_pow]
        _ = 0 := by ring
    exact one_ne_zero h10
  · have hflt : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
    have hsq_pow : (d : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hr, ← sq, ← pow_mul, htwo_mul, hflt]
    rw [hsq_pow] at hd_pow
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have h2eq : ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
      rw [h2eq]
      calc (1 : ZMod p) + 1 = (1 : ZMod p) + (-1) := by rw [← hd_pow]
        _ = 0 := by ring
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hge2 : 2 ≤ p := hp.two_le
    omega

private lemma primeQnr_of_checks (p d : ℕ)
    (hp3 : 3 ≤ p) (hplt : p < 402 * 402) (hodd : p % 2 = 1)
    (hdiv : noDivBlocks p 25 2 16 = true)
    (hmod : replayModulus % p = 0)
    (hpow : powModAux p 18 ((p - 1) / 2) d 1 = p - 1) :
    p.Prime ∧ p ≠ 2 ∧ p ∣ replayModulus ∧ ¬ IsSquare (d : ZMod p) := by
  have hp : p.Prime := prime_of_noDivBlocks (by omega) hplt hdiv
  have hp2 : p ≠ 2 := by omega
  have hpdvd : p ∣ replayModulus := Nat.dvd_of_mod_eq_zero hmod
  have hqnr : ¬ IsSquare (d : ZMod p) := not_isSquare_of_powMod hp hp2 hodd (by omega) hpow
  exact ⟨hp, hp2, hpdvd, hqnr⟩

private lemma primeQnr_0 :
    Nat.Prime 161009 ∧ (161009 : ℕ) ≠ 2 ∧ 161009 ∣ replayModulus ∧
      ¬ IsSquare ((3 : ℕ) : ZMod 161009) :=
  primeQnr_of_checks 161009 3 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_1 :
    Nat.Prime 161017 ∧ (161017 : ℕ) ≠ 2 ∧ 161017 ∣ replayModulus ∧
      ¬ IsSquare ((5 : ℕ) : ZMod 161017) :=
  primeQnr_of_checks 161017 5 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_2 :
    Nat.Prime 161033 ∧ (161033 : ℕ) ≠ 2 ∧ 161033 ∣ replayModulus ∧
      ¬ IsSquare ((3 : ℕ) : ZMod 161033) :=
  primeQnr_of_checks 161033 3 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_3 :
    Nat.Prime 161039 ∧ (161039 : ℕ) ≠ 2 ∧ 161039 ∣ replayModulus ∧
      ¬ IsSquare ((7 : ℕ) : ZMod 161039) :=
  primeQnr_of_checks 161039 7 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_4 :
    Nat.Prime 161047 ∧ (161047 : ℕ) ≠ 2 ∧ 161047 ∣ replayModulus ∧
      ¬ IsSquare ((3 : ℕ) : ZMod 161047) :=
  primeQnr_of_checks 161047 3 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_5 :
    Nat.Prime 161053 ∧ (161053 : ℕ) ≠ 2 ∧ 161053 ∣ replayModulus ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 161053) :=
  primeQnr_of_checks 161053 2 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_6 :
    Nat.Prime 161059 ∧ (161059 : ℕ) ≠ 2 ∧ 161059 ∣ replayModulus ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 161059) :=
  primeQnr_of_checks 161059 2 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_7 :
    Nat.Prime 161071 ∧ (161071 : ℕ) ≠ 2 ∧ 161071 ∣ replayModulus ∧
      ¬ IsSquare ((3 : ℕ) : ZMod 161071) :=
  primeQnr_of_checks 161071 3 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_8 :
    Nat.Prime 161087 ∧ (161087 : ℕ) ≠ 2 ∧ 161087 ∣ replayModulus ∧
      ¬ IsSquare ((5 : ℕ) : ZMod 161087) :=
  primeQnr_of_checks 161087 5 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_9 :
    Nat.Prime 161093 ∧ (161093 : ℕ) ≠ 2 ∧ 161093 ∣ replayModulus ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 161093) :=
  primeQnr_of_checks 161093 2 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_10 :
    Nat.Prime 161123 ∧ (161123 : ℕ) ≠ 2 ∧ 161123 ∣ replayModulus ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 161123) :=
  primeQnr_of_checks 161123 2 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_11 :
    Nat.Prime 161137 ∧ (161137 : ℕ) ≠ 2 ∧ 161137 ∣ replayModulus ∧
      ¬ IsSquare ((5 : ℕ) : ZMod 161137) :=
  primeQnr_of_checks 161137 5 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_12 :
    Nat.Prime 161141 ∧ (161141 : ℕ) ≠ 2 ∧ 161141 ∣ replayModulus ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 161141) :=
  primeQnr_of_checks 161141 2 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_13 :
    Nat.Prime 161149 ∧ (161149 : ℕ) ≠ 2 ∧ 161149 ∣ replayModulus ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 161149) :=
  primeQnr_of_checks 161149 2 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_14 :
    Nat.Prime 161159 ∧ (161159 : ℕ) ≠ 2 ∧ 161159 ∣ replayModulus ∧
      ¬ IsSquare ((11 : ℕ) : ZMod 161159) :=
  primeQnr_of_checks 161159 11 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_15 :
    Nat.Prime 161167 ∧ (161167 : ℕ) ≠ 2 ∧ 161167 ∣ replayModulus ∧
      ¬ IsSquare ((3 : ℕ) : ZMod 161167) :=
  primeQnr_of_checks 161167 3 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_16 :
    Nat.Prime 161201 ∧ (161201 : ℕ) ≠ 2 ∧ 161201 ∣ replayModulus ∧
      ¬ IsSquare ((3 : ℕ) : ZMod 161201) :=
  primeQnr_of_checks 161201 3 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_17 :
    Nat.Prime 161221 ∧ (161221 : ℕ) ≠ 2 ∧ 161221 ∣ replayModulus ∧
      ¬ IsSquare ((2 : ℕ) : ZMod 161221) :=
  primeQnr_of_checks 161221 2 (by decide) (by decide) (by decide) rfl rfl rfl

private lemma primeQnr_18 :
    Nat.Prime 161233 ∧ (161233 : ℕ) ≠ 2 ∧ 161233 ∣ replayModulus ∧
      ¬ IsSquare ((5 : ℕ) : ZMod 161233) :=
  primeQnr_of_checks 161233 5 (by decide) (by decide) (by decide) rfl rfl rfl

private def GoodPrimePair (pd : ℕ × ℕ) : Prop :=
  pd.1 = 1 ∨ (pd.1.Prime ∧ pd.1 ≠ 2 ∧ pd.1 ∣ replayModulus ∧ ¬ IsSquare (pd.2 : ZMod pd.1))

private lemma primeData_spec (i : ℕ) : GoodPrimePair (replayPrimeData i) := by
  unfold replayPrimeData
  cases Nat.ble i 9 with
  | true =>
    dsimp only [pickPair]
    cases Nat.ble i 4 with
    | true =>
      dsimp only [pickPair]
      cases Nat.ble i 1 with
      | true =>
        dsimp only [pickPair]
        cases Nat.beq i 0 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_0
        | false => dsimp only [pickPair]; exact Or.inr primeQnr_1
      | false =>
        dsimp only [pickPair]
        cases Nat.beq i 2 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_2
        | false =>
          dsimp only [pickPair]
          cases Nat.beq i 3 with
          | true => dsimp only [pickPair]; exact Or.inr primeQnr_3
          | false => dsimp only [pickPair]; exact Or.inr primeQnr_4
    | false =>
      dsimp only [pickPair]
      cases Nat.ble i 6 with
      | true =>
        dsimp only [pickPair]
        cases Nat.beq i 5 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_5
        | false => dsimp only [pickPair]; exact Or.inr primeQnr_6
      | false =>
        dsimp only [pickPair]
        cases Nat.beq i 7 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_7
        | false =>
          dsimp only [pickPair]
          cases Nat.beq i 8 with
          | true => dsimp only [pickPair]; exact Or.inr primeQnr_8
          | false => dsimp only [pickPair]; exact Or.inr primeQnr_9
  | false =>
    dsimp only [pickPair]
    cases Nat.ble i 14 with
    | true =>
      dsimp only [pickPair]
      cases Nat.ble i 11 with
      | true =>
        dsimp only [pickPair]
        cases Nat.beq i 10 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_10
        | false => dsimp only [pickPair]; exact Or.inr primeQnr_11
      | false =>
        dsimp only [pickPair]
        cases Nat.beq i 12 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_12
        | false =>
          dsimp only [pickPair]
          cases Nat.beq i 13 with
          | true => dsimp only [pickPair]; exact Or.inr primeQnr_13
          | false => dsimp only [pickPair]; exact Or.inr primeQnr_14
    | false =>
      dsimp only [pickPair]
      cases Nat.ble i 16 with
      | true =>
        dsimp only [pickPair]
        cases Nat.beq i 15 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_15
        | false => dsimp only [pickPair]; exact Or.inr primeQnr_16
      | false =>
        dsimp only [pickPair]
        cases Nat.beq i 17 with
        | true => dsimp only [pickPair]; exact Or.inr primeQnr_17
        | false =>
          dsimp only [pickPair]
          cases Nat.beq i 18 with
          | true => dsimp only [pickPair]; exact Or.inr primeQnr_18
          | false => dsimp only [pickPair]; exact Or.inl rfl

private lemma not_isBrownPair_of_hasQnrWitness {n m : ℕ}
    (hw : HasQnrWitness (factNat n % replayModulus)) (hsol : IsBrownPair n m) : False := by
  rcases hw with ⟨i, t, hv_ne, ht_eq⟩
  have hpd : GoodPrimePair (replayPrimeData i) := primeData_spec i
  rcases hpd with hp1 | ⟨hp, _hp2, hpdvd, hqnr⟩
  · simp only [hp1, Nat.mod_one] at hv_ne
    exact hv_ne rfl
  · set p := (replayPrimeData i).1
    set d := (replayPrimeData i).2
    set v := (factNat n % replayModulus + 1) % p
    have : Fact p.Prime := ⟨hp⟩
    rcases hpdvd with ⟨q, hq⟩
    have hdivmod :
        replayModulus * (factNat n / replayModulus) + factNat n % replayModulus =
          factNat n :=
      Nat.div_add_mod (factNat n) replayModulus
    have hM0 : (replayModulus : ZMod p) = 0 := by
      rw [hq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hcast_f : ((factNat n % replayModulus : ℕ) : ZMod p) = (factNat n : ZMod p) := by
      have h1 := congrArg (fun x : ℕ => (x : ZMod p)) hdivmod
      simp only [Nat.cast_add, Nat.cast_mul, hM0, zero_mul, zero_add] at h1
      exact h1
    have hv_cast : (v : ZMod p) = (m : ZMod p) ^ 2 := by
      simp only [v, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
      rw [hcast_f, factNat_eq_factorial]
      have h1 : ((n.factorial + 1 : ℕ) : ZMod p) = ((m ^ 2 : ℕ) : ZMod p) :=
        congrArg (fun x : ℕ => (x : ZMod p)) hsol
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h1
    have hv_zmod_ne : (v : ZMod p) ≠ 0 := by
      intro hv0
      have hdvd_v : p ∣ v := (ZMod.natCast_eq_zero_iff v p).mp hv0
      have hv_pos : 0 < v := Nat.pos_of_ne_zero hv_ne
      have hv_lt : v < p := Nat.mod_lt (factNat n % replayModulus + 1) hp.pos
      exact Nat.not_dvd_of_pos_of_lt hv_pos hv_lt hdvd_v
    have hm_ne : (m : ZMod p) ≠ 0 := by
      intro hm0
      rw [hm0, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hv_cast
      exact hv_zmod_ne hv_cast
    have ht_cast : (t : ZMod p) * (t : ZMod p) = (d : ZMod p) * (v : ZMod p) := by
      have h1 := congrArg (fun x : ℕ => (x : ZMod p)) ht_eq
      simpa only [ZMod.natCast_mod, Nat.cast_mul] using h1
    have hmul : (d : ZMod p) * ((m : ZMod p) * (m : ZMod p)) =
        (t : ZMod p) * (t : ZMod p) := by
      rw [← sq (m : ZMod p), ← hv_cast, ht_cast]
    apply hqnr
    refine ⟨(t : ZMod p) * (m : ZMod p)⁻¹, ?_⟩
    calc (d : ZMod p)
        = (d : ZMod p) * ((m : ZMod p) * (m : ZMod p)⁻¹) * ((m : ZMod p) * (m : ZMod p)⁻¹) := by
          rw [mul_inv_cancel₀ hm_ne, mul_one, mul_one]
      _ = ((d : ZMod p) * ((m : ZMod p) * (m : ZMod p))) * ((m : ZMod p)⁻¹ * (m : ZMod p)⁻¹) := by
          ring
      _ = ((t : ZMod p) * (t : ZMod p)) * ((m : ZMod p)⁻¹ * (m : ZMod p)⁻¹) := by
          rw [hmul]
      _ = ((t : ZMod p) * (m : ZMod p)⁻¹) * ((t : ZMod p) * (m : ZMod p)⁻¹) := by
          ring

private theorem all_shards_ok : SegmentOK 7 161000 5040 667213817853343301230905769525078652125359175255553290814526629880261769476593942374773346794817210 :=
  (SegmentOK.trans (SegmentOK.trans (SegmentOK.trans (SegmentOK.trans factorialReplay_shard00 factorialReplay_shard01) (SegmentOK.trans factorialReplay_shard02 factorialReplay_shard03)) (SegmentOK.trans (SegmentOK.trans factorialReplay_shard04 factorialReplay_shard05) (SegmentOK.trans factorialReplay_shard06 factorialReplay_shard07))) (SegmentOK.trans (SegmentOK.trans (SegmentOK.trans factorialReplay_shard08 factorialReplay_shard09) (SegmentOK.trans factorialReplay_shard10 factorialReplay_shard11)) (SegmentOK.trans (SegmentOK.trans factorialReplay_shard12 factorialReplay_shard13) (SegmentOK.trans factorialReplay_shard14 factorialReplay_shard15))))

/-- **Theorem 2.3 (Pure-Kernel Finite Sieve Exclusion on `8 ≤ n ≤ 161,000`):**
No Brocard–Ramanujan solution `n! + 1 = m^2` exists for any `7 < n ≤ 161,000`. -/
theorem no_brown_solutions_8_to_161000 : NoBrownInInterval 7 161000 := by
  intro n m hlo hhi hsol
  exact not_isBrownPair_of_hasQnrWitness ((all_shards_ok rfl).2 n hlo hhi) hsol

/-- **Theorem 2.3 (Unconditional Reyssat-Quality ABC Barrier for All `n > 7`):**
Every hypothetical fourth Brown pair `(n, m)` with `7 < n` satisfies `160,505 ≤ n` and
`rad(n! * 1 * m^2)^5 < (m^2)^3` (strictly exceeding Reyssat's ABC quality `< 5/3`),
proved unconditionally in pure-kernel Lean 4 with zero external compute certificates. -/
theorem theorem_2_3_reyssat_barrier_unconditional {n m : ℕ}
    (hn7 : 7 < n) (hsol : IsBrownPair n m) :
    160505 ≤ n ∧ radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 :=
  theorem_2_3_of_noBrownInInterval (by decide) no_brown_solutions_8_to_161000 hn7 hsol

end BrocardFactorial
