/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Zero-Mathlib Pure-Kernel Modular Factorial Replay Engine (`BrocardFactorial.FactorialReplayCore`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure `Init`-only (zero Mathlib imports) executable verifier and soundness proofs for the
19-prime quadratic non-residue exclusion of `n! + 1 = m^2` across `8 ≤ n ≤ 161,000`:
1. Single-pass factorial reduction modulo `replayModulus = ∏_{i=0}^{18} p_i` (19 primes
   in `[161009, 161233]`), checking at each index `n` a packed 23-bit witness `(i, t)`
   with `v = (n! mod M + 1) mod p_i ≠ 0` and `t^2 ≡ d_i * v (mod p_i)`.
2. Composable interval specification `SegmentOK a b f_a f_b` with associative binary
   composition `SegmentOK.trans` and pure-`Init` block soundness `replayBlockOK_seg`.
3. Pure-`Init` bounded-depth trial-division primality check `noDivBlocks` (depth `16 + 25`)
   and binary modular exponentiation `powModAux` (depth `18`) for attesting each prime `p_i`
   and its quadratic non-residue `d_i`.
-/

@[expose] public section

namespace BrocardFactorial

/-- Product of the 19 sieve primes in `[161009, 161233]`. -/
def replayModulus : Nat :=
  861369028480509143248600615466960615875426090285997737222020193580235722802503054599854159212546189

/-- Branch selector on `Nat` avoiding `Decidable` overhead in kernel reduction. -/
def pickNat : Bool → Nat → Nat → Nat
  | true, a, _ => a
  | false, _, b => b

/-- Branch selector on `Nat × Nat` avoiding `Decidable` overhead in kernel reduction. -/
def pickPair : Bool → Nat × Nat → Nat × Nat → Nat × Nat
  | true, a, _ => a
  | false, _, b => b

/-- Balanced-tree table mapping `i ∈ {0, ..., 18}` to `(p_i, d_i)` (prime and fixed QNR),
and returning `(1, 0)` out of range (which always fails `v ≠ 0`). -/
def replayPrimeData (i : Nat) : Nat × Nat :=
  pickPair (Nat.ble i 9)
    (pickPair (Nat.ble i 4)
      (pickPair (Nat.ble i 1)
        (pickPair (Nat.beq i 0) (161009, 3) (161017, 5))
        (pickPair (Nat.beq i 2) (161033, 3)
          (pickPair (Nat.beq i 3) (161039, 7) (161047, 3))))
      (pickPair (Nat.ble i 6)
        (pickPair (Nat.beq i 5) (161053, 2) (161059, 2))
        (pickPair (Nat.beq i 7) (161071, 3)
          (pickPair (Nat.beq i 8) (161087, 5) (161093, 2)))))
    (pickPair (Nat.ble i 14)
      (pickPair (Nat.ble i 11)
        (pickPair (Nat.beq i 10) (161123, 2) (161137, 5))
        (pickPair (Nat.beq i 12) (161141, 2)
          (pickPair (Nat.beq i 13) (161149, 2) (161159, 11))))
      (pickPair (Nat.ble i 16)
        (pickPair (Nat.beq i 15) (161167, 3) (161201, 3))
        (pickPair (Nat.beq i 17) (161221, 2)
          (pickPair (Nat.beq i 18) (161233, 5) (1, 0)))))

/-- Pure-`Init` natural-number factorial `n!`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Verify one packed 23-bit witness `(i, t)` for modular factorial value `g = n! mod M`. -/
def replayStepCheck (g w : Nat) : Bool :=
  let pd := replayPrimeData (w % 32)
  let p := pd.1
  let d := pd.2
  let t := (w / 32) % 262144
  let v := (g + 1) % p
  !(Nat.beq v 0) && Nat.beq ((t * t) % p) ((d * v) % p)

/-- Advance `f ↦ (f * n) % replayModulus` for `k` consecutive indices starting at `n`,
checking packed 23-bit witnesses in `w` and ending at modular value `stop`. -/
def replayBlockOK : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, f, _, stop => Nat.beq f stop
  | k + 1, n, f, w, stop =>
    let g := (f * n) % replayModulus
    replayStepCheck g w && replayBlockOK k (n + 1) g (w / 8388608) stop

/-- Existence of a modular prime-QNR witness `(i, t)` certifying `g + 1` is non-square mod `p_i`. -/
def HasQnrWitness (g : Nat) : Prop :=
  ∃ i t : Nat,
    (g + 1) % (replayPrimeData i).1 ≠ 0 ∧
    (t * t) % (replayPrimeData i).1 =
      ((replayPrimeData i).2 * ((g + 1) % (replayPrimeData i).1)) % (replayPrimeData i).1

/-- Composable pure-`Init` interval invariant: starting from `factNat a % replayModulus = f_a`,
we reach `factNat b % replayModulus = f_b` and every `n ∈ (a, b]` admits a QNR witness. -/
def SegmentOK (a b f_a f_b : Nat) : Prop :=
  factNat a % replayModulus = f_a →
    factNat b % replayModulus = f_b ∧
    ∀ n : Nat, a < n → n ≤ b → HasQnrWitness (factNat n % replayModulus)

/-- Associative composition of adjacent verified segments `(a, b]` and `(b, c]`. -/
theorem SegmentOK.trans {a b c f_a f_b f_c : Nat}
    (h1 : SegmentOK a b f_a f_b) (h2 : SegmentOK b c f_b f_c) :
    SegmentOK a c f_a f_c := by
  intro hfa
  have ⟨hfb, hr1⟩ := h1 hfa
  have ⟨hfc, hr2⟩ := h2 hfb
  refine ⟨hfc, fun n han hnc => ?_⟩
  by_cases hnb : n ≤ b
  · exact hr1 n han hnb
  · exact hr2 n (by omega) hnc

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem bool_not_elim {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => cases h

private theorem replayStepCheck_sound {g w : Nat}
    (h : replayStepCheck g w = true) : HasQnrWitness g := by
  unfold replayStepCheck at h
  have ⟨h1, h2⟩ := bool_and_elim h
  have hv_false : Nat.beq ((g + 1) % (replayPrimeData (w % 32)).1) 0 = false :=
    bool_not_elim h1
  have hv_ne : (g + 1) % (replayPrimeData (w % 32)).1 ≠ 0 := by
    intro hz
    rw [hz] at hv_false
    change true = false at hv_false
    cases hv_false
  have ht_eq :
      (((w / 32) % 262144) * ((w / 32) % 262144)) % (replayPrimeData (w % 32)).1 =
      ((replayPrimeData (w % 32)).2 * ((g + 1) % (replayPrimeData (w % 32)).1)) %
        (replayPrimeData (w % 32)).1 :=
    Nat.eq_of_beq_eq_true h2
  exact ⟨w % 32, (w / 32) % 262144, hv_ne, ht_eq⟩

/-- Soundness of `replayBlockOK`: a kernel-evaluated `true` check certifies `SegmentOK a (a + k) f_a f_b`. -/
theorem replayBlockOK_sound :
    ∀ (k a f_a w f_b : Nat),
      replayBlockOK k (a + 1) f_a w f_b = true →
        SegmentOK a (a + k) f_a f_b
  | 0, a, f_a, _, f_b, h => by
    intro hfa
    have heq : f_a = f_b := Nat.eq_of_beq_eq_true h
    refine ⟨?_, fun n han hna => by omega⟩
    rw [Nat.add_zero, hfa, heq]
  | k + 1, a, f_a, w, f_b, h => by
    intro hfa
    simp only [replayBlockOK] at h
    have ⟨hstep, hrest⟩ := bool_and_elim h
    have hfa_mod : f_a % replayModulus = f_a := by
      rw [← hfa, Nat.mod_mod]
    have hga : factNat (a + 1) % replayModulus = (f_a * (a + 1)) % replayModulus := by
      calc factNat (a + 1) % replayModulus
          = ((a + 1) * factNat a) % replayModulus := rfl
        _ = (factNat a * (a + 1)) % replayModulus := by rw [Nat.mul_comm]
        _ = (factNat a % replayModulus * ((a + 1) % replayModulus)) % replayModulus :=
            Nat.mul_mod _ _ _
        _ = (f_a % replayModulus * ((a + 1) % replayModulus)) % replayModulus := by
            rw [hfa, hfa_mod]
        _ = (f_a * (a + 1)) % replayModulus := (Nat.mul_mod _ _ _).symm
    have ih := replayBlockOK_sound k (a + 1) ((f_a * (a + 1)) % replayModulus)
      (w / 8388608) f_b hrest hga
    have hadd : a + 1 + k = a + (k + 1) := by omega
    refine ⟨?_, fun n han hnb => ?_⟩
    · rw [← hadd]
      exact ih.1
    · by_cases hn1 : n = a + 1
      · rw [hn1, hga]
        exact replayStepCheck_sound hstep
      · exact ih.2 n (by omega) (by omega)

/-- Convenience wrapper applying `replayBlockOK_sound` with an explicit endpoint equality `a + k = b`. -/
theorem replayBlockOK_seg (k w : Nat) {a b f_a f_b : Nat}
    (hab : a + k = b) (h : replayBlockOK k (a + 1) f_a w f_b = true) :
    SegmentOK a b f_a f_b :=
  hab ▸ replayBlockOK_sound k a f_a w f_b h

/-- Check that no integer in `[lo, lo + k)` divides `p`. -/
def noDivRange (p : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, k + 1 => !(Nat.beq (p % lo) 0) && noDivRange p (lo + 1) k

/-- Check `noDivRange` across `blocks` consecutive blocks of length `step` starting at `lo`. -/
def noDivBlocks (p step : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, blocks + 1 =>
    noDivRange p lo step && noDivBlocks p step (lo + step) blocks

/-- Fast binary modular exponentiation `acc * base ^ e mod p` using `fuel` bits of `e`. -/
def powModAux (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc % p
  | fuel + 1, e, base, acc =>
    powModAux p fuel (e / 2) ((base * base) % p)
      (pickNat (Nat.beq (e % 2) 1) ((acc * base) % p) (acc % p))

/-- Soundness of `noDivRange`. -/
theorem noDivRange_sound (p : Nat) :
    ∀ (lo k : Nat), noDivRange p lo k = true →
      ∀ d : Nat, lo ≤ d → d < lo + k → p % d ≠ 0
  | _, 0, _, _, hlo, hhi => by omega
  | lo, k + 1, h, d, hlo, hhi => by
    simp only [noDivRange] at h
    have ⟨h1, h2⟩ := bool_and_elim h
    have hmod_false : Nat.beq (p % lo) 0 = false := bool_not_elim h1
    by_cases hdl : d = lo
    · subst hdl
      intro hz
      rw [hz] at hmod_false
      change true = false at hmod_false
      cases hmod_false
    · exact noDivRange_sound p (lo + 1) k h2 d (by omega) (by omega)

/-- Soundness of `noDivBlocks`. -/
theorem noDivBlocks_sound (p step : Nat) :
    ∀ (lo blocks : Nat), noDivBlocks p step lo blocks = true →
      ∀ d : Nat, lo ≤ d → d < lo + blocks * step → p % d ≠ 0
  | _, 0, _, _, hlo, hhi => by omega
  | lo, blocks + 1, h, d, hlo, hhi => by
    simp only [noDivBlocks] at h
    have ⟨h1, h2⟩ := bool_and_elim h
    by_cases hlt : d < lo + step
    · exact noDivRange_sound p lo step h1 d hlo hlt
    · have hhi' : d < lo + step + blocks * step := by
        rw [Nat.add_mul, Nat.one_mul] at hhi
        omega
      exact noDivBlocks_sound p step (lo + step) blocks h2 d (by omega) hhi'

end BrocardFactorial
