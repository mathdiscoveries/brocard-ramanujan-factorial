/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Zero-Mathlib Bitwise Periodic QR-Sieve Engine (`BrocardFactorial.BoxSieveCore`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure `Init`-only (zero Mathlib imports) executable verifier and soundness proofs for:
1. Modular quadratic non-residue bitmasks `buildBadMask k p` of the rising-factorial
   Brocard polynomial `F_k(x) = ∏_{j=1}^k (x + j) + 1` modulo any positive modulus `p`.
2. Logarithmic-depth periodic bitmask rotation (`rotMask`) and doubling (`repeatTo`)
   covering windows `[x0, x0 + W)` in `O(log(W / p))` primitive `Nat` bitwise operations,
   with complete pure-kernel soundness (`checkWindow_sound`).
3. Pure-`Nat` coefficient-list polynomial arithmetic (`natPolyAdd`, `natPolyScale`,
   `natPolyMul`, `natBrocardPoly`, `natPolyShift`, `natPolyEq`) for certifying nonnegative
   Horner–Taylor Runge identities without tactic expansion overhead.
-/

@[expose] public section

namespace BrocardFactorial

/-! ### 1. Rising-Factorial Evaluators and Modular Non-Residue Masks -/

/-- Exact natural-number rising product `∏_{j=1}^k (x + j)`. -/
def risingNat (x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => risingNat x k * (x + k + 1)

/-- Exact natural-number value `F_k(x) = ∏_{j=1}^k (x + j) + 1`. -/
def brocardNat (k x : Nat) : Nat :=
  risingNat x k + 1

/-- Modular rising product `∏_{j=1}^k (x + j) mod p`. -/
def risingMod (p x : Nat) : Nat → Nat
  | 0 => 1 % p
  | k + 1 => (risingMod p x k * (x + k + 1)) % p

/-- Modular Brocard evaluation `F_k(x) mod p`. -/
def brocardMod (k p x : Nat) : Nat :=
  (risingMod p x k + 1) % p

private theorem risingMod_eq_mod (p x : Nat) :
    ∀ k : Nat, risingMod p x k = risingNat x k % p
  | 0 => rfl
  | k + 1 => by
    simp only [risingMod, risingNat, risingMod_eq_mod p x k]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem brocardMod_eq_mod (k p x : Nat) :
    brocardMod k p x = brocardNat k x % p := by
  simp only [brocardMod, brocardNat, risingMod_eq_mod]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem risingMod_mod (p x : Nat) :
    ∀ k : Nat, risingMod p (x % p) k = risingMod p x k
  | 0 => rfl
  | k + 1 => by
    simp only [risingMod, risingMod_mod p x k]
    have h1 : (x % p + k + 1) % p = (x + k + 1) % p := by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.mul_mod, h1, ← Nat.mul_mod]

private theorem brocardMod_mod (k p x : Nat) :
    brocardMod k p (x % p) = brocardMod k p x := by
  simp only [brocardMod, risingMod_mod]

/-- Helper accumulating bit `(s * s) % p` for `0 ≤ s < n` into a quadratic-residue mask. -/
def buildQrMaskAux (p : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | s + 1, acc => buildQrMaskAux p s (acc ||| (1 <<< ((s * s) % p)))

/-- `p`-bit mask whose bit `r` is `1` iff `r` is a square modulo `p`. -/
def buildQrMask (p : Nat) : Nat :=
  buildQrMaskAux p p 0

/-- Helper accumulating bit `r` for `0 ≤ r < n` whenever `F_k(r) mod p` is not in `qm`. -/
def buildBadMaskAux (k p qm : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | r + 1, acc =>
    if qm.testBit (brocardMod k p r) then
      buildBadMaskAux k p qm r acc
    else
      buildBadMaskAux k p qm r (acc ||| (1 <<< r))

/-- `p`-bit mask whose bit `r < p` is `1` iff `F_k(r) mod p` is a quadratic non-residue mod `p`. -/
def buildBadMask (k p : Nat) : Nat :=
  buildBadMaskAux k p (buildQrMask p) p 0

private theorem testBit_one_shiftLeft (a i : Nat) :
    (1 <<< a).testBit i = decide (a = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = i
  · subst i
    rw [decide_eq_true (Nat.le_refl a), Nat.sub_self, Nat.testBit_one_zero,
      Bool.and_true, decide_eq_true rfl]
  · rw [decide_eq_false h]
    by_cases hge : i ≥ a
    · have hne : i - a ≠ 0 := by omega
      have h0 : (1 : Nat).testBit (i - a) = false := by
        cases hb : (1 : Nat).testBit (i - a) with
        | false => rfl
        | true => exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb) hne
      rw [h0, Bool.and_false]
    · rw [decide_eq_false hge, Bool.false_and]

private theorem buildQrMaskAux_mono (p : Nat) :
    ∀ (n acc i : Nat), acc.testBit i = true → (buildQrMaskAux p n acc).testBit i = true
  | 0, acc, _, h => h
  | s + 1, acc, i, h => by
    apply buildQrMaskAux_mono p s
    rw [Nat.testBit_or, h, Bool.true_or]

private theorem testBit_buildQrMaskAux (p : Nat) :
    ∀ (n acc t : Nat), t < n → (buildQrMaskAux p n acc).testBit ((t * t) % p) = true
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | s + 1, acc, t, ht => by
    by_cases hts : t = s
    · subst t
      apply buildQrMaskAux_mono p s
      rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_true rfl, Bool.or_true]
    · exact testBit_buildQrMaskAux p s _ t (by omega)

private theorem testBit_buildQrMask_of_sq {p : Nat} (hp : 0 < p) (y : Nat) :
    (buildQrMask p).testBit ((y * y) % p) = true := by
  have hmod : (y % p * (y % p)) % p = (y * y) % p := (Nat.mul_mod y y p).symm
  rw [← hmod]
  exact testBit_buildQrMaskAux p p 0 (y % p) (Nat.mod_lt y hp)

private theorem buildBadMaskAux_sound (k p qm : Nat) :
    ∀ (n acc : Nat),
      (∀ i, acc.testBit i = true → i < p ∧ qm.testBit (brocardMod k p i) = false) →
      n ≤ p →
      ∀ i, (buildBadMaskAux k p qm n acc).testBit i = true →
        i < p ∧ qm.testBit (brocardMod k p i) = false
  | 0, acc, hacc, _, i, hi => hacc i hi
  | r + 1, acc, hacc, hrp, i, hi => by
    simp only [buildBadMaskAux] at hi
    cases hqr : qm.testBit (brocardMod k p r) with
    | true =>
      rw [if_pos hqr] at hi
      exact buildBadMaskAux_sound k p qm r acc hacc (by omega) i hi
    | false =>
      rw [if_neg (by rw [hqr]; exact Bool.false_ne_true)] at hi
      refine buildBadMaskAux_sound k p qm r _ (fun j hj => ?_) (by omega) i hi
      rw [Nat.testBit_or, testBit_one_shiftLeft] at hj
      cases hja : acc.testBit j with
      | true => exact hacc j hja
      | false =>
        rw [hja, Bool.false_or] at hj
        have hrj : r = j := of_decide_eq_true hj
        subst hrj
        exact ⟨by omega, hqr⟩

private theorem buildBadMask_spec (k p i : Nat)
    (hbit : (buildBadMask k p).testBit i = true) :
    i < p ∧ (buildQrMask p).testBit (brocardMod k p i) = false :=
  buildBadMaskAux_sound k p (buildQrMask p) p 0
    (fun _ h0 => by rw [Nat.zero_testBit] at h0; cases h0)
    (Nat.le_refl p) i hbit

/-- Soundness of `buildBadMask`: any `x` whose residue `x % p` is marked excludes all squares. -/
theorem buildBadMask_sound {k p x : Nat} (hp : 0 < p)
    (hbit : (buildBadMask k p).testBit (x % p) = true) :
    ∀ y : Nat, brocardNat k x ≠ y * y := by
  intro y hy
  have hfalse : (buildQrMask p).testBit (brocardMod k p (x % p)) = false :=
    (buildBadMask_spec k p (x % p) hbit).2
  rw [brocardMod_mod, brocardMod_eq_mod, hy] at hfalse
  have htrue : (buildQrMask p).testBit ((y * y) % p) = true :=
    testBit_buildQrMask_of_sq hp y
  rw [htrue] at hfalse
  cases hfalse

/-! ### 2. Periodic Bitmask Rotation, Doubling, and Window Verification -/

/-- Cyclically rotate a `p`-bit mask `m` right by `s < p` positions. -/
def rotMask (m p s : Nat) : Nat :=
  (m >>> s) ||| ((m &&& ((1 <<< s) - 1)) <<< (p - s))

/-- Repeat a periodic bitmask by doubling its period at most `fuel` times (stopping early once `W ≤ period`, so completion across `[0, W)` uses `W ≤ period * 2 ^ fuel`; one-way soundness holds for every set bit regardless of `fuel`). -/
def repeatTo (W : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, period, acc =>
    if Nat.ble W period then acc
    else repeatTo W fuel (2 * period) (acc ||| (acc <<< period))

/-- Combine rotated prime non-residue bitmasks (each doubled up to `22` times, covering widths `W ≤ p * 2 ^ 22`) across `[x0, x0 + W)`. -/
def sieveWindowAux (W x0 : Nat) (acc : Nat) : List (Nat × Nat) → Nat
  | [] => acc
  | (p, m) :: rest =>
    sieveWindowAux W x0 (acc ||| repeatTo W 22 p (rotMask m p (x0 % p))) rest

/-- Check that every offset `0 ≤ i < W` in `[x0, x0 + W)` is excluded by at least one mask. -/
def checkWindow (W x0 : Nat) (masks : List (Nat × Nat)) : Bool :=
  let full := (1 <<< W) - 1
  Nat.beq (sieveWindowAux W x0 0 masks &&& full) full

private theorem rotMask_sound {p x0 m i : Nat} (hp : 0 < p)
    (hm : ∀ r, m.testBit r = true → r < p)
    (hbit : (rotMask m p (x0 % p)).testBit i = true) :
    m.testBit ((x0 + i) % p) = true := by
  have hmod_x0 : (x0 % p + i) % p = (x0 + i) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  unfold rotMask at hbit
  rw [Nat.testBit_or] at hbit
  cases h1 : (m >>> (x0 % p)).testBit i with
  | true =>
    rw [Nat.testBit_shiftRight] at h1
    have hlt : x0 % p + i < p := hm (x0 % p + i) h1
    have heq : (x0 + i) % p = x0 % p + i := by
      rw [← hmod_x0, Nat.mod_eq_of_lt hlt]
    rw [heq]
    exact h1
  | false =>
    rw [h1, Bool.false_or, Nat.testBit_shiftLeft] at hbit
    cases hge : decide (i ≥ p - x0 % p) with
    | false =>
      rw [hge, Bool.false_and] at hbit
      cases hbit
    | true =>
      rw [hge, Bool.true_and, Nat.testBit_and] at hbit
      have hge' : p - x0 % p ≤ i := of_decide_eq_true hge
      have hsub_mask : (1 <<< (x0 % p)) - 1 = 2 ^ (x0 % p) - 1 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [hsub_mask, Nat.testBit_two_pow_sub_one] at hbit
      cases hlt_d : decide (i - (p - x0 % p) < x0 % p) with
      | false =>
        rw [hlt_d, Bool.and_false] at hbit
        cases hbit
      | true =>
        rw [hlt_d, Bool.and_true] at hbit
        have hlt_r : i - (p - x0 % p) < x0 % p := of_decide_eq_true hlt_d
        have hs_lt : x0 % p < p := Nat.mod_lt x0 hp
        have hsum : x0 % p + i = (i - (p - x0 % p)) + p * 1 := by omega
        have heq : (x0 + i) % p = i - (p - x0 % p) := by
          rw [← hmod_x0, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [heq]
        exact hbit

private theorem repeatTo_sound {W p x0 m : Nat} :
    ∀ (fuel period acc : Nat),
      p ∣ period →
      (∀ i, acc.testBit i = true → m.testBit ((x0 + i) % p) = true) →
      ∀ i, (repeatTo W fuel period acc).testBit i = true →
        m.testBit ((x0 + i) % p) = true
  | 0, _, acc, _, hacc, i, hi => hacc i hi
  | fuel + 1, period, acc, hdvd, hacc, i, hi => by
    simp only [repeatTo] at hi
    by_cases hle : Nat.ble W period = true
    · rw [if_pos hle] at hi
      exact hacc i hi
    · rw [if_neg hle] at hi
      have hdvd2 : p ∣ 2 * period := by
        rcases hdvd with ⟨q, hq⟩
        exact ⟨2 * q, by rw [hq, Nat.mul_left_comm]⟩
      refine repeatTo_sound fuel (2 * period) _ hdvd2 (fun j hj => ?_) i hi
      rw [Nat.testBit_or] at hj
      cases hja : acc.testBit j with
      | true => exact hacc j hja
      | false =>
        rw [hja, Bool.false_or, Nat.testBit_shiftLeft] at hj
        cases hge : decide (j ≥ period) with
        | false =>
          rw [hge, Bool.false_and] at hj
          cases hj
        | true =>
          rw [hge, Bool.true_and] at hj
          have hle_j : period ≤ j := of_decide_eq_true hge
          have hprev := hacc (j - period) hj
          rcases hdvd with ⟨q, hq⟩
          have heq : x0 + j = (x0 + (j - period)) + p * q := by rw [← hq]; omega
          rw [heq, Nat.add_mul_mod_self_left]
          exact hprev

private theorem sieveWindowAux_sound {k W x0 : Nat} :
    ∀ (masks : List (Nat × Nat)) (acc : Nat),
      (∀ pm, pm ∈ masks → 0 < pm.1 ∧ pm.2 = buildBadMask k pm.1) →
      (∀ i, acc.testBit i = true → ∀ y : Nat, brocardNat k (x0 + i) ≠ y * y) →
      ∀ i, (sieveWindowAux W x0 acc masks).testBit i = true →
        ∀ y : Nat, brocardNat k (x0 + i) ≠ y * y
  | [], acc, _, hacc, i, hi => hacc i hi
  | (p, m) :: rest, acc, hvalid, hacc, i, hi => by
    simp only [sieveWindowAux] at hi
    have hpm : 0 < p ∧ m = buildBadMask k p := hvalid (p, m) List.mem_cons_self
    have hrest : ∀ pm, pm ∈ rest → 0 < pm.1 ∧ pm.2 = buildBadMask k pm.1 :=
      fun pm hmem => hvalid pm (List.mem_cons_of_mem (p, m) hmem)
    refine sieveWindowAux_sound rest _ hrest (fun j hj => ?_) i hi
    rw [Nat.testBit_or] at hj
    cases hja : acc.testBit j with
    | true => exact hacc j hja
    | false =>
      rw [hja, Bool.false_or] at hj
      have hrot : ∀ r, (rotMask m p (x0 % p)).testBit r = true →
          m.testBit ((x0 + r) % p) = true := fun r hr =>
        rotMask_sound hpm.1 (fun t ht => (buildBadMask_spec k p t (hpm.2 ▸ ht)).1) hr
      have hbit : m.testBit ((x0 + j) % p) = true :=
        repeatTo_sound 22 p _ (Nat.dvd_refl p) hrot j hj
      exact buildBadMask_sound hpm.1 (hpm.2 ▸ hbit)

/-- Soundness of `checkWindow`: if `checkWindow W x0 masks = true` with valid masks, then
`F_k(n) ≠ y * y` for all `x0 ≤ n < x0 + W` and all `y : Nat`. -/
theorem checkWindow_sound {k W x0 : Nat} {masks : List (Nat × Nat)}
    (hvalid : ∀ pm, pm ∈ masks → 0 < pm.1 ∧ pm.2 = buildBadMask k pm.1)
    (hchk : checkWindow W x0 masks = true) :
    ∀ n, x0 ≤ n → n < x0 + W → ∀ y : Nat, brocardNat k n ≠ y * y := by
  intro n hlo hhi
  have heq_full : sieveWindowAux W x0 0 masks &&& ((1 <<< W) - 1) = (1 <<< W) - 1 :=
    Nat.eq_of_beq_eq_true hchk
  have hfull_eq : (1 <<< W) - 1 = 2 ^ W - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hbit_full : ((1 <<< W) - 1).testBit (n - x0) = true := by
    rw [hfull_eq, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have hbit_and :
      (sieveWindowAux W x0 0 masks &&& ((1 <<< W) - 1)).testBit (n - x0) = true := by
    rw [heq_full]
    exact hbit_full
  rw [Nat.testBit_and] at hbit_and
  cases hs : (sieveWindowAux W x0 0 masks).testBit (n - x0) with
  | false =>
    rw [hs, Bool.false_and] at hbit_and
    cases hbit_and
  | true =>
    have hn : x0 + (n - x0) = n := by omega
    rw [← hn]
    exact sieveWindowAux_sound masks 0 hvalid
      (fun _ h0 => by rw [Nat.zero_testBit] at h0; cases h0) (n - x0) hs

/-- Empty mask-list validity base case. -/
theorem validMasks_nil (k : Nat) :
    ∀ pm, pm ∈ ([] : List (Nat × Nat)) → 0 < pm.1 ∧ pm.2 = buildBadMask k pm.1 := by
  intro _ h
  cases h

/-- Mask-list validity cons step. -/
theorem validMasks_cons {k p m : Nat} {rest : List (Nat × Nat)}
    (hp : 0 < p) (hm : buildBadMask k p = m)
    (hrest : ∀ pm, pm ∈ rest → 0 < pm.1 ∧ pm.2 = buildBadMask k pm.1) :
    ∀ pm, pm ∈ (p, m) :: rest → 0 < pm.1 ∧ pm.2 = buildBadMask k pm.1 := by
  intro pm hmem
  cases hmem with
  | head => exact ⟨hp, hm.symm⟩
  | tail _ ht => exact hrest pm ht

/-! ### 3. Pure-`Nat` Coefficient-List Polynomial Arithmetic -/

/-- Coefficient-wise sum of two ascending-degree `Nat` polynomials. -/
def natPolyAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: natPolyAdd xs ys

/-- Scalar multiplication of an ascending-degree `Nat` polynomial. -/
def natPolyScale (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (c * x) :: natPolyScale c xs

/-- Product of two ascending-degree `Nat` polynomials. -/
def natPolyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys => natPolyAdd (natPolyScale x ys) (0 :: natPolyMul xs ys)

/-- Ascending-degree coefficients of `P_k(X) = ∏_{j=1}^k (X + j)`. -/
def natBrocardProd : Nat → List Nat
  | 0 => [1]
  | k + 1 => natPolyMul (natBrocardProd k) [k + 1, 1]

/-- Ascending-degree coefficients of `F_k(X) = ∏_{j=1}^k (X + j) + 1`. -/
def natBrocardPoly (k : Nat) : List Nat :=
  natPolyAdd (natBrocardProd k) [1]

/-- Horner Taylor shift `P(X + x0)` of an ascending-degree `Nat` polynomial. -/
def natPolyShift (x0 : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs => natPolyAdd [c] (natPolyMul [x0, 1] (natPolyShift x0 cs))

/-- Check whether every coefficient in a `Nat` list is zero. -/
def natListAllZero : List Nat → Bool
  | [] => true
  | x :: xs => Nat.beq x 0 && natListAllZero xs

/-- Equality test on ascending-degree `Nat` polynomials up to trailing zeros. -/
def natPolyEq : List Nat → List Nat → Bool
  | [], ys => natListAllZero ys
  | x :: xs, [] => Nat.beq x 0 && natListAllZero xs
  | x :: xs, y :: ys => Nat.beq x y && natPolyEq xs ys

end BrocardFactorial
