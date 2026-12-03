/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic

/-!
# Foundations & Theorem 1.1 (`BrocardFactorial.Basic`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Core definitions, Brown solutions, Euler's `k = 4` identity, and the unconditional
polynomial-square uniqueness classification for the rising-factorial Brocard family
`F_k(x) = ∏_{j=1}^k (x + j) + 1`:

1. `brocardProd`, `brocardPoly`, `brocardProdQ`, `brocardPolyQ`, and their monicity,
   degree, evaluation, and even-`k` reflection symmetry `x ↦ -k - 1 - x`.
2. Direct pure-kernel certifications of the three Brown solutions `(4, 5)`, `(5, 11)`,
   `(7, 71)`, Euler's identity `F_4(x) = (x^2 + 5x + 5)^2`, and Ramanujan's `k = 6`
   curve points `(1, 71)` and `(-8, 71)`.
3. **Theorem 1.1 (`theorem_1_1_isSquare_brocardPolyQ_iff` & `theorem_1_1_isSquare_brocardPoly_iff`):**
   For every integer `k ≥ 1`, `F_k(x)` is a square in `ℚ[X]` (or `ℤ[X]`) if and only if
   `k = 4`.
-/

@[expose] public section

open Finset Polynomial

namespace BrocardFactorial

/-! ### 1. Brocard-Ramanujan Pairs and Rising-Factorial Polynomials -/

/-- A Brown pair `(n, m)` satisfies Brocard-Ramanujan's equation `n! + 1 = m^2`. -/
def IsBrownPair (n m : ℕ) : Prop :=
  n.factorial + 1 = m ^ 2

instance instDecidableIsBrownPair (n m : ℕ) : Decidable (IsBrownPair n m) :=
  inferInstanceAs (Decidable (n.factorial + 1 = m ^ 2))

theorem brown_four : IsBrownPair 4 5 := by
  decide

theorem brown_five : IsBrownPair 5 11 := by
  decide

theorem brown_seven : IsBrownPair 7 71 := by
  decide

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

theorem brocardProdQ_eq_map (k : ℕ) :
    brocardProdQ k = (brocardProd k).map (Int.castRingHom ℚ) := by
  simp [brocardProd, brocardProdQ, Polynomial.map_prod]

theorem brocardPolyQ_eq_map (k : ℕ) :
    brocardPolyQ k = (brocardPoly k).map (Int.castRingHom ℚ) := by
  simp [brocardPoly, brocardPolyQ, brocardProdQ_eq_map]

theorem brocardProd_eval (k : ℕ) (x : ℤ) :
    (brocardProd k).eval x = ∏ j ∈ Finset.Icc 1 k, (x + (j : ℤ)) := by
  simp [brocardProd, Polynomial.eval_prod]

theorem brocardPoly_eval (k : ℕ) (x : ℤ) :
    (brocardPoly k).eval x = (∏ j ∈ Finset.Icc 1 k, (x + (j : ℤ))) + 1 := by
  simp [brocardPoly, brocardProd_eval]

theorem brocardProdQ_eval (k : ℕ) (x : ℚ) :
    (brocardProdQ k).eval x = ∏ j ∈ Finset.Icc 1 k, (x + (j : ℚ)) := by
  simp [brocardProdQ, Polynomial.eval_prod]

theorem brocardPolyQ_eval (k : ℕ) (x : ℚ) :
    (brocardPolyQ k).eval x = (∏ j ∈ Finset.Icc 1 k, (x + (j : ℚ))) + 1 := by
  simp [brocardPolyQ, brocardProdQ_eval]

theorem brocardProd_eval_zero (k : ℕ) :
    (brocardProd k).eval 0 = (k.factorial : ℤ) := by
  rw [brocardProd_eval]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp; omega]
    rw [Finset.prod_insert (by simp)]
    rw [ih, Nat.factorial_succ]
    push_cast
    ring

theorem brocardPoly_eval_zero (k : ℕ) :
    (brocardPoly k).eval 0 = (k.factorial : ℤ) + 1 := by
  simp [brocardPoly, brocardProd_eval_zero]

/-- For every `x ∈ {-k, ..., -1}`, the rising product vanishes and `F_k(x) = 1`. -/
theorem brocardPoly_eval_trivial {k : ℕ} {x : ℤ} (hlo : -(k : ℤ) ≤ x) (hhi : x ≤ -1) :
    (brocardPoly k).eval x = 1 := by
  rw [brocardPoly_eval]
  have hmem : (-x).toNat ∈ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  have hzero : ∏ j ∈ Finset.Icc 1 k, (x + (j : ℤ)) = 0 := by
    refine Finset.prod_eq_zero hmem ?_
    omega
  simp [hzero]

/-- Reflection symmetry `F_{2r}(-2r - 1 - x) = F_{2r}(x)` for even length `k = 2r`. -/
theorem brocardPoly_eval_symm {k : ℕ} (hk : Even k) (x : ℤ) :
    (brocardPoly k).eval (-(k : ℤ) - 1 - x) = (brocardPoly k).eval x := by
  rw [brocardPoly_eval, brocardPoly_eval]
  congr 1
  have hbij : ∏ j ∈ Finset.Icc 1 k, (-(k : ℤ) - 1 - x + (j : ℤ)) =
      ∏ j ∈ Finset.Icc 1 k, -(x + (j : ℤ)) := by
    refine Finset.prod_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      refine ⟨k + 1 - b, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hb ⊢
        omega
      · simp only [Finset.mem_Icc] at hb
        omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hjle : j ≤ k + 1 := by omega
      have : ((k + 1 - j : ℕ) : ℤ) = (k : ℤ) + 1 - (j : ℤ) := by omega
      rw [this]
      ring
  rw [hbij, Finset.prod_neg]
  rcases hk with ⟨r, rfl⟩
  have hcard : (Finset.Icc 1 (r + r)).card = 2 * r := by
    rw [Nat.card_Icc]
    omega
  rw [hcard, pow_mul]
  norm_num

/-! ### 2. Degree and Monicity Helpers -/

lemma monic_prod_X_add_C {R : Type*} [CommRing R] [Nontrivial R] (S : Finset ℕ) :
    (∏ j ∈ S, (X + C (j : R))).Monic :=
  Polynomial.monic_prod_of_monic S _ fun j _ => Polynomial.monic_X_add_C (j : R)

lemma natDegree_prod_X_add_C {R : Type*} [CommRing R] [Nontrivial R] (S : Finset ℕ) :
    (∏ j ∈ S, (X + C (j : R))).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rw [(Polynomial.monic_X_add_C (a : R)).natDegree_mul (monic_prod_X_add_C S)]
    rw [Polynomial.natDegree_X_add_C, ih]
    omega

theorem brocardProd_monic (k : ℕ) : (brocardProd k).Monic :=
  monic_prod_X_add_C (Finset.Icc 1 k)

theorem brocardProd_natDegree (k : ℕ) : (brocardProd k).natDegree = k := by
  rw [brocardProd, natDegree_prod_X_add_C, Nat.card_Icc]
  omega

theorem brocardProdQ_monic (k : ℕ) : (brocardProdQ k).Monic :=
  monic_prod_X_add_C (Finset.Icc 1 k)

theorem brocardProdQ_natDegree (k : ℕ) : (brocardProdQ k).natDegree = k := by
  rw [brocardProdQ, natDegree_prod_X_add_C, Nat.card_Icc]
  omega

theorem brocardPoly_monic {k : ℕ} (hk : 1 ≤ k) : (brocardPoly k).Monic := by
  rw [brocardPoly]
  refine (brocardProd_monic k).add_of_left ?_
  rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (brocardProd_monic k).ne_zero,
    brocardProd_natDegree]
  exact_mod_cast hk

theorem brocardPoly_natDegree {k : ℕ} (hk : 1 ≤ k) : (brocardPoly k).natDegree = k := by
  rw [brocardPoly, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact brocardProd_natDegree k
  · rw [Polynomial.natDegree_one, brocardProd_natDegree]
    exact hk

theorem brocardPolyQ_monic {k : ℕ} (hk : 1 ≤ k) : (brocardPolyQ k).Monic := by
  rw [brocardPolyQ]
  refine (brocardProdQ_monic k).add_of_left ?_
  rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (brocardProdQ_monic k).ne_zero,
    brocardProdQ_natDegree]
  exact_mod_cast hk

theorem brocardPolyQ_natDegree {k : ℕ} (hk : 1 ≤ k) : (brocardPolyQ k).natDegree = k := by
  rw [brocardPolyQ, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact brocardProdQ_natDegree k
  · rw [Polynomial.natDegree_one, brocardProdQ_natDegree]
    exact hk

/-! ### 3. Euler's `k = 4` Identity & Ramanujan's `k = 6` Witness -/

theorem euler_k4_identity :
    brocardPoly 4 = (X ^ 2 + C 5 * X + C 5) ^ 2 := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  simp only [brocardPoly, brocardProd, hIcc, Finset.prod_insert, Finset.prod_singleton,
    Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
    not_false_eq_true, Nat.cast_ofNat, Nat.cast_one, map_ofNat, map_one]
  ring

theorem euler_k4_identity_Q :
    brocardPolyQ 4 = (X ^ 2 + C 5 * X + C 5) ^ 2 := by
  rw [brocardPolyQ_eq_map, euler_k4_identity, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C]
  simp

theorem euler_k4_eval (x : ℤ) :
    (brocardPoly 4).eval x = (x ^ 2 + 5 * x + 5) ^ 2 := by
  rw [euler_k4_identity]
  simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul]

theorem brown_six_at_one : (brocardPoly 6).eval 1 = 71 ^ 2 := by
  rw [brocardPoly_eval]
  decide

theorem brown_six_at_neg_eight : (brocardPoly 6).eval (-8) = 71 ^ 2 := by
  have h := brocardPoly_eval_symm (k := 6) ⟨3, rfl⟩ 1
  simpa using h.trans brown_six_at_one

/-! ### 4. Theorem 1.1: Unconditional Polynomial Square Uniqueness (`k = 4`) -/

private lemma prod_X_add_C_dvd_of_eval_neg_eq_zero (P : Polynomial ℚ) :
    ∀ S : Finset ℕ, (∀ a ∈ S, P.eval (-(a : ℚ)) = 0) →
      (∏ a ∈ S, (X + C (a : ℚ))) ∣ P := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _; simp
  | @insert a S ha ih =>
    intro hroots
    have hS : (∏ b ∈ S, (X + C (b : ℚ))) ∣ P :=
      ih fun b hb => hroots b (Finset.mem_insert_of_mem hb)
    rcases hS with ⟨Q, hPQ⟩
    have ha0 : P.eval (-(a : ℚ)) = 0 := hroots a (Finset.mem_insert_self a S)
    rw [hPQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
    have hprod_ne : (∏ b ∈ S, (X + C (b : ℚ)).eval (-(a : ℚ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro b hb
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro hba
      have hba' : (b : ℚ) = (a : ℚ) := by linarith
      exact ha (Nat.cast_injective hba' ▸ hb)
    have hQ0 : Q.eval (-(a : ℚ)) = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    have hdvdQ : (X + C (a : ℚ)) ∣ Q := by
      have hsub : X - C (-(a : ℚ)) ∣ Q := Polynomial.dvd_iff_isRoot.mpr hQ0
      simpa [sub_neg_eq_add] using hsub
    rcases hdvdQ with ⟨R, rfl⟩
    rw [Finset.prod_insert ha]
    exact ⟨R, by rw [hPQ]; ring⟩

private lemma int_dvd_two_mem (d : ℤ) (hd : d ∣ 2) :
    d ∈ ({-2, -1, 1, 2} : Finset ℤ) := by
  have hle : d.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr hd
  have hnat : d.natAbs = 1 ∨ d.natAbs = 2 := by
    have hpos : 0 < d.natAbs := Nat.pos_of_dvd_of_pos hle (by decide)
    have hbound : d.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hle
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases Int.natAbs_eq d with h | h <;> omega

private lemma root_partition_forces_r_eq_two {r : ℕ} (hr : 1 ≤ r)
    (A B : Finset ℕ) (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc 1 (2 * r))
    (hcardA : A.card = r) (hcardB : B.card = r)
    (hprod : ∀ a ∈ A, ∏ b ∈ B, ((b : ℤ) - (a : ℤ)) = 2) : r = 2 := by
  let D : Finset ℤ := {-2, -1, 1, 2}
  have hDcard : D.card = 4 := by decide
  have hDprod : ∏ x ∈ D, x = 4 := by decide
  let shift (a : ℕ) : Finset ℤ := B.image (fun b : ℕ => (b : ℤ) - (a : ℤ))
  have hT_props : ∀ a ∈ A, shift a ⊆ D ∧ (shift a).card = r ∧ ∏ x ∈ shift a, x = 2 := by
    intro a ha
    have hinj : Set.InjOn (fun b : ℕ => (b : ℤ) - (a : ℤ)) (B : Set ℕ) := by
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    have hTcard : (shift a).card = r := by
      rw [Finset.card_image_of_injOn hinj, hcardB]
    have hTprod : ∏ x ∈ shift a, x = 2 := by
      rw [Finset.prod_image hinj]
      exact hprod a ha
    have hTsub : shift a ⊆ D := by
      intro x hx
      refine int_dvd_two_mem x ?_
      rw [← hTprod]
      exact Finset.dvd_prod_of_mem _ hx
    exact ⟨hTsub, hTcard, hTprod⟩
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨hT₀sub, hT₀card, hT₀prod⟩ := hT_props a₀ ha₀
  have hr_le : r ≤ 4 := by
    calc r = (shift a₀).card := hT₀card.symm
      _ ≤ D.card := Finset.card_le_card hT₀sub
      _ = 4 := hDcard
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- r = 1: A ∪ B = {1, 2}, so |b - a| = 1 ≠ 2.
    obtain ⟨b₀, hb₀⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have hB_eq : B = {b₀} := Finset.card_eq_one.mp hcardB |>.elim fun x hx => by
      have : b₀ = x := Finset.mem_singleton.mp (hx ▸ hb₀)
      simpa [this] using hx
    have ha₀mem : a₀ ∈ Finset.Icc 1 2 := hunion ▸ Finset.mem_union_left B ha₀
    have hb₀mem : b₀ ∈ Finset.Icc 1 2 := hunion ▸ Finset.mem_union_right A hb₀
    have hne : a₀ ≠ b₀ := fun h => Finset.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)
    have hp := hprod a₀ ha₀
    rw [hB_eq, Finset.prod_singleton] at hp
    simp only [Finset.mem_Icc] at ha₀mem hb₀mem
    omega
  · rfl
  · -- r = 3: every a ∈ A has shift a = {-2, -1, 1}, forcing ∑ shift a = -2 and hence a unique a ∈ A.
    have hT_eq : ∀ a ∈ A, shift a = {-2, -1, 1} := by
      intro a ha
      obtain ⟨hTsub, hTcard, hTprod⟩ := hT_props a ha
      have hscard : (D \ shift a).card = 1 := by
        rw [Finset.card_sdiff_of_subset hTsub, hDcard, hTcard]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hscard
      have hsplit : (∏ d ∈ D \ shift a, d) * (∏ d ∈ shift a, d) = ∏ d ∈ D, d :=
        Finset.prod_sdiff hTsub
      rw [hx, Finset.prod_singleton, hTprod, hDprod] at hsplit
      have hx2 : x = 2 := by omega
      have hDeq : (D \ shift a) ∪ shift a = D := Finset.sdiff_union_of_subset hTsub
      have hdisjT : Disjoint (D \ shift a) (shift a) := Finset.sdiff_disjoint
      ext z
      constructor
      · intro hz
        have hzD : z ∈ D := hTsub hz
        have hzne : z ≠ 2 := by
          intro hz2
          subst hz2
          have h2in : (2 : ℤ) ∈ D \ shift a := by
            rw [hx, hx2]; simp
          exact Finset.disjoint_left.mp hdisjT h2in hz
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hzD ⊢
        omega
      · intro hz
        have hzD : z ∈ D := by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          omega
        rw [← hDeq, Finset.mem_union, hx, hx2, Finset.mem_singleton] at hzD
        rcases hzD with rfl | hzT
        · simp at hz
        · exact hzT
    have hsum_eq : ∀ a ∈ A, (∑ b ∈ B, (b : ℤ)) - 3 * (a : ℤ) = -2 := by
      intro a ha
      have hinj : Set.InjOn (fun b : ℕ => (b : ℤ) - (a : ℤ)) (B : Set ℕ) := by
        intro x _ y _ hxy
        dsimp only at hxy
        omega
      have hsum : ∑ x ∈ shift a, x = -2 := by
        rw [hT_eq a ha]; decide
      rw [Finset.sum_image hinj, Finset.sum_sub_distrib, Finset.sum_const, hcardB] at hsum
      simpa using hsum
    have h1lt : 1 < A.card := by omega
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp h1lt
    have hs₁ := hsum_eq a₁ ha₁
    have hs₂ := hsum_eq a₂ ha₂
    omega
  · -- r = 4: shift a₀ = D has product 4 ≠ 2.
    have hTeq : shift a₀ = D :=
      Finset.eq_of_subset_of_card_le hT₀sub (by rw [hDcard, hT₀card])
    rw [hTeq, hDprod] at hT₀prod
    omega

/-- **Theorem 1.1 (Unconditional Polynomial Square Uniqueness over `ℚ[X]`).**
For every integer `k ≥ 1`, `brocardPolyQ k = ∏_{j=1}^k (X + j) + 1` is a square in `ℚ[X]`
if and only if `k = 4`. -/
theorem theorem_1_1_isSquare_brocardPolyQ_iff {k : ℕ} (hk : 1 ≤ k) :
    IsSquare (brocardPolyQ k) ↔ k = 4 := by
  constructor
  · rintro ⟨S₀, hS₀⟩
    have hFne : brocardPolyQ k ≠ 0 := (brocardPolyQ_monic hk).ne_zero
    have hS₀ne : S₀ ≠ 0 := by
      intro h0; subst h0; simp at hS₀; exact hFne hS₀
    have hdeg : k = 2 * S₀.natDegree := by
      have := congrArg Polynomial.natDegree hS₀
      rw [brocardPolyQ_natDegree hk, Polynomial.natDegree_mul hS₀ne hS₀ne] at this
      omega
    set r := S₀.natDegree
    have hr : 1 ≤ r := by omega
    have hlc : S₀.leadingCoeff * S₀.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hS₀
      rw [(brocardPolyQ_monic hk).leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have hlc_cases : S₀.leadingCoeff = 1 ∨ S₀.leadingCoeff = -1 := by
      have : (S₀.leadingCoeff - 1) * (S₀.leadingCoeff + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    obtain ⟨S, hSmonic, hSdeg, hSsq⟩ :
        ∃ S : Polynomial ℚ, S.Monic ∧ S.natDegree = r ∧ S ^ 2 = brocardPolyQ (2 * r) := by
      rcases hlc_cases with h1 | hm1
      · refine ⟨S₀, h1, rfl, ?_⟩
        rw [sq, ← hS₀, hdeg]
      · refine ⟨-S₀, ?_, by simp [r], ?_⟩
        · change (-S₀).leadingCoeff = 1
          rw [Polynomial.leadingCoeff_neg, hm1]
          norm_num
        · rw [neg_sq, sq, ← hS₀, hdeg]
    have hdiff : (S - 1) * (S + 1) = brocardProdQ (2 * r) := by
      have : (S - 1) * (S + 1) = S ^ 2 - 1 := by ring
      rw [this, hSsq, brocardPolyQ]
      ring
    have hSm_monic : (S - 1).Monic := by
      rw [sub_eq_add_neg]
      refine hSmonic.add_of_left ?_
      rw [Polynomial.degree_neg, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hSmonic.ne_zero, hSdeg]
      exact_mod_cast hr
    have hSp_monic : (S + 1).Monic := by
      refine hSmonic.add_of_left ?_
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hSmonic.ne_zero, hSdeg]
      exact_mod_cast hr
    have hSm_deg : (S - 1).natDegree = r := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hSdeg
      · rw [Polynomial.natDegree_neg, Polynomial.natDegree_one, hSdeg]; exact hr
    have hSp_deg : (S + 1).natDegree = r := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hSdeg
      · rw [Polynomial.natDegree_one, hSdeg]; exact hr
    let A : Finset ℕ := (Finset.Icc 1 (2 * r)).filter (fun j : ℕ => (S - 1).eval (-(j : ℚ)) = 0)
    let B : Finset ℕ := (Finset.Icc 1 (2 * r)).filter (fun j : ℕ => (S + 1).eval (-(j : ℚ)) = 0)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      simp only [A, B, Finset.mem_filter, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_one] at hjA hjB
      linarith
    have hunion : A ∪ B = Finset.Icc 1 (2 * r) := by
      ext j
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · intro hj
        have h0 : ((S - 1) * (S + 1)).eval (-(j : ℚ)) = 0 := by
          rw [hdiff, brocardProdQ_eval]
          refine Finset.prod_eq_zero hj ?_
          ring
        rw [Polynomial.eval_mul] at h0
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact Or.inl ⟨hj, h1⟩
        · exact Or.inr ⟨hj, h2⟩
    have hdvdA : (∏ a ∈ A, (X + C (a : ℚ))) ∣ (S - 1) :=
      prod_X_add_C_dvd_of_eval_neg_eq_zero (S - 1) A fun a ha => (Finset.mem_filter.mp ha).2
    have hdvdB : (∏ b ∈ B, (X + C (b : ℚ))) ∣ (S + 1) :=
      prod_X_add_C_dvd_of_eval_neg_eq_zero (S + 1) B fun b hb => (Finset.mem_filter.mp hb).2
    have hcardA_le : A.card ≤ r := by
      rcases hdvdA with ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by
        intro h0; subst h0; simp at hQ; exact hSm_monic.ne_zero hQ
      have := congrArg Polynomial.natDegree hQ
      rw [hSm_deg, Polynomial.natDegree_mul (monic_prod_X_add_C A).ne_zero hQne,
        natDegree_prod_X_add_C] at this
      omega
    have hcardB_le : B.card ≤ r := by
      rcases hdvdB with ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by
        intro h0; subst h0; simp at hQ; exact hSp_monic.ne_zero hQ
      have := congrArg Polynomial.natDegree hQ
      rw [hSp_deg, Polynomial.natDegree_mul (monic_prod_X_add_C B).ne_zero hQne,
        natDegree_prod_X_add_C] at this
      omega
    have hsum_card : A.card + B.card = 2 * r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
      omega
    have hcardA : A.card = r := by omega
    have hcardB : B.card = r := by omega
    have hSm_eq : S - 1 = ∏ a ∈ A, (X + C (a : ℚ)) := by
      rcases hdvdA with ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by
        intro h0; subst h0; simp at hQ; exact hSm_monic.ne_zero hQ
      have hQdeg : Q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hQ
        rw [hSm_deg, Polynomial.natDegree_mul (monic_prod_X_add_C A).ne_zero hQne,
          natDegree_prod_X_add_C, hcardA] at this
        omega
      have hQlc : Q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hQ
        rw [hSm_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
          (monic_prod_X_add_C A).leadingCoeff, one_mul] at this
        exact this.symm
      have hQ1 : Q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg]
        rw [Polynomial.leadingCoeff, hQdeg] at hQlc
        simp [hQlc]
      rw [hQ, hQ1, mul_one]
    have hSp_eq : S + 1 = ∏ b ∈ B, (X + C (b : ℚ)) := by
      rcases hdvdB with ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by
        intro h0; subst h0; simp at hQ; exact hSp_monic.ne_zero hQ
      have hQdeg : Q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hQ
        rw [hSp_deg, Polynomial.natDegree_mul (monic_prod_X_add_C B).ne_zero hQne,
          natDegree_prod_X_add_C, hcardB] at this
        omega
      have hQlc : Q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hQ
        rw [hSp_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
          (monic_prod_X_add_C B).leadingCoeff, one_mul] at this
        exact this.symm
      have hQ1 : Q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg]
        rw [Polynomial.leadingCoeff, hQdeg] at hQlc
        simp [hQlc]
      rw [hQ, hQ1, mul_one]
    have hprod_int : ∀ a ∈ A, ∏ b ∈ B, ((b : ℤ) - (a : ℤ)) = 2 := by
      intro a ha
      have hsub : (S + 1) - (S - 1) = (2 : Polynomial ℚ) := by ring
      have heval := congrArg (Polynomial.eval (-(a : ℚ))) hsub
      rw [hSp_eq, hSm_eq, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_prod] at heval
      have hzero : ∏ a' ∈ A, (X + C (a' : ℚ)).eval (-(a : ℚ)) = 0 :=
        Finset.prod_eq_zero ha (by simp)
      rw [hzero, sub_zero] at heval
      have heval' : ((∏ b ∈ B, ((b : ℤ) - (a : ℤ)) : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
        rw [Int.cast_prod]
        simpa [sub_eq_neg_add] using heval
      exact Int.cast_injective heval'
    have hr2 : r = 2 :=
      root_partition_forces_r_eq_two hr A B hdisj hunion hcardA hcardB hprod_int
    omega
  · rintro rfl
    exact ⟨X ^ 2 + C 5 * X + C 5, by rw [← sq, euler_k4_identity_Q]⟩

/-- **Theorem 1.1 over `ℤ[X]`:** `brocardPoly k` is a square in `ℤ[X]` iff `k = 4`. -/
theorem theorem_1_1_isSquare_brocardPoly_iff {k : ℕ} (hk : 1 ≤ k) :
    IsSquare (brocardPoly k) ↔ k = 4 := by
  constructor
  · rintro ⟨S, hS⟩
    have hQ : IsSquare (brocardPolyQ k) := by
      refine ⟨S.map (Int.castRingHom ℚ), ?_⟩
      rw [brocardPolyQ_eq_map, hS, Polynomial.map_mul]
    exact (theorem_1_1_isSquare_brocardPolyQ_iff hk).mp hQ
  · rintro rfl
    exact ⟨X ^ 2 + C 5 * X + C 5, by rw [← sq, euler_k4_identity]⟩

end BrocardFactorial
