# Canonical Claim Ledger — `brocard-ramanujan-factorial` (`BrocardFactorial`)

Source claim ledger for statement-fidelity verification of `lean/Challenge.lean` and `lean/BrocardFactorial/`.
Intended companion page (pre-submission): `https://mathdiscoveries.org/results/brocard-ramanujan-factorial`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Coverage Summary

Target `BrocardFactorial`; compared specification in `Challenge.lean` (`63` compared theorems across `Challenge.lean` / `Solution.lean` / `comparator.json`, `233` public library declarations listed in `BrocardFactorial/Verify.lean` across `39` `.lean` files, `33` specification definitions including `3` registered open-problem `Prop` definitions, and `84` public theorems in `BrocardFactorial/Sanity.lean` = `60` affirmative/negative definition tests covering all `30` non-Sort definitions + `20` non-vacuity witnesses covering all `48` unconditional binder-bearing theorems + `4` exact open-problem conditional receipts `L ↔ ¬ D`, with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only; Palomar submission is pending):

- **Complete in pure-kernel Lean 4 with zero external compute certificates (`8 of 8` named analytical theorems, 100%):** Theorems 1.1, 1.2, 1.3 (analytical core plus complete `ℤ²` classifications for all ten even curves `k ∈ {2, 4, 6, 8, 10, 12, 14, 16, 20, 24}`, discharging all `21,148,484` inputs of the five large boxes `k ∈ {10, 14, 16, 20, 24}` in pure-kernel Lean 4 via `BoxSieveCore` and `LargeBoxes`), 2.1, 2.2 (with Part (3) explicitly parameterized by `WeakABC`), 2.3 (Reyssat radical comparison, both directions of the exact minimal Stirling crossover `3^(10 * n) < n! ↔ 160505 ≤ n`, pure-kernel 19-prime modular factorial replay `NoBrownInInterval 7 161000` covering all `160,993` indices `8 ≤ n ≤ 161,000` via `FactorialReplayCore`, `FactorialReplayShard00`–`FactorialReplayShard15`, and `FactorialReplay`, and the unconditional Reyssat-quality ABC barrier for all `n > 7`), 3.1, and 3.2.
- **Split (`0 of 8`):** None.
- **Written-only (`0 of 8`):** None.
- **Claim alignment summary (`63` total claims = `63` exact in pure-kernel Lean 4 + `0` outside-Lean certificates):** Of the `63` compared Lean 4 theorems (`C01`–`C63`), `59` are unconditionally witnessed or binder-free (`48` binder-bearing theorems bound to `Sanity.lean` witnesses + `11` zero-binder closed statements `C01`–`C06`, `C43`–`C47`), and `4` (`C42`, `C50`, `C51`, `C63`) are conditional on registered open problems with exact kernel-checked `L ↔ ¬ D` receipts in `BrocardFactorial/Sanity.lean`. Zero external compute-scale barriers remain (`BARRIERS.md`).

---

## Definitions & Conventions (`30` Core Definitions)

- `IsBrownPair n m` holds iff `n.factorial + 1 = m ^ 2` over `ℕ`.
- `brocardProd k` is the rising-factorial product `∏ j ∈ Finset.Icc 1 k, (X + C (j : ℤ))` in `ℤ[X]`, and `brocardPoly k = brocardProd k + 1` in `ℤ[X]`.
- `brocardProdQ k` is `∏ j ∈ Finset.Icc 1 k, (X + C (j : ℚ))` in `ℚ[X]`, and `brocardPolyQ k = brocardProdQ k + 1` in `ℚ[X]`.
- `binDigitSum n = (Nat.digits 2 n).sum` is the base-2 digit sum (popcount) `s₂(n)` of `n : ℕ`.
- `IsClearedBy d q` holds for `d : ℕ` and `q : ℚ` iff `∃ c : ℤ, (d : ℚ) * q = (c : ℚ)`.
- `PolyClearedBy d P` holds for `d : ℕ` and `P : Polynomial ℚ` iff `∀ i : ℕ, IsClearedBy d (P.coeff i)`.
- `brocardRevPolyQ k = ∏ j ∈ Finset.Icc 1 k, (1 + Polynomial.C (j : ℚ) * Polynomial.X)` in `ℚ[X]`.
- `truncRev r S = ∑ t ∈ Finset.range (r + 1), Polynomial.C (PowerSeries.coeff t S) * Polynomial.X ^ (r - t)` reverses and truncates `S : PowerSeries ℚ` to a polynomial of degree at most `r`.
- `laurentSeries r = PowerSeries.subst ((brocardRevPolyQ (2 * r) : PowerSeries ℚ) - 1) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))` is the formal power-series square root of `brocardRevPolyQ (2 * r)` with constant term `1`.
- `laurentTrunc r = truncRev r (laurentSeries r)` is the monic degree-`r` polynomial `A_r(X) ∈ ℚ[X]`; for `r ≥ 1`, `A_r(X)` is the unique monic degree-`r` truncation of `√F_{2r}` at infinity, whereas at `r = 0` the product convention gives `brocardRevPolyQ 0 = 1`, `A_0 = 1`, and `D(0) = 1` (while `brocardPolyQ 0 = 2`).
- `laurentDenom r = (Finset.range (r + 1)).lcm fun i => ((laurentTrunc r).coeff i).den` is the least common multiple of the reduced denominators of coefficients `0..r` of `laurentTrunc r`.
- `laurentDenomFormula r` is `1` if `r % 4 = 0`, `2 ^ padicValNat 2 (r / 2).factorial` if `r % 4 = 2`, and `2 ^ (2 * r - binDigitSum r)` otherwise (odd `r`).
- `laurentIntPoly r = ∑ i ∈ Finset.range (r + 1), Polynomial.C (((laurentTrunc r).coeff i).num * ((laurentDenom r / ((laurentTrunc r).coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i` is the scaled integer polynomial `D(2r) A_r(X) ∈ ℤ[X]`.
- `brocardDelta r = (laurentIntPoly r) ^ 2 - Polynomial.C ((laurentDenom r : ℤ) ^ 2) * brocardPoly (2 * r)` is the integer Runge residual `Δ_{2r}(X) ∈ ℤ[X]`.
- `PolyPosShift P X0` asserts for `P : Polynomial ℤ` and `X0 : ℤ` that `0 < (P.comp (Polynomial.X + Polynomial.C X0)).coeff 0` and `∀ i : ℕ, 0 ≤ (P.comp (Polynomial.X + Polynomial.C X0)).coeff i`.
- `primorial n = ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p` and `radical n = ∏ p ∈ n.primeFactors, p`.
- `WeakABC K_num K_den p_eps q_eps` asserts that for all `a b c : ℕ` with `0 < a`, `0 < b`, `a + b = c`, and `Nat.Coprime a b`, `(K_den * c) ^ q_eps < K_num ^ q_eps * radical (a * b * c) ^ (q_eps + p_eps)`.
- `weakABCCutoff u K_num p_eps q_eps` sets `d := q_eps - p_eps`, `e1 := (4 * (q_eps + p_eps) + d - 1) / d`, `e2 := (8 * q_eps + d - 1) / d` (equal to `⌈4(q_eps + p_eps)/d⌉` and `⌈8 q_eps / d⌉` when `p_eps < q_eps`), and returns `max u (max 2 (2 * 3 ^ e1 * (u * K_num) ^ e2))`.
- `NoBrownInInterval lo hi` asserts `∀ n m : ℕ, lo < n → n ≤ hi → ¬ IsBrownPair n m`.
- Sieve cost-model and forward-difference definitions for Theorem 3.2:
  - `twoRegimePassCost N survivors = min N (survivors * Nat.sqrt N)` and `twoRegimeTotalCost N K S = ∑ i ∈ Finset.range K, twoRegimePassCost N (S i)`.
  - `polyFwdDiffStep h P = P.comp (Polynomial.X + Polynomial.C h) - P` and `polyFwdDiff h k P` iterates `polyFwdDiffStep h` `k` times on `P : Polynomial ℤ`.
  - `sharedCheckpointMulPassCost N B survivors = (N / B + 1) + B ^ 2 + survivors * B` and `mulStride i = 2 ^ (i / 2)`.
  - `sharedCheckpointRingPassCost N B survivors = if B ≤ 1 then N else (N / B + B) * (Nat.log 2 B + 1) ^ 2 + survivors * B` and `ringStride N i = if i < 3 * (Nat.log 2 (Nat.log 2 N + 1) + 1) then 1 else min (Nat.sqrt N) (2 ^ (2 * i / 3))`.

## Registered Open Problems (`3` Parameterless `Prop` Definitions in `Challenge.lean`)

None of these three open-problem propositions (nor their negations) is proved or assumed globally anywhere in the formalization; each serves solely as the right-hand side `¬ D` of an exact kernel-checked conditional non-vacuity receipt (`L ↔ ¬ D`) in `BrocardFactorial/Sanity.lean`:

- **`BrocardFactorial.WeakABCConjectureFails`** (open effective weak-ABC conjecture, J. Oesterlé 1985 and D. W. Masser 1985; see also M. Overholt 1993 and A. Dąbrowski 1996):
  For all natural numbers K_num, K_den, p_eps, q_eps with 1 ≤ K_num, 1 ≤ K_den, 1 ≤ p_eps, and p_eps < q_eps, WeakABC K_num K_den p_eps q_eps fails (no effective weak-ABC parameters exist for any rational ε = p_eps / q_eps ∈ (0, 1)).

- **`BrocardFactorial.BrocardNoSolutionGe160505`** (open Brocard–Ramanujan problem, H. Brocard 1876 and S. Ramanujan 1913; the cited searches by B. C. Berndt & W. F. Galway 2000, R. Matson 2017, and A. Epstein & J. Glickman 2020 report no additional Brown pair for `7 < n ≤ 10^{15}`, while the all-`n` tail remains open):
  For all natural numbers n and m with 160505 ≤ n, ¬ IsBrownPair n m (no Brocard–Ramanujan solution n! + 1 = m^2 exists with n ≥ 160505).

- **`BrocardFactorial.BrocardConjectureGivenSieve`** (open Brocard–Ramanujan problem above the sieve cutoff `160504`, H. Brocard 1876 and S. Ramanujan 1913):
  If NoBrownInInterval 7 160504 holds, then for all natural numbers n and m with 7 < n, ¬ IsBrownPair n m (no Brown pair exists with n > 7 once the interval 7 < n ≤ 160504 is excluded).

---

## Section 1: Compared Lean 4 Theorem Claims (`C01`–`C63`)

### 1.1 Concrete Witnesses & Euler's `k = 4` Identity (`C01`–`C06`)

- **C01 (`BrocardFactorial.brown_four`, supporting):**
  IsBrownPair 4 5 holds (4! + 1 = 5^2).

- **C02 (`BrocardFactorial.brown_five`, supporting):**
  IsBrownPair 5 11 holds (5! + 1 = 11^2).

- **C03 (`BrocardFactorial.brown_seven`, supporting):**
  IsBrownPair 7 71 holds (7! + 1 = 71^2).

- **C04 (`BrocardFactorial.brown_six_at_one`, supporting):**
  Polynomial.eval 1 (brocardPoly 6) = 71 ^ 2.

- **C05 (`BrocardFactorial.brown_six_at_neg_eight`, supporting):**
  Polynomial.eval (-8) (brocardPoly 6) = 71 ^ 2.

- **C06 (`BrocardFactorial.euler_k4_identity`, supporting):**
  In ℤ[X], brocardPoly 4 = (Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ^ 2.

### 1.2 Theorem 1.1 — Unconditional Polynomial Square Uniqueness (`C07`–`C08`)

- **C07 (`BrocardFactorial.theorem_1_1_isSquare_brocardPolyQ_iff`, main):**
  For every natural number k with 1 ≤ k, IsSquare (brocardPolyQ k) in ℚ[X] holds if and only if k = 4.

- **C08 (`BrocardFactorial.theorem_1_1_isSquare_brocardPoly_iff`, main):**
  For every natural number k with 1 ≤ k, IsSquare (brocardPoly k) in ℤ[X] holds if and only if k = 4.

### 1.3 Theorem 1.2 — Exact All-Even-`k` (`k = 2r`) Mod-8 2-Adic Laurent Denominator Trichotomy (`C09`–`C20`)

- **C09 (`BrocardFactorial.laurentTrunc_monic`, supporting):**
  For every natural number r, laurentTrunc r is monic in ℚ[X].

- **C10 (`BrocardFactorial.laurentTrunc_natDegree`, supporting):**
  For every natural number r, (laurentTrunc r).natDegree = r.

- **C11 (`BrocardFactorial.laurentTrunc_sq_sub_natDegree_le`, supporting):**
  For every natural number r with 1 ≤ r, ((laurentTrunc r) ^ 2 - brocardPolyQ (2 * r)).natDegree ≤ r - 1.

- **C12 (`BrocardFactorial.laurentTrunc_unique`, main):**
  For every natural number r with 1 ≤ r and every polynomial P : Polynomial ℚ that is monic with P.natDegree = r and (P ^ 2 - brocardPolyQ (2 * r)).natDegree ≤ r - 1, we have P = laurentTrunc r.

- **C13 (`BrocardFactorial.laurentDenom_pos`, supporting):**
  For every natural number r, 0 < laurentDenom r.

- **C14 (`BrocardFactorial.polyClearedBy_laurentTrunc_iff`, main):**
  For all natural numbers r and d, PolyClearedBy d (laurentTrunc r) holds if and only if laurentDenom r ∣ d.

- **C15 (`BrocardFactorial.laurentDenom_le_of_polyClearedBy`, main):**
  For all natural numbers r and d with 0 < d, if PolyClearedBy d (laurentTrunc r), then laurentDenom r ≤ d.

- **C16 (`BrocardFactorial.laurentDenom_mod_four_eq_zero`, main):**
  For every natural number s, laurentDenom (4 * s) = 1.

- **C17 (`BrocardFactorial.exists_int_poly_laurentTrunc_four_mul`, main):**
  For every natural number s, there exists P : Polynomial ℤ such that Polynomial.map (Int.castRingHom ℚ) P = laurentTrunc (4 * s).

- **C18 (`BrocardFactorial.laurentDenom_mod_four_eq_two`, main):**
  For every natural number s, laurentDenom (4 * s + 2) = 2 ^ padicValNat 2 (2 * s + 1).factorial.

- **C19 (`BrocardFactorial.laurentDenom_odd`, main):**
  For every natural number m, laurentDenom (2 * m + 1) = 2 ^ (2 * (2 * m + 1) - binDigitSum (2 * m + 1)).

- **C20 (`BrocardFactorial.theorem_1_2_laurent_denom_trichotomy`, main):**
  For every natural number r, laurentDenom r = laurentDenomFormula r.

### 1.4 Theorem 1.3 — General Runge Exclusion & Complete Ten-Curve `ℤ²` Solutions (`C21`–`C36`)

- **C21 (`BrocardFactorial.laurentIntPoly_map`, supporting):**
  For every natural number r, Polynomial.map (Int.castRingHom ℚ) (laurentIntPoly r) = Polynomial.C (laurentDenom r : ℚ) * laurentTrunc r.

- **C22 (`BrocardFactorial.theorem_1_3_delta_natDegree_le`, main):**
  For every natural number r with 1 ≤ r, (brocardDelta r).natDegree ≤ r - 1.

- **C23 (`BrocardFactorial.theorem_1_3_delta_ne_zero`, main):**
  For every natural number r with 1 ≤ r and r ≠ 2, brocardDelta r ≠ 0.

- **C24 (`BrocardFactorial.abs_sq_sub_sq_ge`, supporting):**
  For all integers X and Y with 1 ≤ X, 0 ≤ Y, and X ≠ Y, we have 2 * X - 1 ≤ |X ^ 2 - Y ^ 2|.

- **C25 (`BrocardFactorial.theorem_1_3_horner_taylor_runge_exclusion`, main):**
  For every even natural number k, integers D, X0, σ with 1 ≤ D and σ = 1 ∨ σ = -1, and integer polynomials A_int, Δ : Polynomial ℤ satisfying A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ, PolyPosShift A_int X0, PolyPosShift (Polynomial.C σ * Δ) X0, and PolyPosShift (Polynomial.C 2 * A_int - 1 - Polynomial.C σ * Δ) X0, every integer solution (x, y) ∈ ℤ² to Polynomial.eval x (brocardPoly k) = y ^ 2 satisfies -(k : ℤ) - X0 ≤ x ∧ x < X0.

- **C26 (`BrocardFactorial.theorem_1_3_horner_taylor_runge_exclusion_both`, main):**
  For every even natural number k, integers D, X0, σ with 1 ≤ D and σ = 1 ∨ σ = -1, and integer polynomials A_int, Δ : Polynomial ℤ satisfying A_int ^ 2 - Polynomial.C (D ^ 2) * brocardPoly k = Δ, PolyPosShift A_int X0, PolyPosShift (Polynomial.C σ * Δ) X0, PolyPosShift (Polynomial.C 2 * A_int - 1 - Δ) X0, and PolyPosShift (Polynomial.C 2 * A_int - 1 + Δ) X0, every integer solution (x, y) ∈ ℤ² to Polynomial.eval x (brocardPoly k) = y ^ 2 satisfies -(k : ℤ) - X0 ≤ x ∧ x < X0.

- **C27 (`BrocardFactorial.theorem_1_3_solutions_k2`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 2) = y ^ 2 holds if and only if (x = -2 ∨ x = -1) ∧ (y = 1 ∨ y = -1).

- **C28 (`BrocardFactorial.theorem_1_3_solutions_k4`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 4) = y ^ 2 holds if and only if y = x ^ 2 + 5 * x + 5 ∨ y = -(x ^ 2 + 5 * x + 5).

- **C29 (`BrocardFactorial.theorem_1_3_solutions_k6`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 6) = y ^ 2 holds if and only if ((-6 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1)) ∨ ((x = 1 ∨ x = -8) ∧ (y = 71 ∨ y = -71)).

- **C30 (`BrocardFactorial.theorem_1_3_solutions_k8`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 8) = y ^ 2 holds if and only if (-8 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1).

- **C31 (`BrocardFactorial.theorem_1_3_solutions_k12`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 12) = y ^ 2 holds if and only if (-12 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1).

- **C32 (`BrocardFactorial.theorem_1_3_solutions_k10`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 10) = y ^ 2 holds if and only if (-10 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1).

- **C33 (`BrocardFactorial.theorem_1_3_solutions_k14`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 14) = y ^ 2 holds if and only if (-14 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1).

- **C34 (`BrocardFactorial.theorem_1_3_solutions_k16`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 16) = y ^ 2 holds if and only if (-16 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1).

- **C35 (`BrocardFactorial.theorem_1_3_solutions_k20`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 20) = y ^ 2 holds if and only if (-20 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1).

- **C36 (`BrocardFactorial.theorem_1_3_solutions_k24`, main):**
  For all integers x and y, Polynomial.eval x (brocardPoly 24) = y ^ 2 holds if and only if (-24 ≤ x ∧ x ≤ -1) ∧ (y = 1 ∨ y = -1).

### 1.5 Theorem 2.1 — Unconditional Euclid–Jacobi Linear Non-Square Cutoff (`C37`–`C38`)

- **C37 (`BrocardFactorial.theorem_2_1_exists_odd_prime_nonresidue`, main):**
  For every integer A with A ≠ 0 and ¬ IsSquare A, there exists a natural number p such that Nat.Prime p, p ≠ 2, p < 8 * A.natAbs, ¬ (p : ℤ) ∣ A, jacobiSym A p = -1, and ¬ IsSquare (A : ZMod p).

- **C38 (`BrocardFactorial.theorem_2_1_no_factorial_shift_solution`, main):**
  For every integer A with A ≠ 0 and ¬ IsSquare A, there exists a natural number p such that Nat.Prime p, p ≠ 2, p < 8 * A.natAbs, ¬ (p : ℤ) ∣ A, jacobiSym A p = -1, and for every natural number n with p ≤ n and every integer m, (n.factorial : ℤ) + A ≠ m ^ 2.

### 1.6 Theorem 2.2 — 2-Adic Absorption, Sylvester–Hanson Primorial Bound, & Effective Weak-ABC Cutoff (`C39`–`C42`)

- **C39 (`BrocardFactorial.theorem_2_2_two_adic_absorption`, main):**
  For all natural numbers n, u, m with 1 ≤ u, n.factorial + u ^ 2 = m ^ 2, and 2 * padicValNat 2 u + 3 ≤ n - binDigitSum n, either (padicValNat 2 (m - u) = padicValNat 2 u + 1 ∧ padicValNat 2 (m + u) = n - binDigitSum n - padicValNat 2 u - 1) or (padicValNat 2 (m + u) = padicValNat 2 u + 1 ∧ padicValNat 2 (m - u) = n - binDigitSum n - padicValNat 2 u - 1).

- **C40 (`BrocardFactorial.theorem_2_2_two_adic_absorption_finset`, main):**
  For all natural numbers n, u, m with 1 ≤ u, n.factorial + u ^ 2 = m ^ 2, and 2 * padicValNat 2 u + 3 ≤ n - binDigitSum n, the finite-set equality ({padicValNat 2 (m - u), padicValNat 2 (m + u)} : Finset ℕ) = {padicValNat 2 u + 1, n - binDigitSum n - padicValNat 2 u - 1} holds.

- **C41 (`BrocardFactorial.theorem_2_2_primorial_lt_three_pow`, main):**
  For every natural number n with 1 ≤ n, primorial n < 3 ^ n.

- **C42 (`BrocardFactorial.theorem_2_2_effective_weak_abc_cutoff`, main, conditional on open problem `BrocardFactorial.WeakABCConjectureFails`):**
  For all natural numbers u, K_num, K_den, p_eps, q_eps with 1 ≤ u, 1 ≤ K_num, 1 ≤ K_den, 1 ≤ p_eps, p_eps < q_eps, and WeakABC K_num K_den p_eps q_eps, every natural-number solution (n, m) to n.factorial + u ^ 2 = m ^ 2 satisfies n < weakABCCutoff u K_num p_eps q_eps.
  *Conditional non-vacuity receipt:* joint satisfiability of the hypotheses is proved equivalent to `¬ WeakABCConjectureFails` separately in `BrocardFactorial/Sanity.lean` (`theorem_2_2_effective_weak_abc_cutoff_conditional`).

### 1.7 Theorem 2.3 — Reyssat Radical Comparison, Stirling Crossover Minimality, Finite Sieve Exclusion, & Unconditional Reyssat-Quality ABC Barrier (`C43`–`C51`, `C62`–`C63`)

- **C43 (`BrocardFactorial.theorem_2_3_reyssat_below_five_thirds`, supporting):**
  2 + 3 ^ 10 * 109 = 23 ^ 5, Nat.Coprime 2 (3 ^ 10 * 109), (23 ^ 5) ^ 3 < (2 * 3 * 109 * 23) ^ 5, and 23 ^ 15 < 15042 ^ 5.

- **C44 (`BrocardFactorial.theorem_2_3_reyssat_radical_eq`, supporting):**
  radical (2 * (3 ^ 10 * 109) * 23 ^ 5) = 15042.

- **C45 (`BrocardFactorial.theorem_2_3_reyssat_radical_below_five_thirds`, main):**
  2 + 3 ^ 10 * 109 = 23 ^ 5, Nat.Coprime 2 (3 ^ 10 * 109), and (23 ^ 5) ^ 3 < radical (2 * (3 ^ 10 * 109) * 23 ^ 5) ^ 5.

- **C46 (`BrocardFactorial.factorial_gt_59049_pow_base`, supporting):**
  59049 ^ 160505 < Nat.factorial 160505.

- **C47 (`BrocardFactorial.factorial_lt_59049_pow_pred`, supporting):**
  Nat.factorial 160504 < 59049 ^ 160504.

- **C48 (`BrocardFactorial.factorial_gt_three_pow_ten_mul`, supporting):**
  For every natural number n with 160505 ≤ n, 3 ^ (10 * n) < n.factorial.

- **C49 (`BrocardFactorial.factorial_gt_three_pow_ten_mul_iff`, main):**
  For every natural number n, 3 ^ (10 * n) < n.factorial holds if and only if 160505 ≤ n.

- **C50 (`BrocardFactorial.theorem_2_3_reyssat_barrier_of_ge`, main, conditional on open problem `BrocardFactorial.BrocardNoSolutionGe160505`):**
  For all natural numbers n and m with 160505 ≤ n and IsBrownPair n m, we have Nat.Coprime n.factorial 1 and radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3.
  *Conditional non-vacuity receipt:* joint satisfiability of the hypotheses is proved equivalent to `¬ BrocardNoSolutionGe160505` separately in `BrocardFactorial/Sanity.lean` (`theorem_2_3_reyssat_barrier_of_ge_conditional`).

- **C51 (`BrocardFactorial.theorem_2_3_of_noBrownInInterval`, main, conditional on open problem `BrocardFactorial.BrocardConjectureGivenSieve`):**
  For every natural number N with 160504 ≤ N and NoBrownInInterval 7 N, and all natural numbers n and m with 7 < n and IsBrownPair n m, we have 160505 ≤ n and radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3.
  *Conditional non-vacuity receipt:* joint satisfiability of the hypotheses is proved equivalent to `¬ BrocardConjectureGivenSieve` separately in `BrocardFactorial/Sanity.lean` (`theorem_2_3_of_noBrownInInterval_conditional`).

- **C62 (`BrocardFactorial.no_brown_solutions_8_to_161000`, main):**
  NoBrownInInterval 7 161000 holds (for all natural numbers n and m with 7 < n and n ≤ 161000, ¬ IsBrownPair n m), proved unconditionally in pure-kernel Lean 4 via single-pass 19-prime modular factorial replay (`161,009 ≤ p ≤ 161,233`).

- **C63 (`BrocardFactorial.theorem_2_3_reyssat_barrier_unconditional`, main, conditional on open problem `BrocardFactorial.BrocardNoSolutionGe160505`):**
  For all natural numbers n and m with 7 < n and IsBrownPair n m, we have 160505 ≤ n and radical (n.factorial * 1 * m ^ 2) ^ 5 < (m ^ 2) ^ 3 (unconditional Reyssat-quality ABC barrier for every hypothetical fourth Brown pair, with zero external compute hypotheses).
  *Conditional non-vacuity receipt:* joint satisfiability of the hypotheses `7 < n ∧ IsBrownPair n m` is proved equivalent to `¬ BrocardNoSolutionGe160505` separately in `BrocardFactorial/Sanity.lean` (`theorem_2_3_reyssat_barrier_unconditional_conditional`, using `no_brown_solutions_8_to_161000`).

### 1.8 Theorem 3.1 — Universal Local Solubility at `ℝ` and Primes `p ≤ n` (`C52`–`C53`)

- **C52 (`BrocardFactorial.theorem_3_1_padic_and_real_solubility`, main):**
  For every natural number n with 4 ≤ n, ((n.factorial + 1 : ℕ) : ℝ) is a square in ℝ, n.factorial + 1 ≡ 1 [MOD 8], and for every prime p ≤ n (with Fact p.Prime), ((n.factorial + 1 : ℕ) : ℤ_[p]) is a square in ℤ_[p] and ((n.factorial + 1 : ℕ) : ℚ_[p]) is a square in ℚ_[p].

- **C53 (`BrocardFactorial.theorem_3_1_universal_local_solubility`, main):**
  For every natural number n with 4 ≤ n, (1) for every e : ℕ there exists m : ℕ with m ^ 2 ≡ n.factorial + 1 [MOD 2 ^ e], (2) for every prime p ≤ n and every e : ℕ there exists m : ℕ with m ^ 2 ≡ n.factorial + 1 [MOD p ^ e], and (3) for every natural number M > 0 whose prime factors are all ≤ n there exists m : ℕ with m ^ 2 ≡ n.factorial + 1 [MOD M].

### 1.9 Theorem 3.2 — Zero Small-Prime Filtering and Defined Sieve Cost-Model Bounds (`C54`–`C61`)

- **C54 (`BrocardFactorial.theorem_3_2_sieve_prime_gt`, main):**
  For all natural numbers n, p, e with 4 ≤ n and Nat.Prime p, if ∀ m : ℕ, ¬ (m ^ 2 ≡ n.factorial + 1 [MOD p ^ e]), then n < p.

- **C55 (`BrocardFactorial.theorem_3_2_two_regime_lower_bound`, main):**
  For all natural numbers N and K with 1 ≤ N and Nat.log 2 N / 2 ≤ K, and every survivor schedule S : ℕ → ℕ satisfying N / 2 ^ i ≤ S i for all i < Nat.log 2 N / 2, we have (Nat.log 2 N / 2) * N ≤ twoRegimeTotalCost N K S.

- **C56 (`BrocardFactorial.theorem_3_2_two_regime_tail_upper_bound`, main):**
  For all natural numbers N and K and every survivor schedule S : ℕ → ℕ satisfying S i ≤ N / 2 ^ i for all i < K, we have ∑ i ∈ Finset.Ico (Nat.log 2 N / 2 + 1) K, twoRegimePassCost N (S i) ≤ 2 * N.

- **C57 (`BrocardFactorial.theorem_3_2_block_checkpoint_factorization`, supporting):**
  For all natural numbers B, q, r, (q * B + r).factorial = (q * B).factorial * ∏ j ∈ Finset.Icc 1 r, (q * B + j).

- **C58 (`BrocardFactorial.theorem_3_2_checkpoint_step`, main):**
  For all natural numbers B and q, (((q + 1) * B).factorial : ℤ) = ((q * B).factorial : ℤ) * Polynomial.eval ((q * B : ℕ) : ℤ) (brocardProd B).

- **C59 (`BrocardFactorial.theorem_3_2_forward_diff_const`, main):**
  For every natural number B, polyFwdDiff (B : ℤ) B (brocardProd B) = Polynomial.C ((B.factorial : ℤ) * (B : ℤ) ^ B).

- **C60 (`BrocardFactorial.theorem_3_2_shared_checkpoint_mul_ops`, main):**
  For all natural numbers N and K with 1 ≤ N and K ≤ Nat.log 2 N + 1, and every survivor schedule S : ℕ → ℕ satisfying S i ≤ N / 2 ^ i for all i < K, we have ∑ i ∈ Finset.range K, sharedCheckpointMulPassCost N (mulStride i) (S i) ≤ 12 * N.

- **C61 (`BrocardFactorial.theorem_3_2_shared_checkpoint_ring_ops`, main):**
  For all natural numbers N and K with 1 ≤ N and K ≤ Nat.log 2 N + 1, and every survivor schedule S : ℕ → ℕ satisfying S i ≤ N / 2 ^ i for all i < K, we have ∑ i ∈ Finset.range K, sharedCheckpointRingPassCost N (ringStride N i) (S i) ≤ 3 * N * (Nat.log 2 (Nat.log 2 N + 1) + 1) + 266 * N.

---

## Section 2: External Compute-Scale Certificates (`0` Open; See `BARRIERS.md`)

None. Both former external compute-scale barriers (`B1`: Theorem 1.3 large Runge boxes `k ∈ {10, 14, 16, 20, 24}`, and `B2`: Theorem 2.3 finite 19-prime quadratic-residue sieve `NoBrownInInterval 7 161000`) are completely discharged in pure-kernel Lean 4 (`63 of 63` claims = `100%` pure-kernel Lean 4).
