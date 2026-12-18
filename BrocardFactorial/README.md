# `BrocardFactorial` — Pure-Kernel Lean 4 Formalization (`brocard-ramanujan-factorial`)

**Author:** Tyler B. Hughes (Generated and checked by AI systems.)  
**Review status:** No human mathematician has yet refereed the proof.  
**Toolchain:** Lean `v4.35.0` with Mathlib (`lean-toolchain`)  
**Palomar Comparator surface (pre-submission):** `63` compared theorems (`Challenge.lean` intentionally holds `63` `sorry` specification placeholders configured for Comparator verification against `Solution.lean` per `comparator.json` upon Palomar submission, which is pending; `Solution.lean` and the supporting `BrocardFactorial` proof library — `233` explicit axiom-checked declarations in `BrocardFactorial/Verify.lean` covering all `63` compared theorems, plus `84` public sanity theorems in `BrocardFactorial/Sanity.lean`, across `38` sorry-free `.lean` files; `39` `.lean` files total including `Challenge.lean` — use zero `sorry`, zero `native_decide`, zero external compute certificates, and standard axioms `{propext, Classical.choice, Quot.sound}` only, as recorded in the local pure-kernel receipt `BrocardFactorial/receipt.json` and `BrocardFactorial/axioms.out`).

---

## 1. Scope and Coverage (Exact Claim Denominators)

This library formalizes compared analytical statements for all eight analytical theorems (Theorems 1.1, 1.2, 1.3, 2.1, 2.2, 2.3, 3.1, and 3.2) for Brocard's Problem (`n! + 1 = m^2`; Brocard 1876, Ramanujan 1913), its rising-factorial curves `F_k(x) = ∏_{j=1}^k (x + j) + 1 = y^2`, shifted factorials `n! + A = m^2`, ABC barriers, local solubility for `n ≥ 4` at `ℝ` and primes `p ≤ n`, and defined sieve cost-model bounds.

Brocard's Problem in full generality (whether `(4, 5)`, `(5, 11)`, and `(7, 71)` are the only positive integer solutions to `n! + 1 = m^2`) and the effective weak-ABC conjecture remain open. Hypothesis-satisfiability of `IsBrownPair` is witnessed constructively by `brown_four`, `brown_five`, and `brown_seven`, and the `k = 6` Ramanujan–Brown curve points are witnessed by `brown_six_at_one` and `brown_six_at_neg_eight`.

**Exact coverage across the companion v3 preprint and this package (`15 of 15` main preprint results / `35 of 35` tracked paper claims, mapping into all `8` analytical result groups and `63 of 63` compared Comparator theorems = `100%` pure-kernel Lean 4):**

- **Complete in pure-kernel Lean 4 with zero external compute certificates (`8 of 8` result groups, `63 of 63` compared theorems, `100%`):**
  1. **Theorem 1.1 (Polynomial Square Uniqueness):** `theorem_1_1_isSquare_brocardPolyQ_iff` and `theorem_1_1_isSquare_brocardPoly_iff` prove `IsSquare (brocardPolyQ k) ↔ k = 4` (and over `ℤ[X]`) for all `k ≥ 1`, pairing Euler's identity `euler_k4_identity` with divisor-set exclusion for `k ≠ 4`.
  2. **Theorem 1.2 (All-Even-`k`, `k = 2r`, Mod-8 2-Adic Laurent Denominator Trichotomy):** `theorem_1_2_laurent_denom_trichotomy` proves the exact minimal positive clearing denominator `laurentDenom r` of the monic degree-`r` Laurent polynomial truncation `laurentTrunc r` (the unique monic degree-`r` truncation of `√F_{2r}` at infinity for `r ≥ 1`, with `A_0 = D(0) = 1` by product convention at `r = 0`) for every `r`: `1` when `r % 4 = 0` (`k = 8s`), `2 ^ padicValNat 2 (r / 2).factorial` when `r % 4 = 2` (`k = 8s + 4`), and `2 ^ (2 * r - binDigitSum r)` when `r` is odd (`k = 4m + 2`).
  3. **Theorem 1.3 (General Runge Exclusion & Complete Ten-Curve `ℤ²` Solutions):** `theorem_1_3_delta_natDegree_le`, `theorem_1_3_delta_ne_zero`, `abs_sq_sub_sq_ge`, `theorem_1_3_horner_taylor_runge_exclusion[_both]`, and complete `ℤ²` solution classifications for all ten even curves `k ∈ {2, 4, 6, 8, 10, 12, 14, 16, 20, 24}` (`theorem_1_3_solutions_k{2,4,6,8,10,12,14,16,20,24}`), discharging all five large Runge boxes (`X_0(16) = 1,014`, `X_0(10) = 20,276`, `X_0(20) = 56,145`, `X_0(24) = 464,066`, `X_0(14) = 20,606,983`; `21,148,484` inputs total) in pure-kernel Lean 4 via `BoxSieveCore` and `LargeBoxes` (agreeing on these ten curves with N. Abe 2000 and H. Wada 2003).
  4. **Theorem 2.1 (Unconditional Euclid–Jacobi Linear Cutoff `p_min(A) < 8|A|`):** `theorem_2_1_exists_odd_prime_nonresidue` and `theorem_2_1_no_factorial_shift_solution` prove unconditionally (via CRT and quadratic reciprocity, without GRH or Dirichlet's theorem) that every nonzero non-square integer `A` admits an odd prime `p < 8 * A.natAbs` with `¬ (p : ℤ) ∣ A` and `jacobiSym A p = -1`, ruling out all solutions to `n! + A = m^2` for `n ≥ p`.
  5. **Theorem 2.2 (2-Adic Absorption, Sylvester–Hanson Primorial Bound, and Effective Weak-ABC Cutoff):** `theorem_2_2_two_adic_absorption[_finset]`, `theorem_2_2_primorial_lt_three_pow` (`primorial n < 3^n` for all `n ≥ 1`), and `theorem_2_2_effective_weak_abc_cutoff` (explicit cutoff `weakABCCutoff` conditional on an admissible `WeakABC` tuple with `u, K_num, K_den ≥ 1` and `1 ≤ p_eps < q_eps`, zero custom axioms; open-problem receipt `L ↔ ¬ WeakABCConjectureFails` in `Sanity.lean`).
  6. **Theorem 2.3 (Stirling Crossover Minimality, Pure-Kernel Exclusion `8 ≤ n ≤ 161,000`, & Unconditional Reyssat-Quality ABC Barrier):** Pure-kernel Lean 4 proves `theorem_2_3_reyssat_radical_eq` (`radical (2 * (3^10 * 109) * 23^5) = 15042`), `theorem_2_3_reyssat_radical_below_five_thirds`, both sides of the exact minimal Stirling crossover `factorial_gt_three_pow_ten_mul_iff` (`3^(10 * n) < n! ↔ 160505 ≤ n`), `theorem_2_3_reyssat_barrier_of_ge`, `theorem_2_3_of_noBrownInInterval`, the pure-kernel 19-prime modular factorial replay `no_brown_solutions_8_to_161000 : NoBrownInInterval 7 161000` across all `160,993` indices `8 ≤ n ≤ 161,000` (`FactorialReplayCore`, `FactorialReplayShard00`–`FactorialReplayShard15`, `FactorialReplay`), and the unconditional Reyssat-quality ABC barrier `theorem_2_3_reyssat_barrier_unconditional` for every Brown pair with `n > 7` (`0` external compute barriers remaining; `BARRIERS.md`).
  7. **Theorem 3.1 (Universal Local Solubility for `n ≥ 4` at `ℝ` and Primes `p ≤ n`):** `theorem_3_1_padic_and_real_solubility` (for `n ≥ 4`: `ℝ`, `mod 8`, and `ℤ_[p]`, `ℚ_[p]` for every prime `p ≤ n`) and `theorem_3_1_universal_local_solubility` (for `n ≥ 4`: `2^e`, `p^e` for every prime `p ≤ n`, and every positive modulus `M` supported on primes `≤ n`, including `M = 1`).
  8. **Theorem 3.2 (Zero Small-Prime Filtering and Defined Sieve Cost-Model Bounds):** `theorem_3_2_sieve_prime_gt`, `theorem_3_2_two_regime_lower_bound` (`≥ H * N` with `H = ⌊⌊log₂ N⌋ / 2⌋` for `N ≥ 1`, `K ≥ H`, and `S(i) ≥ ⌊N / 2^i⌋` for `i < H`), `theorem_3_2_two_regime_tail_upper_bound` (`≤ 2 * N` summed over `H + 1 ≤ i < K` with `H = ⌊⌊log₂ N⌋ / 2⌋` and `H = 0` at `N = 0`, when `S(i) ≤ ⌊N / 2^i⌋` for `i < K`), `theorem_3_2_block_checkpoint_factorization`, `theorem_3_2_checkpoint_step`, `theorem_3_2_forward_diff_const` (`Δ_B^B P_B = B! B^B`), `theorem_3_2_shared_checkpoint_mul_ops` (`≤ 12 * N` for `N ≥ 1`, `K ≤ ⌊log₂ N⌋ + 1`, and `S(i) ≤ ⌊N / 2^i⌋` for `i < K`), and `theorem_3_2_shared_checkpoint_ring_ops` (`≤ 3 * N * (⌊log₂(⌊log₂ N⌋ + 1)⌋ + 1) + 266 * N` under the same hypotheses on `N`, `K`, and `S`).
- **Split (`0 of 8`, 0.0%).**
- **Written-only (`0 of 8`, 0.0%).**

---

## 2. Prior-Work Attribution

- **Brocard's problem and Brown numbers:** H. Brocard (1876), S. Ramanujan (1913), P. Erdős (1963), B. C. Berndt & W. F. Galway (2000; search reporting no additional Brown pair for `7 < n ≤ 10^9`), R. Matson (2017; `7 < n ≤ 10^{12}`), A. Epstein & J. Glickman (2020; `7 < n ≤ 10^{15}`).
- **Consecutive-product square polynomials & Runge curves:** L. Euler (`k = 4` identity `x(x+1)(x+2)(x+3) + 1 = (x^2+3x+1)^2`, or equivalently 1-indexed `(x+1)(x+2)(x+3)(x+4) + 1 = (x^2+5x+5)^2` as in `Basic.lean`), P. G. Walsh (1992), Y. Alemu (1995; *SINET* **18**, 1–22), N. Abe (2000; *Proc. Japan Acad. Ser. A* **76**, 16–17, `ℤ²`-solution census for even `k = 2..16`), H. Wada (2003; *Proc. Japan Acad. Ser. A* **79**, 99–100, `ℤ²`-solution census for even `k = 18..28`), and Yu. F. Bilu, M. Kulkarni & B. Sury (2004; shifted consecutive-product curves with `r ∉ ℚ^n`, excluding `r = 1`).
- **Shifted factorials `n! + A = m^2`, character nonresidues, and ABC connections:** J. Oesterlé (1985) & D. W. Masser (1985), M. Overholt (1993), A. Dąbrowski (1996), A. Dąbrowski & M. Ulas (2013), P. Pollack (2017; *Proc. Amer. Math. Soc.* **145**, 2815–2826, `doi:10.1090/proc/13432`, stronger unconditional asymptotic sublinear nonresidue bound `p_min(A) <<_ε |A|^{1/(4√e) + ε}` compared in Section 7 of the companion v3 preprint against Theorem 2.1's explicit elementary linear cutoff `p_min(A) < 8|A|`), and E. Reyssat's ABC triple `(2, 3^10 * 109, 23^5)`.
- **Elementary primorial bound and fast factorial evaluation:** D. Hanson (1972; *Canad. Math. Bull.* **15**, 33–37), V. Strassen (1977), and A. Bostan, P. Gaudry & É. Schost (2007).

---

## 3. File Structure (`38` Sorry-Free `.lean` Files; `39` Total Including `Challenge.lean`)

| File | `Verify.lean` Axiom Queries | Primary Contents |
|---|---:|---|
| `BrocardFactorial.lean` | 0 | Root module re-exporting all 34 library modules |
| `BrocardFactorial/Basic.lean` | 36 | `IsBrownPair`, Brown witnesses, `brocardPoly`, `euler_k4_identity`, **Theorem 1.1** |
| `BrocardFactorial/LaurentTrichotomy.lean` | 50 | `binDigitSum`, Legendre `v_2`, `sqrtOneAddFourX`, `laurentTrunc`, `laurentDenom`, **Theorem 1.2** |
| `BrocardFactorial/RungeAndShifts.lean` | 22 | `laurentIntPoly`, `brocardDelta`, `PolyPosShift`, **Theorem 1.3** (`k = 2, 4, 6, 8, 12`), **Theorem 2.1** |
| `BrocardFactorial/BoxSieveCore.lean` | 24 | Zero-Mathlib bitwise periodic QR-sieve verifier (`buildBadMask`, `rotMask`, `repeatTo`, `checkWindow`, soundness) and pure-`Nat` polynomial arithmetic |
| `BrocardFactorial/Box10.lean` | 1 | Zero-Mathlib finite-box discharge for `k = 10` (`0 ≤ x < 20,276`, 13 primes) |
| `BrocardFactorial/Box14Masks.lean` | 2 | Zero-Mathlib 23-prime non-residue mask table (`masks14`, `masks14_valid`) for `k = 14` |
| `BrocardFactorial/Box14Shard0.lean`–`Box14Shard3.lean` | 4 | Four parallel zero-Mathlib finite-box shards for `k = 14` (`0 ≤ x < 20,606,983`, 20 windows) |
| `BrocardFactorial/Box16.lean` | 1 | Zero-Mathlib finite-box discharge for `k = 16` (`0 ≤ x < 1,014`, 10 primes) |
| `BrocardFactorial/Box20.lean` | 1 | Zero-Mathlib finite-box discharge for `k = 20` (`0 ≤ x < 56,145`, 17 primes) |
| `BrocardFactorial/Box24.lean` | 1 | Zero-Mathlib finite-box discharge for `k = 24` (`0 ≤ x < 464,066`, 19 primes, 4 windows) |
| `BrocardFactorial/LargeBoxes.lean` | 6 | Mathlib bridge + pure-`Nat` Runge certificates + **Theorem 1.3** (`k = 10, 14, 16, 20, 24`) |
| `BrocardFactorial/PrimorialAndLocal.lean` | 34 | `primorial`, `radical`, `WeakABC`, `NoBrownInInterval`, **Theorems 2.2, 2.3 (core), 3.1** |
| `BrocardFactorial/FactorialReplayCore.lean` | 17 | Zero-Mathlib single-pass 19-prime CRT modular factorial replay verifier (`replayBlockOK`, `SegmentOK`, `noDivBlocks`, `powModAux`, soundness) |
| `BrocardFactorial/FactorialReplayShard00.lean`–`FactorialReplayShard15.lean` | 16 | Sixteen parallel zero-Mathlib replay shards covering `8 ≤ n ≤ 161,000` (`5,032` blocks, `160,993` indices) |
| `BrocardFactorial/FactorialReplay.lean` | 2 | Mathlib prime/QNR attestations + **Theorem 2.3** (`no_brown_solutions_8_to_161000`, `theorem_2_3_reyssat_barrier_unconditional`) |
| `BrocardFactorial/SieveComplexity.lean` | 16 | `twoRegimeTotalCost`, `polyFwdDiff`, `sharedCheckpointMulPassCost`, `sharedCheckpointRingPassCost`, **Theorem 3.2** |
| `Challenge.lean` | — | Standalone Palomar specification for all 63 compared theorems (holds 63 intentional `sorry` placeholders) |
| `Solution.lean` | — | Re-exports `BrocardFactorial` matching `Challenge.lean` |
| `BrocardFactorial/Sanity.lean` | — | `84` public theorems (`60` aff/neg definition tests, `20` hypothesis-satisfiability witnesses covering all `48` unconditional binder-bearing theorems, and `4` open-problem receipts `L ↔ ¬ D`) + `1` private helper (built via `lake build BrocardFactorial.Sanity`) |
| `BrocardFactorial/Verify.lean` | — | `#check @...` and `#print axioms ...` for all `233` declarations explicitly listed in `Verify.lean` (run via `lake env lean BrocardFactorial/Verify.lean`) |
| **Explicitly Audited Decls (`Verify.lean`)** | **233** | `63` compared theorems exposed in `comparator.json` |
