# External Compute Barriers and Formalization Scope (`brocard-ramanujan-factorial`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Summary

All **8 of 8 analytical result groups** (Theorems 1.1, 1.2, 1.3, 2.1, 2.2, 2.3, 3.1, and 3.2) and all **63 of 63 compared Comparator theorems (100%)** of `brocard-ramanujan-factorial` — covering all **15 of 15 main results** and **35 of 35 tracked paper claims** of the companion v3 preprint — are proved completely in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`). `Challenge.lean` intentionally holds `63` `sorry` specification placeholders configured for Comparator verification against `Solution.lean` per `comparator.json` upon Palomar submission (pending); `Solution.lean` and the supporting `BrocardFactorial` proof library (`233` explicit axiom-checked declarations in `BrocardFactorial/Verify.lean` covering all `63` compared theorems, plus `84` public sanity theorems in `BrocardFactorial/Sanity.lean`, across `38` sorry-free `.lean` files; `39` `.lean` files total including `Challenge.lean`) use zero `sorry`, zero `native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, as recorded in the local pure-kernel receipt `BrocardFactorial/receipt.json` and `BrocardFactorial/axioms.out`:

- **Complete in pure-kernel Lean 4 with zero external compute certificates (`8 of 8` result groups, `63 of 63` compared theorems, `100%`):** Theorems 1.1, 1.2, **1.3 (all 10 even curves `k ∈ {2, 4, 6, 8, 10, 12, 14, 16, 20, 24}`)**, 2.1, 2.2 (with Part (3) conditional on an admissible `WeakABC` tuple), **2.3 (including pure-kernel exclusion `NoBrownInInterval 7 161000` across all `160,993` indices `8 ≤ n ≤ 161,000` and the unconditional Reyssat-quality ABC barrier for all `n > 7`)**, 3.1, and 3.2.
- **Split (`0 of 8`):** None.
- **Written-only (`0 of 8`):** None.
- **Open external compute barriers (`0`):** None. Both former barriers (`B1` and `B2`) are closed in pure-kernel Lean 4.

| Report Theorem / Group | Status | Compared Declarations (`BrocardFactorial.*`) | External Compute Boundary (if any) |
|---|---|---|---|
| **Concrete Witnesses (`5`)** | Complete in Lean 4 | `brown_four`, `brown_five`, `brown_seven`, `brown_six_at_one`, `brown_six_at_neg_eight` | None |
| **Theorem 1.1** (Polynomial square uniqueness `F_k(x) ∈ ℚ[x]^2 ↔ k = 4`) | Complete in Lean 4 | `euler_k4_identity`, `theorem_1_1_isSquare_brocardPolyQ_iff`, `theorem_1_1_isSquare_brocardPoly_iff` | None |
| **Theorem 1.2** (All-even-`k`, `k = 2r`, mod-8 2-adic Laurent denominator trichotomy) | Complete in Lean 4 | `laurentTrunc_{monic,natDegree,sq_sub_natDegree_le,unique}`, `laurentDenom_{pos,le_of_polyClearedBy,mod_four_eq_zero,mod_four_eq_two,odd}`, `polyClearedBy_laurentTrunc_iff`, `exists_int_poly_laurentTrunc_four_mul`, `theorem_1_2_laurent_denom_trichotomy` | None |
| **Theorem 1.3** (General Runge exclusion & complete `ℤ²` census on all 10 even curves) | Complete in Lean 4 | `laurentIntPoly_map`, `theorem_1_3_delta_{natDegree_le,ne_zero}`, `abs_sq_sub_sq_ge`, `theorem_1_3_horner_taylor_runge_exclusion[_both]`, `theorem_1_3_solutions_k{2,4,6,8,10,12,14,16,20,24}` | None (all five large boxes `k ∈ {10, 14, 16, 20, 24}` totaling `21,148,484` inputs are discharged in pure-kernel Lean 4 via `BoxSieveCore` + `LargeBoxes`) |
| **Theorem 2.1** (Unconditional Euclid–Jacobi cutoff `p_min(A) < 8|A|`) | Complete in Lean 4 | `theorem_2_1_exists_odd_prime_nonresidue`, `theorem_2_1_no_factorial_shift_solution` | None (auxiliary census table on `A ∈ [-200, 200]` is a reported external computation in the companion materials, absent from this standalone package) |
| **Theorem 2.2** (2-adic absorption, `primorial(n) < 3^n` for `n ≥ 1`, & effective cutoff conditional on an admissible `WeakABC` tuple) | Complete in Lean 4 (Part (3) conditional on admissible `WeakABC`) | `theorem_2_2_two_adic_absorption[_finset]`, `theorem_2_2_primorial_lt_three_pow`, `theorem_2_2_effective_weak_abc_cutoff` | None (`WeakABC` passed explicitly; open-problem receipt `L ↔ ¬ WeakABCConjectureFails`) |
| **Theorem 2.3** (Stirling crossover minimality `n_min = 160,505`, pure-kernel exclusion `8 ≤ n ≤ 161,000`, & unconditional Reyssat-quality ABC barrier for all `n > 7`) | Complete in Lean 4 | `theorem_2_3_reyssat_{below_five_thirds,radical_eq,radical_below_five_thirds}`, `factorial_gt_59049_pow_base`, `factorial_lt_59049_pow_pred`, `factorial_gt_three_pow_ten_mul[_iff]`, `theorem_2_3_reyssat_barrier_of_ge`, `theorem_2_3_of_noBrownInInterval`, `no_brown_solutions_8_to_161000`, `theorem_2_3_reyssat_barrier_unconditional` | None (all `160,993` indices `8 ≤ n ≤ 161,000` are discharged in pure-kernel Lean 4 via `FactorialReplayCore`, `FactorialReplayShard00`–`FactorialReplayShard15`, and `FactorialReplay`) |
| **Theorem 3.1** (Universal local solubility for `n ≥ 4` at `ℝ`, at `ℚ_p`, `ℤ_p`, and `p^e` for every prime `p ≤ n`, at `2^e`, and mod every positive modulus `M` supported on primes `≤ n`) | Complete in Lean 4 | `theorem_3_1_padic_and_real_solubility`, `theorem_3_1_universal_local_solubility` | None |
| **Theorem 3.2** (Zero small-prime filtering and defined sieve cost-model bounds: two-regime `Ω(N log N)` lower bound vs. shared-block `O(N)` / `O(N log log N)` upper bounds under stated survivor and pass-count hypotheses) | Complete in Lean 4 | `theorem_3_2_sieve_prime_gt`, `theorem_3_2_two_regime_{lower_bound,tail_upper_bound}`, `theorem_3_2_block_checkpoint_factorization`, `theorem_3_2_checkpoint_step`, `theorem_3_2_forward_diff_const`, `theorem_3_2_shared_checkpoint_{mul,ring}_ops` | None |

## Closed Barrier Ledger (`2` Closed, `0` Open)

### 1. Former Barrier B1 — Theorem 1.3 Large Runge Boxes (`k ∈ {10, 14, 16, 20, 24}`, Closed in Pure-Kernel Lean 4)

All five large Runge boxes previously assigned to external Barrier B1 (`k ∈ {10, 14, 16, 20, 24}`, totaling `21,148,484` candidate integer inputs) are unconditionally proved in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) using the zero-Mathlib bitwise periodic quadratic-non-residue sieve engine `BrocardFactorial.BoxSieveCore` combined with pure-`Nat` Horner–Taylor shift certificates in `BrocardFactorial.LargeBoxes` (agreeing on all ten curves `k ∈ {2, 4, 6, 8, 10, 12, 14, 16, 20, 24}` with the corresponding cases of N. Abe 2000 and H. Wada 2003; other even cases in Abe/Wada such as `k ∈ {18, 22, 26, 28}` are outside this ten-curve set):

| Curve `k` | `D(k)` | Certified `X_0(k)` | Max `F_k` Bits | Pure-Kernel Certificate | Compared Theorem |
|---:|---:|---:|---:|---|---|
| `16` | `1` | `1,014` | `160` | `Box16.lean` (`10` primes, `1` window of `1,014` bits, `0` survivors) | `theorem_1_3_solutions_k16` |
| `10` | `256` | `20,276` | `144` | `Box10.lean` (`13` primes, `1` window of `20,276` bits, `0` survivors) | `theorem_1_3_solutions_k10` |
| `20` | `8` | `56,145` | `316` | `Box20.lean` (`17` primes, `1` window of `56,145` bits, `0` survivors) | `theorem_1_3_solutions_k20` |
| `24` | `1` | `464,066` | `452` | `Box24.lean` (`19` primes, `4` windows up to `116,017` bits, `0` survivors) | `theorem_1_3_solutions_k24` |
| `14` | `2,048` | `20,606,983` | `341` | `Box14Masks.lean` + `Box14Shard0`–`Box14Shard3.lean` (`23` primes, `20` windows up to `1,048,576` bits across `4` parallel shards, `0` survivors) | `theorem_1_3_solutions_k14` |

### 2. Former Barrier B2 — Theorem 2.3 Finite 19-Prime QR Sieve (`NoBrownInInterval 7 161000`, Closed in Pure-Kernel Lean 4)

All `160,993` indices `8 ≤ n ≤ 161,000` previously assigned to external Barrier B2 are now unconditionally proved in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only, zero custom `maxHeartbeats`/`maxRecDepth` overrides):

- **Single-pass CRT modulus replay (`BrocardFactorial.FactorialReplayCore`):** Tracks `f_n = n! mod M` in a single sequential pass modulo the 329-bit product `M = ∏_{i=0}^{18} p_i` of the 19 primes `161,009 ≤ p_i ≤ 161,233`, replacing 19 separate passes (`3,059,000` updates) with `160,993` steps. At each index `n`, a packed 23-bit witness `(i, t)` verifies `v = (f_n + 1) mod p_i ≠ 0` and `t^2 ≡ d_i · v (mod p_i)` for a fixed quadratic non-residue `d_i` mod `p_i`.
- **16 parallel zero-Mathlib shards (`BrocardFactorial.FactorialReplayShard00`–`FactorialReplayShard15`):** Partition the `5,032` verified blocks (size up to `32` steps each) across 16 parallel `Init`-only modules composed via balanced binary trees of `SegmentOK.trans`.
- **Kernel-checked prime/QNR attestation and unconditional Theorem 2.3 (`BrocardFactorial.FactorialReplay`):** Proves `Nat.Prime p_i`, `p_i ∣ M`, and `¬ IsSquare ((d_i : ℕ) : ZMod p_i)` purely inside Lean 4 via bounded-depth trial division (`noDivBlocks`, depth `16 + 25`) and binary modular exponentiation (`powModAux`, depth `18`) + Fermat's Little Theorem in `ZMod p_i`, yielding `no_brown_solutions_8_to_161000 : NoBrownInInterval 7 161000` and `theorem_2_3_reyssat_barrier_unconditional`.

## Remaining External Compute-Scale Boundaries (`0`)

None. No custom `axiom` and no external computational certificate remain anywhere in the formalization (`63 of 63` compared theorems covering all `15 of 15` main results and `35 of 35` tracked paper claims of the companion v3 preprint = `100%` pure-kernel Lean 4).

## Open-Problem Scope Note

Brocard's problem (`n! + 1 = m^2` for `n > 7`) and the effective weak-ABC conjecture (`WeakABC`) remain open. Accordingly, the four compared theorems that assume a hypothetical solution or effective weak-ABC hypothesis (`theorem_2_2_effective_weak_abc_cutoff`, `theorem_2_3_reyssat_barrier_of_ge`, `theorem_2_3_of_noBrownInInterval`, and `theorem_2_3_reyssat_barrier_unconditional`) carry exact kernel-checked conditional non-vacuity receipts (`L ↔ ¬ D`) in `BrocardFactorial/Sanity.lean` linked to the registered open problems `WeakABCConjectureFails`, `BrocardNoSolutionGe160505`, and `BrocardConjectureGivenSieve`.
