# Brocard-Ramanujan Rising-Factorial Theory: 2-Adic Laurent Trichotomy, Linear Non-Square Cutoff, ABC Barrier, Local Solubility, and Sieve Regimes

Lean 4 + Mathlib formalization packaged for future submission to the Palomar Registry. `Challenge.lean` is the specification containing `63` intentional `sorry` placeholders configured for Comparator verification against `Solution.lean` per `comparator.json` upon Palomar submission (pending); `Solution.lean` and the supporting `BrocardFactorial` proof library (`233` explicit axiom-checked declarations in `BrocardFactorial/Verify.lean` covering all `63` compared theorems, plus `84` public sanity theorems in `BrocardFactorial/Sanity.lean`, across `38` sorry-free `.lean` files; `39` `.lean` files total including `Challenge.lean`) prove all `63` compared theorems with zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, and zero external compute barriers (local pure-kernel verification is recorded in `BrocardFactorial/receipt.json` and `BrocardFactorial/axioms.out`).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/brocard-ramanujan-factorial
- **Repository:** https://github.com/mathdiscoveries/brocard-ramanujan-factorial
- **License:** Apache-2.0

## Build and Check

```bash
# Build default targets (BrocardFactorial, Challenge, Solution):
lake build

# Build the sanity-test module (84 public theorems, not in defaultTargets):
lake build BrocardFactorial.Sanity

# Replay the 233 explicit #check and #print axioms queries (not in defaultTargets):
lake env lean BrocardFactorial/Verify.lean
```

## Prior Work and Antecedents

- **Henri Brocard**, *"Question 166"* (Nouvelle Correspondance Mathématique 2 (1876), p. 287; re-posed as Question 1532, Nouvelles Annales de Mathématiques (3) 4 (1885), p. 391) — Historical posing of $n! + 1 = m^2$.
- **S. Ramanujan**, *"Question 469"* (`https://zbmath.org/?q=an:1110.11001`, Journal of the Indian Mathematical Society 5 (1913), p. 59; reprinted in *Collected Papers of Srinivasa Ramanujan*, AMS Chelsea Publishing, 2000) — Independent posing of $n! + 1 = m^2$ (1913) and known pairs $n = 4, 5, 7$.
- **R. K. Guy**, *"Unsolved Problems in Number Theory"* (`https://doi.org/10.1007/978-0-387-26677-0`) — Background reference documenting the historical posing of the Brocard (1876) and Ramanujan (1913) problem $n! + 1 = m^2$.
- **D. Hanson**, *"On the product of the primes"* (`https://doi.org/10.4153/CMB-1972-007-7`) — Sylvester-sequence multinomial method underlying $n\# < 3^n$, reconstructed and proved in Lean 4 as `theorem_2_2_primorial_lt_three_pow`.
- **N. Abe**, *"On the Diophantine equation $x(x+1)\cdots(x+n)+1 = y^2$"* (`https://doi.org/10.3792/pjaa.76.16`) — Prior Runge classification of $F_k(x) = y^2$ for even $2 \le k \le 16$ (odd $1 \le n \le 15$), overlapping the eight compared cases $k \in \{2, 4, 6, 8, 10, 12, 14, 16\}$ (`theorem_1_3_solutions_k2` through `theorem_1_3_solutions_k16`), independently re-proved here in pure-kernel Lean 4 (Euler's identity for $k=4$, an empty nonnegative Runge box for $k=2$, Horner–Taylor Runge exclusion with explicit per-$k$ integer polynomial certificates and consecutive-square tables for $k \in \{6, 8, 12\}$, and explicit polynomial certificates plus bitwise quadratic-non-residue sieving for $k \in \{10, 14, 16\}$).
- **H. Wada**, *"On the Diophantine equation $x(x+1)\cdots(x+n)+1 = y^2$ ($17 \le n = \mathrm{odd} \le 27$)"* (`https://doi.org/10.3792/pjaa.79.99`) — Prior Runge classification for even $18 \le k \le 28$ (odd $17 \le n \le 27$) and qualitative power-of-2 denominator observation, overlapping the two compared cases $k \in \{20, 24\}$ (`theorem_1_3_solutions_k20`, `theorem_1_3_solutions_k24`), independently re-proved here in pure-kernel Lean 4 via Horner–Taylor Runge exclusion with explicit per-$k$ integer polynomial certificates and bitwise quadratic-non-residue sieving.
- **P. Pollack**, *"Bounds for the first several prime character nonresidues"* (`https://doi.org/10.1090/proc/13432`, *Proc. Amer. Math. Soc.* 145 (2017), no. 7, 2815–2826; `arXiv:1508.05035`) — Stronger unconditional asymptotic sublinear bound $p_{\min}(A) \ll_\varepsilon |A|^{1/(4\sqrt{e}) + \varepsilon}$ applied to the Kronecker character of discriminant $4A$ (compared in Section 7 of the companion v3 preprint against Theorem 2.1's explicit, constant-free elementary linear cutoff $p_{\min}(A) < 8|A|$).
- **M. Overholt** (`https://doi.org/10.1112/blms/25.2.104`), **A. Dąbrowski** (1996), **B. C. Berndt & W. F. Galway** (`https://doi.org/10.1023/A:1009873805276`), **P. G. Walsh** (`https://doi.org/10.4064/aa-62-2-157-172`), **Y. F. Bilu, M. Kulkarni & B. Sury** (`https://doi.org/10.4064/aa113-4-1`), **V. Strassen** (`https://zbmath.org/?q=an:0361.68070`), **A. Bostan, P. Gaudry & É. Schost** (`https://doi.org/10.1137/S0097539704443793`), **A. Dąbrowski & M. Ulas** (`https://doi.org/10.1016/j.jnt.2012.09.005`), **P. Erdős & R. Obláth** (1937, *Acta Litt. Sci. Szeged* 8, 241–255; Zbl 0017.00404), **R. M. Pollack & H. N. Shapiro** (`https://doi.org/10.1002/cpa.3160260303`), **P. Erdős & J. L. Selfridge** (`https://doi.org/10.1215/ijm/1256050816`), **F. Luca** (2002, *Glas. Mat. Ser. III* 37, 269–273; Zbl 1085.11023), and **A. Epstein & J. Glickman** (2020, non-refereed GitHub repository) — Background literature recorded in `formalization.yaml`.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Palomar submission is pending; mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline upon submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
