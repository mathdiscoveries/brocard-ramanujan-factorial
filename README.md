# Brocard-Ramanujan Rising-Factorial Theory: 2-Adic Laurent Trichotomy, Linear Non-Square Cutoff, ABC Barrier, Local Solubility, and Sieve Regimes

Lean 4 + Mathlib formalization packaged for future submission to the Palomar Registry (`63` compared theorems across `Challenge.lean` / `Solution.lean` / `comparator.json`, `233` public library declarations listed in `BrocardFactorial/Verify.lean`, `84` public theorems in `BrocardFactorial/Sanity.lean`, `39` `.lean` files, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, zero external compute barriers; Palomar submission is pending).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/brocard-ramanujan-factorial
- **Repository:** https://github.com/mathdiscoveries/brocard-ramanujan-factorial
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **S. Ramanujan**, *"Collected Papers of Srinivasa Ramanujan"* (`https://zbmath.org/?q=an:1110.11001`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Independent posing of n! + 1 = m^2 (1913) and known pairs n = 4, 5, 7 (Sec. 1, Sec. 6).
- **R. K. Guy**, *"Unsolved Problems in Number Theory"* (`https://doi.org/10.1007/978-0-387-26677-0`) — Background reference documenting the historical posing of the Brocard (1876) and Ramanujan (1913) problem n! + 1 = m^2 (distinct from the companion paper).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Palomar submission is pending; independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline upon submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
