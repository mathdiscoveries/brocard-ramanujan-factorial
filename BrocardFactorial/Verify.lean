/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial

/-!
# Pure-Kernel Axiom & Type Verification for `BrocardFactorial`

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Explicitly checks `#check @...` and `#print axioms ...` on `233` proof-library declarations
(covering all `63` compared theorems; `BrocardFactorial.Sanity`'s `84` public sanity theorems are
verified separately by the Lean build and sanity audit)
across `BrocardFactorial.Basic` (36), `BrocardFactorial.LaurentTrichotomy` (50),
`BrocardFactorial.RungeAndShifts` (22), `BrocardFactorial.BoxSieveCore` (24),
`BrocardFactorial.Box10` (1), `BrocardFactorial.Box14Masks` (2),
`BrocardFactorial.Box14Shard0`–`Box14Shard3` (4), `BrocardFactorial.Box16` (1),
`BrocardFactorial.Box20` (1), `BrocardFactorial.Box24` (1),
`BrocardFactorial.LargeBoxes` (6), `BrocardFactorial.PrimorialAndLocal` (34),
`BrocardFactorial.FactorialReplayCore` (17),
`BrocardFactorial.FactorialReplayShard00`–`FactorialReplayShard15` (16),
`BrocardFactorial.FactorialReplay` (2), and
`BrocardFactorial.SieveComplexity` (16).
-/

-- === BrocardFactorial.Basic (36 declarations) ===
#check @BrocardFactorial.IsBrownPair
#print axioms BrocardFactorial.IsBrownPair
#check @BrocardFactorial.instDecidableIsBrownPair
#print axioms BrocardFactorial.instDecidableIsBrownPair
#check @BrocardFactorial.brown_four
#print axioms BrocardFactorial.brown_four
#check @BrocardFactorial.brown_five
#print axioms BrocardFactorial.brown_five
#check @BrocardFactorial.brown_seven
#print axioms BrocardFactorial.brown_seven
#check @BrocardFactorial.brocardProd
#print axioms BrocardFactorial.brocardProd
#check @BrocardFactorial.brocardPoly
#print axioms BrocardFactorial.brocardPoly
#check @BrocardFactorial.brocardProdQ
#print axioms BrocardFactorial.brocardProdQ
#check @BrocardFactorial.brocardPolyQ
#print axioms BrocardFactorial.brocardPolyQ
#check @BrocardFactorial.brocardProdQ_eq_map
#print axioms BrocardFactorial.brocardProdQ_eq_map
#check @BrocardFactorial.brocardPolyQ_eq_map
#print axioms BrocardFactorial.brocardPolyQ_eq_map
#check @BrocardFactorial.brocardProd_eval
#print axioms BrocardFactorial.brocardProd_eval
#check @BrocardFactorial.brocardPoly_eval
#print axioms BrocardFactorial.brocardPoly_eval
#check @BrocardFactorial.brocardProdQ_eval
#print axioms BrocardFactorial.brocardProdQ_eval
#check @BrocardFactorial.brocardPolyQ_eval
#print axioms BrocardFactorial.brocardPolyQ_eval
#check @BrocardFactorial.brocardProd_eval_zero
#print axioms BrocardFactorial.brocardProd_eval_zero
#check @BrocardFactorial.brocardPoly_eval_zero
#print axioms BrocardFactorial.brocardPoly_eval_zero
#check @BrocardFactorial.brocardPoly_eval_trivial
#print axioms BrocardFactorial.brocardPoly_eval_trivial
#check @BrocardFactorial.brocardPoly_eval_symm
#print axioms BrocardFactorial.brocardPoly_eval_symm
#check @BrocardFactorial.monic_prod_X_add_C
#print axioms BrocardFactorial.monic_prod_X_add_C
#check @BrocardFactorial.natDegree_prod_X_add_C
#print axioms BrocardFactorial.natDegree_prod_X_add_C
#check @BrocardFactorial.brocardProd_monic
#print axioms BrocardFactorial.brocardProd_monic
#check @BrocardFactorial.brocardProd_natDegree
#print axioms BrocardFactorial.brocardProd_natDegree
#check @BrocardFactorial.brocardProdQ_monic
#print axioms BrocardFactorial.brocardProdQ_monic
#check @BrocardFactorial.brocardProdQ_natDegree
#print axioms BrocardFactorial.brocardProdQ_natDegree
#check @BrocardFactorial.brocardPoly_monic
#print axioms BrocardFactorial.brocardPoly_monic
#check @BrocardFactorial.brocardPoly_natDegree
#print axioms BrocardFactorial.brocardPoly_natDegree
#check @BrocardFactorial.brocardPolyQ_monic
#print axioms BrocardFactorial.brocardPolyQ_monic
#check @BrocardFactorial.brocardPolyQ_natDegree
#print axioms BrocardFactorial.brocardPolyQ_natDegree
#check @BrocardFactorial.euler_k4_identity
#print axioms BrocardFactorial.euler_k4_identity
#check @BrocardFactorial.euler_k4_identity_Q
#print axioms BrocardFactorial.euler_k4_identity_Q
#check @BrocardFactorial.euler_k4_eval
#print axioms BrocardFactorial.euler_k4_eval
#check @BrocardFactorial.brown_six_at_one
#print axioms BrocardFactorial.brown_six_at_one
#check @BrocardFactorial.brown_six_at_neg_eight
#print axioms BrocardFactorial.brown_six_at_neg_eight
#check @BrocardFactorial.theorem_1_1_isSquare_brocardPolyQ_iff
#print axioms BrocardFactorial.theorem_1_1_isSquare_brocardPolyQ_iff
#check @BrocardFactorial.theorem_1_1_isSquare_brocardPoly_iff
#print axioms BrocardFactorial.theorem_1_1_isSquare_brocardPoly_iff

-- === BrocardFactorial.LaurentTrichotomy (50 declarations) ===
#check @BrocardFactorial.binDigitSum
#print axioms BrocardFactorial.binDigitSum
#check @BrocardFactorial.binDigitSum_le
#print axioms BrocardFactorial.binDigitSum_le
#check @BrocardFactorial.padicValNat_two_factorial
#print axioms BrocardFactorial.padicValNat_two_factorial
#check @BrocardFactorial.add_padicValNat_two_factorial
#print axioms BrocardFactorial.add_padicValNat_two_factorial
#check @BrocardFactorial.padicValNat_two_factorial_mono
#print axioms BrocardFactorial.padicValNat_two_factorial_mono
#check @BrocardFactorial.padicValNat_two_factorial_add_le
#print axioms BrocardFactorial.padicValNat_two_factorial_add_le
#check @BrocardFactorial.IsClearedBy
#print axioms BrocardFactorial.IsClearedBy
#check @BrocardFactorial.PolyClearedBy
#print axioms BrocardFactorial.PolyClearedBy
#check @BrocardFactorial.isClearedBy_iff_den_dvd
#print axioms BrocardFactorial.isClearedBy_iff_den_dvd
#check @BrocardFactorial.rat_den_eq_two_pow_of_odd
#print axioms BrocardFactorial.rat_den_eq_two_pow_of_odd
#check @BrocardFactorial.four_pow_mul_choose_half
#print axioms BrocardFactorial.four_pow_mul_choose_half
#check @BrocardFactorial.sqrtOneAddFourX
#print axioms BrocardFactorial.sqrtOneAddFourX
#check @BrocardFactorial.sqrtOneAddFourX_sq
#print axioms BrocardFactorial.sqrtOneAddFourX_sq
#check @BrocardFactorial.brocardRevPoly
#print axioms BrocardFactorial.brocardRevPoly
#check @BrocardFactorial.brocardRevPolyQ
#print axioms BrocardFactorial.brocardRevPolyQ
#check @BrocardFactorial.brocardRevPolyQ_eq_map
#print axioms BrocardFactorial.brocardRevPolyQ_eq_map
#check @BrocardFactorial.brocardProdQ_coeff_rev
#print axioms BrocardFactorial.brocardProdQ_coeff_rev
#check @BrocardFactorial.brocardRevPoly_constantCoeff
#print axioms BrocardFactorial.brocardRevPoly_constantCoeff
#check @BrocardFactorial.brocardRevPolyQ_constantCoeff
#print axioms BrocardFactorial.brocardRevPolyQ_constantCoeff
#check @BrocardFactorial.powerSeries_sqrt_unique
#print axioms BrocardFactorial.powerSeries_sqrt_unique
#check @BrocardFactorial.truncRev
#print axioms BrocardFactorial.truncRev
#check @BrocardFactorial.truncRev_coeff
#print axioms BrocardFactorial.truncRev_coeff
#check @BrocardFactorial.truncRev_coeff_zero
#print axioms BrocardFactorial.truncRev_coeff_zero
#check @BrocardFactorial.truncRev_natDegree
#print axioms BrocardFactorial.truncRev_natDegree
#check @BrocardFactorial.truncRev_monic
#print axioms BrocardFactorial.truncRev_monic
#check @BrocardFactorial.laurentSeries
#print axioms BrocardFactorial.laurentSeries
#check @BrocardFactorial.laurentSeries_constantCoeff
#print axioms BrocardFactorial.laurentSeries_constantCoeff
#check @BrocardFactorial.laurentSeries_sq
#print axioms BrocardFactorial.laurentSeries_sq
#check @BrocardFactorial.laurentTrunc
#print axioms BrocardFactorial.laurentTrunc
#check @BrocardFactorial.laurentTrunc_monic
#print axioms BrocardFactorial.laurentTrunc_monic
#check @BrocardFactorial.laurentTrunc_natDegree
#print axioms BrocardFactorial.laurentTrunc_natDegree
#check @BrocardFactorial.laurentTrunc_sq_sub_coeff_eq_zero
#print axioms BrocardFactorial.laurentTrunc_sq_sub_coeff_eq_zero
#check @BrocardFactorial.laurentTrunc_sq_sub_natDegree_le
#print axioms BrocardFactorial.laurentTrunc_sq_sub_natDegree_le
#check @BrocardFactorial.laurentTrunc_unique
#print axioms BrocardFactorial.laurentTrunc_unique
#check @BrocardFactorial.laurentDenom
#print axioms BrocardFactorial.laurentDenom
#check @BrocardFactorial.laurentDenomFormula
#print axioms BrocardFactorial.laurentDenomFormula
#check @BrocardFactorial.laurentDenom_pos
#print axioms BrocardFactorial.laurentDenom_pos
#check @BrocardFactorial.polyClearedBy_laurentTrunc_iff
#print axioms BrocardFactorial.polyClearedBy_laurentTrunc_iff
#check @BrocardFactorial.laurentDenom_clears
#print axioms BrocardFactorial.laurentDenom_clears
#check @BrocardFactorial.laurentDenom_le_of_polyClearedBy
#print axioms BrocardFactorial.laurentDenom_le_of_polyClearedBy
#check @BrocardFactorial.laurentDenom_mod_four_eq_zero
#print axioms BrocardFactorial.laurentDenom_mod_four_eq_zero
#check @BrocardFactorial.exists_int_poly_laurentTrunc_four_mul
#print axioms BrocardFactorial.exists_int_poly_laurentTrunc_four_mul
#check @BrocardFactorial.laurentDenom_mod_four_eq_two
#print axioms BrocardFactorial.laurentDenom_mod_four_eq_two
#check @BrocardFactorial.laurentDenom_odd
#print axioms BrocardFactorial.laurentDenom_odd
#check @BrocardFactorial.theorem_1_2_laurent_denom_trichotomy
#print axioms BrocardFactorial.theorem_1_2_laurent_denom_trichotomy
#check @BrocardFactorial.laurentDenom_one
#print axioms BrocardFactorial.laurentDenom_one
#check @BrocardFactorial.laurentDenom_two
#print axioms BrocardFactorial.laurentDenom_two
#check @BrocardFactorial.laurentDenom_three
#print axioms BrocardFactorial.laurentDenom_three
#check @BrocardFactorial.laurentDenom_four
#print axioms BrocardFactorial.laurentDenom_four
#check @BrocardFactorial.laurentDenom_six
#print axioms BrocardFactorial.laurentDenom_six

-- === BrocardFactorial.RungeAndShifts (22 declarations) ===
#check @BrocardFactorial.laurentIntPoly
#print axioms BrocardFactorial.laurentIntPoly
#check @BrocardFactorial.laurentIntPoly_map
#print axioms BrocardFactorial.laurentIntPoly_map
#check @BrocardFactorial.exists_laurentIntPoly
#print axioms BrocardFactorial.exists_laurentIntPoly
#check @BrocardFactorial.brocardDelta
#print axioms BrocardFactorial.brocardDelta
#check @BrocardFactorial.brocardDelta_map
#print axioms BrocardFactorial.brocardDelta_map
#check @BrocardFactorial.theorem_1_3_delta_natDegree_le
#print axioms BrocardFactorial.theorem_1_3_delta_natDegree_le
#check @BrocardFactorial.theorem_1_3_delta_ne_zero
#print axioms BrocardFactorial.theorem_1_3_delta_ne_zero
#check @BrocardFactorial.abs_sq_sub_sq_ge
#print axioms BrocardFactorial.abs_sq_sub_sq_ge
#check @BrocardFactorial.PolyPosShift
#print axioms BrocardFactorial.PolyPosShift
#check @BrocardFactorial.eval_pos_of_polyPosShift
#print axioms BrocardFactorial.eval_pos_of_polyPosShift
#check @BrocardFactorial.theorem_1_3_horner_taylor_runge_exclusion
#print axioms BrocardFactorial.theorem_1_3_horner_taylor_runge_exclusion
#check @BrocardFactorial.theorem_1_3_horner_taylor_runge_exclusion_both
#print axioms BrocardFactorial.theorem_1_3_horner_taylor_runge_exclusion_both
#check @BrocardFactorial.brocardEvalNat
#print axioms BrocardFactorial.brocardEvalNat
#check @BrocardFactorial.brocardPoly_eval_natCast
#print axioms BrocardFactorial.brocardPoly_eval_natCast
#check @BrocardFactorial.checkNonSqTable
#print axioms BrocardFactorial.checkNonSqTable
#check @BrocardFactorial.theorem_1_3_solutions_k2
#print axioms BrocardFactorial.theorem_1_3_solutions_k2
#check @BrocardFactorial.theorem_1_3_solutions_k4
#print axioms BrocardFactorial.theorem_1_3_solutions_k4
#check @BrocardFactorial.theorem_1_3_solutions_k6
#print axioms BrocardFactorial.theorem_1_3_solutions_k6
#check @BrocardFactorial.theorem_1_3_solutions_k8
#print axioms BrocardFactorial.theorem_1_3_solutions_k8
#check @BrocardFactorial.theorem_1_3_solutions_k12
#print axioms BrocardFactorial.theorem_1_3_solutions_k12
#check @BrocardFactorial.theorem_2_1_exists_odd_prime_nonresidue
#print axioms BrocardFactorial.theorem_2_1_exists_odd_prime_nonresidue
#check @BrocardFactorial.theorem_2_1_no_factorial_shift_solution
#print axioms BrocardFactorial.theorem_2_1_no_factorial_shift_solution

-- === BrocardFactorial.BoxSieveCore (24 declarations) ===
#check @BrocardFactorial.risingNat
#print axioms BrocardFactorial.risingNat
#check @BrocardFactorial.brocardNat
#print axioms BrocardFactorial.brocardNat
#check @BrocardFactorial.risingMod
#print axioms BrocardFactorial.risingMod
#check @BrocardFactorial.brocardMod
#print axioms BrocardFactorial.brocardMod
#check @BrocardFactorial.buildQrMaskAux
#print axioms BrocardFactorial.buildQrMaskAux
#check @BrocardFactorial.buildQrMask
#print axioms BrocardFactorial.buildQrMask
#check @BrocardFactorial.buildBadMaskAux
#print axioms BrocardFactorial.buildBadMaskAux
#check @BrocardFactorial.buildBadMask
#print axioms BrocardFactorial.buildBadMask
#check @BrocardFactorial.buildBadMask_sound
#print axioms BrocardFactorial.buildBadMask_sound
#check @BrocardFactorial.rotMask
#print axioms BrocardFactorial.rotMask
#check @BrocardFactorial.repeatTo
#print axioms BrocardFactorial.repeatTo
#check @BrocardFactorial.sieveWindowAux
#print axioms BrocardFactorial.sieveWindowAux
#check @BrocardFactorial.checkWindow
#print axioms BrocardFactorial.checkWindow
#check @BrocardFactorial.checkWindow_sound
#print axioms BrocardFactorial.checkWindow_sound
#check @BrocardFactorial.validMasks_nil
#print axioms BrocardFactorial.validMasks_nil
#check @BrocardFactorial.validMasks_cons
#print axioms BrocardFactorial.validMasks_cons
#check @BrocardFactorial.natPolyAdd
#print axioms BrocardFactorial.natPolyAdd
#check @BrocardFactorial.natPolyScale
#print axioms BrocardFactorial.natPolyScale
#check @BrocardFactorial.natPolyMul
#print axioms BrocardFactorial.natPolyMul
#check @BrocardFactorial.natBrocardProd
#print axioms BrocardFactorial.natBrocardProd
#check @BrocardFactorial.natBrocardPoly
#print axioms BrocardFactorial.natBrocardPoly
#check @BrocardFactorial.natPolyShift
#print axioms BrocardFactorial.natPolyShift
#check @BrocardFactorial.natListAllZero
#print axioms BrocardFactorial.natListAllZero
#check @BrocardFactorial.natPolyEq
#print axioms BrocardFactorial.natPolyEq

-- === BrocardFactorial.Box10..Box24 & Box14Shards (10 declarations) ===
#check @BrocardFactorial.box10_no_sq
#print axioms BrocardFactorial.box10_no_sq
#check @BrocardFactorial.masks14
#print axioms BrocardFactorial.masks14
#check @BrocardFactorial.masks14_valid
#print axioms BrocardFactorial.masks14_valid
#check @BrocardFactorial.box14_shard0
#print axioms BrocardFactorial.box14_shard0
#check @BrocardFactorial.box14_shard1
#print axioms BrocardFactorial.box14_shard1
#check @BrocardFactorial.box14_shard2
#print axioms BrocardFactorial.box14_shard2
#check @BrocardFactorial.box14_shard3
#print axioms BrocardFactorial.box14_shard3
#check @BrocardFactorial.box16_no_sq
#print axioms BrocardFactorial.box16_no_sq
#check @BrocardFactorial.box20_no_sq
#print axioms BrocardFactorial.box20_no_sq
#check @BrocardFactorial.box24_no_sq
#print axioms BrocardFactorial.box24_no_sq

-- === BrocardFactorial.LargeBoxes (6 declarations) ===
#check @BrocardFactorial.box14_no_sq
#print axioms BrocardFactorial.box14_no_sq
#check @BrocardFactorial.theorem_1_3_solutions_k10
#print axioms BrocardFactorial.theorem_1_3_solutions_k10
#check @BrocardFactorial.theorem_1_3_solutions_k14
#print axioms BrocardFactorial.theorem_1_3_solutions_k14
#check @BrocardFactorial.theorem_1_3_solutions_k16
#print axioms BrocardFactorial.theorem_1_3_solutions_k16
#check @BrocardFactorial.theorem_1_3_solutions_k20
#print axioms BrocardFactorial.theorem_1_3_solutions_k20
#check @BrocardFactorial.theorem_1_3_solutions_k24
#print axioms BrocardFactorial.theorem_1_3_solutions_k24

-- === BrocardFactorial.PrimorialAndLocal (34 declarations) ===
#check @BrocardFactorial.theorem_2_2_two_adic_absorption
#print axioms BrocardFactorial.theorem_2_2_two_adic_absorption
#check @BrocardFactorial.theorem_2_2_two_adic_absorption_finset
#print axioms BrocardFactorial.theorem_2_2_two_adic_absorption_finset
#check @BrocardFactorial.primorial
#print axioms BrocardFactorial.primorial
#check @BrocardFactorial.radical
#print axioms BrocardFactorial.radical
#check @BrocardFactorial.primorial_pos
#print axioms BrocardFactorial.primorial_pos
#check @BrocardFactorial.radical_pos
#print axioms BrocardFactorial.radical_pos
#check @BrocardFactorial.radical_le_self
#print axioms BrocardFactorial.radical_le_self
#check @BrocardFactorial.radical_mul_le
#print axioms BrocardFactorial.radical_mul_le
#check @BrocardFactorial.radical_pow_eq
#print axioms BrocardFactorial.radical_pow_eq
#check @BrocardFactorial.radical_le_primorial_of_primeFactors_le
#print axioms BrocardFactorial.radical_le_primorial_of_primeFactors_le
#check @BrocardFactorial.theorem_2_2_primorial_lt_three_pow
#print axioms BrocardFactorial.theorem_2_2_primorial_lt_three_pow
#check @BrocardFactorial.WeakABC
#print axioms BrocardFactorial.WeakABC
#check @BrocardFactorial.WeakABCConjectureFails
#print axioms BrocardFactorial.WeakABCConjectureFails
#check @BrocardFactorial.weakABCCutoff
#print axioms BrocardFactorial.weakABCCutoff
#check @BrocardFactorial.half_succ_pow_le_factorial_sq
#print axioms BrocardFactorial.half_succ_pow_le_factorial_sq
#check @BrocardFactorial.theorem_2_2_effective_weak_abc_cutoff
#print axioms BrocardFactorial.theorem_2_2_effective_weak_abc_cutoff
#check @BrocardFactorial.theorem_2_3_reyssat_below_five_thirds
#print axioms BrocardFactorial.theorem_2_3_reyssat_below_five_thirds
#check @BrocardFactorial.theorem_2_3_reyssat_radical_eq
#print axioms BrocardFactorial.theorem_2_3_reyssat_radical_eq
#check @BrocardFactorial.theorem_2_3_reyssat_radical_below_five_thirds
#print axioms BrocardFactorial.theorem_2_3_reyssat_radical_below_five_thirds
#check @BrocardFactorial.factorial_gt_59049_pow_base
#print axioms BrocardFactorial.factorial_gt_59049_pow_base
#check @BrocardFactorial.factorial_lt_59049_pow_pred
#print axioms BrocardFactorial.factorial_lt_59049_pow_pred
#check @BrocardFactorial.factorial_gt_three_pow_ten_mul
#print axioms BrocardFactorial.factorial_gt_three_pow_ten_mul
#check @BrocardFactorial.factorial_gt_three_pow_ten_mul_iff
#print axioms BrocardFactorial.factorial_gt_three_pow_ten_mul_iff
#check @BrocardFactorial.BrocardNoSolutionGe160505
#print axioms BrocardFactorial.BrocardNoSolutionGe160505
#check @BrocardFactorial.theorem_2_3_reyssat_barrier_of_ge
#print axioms BrocardFactorial.theorem_2_3_reyssat_barrier_of_ge
#check @BrocardFactorial.NoBrownInInterval
#print axioms BrocardFactorial.NoBrownInInterval
#check @BrocardFactorial.BrocardConjectureGivenSieve
#print axioms BrocardFactorial.BrocardConjectureGivenSieve
#check @BrocardFactorial.NoBrownInRange
#print axioms BrocardFactorial.NoBrownInRange
#check @BrocardFactorial.theorem_2_3_of_noBrownInInterval
#print axioms BrocardFactorial.theorem_2_3_of_noBrownInInterval
#check @BrocardFactorial.theorem_2_3_of_noBrownInRange
#print axioms BrocardFactorial.theorem_2_3_of_noBrownInRange
#check @BrocardFactorial.hensel_sq_mod_two_pow
#print axioms BrocardFactorial.hensel_sq_mod_two_pow
#check @BrocardFactorial.hensel_sq_mod_odd_prime_pow
#print axioms BrocardFactorial.hensel_sq_mod_odd_prime_pow
#check @BrocardFactorial.theorem_3_1_padic_and_real_solubility
#print axioms BrocardFactorial.theorem_3_1_padic_and_real_solubility
#check @BrocardFactorial.theorem_3_1_universal_local_solubility
#print axioms BrocardFactorial.theorem_3_1_universal_local_solubility

-- === BrocardFactorial.FactorialReplayCore (17 declarations) ===
#check @BrocardFactorial.replayModulus
#print axioms BrocardFactorial.replayModulus
#check @BrocardFactorial.pickNat
#print axioms BrocardFactorial.pickNat
#check @BrocardFactorial.pickPair
#print axioms BrocardFactorial.pickPair
#check @BrocardFactorial.replayPrimeData
#print axioms BrocardFactorial.replayPrimeData
#check @BrocardFactorial.factNat
#print axioms BrocardFactorial.factNat
#check @BrocardFactorial.replayStepCheck
#print axioms BrocardFactorial.replayStepCheck
#check @BrocardFactorial.replayBlockOK
#print axioms BrocardFactorial.replayBlockOK
#check @BrocardFactorial.HasQnrWitness
#print axioms BrocardFactorial.HasQnrWitness
#check @BrocardFactorial.SegmentOK
#print axioms BrocardFactorial.SegmentOK
#check @BrocardFactorial.SegmentOK.trans
#print axioms BrocardFactorial.SegmentOK.trans
#check @BrocardFactorial.replayBlockOK_sound
#print axioms BrocardFactorial.replayBlockOK_sound
#check @BrocardFactorial.replayBlockOK_seg
#print axioms BrocardFactorial.replayBlockOK_seg
#check @BrocardFactorial.noDivRange
#print axioms BrocardFactorial.noDivRange
#check @BrocardFactorial.noDivBlocks
#print axioms BrocardFactorial.noDivBlocks
#check @BrocardFactorial.powModAux
#print axioms BrocardFactorial.powModAux
#check @BrocardFactorial.noDivRange_sound
#print axioms BrocardFactorial.noDivRange_sound
#check @BrocardFactorial.noDivBlocks_sound
#print axioms BrocardFactorial.noDivBlocks_sound

-- === BrocardFactorial.FactorialReplayShard00..15 (16 declarations) ===
#check @BrocardFactorial.factorialReplay_shard00
#print axioms BrocardFactorial.factorialReplay_shard00
#check @BrocardFactorial.factorialReplay_shard01
#print axioms BrocardFactorial.factorialReplay_shard01
#check @BrocardFactorial.factorialReplay_shard02
#print axioms BrocardFactorial.factorialReplay_shard02
#check @BrocardFactorial.factorialReplay_shard03
#print axioms BrocardFactorial.factorialReplay_shard03
#check @BrocardFactorial.factorialReplay_shard04
#print axioms BrocardFactorial.factorialReplay_shard04
#check @BrocardFactorial.factorialReplay_shard05
#print axioms BrocardFactorial.factorialReplay_shard05
#check @BrocardFactorial.factorialReplay_shard06
#print axioms BrocardFactorial.factorialReplay_shard06
#check @BrocardFactorial.factorialReplay_shard07
#print axioms BrocardFactorial.factorialReplay_shard07
#check @BrocardFactorial.factorialReplay_shard08
#print axioms BrocardFactorial.factorialReplay_shard08
#check @BrocardFactorial.factorialReplay_shard09
#print axioms BrocardFactorial.factorialReplay_shard09
#check @BrocardFactorial.factorialReplay_shard10
#print axioms BrocardFactorial.factorialReplay_shard10
#check @BrocardFactorial.factorialReplay_shard11
#print axioms BrocardFactorial.factorialReplay_shard11
#check @BrocardFactorial.factorialReplay_shard12
#print axioms BrocardFactorial.factorialReplay_shard12
#check @BrocardFactorial.factorialReplay_shard13
#print axioms BrocardFactorial.factorialReplay_shard13
#check @BrocardFactorial.factorialReplay_shard14
#print axioms BrocardFactorial.factorialReplay_shard14
#check @BrocardFactorial.factorialReplay_shard15
#print axioms BrocardFactorial.factorialReplay_shard15

-- === BrocardFactorial.FactorialReplay (2 declarations) ===
#check @BrocardFactorial.no_brown_solutions_8_to_161000
#print axioms BrocardFactorial.no_brown_solutions_8_to_161000
#check @BrocardFactorial.theorem_2_3_reyssat_barrier_unconditional
#print axioms BrocardFactorial.theorem_2_3_reyssat_barrier_unconditional

-- === BrocardFactorial.SieveComplexity (16 declarations) ===
#check @BrocardFactorial.theorem_3_2_sieve_prime_gt
#print axioms BrocardFactorial.theorem_3_2_sieve_prime_gt
#check @BrocardFactorial.twoRegimePassCost
#print axioms BrocardFactorial.twoRegimePassCost
#check @BrocardFactorial.twoRegimeTotalCost
#print axioms BrocardFactorial.twoRegimeTotalCost
#check @BrocardFactorial.theorem_3_2_two_regime_lower_bound
#print axioms BrocardFactorial.theorem_3_2_two_regime_lower_bound
#check @BrocardFactorial.theorem_3_2_two_regime_tail_upper_bound
#print axioms BrocardFactorial.theorem_3_2_two_regime_tail_upper_bound
#check @BrocardFactorial.theorem_3_2_block_checkpoint_factorization
#print axioms BrocardFactorial.theorem_3_2_block_checkpoint_factorization
#check @BrocardFactorial.theorem_3_2_checkpoint_step
#print axioms BrocardFactorial.theorem_3_2_checkpoint_step
#check @BrocardFactorial.polyFwdDiffStep
#print axioms BrocardFactorial.polyFwdDiffStep
#check @BrocardFactorial.polyFwdDiff
#print axioms BrocardFactorial.polyFwdDiff
#check @BrocardFactorial.theorem_3_2_forward_diff_const
#print axioms BrocardFactorial.theorem_3_2_forward_diff_const
#check @BrocardFactorial.sharedCheckpointMulPassCost
#print axioms BrocardFactorial.sharedCheckpointMulPassCost
#check @BrocardFactorial.mulStride
#print axioms BrocardFactorial.mulStride
#check @BrocardFactorial.theorem_3_2_shared_checkpoint_mul_ops
#print axioms BrocardFactorial.theorem_3_2_shared_checkpoint_mul_ops
#check @BrocardFactorial.sharedCheckpointRingPassCost
#print axioms BrocardFactorial.sharedCheckpointRingPassCost
#check @BrocardFactorial.ringStride
#print axioms BrocardFactorial.ringStride
#check @BrocardFactorial.theorem_3_2_shared_checkpoint_ring_ops
#print axioms BrocardFactorial.theorem_3_2_shared_checkpoint_ring_ops
