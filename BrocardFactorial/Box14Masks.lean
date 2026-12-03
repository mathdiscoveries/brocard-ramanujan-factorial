/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.BoxSieveCore

/-!
# Zero-Mathlib Prime Non-Residue Masks for `k = 14` (`BrocardFactorial.Box14Masks`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Precomputes and kernel-certifies the `23` prime modular quadratic non-residue masks for
`F_14(x) = ∏_{j=1}^{14} (x + j) + 1`, shared across the four parallel finite-box shards
covering `0 ≤ x < 20,606,983`.
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_139 : buildBadMask 14 139 = 41797360690347064202717929829818233311 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_73 : buildBadMask 14 73 = 576269090053445631 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_167 : buildBadMask 14 167 = 7042723077782840071920147402543928510139656121 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_71 : buildBadMask 14 71 = 28850883311434956 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_173 : buildBadMask 14 173 = 74124267955276028786212033346216551127020597144 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_179 : buildBadMask 14 179 = 31857031865201224278160848795997787840633750980213 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_149 : buildBadMask 14 149 = 17946192134172500234459025600063735226006 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_59 : buildBadMask 14 59 = 26312233864957 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_251 : buildBadMask 14 251 = 196184489533767644560866429583762971204091562033427268930138481748403911 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_223 : buildBadMask 14 223 = 387612114453293205462802707373360743063721766388139049410418974 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_127 : buildBadMask 14 127 = 9780521895365236725635277255858319 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_229 : buildBadMask 14 229 = 22416689428981681091266522781170682696559329371284729762150866742 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_157 : buildBadMask 14 157 = 6043049662598369971838784327142467333504337 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_113 : buildBadMask 14 113 = 563686621364738295381252363719 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_107 : buildBadMask 14 107 = 6929013885867727920190601421 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_163 : buildBadMask 14 163 = 303766976904271860566128804690943854359682870 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_181 : buildBadMask 14 181 = 108962902764280019347816894318151461393910418782377 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_199 : buildBadMask 14 199 = 970062880551290132696608973469206319494179885873236128 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_89 : buildBadMask 14 89 = 8529155881857609225116 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_227 : buildBadMask 14 227 = 10342900819836027026441506705336459799467864713036820957936534675 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_131 : buildBadMask 14 131 = 46672782655653270728842851634157538 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_37 : buildBadMask 14 37 = 6449955 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask14_193 : buildBadMask 14 193 = 1472190084010306298704549427846065977607240707194368 := rfl

/-- Certified 23-prime modular non-residue mask table for `k = 14`. -/
def masks14 : List (Nat × Nat) := [
  (139, 41797360690347064202717929829818233311),
  (73, 576269090053445631),
  (167, 7042723077782840071920147402543928510139656121),
  (71, 28850883311434956),
  (173, 74124267955276028786212033346216551127020597144),
  (179, 31857031865201224278160848795997787840633750980213),
  (149, 17946192134172500234459025600063735226006),
  (59, 26312233864957),
  (251, 196184489533767644560866429583762971204091562033427268930138481748403911),
  (223, 387612114453293205462802707373360743063721766388139049410418974),
  (127, 9780521895365236725635277255858319),
  (229, 22416689428981681091266522781170682696559329371284729762150866742),
  (157, 6043049662598369971838784327142467333504337),
  (113, 563686621364738295381252363719),
  (107, 6929013885867727920190601421),
  (163, 303766976904271860566128804690943854359682870),
  (181, 108962902764280019347816894318151461393910418782377),
  (199, 970062880551290132696608973469206319494179885873236128),
  (89, 8529155881857609225116),
  (227, 10342900819836027026441506705336459799467864713036820957936534675),
  (131, 46672782655653270728842851634157538),
  (37, 6449955),
  (193, 1472190084010306298704549427846065977607240707194368)
]

/-- Validity of all 23 prime masks in `masks14`. -/
theorem masks14_valid :
    ∀ pm, pm ∈ masks14 → 0 < pm.1 ∧ pm.2 = buildBadMask 14 pm.1 := by
  unfold masks14
  exact validMasks_cons (Nat.zero_lt_succ 138) mask14_139 (validMasks_cons (Nat.zero_lt_succ 72) mask14_73 (validMasks_cons (Nat.zero_lt_succ 166) mask14_167 (validMasks_cons (Nat.zero_lt_succ 70) mask14_71 (validMasks_cons (Nat.zero_lt_succ 172) mask14_173 (validMasks_cons (Nat.zero_lt_succ 178) mask14_179 (validMasks_cons (Nat.zero_lt_succ 148) mask14_149 (validMasks_cons (Nat.zero_lt_succ 58) mask14_59 (validMasks_cons (Nat.zero_lt_succ 250) mask14_251 (validMasks_cons (Nat.zero_lt_succ 222) mask14_223 (validMasks_cons (Nat.zero_lt_succ 126) mask14_127 (validMasks_cons (Nat.zero_lt_succ 228) mask14_229 (validMasks_cons (Nat.zero_lt_succ 156) mask14_157 (validMasks_cons (Nat.zero_lt_succ 112) mask14_113 (validMasks_cons (Nat.zero_lt_succ 106) mask14_107 (validMasks_cons (Nat.zero_lt_succ 162) mask14_163 (validMasks_cons (Nat.zero_lt_succ 180) mask14_181 (validMasks_cons (Nat.zero_lt_succ 198) mask14_199 (validMasks_cons (Nat.zero_lt_succ 88) mask14_89 (validMasks_cons (Nat.zero_lt_succ 226) mask14_227 (validMasks_cons (Nat.zero_lt_succ 130) mask14_131 (validMasks_cons (Nat.zero_lt_succ 36) mask14_37 (validMasks_cons (Nat.zero_lt_succ 192) mask14_193 (validMasks_nil 14)))))))))))))))))))))))

end BrocardFactorial
