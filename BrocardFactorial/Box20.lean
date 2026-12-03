/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.BoxSieveCore

/-!
# Zero-Mathlib Finite-Box Certificate for `k = 20` (`BrocardFactorial.Box20`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge of the entire finite Runge box
`0 ≤ x < 56145` for `F_20(x) = ∏_{j=1}^20 (x + j) + 1` using `17` prime moduli
(`113, 163, 131, 109, 97, 149, 179, 157, 103, 137, 181, 127, 191, 71, 73, 47, 59`) across `1` window(s), leaving zero survivors.
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_113 : buildBadMask 20 113 = 8430891425460597900167837595 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_163 : buildBadMask 20 163 = 10928665418873132247890188370865414244603743 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_131 : buildBadMask 20 131 = 554661448163013984653617636412780 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_109 : buildBadMask 20 109 = 293371528068759100623137438 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_97 : buildBadMask 20 97 = 10918451454391390633544 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_149 : buildBadMask 20 149 = 510791929316465398559685629359347909635 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_179 : buildBadMask 20 179 = 628130870309463651020662956622712596512993259579 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_157 : buildBadMask 20 157 = 26775152584556392311017109764349358893796 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_103 : buildBadMask 20 103 = 3196582449919267256613162 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_137 : buildBadMask 20 137 = 34405233660088383555141416213430444 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_181 : buildBadMask 20 181 = 240652261562745326324922593776483767247722629288 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_127 : buildBadMask 20 127 = 143649935609610761937723246626119 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_191 : buildBadMask 20 191 = 414191018360160694573901158522877548331217348933316 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_71 : buildBadMask 20 71 = 2071555342090711 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_73 : buildBadMask 20 73 = 6368908388319405 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_47 : buildBadMask 20 47 = 44751530 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask20_59 : buildBadMask 20 59 = 31397214576 := rfl

private def masks20 : List (Nat × Nat) := [
  (113, 8430891425460597900167837595),
  (163, 10928665418873132247890188370865414244603743),
  (131, 554661448163013984653617636412780),
  (109, 293371528068759100623137438),
  (97, 10918451454391390633544),
  (149, 510791929316465398559685629359347909635),
  (179, 628130870309463651020662956622712596512993259579),
  (157, 26775152584556392311017109764349358893796),
  (103, 3196582449919267256613162),
  (137, 34405233660088383555141416213430444),
  (181, 240652261562745326324922593776483767247722629288),
  (127, 143649935609610761937723246626119),
  (191, 414191018360160694573901158522877548331217348933316),
  (71, 2071555342090711),
  (73, 6368908388319405),
  (47, 44751530),
  (59, 31397214576)
]

private theorem masks20_valid :
    ∀ pm, pm ∈ masks20 → 0 < pm.1 ∧ pm.2 = buildBadMask 20 pm.1 := by
  unfold masks20
  exact validMasks_cons (Nat.zero_lt_succ 112) mask20_113 (validMasks_cons (Nat.zero_lt_succ 162) mask20_163 (validMasks_cons (Nat.zero_lt_succ 130) mask20_131 (validMasks_cons (Nat.zero_lt_succ 108) mask20_109 (validMasks_cons (Nat.zero_lt_succ 96) mask20_97 (validMasks_cons (Nat.zero_lt_succ 148) mask20_149 (validMasks_cons (Nat.zero_lt_succ 178) mask20_179 (validMasks_cons (Nat.zero_lt_succ 156) mask20_157 (validMasks_cons (Nat.zero_lt_succ 102) mask20_103 (validMasks_cons (Nat.zero_lt_succ 136) mask20_137 (validMasks_cons (Nat.zero_lt_succ 180) mask20_181 (validMasks_cons (Nat.zero_lt_succ 126) mask20_127 (validMasks_cons (Nat.zero_lt_succ 190) mask20_191 (validMasks_cons (Nat.zero_lt_succ 70) mask20_71 (validMasks_cons (Nat.zero_lt_succ 72) mask20_73 (validMasks_cons (Nat.zero_lt_succ 46) mask20_47 (validMasks_cons (Nat.zero_lt_succ 58) mask20_59 (validMasks_nil 20)))))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check20_0 : checkWindow 56145 0 masks20 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 20`: `F_20(n) ≠ y * y` for all `n < 56145` and `y : Nat`. -/
theorem box20_no_sq (n : Nat) (hn : n < 56145) (y : Nat) :
    brocardNat 20 n ≠ y * y := by
  exact checkWindow_sound masks20_valid check20_0 n (by omega) (by omega) y

end BrocardFactorial
