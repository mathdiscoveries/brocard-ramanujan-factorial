/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.BoxSieveCore

/-!
# Zero-Mathlib Finite-Box Certificate for `k = 10` (`BrocardFactorial.Box10`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge of the entire finite Runge box
`0 ≤ x < 20276` for `F_10(x) = ∏_{j=1}^10 (x + j) + 1` using `13` prime moduli
(`149, 127, 109, 79, 101, 97, 107, 53, 103, 113, 41, 31, 29`) across `1` window(s), leaving zero survivors.
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_149 : buildBadMask 10 149 = 516315186018072379690028455253392833402301 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_127 : buildBadMask 10 127 = 76969044616388444532414786844453230 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_109 : buildBadMask 10 109 = 154200667668229187988508107388 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_79 : buildBadMask 10 79 = 386872369084919374821 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_101 : buildBadMask 10 101 = 2120251810572613308911279323 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_97 : buildBadMask 10 97 = 74872473095044542756666334 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_107 : buildBadMask 10 107 = 38715182933726331675954917756 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_53 : buildBadMask 10 53 = 6265007745645 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_103 : buildBadMask 10 103 = 3928062143751400246698938790 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_113 : buildBadMask 10 113 = 3001931611123438745822804698066 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_41 : buildBadMask 10 41 = 1300455641 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_31 : buildBadMask 10 31 = 1762539 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask10_29 : buildBadMask 10 29 = 438187 := rfl

private def masks10 : List (Nat × Nat) := [
  (149, 516315186018072379690028455253392833402301),
  (127, 76969044616388444532414786844453230),
  (109, 154200667668229187988508107388),
  (79, 386872369084919374821),
  (101, 2120251810572613308911279323),
  (97, 74872473095044542756666334),
  (107, 38715182933726331675954917756),
  (53, 6265007745645),
  (103, 3928062143751400246698938790),
  (113, 3001931611123438745822804698066),
  (41, 1300455641),
  (31, 1762539),
  (29, 438187)
]

private theorem masks10_valid :
    ∀ pm, pm ∈ masks10 → 0 < pm.1 ∧ pm.2 = buildBadMask 10 pm.1 := by
  unfold masks10
  exact validMasks_cons (Nat.zero_lt_succ 148) mask10_149 (validMasks_cons (Nat.zero_lt_succ 126) mask10_127 (validMasks_cons (Nat.zero_lt_succ 108) mask10_109 (validMasks_cons (Nat.zero_lt_succ 78) mask10_79 (validMasks_cons (Nat.zero_lt_succ 100) mask10_101 (validMasks_cons (Nat.zero_lt_succ 96) mask10_97 (validMasks_cons (Nat.zero_lt_succ 106) mask10_107 (validMasks_cons (Nat.zero_lt_succ 52) mask10_53 (validMasks_cons (Nat.zero_lt_succ 102) mask10_103 (validMasks_cons (Nat.zero_lt_succ 112) mask10_113 (validMasks_cons (Nat.zero_lt_succ 40) mask10_41 (validMasks_cons (Nat.zero_lt_succ 30) mask10_31 (validMasks_cons (Nat.zero_lt_succ 28) mask10_29 (validMasks_nil 10)))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check10_0 : checkWindow 20276 0 masks10 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 10`: `F_10(n) ≠ y * y` for all `n < 20276` and `y : Nat`. -/
theorem box10_no_sq (n : Nat) (hn : n < 20276) (y : Nat) :
    brocardNat 10 n ≠ y * y := by
  exact checkWindow_sound masks10_valid check10_0 n (by omega) (by omega) y

end BrocardFactorial
