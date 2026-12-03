/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.BoxSieveCore

/-!
# Zero-Mathlib Finite-Box Certificate for `k = 16` (`BrocardFactorial.Box16`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge of the entire finite Runge box
`0 ≤ x < 1014` for `F_16(x) = ∏_{j=1}^16 (x + j) + 1` using `10` prime moduli
(`97, 149, 61, 137, 59, 43, 67, 107, 19, 47`) across `1` window(s), leaving zero survivors.
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_97 : buildBadMask 16 97 = 597055529307328520973564 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_149 : buildBadMask 16 149 = 1131151787045238800599474441042515454296 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_61 : buildBadMask 16 61 = 7283108724524 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_137 : buildBadMask 16 137 = 26596299612541515967340730498019648 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_59 : buildBadMask 16 59 = 8460328131695 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_43 : buildBadMask 16 43 = 98333149 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_67 : buildBadMask 16 67 = 2045610126012695 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_107 : buildBadMask 16 107 = 2330303956340112730024660751 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_19 : buildBadMask 16 19 = 7 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask16_47 : buildBadMask 16 47 = 996262766 := rfl

private def masks16 : List (Nat × Nat) := [
  (97, 597055529307328520973564),
  (149, 1131151787045238800599474441042515454296),
  (61, 7283108724524),
  (137, 26596299612541515967340730498019648),
  (59, 8460328131695),
  (43, 98333149),
  (67, 2045610126012695),
  (107, 2330303956340112730024660751),
  (19, 7),
  (47, 996262766)
]

private theorem masks16_valid :
    ∀ pm, pm ∈ masks16 → 0 < pm.1 ∧ pm.2 = buildBadMask 16 pm.1 := by
  unfold masks16
  exact validMasks_cons (Nat.zero_lt_succ 96) mask16_97 (validMasks_cons (Nat.zero_lt_succ 148) mask16_149 (validMasks_cons (Nat.zero_lt_succ 60) mask16_61 (validMasks_cons (Nat.zero_lt_succ 136) mask16_137 (validMasks_cons (Nat.zero_lt_succ 58) mask16_59 (validMasks_cons (Nat.zero_lt_succ 42) mask16_43 (validMasks_cons (Nat.zero_lt_succ 66) mask16_67 (validMasks_cons (Nat.zero_lt_succ 106) mask16_107 (validMasks_cons (Nat.zero_lt_succ 18) mask16_19 (validMasks_cons (Nat.zero_lt_succ 46) mask16_47 (validMasks_nil 16))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check16_0 : checkWindow 1014 0 masks16 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 16`: `F_16(n) ≠ y * y` for all `n < 1014` and `y : Nat`. -/
theorem box16_no_sq (n : Nat) (hn : n < 1014) (y : Nat) :
    brocardNat 16 n ≠ y * y := by
  exact checkWindow_sound masks16_valid check16_0 n (by omega) (by omega) y

end BrocardFactorial
