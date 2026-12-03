/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.Box14Masks

/-!
# Zero-Mathlib Finite-Box Shard 0 for `k = 14` (`BrocardFactorial.Box14Shard0`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge for `k = 14` on the shard
`0 ≤ x < 5242880` (`5` windows of width up to `1,048,576`).
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_0 : checkWindow 1048576 0 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_1 : checkWindow 1048576 1048576 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_2 : checkWindow 1048576 2097152 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_3 : checkWindow 1048576 3145728 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_4 : checkWindow 1048576 4194304 masks14 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 14` on `n < 5242880`. -/
theorem box14_shard0 (n : Nat) (hhi : n < 5242880) (y : Nat) :
    brocardNat 14 n ≠ y * y := by
  by_cases h0 : n < 1048576
  · exact checkWindow_sound masks14_valid check14_0 n (by omega) (by omega) y
  by_cases h1 : n < 2097152
  · exact checkWindow_sound masks14_valid check14_1 n (by omega) (by omega) y
  by_cases h2 : n < 3145728
  · exact checkWindow_sound masks14_valid check14_2 n (by omega) (by omega) y
  by_cases h3 : n < 4194304
  · exact checkWindow_sound masks14_valid check14_3 n (by omega) (by omega) y
  exact checkWindow_sound masks14_valid check14_4 n (by omega) (by omega) y

end BrocardFactorial
