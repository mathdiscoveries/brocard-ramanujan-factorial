/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.Box14Masks

/-!
# Zero-Mathlib Finite-Box Shard 2 for `k = 14` (`BrocardFactorial.Box14Shard2`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge for `k = 14` on the shard
`10485760 ≤ x < 15728640` (`5` windows of width up to `1,048,576`).
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_10 : checkWindow 1048576 10485760 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_11 : checkWindow 1048576 11534336 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_12 : checkWindow 1048576 12582912 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_13 : checkWindow 1048576 13631488 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_14 : checkWindow 1048576 14680064 masks14 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 14` on `10485760 ≤ n < 15728640`. -/
theorem box14_shard2 (n : Nat) (hlo : 10485760 ≤ n) (hhi : n < 15728640) (y : Nat) :
    brocardNat 14 n ≠ y * y := by
  by_cases h0 : n < 11534336
  · exact checkWindow_sound masks14_valid check14_10 n (by omega) (by omega) y
  by_cases h1 : n < 12582912
  · exact checkWindow_sound masks14_valid check14_11 n (by omega) (by omega) y
  by_cases h2 : n < 13631488
  · exact checkWindow_sound masks14_valid check14_12 n (by omega) (by omega) y
  by_cases h3 : n < 14680064
  · exact checkWindow_sound masks14_valid check14_13 n (by omega) (by omega) y
  exact checkWindow_sound masks14_valid check14_14 n (by omega) (by omega) y

end BrocardFactorial
