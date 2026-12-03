/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.Box14Masks

/-!
# Zero-Mathlib Finite-Box Shard 1 for `k = 14` (`BrocardFactorial.Box14Shard1`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge for `k = 14` on the shard
`5242880 ≤ x < 10485760` (`5` windows of width up to `1,048,576`).
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_5 : checkWindow 1048576 5242880 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_6 : checkWindow 1048576 6291456 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_7 : checkWindow 1048576 7340032 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_8 : checkWindow 1048576 8388608 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_9 : checkWindow 1048576 9437184 masks14 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 14` on `5242880 ≤ n < 10485760`. -/
theorem box14_shard1 (n : Nat) (hlo : 5242880 ≤ n) (hhi : n < 10485760) (y : Nat) :
    brocardNat 14 n ≠ y * y := by
  by_cases h0 : n < 6291456
  · exact checkWindow_sound masks14_valid check14_5 n (by omega) (by omega) y
  by_cases h1 : n < 7340032
  · exact checkWindow_sound masks14_valid check14_6 n (by omega) (by omega) y
  by_cases h2 : n < 8388608
  · exact checkWindow_sound masks14_valid check14_7 n (by omega) (by omega) y
  by_cases h3 : n < 9437184
  · exact checkWindow_sound masks14_valid check14_8 n (by omega) (by omega) y
  exact checkWindow_sound masks14_valid check14_9 n (by omega) (by omega) y

end BrocardFactorial
