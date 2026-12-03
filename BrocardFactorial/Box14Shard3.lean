/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.Box14Masks

/-!
# Zero-Mathlib Finite-Box Shard 3 for `k = 14` (`BrocardFactorial.Box14Shard3`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge for `k = 14` on the shard
`15728640 ≤ x < 20606983` (`5` windows of width up to `1,048,576`).
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_15 : checkWindow 1048576 15728640 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_16 : checkWindow 1048576 16777216 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_17 : checkWindow 1048576 17825792 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_18 : checkWindow 1048576 18874368 masks14 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check14_19 : checkWindow 684039 19922944 masks14 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 14` on `15728640 ≤ n < 20606983`. -/
theorem box14_shard3 (n : Nat) (hlo : 15728640 ≤ n) (hhi : n < 20606983) (y : Nat) :
    brocardNat 14 n ≠ y * y := by
  by_cases h0 : n < 16777216
  · exact checkWindow_sound masks14_valid check14_15 n (by omega) (by omega) y
  by_cases h1 : n < 17825792
  · exact checkWindow_sound masks14_valid check14_16 n (by omega) (by omega) y
  by_cases h2 : n < 18874368
  · exact checkWindow_sound masks14_valid check14_17 n (by omega) (by omega) y
  by_cases h3 : n < 19922944
  · exact checkWindow_sound masks14_valid check14_18 n (by omega) (by omega) y
  exact checkWindow_sound masks14_valid check14_19 n (by omega) (by omega) y

end BrocardFactorial
