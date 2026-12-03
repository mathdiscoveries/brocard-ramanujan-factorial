/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BrocardFactorial.BoxSieveCore

/-!
# Zero-Mathlib Finite-Box Certificate for `k = 24` (`BrocardFactorial.Box24`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Pure-kernel bitwise periodic QR-sieve discharge of the entire finite Runge box
`0 ≤ x < 464066` for `F_24(x) = ∏_{j=1}^24 (x + j) + 1` using `19` prime moduli
(`127, 241, 199, 223, 163, 103, 173, 107, 131, 179, 181, 227, 79, 229, 233, 73, 191, 53, 101`) across `4` window(s), leaving zero survivors.
-/

@[expose] public section

namespace BrocardFactorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_127 : buildBadMask 24 127 = 1227414783794662700911551307640 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_241 : buildBadMask 24 241 = 127803898058455976222003091728286689054934463123160177727112375001 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_199 : buildBadMask 24 199 = 32065878010390817358709422283381443278075524007401173 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_223 : buildBadMask 24 223 = 172134961479559298218197994668525006986197376085698956106604 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_163 : buildBadMask 24 163 = 630957559814259762070408422504525061907431 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_103 : buildBadMask 24 103 = 55698317919383760628200 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_173 : buildBadMask 24 173 = 260886004979945720401366335500829555347253690 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_107 : buildBadMask 24 107 = 6189430028716567912295365 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_131 : buildBadMask 24 131 = 113829470237252046134321354566093 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_179 : buildBadMask 24 179 = 17990999360112075202988716051570982342909225766 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_181 : buildBadMask 24 181 = 152788474472874344289360387946886315549239040107 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_227 : buildBadMask 24 227 = 5353585308882622859697347442766849256255727918037494612900182 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_79 : buildBadMask 24 79 = 29038511159847539 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_229 : buildBadMask 24 229 = 48271988713273946041731630820681763188699803017087010169588239 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_233 : buildBadMask 24 233 = 639364044670593627580356491981456943862865526949285001130282851 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_73 : buildBadMask 24 73 = 391765708366925 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_191 : buildBadMask 24 191 = 94132839329074193983656055643889372369542259444481 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_53 : buildBadMask 24 53 = 484198247 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mask24_101 : buildBadMask 24 101 = 26559863752442899431220 := rfl

private def masks24 : List (Nat × Nat) := [
  (127, 1227414783794662700911551307640),
  (241, 127803898058455976222003091728286689054934463123160177727112375001),
  (199, 32065878010390817358709422283381443278075524007401173),
  (223, 172134961479559298218197994668525006986197376085698956106604),
  (163, 630957559814259762070408422504525061907431),
  (103, 55698317919383760628200),
  (173, 260886004979945720401366335500829555347253690),
  (107, 6189430028716567912295365),
  (131, 113829470237252046134321354566093),
  (179, 17990999360112075202988716051570982342909225766),
  (181, 152788474472874344289360387946886315549239040107),
  (227, 5353585308882622859697347442766849256255727918037494612900182),
  (79, 29038511159847539),
  (229, 48271988713273946041731630820681763188699803017087010169588239),
  (233, 639364044670593627580356491981456943862865526949285001130282851),
  (73, 391765708366925),
  (191, 94132839329074193983656055643889372369542259444481),
  (53, 484198247),
  (101, 26559863752442899431220)
]

private theorem masks24_valid :
    ∀ pm, pm ∈ masks24 → 0 < pm.1 ∧ pm.2 = buildBadMask 24 pm.1 := by
  unfold masks24
  exact validMasks_cons (Nat.zero_lt_succ 126) mask24_127 (validMasks_cons (Nat.zero_lt_succ 240) mask24_241 (validMasks_cons (Nat.zero_lt_succ 198) mask24_199 (validMasks_cons (Nat.zero_lt_succ 222) mask24_223 (validMasks_cons (Nat.zero_lt_succ 162) mask24_163 (validMasks_cons (Nat.zero_lt_succ 102) mask24_103 (validMasks_cons (Nat.zero_lt_succ 172) mask24_173 (validMasks_cons (Nat.zero_lt_succ 106) mask24_107 (validMasks_cons (Nat.zero_lt_succ 130) mask24_131 (validMasks_cons (Nat.zero_lt_succ 178) mask24_179 (validMasks_cons (Nat.zero_lt_succ 180) mask24_181 (validMasks_cons (Nat.zero_lt_succ 226) mask24_227 (validMasks_cons (Nat.zero_lt_succ 78) mask24_79 (validMasks_cons (Nat.zero_lt_succ 228) mask24_229 (validMasks_cons (Nat.zero_lt_succ 232) mask24_233 (validMasks_cons (Nat.zero_lt_succ 72) mask24_73 (validMasks_cons (Nat.zero_lt_succ 190) mask24_191 (validMasks_cons (Nat.zero_lt_succ 52) mask24_53 (validMasks_cons (Nat.zero_lt_succ 100) mask24_101 (validMasks_nil 24)))))))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check24_0 : checkWindow 116017 0 masks24 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check24_1 : checkWindow 116017 116017 masks24 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check24_2 : checkWindow 116017 232034 masks24 = true := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check24_3 : checkWindow 116015 348051 masks24 = true := rfl

/-- Pure-kernel finite-box exclusion for `k = 24`: `F_24(n) ≠ y * y` for all `n < 464066` and `y : Nat`. -/
theorem box24_no_sq (n : Nat) (hn : n < 464066) (y : Nat) :
    brocardNat 24 n ≠ y * y := by
  by_cases h0 : n < 116017
  · exact checkWindow_sound masks24_valid check24_0 n (by omega) (by omega) y
  by_cases h1 : n < 232034
  · exact checkWindow_sound masks24_valid check24_1 n (by omega) (by omega) y
  by_cases h2 : n < 348051
  · exact checkWindow_sound masks24_valid check24_2 n (by omega) (by omega) y
  exact checkWindow_sound masks24_valid check24_3 n (by omega) (by omega) y

end BrocardFactorial
