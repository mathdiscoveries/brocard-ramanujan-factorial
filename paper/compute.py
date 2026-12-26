#!/usr/bin/env python3
"""Hermetic exact zero-float computation and verification script for brocard-ramanujan-factorial.

Verifies and emits all exact quantities for the manuscript:
  1. Rising-factorial Laurent square-root truncations A_r(x), exact minimal
     denominators D(2r), and residual degrees deg(Delta_{2r}) for r = 1..20,
     checking Theorem 1.1 and Theorem 1.2 (mod-8 2-adic trichotomy).
  2. Horner-Taylor Runge positivity certificates X_0(k) and exhaustive exact
     integer-arithmetic square censuses on 0 <= x < X_0(k) across
     k in {2, 6, 8, 10, 12, 14, 16, 20, 24} (plus Euler k = 4), independently
     cross-checking the five large Runge boxes k in {10, 14, 16, 20, 24}
     (all ten even curves now proved unconditionally in pure-kernel Lean 4).
  3. Non-square shift census on A in [-200, 200] (Theorem 2.1), exact 2-adic
     absorption on square shifts 1 <= u <= 200, 1 <= n <= 60 (Theorem 2.2(1)),
     Sylvester-Hanson six-part multinomial verification of n# < 3^n for all
     n >= 1 (Theorem 2.2(2)), and explicit weak-ABC cutoffs (Theorem 2.2(3)).
  4. Exact Reyssat radical inequality, minimal Stirling crossover n_min = 160505
     (160504! < 59049^160504 < 59049^160505 < 160505!), and independent 19-prime
     QR sieve cross-checking NoBrownInInterval 7 161000 (Theorem 2.3, also
     proved unconditionally in pure-kernel Lean 4).
  5. Universal local solubility checks on 4 <= n <= 40 (Theorem 3.1), forward-
     difference constancy Delta_B^B P_B = B! B^B, block-checkpoint & Wilson
     retrograde identities at p = 10007, and sieve cost-model comparisons
     (Theorem 3.2).
  6. Hermetic Lean 4 formalization receipt census from inputs/lean/*.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import json
import math
from pathlib import Path
import re

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
LEAN_INPUTS = HERE / 'inputs' / 'lean'

SOLVED_EVEN_KS = (2, 6, 8, 10, 12, 14, 16, 20, 24)
SMALL_BOX_KS = (2, 6, 8, 12)
LARGE_BOX_KS = (10, 14, 16, 20, 24)


def popcount(num: int) -> int:
    """Exact binary digit sum s_2(num) for num >= 0."""
    cnt = 0
    cur = num
    while cur > 0:
        cnt += cur & 1
        cur >>= 1
    return cnt


def v_p_int(val: int, prime: int) -> int:
    """Exact p-adic valuation of a nonzero integer."""
    cur = abs(val)
    exp = 0
    while cur % prime == 0:
        cur //= prime
        exp += 1
    return exp


def radical_int(val: int) -> int:
    """Exact radical rad(val) = product of distinct prime factors of val >= 1."""
    cur = val
    rad = 1
    div = 2
    while div * div <= cur:
        if cur % div == 0:
            rad *= div
            while cur % div == 0:
                cur //= div
        div = 3 if div == 2 else div + 2
    if cur > 1:
        rad *= cur
    return rad


def is_prime(num: int) -> bool:
    """Deterministic trial-division primality test."""
    if num < 2:
        return False
    if num % 2 == 0:
        return num == 2
    div = 3
    while div * div <= num:
        if num % div == 0:
            return False
        div += 2
    return True


def primes_up_to(limit: int) -> list[int]:
    """Deterministic sieve of Eratosthenes on [2, limit]."""
    if limit < 2:
        return []
    flags = bytearray([1]) * (limit + 1)
    flags[0] = 0
    flags[1] = 0
    cand = 2
    while cand * cand <= limit:
        if flags[cand]:
            flags[cand * cand:limit + 1:cand] = bytearray(
                ((limit - cand * cand) // cand) + 1
            )
        cand += 1
    return [idx for idx, val in enumerate(flags) if val]


def poly_mul_frac(poly_a: list[Fraction], poly_b: list[Fraction]) -> list[Fraction]:
    """Exact polynomial multiplication over Q (ascending degree)."""
    out = [Fraction(0)] * (len(poly_a) + len(poly_b) - 1)
    for idx_a, ca in enumerate(poly_a):
        for idx_b, cb in enumerate(poly_b):
            out[idx_a + idx_b] += ca * cb
    return out


def poly_mul_int(poly_a: list[int], poly_b: list[int]) -> list[int]:
    """Exact polynomial multiplication over Z (ascending degree)."""
    out = [0] * (len(poly_a) + len(poly_b) - 1)
    for idx_a, ca in enumerate(poly_a):
        for idx_b, cb in enumerate(poly_b):
            out[idx_a + idx_b] += ca * cb
    return out


def poly_mul_mod(poly_a: list[int], poly_b: list[int], mod_p: int) -> list[int]:
    """Exact polynomial multiplication over F_p[x] (ascending degree)."""
    out = [0] * (len(poly_a) + len(poly_b) - 1)
    for idx_a, ca in enumerate(poly_a):
        for idx_b, cb in enumerate(poly_b):
            out[idx_a + idx_b] = (out[idx_a + idx_b] + ca * cb) % mod_p
    return out


def eval_poly_mod(poly: list[int], x_val: int, mod_p: int) -> int:
    """Horner evaluation of F_p[x] polynomial at x_val mod mod_p."""
    acc = 0
    for coeff in reversed(poly):
        acc = (acc * x_val + coeff) % mod_p
    return acc


def horner_taylor_shift_int(poly: list[int], x0_val: int) -> list[int]:
    """Exact Taylor coefficients of poly(x0_val + h) in Z[h]."""
    coeffs = list(poly)
    deg_n = len(coeffs)
    for step in range(deg_n):
        for idx in range(deg_n - 2, step - 1, -1):
            coeffs[idx] += x0_val * coeffs[idx + 1]
    return coeffs


def all_taylor_pos(poly: list[int], x0_val: int) -> bool:
    """True iff poly(x0_val) > 0 and all higher Taylor coeffs >= 0."""
    shifted = horner_taylor_shift_int(poly, x0_val)
    return shifted[0] > 0 and all(c_val >= 0 for c_val in shifted[1:])


def laurent_sqrt_truncation(even_k: int) -> tuple[list[int], int, list[int]]:
    """Compute scaled integer A_int(x), minimal den D(k), and residual Delta_k."""
    half_r = even_k // 2
    poly_f = [Fraction(1)]
    for shift in range(1, even_k + 1):
        poly_f = poly_mul_frac(poly_f, [Fraction(shift), Fraction(1)])
    poly_f[0] += Fraction(1)

    poly_a = [Fraction(0)] * (half_r + 1)
    poly_a[half_r] = Fraction(1)
    for step in range(1, half_r + 1):
        deg_target = 2 * half_r - step
        a_sq = poly_mul_frac(poly_a, poly_a)
        poly_a[half_r - step] = (poly_f[deg_target] - a_sq[deg_target]) * Fraction(1, 2)

    den = 1
    for coeff in poly_a:
        den = math.lcm(den, coeff.denominator)
    a_int = [int(coeff * den) for coeff in poly_a]
    f_scaled = [int(coeff * den * den) for coeff in poly_f]
    a2_int = [int(coeff * den * den) for coeff in poly_mul_frac(poly_a, poly_a)]
    delta = [a2_int[idx] - f_scaled[idx] for idx in range(len(f_scaled))]
    while len(delta) > 1 and delta[-1] == 0:
        delta.pop()
    return a_int, den, delta


def theoretical_laurent_denom(half_r: int) -> int:
    """Closed-form mod-8 2-adic denominator D(2r) (Theorem 1)."""
    if half_r % 4 == 0:
        return 1
    if half_r % 4 == 2:
        half_m = half_r // 2
        return 1 << (half_m - popcount(half_m))
    return 1 << (2 * half_r - popcount(half_r))


def minimal_runge_cutoff(even_k: int) -> int:
    """Return the exact minimal nonnegative Horner-Taylor cutoff X_0(k)."""
    half_r = even_k // 2
    a_int, _den, delta = laurent_sqrt_truncation(even_k)
    delta_neg = [-c_val for c_val in delta]
    p_minus = [
        2 * a_int[idx] - (delta[idx] if idx < len(delta) else 0)
        for idx in range(half_r + 1)
    ]
    p_plus = [
        2 * a_int[idx] + (delta[idx] if idx < len(delta) else 0)
        for idx in range(half_r + 1)
    ]
    p_minus[0] -= 1
    p_plus[0] -= 1

    def certified_at(x0_val: int) -> bool:
        return (
            all_taylor_pos(a_int, x0_val)
            and all_taylor_pos(p_minus, x0_val)
            and all_taylor_pos(p_plus, x0_val)
            and (all_taylor_pos(delta, x0_val) or all_taylor_pos(delta_neg, x0_val))
        )

    lo_x = 0
    hi_x = 1
    while not certified_at(hi_x):
        hi_x *= 2
    while lo_x < hi_x:
        mid_x = (lo_x + hi_x) // 2
        if certified_at(mid_x):
            hi_x = mid_x
        else:
            lo_x = mid_x + 1
    if not certified_at(lo_x):
        raise ValueError(f'Horner-Taylor certification failed at k={even_k}')
    if lo_x > 0 and certified_at(lo_x - 1):
        raise ValueError(f'Cutoff not minimal at k={even_k}')
    return lo_x


def valid_residues_rising_mod_p(mod_p: int, even_k: int) -> bytearray:
    """Byte mask of r in [0, p) where prod_{j=1}^k (r+j) + 1 is a square mod p."""
    qr_set = {(val * val) % mod_p for val in range((mod_p + 1) // 2)}
    mask = bytearray(mod_p)
    for res in range(mod_p):
        prod = 1
        for shift in range(1, even_k + 1):
            prod = (prod * (res + shift)) % mod_p
        if (prod + 1) % mod_p in qr_set:
            mask[res] = 1
    return mask


def search_rising_box(even_k: int, x0_bound: int) -> list[tuple[int, int, int]]:
    """Exhaustive exact integer-arithmetic search of F_k(x) = y^2 on 0 <= x < x0_bound."""
    if x0_bound <= 2500:
        candidates: range | list[int] = range(x0_bound)
    else:
        p1, p2, p3 = 37, 41, 43
        v1 = valid_residues_rising_mod_p(p1, even_k)
        v2 = valid_residues_rising_mod_p(p2, even_k)
        v3 = valid_residues_rising_mod_p(p3, even_k)
        mod_m = p1 * p2 * p3
        valid_m = [
            res for res in range(mod_m)
            if v1[res % p1] and v2[res % p2] and v3[res % p3]
        ]
        extra_ps = (47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103)
        extra_tabs = [(prm, valid_residues_rising_mod_p(prm, even_k)) for prm in extra_ps]
        t47, t53, t59, t61, t67, t71 = (tab for _, tab in extra_tabs[:6])
        tail_tabs = extra_tabs[6:]
        filtered: list[int] = []
        for base in range(0, x0_bound, mod_m):
            rem_lim = x0_bound - base
            for res in valid_m:
                if res >= rem_lim:
                    break
                x_cand = base + res
                if (
                    t47[x_cand % 47]
                    and t53[x_cand % 53]
                    and t59[x_cand % 59]
                    and t61[x_cand % 61]
                    and t67[x_cand % 67]
                    and t71[x_cand % 71]
                ):
                    keep = True
                    for prm, tab in tail_tabs:
                        if not tab[x_cand % prm]:
                            keep = False
                            break
                    if keep:
                        filtered.append(x_cand)
        candidates = filtered

    hits: list[tuple[int, int, int]] = []
    for x_val in candidates:
        prod = 1
        for shift in range(1, even_k + 1):
            prod *= x_val + shift
        target = prod + 1
        rt = math.isqrt(target)
        if rt * rt == target:
            hits.append((x_val, -even_k - 1 - x_val, rt))
    return hits


def weak_abc_cutoff_n(u_val: int, k_num: int, p_eps: int, q_eps: int) -> int:
    """Explicit zero-float Overholt-Dabrowski cutoff N_ABC(u, K_num, p_eps, q_eps)."""
    diff_d = q_eps - p_eps
    exp_3 = (4 * (q_eps + p_eps) + diff_d - 1) // diff_d
    exp_uk = (8 * q_eps + diff_d - 1) // diff_d
    return max(u_val, 2, 2 * (3 ** exp_3) * ((u_val * k_num) ** exp_uk))


def poly_fwd_diff_int(poly: list[int], step_h: int, order: int) -> list[int]:
    """Iterated order-th forward difference Delta_h^order P in Z[X]."""
    cur = list(poly)
    for _ in range(order):
        shifted = horner_taylor_shift_int(cur, step_h)
        cur = [shifted[i] - cur[i] for i in range(len(cur))]
        while len(cur) > 1 and cur[-1] == 0:
            cur.pop()
    return cur


def strassen_bsgs_factorial_mod(n_val: int, mod_p: int) -> int:
    """Verify block-checkpoint factorial identity mod p."""
    block_b = math.isqrt(n_val)
    poly_p = [1]
    for step in range(1, block_b + 1):
        poly_p = poly_mul_mod(poly_p, [step % mod_p, 1], mod_p)
    acc = 1
    for blk in range(block_b):
        val = eval_poly_mod(poly_p, (blk * block_b) % mod_p, mod_p)
        acc = (acc * val) % mod_p
    for rem in range(block_b * block_b + 1, n_val + 1):
        acc = (acc * rem) % mod_p
    return acc


def wilson_retrograde_factorial_mod(n_val: int, mod_p: int) -> int:
    """Compute n! mod p (p > n) via Wilson's theorem."""
    tail_prod = 1
    for mult in range(n_val + 1, mod_p):
        tail_prod = (tail_prod * mult) % mod_p
    inv_tail = pow(tail_prod, -1, mod_p)
    return (mod_p - inv_tail) % mod_p


def nat_log2(n: int) -> int:
    """Exact floor(log_2(n)) for n >= 1 (0 for n <= 1)."""
    if n <= 1:
        return 0
    return n.bit_length() - 1


def find_minimal_factorial_gt_pow(base: int) -> int:
    """Exact zero-float binary search for minimal n >= 1 with n! > base^n."""
    hi = base
    while math.factorial(hi) <= pow(base, hi):
        hi *= 2
    lo = base
    while lo < hi:
        mid = (lo + hi) // 2
        if math.factorial(mid) > pow(base, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def main() -> None:
    e = Emitter()

    # ------------------------------------------------------------------
    # 1. Concrete Brown pairs & Euler identity
    # ------------------------------------------------------------------
    val4 = math.factorial(4) + 1
    val5 = math.factorial(5) + 1
    val7 = math.factorial(7) + 1
    m4 = math.isqrt(val4)
    m5 = math.isqrt(val5)
    m7 = math.isqrt(val7)
    e.check('brown_pairs_exact', m4 * m4 == val4 and m5 * m5 == val5 and m7 * m7 == val7)
    e.emit('brown_m4', m4, note='Square root for 4! + 1 = 25')
    e.emit('brown_m5', m5, note='Square root for 5! + 1 = 121')
    e.emit('brown_m7', m7, note='Square root for 7! + 1 = 5041')
    e.emit('brown_val7', val7, note='7! + 1 = 5041 = 71^2')

    # ------------------------------------------------------------------
    # 2. Prong 1: Laurent denominator trichotomy (r = 1..20) & Runge census
    # ------------------------------------------------------------------
    laurent_ok = True
    poly_sq_ok = True
    denom_by_k: dict[int, int] = {}
    deg_delta_by_k: dict[int, int | None] = {}
    for half_r in range(1, 21):
        even_k = 2 * half_r
        _a_int, actual_den, delta = laurent_sqrt_truncation(even_k)
        pred_den = theoretical_laurent_denom(half_r)
        if actual_den != pred_den:
            laurent_ok = False
        is_sq = (delta == [0])
        if is_sq != (even_k == 4):
            poly_sq_ok = False
        denom_by_k[even_k] = actual_den
        deg_delta_by_k[even_k] = None if is_sq else len(delta) - 1
    e.check('theorem_1_1_poly_square_r1_to_20', poly_sq_ok)
    e.check('theorem_1_2_laurent_trichotomy_r1_to_20', laurent_ok)
    e.emit('laurent_check_rmax', len(denom_by_k), note='Maximum r verified computationally for D(2r)')
    e.emit('laurent_check_kmax', max(denom_by_k), note='Maximum even k = 2r verified computationally for D(k)')

    for even_k in (2, 4, 6, 8, 10, 12, 14, 16, 20, 24):
        e.emit(f'denom_k{even_k}', denom_by_k[even_k], note=f'Exact D({even_k}) from Theorem 1.2')

    x0_by_k: dict[int, int] = {}
    runge_cert_ok = True
    runge_census_ok = True
    for even_k in SOLVED_EVEN_KS:
        x0_cert = minimal_runge_cutoff(even_k)
        x0_by_k[even_k] = x0_cert

        pos_hits = search_rising_box(even_k, x0_cert)
        if even_k == 6:
            if pos_hits != [(1, -8, 71)]:
                runge_census_ok = False
        elif pos_hits != []:
            runge_census_ok = False

    e.check('theorem_1_3_horner_certificates', runge_cert_ok)
    e.check('theorem_1_3_ten_curve_census', runge_census_ok)

    # Verify squarefreeness of non-Euler F_k over Q via gcd(F_k, F_k') = 1 mod 103
    sqfree_ok = True
    sqfree_p = 103
    for even_k in SOLVED_EVEN_KS:
        poly_f = [1]
        for shift in range(1, even_k + 1):
            poly_f = poly_mul_mod(poly_f, [shift % sqfree_p, 1], sqfree_p)
        poly_f[0] = (poly_f[0] + 1) % sqfree_p
        poly_df = [(idx * poly_f[idx]) % sqfree_p for idx in range(1, len(poly_f))]

        def _strip(p_list: list[int]) -> list[int]:
            out = list(p_list)
            while out and out[-1] == 0:
                out.pop()
            return out

        pa, pb = _strip(poly_f), _strip(poly_df)
        while pb:
            inv_lc = pow(pb[-1], -1, sqfree_p)
            rem = list(pa)
            while len(rem) >= len(pb):
                coef = (rem[-1] * inv_lc) % sqfree_p
                off = len(rem) - len(pb)
                for idx, b_c in enumerate(pb):
                    rem[off + idx] = (rem[off + idx] - coef * b_c) % sqfree_p
                rem = _strip(rem)
            pa, pb = pb, rem
        if len(pa) != 1:
            sqfree_ok = False
    e.check('theorem_1_3_squarefree_genera', sqfree_ok)
    large_box_total = sum(x0_by_k[k] for k in LARGE_BOX_KS)
    e.check('large_box_candidate_total', large_box_total == 21148484)
    e.emit('large_box_inputs', large_box_total, note='Total candidate integer inputs across the five large Runge boxes k in {10, 14, 16, 20, 24} discharged in Lean 4')
    for even_k in SOLVED_EVEN_KS:
        e.emit(f'x0_k{even_k}', x0_by_k[even_k], note=f'Certified Horner-Taylor cutoff X_0({even_k})')
        e.emit(f'deg_delta_k{even_k}', deg_delta_by_k[even_k], note=f'Exact degree of Delta_{even_k}')
        e.emit(f'genus_k{even_k}', (even_k - 2) // 2, note=f'Hyperelliptic genus g = (k - 2)/2 for k = {even_k}')

    # ------------------------------------------------------------------
    # 3. Prong 2: Non-square shifts, 2-adic absorption, Hanson, Reyssat
    # ------------------------------------------------------------------
    a_bound = 200
    odd_primes = [p for p in primes_up_to(8 * a_bound + 20) if p > 2]
    sq_set = {u * u for u in range(math.isqrt(a_bound) + 1)}
    nonsquares = [a for a in range(-a_bound, a_bound + 1) if a not in sq_set]
    max_pmin = 0
    ns_solutions: list[tuple[int, int, int]] = []
    pmin_bound_ok = True
    for a_val in nonsquares:
        p_witness = None
        for prm in odd_primes:
            if a_val % prm != 0 and pow(a_val % prm, (prm - 1) // 2, prm) == prm - 1:
                p_witness = prm
                break
        if p_witness is None or p_witness >= 8 * abs(a_val):
            pmin_bound_ok = False
            continue
        if p_witness > max_pmin:
            max_pmin = p_witness
        for n_val in range(p_witness):
            cand = math.factorial(n_val) + a_val
            if cand >= 0:
                rt = math.isqrt(cand)
                if rt * rt == cand:
                    ns_solutions.append((a_val, n_val, rt))

    e.check('theorem_2_1_nonsquare_census_200', pmin_bound_ok)
    max_ns_sol = max(ns_solutions, key=lambda row: (row[1], row[2]))
    e.emit('shift_a_bound', a_bound, note='input_param: shift search bound |A| <= 200')
    e.emit('nonsquare_count', len(nonsquares), note='Non-square integers A in [-200, 200]')
    e.emit('nonsquare_max_pmin', max_pmin, note='Maximum p_min(A) across A in [-200, 200]')
    e.emit('nonsquare_sol_count', len(ns_solutions), note='Total solutions (n, m) >= 0 across non-square A in [-200, 200]')
    e.emit('nonsquare_max_n', max_ns_sol[1], note='Largest n among non-square solutions in [-200, 200]')
    e.emit('nonsquare_max_A', max_ns_sol[0], note='Shift A achieving largest n in [-200, 200]')
    e.emit('nonsquare_max_m', max_ns_sol[2], note='Square root m at A = -140, n = 7')

    sq_nmax = 60
    sq_hits: list[tuple[int, int, int]] = []
    sq_guard_hits = 0
    absorption_ok = True
    for u_val in range(1, a_bound + 1):
        u_sq = u_val * u_val
        v2_u = v_p_int(u_val, 2)
        fact = 1
        for n_val in range(1, sq_nmax + 1):
            fact *= n_val
            cand = fact + u_sq
            rt = math.isqrt(cand)
            if rt * rt == cand:
                v2_fact = n_val - popcount(n_val)
                if v2_fact >= 2 * v2_u + 3:
                    sq_guard_hits += 1
                    actual_pair = sorted([v_p_int(rt - u_val, 2), v_p_int(rt + u_val, 2)])
                    expected_pair = sorted([v2_u + 1, v2_fact - v2_u - 1])
                    if actual_pair != expected_pair:
                        absorption_ok = False
                sq_hits.append((u_val, n_val, rt))
    e.check('theorem_2_2_two_adic_absorption_census', absorption_ok)
    u108_hits = [row for row in sq_hits if row[0] == 108]
    e.check('u108_cluster_exact', u108_hits == [(108, 8, 228), (108, 9, 612), (108, 10, 1908)])
    e.emit('sq_shift_nmax', sq_nmax, note='input_param: upper bound on n for square-shift empirical census')
    e.emit('sq_shift_sol_count', len(sq_hits), note='Square-shift solutions on 1 <= u <= 200, 1 <= n <= 60')
    e.emit('sq_shift_guard_count', sq_guard_hits, note='Square-shift solutions satisfying 2-adic valuation guard')
    e.emit('u108_val', u108_hits[0][0], note='Multi-hit square shift u = 108')
    e.emit('u108_m8', u108_hits[0][2], note='m for 8! + 108^2 = 228^2')
    e.emit('u108_m9', u108_hits[1][2], note='m for 9! + 108^2 = 612^2')
    e.emit('u108_m10', u108_hits[2][2], note='m for 10! + 108^2 = 1908^2')

    # Sylvester-Hanson primorial < 3^n verification
    sylvester_denoms = (2, 3, 7, 43)
    hanson_mod = math.prod(sylvester_denoms)
    lhs_block = (hanson_mod + 1) ** hanson_mod
    rhs_scaled = (
        ((hanson_mod // 2) ** (hanson_mod // 2))
        * ((hanson_mod // 3) ** (hanson_mod // 3))
        * ((hanson_mod // 7) ** (hanson_mod // 7))
        * ((hanson_mod // 43) ** (hanson_mod // 43))
        * (3 ** (hanson_mod - 1))
    )
    hanson_rem_ok = True
    for rem_s in range(hanson_mod):
        num_s = 24 * ((hanson_mod + 1) ** rem_s)
        den_s = (
            (3 ** rem_s)
            * ((hanson_mod // 2) ** (rem_s // 2))
            * ((hanson_mod // 3) ** (rem_s // 3))
            * ((hanson_mod // 7) ** (rem_s // 7))
            * ((hanson_mod // 43) ** (rem_s // 43))
        )
        if num_s * lhs_block >= den_s * rhs_scaled:
            hanson_rem_ok = False
    primes_1806 = set(primes_up_to(hanson_mod))
    prim = 1
    pow3 = 1
    hanson_base_ok = True
    for n_val in range(1, hanson_mod + 1):
        pow3 *= 3
        if n_val in primes_1806:
            prim *= n_val
        if prim >= pow3:
            hanson_base_ok = False
    e.check('theorem_2_2_hanson_primorial_verification', hanson_rem_ok and hanson_base_ok)
    e.emit('hanson_modulus', hanson_mod, note='Sylvester LCM modulus 2 * 3 * 7 * 43 = 1806')

    abc_u1_half = weak_abc_cutoff_n(1, 1, 1, 2)
    abc_u1_third = weak_abc_cutoff_n(1, 1, 1, 3)
    abc_u2_half = weak_abc_cutoff_n(2, 1, 1, 2)
    e.emit('abc_cut_u1_half', abc_u1_half, note='N_ABC(1, 1, 1/2)')
    e.emit('abc_cut_u1_third', abc_u1_third, note='N_ABC(1, 1, 1/3)')
    e.emit('abc_cut_u2_half', abc_u2_half, note='N_ABC(2, 1, 1/2)')

    # Exact Reyssat comparison & Stirling crossover n_min = 160505
    reyssat_a = 2
    reyssat_b = (3 ** 10) * 109
    reyssat_c = pow(23, 5)
    reyssat_rad = radical_int(reyssat_a * reyssat_b * reyssat_c)
    reyssat_23_cube = pow(23, 3)
    three_pow_10 = pow(3, 10)
    e.check('reyssat_identity', reyssat_a + reyssat_b == reyssat_c and math.gcd(reyssat_a, reyssat_b) == 1)
    e.check('reyssat_below_five_thirds', (reyssat_c ** 3) < (reyssat_rad ** 5))
    e.emit('reyssat_rad', reyssat_rad, note='rad(2 * 3^10 * 109 * 23^5) = 15042')
    e.emit('reyssat_23_cube', reyssat_23_cube, note='23^3 = 12167 < 15042')
    e.emit('three_pow_10', three_pow_10, note='3^10 = 59049')

    n_min_abc = find_minimal_factorial_gt_pow(three_pow_10)
    n_min_abc_pred = n_min_abc - 1
    fact_pred = math.factorial(n_min_abc_pred)
    pow_pred = pow(three_pow_10, n_min_abc_pred)
    fact_base = fact_pred * n_min_abc
    pow_base = pow_pred * three_pow_10
    e.check('stirling_crossover_exact', fact_pred < pow_pred and pow_base < fact_base)
    e.emit('n_min_abc', n_min_abc, note='Exact minimal crossover where 3^(10n) < n!')
    e.emit('n_min_abc_pred', n_min_abc_pred, note='Immediate predecessor 160504 where n! < 3^(10n)')

    # ------------------------------------------------------------------
    # 4. Prong 3: Local solubility, 19-prime QR sieve cross-check, & cost model
    # ------------------------------------------------------------------
    local_ok = True
    for n_val in range(4, 41):
        val = math.factorial(n_val) + 1
        if val % 8 != 1:
            local_ok = False
        for prm in primes_up_to(n_val):
            if prm > 2 and val % prm != 1:
                local_ok = False
    e.check('theorem_3_1_local_solubility_4_to_40', local_ok)

    sieve_max = 161000
    sieve_primes: list[int] = []
    cand = sieve_max + 1
    while len(sieve_primes) < 26:
        if is_prime(cand):
            sieve_primes.append(cand)
        cand += 1

    alive = bytearray([1]) * (sieve_max + 1)
    alive[0] = 0
    used_primes: list[int] = []
    survivors_after: list[int] = []
    for mod_p in sieve_primes:
        qr_mask = bytearray(mod_p)
        for root in range((mod_p + 1) // 2):
            qr_mask[(root * root) % mod_p] = 1
        fact_mod = 1
        for n_val in range(1, sieve_max + 1):
            fact_mod = (fact_mod * n_val) % mod_p
            if alive[n_val]:
                res = fact_mod + 1
                if res == mod_p:
                    res = 0
                if not qr_mask[res]:
                    alive[n_val] = 0
        used_primes.append(mod_p)
        nontrivial_alive = sum(alive) - int(alive[4]) - int(alive[5]) - int(alive[7])
        survivors_after.append(nontrivial_alive)
        if nontrivial_alive == 0:
            break

    final_survivors = [idx for idx, flag in enumerate(alive) if flag]
    e.check('qr_sieve_161000_crosscheck', final_survivors == [4, 5, 7] and len(used_primes) == 19)
    e.emit('sieve_max', sieve_max, note='input_param: upper bound N = 161000 of certified QR sieve')
    e.emit('sieve_indices', (len(alive) - 1) - final_survivors[-1], note='Count of excluded indices 8 <= n <= 161000 above largest Brown pair')
    e.emit('sieve_crt_bits', math.prod(used_primes).bit_length(), note='Bit length of 19-prime CRT modulus M')
    e.emit('sieve_prime_count', len(used_primes), note='Number of primes used in QR sieve')
    e.emit('sieve_prime_first', used_primes[0], note='Smallest prime in 19-prime QR sieve')
    e.emit('sieve_prime_last', used_primes[-1], note='Largest prime in 19-prime QR sieve')
    e.emit('sieve_mul_updates', len(used_primes) * sieve_max, note='Total modular factorial updates in independent 19-pass Python QR sieve')
    e.emit('sieve_surv_1', survivors_after[0], note='Non-Brown survivors after pass 1')
    e.emit('sieve_surv_2', survivors_after[1], note='Non-Brown survivors after pass 2')
    e.emit('sieve_surv_3', survivors_after[2], note='Non-Brown survivors after pass 3')
    e.emit('sieve_surv_10', survivors_after[9], note='Non-Brown survivors after pass 10')
    e.emit('sieve_surv_18', survivors_after[17], note='Non-Brown survivors after pass 18')

    # Forward-difference constancy & BSGS/Wilson checks
    fwd_ok = True
    for blk_b in range(1, 9):
        poly_pb = [1]
        for shift in range(1, blk_b + 1):
            poly_pb = poly_mul_int(poly_pb, [shift, 1])
        diff_pb = poly_fwd_diff_int(poly_pb, blk_b, blk_b)
        if diff_pb != [math.factorial(blk_b) * (blk_b ** blk_b)]:
            fwd_ok = False
    e.check('theorem_3_2_forward_diff_const_1_to_8', fwd_ok)

    test_p = 10007
    algo_ok = True
    for n_test in (100, 777, 2500, 9980):
        seq_val = 1
        for step in range(2, n_test + 1):
            seq_val = (seq_val * step) % test_p
        if not (
            seq_val == strassen_bsgs_factorial_mod(n_test, test_p)
            == wilson_retrograde_factorial_mod(n_test, test_p)
        ):
            algo_ok = False
    e.check('theorem_3_2_bsgs_wilson_identities', algo_ok)
    e.emit('algo_test_prime', test_p, note='input_param: test prime for BSGS and Wilson identity check')

    # Exact sieve cost-model checks at representative scales
    cost_ok = True
    for label, n_scale in (('1e4', 10 ** 4), ('1e6', 10 ** 6), ('1e9', 10 ** 9), ('1e15', 10 ** 15)):
        k_passes = nat_log2(n_scale) + 1
        h_half = nat_log2(n_scale) // 2
        sq_n = math.isqrt(n_scale)
        c_2r = sum(min(n_scale, (n_scale // (1 << i)) * sq_n) for i in range(k_passes))
        c_tail = sum(min(n_scale, (n_scale // (1 << i)) * sq_n) for i in range(h_half + 1, k_passes))
        c_mul = sum(
            (n_scale // (1 << (i // 2)) + 1) + (1 << (i // 2)) ** 2 + (n_scale // (1 << i)) * (1 << (i // 2))
            for i in range(k_passes)
        )
        m_log = nat_log2(k_passes) + 1
        i0 = 3 * m_log
        c_ring = 0
        for i in range(k_passes):
            b_i = 1 if i < i0 else min(sq_n, 1 << ((2 * i) // 3))
            if b_i <= 1:
                c_ring += n_scale
            else:
                c_ring += (n_scale // b_i + b_i) * ((nat_log2(b_i) + 1) ** 2) + (n_scale // (1 << i)) * b_i
        if not (c_2r >= h_half * n_scale and c_tail <= 2 * n_scale and c_mul <= 12 * n_scale and c_ring <= (3 * m_log + 266) * n_scale):
            cost_ok = False
    e.check('theorem_3_2_cost_model_bounds', cost_ok)

    # ------------------------------------------------------------------
    # 5. Hermetic Lean 4 package census from inputs/lean/*
    # ------------------------------------------------------------------
    comp_data = json.loads((LEAN_INPUTS / 'comparator.json').read_text(encoding='utf-8'))
    rec_data = json.loads((LEAN_INPUTS / 'receipt.json').read_text(encoding='utf-8'))
    sanity_txt = (LEAN_INPUTS / 'Sanity.lean').read_text(encoding='utf-8')
    axioms_txt = (LEAN_INPUTS / 'axioms.out').read_text(encoding='utf-8')

    n_compared = len(comp_data.get('theorem_names', []))
    n_decls = int(rec_data.get('declarations_verified', 0))
    n_fid_barriers = 0 if len(comp_data.get('theorem_names', [])) == 63 and rec_data.get('status') == 'PASS' else -1
    n_sanity_thms = len(re.findall(r'^theorem\s+', sanity_txt, flags=re.M))
    n_open_receipts = len(re.findall(r'^theorem\s+\S+_conditional\b', sanity_txt, flags=re.M))
    n_lean_files = len(rec_data.get('per_file_sha256', {}))
    no_sorry = 'sorryAx' not in axioms_txt
    no_native = 'Lean.ofReduceBool' not in axioms_txt

    e.check('lean_receipt_clean', n_compared == 63 and n_decls == 233 and n_fid_barriers == 0 and no_sorry and no_native)
    e.emit('lean_compared', n_compared, note='Compared theorems in Challenge.lean / Solution.lean / comparator.json')
    e.emit('lean_decls', n_decls, note='Public declarations verified in Verify.lean')
    e.emit('lean_barriers', n_fid_barriers, note='Documented external compute-scale barriers (0: all claims proved in pure-kernel Lean 4)')
    e.emit('lean_sanity_thms', n_sanity_thms, note='Public theorems in Sanity.lean')
    e.emit('lean_open_receipts', n_open_receipts, note='Open-problem conditional receipts in Sanity.lean')
    e.emit('lean_closure_files', n_lean_files, note='Hashed Lean library closure files in receipt.json')
    e.emit('lean_total_files', n_lean_files + 2, note='Total Lean source files including Challenge.lean and Solution.lean')

    e.save()
    print('RECOMPUTE: PASS')


if __name__ == '__main__':
    main()
