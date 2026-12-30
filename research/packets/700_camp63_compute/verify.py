#!/usr/bin/env python3
"""Deterministic Gate-0 verifier for Erdős #700(iii).

All pass/fail checks use exact integer or rational (fractions.Fraction) arithmetic.
Logarithmic ratios are approximate. CRT bounds are rounded upward.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

VIOLATION_EXIT_CODE = 10


class VerificationViolation(Exception):
    """Raised when an exact mathematical check fails."""


def fail(tag: str, detail: str) -> None:
    print(f"VIOLATION: [{tag}] {detail}")
    raise VerificationViolation(f"[{tag}] {detail}")


def factorize(n: int) -> list[tuple[int, int]]:
    fac: list[tuple[int, int]] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            fac.append((d, e))
        d = 3 if d == 2 else d + 2
    if x > 1:
        fac.append((x, 1))
    return fac


def base_p_digits(x: int, p: int) -> list[int]:
    if x == 0:
        return [0]
    out: list[int] = []
    while x > 0:
        out.append(x % p)
        x //= p
    return out


def carries_capped(k: int, m: int, p: int, cap: int) -> int:
    carries = 0
    carry = 0
    while (k > 0 or carry > 0) and carries < cap:
        s = (k % p) + (m % p) + carry
        if s >= p:
            carry = 1
            carries += 1
        else:
            carry = 0
        k //= p
        m //= p
    return carries


def saved_kummer(n: int, k: int, fac: list[tuple[int, int]]) -> int:
    m = n - k
    s = 1
    for p, e in fac:
        if k % p != 0:
            continue
        c = carries_capped(k, m, p, e)
        rem = e - c
        if rem > 0:
            s *= p ** rem
    return s


def gen_divisors_with_req(
    fac: list[tuple[int, int]], limit: int
) -> list[tuple[int, bool, list[tuple[int, int]]]]:
    out: list[tuple[int, bool, list[tuple[int, int]]]] = []

    def rec(
        idx: int, cur_d: int, is_unitary: bool, req: list[tuple[int, int]]
    ) -> None:
        if idx == len(fac):
            if 2 <= cur_d <= limit:
                out.append((cur_d, is_unitary, list(req)))
            return
        p, e = fac[idx]
        rec(idx + 1, cur_d, is_unitary, req)
        pw = 1
        for a in range(1, e + 1):
            pw *= p
            if cur_d * pw > limit:
                break
            req.append((p, e - a))
            rec(idx + 1, cur_d * pw, is_unitary and (a == e), req)
            req.pop()

    rec(0, 1, True, [])
    out.sort(key=lambda item: item[0], reverse=True)
    return out


def exact_s_fast(n: int, fac: list[tuple[int, int]]) -> tuple[int, int]:
    half = n // 2
    divs = gen_divisors_with_req(fac, half)
    best_s = 1
    best_k = 2
    for d, _, req in divs:
        m = n - d
        ok = True
        for p, allowed in req:
            if carries_capped(d, m, p, allowed + 1) > allowed:
                ok = False
                break
        if ok:
            best_s = d
            best_k = d
            break
    for d, _, req in divs:
        if d <= best_s:
            break
        max_t = half // d
        for t in range(2, max_t + 1):
            k = d * t
            m = n - k
            ok = True
            for p, allowed in req:
                if carries_capped(k, m, p, allowed + 1) > allowed:
                    ok = False
                    break
            if ok:
                return d, k
    return best_s, best_k


def exact_s_bruteforce(n: int, fac: list[tuple[int, int]]) -> tuple[int, int]:
    best_s = 1
    best_k = 2
    for k in range(2, n // 2 + 1):
        s = saved_kummer(n, k, fac)
        if s > best_s:
            best_s = s
            best_k = k
    return best_s, best_k


def check_c1_kummer_and_identity(max_n: int) -> dict[str, int]:
    composites = 0
    pairs_checked = 0
    for n in range(4, max_n + 1):
        fac = factorize(n)
        if len(fac) == 1 and fac[0][1] == 1:
            continue
        composites += 1
        bf_s, bf_k = exact_s_bruteforce(n, fac)
        fast_s, fast_k = exact_s_fast(n, fac)
        if bf_s != fast_s or bf_k != fast_k:
            fail(
                "C1_FAST_MISMATCH",
                f"n={n}: brute=({bf_s},{bf_k}) vs fast=({fast_s},{fast_k})",
            )
        for k in range(2, n // 2 + 1):
            pairs_checked += 1
            s_kum = saved_kummer(n, k, fac)
            g_comb = math.gcd(n, math.comb(n, k))
            s_direct = n // g_comb
            if s_kum != s_direct:
                fail(
                    "C1_KUMMER_MISMATCH",
                    f"n={n}, k={k}: kummer={s_kum} vs direct={s_direct}",
                )
            if math.gcd(n, k) % s_kum != 0:
                fail(
                    "C1_DIVISIBILITY",
                    f"n={n}, k={k}: s={s_kum} does not divide gcd(n,k)={math.gcd(n, k)}",
                )
    return {
        "C1_MAX_N": max_n,
        "C1_COMPOSITES": composites,
        "C1_PAIRS_CHECKED": pairs_checked,
    }


def check_c2_extremal_and_partial(
    expected_172550_s: int, expected_147407_s: int
) -> dict[str, int | str]:
    fac_172550 = factorize(172550)
    s_172550, k_172550 = exact_s_fast(172550, fac_172550)
    if s_172550 != expected_172550_s or k_172550 != 29:
        fail(
            "C2_EXTREMAL_172550",
            f"expected s={expected_172550_s}, k*=29; got s={s_172550}, k*={k_172550}",
        )

    fac_147407 = factorize(147407)
    s_147407, k_147407 = exact_s_fast(147407, fac_147407)
    if s_147407 != expected_147407_s or k_147407 != 29:
        fail(
            "C2_EXTREMAL_147407",
            f"expected s={expected_147407_s}, k*=29; got s={s_147407}, k*={k_147407}",
        )

    # Partial prime-power saving checks
    fac_45 = factorize(45)
    s_45, k_45 = exact_s_fast(45, fac_45)
    if s_45 != 15 or k_45 != 15:
        fail("C2_PARTIAL_45", f"expected (15,15), got ({s_45},{k_45})")

    fac_349696 = factorize(349696)
    s_349696 = saved_kummer(349696, 87424, fac_349696)
    if s_349696 != 87424 or s_349696 // 683 != 128:
        fail("C2_PARTIAL_349696", f"expected 87424 (128x683), got {s_349696}")

    fac_5548950 = factorize(5548950)
    s_5548950 = saved_kummer(5548950, 33300, fac_5548950)
    if s_5548950 != 90:
        fail("C2_PARTIAL_5548950", f"expected 90, got {s_5548950}")

    ln_172550 = math.log(172550.0)
    return {
        "C2_WORST_N": 172550,
        "C2_WORST_S": s_172550,
        "C2_WORST_F": 172550 // s_172550,
        "C2_WORST_S_OVER_LOG2_6DP": f"{s_172550 / (ln_172550 ** 2):.6f}",
        "C2_WORST_LOG_RATIO_6DP": f"{math.log(s_172550) / ln_172550:.6f}",
        "C2_SECOND_N": 147407,
        "C2_SECOND_S": s_147407,
        "C2_PARTIAL_N": 349696,
        "C2_PARTIAL_S": s_349696,
        "C2_PARTIAL_GAIN": s_349696 // 683,
    }


def check_c3_ppsp_and_giuga() -> dict[str, int | str]:
    ppsp_cases = [
        (42, [(2, 1), (3, 1), (7, 1)], 7, 7),
        (1806, [(2, 1), (3, 1), (7, 1), (43, 1)], 258, 258),
        (47058, [(2, 1), (3, 1), (11, 1), (23, 1), (31, 1)], 1426, 1426),
        (
            2214502422,
            [(2, 1), (3, 1), (11, 1), (23, 1), (31, 1), (47059, 1)],
            3247071,
            405883875,
        ),
        (
            52495396602,
            [(2, 1), (3, 1), (11, 1), (17, 1), (101, 1), (149, 1), (3109, 1)],
            46787341,
            46787341,
        ),
    ]
    for n, fac, exp_s, k_wit in ppsp_cases:
        if factorize(n) != fac:
            fail("C3_PPSP_FACTORS", f"incorrect factors for n={n}")
        for p, _ in fac:
            if (n // p) % p != p - 1:
                fail("C3_PPSP_SIGN", f"n={n}, p={p}: (n/p)%p != p-1")
        got_s = saved_kummer(n, k_wit, fac)
        if got_s != exp_s or not (2 <= k_wit <= n // 2):
            fail("C3_PPSP_WIT", f"n={n}, k={k_wit}: got s={got_s}, exp={exp_s}")

    giuga_cases = [
        (30, [(2, 1), (3, 1), (5, 1)], 1, 5, 5),
        (858, [(2, 1), (3, 1), (11, 1), (13, 1)], 1, 26, 338),
        (1722, [(2, 1), (3, 1), (7, 1), (41, 1)], 2, 41, 41),
        (66198, [(2, 1), (3, 1), (11, 1), (17, 1), (59, 1)], 0, 187, 31229),
        (
            2214408306,
            [(2, 1), (3, 1), (11, 1), (23, 1), (31, 1), (47057, 1)],
            1,
            47057,
            47057,
        ),
        (
            24423128562,
            [(2, 1), (3, 1), (7, 1), (43, 1), (3041, 1), (4447, 1)],
            2,
            8894,
            59331874,
        ),
        (
            432749205173838,
            [(2, 1), (3, 1), (7, 1), (59, 1), (163, 1), (1381, 1), (775807, 1)],
            0,
            775807,
            775807,
        ),
        (
            14737133470010574,
            [(2, 1), (3, 1), (7, 1), (71, 1), (103, 1), (67213, 1), (713863, 1)],
            0,
            713863,
            713863,
        ),
    ]
    pass_counts: list[int] = []
    for n, fac, exp_pass_p2, exp_s, k_wit in giuga_cases:
        if factorize(n) != fac:
            fail("C3_GIUGA_FACTORS", f"incorrect factors for n={n}")
        pass_p2 = 0
        for p, _ in fac:
            q = n // p
            if q % p != 1:
                fail("C3_GIUGA_SIGN", f"n={n}, p={p}: (n/p)%p != 1")
            if q % (p * p) == 1:
                pass_p2 += 1
        if pass_p2 != exp_pass_p2:
            fail(
                "C3_GIUGA_P2_COUNT",
                f"n={n}: pass_p2={pass_p2} vs expected {exp_pass_p2}",
            )
        if pass_p2 >= len(fac):
            fail("C3_GIUGA_ALL_P2", f"n={n} passed all primes mod p^2")
        got_s = saved_kummer(n, k_wit, fac)
        if got_s != exp_s or not (2 <= k_wit <= n // 2):
            fail("C3_GIUGA_WIT", f"n={n}, k={k_wit}: got s={got_s}, exp={exp_s}")
        pass_counts.append(pass_p2)

    return {
        "C3_PPSP_COUNT": len(ppsp_cases),
        "C3_PPSP_MAX_S": 46787341,
        "C3_GIUGA_COUNT": len(giuga_cases),
        "C3_GIUGA_P2_PASS_COUNTS": ",".join(str(x) for x in pass_counts),
        "C3_GIUGA_24B_S": 8894,
    }


def check_c4_smooth_shift_and_primorials() -> dict[str, int]:
    # 1. Digit-window shift witness: n = 1,029,659,400
    n_shift = 1029659400
    fac_shift = [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1)]
    k_shift = 55214950
    if factorize(n_shift) != fac_shift:
        fail("C4_SHIFT_PROD", "factorization mismatch for 1029659400")
    d19_n = base_p_digits(n_shift, 19)
    d19_k = base_p_digits(k_shift, 19)
    if d19_n[:4] != [0, 2, 0, 18] or d19_k[:4] != [0, 0, 0, 13]:
        fail("C4_SHIFT_DIGITS", f"base-19 prefix mismatch: n={d19_n[:4]}, k={d19_k[:4]}")
    if k_shift % (19 ** 3) != 0:
        fail("C4_SHIFT_DIV", "19^3 does not divide k_shift")
    s_shift = saved_kummer(n_shift, k_shift, fac_shift)
    if s_shift != 437 or not 2 <= k_shift <= n_shift // 2:
        fail("C4_SHIFT_SAVED", f"expected 437, got {s_shift}")

    # 2. Large-index witness: n = 10,174,386,950
    n_sa = 10174386950
    fac_sa = [(2, 1), (5, 2), (7, 2), (13, 1), (17, 1), (19, 1), (23, 1), (43, 1)]
    k_sa = 3959073825
    if factorize(n_sa) != fac_sa:
        fail("C4_SA_PROD", "factorization mismatch for 10174386950")
    s_sa = saved_kummer(n_sa, k_sa, fac_sa)
    if s_sa != 1225 or not 2 <= k_sa <= n_sa // 2:
        fail("C4_SA_SAVED", f"expected 1225, got {s_sa}")

    # 3. Primorial witnesses P_10#, P_15#, P_30#
    primes_30 = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
        31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    ]
    if primes_30 != [p for p in range(2, 114) if factorize(p) == [(p, 1)]]:
        fail("C4_PRIMES", "incorrect primorial bases")
    primorial_wits = [
        (10, 44863, 134589),
        (15, 776581, 11648715),
        (30, 60108019, 1142052361),
    ]
    for m_idx, exp_s, k_wit in primorial_wits:
        ps = primes_30[:m_idx]
        n_p = math.prod(ps)
        fac_p = [(p, 1) for p in ps]
        got_s = saved_kummer(n_p, k_wit, fac_p)
        if got_s != exp_s or not (2 <= k_wit <= n_p // 2):
            fail("C4_PRIMORIAL", f"P_{m_idx}#: got s={got_s}, exp={exp_s}")

    return {
        "C4_SHIFT_N": n_shift,
        "C4_SHIFT_S": s_shift,
        "C4_SA_N": n_sa,
        "C4_SA_S": s_sa,
        "C4_P10_S": 44863,
        "C4_P15_S": 776581,
        "C4_P30_S": 60108019,
    }


def upper_decimal(value: Fraction) -> str:
    units = math.ceil(value * 10**6)
    return f"{units // 10**6}.{units % 10**6:06d}"


def check_c5_crt_m1_m2_impossibility(
    tail_cutoff: int, m1_ceiling: Fraction, m2_ceiling: Fraction
) -> dict[str, int | str]:
    # Exact sieve of primes up to tail_cutoff - 1
    is_prime = [True] * tail_cutoff
    is_prime[0] = False
    is_prime[1] = False
    p = 2
    while p * p < tail_cutoff:
        if is_prime[p]:
            for mult in range(p * p, tail_cutoff, p):
                is_prime[mult] = False
        p += 1
    primes = [i for i in range(2, tail_cutoff) if is_prime[i]]

    # Exact rational sum over primes < tail_cutoff plus rigorous integral tail bound
    # sum_{k >= M} 1/k^2 <= sum_{k >= M} 1/(k*(k-1)) = 1/(M - 1).
    tail_bound = Fraction(1, tail_cutoff - 1)
    sum_all_p2 = sum((Fraction(1, pr * pr) for pr in primes), Fraction(0)) + tail_bound
    sum_odd_p2 = (
        sum((Fraction(1, pr * pr) for pr in primes if pr >= 3), Fraction(0))
        + tail_bound
    )
    m2_bound = 4 * sum_odd_p2

    if not (sum_all_p2 < m1_ceiling):
        fail(
            "C5_CRT_M1",
            f"exact upper bound {float(sum_all_p2):.9f} not < {float(m1_ceiling):.9f}",
        )
    if not (m2_bound < m2_ceiling):
        fail(
            "C5_CRT_M2",
            f"exact upper bound {float(m2_bound):.9f} not < {float(m2_ceiling):.9f}",
        )

    return {
        "C5_TAIL_CUTOFF": tail_cutoff,
        "C5_M1_UPPER_6DP": upper_decimal(sum_all_p2),
        "C5_M2_UPPER_6DP": upper_decimal(m2_bound),
    }


def run_all_checks() -> dict[str, int | str]:
    consts: dict[str, int | str] = {}
    c1 = check_c1_kummer_and_identity(200)
    consts.update(c1)
    print(
        f"C1: exact Kummer == direct math.comb and s(n,k)|gcd(n,k) on "
        f"{c1['C1_COMPOSITES']} composites (n <= {c1['C1_MAX_N']}), "
        f"{c1['C1_PAIRS_CHECKED']} (n,k) pairs  OK"
    )

    c2 = check_c2_extremal_and_partial(29, 29)
    consts.update(c2)
    print(
        f"C2: extremal n={c2['C2_WORST_N']} exact s={c2['C2_WORST_S']} "
        f"(s/(log n)^2={c2['C2_WORST_S_OVER_LOG2_6DP']}, log(s)/log(n)={c2['C2_WORST_LOG_RATIO_6DP']}), "
        f"n={c2['C2_SECOND_N']} exact s={c2['C2_SECOND_S']}, "
        f"partial-saving witness n={c2['C2_PARTIAL_N']} s={c2['C2_PARTIAL_S']} "
        f"({c2['C2_PARTIAL_GAIN']}x unitary)  OK"
    )

    c3 = check_c3_ppsp_and_giuga()
    consts.update(c3)
    print(
        f"C3: witnesses for {c3['C3_PPSP_COUNT']} PPSPs (max s={c3['C3_PPSP_MAX_S']}) and "
        f"{c3['C3_GIUGA_COUNT']} Giuga numbers (mod p^2 pass counts=[{c3['C3_GIUGA_P2_PASS_COUNTS']}], "
        f"24423128562 s={c3['C3_GIUGA_24B_S']})  OK"
    )

    c4 = check_c4_smooth_shift_and_primorials()
    consts.update(c4)
    print(
        f"C4: witnesses for digit-shift n={c4['C4_SHIFT_N']} s={c4['C4_SHIFT_S']} (19^3|k), "
        f"large index at n={c4['C4_SA_N']} s={c4['C4_SA_S']}, "
        f"primorials P10#={c4['C4_P10_S']}, P15#={c4['C4_P15_S']}, P30#={c4['C4_P30_S']}  OK"
    )

    c5 = check_c5_crt_m1_m2_impossibility(1000, Fraction(1, 1), Fraction(1, 1))
    consts.update(c5)
    print(
        f"C5: exact rational CRT impossibility (cutoff M={c5['C5_TAIL_CUTOFF']}): "
        f"m=1 sum_p 1/p^2 <= {c5['C5_M1_UPPER_6DP']} < 1, "
        f"m=2 4*sum_{{p>=3}} 1/p^2 <= {c5['C5_M2_UPPER_6DP']} < 1  OK"
    )
    return consts


def run_self_test(mode: str) -> int:
    if mode == "planted_extremal":
        try:
            check_c2_extremal_and_partial(30, 29)
        except VerificationViolation:
            return VIOLATION_EXIT_CODE
        print("SELF_TEST_UNEXPECTED_PASS: planted_extremal did not fail")
        return 1

    if mode == "planted_crt":
        try:
            check_c5_crt_m1_m2_impossibility(1000, Fraction(1, 1), Fraction(3, 4))
        except VerificationViolation:
            return VIOLATION_EXIT_CODE
        print("SELF_TEST_UNEXPECTED_PASS: planted_crt did not fail")
        return 1

    if mode == "control":
        try:
            check_c2_extremal_and_partial(29, 29)
            check_c5_crt_m1_m2_impossibility(1000, Fraction(1, 1), Fraction(1, 1))
        except VerificationViolation:
            return VIOLATION_EXIT_CODE
        print("CONTROL_OK")
        return 0

    # Default --self-test runs both planted violations (must catch VerificationViolation)
    # and the restored positive control (must pass with CONTROL_OK).
    planted_caught = 0
    for label, fn in [
        ("planted_extremal", lambda: check_c2_extremal_and_partial(30, 29)),
        (
            "planted_crt",
            lambda: check_c5_crt_m1_m2_impossibility(
                1000, Fraction(1, 1), Fraction(3, 4)
            ),
        ),
    ]:
        try:
            fn()
            print(f"SELF_TEST_ERROR: {label} unexpectedly passed")
            return 1
        except VerificationViolation:
            planted_caught += 1

    if planted_caught != 2:
        return 1

    try:
        check_c2_extremal_and_partial(29, 29)
        check_c5_crt_m1_m2_impossibility(1000, Fraction(1, 1), Fraction(1, 1))
    except VerificationViolation:
        return VIOLATION_EXIT_CODE
    print("CONTROL_OK")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Gate-0 deterministic verifier for Erdős #700(iii)."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run direction-aware planted violation and positive control checks.",
    )
    parser.add_argument(
        "--self-test-case",
        choices=["planted_extremal", "planted_crt", "control"],
        default=None,
        help="Run a single self-test case (exits 10 on planted violation, 0 on control).",
    )
    parser.add_argument(
        "--write-constants",
        type=str,
        default=None,
        help="Write constants.json with script SHA-256 to this path.",
    )
    args = parser.parse_args()

    if args.self_test_case is not None:
        return run_self_test(args.self_test_case)
    if args.self_test:
        return run_self_test("all")

    try:
        consts = run_all_checks()
    except VerificationViolation:
        return VIOLATION_EXIT_CODE

    if args.write_constants is not None:
        script_path = Path(__file__).resolve()
        sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
        payload = {
            "constants": dict(sorted(consts.items())),
            "script": script_path.name,
            "script_sha256": sha,
        }
        Path(args.write_constants).write_text(
            json.dumps(payload, indent=1, sort_keys=True) + "\n", encoding="utf-8"
        )

    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
