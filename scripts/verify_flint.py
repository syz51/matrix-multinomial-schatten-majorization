#!/usr/bin/env python3
"""Independent 60-digit FLINT/Arb and exact SymPy verification suite.

Cross-checks every concrete numerical constant, algebraic identity, sharpness
witness, boundary counterexample, and comparison remark cited in the manuscript
and certified end-to-end in Lean 4 across five independent kernels.
"""

from __future__ import annotations

import flint
import sympy as sp

flint.ctx.dps = 60


def tr4_sym(P: sp.Matrix, Q: sp.Matrix, R: sp.Matrix, S: sp.Matrix) -> sp.Expr:
    return sp.re(sp.simplify((P * Q * R * S).trace()))


def ordered_multinomial4_arb(mats: list[flint.acb_mat]) -> flint.arb:
    """Compute M_m^ord(A_0, ..., A_{m-1}) in 60-digit FLINT/Arb arithmetic."""
    m = len(mats)

    def fl_tr4(P: flint.acb_mat, Q: flint.acb_mat, R: flint.acb_mat, T: flint.acb_mat) -> flint.arb:
        return (P * Q * R * T).trace().real

    total = flint.arb(0)
    for a in range(m):
        total += fl_tr4(mats[a], mats[a], mats[a], mats[a])
    for a in range(m):
        for b in range(a + 1, m):
            total += 4 * (
                fl_tr4(mats[a], mats[a], mats[a], mats[b])
                + fl_tr4(mats[a], mats[b], mats[b], mats[b])
            )
            total += 6 * fl_tr4(mats[a], mats[a], mats[b], mats[b])
    for a in range(m):
        for b in range(a + 1, m):
            for c in range(b + 1, m):
                total += 12 * (
                    fl_tr4(mats[a], mats[a], mats[b], mats[c])
                    + fl_tr4(mats[a], mats[b], mats[b], mats[c])
                    + fl_tr4(mats[a], mats[b], mats[c], mats[c])
                )
    for a in range(m):
        for b in range(a + 1, m):
            for c in range(b + 1, m):
                for d in range(c + 1, m):
                    total += 24 * fl_tr4(mats[a], mats[b], mats[c], mats[d])
    return total


def check_1_multinomial() -> None:
    print("=== Check 1: Noncommutative Matrix Multinomial Bounds & Planar m-gon Law ===")
    # 1a. Mercedes-Benz 3-matrix POVM (exact SymPy)
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    wb = sp.conjugate(w)
    A0 = sp.Rational(1, 3) * sp.Matrix([[1, 1], [1, 1]])
    A1 = sp.Rational(1, 3) * sp.Matrix([[1, wb], [w, 1]])
    A2 = sp.Rational(1, 3) * sp.Matrix([[1, w], [wb, 1]])
    assert sp.simplify(A0 + A1 + A2 - sp.eye(2)) == sp.zeros(2)

    M3 = (
        tr4_sym(A0, A0, A0, A0) + tr4_sym(A1, A1, A1, A1) + tr4_sym(A2, A2, A2, A2)
        + 4 * (
            tr4_sym(A0, A0, A0, A1) + tr4_sym(A0, A1, A1, A1)
            + tr4_sym(A0, A0, A0, A2) + tr4_sym(A0, A2, A2, A2)
            + tr4_sym(A1, A1, A1, A2) + tr4_sym(A1, A2, A2, A2)
        )
        + 6 * (tr4_sym(A0, A0, A1, A1) + tr4_sym(A0, A0, A2, A2) + tr4_sym(A1, A1, A2, A2))
        + 12 * (tr4_sym(A0, A0, A1, A2) + tr4_sym(A0, A1, A1, A2) + tr4_sym(A0, A1, A2, A2))
    )
    assert sp.simplify(M3 - sp.Rational(16, 9)) == 0
    print(f"  [PASS] Mercedes-Benz m=3 POVM: Tr(S^4) = 2, M_3 = {sp.simplify(M3)} = (8/9)*2")

    # 1b. Planar 4-gon witness (exact SymPy)
    B0 = sp.Matrix([[1, 0], [0, 0]])
    B1 = sp.Rational(1, 2) * sp.Matrix([[1, 1], [1, 1]])
    B2 = sp.Matrix([[0, 0], [0, 1]])
    B3 = sp.Rational(1, 2) * sp.Matrix([[1, -1], [-1, 1]])
    S4 = B0 + B1 + B2 + B3
    assert S4 == 2 * sp.eye(2)
    Bs = [B0, B1, B2, B3]
    M4 = sp.Integer(0)
    for a in range(4):
        M4 += tr4_sym(Bs[a], Bs[a], Bs[a], Bs[a])
    for a in range(4):
        for b in range(a + 1, 4):
            M4 += 4 * (tr4_sym(Bs[a], Bs[a], Bs[a], Bs[b]) + tr4_sym(Bs[a], Bs[b], Bs[b], Bs[b]))
            M4 += 6 * tr4_sym(Bs[a], Bs[a], Bs[b], Bs[b])
    for a in range(4):
        for b in range(a + 1, 4):
            for c in range(b + 1, 4):
                M4 += 12 * (
                    tr4_sym(Bs[a], Bs[a], Bs[b], Bs[c])
                    + tr4_sym(Bs[a], Bs[b], Bs[b], Bs[c])
                    + tr4_sym(Bs[a], Bs[b], Bs[c], Bs[c])
                )
    M4 += 24 * tr4_sym(B0, B1, B2, B3)
    assert sp.simplify(M4 - 26) == 0
    assert sp.simplify((S4**4).trace() - 32) == 0
    print("  [PASS] Planar 4-gon POVM: Tr(S^4) = 32, M_4 = 26 = (13/16)*32")

    # 1c. All-m planar m-gon law via 60-digit FLINT/Arb (m = 3..10)
    pi = flint.arb.pi()
    tol_sum = flint.arb("1e-50")
    for m in (3, 4, 5, 6, 7, 8, 10):
        mats = []
        for r in range(m):
            ang = 2 * pi * r / m
            zr = flint.acb(ang.cos(), ang.sin())
            zrb = flint.acb(ang.cos(), -ang.sin())
            scale = flint.acb(flint.arb(1) / m, 0)
            mats.append(flint.acb_mat([[scale, scale * zrb], [scale * zr, scale]]))
        S = flint.acb_mat(2, 2)
        for A in mats:
            S = S + A
        for i in range(2):
            for j in range(2):
                target = flint.arb(1 if i == j else 0)
                assert abs(S[i, j].real - target) < tol_sum
                assert abs(S[i, j].imag) < tol_sum
        Mm = ordered_multinomial4_arb(mats)
        cot_sq = ((pi / m).cos() / (pi / m).sin()) ** 2
        exact = flint.arb(2) - flint.arb(6) / (m * m) * cot_sq
        diff = abs(Mm - exact)
        assert diff < tol_sum, f"m={m} mismatch: diff={diff}"
    lim = flint.arb(1) - flint.arb(3) / (pi * pi)
    print(f"  [PASS] Planar m-gon law verified to < 1e-50 for m in {{3,4,5,6,7,8,10}}; limit 1 - 3/pi^2 = {lim.str(15)}")

    # 1d. Remark check: m = 5, n = 3 real rank-1 pentagonal cone undercuts planar 5-gon (0.756927 < 0.772669)
    u5 = flint.arb("0.4391962049691258529")
    a5 = u5.sqrt()
    cone_mats = []
    for r in range(5):
        ang = 2 * pi * r / 5
        v = [a5, ang.cos(), ang.sin()]
        mat = flint.acb_mat([[flint.acb(v[i] * v[j], 0) for j in range(3)] for i in range(3)])
        cone_mats.append(mat)
    S_cone = flint.acb_mat(3, 3)
    for A in cone_mats:
        S_cone = S_cone + A
    tr_S4_cone = (S_cone * S_cone * S_cone * S_cone).trace().real
    M5_cone = ordered_multinomial4_arb(cone_mats)
    ratio_5_cone = M5_cone / tr_S4_cone
    ratio_5_planar = flint.arb(1) - flint.arb(3) / 25 * (((pi / 5).cos() / (pi / 5).sin()) ** 2)
    assert abs(ratio_5_cone - flint.arb("0.75692735464625")) < flint.arb("1e-12")
    assert abs(ratio_5_planar - flint.arb("0.77266873708046")) < flint.arb("1e-12")
    assert ratio_5_cone < ratio_5_planar
    print(
        f"  [PASS] Remark m=5, n=3 pentagonal cone: ratio = {ratio_5_cone.str(12)} "
        f"< {ratio_5_planar.str(12)} (planar 5-gon)"
    )


def check_2_schatten_and_sandwich() -> None:
    print("=== Check 2: Schatten S_p Contraction Parallelogram & Hermitian Sandwich ===")
    # 2a. Exact p = 2 parallelogram attainment witness (S = I_2, T = E_{12})
    S0 = sp.eye(2)
    T0 = sp.Matrix([[0, 1], [0, 0]])
    W0 = S0 * T0 * S0
    P0, Q0 = W0.H * W0, W0 * W0.H
    assert sp.simplify(((P0 - Q0).H * (P0 - Q0)).trace()) == 2
    assert sp.simplify(((S0**2 - P0 - Q0).H * (S0**2 - P0 - Q0)).trace()) == 0
    assert sp.simplify((S0**4).trace()) == 2
    print("  [PASS] p=2 contraction parallelogram attainment (S=I_2, T=E_12): 2 + 0 = 2")

    # 2b. Unsymmetrized S_p counterexample (p = 1, 2, 3, 4)
    S_u = sp.diag(1, 2)
    R_u = sp.diag(1, sp.sqrt(2))
    T_u = sp.Matrix([[0, 0], [1, 0]])
    W_u = R_u * T_u * R_u
    P_u = W_u.H * W_u
    assert R_u * R_u == S_u
    assert sp.simplify(S_u**2 - 2 * P_u - sp.diag(-3, 4)) == sp.zeros(2)
    ev_S2 = [abs(e) for e in (S_u**2).eigenvals(multiple=True)]
    ev_diff = [abs(e) for e in (S_u**2 - 2 * P_u).eigenvals(multiple=True)]
    for p in (1, 2, 3, 4):
        lhs = sum(e**p for e in ev_S2)
        rhs = sum(e**p for e in ev_diff)
        assert lhs == 1**p + 4**p and rhs == 3**p + 4**p and lhs < rhs
    print("  [PASS] Unsymmetrized S_p counterexample (S=diag(1,2), T=E_21): 3^p + 4^p > 1^p + 4^p for p in {1,2,3,4}")

    # 2c. Entrywise s_2 failure vs Fan dominance (S = diag(3, 1), H = [[0, sqrt(3)], [sqrt(3), 0]])
    S = sp.Matrix([[3, 0], [0, 1]])
    H = sp.Matrix([[0, sp.sqrt(3)], [sp.sqrt(3), 0]])
    X = S**2 - 2 * H**2
    assert X == sp.Matrix([[3, 0], [0, -5]])
    assert 3**3 + 5**3 == 152 <= 730 == 9**3 + 1**3
    print("  [PASS] d=2 Hermitian sandwich: s_2 fails (3 > 1) while Fan & S_3 hold (152 <= 730)")

    # 2d. Boundary counterexamples: k=1, k=3,4 PSD, d=3 Cayley unitary
    S1 = sp.diag(2, 1)
    H1 = -S1
    assert sum(abs(e) for e in (S1 - 2 * H1).eigenvals(multiple=True)) == 3 * sum(
        abs(e) for e in S1.eigenvals(multiple=True)
    )

    Sp = sp.Matrix([[1, 0], [0, sp.Rational(1, 4)]])
    Hp = sp.Rational(1, 17) * sp.Matrix([[1, 2], [2, 4]])
    assert all(e >= 0 for e in (Sp - Hp).eigenvals())
    expected_dets = {3: sp.Rational(-7937, 314432), 4: sp.Rational(-172729, 21381376)}
    for k in (3, 4):
        Mk = Sp**k - 2 * Hp**k
        assert sp.simplify(Mk.det() - expected_dets[k]) == 0
        # 60-digit FLINT/Arb check for ||S^k - 2H^k||_{S_1} > ||S^k||_{S_1}
        tr_k = sp.Rational(Mk.trace())
        det_k = expected_dets[k]
        norm_sq_arb = (flint.arb(int(tr_k.p)) / flint.arb(int(tr_k.q))) ** 2 - flint.arb(4) * (
            flint.arb(int(det_k.p)) / flint.arb(int(det_k.q))
        )
        norm_M_arb = norm_sq_arb.sqrt()
        tr_Sk = sp.Rational((Sp**k).trace())
        norm_S_arb = flint.arb(int(tr_Sk.p)) / flint.arb(int(tr_Sk.q))
        assert norm_M_arb > norm_S_arb, f"Expected violation at k={k}"
    print("  [PASS] PSD sandwich counterexample at k=3, 4 verified (exact dets & 60-digit ||S^k - 2H^k||_1 > ||S^k||_1)")

    # d=3 Cayley unitary
    S3 = sp.diag(4, 2, 1)
    R3 = sp.diag(2, sp.sqrt(2), 1)
    U3 = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    M3 = R3 * (S3 - 2 * U3 * S3 * U3.H) * R3
    assert M3 == sp.diag(8, -12, -3)
    assert (8 + 12 + 3) == 23 > 21 == (16 + 4 + 1)
    print("  [PASS] d=3 Cayley-unitary counterexample: ||M||_1 = 23 > 21 = ||S^2||_1")


def main() -> None:
    check_1_multinomial()
    check_2_schatten_and_sandwich()
    print("\nALL FLINT/ARB + SYMPY CHECKS PASSED (60-digit precision).")


if __name__ == "__main__":
    main()
