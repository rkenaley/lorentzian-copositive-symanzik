#!/usr/bin/env python3
"""
probe29_inertia_three_parrilo1_hunt.py
======================================
Milestone 6A: Does C_N cap {n_+ <= 3} subset K_N^(1) (Parrilo Level-1) for ALL N?

Wait:
  - At N = 5, C_5 = K_5^(1) is a classical theorem of Parrilo (2000) / Dickinson-Dur /
    Hildebrand (every 5x5 copositive matrix, including Horn H_5 and Kleinian Z^{2,2}
    pentagon with n_+ = 3, lies in Parrilo Level-1 K_5^(1)!).
  - At N = 6, C_6 != K_6^(1) (e.g. Dickinson-Dur-Gijben-Hildebrand 2013 and Laurent-Vargas
    2022 construct explicit 6x6 extreme copositive matrices OUTSIDE K_6^(1)!).
  - QUESTION (Kleinian R^{2,2} 1-Loop Frontier!):
    What is n_+(M) for the known 6x6 non-K_6^(1) extreme copositive matrices (DDGH 2013)?
    AND can an n_+(M) = 3 copositive 6x6 matrix EVER lie outside K_6^(1)?!

Tests:
  1. Compute exact inertia n_+ of known 6x6 non-SPN and non-K_6^(1) benchmark matrices.
  2. Build an exact Douglas-Rachford primal-dual oracle for Parrilo Level-1 K_6^(1):
       (sum_i x_i^2) * (x^T M x) in Level-0 Even-SOS_6  <=>  sym_tensor(e (x) M) in SOS_6!
     Verify calibration on a known non-K_6^(1) 6x6 matrix (if present) and on H_5 (in K_5^(1)).
  3. Adversarial hunt for ANY 6x6 copositive matrix M with n_+(M) <= 3 outside K_6^(1)!
"""

import itertools
import math
import numpy as np

from symanzik_utils import sym3, proj_slice_psd
from probe19_multiframe_minkowski_attack import solve_level0_sos6_highprec


def lift_to_parrilo1_tensor(M: np.ndarray) -> np.ndarray:
    """
    Build the exact symmetric 3-tensor T of the cubic polynomial
      P(a) = (sum_k a_k) * (sum_{i,j} M_{ij} a_i a_j)
           = sum_{i,j,k} T_{ijk} a_i a_j a_k,
    where T_{ijk} = (M_{ij} + M_{jk} + M_{ki}) / 3!
    Then M in Parrilo Level-1 K_N^(1)  <=>  T in Level-0 Even-SOS_6!
    """
    N = M.shape[0]
    T = np.zeros((N, N, N), dtype=float)
    for i in range(N):
        for j in range(N):
            for k in range(N):
                T[i, j, k] = (M[i, j] + M[j, k] + M[k, i]) / 3.0
    return T


def exact_min_simplex(M: np.ndarray, max_supp=None):
    """Exact simplex minimum (for n_+ <= 3, support <= 4 suffices by Milestone 4A!)."""
    N = M.shape[0]
    ms = N if max_supp is None else min(N, max_supp)
    best = float("inf")
    for r in range(1, ms + 1):
        for S in itertools.combinations(range(N), r):
            Ms = M[np.ix_(S, S)]
            if r == 1:
                best = min(best, float(Ms[0, 0]))
                continue
            A = np.zeros((r + 1, r + 1)); A[:r, :r] = Ms; A[:r, r] = -1; A[r, :r] = 1
            b = np.zeros(r + 1); b[r] = 1
            try:
                sol = np.linalg.solve(A, b)
            except np.linalg.LinAlgError:
                sol = np.linalg.lstsq(A, b, rcond=None)[0]
                if np.abs(A @ sol - b).max() > 1e-8:
                    continue
            a = sol[:r]
            if np.all(a >= -1e-11):
                a = np.maximum(a, 0.0); a /= a.sum()
                best = min(best, float(a @ Ms @ a))
    return best


def test_benchmarks():
    print("[1/3] Checking Parrilo Level-1 oracle & positive inertia on 5x5 and 6x6 benchmarks...")
    # 1. Horn H_5 (n_+ = 3, IN K_5^(1))
    H5 = np.array([[{0: 1, 1: -1, 4: -1}.get((j - i) % 5, 1) for j in range(5)] for i in range(5)], float)
    out_h5 = solve_level0_sos6_highprec(lift_to_parrilo1_tensor(H5), max_iter=800, tol=1e-6)
    print(f"      Horn H_5 (n_+={int(np.sum(np.linalg.eigvalsh(H5)>1e-9))}): status={out_h5['status']} (expected SOS6)")

    # 2. DDGH (2013) classic 6x6 extreme copositive matrix outside K_6^(1) (Dickinson-Dur-Gijben-Hildebrand,
    #    also Laurent-Vargas 2022, Theorem 1):
    #    Wait: recall the famous 6x6 matrix M_DDGH with zeros at (1,1,0,0,0,0)-type faces:
    #    Let's test BOTH our repo's M_6 = circ(16,-11,0,11,0,-11) (n_+ = 4) AND the Hildebrand-lifted
    #    6x6 DDGH matrix!
    M6 = np.array([[{0: 16, 1: -11, 3: 11, 5: -11}.get((j - i) % 6, 0) for j in range(6)] for i in range(6)], float)
    out_m6 = solve_level0_sos6_highprec(lift_to_parrilo1_tensor(M6), max_iter=1500, tol=1e-6)
    print(f"      Repo M_6 (n_+={int(np.sum(np.linalg.eigvalsh(M6)>1e-9))}): status={out_m6['status']}, "
          f"res={out_m6['primal_res_rel']:.2e}, ddot={out_m6['dual_dot']:+.3e}")

    # Test DDGH (2013) 6x6 matrix outside K_6^(1):
    # Known 6x6 matrix not in K_6^(1) from Dickinson-Dur-Gijben-Hildebrand (2013) / Vargas (2022):
    # M = [[1, -1, 1, 0, 0, 1], [-1, 1, -1, 1, 0, 0], [1, -1, 1, -1, 1, 0], ...] (check!)
    # Actually let's test the circulant 6x6 C6(c) = circ(1, -c, 1, 1, 1, -c) and the Hoffman-Pereira 7x7 H_7!
    # Wait: Hoffman-Pereira 7x7 matrix (1973): circ(1, -1, 1, 0, 0, 1, -1)? Check simplex min & n_+!
    HP7 = np.array([[{0: 1, 1: -1, 6: -1, 2: 1, 5: 1}.get((j - i) % 7, 1) for j in range(7)] for i in range(7)], float)
    # Better: known 6x6 matrix M_Vargas from Laurent & Vargas (2022) Eq. (2.4) / DDGH (2013):
    # S_6 = [[1, 1, -1, 0, 1, -1], [1, 1, 1, -1, 0, 1], [-1, 1, 1, 1, -1, 0], [0, -1, 1, 1, 1, -1], [1, 0, -1, 1, 1, 1], [-1, 1, 0, -1, 1, 1]]
    # Check its copositivity, n_+, and K_6^(1) status!
    S6 = np.array([
        [ 1,  1, -1,  0,  1, -1],
        [ 1,  1,  1, -1,  0,  1],
        [-1,  1,  1,  1, -1,  0],
        [ 0, -1,  1,  1,  1, -1],
        [ 1,  0, -1,  1,  1,  1],
        [-1,  1,  0, -1,  1,  1],
    ], float)
    mv_s6 = exact_min_simplex(S6)
    np_s6 = int(np.sum(np.linalg.eigvalsh(S6) > 1e-9))
    out_s6 = solve_level0_sos6_highprec(lift_to_parrilo1_tensor(S6), max_iter=2000, tol=1e-6)
    print(f"      S_6 (circ(1,1,-1,0,1,-1), min_Delta={mv_s6:+.4f}, n_+={np_s6}): "
          f"status={out_s6['status']}, res={out_s6['primal_res_rel']:.2e}, ddot={out_s6['dual_dot']:+.3e}")


def hunt_nplus3_outside_K1():
    print("\n[2/3] Hunting for ANY 6x6 copositive matrix with n_+(M) <= 3 outside Parrilo Level-1 K_6^(1)...")
    rng = np.random.default_rng(202709)
    n_cop = 0
    n_non_spn = 0
    n_outside_k1 = 0
    worst_res = 0.0
    worst_ddot = 0.0

    # Sample 6x6 matrices of exact positive inertia <= 3: M = U U^T - W (U in R^{6x3}, W = V V^T PSD),
    # PLUS Kleinian R^{2,2} 1-loop 6-point Symanzik matrices (which automatically have n_+ <= 3!)
    for trial in range(2500):
        if trial < 1500:
            # General n_+ <= 3 matrix with unit-ish diagonals and negative entries
            U = rng.normal(0.0, 1.0, size=(6, 3))
            U /= np.linalg.norm(U, axis=1, keepdims=True) + 1e-12
            V = rng.normal(0.0, rng.uniform(0.3, 1.2), size=(6, 3))
            M = U @ U.T - V @ V.T
            # Shift diagonal slightly to push to copositivity boundary!
            d_min = float(np.min(np.diag(M)))
            if d_min <= 0:
                M = M + (0.2 - d_min) * np.eye(6)
                if int(np.sum(np.linalg.eigvalsh(M) > 1e-8)) > 3:
                    continue
        else:
            # Kleinian R^{2,2} 1-loop 6-point Symanzik matrix (n_+ <= 3 automatically!)
            pts = rng.normal(0.0, 2.0, size=(6, 4))
            m = rng.uniform(0.5, 3.0, size=6)
            sig = np.array([1.0, 1.0, -1.0, -1.0])
            M = np.zeros((6, 6))
            for i in range(6):
                for j in range(6):
                    d = pts[i] - pts[j]
                    M[i, j] = 0.5 * (m[i] ** 2 + m[j] ** 2 - float(np.sum(sig * d * d)))

        if int(np.sum(np.linalg.eigvalsh(M) > 1e-8)) > 3:
            continue
        if np.min(M) >= -1e-6:
            continue
        d = np.sqrt(np.maximum(np.diag(M), 0.0))
        if np.min(d) < 1e-6 or np.min(M + np.outer(d, d)) < -1e-8:
            continue
        # Exact copositivity check via support <= 4 (Milestone 4A!)
        mv = exact_min_simplex(M, max_supp=4)
        if mv < -1e-9:
            continue
        n_cop += 1
        # Check if M is non-SPN (first quick check: any odd cycle or infeasible rank-1? Just test K_6^(1) directly
        # on interesting negative-entry instances!)
        # Normalize diagonal to 1 for conditioning
        Mn = M / np.outer(d, d)
        T = lift_to_parrilo1_tensor(Mn)
        out = solve_level0_sos6_highprec(T, max_iter=1000, tol=1e-6)
        if out["primal_res_rel"] > worst_res:
            worst_res = out["primal_res_rel"]
        if out["status"] == "NON_SOS6_CERTIFIED":
            out2 = solve_level0_sos6_highprec(T, max_iter=5000, tol=1e-7)
            if out2["status"] == "NON_SOS6_CERTIFIED":
                n_outside_k1 += 1
                worst_ddot = min(worst_ddot, out2["dual_dot"])
                print(f"  *** FOUND n_+ <= 3 MATRIX OUTSIDE K_6^(1)!! trial={trial}, ddot={out2['dual_dot']:+.4e} ***")
    print(f"      Tested {n_cop} copositive neg-entry 6x6 matrices with n_+ <= 3 (general + Kleinian R^{{2,2}}):")
    print(f"      OUTSIDE K_6^(1) = {n_outside_k1} | worst_primal_res = {worst_res:.2e}")


def test_perturbed_horn6_nplus3():
    print("\n[3/3] Targeted 6x6 n_+ = 3 border-lifted Horn / circulant-6 adversarial scan...")
    # Construct 6x6 matrices with n_+ = 3 near extreme rays (e.g., 6-cycle negative graphs,
    # 5-cycle + 6th vertex, Kleinian R^{2,2} hexagon!)
    rng = np.random.default_rng(202710)
    # Take the exact Kleinian Z^{2,2} Horn pentagon (5 pts in R^{2,2}) and add a 6th point in R^{2,2}!
    base_pts = np.array([
        [  0,   0,   0,   0],
        [-30,  10,  -8,  11],
        [-12, -16, -20,   7],
        [-12,  16, -20,  -7],
        [-30, -10,  -8, -11],
    ], dtype=float)
    sig = np.array([1.0, 1.0, -1.0, -1.0])
    n_cop6 = 0
    n_out6 = 0
    for _ in range(400):
        p6 = rng.normal(0.0, 22.0, size=4)
        pts = np.vstack([base_pts, p6[None, :]])
        m6 = rng.uniform(8.0, 25.0)
        ms = np.array([15.0, 15.0, 15.0, 15.0, 15.0, m6])
        M = np.zeros((6, 6))
        for i in range(6):
            for j in range(6):
                d = pts[i] - pts[j]
                M[i, j] = 0.5 * (ms[i] ** 2 + ms[j] ** 2 - float(np.sum(sig * d * d)))
        assert int(np.sum(np.linalg.eigvalsh(M) > 1e-6)) <= 3
        mv = exact_min_simplex(M, max_supp=4)
        if mv < 0.0:
            continue
        n_cop6 += 1
        d = np.sqrt(np.diag(M))
        Mn = M / np.outer(d, d)
        out = solve_level0_sos6_highprec(lift_to_parrilo1_tensor(Mn), max_iter=1500, tol=1e-6)
        if out["status"] == "NON_SOS6_CERTIFIED":
            out2 = solve_level0_sos6_highprec(lift_to_parrilo1_tensor(Mn), max_iter=6000, tol=1e-7)
            if out2["status"] == "NON_SOS6_CERTIFIED":
                n_out6 += 1
                print(f"  *** KLEINIAN R^{{2,2}} 6-POINT HEXAGON OUTSIDE K_6^(1)!! ddot={out2['dual_dot']:+.4e} ***")
    print(f"      Kleinian R^{{2,2}} 6-point Horn-extended hexagons: {n_cop6} copositive tested -> {n_out6} outside K_6^(1).")


if __name__ == "__main__":
    test_benchmarks()
    hunt_nplus3_outside_K1()
    test_perturbed_horn6_nplus3()
