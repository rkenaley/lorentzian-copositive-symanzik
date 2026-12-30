#!/usr/bin/env python3
"""
probe26_two_loop_full_diag_coupling.py
======================================
Tests Full-Diagonal Reweighted Slice Coupling on the hardest "double-escaping"
physical Minkowski R^{1,3} 2-loop instances (escaping BOTH single-Wick-frame
Cauchy-Binet AND naive Euler 1-loop deletion).

Compares uniform vs. mass-weighted full-diagonal triple splits across Kite,
Pentagon-Bubble, Pentagon-Chord, Nonplanar-Benz, and DoubleBox, plus exact
unequal-mass Sunrise verification.
"""

import math
import time
import numpy as np

from symanzik_utils import (
    find_1trees_and_2trees,
    build_U_matrix,
    build_symanzik_cubic_tensor,
    TOPOLOGIES,
    push_to_threshold,
    min_simplex_fast,
)
from probe19_multiframe_minkowski_attack import (
    compute_cuts,
    min_single_frame_ratio,
    solve_level0_sos6_highprec,
    fast_copos_screen,
)
from probe22_noncopos_1loop_deletion_attack import extract_1loop_deletion_matrix


def build_full_diag_slices(T: np.ndarray, masses: np.ndarray, mode: str = "uniform"):
    E = T.shape[0]
    slices = []
    for k in range(E):
        idx = [i for i in range(E) if i != k]
        s = E - 1
        M = np.zeros((s, s), dtype=float)
        for ri, i in enumerate(idx):
            M[ri, ri] = 3.0 * T[i, i, k]
            for cj, j in enumerate(idx):
                if i == j:
                    continue
                if mode == "uniform":
                    M[ri, cj] = T[i, j, k]
                elif mode == "mass_weighted":
                    denom = masses[i] * masses[j] + masses[j] * masses[k] + masses[k] * masses[i]
                    w = (masses[i] * masses[j]) / max(denom, 1e-15)
                    M[ri, cj] = 3.0 * w * T[i, j, k]
                else:
                    raise ValueError(mode)
        slices.append(M)
    return slices


def check_spn_dr(M: np.ndarray, max_iter: int = 800, tol: float = 1e-7):
    n = M.shape[0]
    scale = float(np.linalg.norm(M)) + 1e-15
    Ms = M / scale
    Z = np.zeros((n, n))
    for _ in range(max_iter):
        w, V = np.linalg.eigh(0.5 * (Z + Z.T))
        P = (V * np.maximum(w, 0.0)) @ V.T
        R = 2.0 * P - Z
        Q = np.minimum(R, Ms)
        Z = Z + 1.5 * (Q - P)
        if float(np.max(P - Ms)) <= tol:
            return True
    w, V = np.linalg.eigh(0.5 * (Z + Z.T))
    P = (V * np.maximum(w, 0.0)) @ V.T
    return float(np.max(P - Ms)) <= 1e-5


def verify_identity_and_sunrise():
    print("[1/2] Checking exact polynomial identity + Sunrise unequal-mass threshold...")
    rng = np.random.default_rng(123)
    V, edges = 2, [(0, 1), (0, 1), (0, 1)]
    E = 3
    t1, t2 = find_1trees_and_2trees(V, edges)
    masses = np.array([1.0, 2.0, 3.0])
    s_thr = float(np.sum(masses) ** 2)
    p = np.array([[math.sqrt(s_thr), 0, 0, 0], [-math.sqrt(s_thr), 0, 0, 0]])
    T = build_symanzik_cubic_tensor(E, t1, t2, masses * masses, p, p_time=1)
    a = rng.uniform(0.1, 2.0, size=E)
    F_exact = float(np.einsum("ijk,i,j,k->", T, a, a, a))
    for mode in ("uniform", "mass_weighted"):
        sl = build_full_diag_slices(T, masses, mode=mode)
        F_rec = sum(a[k] * float(a[[i for i in range(E) if i != k]] @ sl[k] @ a[[i for i in range(E) if i != k]])
                    for k in range(E))
        evs = [np.round(np.linalg.eigvalsh(M), 4).tolist() for M in sl]
        print(f"  Sunrise m=[1,2,3] s=36 ({mode:13s}): identity_err={abs(F_exact - F_rec):.2e} | slice eigvals={evs}")


def test_double_escaping_full_diag():
    print("\n[2/2] Testing Full-Diagonal Slice Coupling on DOUBLE-ESCAPING Minkowski R^{1,3} L=2...")
    rng = np.random.default_rng(20270202)
    for name, n_trials in [
        ("Kite (E=5, V=4)", 250),
        ("Pentagon-Bubble (E=6, V=5)", 250),
        ("Pentagon-Chord (E=6, V=5)", 250),
        ("Nonplanar-Benz (E=6, V=5)", 200),
        ("Hex-Chord/DoubleBox (E=7,V=6)", 200),
    ]:
        V, edges = TOPOLOGIES[name]
        E = len(edges)
        t1, t2 = find_1trees_and_2trees(V, edges)
        U = build_U_matrix(E, t1)
        cuts = compute_cuts(V, edges)

        n_de = 0
        n_unif_cop = 0
        n_unif_spn = 0
        n_mw_cop = 0
        n_mw_spn = 0
        max_nplus_unif = 0
        n_unif_cop_not_spn = 0
        n_opt_sos = 0

        for tr in range(n_trials):
            if tr % 2 == 0:
                masses = rng.uniform(1.0, 3.5, size=E)
            else:
                masses = np.exp(rng.uniform(-0.8, 1.8, size=E))
            p = np.zeros((V, 4))
            for v in range(V - 1):
                eta = rng.uniform(1.0, 2.8)
                m_eff = rng.uniform(1.0, 3.5)
                sgn = 1.0 if (v % 2 == 0) else -1.0
                d_vec = rng.normal(0.0, 1.0, size=3)
                d_vec /= float(np.linalg.norm(d_vec)) + 1e-12
                p[v, 0] = sgn * m_eff * math.cosh(eta)
                p[v, 1:] = m_eff * math.sinh(eta) * d_vec
            p[V - 1] = -np.sum(p[: V - 1], axis=0)

            pushed = push_to_threshold(E, t1, t2, U, masses * masses, p, p_time=1, rng=rng)
            if pushed is None:
                continue
            T_thr, lam2, _ = pushed
            p_sc = p * math.sqrt(lam2)
            t_best, _ = min_single_frame_ratio(V, cuts, masses, p_sc)
            if t_best <= 1.05:
                continue
            if fast_copos_screen(T_thr, U, rng) < 0.0:
                continue

            n_neg_del = 0
            for k in range(E):
                Mk = extract_1loop_deletion_matrix(T_thr, k)
                mv_k, _ = min_simplex_fast(Mk, n_restarts=6, rng=rng)
                if mv_k < -1e-4:
                    n_neg_del += 1
            if n_neg_del == 0:
                continue
            n_de += 1

            sl_u = build_full_diag_slices(T_thr, masses, "uniform")
            u_cop = True
            for M in sl_u:
                ev = np.linalg.eigvalsh(M)
                nplus = int(np.sum(ev > 1e-7))
                if nplus > max_nplus_unif:
                    max_nplus_unif = nplus
                mv, _ = min_simplex_fast(M, n_restarts=8, rng=rng)
                if mv < -1e-4:
                    u_cop = False
            if u_cop:
                n_unif_cop += 1
                if all(check_spn_dr(M) for M in sl_u):
                    n_unif_spn += 1
                else:
                    n_unif_cop_not_spn += 1

            sl_m = build_full_diag_slices(T_thr, masses, "mass_weighted")
            m_cop = True
            for M in sl_m:
                mv, _ = min_simplex_fast(M, n_restarts=8, rng=rng)
                if mv < -1e-4:
                    m_cop = False
            if m_cop:
                n_mw_cop += 1
                if all(check_spn_dr(M) for M in sl_m):
                    n_mw_spn += 1

            if not u_cop and not m_cop:
                out = solve_level0_sos6_highprec(T_thr, max_iter=1500, tol=1e-6)
                if out["status"] == "SOS6":
                    n_opt_sos += 1

        print(f"  {name:30s}: DE={n_de:3d} | unif_cop={n_unif_cop:3d} (SPN={n_unif_spn:3d}, nonSPN={n_unif_cop_not_spn}) "
              f"| mw_cop={n_mw_cop:3d} (SPN={n_mw_spn:3d}) | max_n+={max_nplus_unif} | extra_opt_SOS6={n_opt_sos}")


if __name__ == "__main__":
    t0 = time.time()
    verify_identity_and_sunrise()
    test_double_escaping_full_diag()
    print(f"\nElapsed: {time.time() - t0:.1f}s")
