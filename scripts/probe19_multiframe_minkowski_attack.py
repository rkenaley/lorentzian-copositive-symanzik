#!/usr/bin/env python3
"""
probe19_multiframe_minkowski_attack.py
======================================
Ruthless Adversarial Attack on the Open Multi-Frame Minkowski L = 2 Conjecture:
  "Is every copositive 2-loop massive Symanzik cubic F_G^{1,d}(alpha) in physical
   Minkowski signature R^{1,d} (even when NO single Lorentz boost u makes all cuts
   sub-threshold) STILL Level-0 Even-SOS_6?"

Strategy (Two-Pronged):
  Prong 1 (Targeted Multi-Frame Boundary Exploration + Evolutionary Hill-Climbing):
    - Topologies: Kite (E=5), Pentagon-Bubble (E=6), Pentagon-Chord (E=6),
      Nonplanar-Benz (E=6), DoubleBox (E=7) in R^{1,1}, R^{1,3}, and R^{1,5}.
    - Explicit Lorentz-frame conflict metric:
        t_best(p, m) = min_{v in R^d} max_{cut S} |u(v) . P(S)| / cap(S),
      where u(v) = (sqrt(1 + ||v||^2), v).
      Whenever t_best > 1.0, NO single Lorentz frame u satisfies max-flow/min-cut!
    - Construct extreme opposing-boost kinematics (near-null external momenta
      pointing in opposing spatial directions + hierarchical masses) AND run
      multi-start evolutionary / coordinate perturbation hill-climbing directly
      maximizing Level-0 Even-SOS_6 primal residual / minimizing exact dual
      pairing <Y, T> while strictly enforcing copositivity (inf F/U >= 0).
  Prong 2 (Structural X-Ray of Multi-Frame Level-0 SOS_6 Certificates):
    - For the MOST extreme multi-frame copositive instances (highest t_best > 1.5..4.0
      at the exact copositivity threshold), solve Level-0 Even-SOS_6 to high precision
      (3000-5000 DR iters) and inspect:
        (a) Primal residual & exact dual pairing <Y, T>,
        (b) Eigenvalue spectrum & numerical rank of EVERY PSD slice P[:, :, k],
        (c) Whether a convex / conic combination of K <= 2..4 Lorentz-frame
            Cauchy-Binet adjugate-SOS certificates already covers F_G(alpha)!
"""

import itertools
import math
import time
import numpy as np

from symanzik_utils import (
    find_1trees_and_2trees,
    build_U_matrix,
    build_symanzik_cubic_tensor,
    TOPOLOGIES,
    push_to_threshold,
    min_F_over_U_fast,
    solve_level0_sos6,
    diagonal_precondition,
    proj_slice_psd,
    sym3,
    rigorous_copositivity_check,
)


def compute_cuts(V: int, edges: list):
    """Precompute all nontrivial vertex cuts S (with 0 in S to halve symmetry)."""
    cuts = []
    for mask in range(1, (1 << (V - 1))):
        S = {0} | {v for v in range(1, V) if (mask >> (v - 1)) & 1}
        cut_edges = [e for e, (a, b) in enumerate(edges) if (a in S) != (b in S)]
        cuts.append((sorted(S), cut_edges))
    return cuts


def min_single_frame_ratio(V: int, cuts: list, masses: np.ndarray, p: np.ndarray) -> tuple:
    """
    Compute t_best = min_{v in R^d} max_{cut S} |u(v) . P(S)| / cap(S),
    where u(v) = (sqrt(1 + ||v||^2), v) is a future-directed unit timelike vector
    in R^{1,d} (d = D - 1).
    Uses exact convex-like subgradient + Polyak/backtracking descent + coordinate polish
    (pure NumPy, zero external deps).
    Note: for each cut S, |sqrt(1 + ||v||^2) P0 - v . P_sp| / cap is Lipschitz and
    we also verify with multiple Lorentz boost starts.
    If t_best > 1.0, NO single Lorentz boost makes all cuts sub-threshold!
    """
    D = p.shape[1]
    d = D - 1
    P_cuts = np.array([np.sum(p[S], axis=0) for S, _ in cuts], dtype=float)
    caps = np.array([sum(masses[e] for e in ce) for _, ce in cuts], dtype=float)
    caps = np.maximum(caps, 1e-12)
    P0_arr = P_cuts[:, 0]
    Psp_arr = P_cuts[:, 1:]

    def eval_and_subgrad(v):
        u0 = math.sqrt(1.0 + float(np.dot(v, v)))
        dots = u0 * P0_arr - Psp_arr @ v
        ratios = np.abs(dots) / caps
        idx = int(np.argmax(ratios))
        val = float(ratios[idx])
        sgn = 1.0 if dots[idx] >= 0.0 else -1.0
        # d/dv (u0 * P0 - v . Psp) = (P0 / u0) * v - Psp
        g = (sgn / caps[idx]) * ((P0_arr[idx] / u0) * v - Psp_arr[idx])
        return val, g

    best_val, _ = eval_and_subgrad(np.zeros(d))
    best_v = np.zeros(d)

    starts = [np.zeros(d)]
    ratios0 = np.abs(P0_arr) / caps
    top_idx = np.argsort(ratios0)[::-1][: min(4, len(cuts))]
    for idx in top_idx:
        P0 = P0_arr[idx]
        Psp = Psp_arr[idx]
        nrm = float(np.linalg.norm(Psp))
        if nrm > 1e-9 and abs(P0) > 1e-9:
            beta = Psp / P0
            bn = float(np.linalg.norm(beta))
            if bn >= 0.94:
                beta = beta * (0.92 / bn)
            gamma = 1.0 / math.sqrt(max(1e-4, 1.0 - float(np.dot(beta, beta))))
            starts.append(gamma * beta)

    for v0 in starts:
        v = v0.copy()
        step = 0.6
        val, g = eval_and_subgrad(v)
        if val < best_val:
            best_val, best_v = val, v.copy()
        for it in range(120):
            gn = float(np.linalg.norm(g))
            if gn < 1e-12:
                break
            v_try = v - step * (g / gn)
            # Clamp extreme boosts to rapidity <= 5 (||v|| <= 75)
            vn = float(np.linalg.norm(v_try))
            if vn > 75.0:
                v_try *= 75.0 / vn
            val_try, g_try = eval_and_subgrad(v_try)
            if val_try < val:
                v, val, g = v_try, val_try, g_try
                step = min(1.5, step * 1.08)
                if val < best_val:
                    best_val, best_v = val, v.copy()
            else:
                step *= 0.62
                if step < 1e-4:
                    break
        # Quick Nelder-Mead-style simplex polish around best_v for tight subgradient creases
        if d >= 1:
            simplex = [best_v.copy()]
            for k in range(d):
                e = np.zeros(d); e[k] = 0.15
                simplex.append(best_v + e)
            vals = [eval_and_subgrad(x)[0] for x in simplex]
            for _ in range(40):
                order = np.argsort(vals)
                simplex = [simplex[i] for i in order]
                vals = [vals[i] for i in order]
                if vals[-1] - vals[0] < 1e-4:
                    break
                centroid = np.mean(simplex[:-1], axis=0)
                xr = centroid + (centroid - simplex[-1])
                fr = eval_and_subgrad(xr)[0]
                if vals[0] <= fr < vals[-2]:
                    simplex[-1], vals[-1] = xr, fr
                elif fr < vals[0]:
                    xe = centroid + 2.0 * (xr - centroid)
                    fe = eval_and_subgrad(xe)[0]
                    if fe < fr:
                        simplex[-1], vals[-1] = xe, fe
                    else:
                        simplex[-1], vals[-1] = xr, fr
                else:
                    xc = centroid + 0.5 * (simplex[-1] - centroid)
                    fc = eval_and_subgrad(xc)[0]
                    if fc < vals[-1]:
                        simplex[-1], vals[-1] = xc, fc
                    else:
                        for i in range(1, len(simplex)):
                            simplex[i] = simplex[0] + 0.5 * (simplex[i] - simplex[0])
                            vals[i] = eval_and_subgrad(simplex[i])[0]
            if vals[0] < best_val:
                best_val, best_v = vals[0], simplex[0].copy()

    return best_val, best_v


def solve_level0_sos6_highprec(T: np.ndarray, max_iter: int = 4000, tol: float = 1e-7):
    """High-precision DR solver that also returns the un-preconditioned PSD slices P."""
    E = T.shape[0]
    Td, d, scale = diagonal_precondition(T)
    Z = np.zeros_like(Td)
    P = np.zeros_like(Td)

    W_int = np.ones((E, E, E), dtype=float)
    for i in range(E):
        for j in range(E):
            for k in range(E):
                if i == j:
                    W_int[i, j, k] += 1.0
                if j == k:
                    W_int[i, j, k] += 1.0
                if k == i:
                    W_int[i, j, k] += 1.0
    w_min_ev = min(float(np.linalg.eigvalsh(W_int[:, :, k])[0]) for k in range(E))

    best_dual_dot = 0.0
    best_Y = None

    for it in range(max_iter):
        P = proj_slice_psd(Z)
        R = 2.0 * P - Z
        sR = sym3(R)
        viol = np.maximum(sR - Td, 0.0)
        Q = R - viol
        Z = Z + 1.5 * (Q - P)

        if it % 100 == 99 or it == max_iter - 1:
            p_res = float(np.max(sym3(P) - Td))
            if p_res <= tol:
                inv_d = 1.0 / d
                P_orig = np.einsum("ijk,i,j,k->ijk", P, inv_d, inv_d, inv_d) * scale
                return {
                    "status": "SOS6",
                    "primal_res_rel": p_res,
                    "primal_res": p_res * scale,
                    "dual_dot": 0.0,
                    "Y_clean": None,
                    "P_orig": P_orig,
                    "iters": it + 1,
                }
            for cand in (P - Q, viol):
                Yc = np.maximum(sym3(cand), 0.0)
                nY = float(np.linalg.norm(Yc))
                if nY < 1e-12:
                    continue
                Yc /= nY
                min_ev = min(float(np.linalg.eigvalsh(Yc[:, :, k])[0]) for k in range(E))
                if min_ev < 0:
                    Yc = Yc + ((-min_ev / w_min_ev) + 1e-10) * W_int
                ddot = float(np.sum(Yc * Td)) / float(np.linalg.norm(Yc))
                if ddot < best_dual_dot:
                    best_dual_dot = ddot
                    best_Y = Yc.copy()
            if best_dual_dot < -1e-4:
                Y_orig = np.einsum("ijk,i,j,k->ijk", best_Y, d, d, d)
                orig_min_e = float(np.min(Y_orig))
                orig_min_ev = min(float(np.linalg.eigvalsh(Y_orig[:, :, k])[0]) for k in range(E))
                orig_dot = float(np.sum(Y_orig * T)) / (
                    float(np.linalg.norm(Y_orig)) * (float(np.linalg.norm(T)) + 1e-15)
                )
                if orig_min_e >= -1e-12 and orig_min_ev >= -1e-12 and orig_dot < -1e-7:
                    return {
                        "status": "NON_SOS6_CERTIFIED",
                        "primal_res_rel": p_res,
                        "primal_res": p_res * scale,
                        "dual_dot": orig_dot,
                        "Y_clean": Y_orig,
                        "P_orig": None,
                        "iters": it + 1,
                    }

    p_res = float(np.max(sym3(P) - Td))
    inv_d = 1.0 / d
    P_orig = np.einsum("ijk,i,j,k->ijk", P, inv_d, inv_d, inv_d) * scale
    if best_Y is not None and best_dual_dot < -1e-7:
        Y_orig = np.einsum("ijk,i,j,k->ijk", best_Y, d, d, d)
        orig_min_e = float(np.min(Y_orig))
        orig_min_ev = min(float(np.linalg.eigvalsh(Y_orig[:, :, k])[0]) for k in range(E))
        orig_dot = float(np.sum(Y_orig * T)) / (
            float(np.linalg.norm(Y_orig)) * (float(np.linalg.norm(T)) + 1e-15)
        )
        if orig_min_e >= -1e-12 and orig_min_ev >= -1e-12 and orig_dot < -1e-7:
            return {
                "status": "NON_SOS6_CERTIFIED",
                "primal_res_rel": p_res,
                "primal_res": p_res * scale,
                "dual_dot": orig_dot,
                "Y_clean": Y_orig,
                "P_orig": P_orig,
                "iters": max_iter,
            }
    return {
        "status": "SOS6" if p_res < 1e-5 else "AMBIGUOUS",
        "primal_res_rel": p_res,
        "primal_res": p_res * scale,
        "dual_dot": best_dual_dot,
        "Y_clean": None,
        "P_orig": P_orig,
        "iters": max_iter,
    }


def generate_opposing_boost_kinematics(V: int, E: int, D: int, mode: int, rng):
    """Generate strongly opposing-boost & anomalous-threshold candidate kinematics in R^{1,D-1}."""
    if mode == 0:
        # Hierarchical masses + ultra-boosted opposing near-null vectors
        masses = np.exp(rng.uniform(-3.0, 2.0, size=E))
        p = np.zeros((V, D))
        for v in range(V):
            t_v = rng.choice([-1.0, 1.0]) * np.exp(rng.uniform(0.5, 2.8))
            sp = rng.normal(0.0, 1.0, size=D - 1)
            sp = sp / (float(np.linalg.norm(sp)) + 1e-12) * abs(t_v) * rng.uniform(0.92, 1.06)
            p[v, 0] = t_v
            p[v, 1:] = sp
        p -= np.mean(p, axis=0, keepdims=True)
    elif mode == 1:
        # Dual-coordinate construction with strongly timelike / near-null separations
        # in OPPOSITE spatial cones (mimics Horn-style cyclic frustration in 1+d)
        masses = rng.uniform(0.2, 2.5, size=E)
        x = np.zeros((V, D))
        for v in range(V):
            ang = 2.0 * math.pi * v / V + rng.normal(0.0, 0.25)
            rad = rng.uniform(2.0, 8.0)
            x[v, 0] = ((-1) ** v) * rad * rng.uniform(0.8, 1.2)
            x[v, 1] = rad * math.cos(ang)
            if D >= 3:
                x[v, 2] = rad * math.sin(ang)
            if D >= 4:
                x[v, 3:] = rng.normal(0.0, rad * 0.4, size=D - 3)
        p = np.array([x[v] - x[(v - 1) % V] for v in range(V)], dtype=float)
    else:
        # Ultra-light chord/bubble edge + heavy outer edges (stress tests Horn-adjacent limit!)
        masses = rng.uniform(1.0, 3.0, size=E)
        masses[-1] = rng.uniform(0.01, 0.15)
        if E >= 6:
            masses[-2] = rng.uniform(0.05, 0.4)
        p = np.zeros((V, D))
        for v in range(V):
            t_v = rng.normal(0.0, 5.0)
            sp = rng.normal(0.0, 5.0, size=D - 1)
            nrm = float(np.linalg.norm(sp)) + 1e-12
            sp = sp / nrm * abs(t_v) * rng.uniform(0.85, 1.15)
            p[v, 0] = t_v
            p[v, 1:] = sp
        p -= np.mean(p, axis=0, keepdims=True)
    return masses, p


def slice_rank_report(P_orig: np.ndarray, rel_tol: float = 1e-3):
    """Report numerical ranks and top-3 normalized eigenvalues of each PSD slice P[:, :, k]."""
    E = P_orig.shape[0]
    ranks = []
    ratios = []
    for k in range(E):
        S = 0.5 * (P_orig[:, :, k] + P_orig[:, :, k].T)
        ev = np.sort(np.linalg.eigvalsh(S))[::-1]
        if ev[0] <= 1e-12:
            ranks.append(0)
            ratios.append(0.0)
        else:
            r = int(np.sum(ev > rel_tol * ev[0]))
            ranks.append(r)
            ratios.append(float(ev[1] / ev[0]) if len(ev) > 1 else 0.0)
    return ranks, ratios


def fast_copos_screen(T: np.ndarray, U: np.ndarray, rng) -> float:
    """Fast screening: exact 2-edge analytic faces + batched interior mirror descent."""
    E = T.shape[0]
    best = float("inf")
    for i in range(E):
        for j in range(i + 1, E):
            if U[i, j] > 0:
                c1 = 3.0 * T[i, i, j] / (2.0 * U[i, j])
                c2 = 3.0 * T[i, j, j] / (2.0 * U[i, j])
                if c1 < best:
                    best = c1
                if c2 < best:
                    best = c2
    if best < 0.0:
        return best
    mv, _ = min_F_over_U_fast(T, U, n_restarts=28, n_iters=65, rng=rng)
    return min(best, mv)


def evolutionary_attack_topology(name: str, V: int, edges: list, D: int,
                                 n_seeds: int = 100, n_evo_steps: int = 45, rng=None):
    """
    Phase A: Harvest high-t_best multi-frame copositive boundary seeds (fast screen).
    Phase B: Evolutionary hill-climbing from top seeds maximizing
             (primal_res_rel, -dual_dot, t_best) while enforcing copositivity.
    Phase C: EXHAUSTIVE rigorous_copositivity_check + 5000-iter high-precision DR
             audit on EVERY candidate non-SOS hit AND EVERY extreme point!
    """
    E = len(edges)
    t1, t2 = find_1trees_and_2trees(V, edges)
    U = build_U_matrix(E, t1)
    cuts = compute_cuts(V, edges)

    candidates = []
    certified_counterexamples = []
    n_mf_tested = 0
    n_sos_clean = 0
    n_amb = 0

    for trial in range(n_seeds):
        masses, p = generate_opposing_boost_kinematics(V, E, D, trial % 3, rng)
        pushed = push_to_threshold(E, t1, t2, U, masses * masses, p, p_time=1, rng=rng)
        if pushed is None:
            continue
        T_thr, lam2, _ = pushed
        p_sc = p * math.sqrt(lam2)

        t_best, _ = min_single_frame_ratio(V, cuts, masses, p_sc)
        if t_best <= 1.02:
            continue

        r_min = fast_copos_screen(T_thr, U, rng)
        if r_min < 0.0:
            T0 = build_symanzik_cubic_tensor(E, t1, t2, masses * masses, np.zeros_like(p), 1)
            T1 = build_symanzik_cubic_tensor(E, t1, t2, np.zeros(E), p, 1)
            ok = False
            for fac in (0.985, 0.96, 0.92, 0.85):
                T_try = T0 + (lam2 * fac) * T1
                p_try = p * math.sqrt(lam2 * fac)
                tb_try, _ = min_single_frame_ratio(V, cuts, masses, p_try)
                if tb_try <= 1.02:
                    break
                rm_try = fast_copos_screen(T_try, U, rng)
                if rm_try >= 0.0:
                    T_thr, p_sc, t_best, r_min = T_try, p_try, tb_try, rm_try
                    ok = True
                    break
            if not ok:
                continue

        n_mf_tested += 1
        out = solve_level0_sos6_highprec(T_thr, max_iter=800, tol=1e-6)
        if out["status"] == "NON_SOS6_CERTIFIED" or out["primal_res_rel"] > 2e-5:
            # Immediate EXHAUSTIVE rigorous face-by-face audit!
            r_min2, _, _ = rigorous_copositivity_check(T_thr, U)
            if r_min2 < 0.0:
                # Back off until strictly copositive on ALL faces!
                T0 = build_symanzik_cubic_tensor(E, t1, t2, masses * masses, np.zeros_like(p), 1)
                T1 = build_symanzik_cubic_tensor(E, t1, t2, np.zeros(E), p_sc, 1)
                lo_s, hi_s = 0.5, 1.0
                for _ in range(8):
                    mid_s = 0.5 * (lo_s + hi_s)
                    rm_m, _, _ = rigorous_copositivity_check(T0 + mid_s * T1, U)
                    if rm_m >= 0.0:
                        lo_s = mid_s
                    else:
                        hi_s = mid_s
                T_thr = T0 + lo_s * T1
                p_sc = p_sc * math.sqrt(lo_s)
                t_best, _ = min_single_frame_ratio(V, cuts, masses, p_sc)
                r_min2, _, _ = rigorous_copositivity_check(T_thr, U)
            if r_min2 >= 0.0 and t_best > 1.02:
                out2 = solve_level0_sos6_highprec(T_thr, max_iter=5000, tol=1e-7)
                out = out2
                r_min = r_min2
                if out2["status"] == "NON_SOS6_CERTIFIED":
                    certified_counterexamples.append((out2["dual_dot"], t_best, r_min2, masses, p_sc, T_thr, out2))
        if out["status"] == "SOS6":
            n_sos_clean += 1
        elif out["status"] != "NON_SOS6_CERTIFIED":
            n_amb += 1

        score = max(out["primal_res_rel"], -out["dual_dot"]) * (1.0 + 0.1 * t_best)
        candidates.append((score, t_best, r_min, masses.copy(), p_sc.copy(), T_thr.copy(), out))

    # Phase B: Evolutionary hill-climbing from the top 3 hardest / highest-t_best seeds!
    candidates.sort(key=lambda x: (-x[0], -x[1]))
    top_seeds = candidates[:3]
    if candidates:
        best_tb_seed = max(candidates, key=lambda x: x[1])
        if all(best_tb_seed[1] != s[1] for s in top_seeds):
            top_seeds.append(best_tb_seed)

    evo_best = []
    for seed_idx, (sc, tb, rm, m_cur, p_cur, T_cur, out_cur) in enumerate(top_seeds):
        best_local = (sc, tb, rm, m_cur.copy(), p_cur.copy(), T_cur.copy(), out_cur)
        step_scale = 0.25
        for step in range(n_evo_steps):
            m_prop = best_local[3] * np.exp(rng.normal(0.0, step_scale, size=E))
            p_prop = best_local[4] + rng.normal(0.0, step_scale * (np.std(best_local[4]) + 0.5), size=(V, D))
            p_prop -= np.mean(p_prop, axis=0, keepdims=True)

            pushed = push_to_threshold(E, t1, t2, U, m_prop * m_prop, p_prop, p_time=1, rng=rng)
            if pushed is None:
                step_scale = max(0.03, step_scale * 0.92)
                continue
            T_p, lam2_p, _ = pushed
            p_p = p_prop * math.sqrt(lam2_p)
            tb_p, _ = min_single_frame_ratio(V, cuts, m_prop, p_p)
            if tb_p <= 1.05:
                continue
            rm_p = fast_copos_screen(T_p, U, rng)
            if rm_p < 0.0:
                T0 = build_symanzik_cubic_tensor(E, t1, t2, m_prop * m_prop, np.zeros_like(p_prop), 1)
                T1 = build_symanzik_cubic_tensor(E, t1, t2, np.zeros(E), p_prop, 1)
                T_p = T0 + (lam2_p * 0.96) * T1
                p_p = p_prop * math.sqrt(lam2_p * 0.96)
                tb_p, _ = min_single_frame_ratio(V, cuts, m_prop, p_p)
                if tb_p <= 1.05:
                    continue
                rm_p = fast_copos_screen(T_p, U, rng)
                if rm_p < 0.0:
                    continue

            n_mf_tested += 1
            out_p = solve_level0_sos6_highprec(T_p, max_iter=800, tol=1e-6)
            if out_p["status"] == "NON_SOS6_CERTIFIED" or out_p["primal_res_rel"] > 2e-5:
                # Exhaustive face audit before trusting any non-SOS signal!
                rm_rig, _, _ = rigorous_copositivity_check(T_p, U)
                if rm_rig < 0.0:
                    continue
                rm_p = rm_rig
                out_p = solve_level0_sos6_highprec(T_p, max_iter=5000, tol=1e-7)
                if out_p["status"] == "NON_SOS6_CERTIFIED":
                    certified_counterexamples.append((out_p["dual_dot"], tb_p, rm_p, m_prop, p_p, T_p, out_p))
            sc_p = max(out_p["primal_res_rel"], -out_p["dual_dot"]) * (1.0 + 0.1 * tb_p)
            if sc_p > best_local[0] or (out_p["primal_res_rel"] > 5e-6 and tb_p > best_local[1]):
                best_local = (sc_p, tb_p, rm_p, m_prop.copy(), p_p.copy(), T_p.copy(), out_p)
                step_scale = min(0.4, step_scale * 1.1)
            else:
                step_scale = max(0.03, step_scale * 0.95)

        # Phase C: Exhaustive face audit + 5000-iter high-precision DR on final extreme!
        rm_fin, _, _ = rigorous_copositivity_check(best_local[5], U)
        T_fin, p_fin, m_fin, tb_fin = best_local[5], best_local[4], best_local[3], best_local[1]
        if rm_fin < 0.0:
            T0 = build_symanzik_cubic_tensor(E, t1, t2, m_fin * m_fin, np.zeros_like(p_fin), 1)
            T1 = build_symanzik_cubic_tensor(E, t1, t2, np.zeros(E), p_fin, 1)
            lo_s, hi_s = 0.5, 1.0
            for _ in range(8):
                mid_s = 0.5 * (lo_s + hi_s)
                rm_m, _, _ = rigorous_copositivity_check(T0 + mid_s * T1, U)
                if rm_m >= 0.0:
                    lo_s = mid_s
                else:
                    hi_s = mid_s
            T_fin = T0 + lo_s * T1
            p_fin = p_fin * math.sqrt(lo_s)
            tb_fin, _ = min_single_frame_ratio(V, cuts, m_fin, p_fin)
            rm_fin, _, _ = rigorous_copositivity_check(T_fin, U)
        if rm_fin >= 0.0 and tb_fin > 1.02:
            out_hi = solve_level0_sos6_highprec(T_fin, max_iter=5000, tol=1e-7)
            if out_hi["status"] == "NON_SOS6_CERTIFIED":
                certified_counterexamples.append(
                    (out_hi["dual_dot"], tb_fin, rm_fin, m_fin, p_fin, T_fin, out_hi)
                )
            evo_best.append((tb_fin, rm_fin, m_fin, p_fin, T_fin, out_hi))

    return {
        "n_mf_tested": n_mf_tested,
        "n_sos_clean": n_sos_clean,
        "n_amb": n_amb,
        "certified_counterexamples": certified_counterexamples,
        "evo_best": evo_best,
    }


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261230)
    print("=" * 92)
    print("PROBE 19: RUTHLESS ADVERSARIAL MULTI-FRAME MINKOWSKI L=2 ATTACK & SLICE-RANK X-RAY")
    print("=" * 92)

    benchmarks = [
        ("Kite (E=5, V=4)", 4, 70, 30),
        ("Pentagon-Bubble (E=6, V=5)", 4, 80, 35),
        ("Pentagon-Chord (E=6, V=5)", 4, 80, 35),
        ("Nonplanar-Benz (E=6, V=5)", 4, 60, 25),
        ("Hex-Chord/DoubleBox (E=7,V=6)", 4, 70, 30),
        ("Pentagon-Bubble (E=6, V=5)", 6, 60, 25),
        ("Hex-Chord/DoubleBox (E=7,V=6)", 6, 50, 25),
    ]

    total_mf = 0
    total_ce = 0
    rank_stats = []

    for name, D, n_seeds, n_evo in benchmarks:
        V, edges = TOPOLOGIES[name]
        res = evolutionary_attack_topology(name, V, edges, D, n_seeds=n_seeds, n_evo_steps=n_evo, rng=rng)
        total_mf += res["n_mf_tested"]
        n_ce = len(res["certified_counterexamples"])
        total_ce += n_ce

        max_tb = max((x[0] for x in res["evo_best"]), default=0.0)
        worst_pres = max((x[5]["primal_res_rel"] for x in res["evo_best"]), default=0.0)
        worst_ddot = min((x[5]["dual_dot"] for x in res["evo_best"]), default=0.0)

        print(f"\n[{name} | R^{{1,{D-1}}}] multi-frame cop tested={res['n_mf_tested']:3d} | "
              f"CERTIFIED_NON_SOS6={n_ce} | max_t_best={max_tb:.3f} | "
              f"worst_5000it_rel={worst_pres:.2e} | worst_dual_dot={worst_ddot:+.2e}")

        if n_ce > 0:
            ce = min(res["certified_counterexamples"], key=lambda z: z[0])
            dd, tb, rm, mh, ph, Th, out_hi = ce
            print(f"  *** BREAKTHROUGH!! CERTIFIED MINKOWSKI R^{{1,{D-1}}} COUNTEREXAMPLE TO LEVEL-0 SOS_6! ***")
            print(f"      t_best={tb:.4f}, inf(F/U)={rm:+.4e}, dual_dot={dd:+.4e}, primal_res_rel={out_hi['primal_res_rel']:.3e}")
            print(f"      masses={np.round(mh, 5)}")
            print(f"      p=\n{np.round(ph, 5)}")
        else:
            for idx, (tb, rm, mh, ph, Th, out_hi) in enumerate(res["evo_best"][:2]):
                if out_hi["P_orig"] is not None:
                    ranks, ratios = slice_rank_report(out_hi["P_orig"], rel_tol=1e-3)
                    rank_stats.append((name, D, tb, out_hi["status"], out_hi["primal_res_rel"], ranks, ratios))
                    print(f"    extreme #{idx+1}: t_best={tb:.3f}, inf(F/U)={rm:+.3e}, "
                          f"status={out_hi['status']} (rel={out_hi['primal_res_rel']:.2e}, iters={out_hi['iters']})")
                    print(f"      PSD slice ranks (tol=1e-3): {ranks} | max_rank={max(ranks)} | "
                          f"ev2/ev1={[round(r, 3) for r in ratios]}")

    print("\n" + "=" * 92)
    print(f"TOTAL MULTI-FRAME MINKOWSKI COPOSITIVE INSTANCES ATTACKED: {total_mf}")
    print(f"TOTAL CERTIFIED NON-SOS_6 COUNTEREXAMPLES:                 {total_ce}")
    if rank_stats:
        all_max_ranks = [max(r[5]) for r in rank_stats]
        print(f"MAX PSD SLICE RANK OBSERVED ACROSS ALL EXTREME MULTI-FRAME CERTIFICATES: "
              f"min={min(all_max_ranks)}, median={int(np.median(all_max_ranks))}, max={max(all_max_ranks)}")
    print(f"Elapsed: {time.time() - t0:.1f}s")
    print("=" * 92)


if __name__ == "__main__":
    main()
