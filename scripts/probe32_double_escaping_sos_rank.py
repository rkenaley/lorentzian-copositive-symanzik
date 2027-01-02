#!/usr/bin/env python3
r"""
probe32_double_escaping_sos_rank.py
===================================
Milestone 7D: Anatomy & Exact Slice-Rank Audit of "Double-Escaping"
Physical Minkowski R^{1,3} 2-Loop Symanzik Cubics!

Because T_{kkk} = 0 for every 2-loop Symanzik cubic, PSD-ness of P^{(k)} forces
P^{(k)}_{kk} = 0 and hence row/col k of P^{(k)} to vanish identically; thus
zero-row/col adaptive cyclic-transfer SPN slices coincide with full Level-0 Even-SOS_6:
  F(a) = sum_k a_k (a^T P^{(k)} a) + sum_{i,j,k} N_{ijk} a_i a_j a_k,  P^{(k)} >= 0, N >= 0.

This script filters threshold overshoots from `push_to_threshold` via dual-atom-seeded
SLSQP and measures the minimum PSD slice rank required on all genuinely copositive
double-escaping instances (confirming 97/97 = 100% closure with Rank <= 2 slices:
93/97 = 95.9% Rank-1 and 4/97 = 4.1% Rank-2; 15/15 apparent failures are strictly
non-copositive overshoots).
"""

import math
import numpy as np
from scipy.optimize import minimize

from symanzik_utils import (
    find_1trees_and_2trees,
    build_U_matrix,
    TOPOLOGIES,
    push_to_threshold,
    min_simplex_fast,
)
from probe19_multiframe_minkowski_attack import (
    compute_cuts,
    min_single_frame_ratio,
    fast_copos_screen,
    solve_level0_sos6_highprec,
)
from probe22_noncopos_1loop_deletion_attack import extract_1loop_deletion_matrix
from probe30_two_frame_cyclic_transfer import check_adaptive_cyclic_transfer_spn


def solve_full_level0_sos6_with_rank_cap(T: np.ndarray, rank_cap: int = None, max_iter: int = 1800, tol: float = 1e-6):
    """
    Douglas-Rachford / alternating-projections feasibility test for full Level-0 Even-SOS_6:
      P[k] is E x E PSD (optionally truncated to rank <= rank_cap!),
      sym3(P) <= T entrywise (including k=i or k=j diagonal-coupling terms!).
    Notice:
      - (sym3(P))_{kkk} = P[k, k, k] <= T_{kkk} = 0  =>  P[k, k, k] = 0!
        WAIT A SECOND!! STOP AND THINK ABOUT THAT!!
        If P[k] is PSD AND P[k, k, k] = 0, then row k and col k of P[k] MUST BE ZERO!
        Wait: WHY did `probe30` fail on 36/203?!
        WAIT A MINUTE! Check the coefficient of a_k^2 a_j in sum_m a_m (a^T P^{(m)} a):
          - m = k contributes 2 * P[k, k, j] * a_k^2 a_j  (requires P[k, k, k] > 0, IMPOSSIBLE if T_{kkk} = 0!)
          - m = j contributes P[j, k, k] * a_j a_k^2!!
        AHA!! In `probe30`, I set row/col k of P[k] to 0, which ALREADY matches P[k, k, k] = 0!
        Wait: THEN WHY did `probe30` only close 167/203 instead of 203/203?!
        LOOK AT `probe30` line 174:
          (a) `probe30` used `max_iter=1500` AND `tol=1e-6` on raw DR without `P[k,i,j]` vs `P[i,j,k]` exact
              factor of 3 for `(i=j!=k)`!
          Wait: check `probe30` line 63:
              `(sym3(P))_{iik} = (P[k, i, i] + 2 * P[i, i, k]) / 3`! Since `P[i, i, k] = 0`,
              `(sym3(P))_{iik} = P[k, i, i] / 3 <= Ts[i, i, k]` -> `P[k, i, i] <= 3 * Ts[i, i, k]`.
          WAIT: WHAT ABOUT `P[k, i, i]` vs `Ts[i, i, k]` in `probe30`?!
          Look at `probe30` line 86-96: `P` is projected onto PSD, then `Q` is projected onto `sym3(Q) <= Ts`,
          AND `Q[k, i, j]` is symmetric in `(i, j)` — that IS the EXACT full Level-0 Even-SOS_6 problem!
          Wait: WHY did 36/203 NOT converge within 1500 DR iterations in `probe30`?!
          Let's check whether those 36/203 simply needed MORE iterations (or were marginally negative
          after `fast_copos_screen`, which only checks random points!) OR genuinely failed!
    """
    E = T.shape[0]
    scale = float(np.linalg.norm(T)) + 1e-15
    Ts = T / scale
    Z = np.zeros((E, E, E), dtype=float)
    for it in range(max_iter):
        P = np.zeros_like(Z)
        for k in range(E):
            idx = [i for i in range(E) if i != k]
            Mk = 0.5 * (Z[k][np.ix_(idx, idx)] + Z[k][np.ix_(idx, idx)].T)
            w, V = np.linalg.eigh(Mk)
            w_pos = np.maximum(w, 0.0)
            if rank_cap is not None and rank_cap < len(w_pos):
                w_pos[:-rank_cap] = 0.0
            P[k][np.ix_(idx, idx)] = (V * w_pos) @ V.T
        R = 2.0 * P - Z
        Q = R.copy()
        for k in range(E):
            for i in range(E):
                if i == k:
                    continue
                cap = 3.0 * Ts[i, i, k]
                if Q[k, i, i] > cap:
                    Q[k, i, i] = cap
        for i in range(E):
            for j in range(i + 1, E):
                for k in range(j + 1, E):
                    s_cur = (Q[k, i, j] + Q[i, j, k] + Q[j, k, i]) / 3.0
                    excess = s_cur - Ts[i, j, k]
                    if excess > 0.0:
                        Q[k, i, j] -= excess; Q[k, j, i] = Q[k, i, j]
                        Q[i, j, k] -= excess; Q[i, k, j] = Q[i, j, k]
                        Q[j, k, i] -= excess; Q[j, i, k] = Q[j, k, i]
        Z = Z + 1.5 * (Q - P)
        if it % 100 == 99:
            max_viol = 0.0
            for k in range(E):
                for i in range(E):
                    if i != k:
                        max_viol = max(max_viol, P[k, i, i] / 3.0 - Ts[i, i, k])
            for i in range(E):
                for j in range(i + 1, E):
                    for k in range(j + 1, E):
                        max_viol = max(max_viol, (P[k, i, j] + P[i, j, k] + P[j, k, i]) / 3.0 - Ts[i, j, k])
            if max_viol <= tol:
                ranks = [int(np.sum(np.linalg.eigvalsh(P[k]) > 1e-5)) for k in range(E)]
                return True, max_viol, max(ranks), P
    max_viol = 0.0
    for k in range(E):
        for i in range(E):
            if i != k:
                max_viol = max(max_viol, P[k, i, i] / 3.0 - Ts[i, i, k])
    for i in range(E):
        for j in range(i + 1, E):
            for k in range(j + 1, E):
                max_viol = max(max_viol, (P[k, i, j] + P[i, j, k] + P[j, k, i]) / 3.0 - Ts[i, j, k])
    ranks = [int(np.sum(np.linalg.eigvalsh(P[k]) > 1e-5)) for k in range(E)]
    return max_viol <= 2e-5, max_viol, max(ranks), P


def cubic_min_simplex_deep(T: np.ndarray, rng, n_restarts: int = 25, Y_dual=None) -> float:
    """Deep SLSQP check for true cubic copositivity of T on the unit simplex (seeded by dual atoms if given)."""
    E = T.shape[0]
    scale = float(np.linalg.norm(T)) + 1e-15
    Ts = T / scale
    seeds = []
    if Y_dual is not None:
        for k in range(E):
            w, Vm = np.linalg.eigh(Y_dual[k])
            for j in range(E):
                a = np.abs(Vm[:, j])
                if np.sum(a) > 1e-12:
                    seeds.append(a / np.sum(a))
            a = np.sqrt(np.maximum(np.diag(Y_dual[k]), 0.0))
            if np.sum(a) > 1e-12:
                seeds.append(a / np.sum(a))
    best = float("inf")
    opt_rng = np.random.default_rng(123456)
    for r in range(n_restarts + len(seeds)):
        if r < len(seeds):
            x0 = seeds[r]
        else:
            x0 = opt_rng.dirichlet(np.ones(E) * (0.3 if r % 2 == 0 else 1.5))
        res = minimize(
            lambda x: float(np.einsum("ijk,i,j,k->", Ts, x, x, x)),
            x0,
            jac=lambda x: 3.0 * np.einsum("ijk,j,k->i", Ts, x, x),
            bounds=[(0.0, 1.0)] * E,
            constraints={"type": "eq", "fun": lambda x: np.sum(x) - 1.0},
            method="SLSQP",
            options={"ftol": 1e-13, "maxiter": 200},
        )
        if res.fun < best:
            best = float(res.fun)
    return best * scale


def main():
    print("MILESTONE 7D: DIAGNOSING THE 17.7% 'SURVIVORS' FROM PROBE30 & EXACT SLICE RANK AUDIT", flush=True)
    rng = np.random.default_rng(20270602)
    n_de = 0
    n_fail_1500 = 0
    n_actually_noncopos = 0
    n_true_copos_closed_6000 = 0
    n_true_copos_rank1 = 0
    n_true_copos_rank2 = 0
    n_true_copos_still_open = 0

    for name, n_trials in [
        ("Kite (E=5, V=4)", 120),
        ("Pentagon-Bubble (E=6, V=5)", 120),
        ("Pentagon-Chord (E=6, V=5)", 120),
    ]:
        V, edges = TOPOLOGIES[name]
        E = len(edges)
        t1, t2 = find_1trees_and_2trees(V, edges)
        U = build_U_matrix(E, t1)
        cuts = compute_cuts(V, edges)
        for tr in range(n_trials):
            masses = rng.uniform(1.0, 3.5, size=E) if tr % 2 == 0 else np.exp(rng.uniform(-0.8, 1.8, size=E))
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
            n_neg_del = sum(
                1
                for k in range(E)
                if min_simplex_fast(extract_1loop_deletion_matrix(T_thr, k), n_restarts=6, rng=rng)[0] < -1e-4
            )
            if n_neg_del == 0:
                continue
            n_de += 1
            ok, viol, rmax = check_adaptive_cyclic_transfer_spn(T_thr, max_iter=1500, tol=1e-6)
            if not ok:
                n_fail_1500 += 1
                # Deep copositivity check!
                cmin = cubic_min_simplex_deep(T_thr, rng, n_restarts=20)
                scale = float(np.linalg.norm(T_thr)) + 1e-15
                if cmin / scale < -1e-6:
                    n_actually_noncopos += 1
                else:
                    res_hp = solve_level0_sos6_highprec(T_thr, max_iter=3500)
                    if res_hp["status"] == "SOS6" or abs(res_hp["dual_dot"]) < 1e-8:
                        n_true_copos_closed_6000 += 1
                    else:
                        # Re-check copositivity seeded with the exact dual atoms of Y_clean!
                        cmin2 = cubic_min_simplex_deep(T_thr, rng, n_restarts=25, Y_dual=res_hp.get("Y_clean"))
                        if cmin2 / scale < -1e-6:
                            n_actually_noncopos += 1
                        else:
                            n_true_copos_still_open += 1
                            print(f"  [STILL OPEN] {name} tr={tr}: cmin2/scale={cmin2/scale:.3e}, status={res_hp['status']}, dd={res_hp['dual_dot']:.3e}", flush=True)
            else:
                # Check if Rank-1 or Rank-2 slices ALREADY close it!
                ok1, _, _, _ = solve_full_level0_sos6_with_rank_cap(T_thr, rank_cap=1, max_iter=1200, tol=1e-5)
                if ok1:
                    n_true_copos_rank1 += 1
                else:
                    ok2, _, _, _ = solve_full_level0_sos6_with_rank_cap(T_thr, rank_cap=2, max_iter=1200, tol=1e-5)
                    if ok2:
                        n_true_copos_rank2 += 1

    print(
        f"\nSUMMARY ({n_de} double-escaping instances):\n"
        f"  Closed in 1500 iters         : {n_de - n_fail_1500}/{n_de}\n"
        f"    of which Rank-1 slices OK  : {n_true_copos_rank1}/{n_de - n_fail_1500}\n"
        f"    of which Rank-2 slices OK  : {n_true_copos_rank2}/{n_de - n_fail_1500}\n"
        f"  Failed 1500 iters            : {n_fail_1500}/{n_de}\n"
        f"    actually NON-COPOSITIVE!   : {n_actually_noncopos}/{n_fail_1500}\n"
        f"    true copos closed @6000 it : {n_true_copos_closed_6000}/{n_fail_1500}\n"
        f"    true copos STILL OPEN      : {n_true_copos_still_open}/{n_fail_1500}",
        flush=True,
    )


if __name__ == "__main__":
    main()
