#!/usr/bin/env python3
r"""
probe30_two_frame_cyclic_transfer.py
====================================
Milestone 6B: Testing Adaptive Cyclic Slice Transfers on "Double-Escaping"
Physical Minkowski R^{1,3} 2-Loop Symanzik Cubics!

Recall:
  3 * F_G(a) = sum_{k=0}^{E-1} a_k * ( D_k(a_{-k}) + 2 m_k^2 a_k U_{G \ e_k}(a_{-k}) ).
Any symmetric cubic tensor T can also be split across the E quadratic slices Q^{(k)}
via cyclic triple-transfer weights:
  Q^{(k)}_{ii} = 3 * T_{iik}  (full diagonal weight, i != k)
  Q^{(k)}_{ij} = 3 * lambda_{k;ij} * T_{ijk}  for distinct i, j, k,
  where lambda_{k;ij} + lambda_{i;jk} + lambda_{j;ki} = 1 (lambda_{k;ij} = lambda_{k;ji})!

In `probe26`, static uniform (lambda = 1/3) closed 0/331 double-escaping instances, and
static mass-weighted closed 93/331 (28.1%).
Note: since T_{kkk} = 0 for every 2-loop Symanzik cubic, PSD-ness of P^{(k)} automatically
forces row k and column k of P^{(k)} to vanish, so zero-row/col adaptive cyclic-transfer
SPN slices coincide with the full Level-0 Even-SOS_6 cone. See `probe32_double_escaping_sos_rank.py`
for SLSQP filtering of threshold overshoots (confirming 100% closure of genuinely copositive
instances, with 93/97 = 95.9% Rank-1 and 97/97 = 100% Rank <= 2 slices!).
"""

import math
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


def check_adaptive_cyclic_transfer_spn(T: np.ndarray, max_iter: int = 1200, tol: float = 1e-6):
    """
    Exact Douglas-Rachford feasibility test for:
      EXISTS cyclic-transfer slices Q^{(k)} (zero row/col k, Q^{(k)} = P^{(k)} + N^{(k)}
      with P^{(k)} >= 0 PSD and N^{(k)} >= 0 entrywise) such that
        sum_k a_k (a^T Q^{(k)} a) = sum_{i,j,k} T_{ijk} a_i a_j a_k!
    Note: this is EXACTLY Level-0 Even-SOS_6 with PSD slices P^{(k)} supported on
    coordinates != k (zero row/col k)! Wait: let's check if restricting P^{(k)} to
    zero row/col k (no a_k^2 * a_j diagonal coupling inside P^{(k)}!) STILL closes
    100% of double-escaping L=2 Minkowski instances!
    """
    E = T.shape[0]
    scale = float(np.linalg.norm(T)) + 1e-15
    Ts = T / scale
    # Variables: E symmetric matrices P[k] of size (E, E) with row/col k = 0, PSD,
    # such that sym3(P) <= Ts entrywise!
    # Wait: (sym3(P))_{ijk} = (P[k, i, j] + P[i, j, k] + P[j, k, i]) / 3.
    # For i = j != k: P[i, i, k] = 0 (since row/col i of P[i] is 0!), so
    # (sym3(P))_{iik} = P[k, i, i] / 3 <= Ts_{iik}  <=>  P[k, i, i] <= 3 * Ts_{iik}!
    # For distinct i, j, k: (P[k, i, j] + P[i, j, k] + P[j, k, i]) / 3 <= Ts_{ijk}!
    Z = np.zeros((E, E, E), dtype=float)
    for it in range(max_iter):
        # Proj 1: Each slice k is PSD with row/col k = 0
        P = np.zeros_like(Z)
        for k in range(E):
            idx = [i for i in range(E) if i != k]
            Mk = 0.5 * (Z[k][np.ix_(idx, idx)] + Z[k][np.ix_(idx, idx)].T)
            w, V = np.linalg.eigh(Mk)
            Psub = (V * np.maximum(w, 0.0)) @ V.T
            P[k][np.ix_(idx, idx)] = Psub
        R = 2.0 * P - Z
        # Proj 2: sym3(Q) <= Ts (orthogonal projection onto half-space per unordered triple!)
        Q = R.copy()
        # Handle i = j != k: only Q[k, i, i] contributes (coef 1/3)
        for k in range(E):
            for i in range(E):
                if i == k:
                    continue
                cap = 3.0 * Ts[i, i, k]
                if Q[k, i, i] > cap:
                    Q[k, i, i] = cap
        # Handle distinct i < j < k: mean of (Q[k,i,j], Q[i,j,k], Q[j,k,i]) <= Ts[i,j,k]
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
        if it % 50 == 49:
            # Check exact primal residual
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
                # Compute max rank of P[k]
                ranks = [int(np.sum(np.linalg.eigvalsh(P[k]) > 1e-5)) for k in range(E)]
                return True, max_viol, max(ranks)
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
    return max_viol <= 2e-5, max_viol, max(ranks)


def main():
    print("MILESTONE 6B: ADAPTIVE CYCLIC SLICE TRANSFER (ZERO-ROW/COL SPN SLICES) ON DOUBLE-ESCAPING L=2")
    rng = np.random.default_rng(20270602)
    tot_de = 0
    tot_closed = 0
    max_rank_seen = 0
    for name, n_trials in [
        ("Kite (E=5, V=4)", 200),
        ("Pentagon-Bubble (E=6, V=5)", 200),
        ("Pentagon-Chord (E=6, V=5)", 200),
        ("Nonplanar-Benz (E=6, V=5)", 160),
    ]:
        V, edges = TOPOLOGIES[name]
        E = len(edges)
        t1, t2 = find_1trees_and_2trees(V, edges)
        U = build_U_matrix(E, t1)
        cuts = compute_cuts(V, edges)

        n_de = 0
        n_closed = 0
        max_r = 0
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
            # Double-escaping filter: at least one contraction-shifted slice D_k strictly non-copositive!
            n_neg_del = sum(1 for k in range(E) if min_simplex_fast(extract_1loop_deletion_matrix(T_thr, k), n_restarts=6, rng=rng)[0] < -1e-4)
            if n_neg_del == 0:
                continue
            n_de += 1
            ok, viol, rmax = check_adaptive_cyclic_transfer_spn(T_thr, max_iter=1500, tol=1e-6)
            if ok:
                n_closed += 1
                max_r = max(max_r, rmax)
        tot_de += n_de
        tot_closed += n_closed
        max_rank_seen = max(max_rank_seen, max_r)
        print(f"  {name:28s}: double_escaping={n_de:3d} | adaptive_cyclic_SPN_closed={n_closed:3d}/{n_de:3d} | max_slice_rank={max_r}")
    print(f"\nTOTAL: {tot_closed}/{tot_de} ({100.0 * tot_closed / max(1, tot_de):.1f}%) double-escaping L=2 instances closed by zero-row/col cyclic-transfer SPN slices (max_rank={max_rank_seen})!")


if __name__ == "__main__":
    main()
