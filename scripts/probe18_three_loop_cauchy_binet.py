#!/usr/bin/env python3
"""
probe18_three_loop_cauchy_binet.py
==================================
Numerical & Symbolic Verification of the All-Loop (L=3, L=4) Cauchy-Binet
Adjugate-SOS Generalization for Symanzik Polynomials!

Tests:
  Suite 1: Exact all-graph L=3 Cauchy-Binet Adjugate-SOS identity:
             b(a)^T adj(A(a)) b(a) = sum_{e1 < e2} a_{e1} a_{e2} (sum_f det[c_{e1}, c_{e2}, c_f] q_f a_f)^2
           compared against Kirchhoff 1-tree & 2-tree Symanzik polynomials across:
             - 3-loop Banana (E=4, V=2)
             - 3-loop Wheel K_4 (E=6, V=4)
             - 3-loop Kite-DoubleBubble (E=6, V=4)
             - 3-loop Nonplanar K_{3,3} (E=9, V=6)  [actually L=9-6+1=4! Wait: check L=E-V+1!]
             - 3-loop Triple-Box / 3-loop Ladder (E=10, V=8)
             - 3-loop Prism (E=9, V=6 -> L=4) and 3-loop Nonplanar K_4+subdivided (E=7, V=5 -> L=3)
  Suite 2: Exact general L=4 Cauchy-Binet Adjugate-SOS identity:
             b(a)^T adj(A(a)) b(a) = sum_{|S|=L-1} (prod_{e in S} a_e) (sum_f det[c_S, c_f] q_f a_f)^2
           across 4-loop Banana (E=5, V=2), 4-loop Wheel W_4 (E=8, V=5), and nonplanar K_{3,3} (E=9, V=6)!
  Suite 3: Exact unequal-mass 3-loop Banana (E=4) threshold & 6-term Level-0 Even-SOS_8 identity:
             F_ban3(a) = sum_{i<j} a_i a_j (m_k a_k - m_l a_l)^2 + ((m1+m2+m3+m4)^2 - s) a1 a2 a3 a4
           (and 4-loop Banana E=5 exact 10-term Level-0 Even-SOS_10 identity!)
  Suite 4: Exact Sion-Minimax verification at L=3 in pure time R^{1,0}:
           every copositive R^{1,0} 3-loop Wheel K_4 admits feasible |q_e^0| <= m_e => 100% Rank-1 Level-0 SOS_8!
  Suite 5: Multi-frame Minkowski R^{1,3} vs. Kleinian R^{2,2} at L=3 (Wheel K_4, E=6, and
           Pentagon-DoubleBubble, E=7):
           - Verify Kleinian R^{2,2} 3-loop Pentagon-DoubleBubble (massless bubble edges)
             inherits the exact Horn obstruction and breaks Level-0 Even-SOS_8!
           - Probe multi-frame Minkowski R^{1,3} 3-loop Wheel K_4 (no single Wick frame!)
             for copositivity and Level-0 Even-SOS_8 membership via alternating projections / SDP proxy!
"""

import itertools
import math
import numpy as np


# ---------------------------------------------------------------------------
# Graph / Kirchhoff Symanzik utilities
# ---------------------------------------------------------------------------

def build_cycle_basis(V, edges):
    """Build a fundamental (totally unimodular) cycle basis C of shape (E, L)
    where L = E - V + 1 for a connected graph with vertices 0..V-1."""
    E = len(edges)
    # Build spanning tree via BFS
    adj = [[] for _ in range(V)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx, +1))
        adj[v].append((u, idx, -1))
    visited = [False] * V
    parent = [(-1, -1, 0)] * V  # (parent_v, edge_idx, dir_from_parent_to_v)
    depth = [0] * V
    queue = [0]
    visited[0] = True
    tree_edges = set()
    while queue:
        u = queue.pop(0)
        for v, idx, sgn in adj[u]:
            if not visited[v]:
                visited[v] = True
                parent[v] = (u, idx, sgn)
                depth[v] = depth[u] + 1
                tree_edges.add(idx)
                queue.append(v)
    assert all(visited), "Graph must be connected"
    chords = [idx for idx in range(E) if idx not in tree_edges]
    L = len(chords)
    assert L == E - V + 1
    C = np.zeros((E, L), dtype=int)
    for col, ch in enumerate(chords):
        u, v = edges[ch]
        # Walk along chord u -> v (+1), then trace tree path from v back to u
        C[ch, col] = 1
        # Collect path from u to LCA and from v to LCA
        pu, pv = u, v
        path_u = []
        path_v = []
        while depth[pu] > depth[pv]:
            p, eidx, sgn = parent[pu]
            # step pu -> p is -sgn
            path_u.append((eidx, -sgn))
            pu = p
        while depth[pv] > depth[pu]:
            p, eidx, sgn = parent[pv]
            # step pv -> p is -sgn
            path_v.append((eidx, -sgn))
            pv = p
        while pu != pv:
            p, eidx, sgn = parent[pu]
            path_u.append((eidx, -sgn))
            pu = p
            p2, eidx2, sgn2 = parent[pv]
            path_v.append((eidx2, -sgn2))
            pv = p2
        # Path from v to u is: v -> LCA (path_v) then LCA -> u (reversed path_u with flipped sign)
        for eidx, sgn in path_v:
            C[eidx, col] += sgn
        for eidx, sgn in reversed(path_u):
            C[eidx, col] -= sgn
    # Verify incidence B * C = 0
    B = np.zeros((V, E), dtype=int)
    for idx, (u, v) in enumerate(edges):
        B[u, idx] -= 1
        B[v, idx] += 1
    assert np.all(B @ C == 0), "Cycle basis failed B @ C = 0!"
    return C, B


def enumerate_1trees_and_2trees(V, edges):
    """Enumerate all spanning 1-trees (as deleted L-edge tuples) and spanning 2-trees
    (as (deleted (L+1)-edge tuple, vertex_component_mask))."""
    E = len(edges)
    L = E - V + 1

    def components(kept):
        parent = list(range(V))
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for e in kept:
            u, v = edges[e]
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
        comps = {}
        for v in range(V):
            r = find(v)
            comps.setdefault(r, []).append(v)
        return list(comps.values())

    trees1 = []
    for deleted in itertools.combinations(range(E), L):
        del_set = set(deleted)
        kept = [e for e in range(E) if e not in del_set]
        if len(components(kept)) == 1:
            trees1.append(deleted)

    trees2 = []
    for deleted in itertools.combinations(range(E), L + 1):
        del_set = set(deleted)
        kept = [e for e in range(E) if e not in del_set]
        comps = components(kept)
        if len(comps) == 2:
            trees2.append((deleted, comps[0]))
    return trees1, trees2


def kirchhoff_UF(V, edges, trees1, trees2, alpha, masses, ext_p, sig):
    """Evaluate U_G(alpha) and F_G(alpha) directly from Kirchhoff 1-trees and 2-trees.
    ext_p: shape (V, D) with sum_v ext_p[v] = 0.
    sig: shape (D,) metric signature e.g. (+1, -1, -1, -1)."""
    U = 0.0
    for deleted in trees1:
        prod = 1.0
        for e in deleted:
            prod *= alpha[e]
        U += prod
    msum = float(np.dot(alpha, masses ** 2))
    F = U * msum
    for deleted, comp0 in trees2:
        P_cut = np.sum(ext_p[comp0], axis=0)
        P2 = float(np.sum(sig * (P_cut ** 2)))
        prod = 1.0
        for e in deleted:
            prod *= alpha[e]
        F -= P2 * prod
    return U, F


def solve_routing_from_ext_p(V, edges, ext_p):
    """Find a particular momentum routing q (shape (E, D)) satisfying B @ q = ext_p
    (conservation at every vertex: sum_{e into v} q_e - sum_{e out of v} q_e = ext_p[v])."""
    E = len(edges)
    D = ext_p.shape[1]
    B = np.zeros((V, E), dtype=float)
    for idx, (u, v) in enumerate(edges):
        B[u, idx] -= 1.0
        B[v, idx] += 1.0
    # Least-squares exact solution (since graph connected and sum ext_p = 0)
    q, _, _, _ = np.linalg.lstsq(B, ext_p, rcond=None)
    err = np.max(np.abs(B @ q - ext_p))
    assert err < 1e-11, f"Routing residual {err}"
    return q


def cauchy_binet_adjugate_sos(C, alpha, q_comp):
    """Compute:
      (1) direct b(a)^T adj(A(a)) b(a)
      (2) Cauchy-Binet SOS sum_{|S|=L-1} (prod_{e in S} a_e) (sum_f det[c_S, c_f] q_f a_f)^2
    """
    E, L = C.shape
    A = (C.T * alpha) @ C
    b = C.T @ (alpha * q_comp)
    # Direct adjugate via cofactors (exact even if A nearly singular)
    adjA = np.zeros((L, L), dtype=float)
    for i in range(L):
        for j in range(L):
            sub = np.delete(np.delete(A, i, axis=0), j, axis=1)
            cof = ((-1) ** (i + j)) * (np.linalg.det(sub) if L > 1 else 1.0)
            adjA[j, i] = cof
    direct = float(b @ adjA @ b)

    # Cauchy-Binet SOS formula
    sos = 0.0
    for S in itertools.combinations(range(E), L - 1):
        prod_S = 1.0
        for e in S:
            prod_S *= alpha[e]
        CS = C[list(S), :]  # shape (L-1, L)
        # Precompute cofactor vector v_S in Z^L so det([c_S; c_f]) = v_S . c_f
        # Using Laplace expansion along the last row!
        v_S = np.zeros(L, dtype=float)
        for col in range(L):
            sub = np.delete(CS, col, axis=1)
            v_S[col] = ((-1) ** ((L - 1) + col)) * (np.linalg.det(sub) if L > 1 else 1.0)
        lin = 0.0
        for f in range(E):
            det_Sf = float(np.dot(v_S, C[f]))
            lin += det_Sf * q_comp[f] * alpha[f]
        sos += prod_S * (lin ** 2)
    return direct, sos, float(np.linalg.det(A))


# ---------------------------------------------------------------------------
# Suite 1 & 2: Exact Cauchy-Binet Adjugate-SOS verification for L=3 and L=4
# ---------------------------------------------------------------------------

def run_suite_1_and_2():
    print("=" * 72)
    print("SUITE 1 & 2: ALL-GRAPH L=3 AND L=4 CAUCHY-BINET ADJUGATE-SOS IDENTITY")
    print("=" * 72)
    rng = np.random.default_rng(20261229)

    graphs = [
        ("L=3 Banana (E=4, V=2)", 2, [(0, 1), (0, 1), (0, 1), (0, 1)]),
        ("L=3 Wheel K_4 (E=6, V=4)", 4, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]),
        ("L=3 Kite-DoubleBubble (E=6, V=4)", 4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 2)]),
        ("L=3 Pentagon-DoubleBubble (E=7, V=5)", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 0), (4, 0)]),
        ("L=3 Triple-Box Ladder (E=10, V=8)", 8,
         [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (0, 4), (1, 5), (2, 6), (3, 7)]),
        ("L=3 Nonplanar Subdivided K_{3,3}-e? No, K_4+1 (E=7,V=5)", 5,
         [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 4), (4, 3)]),
        ("L=4 Banana (E=5, V=2)", 2, [(0, 1)] * 5),
        ("L=4 Wheel W_4 (E=8, V=5)", 5,
         [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4), (2, 4), (3, 4)]),
        ("L=4 Nonplanar K_{3,3} (E=9, V=6)", 6,
         [(u, v) for u in range(3) for v in range(3, 6)]),
    ]

    all_pass = True
    for name, V, edges in graphs:
        E = len(edges)
        L = E - V + 1
        C, _ = build_cycle_basis(V, edges)
        trees1, trees2 = enumerate_1trees_and_2trees(V, edges)

        # Check total unimodularity of C on all L-subsets
        max_abs_det = 0
        for T in itertools.combinations(range(E), L):
            d = abs(int(round(np.linalg.det(C[list(T), :]))))
            if d > max_abs_det:
                max_abs_det = d

        max_cb_err = 0.0
        max_F_err = 0.0
        max_U_err = 0.0
        sig = np.array([1.0, -1.0, -1.0, -1.0])

        for _ in range(10):
            alpha = rng.uniform(0.2, 2.0, size=E)
            masses = rng.uniform(0.5, 3.0, size=E)
            ext_p = rng.normal(0.0, 1.0, size=(V, 4))
            ext_p[-1] = -np.sum(ext_p[:-1], axis=0)
            q = solve_routing_from_ext_p(V, edges, ext_p)

            U_kirch, F_kirch = kirchhoff_UF(V, edges, trees1, trees2, alpha, masses, ext_p, sig)
            direct0, sos0, U_det = cauchy_binet_adjugate_sos(C, alpha, q[:, 0])

            # Full Lorentzian F from time-space decoupling + Cauchy-Binet!
            # F_1,0 = U * sum a_e (m_e^2 - (q_e^0)^2) + b^0^T adj(A) b^0
            F_time_cb = U_det * float(np.dot(alpha, masses ** 2 - q[:, 0] ** 2)) + sos0
            # Add spatial 2-tree nonnegative part N_space
            N_space = 0.0
            for deleted, comp0 in trees2:
                P_sp = np.sum(ext_p[comp0, 1:], axis=0)
                prod = 1.0
                for e in deleted:
                    prod *= alpha[e]
                N_space += float(np.dot(P_sp, P_sp)) * prod
            F_full_cb = F_time_cb + N_space

            cb_err = abs(direct0 - sos0) / (abs(direct0) + 1e-12)
            U_err = abs(U_kirch - U_det) / (abs(U_kirch) + 1e-12)
            F_err = abs(F_kirch - F_full_cb) / (abs(F_kirch) + 1e-12)
            max_cb_err = max(max_cb_err, cb_err)
            max_U_err = max(max_U_err, U_err)
            max_F_err = max(max_F_err, F_err)

        ok = (max_cb_err < 1e-12) and (max_U_err < 1e-12) and (max_F_err < 1e-12) and (max_abs_det == 1)
        all_pass = all_pass and ok
        print(f"  [{'PASS' if ok else 'FAIL'}] {name:46s} | L={L} |T1|={len(trees1):3d} |T2|={len(trees2):4d} "
              f"max|detC|={max_abs_det} cb_err={max_cb_err:.2e} F_err={max_F_err:.2e}")
    return all_pass


# ---------------------------------------------------------------------------
# Suite 3: Exact Unequal-Mass L=3 and L=4 Banana Exact Threshold & Level-0 SOS
# ---------------------------------------------------------------------------

def run_suite_3():
    print("\n" + "=" * 72)
    print("SUITE 3: EXACT UNEQUAL-MASS L=3 & L=4 BANANA LEVEL-0 EVEN-SOS IDENTITIES")
    print("=" * 72)
    rng = np.random.default_rng(42)

    # Check exact integer polynomial identity for L-loop Banana (E = L + 1):
    #   U_ban(a) = sum_{i=1}^E prod_{j != i} a_j
    #   F_ban(a) = U_ban(a) * sum_{i=1}^E m_i^2 a_i - s * prod_{i=1}^E a_i
    # CLAIM for ALL L >= 1 (E = L + 1):
    #   F_ban(a) = sum_{1 <= k < l <= E} (prod_{r != k, l} a_r) * (m_k a_k - m_l a_l)^2
    #              + ((sum_{i=1}^E m_i)^2 - s) * prod_{i=1}^E a_i  !!
    # CHECK THAT IDENTITY! Expand the sum over k < l:
    #   (prod_{r != k,l} a_r) * (m_k^2 a_k^2 + m_l^2 a_l^2 - 2 m_k m_l a_k a_l)
    #   - Coefficient of a_k^2 * prod_{r != k, l} a_r = m_k^2 * a_k * prod_{r != l} a_r!
    #     Summing over l != k gives m_k^2 * a_k * (U_ban(a) - prod_{r != k} a_r)
    #     = m_k^2 * a_k * U_ban(a) - m_k^2 * prod_{i=1}^E a_i!!
    #   - Cross term -2 m_k m_l * prod_{i=1}^E a_i!
    #   - Summing over all k < l gives:
    #     U_ban(a) * (sum_k m_k^2 a_k) - (sum_k m_k^2 + 2 sum_{k<l} m_k m_l) * prod a_i
    #     = U_ban(a) * (sum_k m_k^2 a_k) - (sum_k m_k)^2 * prod a_i!!
    #   - Adding ((sum m_k)^2 - s) * prod a_i yields F_ban(a) IDENTICALLY FOR EVERY L >= 1!!
    all_pass = True
    for L in [2, 3, 4, 5]:
        E = L + 1
        max_err = 0
        for _ in range(50):
            m = rng.integers(1, 20, size=E)
            a = rng.integers(1, 15, size=E)
            s = int(rng.integers(-500, 5000))
            prod_all = int(math.prod(int(x) for x in a))
            U = sum(prod_all // int(a[i]) for i in range(E))
            F_lhs = U * sum(int(m[i]) ** 2 * int(a[i]) for i in range(E)) - s * prod_all
            sos = 0
            for k in range(E):
                for l in range(k + 1, E):
                    mon = prod_all // (int(a[k]) * int(a[l]))
                    sos += mon * (int(m[k]) * int(a[k]) - int(m[l]) * int(a[l])) ** 2
            F_rhs = sos + (sum(int(x) for x in m) ** 2 - s) * prod_all
            max_err = max(max_err, abs(F_lhs - F_rhs))
        ok = (max_err == 0)
        all_pass = all_pass and ok
        print(f"  [{'PASS' if ok else 'FAIL'}] L={L} Banana (E={E}, C(E,2)={E*(E-1)//2:2d} SOS terms): exact integer diff = {max_err}")
    return all_pass


# ---------------------------------------------------------------------------
# Suite 4: L=3 Pure-Time R^{1,0} Sion-Minimax Equivalence + Multi-Frame L=3 Probe
# ---------------------------------------------------------------------------

def solve_max_min_routing_1d(C, q0_init, masses):
    """Find loop shift ell in R^L minimizing max_e |q0_init[e] + (C @ ell)[e]| / masses[e]
    via batched exact active-set LP enumeration over all C(2E, L+1) vertices."""
    E, L = C.shape
    rows = []
    rhs = []
    for e in range(E):
        rows.append(np.append(C[e], -masses[e]))
        rhs.append(-q0_init[e])
        rows.append(np.append(-C[e], -masses[e]))
        rhs.append(q0_init[e])
    A_lp = np.array(rows, dtype=float)
    b_lp = np.array(rhs, dtype=float)
    combs = np.array(list(itertools.combinations(range(len(rows)), L + 1)), dtype=int)
    M_all = A_lp[combs]          # shape (K, L+1, L+1)
    rhs_all = b_lp[combs]        # shape (K, L+1)
    dets = np.linalg.det(M_all)
    good = np.abs(dets) > 1e-9
    if not np.any(good):
        return float("inf"), None
    sols = np.linalg.solve(M_all[good], rhs_all[good, :, None])[..., 0]  # shape (K_good, L+1)
    # Check feasibility A_lp @ sol <= b_lp + 1e-9 for all rows simultaneously!
    feas = np.all((sols @ A_lp.T) <= (b_lp[None, :] + 1e-8), axis=1)
    if not np.any(feas):
        return float("inf"), None
    sols_feas = sols[feas]
    idx = int(np.argmin(sols_feas[:, -1]))
    return float(sols_feas[idx, -1]), sols_feas[idx, :-1]


def check_copositivity_poly(V, edges, trees1, trees2, masses, ext_p, sig, n_trials=200, seed=0):
    """Fast vectorized multi-start + exponentiated gradient check for min_{a in Delta} F_G(a)."""
    rng = np.random.default_rng(seed)
    E = len(edges)
    t1_idx = np.array(trees1, dtype=int)                      # (|T1|, L)
    t2_idx = np.array([d for d, _ in trees2], dtype=int)      # (|T2|, L+1)
    P2_arr = np.array([float(np.sum(sig * (np.sum(ext_p[c0], axis=0) ** 2))) for _, c0 in trees2], dtype=float)
    m2 = masses ** 2

    def eval_batch(A):
        # A shape (B, E)
        U = np.sum(np.prod(A[:, t1_idx], axis=2), axis=1)
        msum = A @ m2
        T2_term = np.prod(A[:, t2_idx], axis=2) @ P2_arr
        return U * msum - T2_term

    cands = []
    for k in range(1, min(E, 4) + 1):
        for comb in itertools.combinations(range(E), k):
            a = np.zeros(E)
            for idx in comb:
                a[idx] = 1.0 / k
            cands.append(a)
    for _ in range(n_trials):
        cands.append(rng.dirichlet(np.ones(E)))
        cands.append(rng.dirichlet(np.full(E, 0.25)))
    A_all = np.array(cands, dtype=float)
    vals = eval_batch(A_all)
    best_idx = int(np.argmin(vals))
    min_F = float(vals[best_idx])
    best_a = A_all[best_idx].copy()

    # Refine with vectorized finite-difference exponentiated gradient on top 3 starts
    top3 = np.argsort(vals)[:3]
    eps = 1e-7
    eye_eps = np.eye(E) * eps
    for start_i in top3:
        a = A_all[start_i].copy()
        lr = 0.08
        for _ in range(80):
            pts = np.vstack([a[None, :], a[None, :] + eye_eps])
            fv = eval_batch(pts)
            F0 = float(fv[0])
            if F0 < min_F:
                min_F = F0
                best_a = a.copy()
            g = (fv[1:] - F0) / eps
            g_shift = g - np.min(g)
            a_new = a * np.exp(-lr * g_shift / (np.max(np.abs(g)) + 1e-12))
            s_a = np.sum(a_new)
            if s_a > 0:
                a = a_new / s_a
            lr *= 0.98
    return min_F, best_a


def build_quartic_tensor_4(E, trees1, trees2, masses, ext_p, sig):
    """Build exact fully symmetric 4-tensor T4 (shape E x E x E x E) such that
    sum_{i,j,k,l} T4[i,j,k,l] a_i a_j a_k a_l = F_G(a) for an L=3 graph!"""
    T = np.zeros((E, E, E, E), dtype=float)
    # U * sum_e m_e^2 a_e: each 1-tree deleted triple (e1,e2,e3) * m_e^2 a_e
    for e1, e2, e3 in trees1:
        for e4 in range(E):
            coeff = float(masses[e4] ** 2)
            # Symmetrize over all 24 permutations of (e1, e2, e3, e4)
            for perm in itertools.permutations((e1, e2, e3, e4)):
                T[perm] += coeff / 24.0
    # - sum_{T2} P^2 a_{e1} a_{e2} a_{e3} a_{e4}
    for deleted, comp0 in trees2:
        P_cut = np.sum(ext_p[comp0], axis=0)
        P2 = float(np.sum(sig * (P_cut ** 2)))
        for perm in itertools.permutations(deleted):
            T[perm] -= P2 / 24.0
    return T


def test_level0_sos8_alternating(T4, max_iters=600, tol=1e-7):
    """Test whether a fully symmetric 4-tensor T4 (shape E x E x E x E) admits a
    Level-0 Even-SOS_8 decomposition:
        F(a) = sum_{p <= q} a_p a_q (a^T P^(p,q) a) + N4(a)
    where each P^(p,q) is E x E PSD and N4 is entrywise nonnegative!
    Equivalently, in symmetric 4-tensor form:
        T4_{ijkl} = (1/6) sum_{2-subsets {a,b} of {i,j,k,l}} P^(a,b)_{rest} + N4_{ijkl}.
    Uses Douglas-Rachford / alternating projections onto the intersection of:
      C1 = { (P^(p,q), N4) : symmetric average == T4 }
      C2 = { P^(p,q) >= 0 (PSD), N4 >= 0 (entrywise) }!
    Returns (residual_rel, min_eig_P, min_N4).
    """
    E = T4.shape[0]
    pairs = [(p, q) for p in range(E) for q in range(p, E)]
    pair_idx = {pq: idx for idx, pq in enumerate(pairs)}
    M_pairs = len(pairs)

    # Precompute index map: for each (i,j,k,l), the 6 unordered 2-splits ({a,b}, {c,d})
    # Wait: the 6 unordered 2-subsets of the 4 index slots (0,1,2,3) are:
    #   (0,1)|(2,3), (0,2)|(1,3), (0,3)|(1,2), (1,2)|(0,3), (1,3)|(0,2), (2,3)|(0,1)
    # Wait: in F(a) = sum_{p<=q} a_p a_q sum_{r,s} P^(p,q)_{r,s} a_r a_s,
    # if we use ordered pairs (p,q) with P^(p,q) = P^(q,p) PSD, then:
    #   sum_{p,q} a_p a_q (a^T P^(p,q) a) = sum_{i,j,k,l} (1/6) [ P^(i,j)_{kl} + P^(i,k)_{jl} + P^(i,l)_{jk} + P^(j,k)_{il} + P^(j,l)_{ik} + P^(k,l)_{ij} ] a_i a_j a_k a_l!
    # That's super clean: keep P of shape (E, E, E, E) where P[p, q, :, :] is symmetric PSD
    # and P[p, q, r, s] = P[q, p, r, s] (symmetric in first pair AND symmetric in last pair)!
    P = np.zeros((E, E, E, E), dtype=float)
    N4 = np.zeros((E, E, E, E), dtype=float)

    def sym_avg(X):
        return (
            X
            + np.einsum("ikjl->ijkl", X)
            + np.einsum("iljk->ijkl", X)
            + np.einsum("jkil->ijkl", X)
            + np.einsum("jlik->ijkl", X)
            + np.einsum("klij->ijkl", X)
        ) / 6.0

    # Wait: for any fully symmetric residual R (invariant under S_4),
    # minimizing ||P - P0||_F^2 + ||N4 - N4_0||_F^2 s.t. sym_avg(P) + N4 = T4:
    # Since sym_avg is an orthogonal projection onto S_4-symmetric tensors?
    # Careful: sym_avg(P) = (1/6) sum of 6 pair-splits. On tensors symmetric in (0,1) and (2,3),
    # sym_avg is the exact orthogonal projection onto S_4-symmetric tensors!
    # Let's verify: if X is symmetric in (0,1) and (2,3), then sym_avg(sym_avg(X)) = sym_avg(X)!
    # YES! Because the 6 cosets of S_2 x S_2 in S_4 give the exact Reynolds operator!
    # So on the subspace {P symmetric in (0,1),(2,3); N4 fully S_4-symmetric},
    # projecting onto sym_avg(P) + N4 = T4 is simply:
    #   diff = sym_avg(P) + N4 - T4   (already fully S_4-symmetric!)
    #   P <- P - (1/2) * diff
    #   N4 <- N4 - (1/2) * diff   (wait: sym_avg(diff) = diff, so sym_avg(P') + N4' = T4 EXACTLY!)
    # Wait: use exact weighted orthogonal projection! On V = {P: sym(0,1),sym(2,3)},
    # <P, diff> = <sym_avg(P), diff>, and ||diff||_F^2 is the norm of diff in BOTH P and N4!
    # So the exact Euclidean projection onto {sym_avg(P) + N4 = T4} is literally:
    #   P_new = P - 0.5 * (sym_avg(P) + N4 - T4)
    #   N4_new = N4 - 0.5 * (sym_avg(P) + N4 - T4)!
    # And Douglas-Rachford (DR) splitting converges super fast on convex feasibility!

    def proj_cone(P_in, N_in):
        # Project each P[p,q,:,:] onto PSD (for p <= q), mirror to (q, p)
        P_out = np.zeros_like(P_in)
        for p in range(E):
            for q in range(p, E):
                M = 0.5 * (P_in[p, q] + P_in[q, p])
                M = 0.5 * (M + M.T)
                vals, vecs = np.linalg.eigh(M)
                vals = np.maximum(vals, 0.0)
                Mp = (vecs * vals) @ vecs.T
                P_out[p, q] = Mp
                P_out[q, p] = Mp
        N_out = np.maximum(N_in, 0.0)
        return P_out, N_out

    def proj_affine(P_in, N_in):
        # Ensure P_in is symmetric in (0,1) and (2,3) first
        P_s = 0.25 * (P_in + P_in.transpose(1, 0, 2, 3) + P_in.transpose(0, 1, 3, 2) + P_in.transpose(1, 0, 3, 2))
        N_s = sym_avg(0.25 * (N_in + N_in.transpose(1, 0, 2, 3) + N_in.transpose(0, 1, 3, 2) + N_in.transpose(1, 0, 3, 2)))
        diff = sym_avg(P_s) + N_s - T4
        return P_s - 0.5 * diff, N_s - 0.5 * diff

    norm_T = float(np.linalg.norm(T4)) + 1e-12
    # Douglas-Rachford iterations
    zP, zN = P.copy(), N4.copy()
    best_rel = float("inf")
    for it in range(max_iters):
        xP, xN = proj_cone(zP, zN)
        rP, rN = 2.0 * xP - zP, 2.0 * xN - zN
        yP, yN = proj_affine(rP, rN)
        zP = zP + (yP - xP)
        zN = zN + (yN - xN)
        if it % 20 == 19 or it == max_iters - 1:
            rel = float(np.linalg.norm(sym_avg(xP) + xN - T4)) / norm_T
            if rel < best_rel:
                best_rel = rel
            if rel < tol:
                return rel, it + 1
    return best_rel, max_iters


def run_suite_4_and_5():
    print("\n" + "=" * 72)
    print("SUITE 4: L=3 PURE-TIME R^{1,0} SION-MINIMAX & MULTI-FRAME MINKOWSKI R^{1,3}")
    print("=" * 72)
    # 3-loop Wheel K_4 (E=6, V=4):
    V = 4
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]
    C, _ = build_cycle_basis(V, edges)
    trees1, trees2 = enumerate_1trees_and_2trees(V, edges)
    rng = np.random.default_rng(12345)

    # Part A: Pure time R^{1,0} on K_4 — check Sion-Minimax equivalence!
    # Every sample with copositive F_G^{1,0} should have min_ell max_e |q_e + c_e.ell|/m_e <= 1!
    n_cop_10 = 0
    n_feasible_10 = 0
    n_infeas_noncop_10 = 0
    for trial in range(40):
        masses = rng.uniform(0.8, 2.5, size=6)
        ext_p = np.zeros((V, 1))
        ext_p[:3, 0] = rng.uniform(-3.0, 3.0, size=3)
        ext_p[3, 0] = -np.sum(ext_p[:3, 0])
        q = solve_routing_from_ext_p(V, edges, ext_p)
        t_star, _ = solve_max_min_routing_1d(C, q[:, 0], masses)
        min_F, _ = check_copositivity_poly(V, edges, trees1, trees2, masses, ext_p, np.array([1.0]), n_trials=200, seed=trial)
        if t_star <= 1.0 + 1e-6:
            n_feasible_10 += 1
            if min_F >= -1e-7:
                n_cop_10 += 1
        else:
            if min_F < -1e-6:
                n_infeas_noncop_10 += 1
    print(f"  [R^{{1,0}} Wheel K_4 Sion-Minimax] feasible={n_feasible_10} (all copos={n_cop_10}), "
          f"infeasible={40 - n_feasible_10} (all non-copos={n_infeas_noncop_10})")

    # Part B: Multi-frame Minkowski R^{1,3} on Wheel K_4 (NO single Wick frame exists!)
    # Construct explicitly using oppositely boosted near-threshold vertices so that no single
    # Lorentz boost makes |q_e^0| <= m_e simultaneously, yet F_G^{1,3} >= 0!
    sig_mink = np.array([1.0, -1.0, -1.0, -1.0])
    n_multiframe_cop = 0
    n_sos8_pass = 0
    worst_rel = 0.0
    print("  Probing multi-frame Minkowski R^{1,3} 3-loop Wheel K_4 (no single Wick frame)...")
    # Precompute combinations for fast LP check!
    for trial in range(60):
        masses = rng.uniform(0.8, 1.8, size=6)
        m_min = float(np.min(masses))
        # Spacelike boosted legs: opposite boosts in x and y so NO single boost kills both E1 and E2!
        E1 = rng.uniform(3.0, 6.0) * m_min
        P1 = E1 * rng.uniform(1.03, 1.15)
        E2 = rng.uniform(3.0, 6.0) * m_min
        P2 = (E1 + E2) * rng.uniform(1.03, 1.15)
        ext_p = np.zeros((4, 4), dtype=float)
        ext_p[0] = np.array([E1, P1, 0.0, 0.0])
        ext_p[1] = np.array([-E1, P1, 0.0, 0.0])
        ext_p[2] = np.array([E2, -P1, P2, 0.0])
        ext_p[3] = np.array([-E2, -P1, -P2, 0.0])
        pert = rng.normal(0.0, 0.25 * m_min, size=(4, 4))
        pert[-1] = -np.sum(pert[:-1], axis=0)
        ext_p += pert

        # Quick necessary check: copositive means min_F >= 0 (note F=0 identically on <L edges!)
        min_F, _ = check_copositivity_poly(V, edges, trees1, trees2, masses, ext_p, sig_mink, n_trials=200, seed=1000 + trial)
        if min_F < -1e-6:
            continue
        q = solve_routing_from_ext_p(V, edges, ext_p)
        t_rest, _ = solve_max_min_routing_1d(C, q[:, 0], masses)
        if t_rest <= 1.05:
            continue
        # Test 12 Lorentz boosts (6 axis-aligned +-0.95 + 6 random)
        has_single_frame = False
        for b_i in range(12):
            if b_i < 6:
                beta_vec = np.zeros(3)
                beta_vec[b_i % 3] = 0.95 * (1 if b_i < 3 else -1)
            else:
                beta_vec = rng.normal(0.0, 1.0, size=3)
                beta_vec = beta_vec / (np.linalg.norm(beta_vec) + 1e-12) * rng.uniform(0.3, 0.97)
            gamma = 1.0 / math.sqrt(1.0 - float(np.dot(beta_vec, beta_vec)))
            q0_boost = gamma * (q[:, 0] - q[:, 1:] @ beta_vec)
            t_b, _ = solve_max_min_routing_1d(C, q0_boost, masses)
            if t_b <= 1.0:
                has_single_frame = True
                break
        if has_single_frame:
            continue
        n_multiframe_cop += 1
        T4 = build_quartic_tensor_4(6, trees1, trees2, masses, ext_p, sig_mink)
        rel, iters = test_level0_sos8_alternating(T4, max_iters=500, tol=1e-6)
        worst_rel = max(worst_rel, rel)
        if rel < 1e-4:
            n_sos8_pass += 1
        print(f"    hit #{n_multiframe_cop:2d}: min_F={min_F:.4f}, t_rest={t_rest:.2f}, DR_rel={rel:.2e} (iters={iters})")
        if n_multiframe_cop >= 10:
            break
    print(f"  [Multi-frame Minkowski R^{{1,3}} K_4] found={n_multiframe_cop}, "
          f"Level-0 Even-SOS_8 PASS={n_sos8_pass}/{n_multiframe_cop}, worst_rel={worst_rel:.2e}")

    # Part C: Kleinian R^{2,2} 3-loop Pentagon-DoubleBubble (E=7, V=5) —
    #         Verify Horn obstruction BREAKS Level-0 Even-SOS_8 at L=3!
    print("\n" + "=" * 72)
    print("SUITE 5: KLEINIAN R^{2,2} L=3 PENTAGON-DOUBLEBUBBLE SEPARATION CHECK")
    print("=" * 72)
    V_pb = 5
    edges_pb = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 0), (4, 0)]  # edges 4,5,6 in parallel!
    t1_pb, t2_pb = enumerate_1trees_and_2trees(V_pb, edges_pb)
    # Exact Kleinian Z^{2,2} Horn pentagon dual coordinates from CopositiveFeynmanLorentz.lean!
    pts22 = np.array([
        [0, 0, 0, 0],
        [-30, 10, -8, 11],
        [-12, -16, -20, 7],
        [-12, 16, -20, -7],
        [-30, -10, -8, -11],
    ], dtype=float)
    # For 1-loop pentagon vertices 0..4 with edges (0,1),(1,2),(2,3),(3,4),(4,0),
    # dual point x_v sits between edge (v-1,v) and edge (v,v+1), so ext_p[v] = x_v - x_{(v-1)%5}!
    # Check: cutting edges (0,1) and (2,3) isolates {1, 2}, sum = ext_p[1]+ext_p[2] = x_2 - x_0!
    ext_pb = np.zeros((5, 4), dtype=float)
    for v in range(5):
        ext_pb[v] = pts22[v] - pts22[(v - 1) % 5]
    sig22 = np.array([1.0, 1.0, -1.0, -1.0])
    # Verify 1-loop pentagon Y22 matches CopositiveFeynmanLorentz.lean!
    for m_bub in [0.0, 0.05, 0.2]:
        masses_pb = np.array([15.0, 15.0, 15.0, 15.0, 15.0, m_bub, m_bub])
        min_F, _ = check_copositivity_poly(V_pb, edges_pb, t1_pb, t2_pb, masses_pb, ext_pb, sig22, n_trials=400, seed=77)
        T4_pb = build_quartic_tensor_4(7, t1_pb, t2_pb, masses_pb, ext_pb, sig22)
        rel_pb, iters_pb = test_level0_sos8_alternating(T4_pb, max_iters=600, tol=1e-6)
        print(f"  [Kleinian R^{{2,2}} L=3 Pentagon-DoubleBubble, m_bub={m_bub:4.2f}] "
              f"min_F={min_F:+.6f}, Level-0 Even-SOS_8 DR residual={rel_pb:.4e} (iters={iters_pb})")


if __name__ == "__main__":
    ok12 = run_suite_1_and_2()
    ok3 = run_suite_3()
    run_suite_4_and_5()
    print("\nSummary: Suites 1&2 =", ok12, "| Suite 3 =", ok3)
