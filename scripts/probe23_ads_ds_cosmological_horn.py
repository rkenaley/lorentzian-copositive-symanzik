#!/usr/bin/env python3
"""
probe23_ads_ds_cosmological_horn.py
===================================
Standalone numerical & algebraic scout for Frontier 1:
The Cosmological-Constant Sign Dichotomy for Constant-Curvature Lorentzian
Chordal Symanzik Matrices across dS_d (Lambda > 0), Minkowski R^{1,d-1} (Lambda = 0),
and Lorentzian AdS_d (Lambda < 0).

Tests:
  1. Exact golden-ratio AdS_3 -> (5/4) R^2 H_5 embedding & mass-curvature threshold m/R.
  2. Single causal Poincare patch of AdS_3 / AdS_4 with m > R.
  3. Poincare negative-edge 3-chain check.
  4. Unequal sub-curvature masses (0 <= m_i < R) on global AdS_3.
  5. De Sitter dS_3, dS_4, dS_5 (Lambda > 0): n_+(Y^{dS}) <= 2 & 100% SPN.
"""

import itertools
import math
import numpy as np

from probe27_causal_floyd_warshall_test import two_copy_floyd_warshall_for_signs


XH = np.array([
    [5, 3, 0, 0, 3],
    [3, 5, 3, 0, 0],
    [0, 3, 5, 3, 0],
    [0, 0, 3, 5, 3],
    [3, 0, 0, 3, 5],
], dtype=float)


def exact_min_simplex_with_argmin(Y: np.ndarray):
    """Exact face-by-face KKT minimum of a^T Y a on the standard simplex Delta_{N-1}."""
    N = Y.shape[0]
    best_v = float("inf")
    best_a = None
    for r in range(1, N + 1):
        for face in itertools.combinations(range(N), r):
            idx = list(face)
            Ys = Y[np.ix_(idx, idx)]
            if r == 1:
                val = float(Ys[0, 0])
                if val < best_v:
                    best_v = val
                    best_a = np.zeros(N)
                    best_a[idx[0]] = 1.0
                continue
            ones = np.ones(r, dtype=float)
            try:
                sol = np.linalg.solve(Ys, ones)
            except np.linalg.LinAlgError:
                sol, *_ = np.linalg.lstsq(Ys, ones, rcond=None)
                if float(np.linalg.norm(Ys @ sol - ones)) > 1e-8:
                    continue
            s = float(np.sum(sol))
            if abs(s) < 1e-12:
                continue
            x = sol / s
            if float(np.min(x)) >= -1e-11:
                x = np.maximum(x, 0.0)
                x /= float(np.sum(x))
                val = float(x @ Ys @ x)
                if val < best_v:
                    best_v = val
                    a = np.zeros(N)
                    a[idx] = x
                    best_a = a
    return best_v, best_a


def check_rank1_all_orientations(Y: np.ndarray, tol: float = 1e-9):
    """Exact check whether Y in PSD_N^(1) + N_N across all 2^(c-1) negative-component orientations."""
    N = Y.shape[0]
    adj = [[] for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            if Y[i, j] < -1e-12:
                adj[i].append(j)
                adj[j].append(i)
    active = [i for i in range(N) if adj[i]]
    if not active:
        return True, np.zeros(N), 0.0, "nonnegative"
    color = {}
    comps = []
    for start in active:
        if start in color:
            continue
        color[start] = 1.0
        stack = [start]
        comp = [start]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in color:
                    color[w] = -color[u]
                    stack.append(w)
                    comp.append(w)
                elif color[w] == color[u]:
                    return False, None, -1e9, "non_bipartite"
        comps.append(comp)
    base_sig = np.zeros(N)
    for k, cval in color.items():
        base_sig[k] = cval
    c = len(comps)
    for mask in range(1 << (c - 1)):
        sig = base_sig.copy()
        for ci in range(1, c):
            if (mask >> (ci - 1)) & 1:
                for node in comps[ci]:
                    sig[node] = -sig[node]
        feas, cyc, v = two_copy_floyd_warshall_for_signs(Y, active, sig, tol=tol)
        if feas:
            return True, v, cyc, "rank1_spn"
    return False, None, -1.0, "bipartite_infeasible"


def ads_global_Y(X: np.ndarray, masses: np.ndarray, R: float = 1.0) -> np.ndarray:
    """X shape (N, d+1) on AdS_d: X[:,0]^2 + X[:,1]^2 - sum_{a>=2} X[:,a]^2 = R^2."""
    N, D = X.shape
    sig = np.full(D, -1.0)
    sig[0] = 1.0
    sig[1] = 1.0
    G = (X * sig) @ X.T
    m2 = masses * masses
    return 0.5 * (m2[:, None] + m2[None, :]) - R * R + G


def ads_poincare_Y(z: np.ndarray, t: np.ndarray, x: np.ndarray, masses: np.ndarray, R: float = 1.0) -> np.ndarray:
    dz = z[:, None] - z[None, :]
    dt = t[:, None] - t[None, :]
    dx = x[:, None, :] - x[None, :, :]
    dx2 = np.sum(dx * dx, axis=2)
    chord = R * R * (dz * dz + dx2 - dt * dt) / (z[:, None] * z[None, :])
    m2 = masses * masses
    return 0.5 * (m2[:, None] + m2[None, :] + chord)


def poincare_to_embedding(z: np.ndarray, t: np.ndarray, x: np.ndarray, R: float = 1.0) -> np.ndarray:
    N = len(z)
    d_sp = x.shape[1]
    X = np.zeros((N, d_sp + 3))
    x2_mink = -t * t + np.sum(x * x, axis=1)
    X[:, 0] = (z * z + R * R + x2_mink) / (2.0 * z)
    X[:, 1] = R * t / z
    X[:, 2] = (z * z - R * R + x2_mink) / (2.0 * z)
    X[:, 3:] = R * x / z[:, None]
    return X


def ds_global_Y(X: np.ndarray, masses: np.ndarray, R: float = 1.0) -> np.ndarray:
    N, D = X.shape
    sig = np.full(D, -1.0)
    sig[0] = 1.0
    G = (X * sig) @ X.T
    m2 = masses * masses
    return 0.5 * (m2[:, None] + m2[None, :]) + R * R + G


def test_1_exact_ads3_horn_and_mass_threshold():
    print("[1/5] Exact golden-ratio AdS_3 Horn H_5 & mass-curvature threshold m/R...")
    phi = 0.5 * (1.0 + math.sqrt(5.0))
    ch = math.sqrt(phi)
    sh = math.sqrt(phi - 1.0)
    X = np.zeros((5, 4))
    for k in range(5):
        X[k, 0] = ch * math.cos(4 * math.pi * k / 5)
        X[k, 1] = ch * math.sin(4 * math.pi * k / 5)
        X[k, 2] = sh * math.cos(2 * math.pi * k / 5)
        X[k, 3] = sh * math.sin(2 * math.pi * k / 5)
    Y = ads_global_Y(X, np.full(5, math.sqrt(1.25)), R=1.0)
    H5 = np.array([[1, -1, 1, 1, -1], [-1, 1, -1, 1, 1], [1, -1, 1, -1, 1],
                   [1, 1, -1, 1, -1], [-1, 1, 1, -1, 1]], dtype=float)
    assert float(np.max(np.abs(Y - 1.25 * H5))) < 1e-14
    print(f"      Exact AdS_3 Horn H_5 verified: max_err={np.max(np.abs(Y - 1.25 * H5)):.2e}, <X_H, Y>={np.sum(XH * Y):.4f}")

    print("      Scanning equal-mass m/R threshold just above 1.0 on AdS_3:")
    for eps in [0.25, 0.1, 0.05, 0.01, 0.001, 1e-4]:
        m2 = 1.0 + eps
        best_dot = 1e9
        best_c2r = None
        for c2r in np.linspace(1.0, 4.0, 1500):
            y0 = m2
            y1 = m2 - 1.0 - 0.25 * (math.sqrt(5.0) * c2r + 1.0)
            y2 = m2 - 1.0 + 0.25 * (math.sqrt(5.0) * c2r - 1.0)
            if y0 + y1 < -1e-12:
                continue
            Yc = np.zeros((5, 5))
            for i in range(5):
                for j in range(5):
                    d = min((i - j) % 5, (j - i) % 5)
                    Yc[i, j] = y0 if d == 0 else (y1 if d == 1 else y2)
            mv, _ = exact_min_simplex_with_argmin(Yc)
            if mv >= -1e-10:
                dot = float(np.sum(XH * Yc))
                if dot < best_dot:
                    best_dot = dot
                    best_c2r = c2r
        print(f"        m^2 = 1 + {eps:<7g} (m/R={math.sqrt(m2):.5f}): best <X_H, Y> = {best_dot:+.6e} (cosh 2rho = {best_c2r})")


def test_2_poincare_patch_ads():
    print("\n[2/5] Single causal Poincare patch of AdS_3 / AdS_4 with m > R...")
    rng = np.random.default_rng(20261230)
    z0 = rng.uniform(0.5, 3.0, size=5)
    t0 = rng.normal(0.0, 2.0, size=5)
    x0 = rng.normal(0.0, 2.0, size=(5, 2))
    m0 = rng.uniform(0.5, 3.0, size=5)
    X0 = poincare_to_embedding(z0, t0, x0, R=1.0)
    sig = np.array([1.0, 1.0, -1.0, -1.0, -1.0])
    assert float(np.max(np.abs(np.einsum("ij,j,ij->i", X0, sig, X0) - 1.0))) < 1e-12
    Y_emb = ads_global_Y(X0, m0, R=1.0)
    Y_poi = ads_poincare_Y(z0, t0, x0, m0, R=1.0)
    assert float(np.max(np.abs(Y_emb - Y_poi))) < 1e-12
    print(f"      Poincare-to-embedding check exact: max_err={np.max(np.abs(Y_emb - Y_poi)):.2e}")

    for label, d_sp in [("AdS_3 Poincare (d_sp=1)", 1), ("AdS_4 Poincare (d_sp=2)", 2)]:
        n_cop_neg = 0
        n_odd_cycle = 0
        n_non_spn = 0
        best_xh = 1e9
        for trial in range(4000):
            m_val = rng.uniform(1.05, 8.0) if trial % 2 == 0 else rng.uniform(1.05, 8.0, size=5)
            masses = np.full(5, m_val) if np.ndim(m_val) == 0 else m_val
            z = np.exp(rng.uniform(-2.0, 2.0, size=5))
            t = rng.normal(0.0, 3.0 * np.max(z), size=5)
            x = rng.normal(0.0, 2.0 * np.max(z), size=(5, d_sp))
            Y = ads_poincare_Y(z, t, x, masses, R=1.0)
            if float(np.min(Y)) >= -1e-7:
                continue
            d = np.sqrt(np.maximum(np.diag(Y), 0.0))
            if float(np.min(Y + np.outer(d, d))) < -1e-9:
                continue
            mv, _ = exact_min_simplex_with_argmin(Y)
            if mv < -1e-9:
                continue
            n_cop_neg += 1
            ok_r1, _, _, rsn = check_rank1_all_orientations(Y)
            if rsn == "non_bipartite":
                n_odd_cycle += 1
            if not ok_r1 and float(np.linalg.eigvalsh(Y)[0]) < -1e-7:
                Yn = Y / np.outer(d, d)
                min_xh = min(float(np.sum(XH * Yn[np.ix_(perm, perm)])) for perm in itertools.permutations(range(5)))
                if min_xh < best_xh:
                    best_xh = min_xh
                if min_xh < -1e-6:
                    n_non_spn += 1
        print(f"      {label}: cop_neg={n_cop_neg:4d} | odd_cycle_G_-={n_odd_cycle} | NON_SPN_XH={n_non_spn} | best_XH={best_xh:+.4e}")


def test_3_poincare_negative_edge_causality_check():
    print("\n[3/5] Checking copositive 3-chains in a single Poincare patch of AdS_4...")
    rng = np.random.default_rng(999)
    n_chain3 = 0
    for _ in range(25000):
        m = rng.uniform(1.01, 5.0)
        z = np.exp(rng.uniform(-2.0, 2.0, size=3))
        t = np.sort(rng.normal(0.0, 4.0, size=3))
        x = rng.normal(0.0, 1.5, size=(3, 2))
        Y = ads_poincare_Y(z, t, x, np.full(3, m), R=1.0)
        if Y[0, 1] < -1e-6 and Y[1, 2] < -1e-6:
            mv, _ = exact_min_simplex_with_argmin(Y)
            if mv >= -1e-9:
                n_chain3 += 1
    print(f"      Total copositive Poincare 3-chains (t0<t1<t2, Y01<0, Y12<0) in 25,000 trials: {n_chain3}")


def test_4_unequal_subcurvature_ads():
    print("\n[4/5] Testing UNEQUAL sub-curvature masses (0 <= m_i < R) on global AdS_3...")
    rng = np.random.default_rng(4242)
    n_hits = 0
    best_dot = 1e9
    for _ in range(5000):
        masses = rng.uniform(0.0, 0.99, size=5)
        rho = rng.uniform(0.3, 2.5, size=5)
        tau = rng.uniform(0.0, 2 * math.pi, size=5)
        ang = rng.uniform(0.0, 2 * math.pi, size=5)
        X = np.column_stack([np.cosh(rho) * np.cos(tau), np.cosh(rho) * np.sin(tau),
                             np.sinh(rho) * np.cos(ang), np.sinh(rho) * np.sin(ang)])
        Y = ads_global_Y(X, masses, R=1.0)
        if np.min(np.diag(Y)) <= 1e-6 or np.min(Y) >= -1e-6:
            continue
        d = np.sqrt(np.diag(Y))
        if np.min(Y + np.outer(d, d)) < -1e-9:
            continue
        mv, _ = exact_min_simplex_with_argmin(Y)
        if mv < -1e-9:
            continue
        ok_r1, _, _, _ = check_rank1_all_orientations(Y)
        if not ok_r1 and np.linalg.eigvalsh(Y)[0] < -1e-7:
            Yn = Y / np.outer(d, d)
            dot = float(np.sum(XH * Yn))
            if dot < best_dot:
                best_dot = dot
            if dot < -1e-6:
                n_hits += 1
    print(f"      Unequal sub-curvature AdS_3 (all m_i < R) random hits: {n_hits}, best_XH={best_dot:+.4e}")


def test_5_desitter_zero_horn_gap():
    print("\n[5/5] Verifying de Sitter dS_3, dS_4, dS_5 (Lambda > 0): n_+(Y^{dS}) <= 2 & 100% SPN...")
    rng = np.random.default_rng(5555)
    for d in [3, 4, 5]:
        n_cop_neg = 0
        for _ in range(1500):
            N = 6
            tau = rng.normal(0.0, 2.0, size=N)
            u = rng.normal(0.0, 1.0, size=(N, d))
            u /= np.linalg.norm(u, axis=1, keepdims=True)
            X = np.column_stack([np.sinh(tau), np.cosh(tau)[:, None] * u])
            masses = rng.uniform(0.1, 3.0, size=N)
            Y = ds_global_Y(X, masses, R=1.0)
            ev = np.linalg.eigvalsh(Y)
            assert ev[-3] <= 1e-8, f"dS_{d} violated n_+ <= 2! evals={ev}"
            if np.min(Y) >= -1e-6:
                continue
            d_diag = np.sqrt(np.maximum(np.diag(Y), 0.0))
            if np.min(Y + np.outer(d_diag, d_diag)) < -1e-9:
                continue
            mv, _ = exact_min_simplex_with_argmin(Y)
            if mv < 1e-6:
                continue
            ok_r1, _, _, rsn = check_rank1_all_orientations(Y)
            assert ok_r1 or ev[0] >= -1e-7, f"dS_{d} failed SPN: {rsn}, evals={ev}"
            n_cop_neg += 1
        print(f"      dS_{d} (N=6, unequal masses): ALL 1500 satisfy n_+ <= 2; {n_cop_neg}/{n_cop_neg} copositive neg-entry -> 100% SPN!")


if __name__ == "__main__":
    test_1_exact_ads3_horn_and_mass_threshold()
    test_2_poincare_patch_ads()
    test_3_poincare_negative_edge_causality_check()
    test_4_unequal_subcurvature_ads()
    test_5_desitter_zero_horn_gap()
