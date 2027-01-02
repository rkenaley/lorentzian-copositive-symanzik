#!/usr/bin/env python3
r"""
probe31_ads_phase_diagram.py
============================
Milestone 6C: AdS_3 / AdS_4 Horn-Gap Phase Diagram & Chordal-vs-Geodesic Landau Scout!

Probes three questions left open by the Cosmological Constant Dichotomy:
  (1) Equal-mass single-Poincare-patch AdS_3 (R^{2,2}) vs AdS_4 (R^{2,3}):
      In a single Poincare patch (X_{-1} - X_1 = R/z_i > 0) with EQUAL masses m > R,
      we already formally proved AdS_4 enters C_5 \ SPN_5 (`ads4_single_poincare_patch_exact_horn_gap`).
      Does single-patch AdS_3 (only 1 transverse spatial coordinate) also enter C_5 \ SPN_5?
  (2) Unequal sub-curvature masses (0 < m_i < R) in global AdS_3:
      Theorem `ads_equal_mass_subcurvature_all_N_spn_real` proves n_+(Y) <= 2 for EQUAL
      m <= R. For UNEQUAL m_i < R, n_+(Y) can rise to 3! Does a Horn gap open?
  (3) Chordal vs. Geodesic (arccosh) Kernel Inertia on AdS_4 (hyperbolic slice H^3):
      Chordal Symanzik matrices satisfy n_+(Y) <= 3 universally; geodesic distance
      kernels m^2 - (1/2) d_geo^2 exceed n_+ = 3 (highlighting why chordal geometry
      is the exact inertia-bounded sector).
"""

import math
import numpy as np


def exact_copos_5x5(Y: np.ndarray, tol: float = -1e-10) -> bool:
    """Exact 5x5 copositivity test via all 31 nonempty principal submatrices."""
    d = np.diag(Y)
    if np.min(d) < tol:
        return False
    for i in range(5):
        for j in range(i + 1, 5):
            if Y[i, j] < -math.sqrt(max(0.0, d[i] * d[j])) + tol:
                return False
    ones = [None, np.ones(1), np.ones(2), np.ones(3), np.ones(4), np.ones(5)]
    for mask in range(3, 32):
        idx = [i for i in range(5) if (mask >> i) & 1]
        k = len(idx)
        if k <= 2:
            continue
        sub = Y[np.ix_(idx, idx)]
        try:
            v = np.linalg.solve(sub, ones[k])
        except np.linalg.LinAlgError:
            continue
        s = float(np.sum(v))
        if abs(s) > 1e-12:
            vn = v / s
            if np.all(vn > 1e-12) and float(vn @ sub @ vn) < tol:
                return False
    return True


def spn_project_gap(Y: np.ndarray, max_iter: int = 350) -> float:
    """Residual distance from SPN_5 = PSD_5 + N_5 via Douglas-Rachford (0 => SPN)."""
    scale = float(np.linalg.norm(Y)) + 1e-15
    Ys = Y / scale
    Z = np.zeros_like(Ys)
    for _ in range(max_iter):
        w, V = np.linalg.eigh(0.5 * (Z + Z.T))
        P = (V * np.maximum(w, 0.0)) @ V.T
        R = 2.0 * P - Z
        Q = np.minimum(R, Ys)
        Z = Z + 1.5 * (Q - P)
        viol = float(np.max(P - Ys))
        if viol <= 1e-7:
            return 0.0
    return float(np.max(P - Ys))


def poincare_embed(z, t, x_vec, R=1.0):
    """Embeds (z > 0, t, x_vec in R^{d-2}) into AdS_d subset R^{2, d-1} with X_{-1} - X_1 = R/z > 0."""
    u = float(np.dot(x_vec, x_vec)) - t * t
    a = R / z
    b = R * z + (R / z) * u
    Xm1 = 0.5 * (a + b)
    X1 = 0.5 * (b - a)
    X0 = (R / z) * t
    Xs = (R / z) * x_vec
    return np.concatenate(([Xm1, X0, X1], Xs))


def ads_dot(X, Y):
    return float(X[0] * Y[0] + X[1] * Y[1] - X[2] * Y[2] - np.dot(X[3:], Y[3:]))


def ads_symanzik(Xs, masses, R=1.0):
    """Exact chordal AdS Symanzik matrix: Y_ij = (m_i^2 + m_j^2)/2 - R^2 + <X_i, X_j>_{2, d}."""
    N = len(Xs)
    Y = np.zeros((N, N))
    for i in range(N):
        for j in range(N):
            Y[i, j] = 0.5 * (masses[i] ** 2 + masses[j] ** 2) - R * R + ads_dot(Xs[i], Xs[j])
    return Y


def run_probe_ads3_vs_ads4_poincare(rng):
    print("[1/3] Single-Poincare-patch EQUAL-MASS AdS_3 (R^{2,2}) vs AdS_4 (R^{2,3}) Horn hunt:", flush=True)
    for label, d_sp in [("AdS_3 (single patch, R^{2,2})", 1), ("AdS_4 (single patch, R^{2,3})", 2)]:
        n_copos = 0
        n_horn = 0
        max_spn_gap = 0.0
        best_ratio = None
        for _ in range(500):
            z = np.exp(rng.uniform(-6.0, 2.0, size=5))
            t = rng.normal(0.0, 1.0, size=5) * np.exp(rng.uniform(0.0, 4.0, size=5))
            x = rng.normal(0.0, 1.0, size=(5, d_sp)) * np.exp(rng.uniform(0.0, 4.0, size=(5, 1)))
            Xs = [poincare_embed(z[i], t[i], x[i], R=1.0) for i in range(5)]
            Y0 = ads_symanzik(Xs, np.ones(5), R=1.0)  # m = R = 1
            if exact_copos_5x5(Y0, tol=-1e-9):
                continue
            lo, hi = 0.0, 1.0
            while not exact_copos_5x5(Y0 + hi * np.ones((5, 5)), tol=-1e-9) and hi < 1e7:
                hi *= 2.0
            if hi >= 1e7:
                continue
            for _ in range(22):
                mid = 0.5 * (lo + hi)
                if exact_copos_5x5(Y0 + mid * np.ones((5, 5)), tol=-1e-9):
                    hi = mid
                else:
                    lo = mid
            Y_thr = Y0 + (hi + 1e-6) * np.ones((5, 5))
            if not exact_copos_5x5(Y_thr, tol=-1e-10):
                continue
            n_copos += 1
            gap = spn_project_gap(Y_thr, max_iter=300)
            if gap > 1e-4:
                n_horn += 1
                if gap > max_spn_gap:
                    max_spn_gap = gap
                    best_ratio = math.sqrt(1.0 + hi)
        print(
            f"  {label:34s}: threshold_copos={n_copos:3d} | strictly_non_SPN={n_horn:3d} | "
            f"max_spn_gap={max_spn_gap:.4e} | best_m/R={best_ratio}",
            flush=True,
        )


def run_probe_unequal_subcurvature_ads3(rng):
    print("\n[2/3] Global AdS_3 with UNEQUAL SUB-CURVATURE masses (0 < m_i < R = 1):", flush=True)
    n_copos = 0
    n_nplus3 = 0
    n_horn = 0
    max_gap = 0.0
    for _ in range(1200):
        rho = rng.uniform(0.5, 3.0, size=5)
        tau = np.array([0.0, 2 * math.pi / 5, 4 * math.pi / 5, 6 * math.pi / 5, 8 * math.pi / 5]) + rng.normal(
            0.0, 0.4, size=5
        )
        phi = rng.uniform(0.0, 2 * math.pi, size=5)
        Xs = [
            np.array(
                [
                    math.cosh(rho[i]) * math.cos(tau[i]),
                    math.cosh(rho[i]) * math.sin(tau[i]),
                    math.sinh(rho[i]) * math.cos(phi[i]),
                    math.sinh(rho[i]) * math.sin(phi[i]),
                ]
            )
            for i in range(5)
        ]
        masses = rng.uniform(0.01, 0.995, size=5)
        Y = ads_symanzik(Xs, masses, R=1.0)
        eigs = np.linalg.eigvalsh(Y)
        if np.sum(eigs > 1e-8) >= 3:
            n_nplus3 += 1
        if exact_copos_5x5(Y, tol=-1e-10):
            n_copos += 1
            gap = spn_project_gap(Y, max_iter=300)
            if gap > 1e-4:
                n_horn += 1
                max_gap = max(max_gap, gap)
    print(
        f"  Global AdS_3 unequal m_i < R (1200 trials): n_+>=3={n_nplus3:4d} | "
        f"copos={n_copos:4d} | strictly_non_SPN={n_horn:3d} | max_spn_gap={max_gap:.4e}",
        flush=True,
    )


def run_probe_chordal_vs_geodesic_ads4(rng):
    print("\n[3/3] Chordal vs. Geodesic (arccosh) Kernel Inertia on Single-Patch AdS_4 (H^3 slice):", flush=True)
    # On the spacelike H^3 slice (t = 0, X_0 = 0), <X_i, X_j>_{2,3} = cosh(d_geo) >= 1,
    # so the chordal kernel is Y_chordal = m^2 + (cosh(d_geo) - 1) (exact n_+ <= 2 on H^3, <= 3 on full AdS_4),
    # while the geodesic-distance kernel is Y_geo = m^2 + 0.5 * d_geo^2!
    max_np_chordal = 0
    max_np_geo = 0
    n_geo_gt2 = 0
    n_trials = 1000
    for _ in range(n_trials):
        z = np.exp(rng.uniform(-2.0, 2.0, size=6))
        x = rng.normal(0.0, 2.5, size=(6, 2))
        Xs = [poincare_embed(z[i], 0.0, x[i], R=1.0) for i in range(6)]
        m = 3.0
        Yc = ads_symanzik(Xs, np.full(6, m), R=1.0)
        Yg = np.zeros((6, 6))
        for i in range(6):
            for j in range(6):
                if i == j:
                    Yg[i, j] = m * m
                else:
                    c = max(1.0, ads_dot(Xs[i], Xs[j]))
                    d = math.acosh(c)
                    Yg[i, j] = m * m + 0.5 * d * d
        npc = int(np.sum(np.linalg.eigvalsh(Yc) > 1e-8))
        npg = int(np.sum(np.linalg.eigvalsh(Yg) > 1e-8))
        max_np_chordal = max(max_np_chordal, npc)
        max_np_geo = max(max_np_geo, npg)
        if npg > 2:
            n_geo_gt2 += 1
    print(
        f"  Hyperbolic slice H^3 subset AdS_4 (N=6, {n_trials} trials): "
        f"chordal max n_+ = {max_np_chordal} | geodesic(+d_geo^2/2) max n_+ = {max_np_geo} (n_+ > 2 in {n_geo_gt2}/{n_trials})",
        flush=True,
    )


def main():
    print("MILESTONE 6C: AdS_3 / AdS_4 HORN PHASE DIAGRAM & CHORDAL-VS-GEODESIC SCOUT", flush=True)
    rng = np.random.default_rng(20270603)
    run_probe_ads3_vs_ads4_poincare(rng)
    run_probe_unequal_subcurvature_ads3(rng)
    run_probe_chordal_vs_geodesic_ads4(rng)


if __name__ == "__main__":
    main()
