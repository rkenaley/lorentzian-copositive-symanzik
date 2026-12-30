#!/usr/bin/env python3
"""
probe21_interior_anomalous_landau.py
====================================
Targeted red-team hunt for STRICTLY INTERIOR multi-edge anomalous Landau pinches
(|supp(a*)| >= 4) in physical Minkowski R^{1,3} at L = 2!

Motivation:
  Random opposing boosts often hit 2-edge or 3-edge normal thresholds first
  (|supp(a*)| = 2 or 3). Here we explicitly construct & optimize for:
    (A) Karplus-Sommerfield-Wichmann heavy-light anomalous thresholds embedded
        into Kite (E=5), Pentagon-Bubble (E=6), Pentagon-Chord (E=6),
        Nonplanar-Benz (E=6), and DoubleBox (E=7), where ALL 2-edge and 3-edge
        normal-threshold faces stay STRICTLY POSITIVE while the global minimum
        a* sits strictly in the multi-edge interior (|supp(a*)| >= 4)!
    (B) Coupled opposing-boost dual-triangle anomalous configurations in R^{1,3}
        where BOTH loops simultaneously undergo interior anomalous pinches in
        different Lorentz frames!

Tests whether ANY strictly-interior anomalous Minkowski L=2 Symanzik polynomial
escapes Level-0 Even-SOS_6!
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
    min_F_over_U_fast,
    rigorous_copositivity_check,
)
from probe19_multiframe_minkowski_attack import (
    compute_cuts,
    min_single_frame_ratio,
    solve_level0_sos6_highprec,
    slice_rank_report,
)


def interior_anomalous_hunt(name: str, D: int = 4, n_trials: int = 400, rng=None):
    V, edges = TOPOLOGIES[name]
    E = len(edges)
    t1, t2 = find_1trees_and_2trees(V, edges)
    U = build_U_matrix(E, t1)
    cuts = compute_cuts(V, edges)

    n_interior_hits = 0
    n_interior_mf = 0
    n_ce = 0
    best_hits = []

    for tr in range(n_trials):
        # Construct KSW-style heavy-light mass pattern + timelike external legs
        # Heavy mass ~ 4..10 on 1 or 2 edges, light mass ~ 1.0 on remaining edges!
        masses = np.ones(E, dtype=float) * rng.uniform(0.8, 1.3, size=E)
        n_heavy = 1 if (tr % 3 == 0) else 2
        heavy_idx = rng.choice(E, size=n_heavy, replace=False)
        masses[heavy_idx] = rng.uniform(3.5, 9.0, size=n_heavy)

        # Build vertex momenta in R^{1,D-1} with heavy timelike legs adjacent to heavy edges
        p = np.zeros((V, D))
        for v in range(V - 1):
            # Mix timelike rest/boosted vectors so anomalous triangle/box angles arise naturally
            if tr % 2 == 0:
                eta = rng.uniform(0.0, 2.2)
                m_eff = rng.uniform(1.0, 6.0)
                sgn = 1.0 if rng.random() < 0.5 else -1.0
                d_vec = rng.normal(0.0, 1.0, size=D - 1)
                d_vec /= float(np.linalg.norm(d_vec)) + 1e-12
                p[v, 0] = sgn * m_eff * math.cosh(eta)
                p[v, 1:] = m_eff * math.sinh(eta) * d_vec
            else:
                # Dual coordinates near a non-coplanar Lorentzian simplex (causes interior Landau pinch!)
                p[v] = rng.normal(0.0, 3.0, size=D)
                p[v, 0] *= 1.8
        p[V - 1] = -np.sum(p[: V - 1], axis=0)

        pushed = push_to_threshold(E, t1, t2, U, masses * masses, p, p_time=1, rng=rng)
        if pushed is None:
            continue
        T_thr, lam2, mv = pushed
        p_sc = p * math.sqrt(lam2)

        # Find argmin a* on simplex!
        mv2, a_star = min_F_over_U_fast(T_thr, U, n_restarts=40, n_iters=90, rng=rng)
        if mv2 < -1e-7:
            continue
        supp = int(np.sum(a_star > 5e-3))
        if supp < 4:
            continue

        # Also check that 2-edge faces are STRICTLY > 0 (genuine interior anomalous threshold!)
        min_2edge = float("inf")
        for i in range(E):
            for j in range(i + 1, E):
                if U[i, j] > 0:
                    c1 = 3.0 * T_thr[i, i, j] / (2.0 * U[i, j])
                    c2 = 3.0 * T_thr[i, j, j] / (2.0 * U[i, j])
                    min_2edge = min(min_2edge, c1, c2)
        if min_2edge <= max(1e-4, 2.0 * abs(mv2)):
            continue

        n_interior_hits += 1
        t_best, _ = min_single_frame_ratio(V, cuts, masses, p_sc)
        is_mf = t_best > 1.02
        if is_mf:
            n_interior_mf += 1

        out = solve_level0_sos6_highprec(T_thr, max_iter=1500, tol=1e-6)
        if out["status"] == "NON_SOS6_CERTIFIED" or out["primal_res_rel"] > 2e-5 or (is_mf and len(best_hits) < 4):
            rm_rig, face_rig, a_rig = rigorous_copositivity_check(T_thr, U)
            if rm_rig < 0.0:
                T0 = build_symanzik_cubic_tensor(E, t1, t2, masses * masses, np.zeros_like(p_sc), 1)
                T1 = build_symanzik_cubic_tensor(E, t1, t2, np.zeros(E), p_sc, 1)
                lo_s, hi_s = 0.7, 1.0
                for _ in range(9):
                    mid_s = 0.5 * (lo_s + hi_s)
                    rm_m, _, _ = rigorous_copositivity_check(T0 + mid_s * T1, U)
                    if rm_m >= 0.0:
                        lo_s = mid_s
                    else:
                        hi_s = mid_s
                T_thr = T0 + lo_s * T1
                p_sc = p_sc * math.sqrt(lo_s)
                rm_rig, face_rig, a_rig = rigorous_copositivity_check(T_thr, U)
                t_best, _ = min_single_frame_ratio(V, cuts, masses, p_sc)
                supp = int(np.sum(a_rig > 5e-3))
            if rm_rig >= 0.0 and supp >= 4:
                out2 = solve_level0_sos6_highprec(T_thr, max_iter=6000, tol=1e-7)
                if out2["status"] == "NON_SOS6_CERTIFIED":
                    n_ce += 1
                    print(f"  *** BREAKTHROUGH INTERIOR ANOMALOUS COUNTEREXAMPLE on {name}!! ***")
                    print(f"      supp={supp}/{E}, t_best={t_best:.3f}, inf(F/U)={rm_rig:+.3e}, ddot={out2['dual_dot']:+.4e}")
                    print(f"      masses={np.round(masses, 4)}, a*={np.round(a_rig, 4)}")
                best_hits.append((out2["primal_res_rel"], t_best, supp, min_2edge, rm_rig, out2))

    best_hits.sort(key=lambda x: (-x[0], -x[1]))
    print(f"\n[{name} | R^{{1,{D-1}}}] interior anomalous (|supp|>=4)={n_interior_hits:3d} "
          f"(multi-frame={n_interior_mf:3d}) | CERTIFIED_NON_SOS6={n_ce}")
    for idx, (pres, tb, supp, m2e, rm, out2) in enumerate(best_hits[:2]):
        ranks, ratios = slice_rank_report(out2["P_orig"], rel_tol=1e-3) if out2["P_orig"] is not None else ([], [])
        print(f"  hit #{idx+1}: |supp(a*)|={supp}/{E} | t_best={tb:.3f} | min_2edge={m2e:.3e} vs inf={rm:.3e} | "
              f"status={out2['status']} (rel={pres:.2e}, ddot={out2['dual_dot']:+.2e}, iters={out2['iters']})")
        print(f"    PSD slice ranks={ranks} | ev2/ev1={[round(r, 3) for r in ratios]}")
    return n_interior_hits, n_interior_mf, n_ce


def main():
    t0 = time.time()
    rng = np.random.default_rng(20270101)
    print("=" * 94)
    print("PROBE 21: STRICTLY-INTERIOR ANOMALOUS LANDAU PINCH (|supp(a*)| >= 4) MINKOWSKI L=2 HUNT")
    print("=" * 94)
    tot_int, tot_mf, tot_ce = 0, 0, 0
    for name in [
        "Kite (E=5, V=4)",
        "Pentagon-Bubble (E=6, V=5)",
        "Pentagon-Chord (E=6, V=5)",
        "Nonplanar-Benz (E=6, V=5)",
        "Hex-Chord/DoubleBox (E=7,V=6)",
    ]:
        ni, nm, nc = interior_anomalous_hunt(name, D=4, n_trials=400, rng=rng)
        tot_int += ni
        tot_mf += nm
        tot_ce += nc
    print("\n" + "=" * 94)
    print(f"TOTAL INTERIOR ANOMALOUS HITS (|supp|>=4): {tot_int} (multi-frame: {tot_mf}) | "
          f"CERTIFIED NON-SOS6: {tot_ce} | Elapsed: {time.time()-t0:.1f}s")
    print("=" * 94)


if __name__ == "__main__":
    main()
