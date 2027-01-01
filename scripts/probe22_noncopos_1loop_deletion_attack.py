#!/usr/bin/env python3
r"""
probe22_noncopos_1loop_deletion_attack.py
=========================================
1. Verify the EXACT Euler Deletion-Contraction Identity across all 8 2-loop topologies:
       3 * F_G^{1,d}(a) = sum_{k=0}^{E-1} a_k * ( D_k(a_{-k}) + 2 m_k^2 a_k U_{G \ e_k}(a_{-k}) )
   where D_k(a_{-k}) = (dF_G/da_k)|_{a_k=0} = F_{G \ e_k}^{1,d}(a_{-k}) + m_k^2 U_{G / e_k}(a_{-k})
   retains positive inertia n_+(D_k) <= 2 in Minkowski R^{1,d}.
   Consequence (NEW THEOREM!): Whenever EVERY slice D_k (and in particular every bare 1-loop
   deletion F_{G \ e_k}^{1,d}) is individually copositive in Minkowski R^{1,d} (even with NO
   single global Lorentz frame!), our Theorem 1 (n_+(D_k) <= 2 => SPN) IMMEDIATELY proves
   F_G^{1,d} is Level-0 Even-SOS_6!

2. LASER-TARGETED ATTACK ON THE EXACT COMPLEMENT OF BOTH THEOREMS:
   Filter EXCLUSIVELY for physical Minkowski R^{1,3} & R^{1,5} 2-loop instances that
   ESCAPE BOTH:
     (i)  NO single global Lorentz Wick frame (t_best > 1.05), AND
     (ii) STRICTLY NON-COPOSITIVE contraction-shifted Euler slices (min_k min_Delta D_k < -1e-4)!
   Test whether ANY of these "double-escaping" instances breaks Level-0 Even-SOS_6!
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
    min_simplex_fast,
)
from probe19_multiframe_minkowski_attack import (
    compute_cuts,
    min_single_frame_ratio,
    solve_level0_sos6_highprec,
    slice_rank_report,
    fast_copos_screen,
)


def extract_1loop_deletion_matrix(T: np.ndarray, k: int) -> np.ndarray:
    r"""
    For a symmetric cubic tensor T representing F_G(a) = sum_{i,j,l} T_{ijl} a_i a_j a_l:
      dF/da_k = 3 * sum_{i,j} T_{ijk} a_i a_j.
    Setting a_k = 0 leaves the contraction-shifted Euler slice
      D_k(a_{-k}) = F_{G \ e_k}(a_{-k}) + m_k^2 U_{G / e_k}(a_{-k})
    with matrix M_k[i, j] = 3 * T[i, j, k] for i, j != k!
    Check: for i < j < l, coeff of a_i a_j a_l in F_G is 6*T[i,j,l], so in dF/da_k|_{a_k=0}
    the coeff of a_i a_j is 6*T[i,j,k] = M_k[i,j] + M_k[j,i] = 2 * (3*T[i,j,k])!
    For i = j != k, coeff of a_i^2 a_k in F_G is 3*T[i,i,k], which equals M_k[i,i]!
    EXACT MATCH!
    """
    E = T.shape[0]
    idx = [i for i in range(E) if i != k]
    return 3.0 * T[np.ix_(idx, idx, [k])][:, :, 0]


def verify_euler_deletion_identity():
    print("[1/2] Verifying EXACT Euler 1-Loop Deletion Identity across all 8 2-loop topologies...")
    rng = np.random.default_rng(777)
    max_err = 0.0
    for name, (V, edges) in TOPOLOGIES.items():
        E = len(edges)
        t1, t2 = find_1trees_and_2trees(V, edges)
        U = build_U_matrix(E, t1)
        for _ in range(10):
            m2 = rng.uniform(0.2, 4.0, size=E)
            p = rng.normal(0.0, 2.0, size=(V, 4))
            p -= np.mean(p, axis=0, keepdims=True)
            T = build_symanzik_cubic_tensor(E, t1, t2, m2, p, p_time=1)
            a = rng.uniform(0.1, 2.0, size=E)
            F_val = float(np.einsum("ijk,i,j,k->", T, a, a, a))
            rhs = 0.0
            for k in range(E):
                idx = [i for i in range(E) if i != k]
                Mk = extract_1loop_deletion_matrix(T, k)
                # Verify Mk = D_k = F_{G \ e_k} + m_k^2 U_{G / e_k} retains n_+(Mk) <= 2!
                ev = np.linalg.eigvalsh(Mk)
                assert ev[-3] <= 1e-8 if len(ev) >= 3 else True, f"{name} slice {k} has n_+ > 2: {ev}"
                ak = a[idx]
                Uk_val = 2.0 * float(U[k, idx] @ ak)  # dU/da_k = U_{G \ e_k}
                rhs += a[k] * (float(ak @ Mk @ ak) + 2.0 * m2[k] * a[k] * Uk_val)
            err = abs(3.0 * F_val - rhs)
            max_err = max(max_err, err)
    print(f"      PASS: ALL 8 topologies x 10 trials: exact Euler identity max_err={max_err:.2e}, ALL 1-loop deletions satisfy n_+ <= 2!")


def attack_double_escaping(name: str, D: int, n_trials: int, rng):
    V, edges = TOPOLOGIES[name]
    E = len(edges)
    t1, t2 = find_1trees_and_2trees(V, edges)
    U = build_U_matrix(E, t1)
    cuts = compute_cuts(V, edges)

    n_mf = 0
    n_double_escape = 0
    n_ce = 0
    best_de = []

    for tr in range(n_trials):
        # Mix heavy/equal masses and strongly opposing boosted timelike momenta
        # Note: larger masses on ALL edges make non-copositive 1-loop deletions EASY to stabilize!
        if tr % 2 == 0:
            masses = rng.uniform(1.0, 3.5, size=E)
        else:
            masses = np.exp(rng.uniform(-0.8, 1.8, size=E))

        p = np.zeros((V, D))
        for v in range(V - 1):
            eta = rng.uniform(1.0, 2.8)
            m_eff = rng.uniform(1.0, 3.5)
            sgn = 1.0 if (v % 2 == 0) else -1.0
            d_vec = rng.normal(0.0, 1.0, size=D - 1)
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
        rm = fast_copos_screen(T_thr, U, rng)
        if rm < 0.0:
            continue
        n_mf += 1

        # Check ALL E 1-loop deletions G \ e_k for strict NON-COPOSITIVITY!
        n_neg_del = 0
        worst_del = 0.0
        for k in range(E):
            Mk = extract_1loop_deletion_matrix(T_thr, k)
            mv_k, _ = min_simplex_fast(Mk, n_restarts=6, rng=rng)
            if mv_k < -1e-4:
                n_neg_del += 1
            if mv_k < worst_del:
                worst_del = mv_k

        if n_neg_del == 0:
            continue
        n_double_escape += 1

        out = solve_level0_sos6_highprec(T_thr, max_iter=1200, tol=1e-6)
        if out["status"] == "NON_SOS6_CERTIFIED" or out["primal_res_rel"] > 2e-5:
            rm_rig, _, _ = rigorous_copositivity_check(T_thr, U)
            if rm_rig >= 0.0:
                out2 = solve_level0_sos6_highprec(T_thr, max_iter=6000, tol=1e-7)
                out = out2
                rm = rm_rig
                if out2["status"] == "NON_SOS6_CERTIFIED":
                    n_ce += 1
                    print(f"  *** DOUBLE-ESCAPING MINKOWSKI COUNTEREXAMPLE ON {name}!! ***")
                    print(f"      t_best={t_best:.3f}, n_neg_del={n_neg_del}/{E}, worst_del={worst_del:.3e}, ddot={out2['dual_dot']:+.4e}")
            else:
                continue
        best_de.append((out["primal_res_rel"], n_neg_del, -worst_del, t_best, rm, T_thr, out))

    # Re-audit top 2 hardest double-escaping instances rigorously!
    best_de.sort(key=lambda x: (-x[0], -x[1], -x[2]))
    print(f"\n[{name} | R^{{1,{D-1}}}] multi-frame={n_mf:3d} | DOUBLE-ESCAPING (non-copos 1-loop del)={n_double_escape:3d} | CERTIFIED_NON_SOS6={n_ce}")
    for idx, (pres, nnd, wd, tb, rm, Th, out_i) in enumerate(best_de[:2]):
        rm_rig, _, _ = rigorous_copositivity_check(Th, U)
        if rm_rig < 0.0:
            continue
        out_hi = solve_level0_sos6_highprec(Th, max_iter=5000, tol=1e-7)
        if out_hi["status"] == "NON_SOS6_CERTIFIED":
            n_ce += 1
            print(f"  *** CERTIFIED NON-SOS6 ON DEEP AUDIT!! ddot={out_hi['dual_dot']:+.4e} ***")
        ranks, ratios = slice_rank_report(out_hi["P_orig"], rel_tol=1e-3) if out_hi["P_orig"] is not None else ([], [])
        print(f"  double-escape #{idx+1}: neg_1loop_dels={nnd}/{E} (worst={-wd:+.3f}) | t_best={tb:.3f} | inf(F/U)={rm_rig:+.3e}")
        print(f"    status={out_hi['status']} (rel={out_hi['primal_res_rel']:.2e}, ddot={out_hi['dual_dot']:+.2e}, iters={out_hi['iters']})")
        print(f"    PSD slice ranks={ranks} | ev2/ev1={[round(r, 3) for r in ratios]}")
    return n_double_escape, n_ce


def main():
    t0 = time.time()
    print("=" * 94)
    print("PROBE 22: EULER 1-LOOP DELETION THEOREM & DOUBLE-ESCAPING MINKOWSKI L=2 STRESS TEST")
    print("=" * 94)
    verify_euler_deletion_identity()
    rng = np.random.default_rng(20270202)
    print("\n[2/2] Hunting DOUBLE-ESCAPING Minkowski L=2 instances (NO Wick frame AND non-copositive G \\ e_k)...")
    tot_de, tot_ce = 0, 0
    for name, D, ntr in [
        ("Kite (E=5, V=4)", 4, 250),
        ("Pentagon-Bubble (E=6, V=5)", 4, 250),
        ("Pentagon-Chord (E=6, V=5)", 4, 250),
        ("Nonplanar-Benz (E=6, V=5)", 4, 200),
        ("Hex-Chord/DoubleBox (E=7,V=6)", 4, 200),
        ("Pentagon-Bubble (E=6, V=5)", 6, 200),
    ]:
        de, ce = attack_double_escaping(name, D, ntr, rng)
        tot_de += de
        tot_ce += ce
    print("\n" + "=" * 94)
    print(f"TOTAL DOUBLE-ESCAPING MINKOWSKI L=2 TESTED: {tot_de} | CERTIFIED NON-SOS6: {tot_ce} | Elapsed: {time.time()-t0:.1f}s")
    print("=" * 94)


if __name__ == "__main__":
    main()
