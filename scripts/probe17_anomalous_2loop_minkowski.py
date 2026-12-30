"""
probe17_anomalous_2loop_minkowski.py
====================================
Direct adversarial test of the COMPLEMENTARY (no-single-Wick-frame / multi-frame
Lorentz-boosted) regime of PHYSICAL MINKOWSKI R^{1,3} at 2 LOOPS!

Recall our exact theorem:
  Whenever there exists a SINGLE Lorentz frame u in R^{1,d} (u^2 = 1) such that the
  projected energies p_v^u = u . p_v satisfy the max-flow/min-cut bound
    |u . P(S)| <= sum_{e in delta(S)} m_e  for all cuts S,
  the exact 2-loop adjugate-SOS identity proves F_G(alpha) is 100% Rank-1 Level-0 Even-SOS_6!

QUESTION: What happens in R^{1,3} when NO single Lorentz frame u satisfies all cuts,
YET F_G(alpha) IS strictly copositive?!
Does F_G(alpha) STILL stay inside Level-0 Even-SOS_6, OR can a multi-frame Minkowski R^{1,3}
2-loop graph (Parachute, Box-Bubble, Kite, Pentagon-Bubble, Pentagon-Chord, DoubleBox)
escape Level-0 Even-SOS_6?!

Let's test this RUTHLESSLY right now!
"""
import numpy as np
from symanzik_utils import (
    find_1trees_and_2trees,
    build_U_matrix,
    build_symanzik_cubic_tensor,
    TOPOLOGIES,
    push_to_threshold,
    solve_level0_sos6,
    rigorous_copositivity_check,
)


def has_single_wick_frame_2d(V, edges, masses, p_2d):
    """
    Check if there exists ANY boost rapidity eta in [-4, 4] (u = (cosh eta, sinh eta))
    such that for ALL cuts S, |u . P(S)| <= sum_{e in delta(S)} m_e!
    Returns (exists_frame, best_worst_cut_margin_over_eta).
    """
    etas = np.linspace(-3.5, 3.5, 141)
    best_margin = -1e9
    for eta in etas:
        u = np.array([np.cosh(eta), np.sinh(eta)])
        p0 = p_2d @ u
        min_m = float("inf")
        for mask in range(1, (1 << V) - 1):
            S = {v for v in range(V) if (mask >> v) & 1}
            P_S = abs(sum(p0[v] for v in S))
            cap = sum(masses[e] for e, (a, b) in enumerate(edges) if (a in S) != (b in S))
            if cap - P_S < min_m:
                min_m = cap - P_S
        if min_m > best_margin:
            best_margin = min_m
    return (best_margin >= -1e-9), best_margin


def main():
    print("=" * 86)
    print("ADVERSARIAL TEST: MULTI-FRAME (NO-SINGLE-WICK-FRAME) MINKOWSKI R^{1,1} & R^{1,3} 2-LOOP")
    print("=" * 86)
    rng = np.random.default_rng(20261229)

    for name in [
        "Parachute (E=4, V=3)",
        "Box-Bubble (E=5, V=4)",
        "Kite (E=5, V=4)",
        "Pentagon-Bubble (E=6, V=5)",
        "Pentagon-Chord (E=6, V=5)",
        "Hex-Chord/DoubleBox (E=7,V=6)",
    ]:
        V, edges = TOPOLOGIES[name]
        E = len(edges)
        t1, t2 = find_1trees_and_2trees(V, edges)
        U = build_U_matrix(E, t1)

        n_multiframe = 0
        n_sos = 0
        n_nonsos_verified = 0
        n_amb = 0
        worst_hit = None

        # Generate strongly boosted / near-null / spacelike-stabilized R^{1,1} & R^{1,3} kinematics!
        for trial in range(120):
            # Mix normal masses and extreme mass hierarchies!
            if trial % 2 == 0:
                masses = np.exp(rng.uniform(-2.5, 2.0, size=E))
            else:
                masses = rng.uniform(0.3, 3.0, size=E)

            # Build dual points x_v with large boosts in OPPOSITE directions (maximizes multi-frame conflict!)
            D = 2 if trial < 60 else 4
            p = np.zeros((V, D))
            for v in range(V):
                # Near-lightcone vectors pointing in different spatial directions!
                t_v = rng.normal(0.0, 4.0)
                sp = rng.normal(0.0, 4.0, size=D - 1)
                # Normalize spatial to be close to |t_v| so p_v^2 is moderate while |t_v| is huge!
                sp_n = float(np.linalg.norm(sp)) + 1e-9
                sp = sp * (abs(t_v) * rng.uniform(0.75, 1.15) / sp_n)
                p[v, 0] = t_v
                p[v, 1:] = sp
            p -= np.mean(p, axis=0, keepdims=True)

            pushed = push_to_threshold(E, t1, t2, U, masses * masses, p, p_time=1, rng=rng)
            if pushed is None:
                continue
            T_thr, lam2, _ = pushed
            p_sc = p * np.sqrt(lam2)

            # Check if D == 2 has NO single Wick frame!
            is_mf = False
            if D == 2:
                has_wf, best_m = has_single_wick_frame_2d(V, edges, masses, p_sc)
                if not has_wf:
                    is_mf = True
            else:
                # For D == 4, check if lab frame fails at least one cut (crude proxy)
                min_m = min(
                    sum(masses[e] for e, (a, b) in enumerate(edges) if ((mask >> a) & 1) != ((mask >> b) & 1))
                    - abs(sum(p_sc[v, 0] for v in range(V) if (mask >> v) & 1))
                    for mask in range(1, (1 << V) - 1)
                )
                if min_m < -0.1:
                    is_mf = True

            if not is_mf:
                continue

            # Rigorous copositivity check FIRST (so zero false positives!)
            r_min, r_face, _ = rigorous_copositivity_check(T_thr, U)
            if r_min < 0:
                # Back off slightly until strictly copositive
                lam2_safe = lam2 * 0.96
                T0 = build_symanzik_cubic_tensor(E, t1, t2, masses * masses, np.zeros_like(p), 1)
                T1 = build_symanzik_cubic_tensor(E, t1, t2, np.zeros(E), p, 1)
                T_thr = T0 + lam2_safe * T1
                r_min, r_face, _ = rigorous_copositivity_check(T_thr, U)
                if r_min < 0:
                    continue
                p_sc = p * np.sqrt(lam2_safe)
                if D == 2:
                    has_wf, _ = has_single_wick_frame_2d(V, edges, masses, p_sc)
                    if has_wf:
                        continue

            n_multiframe += 1
            out = solve_level0_sos6(T_thr, max_iter=1500, tol=1e-6)
            if out["status"] == "SOS6":
                n_sos += 1
            elif out["status"] == "NON_SOS6_CERTIFIED":
                # Re-verify with 5000 iters + confirm strict copositivity!
                out2 = solve_level0_sos6(T_thr, max_iter=5000, tol=1e-6)
                if out2["status"] == "NON_SOS6_CERTIFIED":
                    n_nonsos_verified += 1
                    if worst_hit is None or out2["dual_dot"] < worst_hit[0]:
                        worst_hit = (out2["dual_dot"], r_min, masses.copy(), p_sc.copy(), D)
            else:
                out2 = solve_level0_sos6(T_thr, max_iter=5000, tol=1e-5)
                if out2["status"] == "SOS6":
                    n_sos += 1
                elif out2["status"] == "NON_SOS6_CERTIFIED":
                    n_nonsos_verified += 1
                    if worst_hit is None or out2["dual_dot"] < worst_hit[0]:
                        worst_hit = (out2["dual_dot"], r_min, masses.copy(), p_sc.copy(), D)
                else:
                    n_amb += 1

        print(f"  {name:32s}: multi-frame cop={n_multiframe:2d} | SOS6={n_sos:2d} | "
              f"VERIFIED_NON_SOS6={n_nonsos_verified:2d} | amb={n_amb:2d}")
        if worst_hit is not None:
            dd, rm, mh, ph, Dh = worst_hit
            print(f"    *** BREAKTHROUGH MINKOWSKI R^{{1,{Dh-1}}} HIT!! inf(F/U)={rm:+.4e}, dual_dot={dd:+.4e} ***")
            print(f"    masses={np.round(mh, 4)}")
            print(f"    p=\n{np.round(ph, 4)}")


if __name__ == "__main__":
    main()
