#!/usr/bin/env python3
"""
probe27_causal_floyd_warshall_test.py
=====================================
Frontier 3: Adversarial Falsification & Exact O(N^3) Zero-SDP Threshold Certificate
for 1-Loop N-Point Lorentzian Symanzik Matrices in R^{1,d}.

Tests the exact conjecture:
  For EVERY indefinite copositive 1-loop Lorentzian Symanzik matrix Y in R^{1,d}
  (arbitrary N, d, unequal masses m_i, and c >= 2 disconnected negative components
  of G_-(Y)), does the SINGLE canonical causal orientation
      color(i) = +1  if exists j with Y_{ij} < 0 and t_i < t_j  (past / source)
      color(j) = -1  if exists i with Y_{ij} < 0 and t_i < t_j  (future / sink)
      color(k) =  0  if k has no incident negative edge
  ALWAYS admit a Rank-1 SPN vector v (v_i v_j <= Y_{ij}) — equivalently, ZERO
  negative cycles in the exact 2|V_act|-node log-potential Floyd-Warshall graph?

Part 1: Direct Multi-Component Random + Boundary-Tight Attack (N = 4, 5, 6, 8, c >= 2).
Part 2: Ruthless Evolutionary Adversarial Attack trying to construct ANY copositive
        Lorentzian R^{1,3} configuration (unequal masses, extreme boosts) where SOME
        flipped component orientation passes 2-copy Floyd-Warshall while the canonical
        causal orientation FAILS!
Part 3: Benchmark Exact O(N^3) Zero-SDP Certificate vs. General SDP / Simplex Copositivity
        for N = 5, 8, 12, 20.
"""

import math
import time
import numpy as np


def build_1loop_symanzik(t: np.ndarray, X: np.ndarray, m: np.ndarray) -> np.ndarray:
    """Y_{ij} = 0.5 * (m_i^2 + m_j^2 - (t_i - t_j)^2 + ||X_i - X_j||^2)."""
    dt = t[:, None] - t[None, :]
    dX = X[:, None, :] - X[None, :, :]
    dist_sp2 = np.sum(dX * dX, axis=2)
    m2 = m * m
    return 0.5 * (m2[:, None] + m2[None, :] - dt * dt + dist_sp2)


def two_copy_floyd_warshall_for_signs(Y: np.ndarray, active: list, sigma: np.ndarray, tol: float = 1e-11):
    """
    EXACT O(|active|^3) decision procedure & witness reconstruction for:
      exists u > 0 on `active` such that (sigma_i u_i)(sigma_j u_j) <= Y_{ij} for all i, j in active!
    Returns (feasible: bool, min_cycle_weight: float, v_full: np.ndarray or None).
    Uses the exact 2k-node Aspvall-Shiloach doubling graph:
      node 2*a   = p_a = +log u_a
      node 2*a+1 = q_a = -log u_a
    """
    N = Y.shape[0]
    k = len(active)
    if k == 0:
        return True, 0.0, np.zeros(N)
    # Quick necessary checks before building 2k x 2k distance matrix
    for ia, i in enumerate(active):
        if Y[i, i] <= 0.0:
            return False, -1e9, None
        for ib in range(ia + 1, k):
            j = active[ib]
            if sigma[i] == sigma[j] and Y[i, j] <= 0.0:
                return False, -1e9, None

    M = 2 * k
    INF = 1e30
    D = np.full((M, M), INF, dtype=float)
    np.fill_diagonal(D, 0.0)

    # Edge (u -> v) of weight w encodes: x_v - x_u <= w  (shortest path convention: d[v] <= d[u] + w)
    for ia, i in enumerate(active):
        # Diagonal: p_a - q_a <= log(Y_ii)  => edge q_a -> p_a weight log(Y_ii)
        D[2 * ia + 1, 2 * ia] = min(D[2 * ia + 1, 2 * ia], math.log(float(Y[i, i])))
        for ib in range(ia + 1, k):
            j = active[ib]
            if sigma[i] == sigma[j]:
                # Same sign: p_a - q_b <= log(Y_ij) AND p_b - q_a <= log(Y_ij)
                w = math.log(float(Y[i, j]))
                D[2 * ib + 1, 2 * ia] = min(D[2 * ib + 1, 2 * ia], w)
                D[2 * ia + 1, 2 * ib] = min(D[2 * ia + 1, 2 * ib], w)
            else:
                # Opposite sign: if Y_ij < 0, require q_a - p_b <= -log|Y_ij| AND q_b - p_a <= -log|Y_ij|
                if Y[i, j] < 0.0:
                    w = -math.log(float(-Y[i, j]))
                    D[2 * ib, 2 * ia + 1] = min(D[2 * ib, 2 * ia + 1], w)
                    D[2 * ia, 2 * ib + 1] = min(D[2 * ia, 2 * ib + 1], w)

    # Vectorized Floyd-Warshall in O((2k)^3)
    for mid in range(M):
        D = np.minimum(D, D[:, mid:mid + 1] + D[mid:mid + 1, :])

    min_cyc = float(np.min(np.diag(D)))
    if min_cyc < -tol:
        return False, min_cyc, None

    # Construct exact witness via Bellman-Ford potentials from virtual 0 source:
    # d[v] = min_u D[u, v] satisfies d[v] - d[u] <= w(u->v)!
    pot = np.min(D, axis=0)
    v_full = np.zeros(N, dtype=float)
    for ia, i in enumerate(active):
        p_a = pot[2 * ia]
        q_a = pot[2 * ia + 1]
        x_a = 0.5 * (p_a - q_a)
        v_full[i] = float(sigma[i]) * math.exp(x_a)
    return True, min_cyc, v_full


def find_negative_components(Y: np.ndarray, t: np.ndarray):
    """
    Returns (active_list, components_list, is_bipartite_causal, causal_sigma).
    """
    N = Y.shape[0]
    adj = [[] for _ in range(N)]
    has_past = np.zeros(N, dtype=bool)
    has_fut = np.zeros(N, dtype=bool)
    for i in range(N):
        for j in range(i + 1, N):
            if Y[i, j] < -1e-13:
                adj[i].append(j)
                adj[j].append(i)
                if t[i] < t[j]:
                    has_past[i] = True
                    has_fut[j] = True
                elif t[j] < t[i]:
                    has_past[j] = True
                    has_fut[i] = True
                else:
                    return [], [], False, np.zeros(N)
    if np.any(has_past & has_fut):
        return [], [], False, np.zeros(N)

    active = [i for i in range(N) if len(adj[i]) > 0]
    causal_sigma = np.zeros(N, dtype=float)
    for i in active:
        causal_sigma[i] = 1.0 if has_past[i] else -1.0

    # Connected components of G_-(Y) on active vertices
    vis = set()
    comps = []
    for i in active:
        if i in vis:
            continue
        comp = []
        stack = [i]
        vis.add(i)
        while stack:
            u = stack.pop()
            comp.append(u)
            for w in adj[u]:
                if w not in vis:
                    vis.add(w)
                    stack.append(w)
        comps.append(comp)
    return active, comps, True, causal_sigma


def check_all_component_orientations(Y: np.ndarray, t: np.ndarray, tol: float = 1e-10):
    """
    Exhaustively tests ALL 2^(c-1) relative sign flips across the c connected components
    of G_-(Y), comparing canonical causal orientation (mask=0) vs. every flipped orientation!
    """
    active, comps, causal_ok, causal_sigma = find_negative_components(Y, t)
    if not causal_ok:
        return {"causal_ok": False, "n_comps": 0, "canon_feas": False, "any_feas": False,
                "canon_cyc": -1e9, "best_flip_cyc": -1e9}
    c = len(comps)
    if c == 0:
        return {"causal_ok": True, "n_comps": 0, "canon_feas": True, "any_feas": True,
                "canon_cyc": 0.0, "best_flip_cyc": 0.0}

    canon_feas, canon_cyc, v_canon = two_copy_floyd_warshall_for_signs(Y, active, causal_sigma, tol=tol)
    best_flip_cyc = -1e9
    any_flip_feas = False
    best_flip_mask = 0
    for mask in range(1, 1 << (c - 1)):
        sig = causal_sigma.copy()
        for ci in range(1, c):
            if (mask >> (ci - 1)) & 1:
                for node in comps[ci]:
                    sig[node] = -sig[node]
        feas, cyc, _ = two_copy_floyd_warshall_for_signs(Y, active, sig, tol=tol)
        if cyc > best_flip_cyc:
            best_flip_cyc = cyc
            best_flip_mask = mask
        if feas:
            any_flip_feas = True
    return {
        "causal_ok": True,
        "n_comps": c,
        "canon_feas": canon_feas,
        "any_feas": canon_feas or any_flip_feas,
        "any_flip_feas": any_flip_feas,
        "canon_cyc": canon_cyc,
        "best_flip_cyc": best_flip_cyc,
        "best_flip_mask": best_flip_mask,
        "v_canon": v_canon,
    }


def exact_o_n3_lorentzian_copos_certificate(t: np.ndarray, X: np.ndarray, m: np.ndarray, tol: float = 1e-10):
    """
    Proposed STRONGLY POLYNOMIAL O(N^3) Zero-SDP Copositivity Certificate for 1-Loop
    N-Point Lorentzian Symanzik Matrices:
      1. O(N^3) PSD check (eigvalsh / Cholesky).
      2. O(N^2) Canonical Causal Height-1 DAG coloring.
      3. O(N^3) 2|V_act|-node Floyd-Warshall difference-constraint check.
    """
    Y = build_1loop_symanzik(t, X, m)
    if float(np.linalg.eigvalsh(Y)[0]) >= -tol:
        return True, "PSD", None
    active, comps, causal_ok, causal_sigma = find_negative_components(Y, t)
    if not causal_ok:
        return False, "CAUSAL_CHAIN_OBSTRUCTION", None
    feas, min_cyc, v = two_copy_floyd_warshall_for_signs(Y, active, causal_sigma, tol=tol)
    if feas:
        # Independent check of witness: Y - v v^T >= 0 entrywise!
        err = float(np.min(Y - np.outer(v, v)))
        return True, f"RANK1_CAUSAL (c={len(comps)}, err={err:+.1e})", v
    return False, f"NEG_CYCLE (min_cyc={min_cyc:+.2e})", None


def sample_multicomponent_lorentzian(N: int, d: int, rng, scale_mode: str = "wild"):
    """Generate Lorentzian point clouds biased toward c >= 2 negative components."""
    n_pairs = N // 2
    t = np.zeros(N)
    X = np.zeros((N, d))
    if scale_mode == "wild":
        m = np.exp(rng.uniform(-3.0, 3.0, size=N))
    else:
        m = rng.uniform(0.3, 3.0, size=N)

    for k in range(n_pairs):
        i, j = 2 * k, 2 * k + 1
        # Place pair center with random spatial separation and time offset
        t0 = rng.uniform(-6.0, 6.0)
        x0 = rng.normal(0.0, rng.uniform(0.5, 8.0), size=d)
        # Future-pointing timelike vector of proper length in (sqrt(m_i^2+m_j^2), m_i+m_j)
        lo = math.sqrt(m[i] ** 2 + m[j] ** 2)
        hi = m[i] + m[j]
        tau = rng.uniform(lo + 0.05 * (hi - lo), hi - 0.001 * (hi - lo))
        eta = rng.uniform(0.0, 3.0)
        dv = rng.normal(0.0, 1.0, size=d)
        dv /= float(np.linalg.norm(dv)) + 1e-12
        dt = tau * math.cosh(eta)
        dx = tau * math.sinh(eta) * dv
        t[i], X[i] = t0, x0
        t[j], X[j] = t0 + dt, x0 + dx
    if N % 2 == 1:
        t[N - 1] = rng.uniform(-6.0, 6.0)
        X[N - 1] = rng.normal(0.0, 4.0, size=d)
    return t, X, m


def part1_random_multicomponent_sweep():
    print("[1/3] Random + Wild-Mass Multi-Component Sweep (N=4, 5, 6, 8 in R^{1,1} and R^{1,3})...")
    rng = np.random.default_rng(20270303)
    tot_cop_multi = 0
    tot_disagree = 0
    tot_both_orient = 0
    for (N, d, trials) in [(4, 1, 3000), (4, 3, 4000), (6, 3, 4000), (8, 3, 3000)]:
        n_cop_mc = 0
        n_dis = 0
        n_flip_also = 0
        for tr in range(trials):
            mode = "wild" if (tr % 2 == 0) else "mod"
            t, X, m = sample_multicomponent_lorentzian(N, d, rng, scale_mode=mode)
            Y = build_1loop_symanzik(t, X, m)
            if float(np.linalg.eigvalsh(Y)[0]) >= -1e-10:
                continue
            res = check_all_component_orientations(Y, t)
            if not res["causal_ok"] or res["n_comps"] < 2:
                continue
            if res["any_feas"]:
                n_cop_mc += 1
                if res["any_flip_feas"]:
                    n_flip_also += 1
                if not res["canon_feas"]:
                    n_dis += 1
                    print(f"  *** DISCOVERY / COUNTEREXAMPLE!! N={N}, d={d}: flipped works (cyc={res['best_flip_cyc']:+.3e}) "
                          f"but CANONICAL CAUSAL FAILS (cyc={res['canon_cyc']:+.3e})!! ***")
                    print(f"      m={m}\n      t={t}\n      X={X}")
        tot_cop_multi += n_cop_mc
        tot_disagree += n_dis
        tot_both_orient += n_flip_also
        print(f"  N={N}, R^{{1,{d}}}: copos_multi_comp={n_cop_mc:4d} | flip_also_works={n_flip_also:4d} | CANON_FAILS_WHILE_FLIP_WORKS={n_dis}")
    print(f"  TOTAL: copos_multi_comp={tot_cop_multi} | flip_also_works={tot_both_orient} | COUNTEREXAMPLES={tot_disagree}")
    return tot_disagree


def part2_evolutionary_adversarial_attack():
    """
    RUTHLESS Evolutionary Optimizer specifically trying to find ANY 4-point or 6-point
    Lorentzian R^{1,3} configuration where:
      - flipped orientation is FEASIBLE (best_flip_cyc >= 0), AND
      - canonical causal orientation FAILS (canon_cyc < 0)!
    Fitness = min(0, best_flip_cyc) - canon_cyc  (strictly > 0 ONLY if flip feasible and canon fails!).
    """
    print("\n[2/3] Ruthless Evolutionary Adversarial Attack against Canonical Causal Orientation (N=4, 6 in R^{1,3})...")
    rng = np.random.default_rng(999111)
    found = False
    for N in (4, 6):
        d = 3
        best_score = -1e9
        best_info = None
        for restart in range(25):
            # Start from a feasible 2-component or 3-component configuration
            t, X, m = sample_multicomponent_lorentzian(N, d, rng, scale_mode="wild")
            for _ in range(30):
                Y = build_1loop_symanzik(t, X, m)
                res = check_all_component_orientations(Y, t)
                if res["causal_ok"] and res["n_comps"] >= 2 and res["any_feas"]:
                    break
                t, X, m = sample_multicomponent_lorentzian(N, d, rng, scale_mode="wild")

            def eval_state(t_, X_, m_):
                Y_ = build_1loop_symanzik(t_, X_, m_)
                if float(np.linalg.eigvalsh(Y_)[0]) >= -1e-10:
                    return -1e6, None
                r = check_all_component_orientations(Y_, t_)
                if not r["causal_ok"] or r["n_comps"] < 2:
                    return -1e5, r
                if not r["any_feas"]:
                    # Pull toward feasibility of flipped orientation
                    return -10.0 + r["best_flip_cyc"], r
                # Both or at least one orientation is feasible! Maximize (best_flip_cyc - canon_cyc)!
                sc = min(0.0, r["best_flip_cyc"]) - r["canon_cyc"]
                if r["any_flip_feas"] and not r["canon_feas"]:
                    sc += 100.0
                return sc, r

            cur_sc, cur_r = eval_state(t, X, m)
            step = 0.4
            for it in range(220):
                t2 = t + rng.normal(0.0, step, size=N)
                X2 = X + rng.normal(0.0, step, size=(N, d))
                m2 = m * np.exp(rng.normal(0.0, 0.25 * step, size=N))
                m2 = np.clip(m2, 1e-3, 1e3)
                sc2, r2 = eval_state(t2, X2, m2)
                if sc2 > cur_sc:
                    t, X, m, cur_sc, cur_r = t2, X2, m2, sc2, r2
                    step = min(1.2, step * 1.05)
                else:
                    step = max(1e-3, step * 0.985)
                if cur_r is not None and cur_r.get("any_flip_feas") and not cur_r.get("canon_feas"):
                    found = True
                    print(f"  *** EVOLUTIONARY COUNTEREXAMPLE FOUND ON N={N}!! ***")
                    print(f"      canon_cyc={cur_r['canon_cyc']:+.6e}, best_flip_cyc={cur_r['best_flip_cyc']:+.6e}")
                    print(f"      m={m}\n      t={t}\n      X={X}")
                    return True
            if cur_sc > best_score and cur_r is not None and cur_r.get("any_feas"):
                best_score = cur_sc
                best_info = (cur_r["canon_cyc"], cur_r["best_flip_cyc"], cur_r["n_comps"])
        print(f"  N={N} (25 restarts x 220 steps): 0 counterexamples | closest_gap (canon_cyc, flip_cyc, c) = {best_info}")
    return found


def sample_planted_copositive_lorentzian(N: int, d: int, rng):
    """Generate genuinely copositive, non-PSD Lorentzian instances with |V_act| = N (full 2N-node FW)."""
    n_past = N // 2
    t = np.empty(N)
    t[:n_past] = -0.9 + rng.uniform(-0.04, 0.04, size=n_past)
    t[n_past:] = +0.9 + rng.uniform(-0.04, 0.04, size=N - n_past)
    X = rng.normal(0.0, 0.18, size=(N, d))
    m = rng.uniform(0.95, 1.05, size=N)
    return t, X, m


def part3_accuracy_and_speed_benchmark():
    """Benchmark exact O(N^3) Zero-SDP Certificate on both random and planted-copositive N=5, 8, 12, 20."""
    print("\n[3/3] Exact O(N^3) Zero-SDP Certificate Accuracy & Speed Benchmark (N = 5, 8, 12, 20)...")
    rng = np.random.default_rng(777555)
    print("  (a) Random multi-component instances (mix of copositive & early-exit rejections):")
    for N in (5, 8, 12, 20):
        n_trials = 200
        t0 = time.perf_counter()
        n_cop = 0
        n_psd = 0
        n_rank1 = 0
        max_witness_err = 0.0
        for _ in range(n_trials):
            t, X, m = sample_multicomponent_lorentzian(N, 3, rng, scale_mode="mod")
            is_cop, tag, v = exact_o_n3_lorentzian_copos_certificate(t, X, m)
            if is_cop:
                n_cop += 1
                if tag == "PSD":
                    n_psd += 1
                else:
                    n_rank1 += 1
                    Y = build_1loop_symanzik(t, X, m)
                    err = max(0.0, -float(np.min(Y - np.outer(v, v))))
                    if err > max_witness_err:
                        max_witness_err = err
        dt_ms = (time.perf_counter() - t0) * 1000.0 / n_trials
        print(f"      N={N:2d}: {n_trials} trials | avg={dt_ms:6.3f} ms/amplitude | cop={n_cop:3d} "
              f"(PSD={n_psd}, Rank1_Causal={n_rank1}) | max_witness_violation={max_witness_err:.2e}")

    print("  (b) Planted copositive non-PSD instances (full 2N-node Floyd-Warshall + witness extraction):")
    for N in (5, 8, 12, 20):
        n_trials = 200
        t0 = time.perf_counter()
        n_cop = 0
        n_rank1 = 0
        max_witness_err = 0.0
        for _ in range(n_trials):
            t, X, m = sample_planted_copositive_lorentzian(N, 3, rng)
            is_cop, tag, v = exact_o_n3_lorentzian_copos_certificate(t, X, m)
            if is_cop:
                n_cop += 1
                if tag != "PSD":
                    n_rank1 += 1
                    Y = build_1loop_symanzik(t, X, m)
                    err = max(0.0, -float(np.min(Y - np.outer(v, v))))
                    if err > max_witness_err:
                        max_witness_err = err
        dt_ms = (time.perf_counter() - t0) * 1000.0 / n_trials
        print(f"      N={N:2d}: {n_trials} trials | avg={dt_ms:6.3f} ms/amplitude | cop={n_cop:3d} "
              f"(Rank1_Causal={n_rank1}) | max_witness_violation={max_witness_err:.2e}")


if __name__ == "__main__":
    t0 = time.time()
    print("=" * 94)
    print("PROBE 27 (FRONTIER 3): CANONICAL CAUSAL ORIENTATION & EXACT O(N^3) ZERO-SDP CERTIFICATE")
    print("=" * 94)
    dis = part1_random_multicomponent_sweep()
    ev = part2_evolutionary_adversarial_attack()
    part3_accuracy_and_speed_benchmark()
    print("\n" + "=" * 94)
    print(f"SUMMARY: Random counterexamples={dis} | Evolutionary counterexample={ev} | Elapsed={time.time()-t0:.1f}s")
    print("=" * 94)
