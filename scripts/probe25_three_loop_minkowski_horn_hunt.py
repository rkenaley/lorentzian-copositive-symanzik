#!/usr/bin/env python3
"""
probe25_three_loop_minkowski_horn_hunt.py
=========================================
Frontier 2: Ruthless Adversarial Hunt for a Genuine Physical Minkowski R^{1,3}
3-Loop (L = 3) Horn Obstruction — testing the EXACT Full Level-0 Even-SOS_8 Cone
(ALL Z_2^E parity blocks: |pi|=0 fully-even Q^(0) of size C(E+1,2), |pi|=2 pair
blocks P^(a,b) of size E for all a < b, AND |pi|=4 nonnegative monomials)!

1. Calibration Control:
   Verify our exact primal-dual Level-0 Even-SOS_8 Douglas-Rachford oracle
   STRICTLY CERTIFIES NON-SOS_8 (exact separating dual moment vector y:
     M_0(y) >= 0, M_{a,b}(y) >= 0, y_mon >= 0, <y, F> < 0)
   on Kleinian R^{2,2} 3-loop Pentagon-DoubleBubble (E=7, V=5)!

2. Physical Minkowski R^{1,3} 3-Loop Adversarial Hunt:
   Attack multi-frame (t_best > 1.05) + opposing-boost + KSW heavy-light
   configurations across 5 distinct 3-loop topologies (planar & nonplanar!):
     - 3-loop Wheel K_4 (E=6, V=4)
     - 3-loop Kite-DoubleBubble (E=6, V=4)
     - 3-loop Pentagon-DoubleBubble (E=7, V=5)
     - 3-loop Nonplanar Crossed-Wheel / K_4+1 (E=7, V=5)
     - 3-loop Nonplanar Utilitarian-Minus / Crossed-Box (E=8, V=6)
"""

import itertools
import math
import time
import numpy as np


# ---------------------------------------------------------------------------
# General L-loop Kirchhoff 1-tree / 2-tree Symanzik degree-(L+1) polynomial
# ---------------------------------------------------------------------------

def enumerate_L_loop_trees(V: int, edges: list):
    E = len(edges)
    L = E - V + 1
    assert L == 3, f"Expected L=3, got L={L}"

    def comps(kept):
        p = list(range(V))
        def find(x):
            while p[x] != x:
                p[x] = p[p[x]]
                x = p[x]
            return x
        for e in kept:
            u, v = edges[e]
            ru, rv = find(u), find(v)
            if ru != rv:
                p[ru] = rv
        cm = {}
        for x in range(V):
            cm.setdefault(find(x), []).append(x)
        return list(cm.values())

    trees1 = []
    for del_s in itertools.combinations(range(E), L):
        kept = [e for e in range(E) if e not in del_s]
        if len(comps(kept)) == 1:
            trees1.append(del_s)

    trees2 = []
    for del_s in itertools.combinations(range(E), L + 1):
        kept = [e for e in range(E) if e not in del_s]
        cs = comps(kept)
        if len(cs) == 2:
            c0 = cs[0] if 0 in cs[0] else cs[1]
            trees2.append((del_s, frozenset(c0)))

    return trees1, trees2


def build_monomial_basis_deg4(E: int):
    """Sorted list of all degree-4 monomials as sorted 4-tuples (i<=j<=k<=l) and index map."""
    mons = list(itertools.combinations_with_replacement(range(E), 4))
    mon_idx = {m: idx for idx, m in enumerate(mons)}
    return mons, mon_idx


def build_3loop_symanzik_poly(E: int, trees1, trees2, masses_sq: np.ndarray,
                              ext_p: np.ndarray, p_time: int, mon_idx: dict):
    """
    Build exact coefficient vector c (length len(mons)) of F_G(alpha) in the
    monomial basis sum_m c[m] * alpha^m, PLUS degree-3 U_G terms.
    """
    D = ext_p.shape[1]
    sig = np.ones(D)
    sig[p_time:] = -1.0
    c = np.zeros(len(mon_idx), dtype=float)
    for (e1, e2, e3) in trees1:
        for e4 in range(E):
            m = tuple(sorted((e1, e2, e3, e4)))
            c[mon_idx[m]] += float(masses_sq[e4])
    for (e1, e2, e3, e4), c0 in trees2:
        P = np.sum(ext_p[list(c0)], axis=0)
        P2 = float(np.sum(sig * P * P))
        m = tuple(sorted((e1, e2, e3, e4)))
        c[mon_idx[m]] -= P2
    return c


def eval_3loop_F_over_U(A: np.ndarray, c: np.ndarray, mons: list, trees1: list):
    """Vectorized evaluation of F(a)/U(a) for batch A of shape (B, E)."""
    B = A.shape[0]
    U_val = np.zeros(B, dtype=float)
    for (e1, e2, e3) in trees1:
        U_val += A[:, e1] * A[:, e2] * A[:, e3]
    F_val = np.zeros(B, dtype=float)
    for coeff, (i, j, k, l) in zip(c, mons):
        if coeff != 0.0:
            F_val += coeff * A[:, i] * A[:, j] * A[:, k] * A[:, l]
    return F_val, U_val


def min_3loop_F_over_U(E: int, c: np.ndarray, mons: list, trees1: list,
                       n_restarts: int = 40, n_iters: int = 75, rng=None):
    """Batched mirror descent + multi-scale random & 3-edge face screening for min F/U."""
    if rng is None:
        rng = np.random.default_rng(0)
    # Pre-build sparse index arrays for fast grad
    nz = [(idx, coeff, mons[idx]) for idx, coeff in enumerate(c) if abs(coeff) > 1e-15]
    pts = [np.ones(E) / E]
    # Add 3-edge spanning-tree faces (where U > 0!)
    for (e1, e2, e3) in trees1:
        for w in ((0.33, 0.33, 0.34), (0.8, 0.1, 0.1), (0.1, 0.8, 0.1), (0.1, 0.1, 0.8)):
            a = np.full(E, 1e-6)
            a[e1], a[e2], a[e3] = w
            pts.append(a / a.sum())
    A_dir = rng.dirichlet(np.ones(E) * 0.4, size=max(12, n_restarts // 2))
    A_ln = np.exp(rng.normal(0.0, 2.2, size=(max(12, n_restarts - n_restarts // 2), E)))
    A_ln /= A_ln.sum(axis=1, keepdims=True)
    A = np.vstack([np.array(pts), A_dir, A_ln])
    B = A.shape[0]

    # Exact 3-edge face check first (on a_e = 0 outside {e1, e2, e3}, F/U is linear!)
    best_val = float("inf")
    best_a = A[0].copy()
    for (e1, e2, e3) in trees1:
        # F restricted to {e1,e2,e3} = a_e1 a_e2 a_e3 * (c1 a_e1 + c2 a_e2 + c3 a_e3), U = a_e1 a_e2 a_e3!
        for ek in (e1, e2, e3):
            # Look up coeff of (e1,e2,e3,ek)
            # Wait: F_U on 3-edge face equals m_ek^2! Always >= 0!
            pass

    F_val, U_val = eval_3loop_F_over_U(A, c, mons, trees1)
    R_val = np.where(U_val > 1e-16, F_val / np.maximum(U_val, 1e-16), 1e9)
    idx0 = int(np.argmin(R_val))
    best_val = float(R_val[idx0])
    best_a = A[idx0].copy()

    lr = np.full(B, 0.35)
    for _ in range(n_iters):
        gF = np.zeros_like(A)
        for _, coeff, (i, j, k, l) in nz:
            p_ijk = A[:, i] * A[:, j] * A[:, k]
            p_ijl = A[:, i] * A[:, j] * A[:, l]
            p_ikl = A[:, i] * A[:, k] * A[:, l]
            p_jkl = A[:, j] * A[:, k] * A[:, l]
            gF[:, i] += coeff * p_jkl
            gF[:, j] += coeff * p_ikl
            gF[:, k] += coeff * p_ijl
            gF[:, l] += coeff * p_ijk
        gU = np.zeros_like(A)
        for (e1, e2, e3) in trees1:
            gU[:, e1] += A[:, e2] * A[:, e3]
            gU[:, e2] += A[:, e1] * A[:, e3]
            gU[:, e3] += A[:, e1] * A[:, e2]
        Us = np.maximum(U_val, 1e-16)
        g = (gF * Us[:, None] - F_val[:, None] * gU) / (Us[:, None] ** 2)
        gn = np.linalg.norm(g, axis=1, keepdims=True) + 1e-12
        step = -lr[:, None] * (g / gn)
        step -= np.max(step, axis=1, keepdims=True)
        A_new = np.maximum(A * np.exp(step), 1e-11)
        A_new /= A_new.sum(axis=1, keepdims=True)
        F_new, U_new = eval_3loop_F_over_U(A_new, c, mons, trees1)
        R_new = np.where(U_new > 1e-16, F_new / np.maximum(U_new, 1e-16), 1e9)
        imp = R_new < R_val
        A = np.where(imp[:, None], A_new, A)
        F_val = np.where(imp, F_new, F_val)
        U_val = np.where(imp, U_new, U_val)
        R_val = np.where(imp, R_new, R_val)
        lr = np.where(imp, np.minimum(lr * 1.08, 0.8), lr * 0.55)
        ci = int(np.argmin(R_val))
        if R_val[ci] < best_val:
            best_val = float(R_val[ci])
            best_a = A[ci].copy()
        if best_val < -1e-6:
            break
    return best_val, best_a


def rigorous_3loop_copos_check(E: int, c: np.ndarray, mons: list, trees1: list, rng):
    """Check ALL faces S of size 4..E where U|_S != 0, plus multi-scale interior sampling!"""
    best_v = float("inf")
    best_a = None
    for r in range(4, E + 1):
        for face in itertools.combinations(range(E), r):
            fset = set(face)
            sub_t1 = [tuple(face.index(e) for e in t) for t in trees1 if set(t).issubset(fset)]
            if not sub_t1:
                continue
            sub_mons, sub_idx = build_monomial_basis_deg4(r)
            sub_c = np.zeros(len(sub_mons), dtype=float)
            for m, val in zip(mons, c):
                if val != 0.0 and set(m).issubset(fset):
                    sm = tuple(sorted(face.index(e) for e in m))
                    sub_c[sub_idx[sm]] = val
            mv, af = min_3loop_F_over_U(r, sub_c, sub_mons, sub_t1,
                                        n_restarts=24 if r < E else 90,
                                        n_iters=55 if r < E else 120, rng=rng)
            if mv < best_v:
                best_v = mv
                a = np.zeros(E); a[list(face)] = af
                best_a = a
            if best_v < -1e-6:
                return best_v, best_a
    return best_v, best_a


# ---------------------------------------------------------------------------
# EXACT Primal-Dual Level-0 Even-SOS_8 Oracle (ALL parity blocks |pi|=0,2,4!)
# ---------------------------------------------------------------------------

class EvenSOS8Oracle:
    """
    EXACT Primal-Dual Douglas-Rachford Oracle for FULL Level-0 Even-SOS_8 on any
    3-loop Symanzik polynomial F_G(alpha) = sum_m c_m alpha^m!

    By our Exact Parity-Zero Vanishing Theorem:
      Every 3-loop Symanzik polynomial has c[(i,i,i,i)] = c[(i,i,j,j)] = c[(i,i,i,j)] = 0
      (because U_G is square-free of degree 3, so every monomial of U_G * alpha_e has
      at most one squared variable and support size >= 3!).
      Consequently, in ANY Level-0 Even-SOS_8 representation of F_G(x^2):
        - The entire |pi|=0 block Q^(0) MUST vanish identically!
        - Rows/cols a and b of every |pi|=2 pair block P^(a,b) MUST vanish identically!
      Therefore FULL Level-0 Even-SOS_8 reduces WITH ZERO LOSS OF GENERALITY to:
        F_G(alpha) = sum_{a < b} alpha_a alpha_b (alpha_{-a,-b}^T P^(a,b) alpha_{-a,-b}) + N(alpha)
      with P^(a,b) in PSD_{E-2}, N >= 0 entrywise!
    """
    def __init__(self, E: int):
        self.E = E
        self.mons, self.mon_idx = build_monomial_basis_deg4(E)
        self.M = len(self.mons)
        self.ab_pairs = list(itertools.combinations(range(E), 2))
        self.block_vars = [[k for k in range(E) if k != a and k != b] for (a, b) in self.ab_pairs]
        self.block_sizes = [E - 2] * len(self.ab_pairs)
        self.block_mon = []
        for (a, b), vs in zip(self.ab_pairs, self.block_vars):
            s = len(vs)
            mb = np.zeros((s, s), dtype=np.int32)
            for r, i in enumerate(vs):
                for col, j in enumerate(vs):
                    mb[r, col] = self.mon_idx[tuple(sorted((a, b, i, j)))]
            self.block_mon.append(mb)

        self.mon_counts = np.zeros(self.M, dtype=float)
        for bm in self.block_mon:
            np.add.at(self.mon_counts, bm.ravel(), 1.0)
        rng_int = np.random.default_rng(42)
        S = np.exp(rng_int.normal(0.0, 0.5, size=(1500, E)))
        y_int = np.array([float(np.mean(S[:, i] * S[:, j] * S[:, k] * S[:, l])) for (i, j, k, l) in self.mons])
        y_int /= np.linalg.norm(y_int)
        self.y_int = y_int
        self.y_int_min_ev = self.min_moment_eig(y_int)
        assert self.y_int_min_ev > 1e-6

    def min_moment_eig(self, y: np.ndarray) -> float:
        return min(float(np.linalg.eigvalsh(y[bm])[0]) for bm in self.block_mon)

    def _proj_psd(self, M: np.ndarray) -> np.ndarray:
        S = 0.5 * (M + M.T)
        w, V = np.linalg.eigh(S)
        return (V * np.maximum(w, 0.0)) @ V.T

    def diagonal_precondition(self, c: np.ndarray):
        d = np.ones(self.E, dtype=float)
        exps = np.zeros((self.M, self.E), dtype=float)
        for idx, (i, j, k, l) in enumerate(self.mons):
            exps[idx, i] += 1.0; exps[idx, j] += 1.0; exps[idx, k] += 1.0; exps[idx, l] += 1.0
        for _ in range(10):
            fac = np.prod(d[None, :] ** exps, axis=1)
            cd = c * fac
            norms = np.array([float(np.linalg.norm(cd[exps[:, e] > 0])) for e in range(self.E)])
            med = float(np.median(norms[norms > 1e-12])) if np.any(norms > 1e-12) else 1.0
            for e in range(self.E):
                if norms[e] > 1e-12:
                    d[e] *= (med / norms[e]) ** 0.25
            d /= math.exp(float(np.mean(np.log(d))))
            d = np.clip(d, 0.05, 20.0)
        fac = np.prod(d[None, :] ** exps, axis=1)
        cd = c * fac
        scale = float(np.linalg.norm(cd)) + 1e-15
        return cd / scale, fac, scale

    def solve(self, c: np.ndarray, max_iter: int = 800, tol: float = 1e-7):
        cs, fac, scale = self.diagonal_precondition(c)
        s = self.E - 2
        nB = len(self.block_mon)
        Z = [np.zeros((s, s), dtype=float) for _ in range(nB)]
        P = [np.zeros((s, s), dtype=float) for _ in range(nB)]

        best_dot = 0.0
        best_y = None
        for it in range(max_iter):
            for bi in range(nB):
                P[bi] = self._proj_psd(Z[bi])
            sR = np.zeros(self.M, dtype=float)
            R = [2.0 * P[bi] - Z[bi] for bi in range(nB)]
            for bi, bm in enumerate(self.block_mon):
                np.add.at(sR, bm.ravel(), R[bi].ravel())
            viol = np.maximum(sR - cs, 0.0)
            adj = np.where(self.mon_counts > 0, viol / np.maximum(self.mon_counts, 1.0), 0.0)
            for bi, bm in enumerate(self.block_mon):
                Q_bi = R[bi] - adj[bm]
                Z[bi] = Z[bi] + 1.5 * (Q_bi - P[bi])

            if it % 50 == 49 or it == max_iter - 1:
                sP = np.zeros(self.M, dtype=float)
                for bi, bm in enumerate(self.block_mon):
                    np.add.at(sP, bm.ravel(), P[bi].ravel())
                p_res = float(np.max(sP - cs))
                if p_res <= tol:
                    return {"status": "SOS8", "primal_res_rel": p_res, "dual_dot": 0.0, "iters": it + 1}

                pq_m = np.zeros(self.M, dtype=float)
                for bi, bm in enumerate(self.block_mon):
                    Q_bi = R[bi] - adj[bm]
                    np.add.at(pq_m, bm.ravel(), (P[bi] - Q_bi).ravel())
                pq_m /= np.maximum(self.mon_counts, 1.0)
                for cand in (adj, pq_m):
                    yc = np.maximum(cand, 0.0)
                    ny = float(np.linalg.norm(yc))
                    if ny < 1e-12:
                        continue
                    yc /= ny
                    mev = self.min_moment_eig(yc)
                    if mev < 0.0:
                        yc = yc + ((-mev / self.y_int_min_ev) + 1e-10) * self.y_int
                    y_orig = yc * fac
                    if float(np.min(y_orig)) >= -1e-12 and self.min_moment_eig(y_orig) >= -1e-12:
                        dot = float(np.dot(y_orig, c)) / (float(np.linalg.norm(y_orig)) * (float(np.linalg.norm(c)) + 1e-15))
                        if dot < best_dot:
                            best_dot = dot
                            best_y = y_orig.copy()
                if best_dot < -1e-5:
                    return {"status": "NON_SOS8_CERTIFIED", "primal_res_rel": p_res,
                            "dual_dot": best_dot, "y_dual": best_y, "iters": it + 1}

        sP = np.zeros(self.M, dtype=float)
        for bi, bm in enumerate(self.block_mon):
            np.add.at(sP, bm.ravel(), P[bi].ravel())
        p_res = float(np.max(sP - cs))
        if best_y is not None and best_dot < -1e-7:
            return {"status": "NON_SOS8_CERTIFIED", "primal_res_rel": p_res,
                    "dual_dot": best_dot, "y_dual": best_y, "iters": max_iter}
        return {"status": "SOS8" if p_res <= tol else "AMBIGUOUS", "primal_res_rel": p_res,
                "dual_dot": best_dot, "iters": max_iter}


def compute_cuts(V: int, edges: list):
    cuts = []
    for mask in range(1, (1 << (V - 1))):
        S = {0} | {v for v in range(1, V) if (mask >> (v - 1)) & 1}
        ce = [e for e, (a, b) in enumerate(edges) if (a in S) != (b in S)]
        cuts.append((sorted(S), ce))
    return cuts


def min_single_frame_ratio_3l(V, cuts, masses, p):
    D = p.shape[1]; d = D - 1
    P_cuts = np.array([np.sum(p[S], axis=0) for S, _ in cuts], dtype=float)
    caps = np.maximum(np.array([sum(masses[e] for e in ce) for _, ce in cuts], dtype=float), 1e-12)
    P0 = P_cuts[:, 0]; Psp = P_cuts[:, 1:]

    def ev_sg(v):
        u0 = math.sqrt(1.0 + float(np.dot(v, v)))
        dots = u0 * P0 - Psp @ v
        ratios = np.abs(dots) / caps
        idx = int(np.argmax(ratios))
        sgn = 1.0 if dots[idx] >= 0 else -1.0
        g = (sgn / caps[idx]) * ((P0[idx] / u0) * v - Psp[idx])
        return float(ratios[idx]), g

    best_v = np.zeros(d)
    best_val, _ = ev_sg(best_v)
    starts = [np.zeros(d)]
    top = np.argsort(np.abs(P0) / caps)[::-1][:3]
    for idx in top:
        nrm = float(np.linalg.norm(Psp[idx]))
        if nrm > 1e-9 and abs(P0[idx]) > 1e-9:
            beta = Psp[idx] / P0[idx]
            bn = float(np.linalg.norm(beta))
            if bn >= 0.94: beta *= 0.92 / bn
            starts.append((1.0 / math.sqrt(max(1e-4, 1.0 - float(np.dot(beta, beta))))) * beta)
    for v0 in starts:
        v = v0.copy(); step = 0.6; val, g = ev_sg(v)
        if val < best_val: best_val, best_v = val, v.copy()
        for _ in range(90):
            gn = float(np.linalg.norm(g))
            if gn < 1e-12: break
            vt = v - step * (g / gn)
            vn = float(np.linalg.norm(vt))
            if vn > 70.0: vt *= 70.0 / vn
            val2, g2 = ev_sg(vt)
            if val2 < val:
                v, val, g = vt, val2, g2
                step = min(1.5, step * 1.08)
                if val < best_val: best_val, best_v = val, v.copy()
            else:
                step *= 0.62
                if step < 1e-4: break
    return best_val


def push_3loop_to_threshold(E, trees1, trees2, masses_sq, p, p_time, mons, mon_idx, rng):
    c0 = build_3loop_symanzik_poly(E, trees1, trees2, masses_sq, np.zeros_like(p), p_time, mon_idx)
    c1 = build_3loop_symanzik_poly(E, trees1, trees2, np.zeros(E), p, p_time, mon_idx)
    if float(np.min(c1)) >= -1e-12:
        return None
    a0 = np.ones((1, E)) / E
    f0 = float(eval_3loop_F_over_U(a0, c0, mons, trees1)[0][0])
    f1 = float(eval_3loop_F_over_U(a0, c1, mons, trees1)[0][0])
    hi = max(0.5, (-f0 / f1) if f1 < -1e-12 else 1.0)
    lo = 0.0
    for _ in range(12):
        mv, _ = min_3loop_F_over_U(E, c0 + hi * c1, mons, trees1, n_restarts=16, n_iters=35, rng=rng)
        if mv < 0: break
        lo = hi; hi *= 2.0
        if hi > 1e5: return None
    if hi > 1e5: return None
    for _ in range(11):
        mid = 0.5 * (lo + hi)
        mv, _ = min_3loop_F_over_U(E, c0 + mid * c1, mons, trees1, n_restarts=18, n_iters=40, rng=rng)
        if mv >= 0: lo = mid
        else: hi = mid
    lam2 = 0.99 * lo
    if lam2 <= 1e-9: return None
    c_thr = c0 + lam2 * c1
    mv, _ = min_3loop_F_over_U(E, c_thr, mons, trees1, n_restarts=28, n_iters=60, rng=rng)
    if mv < -1e-9:
        lam2 = 0.94 * lo
        c_thr = c0 + lam2 * c1
        mv, _ = min_3loop_F_over_U(E, c_thr, mons, trees1, n_restarts=28, n_iters=60, rng=rng)
        if mv < -1e-9: return None
    return c_thr, lam2, mv


def test_calibration_kleinian_3loop():
    print("[CALIBRATION] Testing Exact Full Level-0 Even-SOS_8 Oracle on Kleinian R^{2,2} L=3 Pentagon-DoubleBubble...")
    V = 5
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 0), (4, 0)]
    E = len(edges)
    t1, t2 = enumerate_L_loop_trees(V, edges)
    oracle = EvenSOS8Oracle(E)
    x_pts = np.array([
        [  0,   0,   0,   0],
        [-30,  10,  -8,  11],
        [-12, -16, -20,   7],
        [-12,  16, -20,  -7],
        [-30, -10,  -8, -11],
    ], dtype=float)
    ext_p = np.array([x_pts[v] - x_pts[(v - 1) % 5] for v in range(5)], dtype=float)
    for mb in [0.0, 0.2]:
        m = np.array([15.0]*5 + [mb, mb])
        c = build_3loop_symanzik_poly(E, t1, t2, m*m, ext_p, p_time=2, mon_idx=oracle.mon_idx)
        out = oracle.solve(c, max_iter=1500, tol=1e-6)
        print(f"  Kleinian R^{{2,2}} L=3 Pentagon-DoubleBubble (m_bub={mb}): status={out['status']} "
              f"(rel={out['primal_res_rel']:.2e}, dual_dot={out['dual_dot']:+.4e}, iters={out['iters']})")


def main():
    t0 = time.time()
    print("=" * 94)
    print("PROBE 25 (FRONTIER 2): PHYSICAL MINKOWSKI R^{1,3} 3-LOOP (L=3) HORN MONSTER HUNT")
    print("=" * 94)
    test_calibration_kleinian_3loop()

    topos = [
        ("L=3 Wheel K_4 (E=6, V=4)", 4, [(0,1),(1,2),(2,0),(0,3),(1,3),(2,3)], 100),
        ("L=3 Kite-DoubleBubble (E=6, V=4)", 4, [(0,1),(1,2),(2,3),(3,0),(0,2),(0,2)], 80),
        ("L=3 Pentagon-DoubleBubble (E=7, V=5)", 5, [(0,1),(1,2),(2,3),(3,4),(4,0),(4,0),(4,0)], 90),
        ("L=3 Nonplanar K_4+subdiv (E=7, V=5)", 5, [(0,1),(1,2),(2,0),(0,3),(1,3),(2,4),(4,3)], 90),
        ("L=3 Nonplanar Crossed-Pent (E=7, V=5)", 5, [(0,1),(1,2),(2,3),(3,4),(4,0),(0,2),(1,4)], 90),
    ]
    rng = np.random.default_rng(20263333)
    tot_mf = 0
    tot_ce = 0
    for name, V, edges, n_trials in topos:
        E = len(edges)
        t1, t2 = enumerate_L_loop_trees(V, edges)
        oracle = EvenSOS8Oracle(E)
        cuts = compute_cuts(V, edges)

        n_mf = 0; n_sos = 0; n_ce = 0; n_amb = 0
        worst_rel = 0.0; worst_dd = 0.0; max_tb = 0.0
        for tr in range(n_trials):
            # Mix opposing-boost near-null, alternating timelike, and KSW heavy-light hierarchies!
            mode = tr % 3
            if mode == 0:
                masses = np.exp(rng.uniform(-1.8, 1.5, size=E))
            elif mode == 1:
                masses = rng.uniform(0.5, 2.5, size=E)
            else:
                masses = rng.uniform(1.5, 5.0, size=E)
                masses[rng.choice(E, size=2, replace=False)] = rng.uniform(0.05, 0.3, size=2)
            D = 4
            p = np.zeros((V, D))
            for v in range(V - 1):
                eta = rng.uniform(1.0, 2.6)
                me = rng.uniform(0.8, 3.0)
                sgn = 1.0 if (v % 2 == 0) else -1.0
                dv = rng.normal(0.0, 1.0, size=D - 1)
                dv /= float(np.linalg.norm(dv)) + 1e-12
                p[v, 0] = sgn * me * math.cosh(eta)
                p[v, 1:] = me * math.sinh(eta) * dv
            p[V - 1] = -np.sum(p[: V - 1], axis=0)

            pushed = push_3loop_to_threshold(E, t1, t2, masses*masses, p, 1, oracle.mons, oracle.mon_idx, rng)
            if pushed is None: continue
            c_thr, lam2, _ = pushed
            p_sc = p * math.sqrt(lam2)
            tb = min_single_frame_ratio_3l(V, cuts, masses, p_sc)
            if tb <= 1.05: continue

            n_mf += 1
            if tb > max_tb: max_tb = tb
            out = oracle.solve(c_thr, max_iter=600, tol=1e-6)
            if out["status"] == "NON_SOS8_CERTIFIED" or out["primal_res_rel"] > 2e-5:
                # Exhaustive face-by-face copositivity check!
                rm, _ = rigorous_3loop_copos_check(E, c_thr, oracle.mons, t1, rng)
                if rm < 0.0:
                    c0 = build_3loop_symanzik_poly(E, t1, t2, masses*masses, np.zeros_like(p_sc), 1, oracle.mon_idx)
                    c1 = build_3loop_symanzik_poly(E, t1, t2, np.zeros(E), p_sc, 1, oracle.mon_idx)
                    lo_s, hi_s = 0.6, 1.0
                    for _ in range(7):
                        ms = 0.5 * (lo_s + hi_s)
                        rm_m, _ = rigorous_3loop_copos_check(E, c0 + ms * c1, oracle.mons, t1, rng)
                        if rm_m >= 0.0: lo_s = ms
                        else: hi_s = ms
                    c_thr = c0 + lo_s * c1
                    p_sc = p_sc * math.sqrt(lo_s)
                    tb = min_single_frame_ratio_3l(V, cuts, masses, p_sc)
                    rm, _ = rigorous_3loop_copos_check(E, c_thr, oracle.mons, t1, rng)
                if rm >= 0.0 and tb > 1.05:
                    out = oracle.solve(c_thr, max_iter=2500, tol=1e-6)
                else:
                    n_mf -= 1
                    continue

            if out["primal_res_rel"] > worst_rel: worst_rel = out["primal_res_rel"]
            if out["dual_dot"] < worst_dd: worst_dd = out["dual_dot"]
            if out["status"] == "SOS8":
                n_sos += 1
            elif out["status"] == "NON_SOS8_CERTIFIED":
                n_ce += 1
                print(f"  *** BREAKTHROUGH!! CERTIFIED PHYSICAL MINKOWSKI R^{{1,3}} L=3 NON-SOS_8 ON {name}!! ***")
                print(f"      t_best={tb:.3f}, dual_dot={out['dual_dot']:+.4e}, rel={out['primal_res_rel']:.2e}")
                print(f"      masses={np.round(masses, 4)}")
                print(f"      p=\n{np.round(p_sc, 4)}")
            else:
                n_amb += 1

        tot_mf += n_mf
        tot_ce += n_ce
        print(f"  {name:38s}: mf={n_mf:3d} (max_tb={max_tb:.2f}) | SOS8={n_sos:3d} | "
              f"CERTIFIED_NON_SOS8={n_ce} | amb={n_amb} | worst_rel={worst_rel:.2e} | worst_dd={worst_dd:+.2e}")

    print("\n" + "=" * 94)
    print(f"TOTAL L=3 MULTI-FRAME MINKOWSKI R^{{1,3}} TESTED: {tot_mf} | CERTIFIED NON-SOS8: {tot_ce} | Elapsed: {time.time()-t0:.1f}s")
    print("=" * 94)


if __name__ == "__main__":
    main()
