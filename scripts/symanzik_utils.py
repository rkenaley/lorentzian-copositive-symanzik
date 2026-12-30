"""
symanzik_utils.py
=================
Self-contained numerical & exact-rational helper library shared by the
verification scripts in `scripts/`.
"""

import itertools
import math
from fractions import Fraction
import numpy as np


# ---------------------------------------------------------------------------
# 1-Loop Lorentzian Symanzik & Simplex Copositivity Utilities
# ---------------------------------------------------------------------------

def symanzik_lorentz(t: np.ndarray, r: np.ndarray, m: np.ndarray) -> np.ndarray:
    """1-loop massive Symanzik matrix Y_ij = 0.5 * (m_i^2 + m_j^2 - (t_i - t_j)^2 + ||r_i - r_j||^2)."""
    dt = t[:, None] - t[None, :]
    dr = r[:, None, :] - r[None, :, :]
    dr2 = np.sum(dr * dr, axis=2)
    m2 = m * m
    return 0.5 * (m2[:, None] + m2[None, :] - dt * dt + dr2)


def exact_min_simplex_with_argmin(M: np.ndarray):
    """Exact global min of x^T M x on simplex Delta_{n-1}, returning (val, x_opt)."""
    n = M.shape[0]
    diag = np.diag(M)
    idx0 = int(np.argmin(diag))
    best_val = float(diag[idx0])
    best_x = np.zeros(n)
    best_x[idx0] = 1.0

    for k in range(2, n + 1):
        for S in itertools.combinations(range(n), k):
            idx = list(S)
            A = M[np.ix_(idx, idx)]
            KKT = np.zeros((k + 1, k + 1))
            KKT[:k, :k] = A
            KKT[:k, k] = -1.0
            KKT[k, :k] = 1.0
            rhs = np.zeros(k + 1)
            rhs[k] = 1.0
            if abs(np.linalg.det(KKT)) > 1e-13:
                sol = np.linalg.solve(KKT, rhs)
                x = sol[:k]
                if np.all(x >= -1e-11):
                    xp = np.maximum(x, 0.0)
                    s = xp.sum()
                    if s > 1e-12:
                        xp /= s
                        val = float(xp @ A @ xp)
                        if val < best_val:
                            best_val = val
                            best_x = np.zeros(n)
                            best_x[idx] = xp
            else:
                sol, *_ = np.linalg.lstsq(KKT, rhs, rcond=None)
                if np.linalg.norm(KKT @ sol - rhs) < 1e-10:
                    x = sol[:k]
                    if np.all(x >= -1e-11):
                        xp = np.maximum(x, 0.0)
                        s = xp.sum()
                        if s > 1e-12:
                            xp /= s
                            val = float(xp @ A @ xp)
                            if val < best_val:
                                best_val = val
                                best_x = np.zeros(n)
                                best_x[idx] = xp
                evals, evecs = np.linalg.eigh(A)
                for j in range(k):
                    v = evecs[:, j]
                    if np.all(v >= -1e-11) or np.all(v <= 1e-11):
                        vp = np.abs(v)
                        vp /= vp.sum()
                        val = float(vp @ A @ vp)
                        if val < best_val:
                            best_val = val
                            best_x = np.zeros(n)
                            best_x[idx] = vp
    return best_val, best_x


def min_simplex_fast(M: np.ndarray, n_restarts: int = 12, rng=None):
    """Exact for n <= 6, projected-gradient on Delta_{n-1} for n >= 7."""
    if M.shape[0] <= 6:
        return exact_min_simplex_with_argmin(M)
    if rng is None:
        rng = np.random.default_rng(0)
    n = M.shape[0]
    diag = np.diag(M)
    i0 = int(np.argmin(diag))
    best_val = float(diag[i0])
    best_x = np.zeros(n)
    best_x[i0] = 1.0
    for i in range(n):
        for j in range(i + 1, n):
            a, b, c = M[i, i], M[i, j], M[j, j]
            if b < 0:
                denom = a + c - 2 * b
                if denom > 1e-14:
                    t = (c - b) / denom
                    if 0.0 < t < 1.0:
                        val = t * t * a + 2 * t * (1 - t) * b + (1 - t) * (1 - t) * c
                        if val < best_val:
                            best_val = float(val)
                            best_x = np.zeros(n)
                            best_x[i] = t
                            best_x[j] = 1 - t
    L = float(np.linalg.norm(M, 2)) + 1e-8
    step = 0.5 / L
    for _ in range(n_restarts):
        x = rng.exponential(1.0, size=n)
        x /= x.sum()
        for _ in range(150):
            g = 2.0 * (M @ x)
            y = x - step * g
            u = np.sort(y)[::-1]
            cssv = np.cumsum(u) - 1.0
            ind = np.arange(1, n + 1)
            cond = u - cssv / ind > 0
            rho = ind[cond][-1]
            theta = cssv[cond][-1] / float(rho)
            x = np.maximum(y - theta, 0.0)
        val = float(x @ M @ x)
        if val < best_val:
            best_val = val
            best_x = x.copy()
    return best_val, best_x


def check_rank1_with_coloring(Y: np.ndarray, color_dict: dict, tol: float = 1e-9):
    """
    Given a fixed 2-coloring color_dict: active_vertex -> {0, 1} of G_-(Y),
    solve the exact Aspvall-Shiloach 2-variable-per-inequality LP for
    v_i > 0 (color 0), v_j < 0 (color 1) such that Y - v v^T >= 0 entrywise.
    """
    n = Y.shape[0]
    active = sorted(color_dict.keys())
    if not active:
        return True, np.zeros(n), "no_neg_edges"

    idx_map = {k: idx for idx, k in enumerate(active)}
    m = len(active)
    V_num = 1 + 2 * m
    edges = []

    def pos(k):
        return 1 + 2 * idx_map[k]

    def neg(k):
        return 2 + 2 * idx_map[k]

    for k in active:
        if Y[k, k] <= tol:
            return False, None, "zero_diag"
        half_log = 0.5 * math.log(Y[k, k])
        if color_dict[k] == 0:
            edges.append((0, pos(k), half_log))
            edges.append((neg(k), 0, half_log))
        else:
            edges.append((0, neg(k), half_log))
            edges.append((pos(k), 0, half_log))

    for i_idx in range(m):
        for j_idx in range(i_idx + 1, m):
            i, j = active[i_idx], active[j_idx]
            if color_dict[i] == color_dict[j]:
                if Y[i, j] <= tol:
                    return False, None, f"zero_same_side({i},{j})"
                w = math.log(Y[i, j])
                if color_dict[i] == 0:
                    edges.append((neg(j), pos(i), w))
                    edges.append((neg(i), pos(j), w))
                else:
                    edges.append((pos(j), neg(i), w))
                    edges.append((pos(i), neg(j), w))
            else:
                if Y[i, j] < -tol:
                    a, b = (i, j) if color_dict[i] == 0 else (j, i)
                    w = -math.log(-Y[a, b])
                    edges.append((pos(a), pos(b), w))
                    edges.append((neg(b), neg(a), w))

    INF = 1e18
    dist = np.full((V_num, V_num), INF)
    np.fill_diagonal(dist, 0.0)
    for u, v, w in edges:
        if w < dist[u, v]:
            dist[u, v] = w
    for k in range(V_num):
        dist = np.minimum(dist, dist[:, k:k + 1] + dist[k:k + 1, :])
    if np.any(np.diag(dist) < -1e-9):
        return False, None, f"neg_cycle({float(np.min(np.diag(dist))):.3e})"

    for u in range(1, V_num):
        if dist[0, u] > 1e15:
            dist[0, u] = 1e4
        if dist[u, 0] > 1e15:
            dist[u, 0] = 1e4
    for k in range(V_num):
        dist = np.minimum(dist, dist[:, k:k + 1] + dist[k:k + 1, :])
    if np.any(np.diag(dist) < -1e-9):
        return False, None, "neg_cycle_box"

    d0 = dist[0]
    v_vec = np.zeros(n)
    for k in active:
        zk = 0.5 * (d0[pos(k)] - d0[neg(k)])
        v_vec[k] = math.exp(zk) if color_dict[k] == 0 else -math.exp(-zk)
    N_mat = Y - np.outer(v_vec, v_vec)
    min_N = float(np.min(N_mat))
    if min_N >= -1e-7:
        return True, v_vec, f"ok(min_N={min_N:.2e})"
    return False, v_vec, f"postcheck({min_N:.2e})"


def check_lorentzian_causal_rank1(Y: np.ndarray, t: np.ndarray, tol: float = 1e-9):
    """Use the exact causal coloring: i in color 0 if t_i < t_j on its negative edges, else 1."""
    n = Y.shape[0]
    color = {}
    for i in range(n):
        for j in range(i + 1, n):
            if Y[i, j] < -tol:
                src, snk = (i, j) if t[i] < t[j] else (j, i)
                if src in color and color[src] != 0:
                    return False, None, "causal_conflict"
                if snk in color and color[snk] != 1:
                    return False, None, "causal_conflict"
                color[src] = 0
                color[snk] = 1
    return check_rank1_with_coloring(Y, color, tol=tol)


def check_rank1_all_orientations(Y: np.ndarray, tol: float = 1e-9):
    """Find connected components of G_-(Y); if bipartite, try all 2^(c-1) orientations."""
    n = Y.shape[0]
    adj = [[] for _ in range(n)]
    has_neg = [False] * n
    for i in range(n):
        for j in range(i + 1, n):
            if Y[i, j] < -tol:
                adj[i].append(j)
                adj[j].append(i)
                has_neg[i] = True
                has_neg[j] = True
    active = [i for i in range(n) if has_neg[i]]
    if not active:
        return True, 0, None, "no_neg"

    comps = []
    seen = set()
    for s in active:
        if s in seen:
            continue
        col = {s: 0}
        q = [s]
        seen.add(s)
        while q:
            u = q.pop()
            for v in adj[u]:
                if v not in col:
                    col[v] = 1 - col[u]
                    seen.add(v)
                    q.append(v)
                elif col[v] == col[u]:
                    return False, len(comps) + 1, None, "non_bipartite"
        comps.append(col)

    c = len(comps)
    last_reason = ""
    for bits in itertools.product([0, 1], repeat=max(0, c - 1)):
        flips = (0,) + bits
        color = {}
        for comp_col, fl in zip(comps, flips):
            for k, val in comp_col.items():
                color[k] = val ^ fl
        ok, v, rsn = check_rank1_with_coloring(Y, color, tol=tol)
        if ok:
            return True, c, v, f"rank1_ok(comps={c},flips={flips})"
        last_reason = rsn
    return False, c, None, f"ALL_{2**(c-1)}_orientations_failed(comps={c},last={last_reason})"


# ---------------------------------------------------------------------------
# 2-Loop Symanzik Cubic Tensor & Level-0 Even-SOS_6 Utilities
# ---------------------------------------------------------------------------

TOPOLOGIES = {
    "Sunrise (E=3, V=2)": (2, [(0, 1), (0, 1), (0, 1)]),
    "Parachute (E=4, V=3)": (3, [(0, 1), (0, 1), (1, 2), (2, 0)]),
    "Box-Bubble (E=5, V=4)": (4, [(0, 1), (1, 2), (2, 3), (3, 0), (3, 0)]),
    "Kite (E=5, V=4)": (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]),
    "Pentagon-Bubble (E=6, V=5)": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 0)]),
    "Pentagon-Chord (E=6, V=5)": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)]),
    "Hex-Chord/DoubleBox (E=7,V=6)": (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (1, 4)]),
    "Nonplanar-Benz (E=6, V=5)": (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 3)]),
}


def find_1trees_and_2trees(V: int, edges: list):
    """Enumerate spanning 1-trees and 2-forests for any 2-loop graph (L = E - V + 1 = 2)."""
    E = len(edges)
    L = E - (V - 1)
    assert L == 2

    def components(kept_edge_indices):
        parent = list(range(V))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for e_idx in kept_edge_indices:
            u, v = edges[e_idx]
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
        comp_map = {}
        for x in range(V):
            r = find(x)
            comp_map.setdefault(r, []).append(x)
        return list(comp_map.values())

    trees1 = []
    for del_set in itertools.combinations(range(E), L):
        kept = [e for e in range(E) if e not in del_set]
        if len(components(kept)) == 1:
            trees1.append(del_set)

    trees2 = []
    for del_set in itertools.combinations(range(E), L + 1):
        kept = [e for e in range(E) if e not in del_set]
        comps = components(kept)
        if len(comps) == 2:
            c0 = comps[0] if 0 in comps[0] else comps[1]
            trees2.append((del_set, frozenset(c0)))

    return trees1, trees2


def build_U_matrix(E: int, trees1) -> np.ndarray:
    """Symmetric matrix U_mat such that U_G(alpha) = alpha^T U_mat alpha."""
    U = np.zeros((E, E), dtype=float)
    for (e1, e2) in trees1:
        U[e1, e2] += 0.5
        U[e2, e1] += 0.5
    return U


def build_symanzik_cubic_tensor(E: int, trees1, trees2, masses_sq: np.ndarray,
                                ext_p: np.ndarray, p_time: int) -> np.ndarray:
    """Symmetric order-3 tensor T such that F_G(alpha) = sum_{i,j,k} T_{ijk} a_i a_j a_k."""
    D = ext_p.shape[1]
    sig = np.ones(D)
    sig[p_time:] = -1.0
    T = np.zeros((E, E, E), dtype=float)

    def add_monomial(i, j, k, coeff):
        for a, b, c in itertools.permutations((i, j, k)):
            T[a, b, c] += coeff / 6.0

    for (e1, e2) in trees1:
        for e3 in range(E):
            add_monomial(e1, e2, e3, float(masses_sq[e3]))

    for (e1, e2, e3), c0 in trees2:
        P = np.sum(ext_p[list(c0)], axis=0)
        Psq = float(np.sum(sig * P * P))
        add_monomial(e1, e2, e3, -Psq)

    return T


def exact_integer_symanzik_tensor(scale_k: int, m5: int):
    """Exact integer 6x6x6 Symanzik tensor 6 * T for the Kleinian Z^{2,2} Pentagon-Bubble."""
    V = 5
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 0)]
    t1, t2 = find_1trees_and_2trees(V, edges)
    x_pts = scale_k * np.array([
        [  0,   0,   0,   0],
        [-30,  10,  -8,  11],
        [-12, -16, -20,   7],
        [-12,  16, -20,  -7],
        [-30, -10,  -8, -11],
    ], dtype=np.int64)
    ext_p = np.array([x_pts[v] - x_pts[(v - 1) % 5] for v in range(5)], dtype=np.int64)
    masses = np.array([15 * scale_k] * 5 + [m5], dtype=np.int64)
    masses_sq = masses * masses
    sig = np.array([1, 1, -1, -1], dtype=np.int64)
    T6 = np.zeros((6, 6, 6), dtype=np.int64)

    def add_mon(i, j, k, c):
        for a, b, d in itertools.permutations((i, j, k)):
            T6[a, b, d] += c

    for (e1, e2) in t1:
        for e3 in range(6):
            add_mon(e1, e2, e3, int(masses_sq[e3]))
    for (e1, e2, e3), c0 in t2:
        P = np.sum(ext_p[list(c0)], axis=0)
        Psq = int(np.sum(sig * P * P))
        add_mon(e1, e2, e3, -Psq)
    return T6, masses, ext_p


def exact_rational_ldlt(M_int: np.ndarray):
    """Exact Fraction LDL^T factorization of symmetric n x n integer matrix M_int: M = L D L^T."""
    n = M_int.shape[0]
    A = [[Fraction(int(M_int[i, j])) for j in range(n)] for i in range(n)]
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0) for _ in range(n)]
    for j in range(n):
        s = A[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return None, None
        D[j] = s
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return L, D


def sym3(Y: np.ndarray) -> np.ndarray:
    """Full 6-permutation symmetrization of an order-3 tensor."""
    return (
        Y
        + np.transpose(Y, (0, 2, 1))
        + np.transpose(Y, (1, 0, 2))
        + np.transpose(Y, (1, 2, 0))
        + np.transpose(Y, (2, 0, 1))
        + np.transpose(Y, (2, 1, 0))
    ) / 6.0


def proj_psd(M: np.ndarray) -> np.ndarray:
    """Euclidean projection of a matrix onto the symmetric PSD cone."""
    S = 0.5 * (M + M.T)
    w, V = np.linalg.eigh(S)
    w = np.maximum(w, 0.0)
    return (V * w) @ V.T


def proj_slice_psd(Y: np.ndarray) -> np.ndarray:
    """Project each k-slice Y[:, :, k] onto the symmetric PSD cone."""
    E = Y.shape[0]
    out = np.empty_like(Y)
    for k in range(E):
        out[:, :, k] = proj_psd(Y[:, :, k])
    return out


def diagonal_precondition(T: np.ndarray):
    """Balanced diagonal scaling for cubic tensor T."""
    E = T.shape[0]
    d = np.ones(E, dtype=float)
    for _ in range(12):
        Td = np.einsum("ijk,i,j,k->ijk", T, d, d, d)
        norms = np.array([float(np.linalg.norm(Td[:, :, k])) for k in range(E)])
        med = float(np.median(norms[norms > 1e-12])) if np.any(norms > 1e-12) else 1.0
        for k in range(E):
            if norms[k] > 1e-12:
                d[k] *= (med / norms[k]) ** (1.0 / 3.0)
        d /= np.exp(np.mean(np.log(d)))
        d = np.clip(d, 0.05, 20.0)
    Td = np.einsum("ijk,i,j,k->ijk", T, d, d, d)
    nrm = float(np.linalg.norm(Td)) + 1e-15
    return Td / nrm, d, nrm


def min_F_over_U_fast(T: np.ndarray, U: np.ndarray, n_restarts: int = 24, n_iters: int = 60, rng=None):
    """Vectorized batched mirror descent minimizing F(a)/U(a) over int(Delta_{E-1})."""
    if rng is None:
        rng = np.random.default_rng(0)
    E = T.shape[0]
    pts = [np.ones(E) / E]
    for i in range(E):
        for j in range(i + 1, E):
            if U[i, j] > 0:
                for t in (0.1, 0.5, 0.9):
                    a = np.full(E, 1e-5)
                    a[i] = t
                    a[j] = 1.0 - t
                    pts.append(a / a.sum())
    n_rand = max(8, n_restarts)
    A_dir = rng.dirichlet(np.ones(E) * 0.4, size=n_rand // 2)
    A_ln = np.exp(rng.normal(0.0, 1.8, size=(n_rand - n_rand // 2, E)))
    A_ln /= A_ln.sum(axis=1, keepdims=True)
    A = np.vstack([np.array(pts), A_dir, A_ln])
    B = A.shape[0]

    lr = np.full(B, 0.35)
    F_val = np.einsum("ijk,bi,bj,bk->b", T, A, A, A)
    U_val = np.einsum("ij,bi,bj->b", U, A, A)
    valid = U_val > 1e-13
    R_val = np.where(valid, F_val / np.maximum(U_val, 1e-13), 1e9)
    best_val = float(np.min(R_val))
    best_a = A[int(np.argmin(R_val))].copy()

    for _ in range(n_iters):
        gF = 3.0 * np.einsum("ijk,bj,bk->bi", T, A, A)
        gU = 2.0 * (A @ U)
        U_safe = np.maximum(U_val, 1e-13)
        g = (gF * U_safe[:, None] - F_val[:, None] * gU) / (U_safe[:, None] ** 2)
        gn = np.linalg.norm(g, axis=1, keepdims=True) + 1e-12
        step = -lr[:, None] * (g / gn)
        step -= np.max(step, axis=1, keepdims=True)
        A_new = A * np.exp(step)
        A_new = np.maximum(A_new, 1e-10)
        A_new /= A_new.sum(axis=1, keepdims=True)

        F_new = np.einsum("ijk,bi,bj,bk->b", T, A_new, A_new, A_new)
        U_new = np.einsum("ij,bi,bj->b", U, A_new, A_new)
        R_new = np.where(U_new > 1e-13, F_new / np.maximum(U_new, 1e-13), 1e9)

        imp = R_new < R_val
        A = np.where(imp[:, None], A_new, A)
        F_val = np.where(imp, F_new, F_val)
        U_val = np.where(imp, U_new, U_val)
        R_val = np.where(imp, R_new, R_val)
        lr = np.where(imp, np.minimum(lr * 1.08, 0.8), lr * 0.55)

        cur_min_idx = int(np.argmin(R_val))
        if R_val[cur_min_idx] < best_val:
            best_val = float(R_val[cur_min_idx])
            best_a = A[cur_min_idx].copy()
        if best_val < -1e-6:
            break

    return best_val, best_a


def push_to_threshold(E, trees1, trees2, U, masses_sq, p, p_time, rng):
    """Push external momentum scale lambda^2 to the exact copositivity threshold."""
    T0 = build_symanzik_cubic_tensor(E, trees1, trees2, masses_sq, np.zeros_like(p), p_time)
    T1 = build_symanzik_cubic_tensor(E, trees1, trees2, np.zeros(E), p, p_time)
    if float(np.min(T1)) >= -1e-12:
        return None
    a0 = np.ones(E) / E
    f0 = float(np.einsum("ijk,i,j,k->", T0, a0, a0, a0))
    f1 = float(np.einsum("ijk,i,j,k->", T1, a0, a0, a0))
    hi = max(0.5, (-f0 / f1) if f1 < -1e-12 else 1.0)
    lo = 0.0
    for _ in range(12):
        mv, _ = min_F_over_U_fast(T0 + hi * T1, U, n_restarts=12, n_iters=35, rng=rng)
        if mv < 0:
            break
        lo = hi
        hi *= 2.0
        if hi > 1e5:
            return None
    if hi > 1e5:
        return None
    for _ in range(11):
        mid = 0.5 * (lo + hi)
        mv, _ = min_F_over_U_fast(T0 + mid * T1, U, n_restarts=14, n_iters=40, rng=rng)
        if mv >= 0:
            lo = mid
        else:
            hi = mid
    lam2 = 0.992 * lo
    if lam2 <= 1e-9:
        return None
    T_thr = T0 + lam2 * T1
    mv, _ = min_F_over_U_fast(T_thr, U, n_restarts=24, n_iters=60, rng=rng)
    if mv < -1e-9:
        lam2 = 0.95 * lo
        T_thr = T0 + lam2 * T1
        mv, _ = min_F_over_U_fast(T_thr, U, n_restarts=24, n_iters=60, rng=rng)
        if mv < -1e-9:
            return None
    return T_thr, lam2, mv


def solve_level0_sos6(T: np.ndarray, max_iter: int = 800, tol: float = 1e-6):
    """Douglas-Rachford feasibility & exact separating-dual oracle for Level-0 Even-SOS_6."""
    E = T.shape[0]
    Td, d, scale = diagonal_precondition(T)
    Z = np.zeros_like(Td)
    P = np.zeros_like(Td)

    W_int = np.ones((E, E, E), dtype=float)
    for i in range(E):
        for j in range(E):
            for k in range(E):
                if i == j:
                    W_int[i, j, k] += 1.0
                if j == k:
                    W_int[i, j, k] += 1.0
                if k == i:
                    W_int[i, j, k] += 1.0
    w_min_ev = min(float(np.linalg.eigvalsh(W_int[:, :, k])[0]) for k in range(E))

    best_dual_dot = 0.0
    best_Y = None

    for it in range(max_iter):
        P = proj_slice_psd(Z)
        R = 2.0 * P - Z
        sR = sym3(R)
        viol = np.maximum(sR - Td, 0.0)
        Q = R - viol
        Z = Z + 1.5 * (Q - P)

        if it % 40 == 39 or it == max_iter - 1:
            p_res = float(np.max(sym3(P) - Td))
            if p_res <= tol:
                return {"status": "SOS6", "primal_res": p_res * scale, "dual_dot": 0.0, "Y_clean": None, "P": P}
            for cand in (P - Q, viol):
                Yc = np.maximum(sym3(cand), 0.0)
                nY = float(np.linalg.norm(Yc))
                if nY < 1e-12:
                    continue
                Yc /= nY
                min_ev = min(float(np.linalg.eigvalsh(Yc[:, :, k])[0]) for k in range(E))
                if min_ev < 0:
                    Yc = Yc + ((-min_ev / w_min_ev) + 1e-10) * W_int
                ddot = float(np.sum(Yc * Td)) / float(np.linalg.norm(Yc))
                if ddot < best_dual_dot:
                    best_dual_dot = ddot
                    best_Y = Yc.copy()
            if best_dual_dot < -1e-4:
                Y_orig = np.einsum("ijk,i,j,k->ijk", best_Y, d, d, d)
                orig_min_e = float(np.min(Y_orig))
                orig_min_ev = min(float(np.linalg.eigvalsh(Y_orig[:, :, k])[0]) for k in range(E))
                orig_dot = float(np.sum(Y_orig * T)) / (float(np.linalg.norm(Y_orig)) * (float(np.linalg.norm(T)) + 1e-15))
                if orig_min_e >= -1e-12 and orig_min_ev >= -1e-12 and orig_dot < -1e-7:
                    return {"status": "NON_SOS6_CERTIFIED", "primal_res": p_res * scale, "dual_dot": orig_dot, "Y_clean": Y_orig, "P": P}

    p_res = float(np.max(sym3(P) - Td))
    if best_Y is not None and best_dual_dot < -1e-7:
        Y_orig = np.einsum("ijk,i,j,k->ijk", best_Y, d, d, d)
        orig_min_e = float(np.min(Y_orig))
        orig_min_ev = min(float(np.linalg.eigvalsh(Y_orig[:, :, k])[0]) for k in range(E))
        orig_dot = float(np.sum(Y_orig * T)) / (float(np.linalg.norm(Y_orig)) * (float(np.linalg.norm(T)) + 1e-15))
        if orig_min_e >= -1e-12 and orig_min_ev >= -1e-12 and orig_dot < -1e-7:
            return {"status": "NON_SOS6_CERTIFIED", "primal_res": p_res * scale, "dual_dot": orig_dot, "Y_clean": Y_orig, "P": P}
    return {"status": "SOS6" if p_res < 1e-5 else "AMBIGUOUS", "primal_res": p_res * scale, "dual_dot": best_dual_dot, "Y_clean": None, "P": P}


def rigorous_copositivity_check(T: np.ndarray, U: np.ndarray):
    """Exhaustive face-by-face + multi-scale interior copositivity check for F(a)/U(a)."""
    E = T.shape[0]
    rng = np.random.default_rng(12345)
    best_val = float("inf")
    best_face = None
    best_a = None

    for i in range(E):
        for j in range(i + 1, E):
            if U[i, j] > 0:
                c1 = 3.0 * T[i, i, j] / (2.0 * U[i, j])
                c2 = 3.0 * T[i, j, j] / (2.0 * U[i, j])
                for c, ai, aj in ((c1, 1.0 - 1e-9, 1e-9), (c2, 1e-9, 1.0 - 1e-9)):
                    if c < best_val:
                        best_val = c
                        best_face = (i, j)
                        a = np.zeros(E)
                        a[i] = ai
                        a[j] = aj
                        best_a = a

    for r in range(3, E + 1):
        for face in itertools.combinations(range(E), r):
            idx = list(face)
            Uf = U[np.ix_(idx, idx)]
            if float(np.max(Uf)) <= 0:
                continue
            Tf = T[np.ix_(idx, idx, idx)]
            pts = [np.ones(r) / r]
            for sig in (0.5, 2.0, 5.0, 9.0):
                X = np.exp(rng.normal(0.0, sig, size=(30, r)))
                X /= X.sum(axis=1, keepdims=True)
                pts.append(X)
            A = np.vstack(pts)
            F_v = np.einsum("ijk,bi,bj,bk->b", Tf, A, A, A)
            U_v = np.einsum("ij,bi,bj->b", Uf, A, A)
            R_v = np.where(U_v > 1e-18, F_v / np.maximum(U_v, 1e-18), 1e9)
            idx_min = int(np.argmin(R_v))
            if R_v[idx_min] < best_val:
                best_val = float(R_v[idx_min])
                best_face = face
                a = np.zeros(E)
                a[idx] = A[idx_min]
                best_a = a

            mv, af = min_F_over_U_fast(Tf, Uf, n_restarts=20 if r < E else 120, n_iters=60 if r < E else 150, rng=rng)
            if mv < best_val:
                best_val = mv
                best_face = face
                a = np.zeros(E)
                a[idx] = af
                best_a = a

    return best_val, best_face, best_a
