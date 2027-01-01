# Lorentzian Copositive Symanzik Cones (`lorentzian-copositive-symanzik`)

**Machine-checked Lean 4 & Mathlib4 formalization of the positive-inertia $\le 2$ copositive matrix classification, exact $O(N^3)$ combinatorial zero-SDP collapse of physical Lorentzian 1-loop $N$-point Feynman Symanzik cones, the cosmological-constant ($\mathrm{dS}$ / Minkowski / $\mathrm{AdS}$) sign dichotomy, the universal all-loop ($L \ge 1$) Cauchy–Binet adjugate-SOS theorem, exact 3-loop parity-zero vanishing, and sharp Kleinian $\mathbb{R}^{2,2}$ / $\mathrm{AdS}_3$ separations.**

---

## Core Results (100% Class A — Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

### 1. Real Positive-Inertia $\le 2$ Copositive Matrix Classification (`mathlib4/`)
- **`copositive_inertia_two_classification_real`** ([UnifiedTheorem.lean](mathlib4/InertiaTwoMathlib/UnifiedTheorem.lean)):
  For **every** $N \in \mathbb{N}$ and **every** real symmetric copositive $N \times N$ matrix $Y \in \mathcal{C}_N$ with at most two strictly positive eigenvalues ($n_+(Y) \le 2$ via Mathlib's `Matrix.IsHermitian.eigenvalues`):
  $$Y \in \mathrm{PSD}_N^{(2)} \;\cup\; \big(\mathrm{PSD}_N^{(1)} + \mathcal{N}_N\big) \;\subseteq\; \mathrm{SPN}_N = \mathrm{PSD}_N + \mathcal{N}_N.$$
  This strictly extends Jargalsaikhan (2013, *ELA* 26, $n_+(Y) = 1$) to $n_+(Y) \le 2$ across all dimensions $N \ge 1$ and stands in sharp complexity contrast to Chen & Xia (Dec 2026, `arXiv:2612.16731`), who proved standard quadratic programming is already NP-hard at $n_- = 1$ and copositivity testing jumps from polynomial time ($n_- \le 1$) to co-NP-complete at $n_- = 2$.

### 2. Zero Horn-Matrix Gap & Exact $O(N^3)$ Combinatorial Threshold Certificate for 1-Loop Feynman Integrals (`mathlib4/` & `lean4_core/`)
- **`lorentzian_symanzik_all_N_spn_real`** ([UnifiedTheorem.lean](mathlib4/InertiaTwoMathlib/UnifiedTheorem.lean)):
  For **every** $N \in \mathbb{N}$, **every** spatial dimension $d \in \mathbb{N}$, all dual momenta $(t, s) : \mathrm{Fin}\,N \to \mathbb{R}^{1,d}$, and all real masses $m : \mathrm{Fin}\,N \to \mathbb{R}$, the 1-loop $N$-point Symanzik matrix
  $$Y_{ij} = \frac{1}{2}\Big(m_i^2 + m_j^2 - (t_i - t_j)^2 + \sum_{k=1}^d (s_{ik} - s_{jk})^2\Big)$$
  satisfies $n_+(Y) \le 2$ (equivalently, $Y_{ij} = \langle X_i, X_j \rangle_{\mathbb{R}^{2,d+1}}$ in conformal embedding space $\mathbb{R}^{2,d+1}$), and therefore:
  $$Y \in \mathcal{C}_N \;\implies\; Y \in \mathrm{PSD}_N^{(2)} \cup (\mathrm{PSD}_N^{(1)} + \mathcal{N}_N) \;\subseteq\; \mathrm{SPN}_N.$$
  This extends Sturmfels & Telek (2025, *Lett. Math. Phys.* 115, $N \le 4$) to **all $N$ and all $d$**.
- **`lorentzian_rank1_canonical_causal_resigning_real`**, **`fixed_sign_rank1_iff_two_copy_potential_real`**, & **`lorentzian_1loop_exact_combinatorial_certificate_real`** ([CausalAlgorithm.lean](mathlib4/InertiaTwoMathlib/CausalAlgorithm.lean)):
  Proves via Minkowski Reverse Cauchy–Schwarz (`reverse_cauchy_schwarz_minkowski`) that for **any** number $c \ge 1$ of disconnected negative components of $G_-(Y)$, every Rank-1 $\mathrm{SPN}_N$ witness re-signs to the **single canonical causal orientation** ($A_- \cap B_+ = \emptyset$, $\tilde{v}_i > 0$ on past sources, $\tilde{v}_j < 0$ on future sinks, $\tilde{v}_k = 0$ on isolated vertices), eliminating both SDP solvers and exponential $O(2^{c-1})$ component enumeration:
  $$Y \in \mathcal{C}_N \;\Longleftrightarrow\; Y \in \mathrm{PSD}_N \;\lor\; \Big(\text{Height-1 Causal DAG } (A_- \cap B_+ = \emptyset) \;\land\; \text{2-Copy Difference-Constraint Potential Exists}\Big).$$
  This collapses 1-loop $N$-point threshold-freeness—with an **explicit global Rank-1 SPN / PSD witness** (going beyond elementary $\binom{N}{3}$ $3\times 3$ submatrix decision checks)—to a **strongly polynomial $O(N^3)$** Cholesky + $2|V_{\mathrm{act}}|$-node Floyd–Warshall algorithm in [`probe27_causal_floyd_warshall_test.py`](scripts/probe27_causal_floyd_warshall_test.py).

### 3. Cosmological-Constant Sign Dichotomy ($\mathrm{dS}_d$ vs. $\mathbb{R}^{1,d-1}$ vs. $\mathrm{AdS}_d$) (`mathlib4/`)
- **`desitter_symanzik_all_N_spn_real`** ([CosmologicalConstantDichotomy.lean](mathlib4/InertiaTwoMathlib/CosmologicalConstantDichotomy.lean)):
  On de Sitter space $\mathrm{dS}_d \subset \mathbb{R}^{1,d}$ ($\Lambda > 0$), every chordal massive Symanzik matrix (all $N, d, R$, arbitrary unequal masses $m_i$) satisfies $n_+(Y^{\mathrm{dS}}) \le 2$ and **zero Horn gap**.
- **`ads_equal_mass_subcurvature_all_N_spn_real`** ([CosmologicalConstantDichotomy.lean](mathlib4/InertiaTwoMathlib/CosmologicalConstantDichotomy.lean)):
  On Lorentzian Anti-de Sitter space $\mathrm{AdS}_{d+1} \subset \mathbb{R}^{2,d}$ ($\Lambda < 0$), for equal sub-curvature masses $m^2 \le R^2$ (including $m = 0$), $n_+(Y^{\mathrm{AdS}}) \le 2$ and the Horn gap remains **empty**.
- **`ads3_golden_ratio_exact_horn_H5`** ([CosmologicalConstantDichotomy.lean](mathlib4/InertiaTwoMathlib/CosmologicalConstantDichotomy.lean)):
  Above the curvature scale ($m = \frac{\sqrt{5}}{2} R > R$ on global $\mathrm{AdS}_3 \subset \mathbb{R}^{2,2}$), five explicit points at golden-ratio radius ($\cosh^2 \rho = \varphi, \sinh^2 \rho = \varphi^{-1}$) have **zero embedding barycenter** $\sum_k X_k = 0$ (impossible to fit in any single causal Poincaré patch under any $\mathrm{SO}(2,2)$ isometry), realize $Y^{\mathrm{AdS}_3} = \frac{5}{4} R^2 H_5$ identically, and lie strictly in $\mathcal{C}_5 \setminus \mathrm{SPN}_5$ ($\langle X_H, Y^{\mathrm{AdS}_3} \rangle = -\frac{25}{4} R^2 < 0$). *(Scope notes: this governs curved-space chordal Symanzik geometry rather than geodesic $e^{-\Delta d(X,Y)}$ AdS Witten propagators; unequal sub-curvature masses $0 < m_i < R$ can reach $n_+ = 3$; and while the symmetric golden-ratio configuration needs global $\mathrm{AdS}_3$, an asymmetric hierarchical 5-point configuration in a single causal Poincaré patch of $\mathrm{AdS}_4$ at $m = 10 R$ does realize $\mathcal{C}_5 \setminus \mathrm{SPN}_5$ — see [`paper/main.tex`](paper/main.tex) and [`AUDIT_LEDGER.md`](AUDIT_LEDGER.md).)*

### 4. Sharp Signature & Inertia Obstructions (`lean4_core/`)
- **`kleinian_22_pentagon_in_horn_gap`** ([CopositiveFeynmanLorentz.lean](lean4_core/LorentzianSymanzik/CopositiveFeynmanLorentz.lean)):
  Explicit integer Kleinian $\mathbb{Z}^{2,2}$ 1-loop pentagon ($N = 5$, $m = 15$, $n_+ = 3$) that is strictly copositive (explicit Parrilo Level-1 SOS certificate) yet strictly outside $\mathrm{SPN}_5$ ($\langle X_{\mathrm{Horn}}, 2 Y_{2,2} \rangle = -78 < 0$). Proves the $p = 1$ vs. $p \ge 2$ time-dimension boundary is sharp.
- **`bipartite_6x6_not_spn_sharp_inertia_separation`** ([CopositiveFeynmanLorentz.lean](lean4_core/LorentzianSymanzik/CopositiveFeynmanLorentz.lean)):
  Explicit $6 \times 6$ bipartite-negative copositive matrix with $n_+ = 4$ strictly outside $\mathrm{SPN}_6$, proving causal bipartiteness alone does not force $\mathrm{SPN}_N$.

### 5. Universal All-Loop ($L \ge 1$) Cauchy–Binet Adjugate-SOS, Multi-Frame 2-Loop Euler Deletion, 3-Loop Parity-Zero Vanishing & Kleinian Separations (`mathlib4/` & `lean4_core/`)
- **`all_loop_cauchy_binet_adjugate_sos`** & **`all_loop_single_wick_frame_level0_sos_real`** ([AllLoopCauchyBinet.lean](mathlib4/InertiaTwoMathlib/AllLoopCauchyBinet.lean)):
  Proved in Mathlib4 `v4.16.0` for **every loop order $L + 1 \ge 1$**, **every edge count $E \in \mathbb{N}$**, and **every connected graph (planar or nonplanar)** via two standalone commutative-ring lemmas (`det_add_vecMulVec`, the general Matrix Determinant Lemma without invertibility, and `det_mul_cauchy_binet`, the universal rectangular Cauchy–Binet theorem):
  $$b(\alpha)^T \operatorname{adj}(A(\alpha))\, b(\alpha) = \sum_{\substack{g : \mathrm{Fin}\,L \to \mathrm{Fin}\,E \\ \mathrm{StrictMono}\,g}} \Big(\prod_{j} \alpha_{g(j)}\Big) \Big(\sum_{e=1}^E \alpha_e q_e \det[C_g, c_e]\Big)^2.$$
  Hence every connected $(L+1)$-loop graph in pure time $\mathbb{R}^{1,0}$ (and across the entire single-Wick-frame cone $|(\Lambda q_e)^0| \le m_e$ of $\mathbb{R}^{1,d}$) collapses onto Rank-1 Level-0 Even-SOS$_{2(L+2)}$.
- **`euler_cubic_deletion_identity`** & **`two_loop_euler_deletion_multiframe_level0_sos_real`** ([TwoLoopEulerDeletion.lean](mathlib4/InertiaTwoMathlib/TwoLoopEulerDeletion.lean)):
  Proves strictly **beyond** the single-Wick-frame cone that whenever every contraction-shifted Euler slice $D_k = \left.\partial_{\alpha_k}\mathcal{F}_G^{1,d}\right|_{\alpha_k=0} = \mathcal{F}_{G \setminus e_k}^{1,d} + m_k^2 \mathcal{U}_{G/e_k}$ of a 2-loop Symanzik cubic is individually copositive with $n_+(D_k) \le 2$ (which holds in particular whenever all 1-loop deletions $G \setminus e_k$ are copositive, with NO single global Lorentz frame required!), chaining `copositive_inertia_two_classification_real` slice-by-slice via Euler's exact identity proves $\mathcal{F}_G^{1,d}(\alpha)$ collapses onto Rank-$\le 2$ Level-0 Even-SOS$_6$.
- **`three_loop_parity_zero_vanishing_real`** & **`three_loop_symanzik_vanishes_on_two_coords`** ([ThreeLoopParityZero.lean](mathlib4/InertiaTwoMathlib/ThreeLoopParityZero.lean)):
  Proves that because every 3-loop Symanzik polynomial $\mathcal{F}_G(\alpha)$ vanishes on all vectors of support $\le 2$ (in ANY signature), in **any** full Level-0 Even-SOS$_8$ representation $(Q, P, N)$ the entire $|\pi| = 0$ even Gram block $Q \equiv 0$ AND rows/cols $a, b$ of every $|\pi| = 2$ pair block $P^{(a,b)}$ vanish identically—giving a zero-loss-of-generality reduction to $(E-2)\times(E-2)$ pair blocks. Using this calibrated exact oracle (`probe25_three_loop_minkowski_horn_hunt.py`), Kleinian $\mathbb{R}^{2,2}$ 3-loop Pentagon-DoubleBubble is strictly certified `NON_SOS8_CERTIFIED`, whereas **232/232** multi-frame physical Minkowski $\mathbb{R}^{1,3}$ 3-loop instances across 5 planar & nonplanar topologies (`Wheel K_4`, `Kite-DoubleBubble`, `Pentagon-DoubleBubble`, `Nonplanar K_4+subdiv`, `Nonplanar Crossed-Pent`, up to $t_{\text{best}} = 8.54$) yield **0** non-SOS$_8$ counterexamples (`worst_dd = 0.00`).
- **`two_loop_adjugate_rank1_level0_sos_all_graphs`** ([TwoLoopCubicSymanzik.lean](lean4_core/LorentzianSymanzik/TwoLoopCubicSymanzik.lean)) & **`three_loop_adjugate_rank1_level0_sos_all_graphs`** ([ThreeLoopCauchyBinetSOS.lean](lean4_core/LorentzianSymanzik/ThreeLoopCauchyBinetSOS.lean)):
  Zero-dependency explicit $L = 2$ and $L = 3$ specializations verifying the exact expanded cofactor formulas without Mathlib.
- **`all_loop_banana_exact_threshold_and_level0_sos`** ([ThreeLoopCauchyBinetSOS.lean](lean4_core/LorentzianSymanzik/ThreeLoopCauchyBinetSOS.lean)):
  For **every loop order $L = E - 1 \ge 1$** and arbitrary unequal integer masses $m_0, \dots, m_{E-1} > 0$, exact $\binom{E}{2}$-term Level-0 Even-SOS$_{2E}$ identity and exact threshold equivalence $\mathcal{F}_{\mathrm{ban}}(\alpha) \ge 0 \iff s \le (\sum m_i)^2$.
- **`kleinian_2loop_pentagon_bubble_all_massive_separation`** ([TwoLoopCubicSymanzik.lean](lean4_core/LorentzianSymanzik/TwoLoopCubicSymanzik.lean)):
  Explicit all-massive ($m_0 = \dots = m_4 = 1500$, $m_5 = 1$) Kleinian $\mathbb{Z}^{2,2}$ 2-loop Pentagon-Bubble polynomial strictly separated from Level-0 Even-SOS$_6$ via an exact integer PSD slice dual ($\langle Y_{\mathrm{PB}}, T_6 \rangle = -71{,}812{,}800 < 0$).

---

## Methodological Credit: Sheldon Axler's Determinant-Free Perspective

The algebraic engine behind our proofs was directly shaped by **Sheldon Axler's determinant-free operator methodology** (*Linear Algebra Done Right*): rather than computing characteristic polynomials or bordered Cayley–Menger determinants (which explode combinatorially with $N$), we work directly with quadratic forms, explicit low-rank Gram decompositions, a determinant-free 3-vector 2D kernel, a determinant-free $1 \times 1$ Schur complement inertia drop (`schur_complement_inertia_two_to_one`), and a 4×4 algebraic Lyapunov sign-invariance identity (`four_by_four_lyapunov_sign_invariance_real`).

---

## Repository Layout

| Path | Contents | Toolchain |
|---|---|---|
| [`mathlib4/`](mathlib4/) | Complete unified real $n_+ \le 2$ theorem + exact $O(N^3)$ causal threshold certificate + $\mathrm{dS}$/$\mathrm{AdS}$ cosmological-constant dichotomy + universal all-loop ($L \ge 1$) Cauchy–Binet adjugate-SOS + multi-frame 2-loop Euler deletion + 3-loop parity-zero vanishing over $\mathbb{R}$ (35 `#print axioms`-audited theorems, 0 errors, 0 warnings, 0 `sorry`) | Lean 4 `v4.16.0` + Mathlib4 `v4.16.0` |
| [`lean4_core/`](lean4_core/) | Zero-dependency algebraic & multi-loop core (25 `#print axioms`-audited theorems, no Mathlib needed) | Lean 4 `v4.37.1` |
| [`scripts/`](scripts/) | 15 seeded Lean 4 mutation-refusal controls + numerical, curved-space ($\mathrm{dS}/\mathrm{AdS}$), exact $O(N^3)$ Floyd–Warshall, & multi-loop SDP verification suites ($L = 1, 2, 3, 4$ incl. nonplanar $K_{3,3}$) | Python 3 + NumPy/SciPy |
| [`paper/main.tex`](paper/main.tex) | Self-contained arXiv-ready LaTeX preprint (`math.OC` / `math-ph` / `hep-th`) | LaTeX (`amsmath`, `amsthm`, `amssymb`) |
| [`AUDIT_LEDGER.md`](AUDIT_LEDGER.md) | Class A/B/C/D statement-content audit & Claims / Assumptions / Obstructions ledger | Markdown |
| [`LITERATURE_AUDIT.md`](LITERATURE_AUDIT.md) | Exhaustive OpenAlex citation-graph audit of Jargalsaikhan (2013) & Sturmfels–Telek (2025) | Markdown |
| [`MANIFEST.sha256`](MANIFEST.sha256) | SHA-256 integrity manifest of every source file | SHA-256 |

---

## Reproducing Every Check From Scratch

### 1. Zero-Dependency Lean 4 Core (~20 seconds, zero external packages)
```bash
cd lean4_core && lake build
```

### 2. Unified Mathlib4 Real Theorem (fetches prebuilt Mathlib4 `.olean` cache)
```bash
cd mathlib4 && lake exe cache get && lake build
```

### 3. Seeded Lean 4 Mutation-Refusal Controls (15/15 must be rejected by Lean's kernel)
```bash
cd scripts && python3 verify_mutation_controls.py
```

### 4. Curved-Space, Exact $O(N^3)$ Causal Certificate & Higher-Loop ($L = 2, 3, 4$) Numerical Verification
```bash
cd scripts && python3 verify_inertia_two_theorem.py && python3 probe23_ads_ds_cosmological_horn.py && python3 probe27_causal_floyd_warshall_test.py && python3 verify_two_loop_cubic.py && python3 probe18_three_loop_cauchy_binet.py
```

---

## Verification & Epistemic Hygiene

Inspired by the self-audit discipline of [`aarontrowbridge/QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity) (`docs/WHAT_IS_PROVED.md`) and the structured ledger methodology of Jonathan Oppenheim's [`lejono/quantum-gravity-test-suite`](https://github.com/lejono/quantum-gravity-test-suite), this repository publishes only **Class A** statements (non-trivial theorems verified directly on their textbook mathematical definitions, never vacuously satisfied or circularly assumed), backed by `#print axioms` audits and 15 seeded mutation-refusal tests confirming that weakening hypotheses or altering constants breaks Lean's kernel check. See [`AUDIT_LEDGER.md`](AUDIT_LEDGER.md) for the exact boundary between formally proved theorems and open conjectures.

## License

MIT License — see [`LICENSE`](LICENSE).
