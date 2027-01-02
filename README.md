# Lorentzian Copositive Symanzik Cones (`lorentzian-copositive-symanzik`)

**Machine-checked Lean 4 & Mathlib4 formalization of the positive-inertia $\le 2$ copositive matrix classification, support $\le k+1$ / 1-loop Triangle-Sufficiency, exact $O(N^3)$ combinatorial zero-SDP collapse of physical Lorentzian 1-loop $N$-point Feynman Symanzik cones, the cosmological-constant ($\mathrm{dS}$ / Minkowski / global $\mathrm{AdS}_3$ / single-patch $\mathrm{AdS}_4$) sign dichotomy, the universal all-loop ($L \ge 1$) Cauchy–Binet adjugate-SOS and parity-block vanishing theorems, Conformal Geometric Algebra $\mathrm{Cl}_{2,d+1}$ & 2PM Worldline QFT / HEFT gravity collapse, the Spacetime Algebra $\mathrm{Cl}_{1,3}$ Petrov Weyl curvature copositivity wall, and sharp Kleinian $\mathbb{R}^{2,2}$ separations.**

---

## Core Results (100% Class A — Zero `sorry`, Zero `native_decide`, Standard Axioms Only)

### 1. Real Positive-Inertia $\le 2$ Classification & Support $\le k+1$ Reduction (`mathlib4/`)
- **`copositive_inertia_two_classification_real`** ([UnifiedTheorem.lean](mathlib4/InertiaTwoMathlib/UnifiedTheorem.lean)):
  For **every** $N \in \mathbb{N}$ and **every** real symmetric copositive $N \times N$ matrix $Y \in \mathcal{C}_N$ with at most two strictly positive eigenvalues ($n_+(Y) \le 2$ via Mathlib's `Matrix.IsHermitian.eigenvalues`):
  $$Y \in \mathrm{PSD}_N^{(2)} \;\cup\; \big(\mathrm{PSD}_N^{(1)} + \mathcal{N}_N\big) \;\subseteq\; \mathrm{SPN}_N = \mathrm{PSD}_N + \mathcal{N}_N.$$
  This strictly extends Jargalsaikhan (2013, *ELA* 26, $n_+(Y) = 1$) to $n_+(Y) \le 2$ across all dimensions $N \ge 1$ and stands in sharp complexity contrast to Chen & Xia (Dec 2026, `arXiv:2612.16731`), who proved standard quadratic programming is already NP-hard at $n_- = 1$ and copositivity testing jumps from polynomial time ($n_- \le 1$) to co-NP-complete at $n_- = 2$.
- **`simplex_min_attained_on_support_le_k_succ`**, **`copositive_iff_principal_submatrices_le_posInertia_succ`**, & **`lorentzian_1loop_triangle_sufficiency_real`** ([SupportReduction.lean](mathlib4/InertiaTwoMathlib/SupportReduction.lean)):
  For **every** $N, k \in \mathbb{N}$ and any symmetric $M$ with $n_+(M) \le k$, the simplex minimum $\min_{a \in \Delta_{N-1}} a^T M a$ is attained on a support of size $\le k + 1$ (determinant-free rank–nullity proof), so $M \in \mathcal{C}_N \iff$ every principal submatrix of order $\le k + 1$ is copositive. For physical 1-loop Lorentzian Feynman integrals ($k = 2$), this yields **1-Loop Triangle-Sufficiency**: $Y \in \mathcal{C}_N \iff$ every bubble ($s = 2$) and triangle ($s = 3$) principal subdiagram is copositive.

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
  This collapses 1-loop $N$-point threshold-freeness—with an **explicit global Rank-1 SPN / PSD witness**—to a **strongly polynomial $O(N^3)$** Cholesky + $2|V_{\mathrm{act}}|$-node Floyd–Warshall algorithm in [`probe27_causal_floyd_warshall_test.py`](scripts/probe27_causal_floyd_warshall_test.py).

### 3. Cosmological-Constant Sign Dichotomy ($\mathrm{dS}_d$ vs. $\mathbb{R}^{1,d-1}$ vs. Global $\mathrm{AdS}_3$ & Single-Patch $\mathrm{AdS}_4$) (`mathlib4/`)
- **`desitter_symanzik_all_N_spn_real`** ([CosmologicalConstantDichotomy.lean](mathlib4/InertiaTwoMathlib/CosmologicalConstantDichotomy.lean)):
  On de Sitter space $\mathrm{dS}_d \subset \mathbb{R}^{1,d}$ ($\Lambda > 0$), every chordal massive Symanzik matrix (all $N, d, R$, arbitrary unequal masses $m_i$) satisfies $n_+(Y^{\mathrm{dS}}) \le 2$ and **zero Horn gap**.
- **`ads_equal_mass_subcurvature_all_N_spn_real`** ([CosmologicalConstantDichotomy.lean](mathlib4/InertiaTwoMathlib/CosmologicalConstantDichotomy.lean)):
  On Lorentzian Anti-de Sitter space $\mathrm{AdS}_{d+1} \subset \mathbb{R}^{2,d}$ ($\Lambda < 0$), for equal sub-curvature masses $m^2 \le R^2$ (including $m = 0$), $n_+(Y^{\mathrm{AdS}}) \le 2$ and the Horn gap remains **empty**.
- **`ads3_golden_ratio_exact_horn_H5`** & **`ads4_single_poincare_patch_exact_horn_gap`** ([CosmologicalConstantDichotomy.lean](mathlib4/InertiaTwoMathlib/CosmologicalConstantDichotomy.lean)):
  Above the curvature scale, (i) five golden-ratio points on global $\mathrm{AdS}_3 \subset \mathbb{R}^{2,2}$ ($m = \frac{\sqrt{5}}{2} R > R$) have zero barycenter $\sum_k X_k = 0$ (no single Poincaré patch) and realize $Y^{\mathrm{AdS}_3} = \frac{5}{4} R^2 H_5 \in \mathcal{C}_5 \setminus \mathrm{SPN}_5$; and (ii) five explicit rational points inside a **single causal Poincaré patch of $\mathrm{AdS}_4 \subset \mathbb{R}^{2,3}$** ($m = 10 R > R$, $X_{-1,k} - X_{1,k} = R/z_k > 0$) satisfy $Y^{\mathrm{AdS}_4} \ge \frac{53777711}{578000} R^2 H_5$ entrywise and $\langle X_H, Y^{\mathrm{AdS}_4}\rangle = -\frac{75528641}{289000} R^2 < 0$, formally proving $Y^{\mathrm{AdS}_4} \in \mathcal{C}_5 \setminus \mathrm{SPN}_5$!

### 4. Conformal Geometric Algebra $\mathrm{Cl}_{2,d+1}$, 2PM Worldline Gravity, Lorentzian Regge Calculus, & Complete 6-Class Petrov Weyl Wall (`mathlib4/`)
- **`cga_clifford_anticomm_eq_symanzik`**, **`cga_clifford_null_onshell_incidence`**, **`cga_spinGroup_preserves_symanzik_gram`**, **`cga_bivector_sq_eq_neg_det2`**, & **`clifford_sig_p2_gram_all_N_spn_and_triangle_real`** ([ConformalGeometricAlgebra.lean](mathlib4/InertiaTwoMathlib/ConformalGeometricAlgebra.lean)):
  Formalized natively in Mathlib4's `CliffordAlgebra` and `spinGroup` for $\mathrm{Cl}_{2,d+1}$: mass-shell spheres $X_i$ satisfy $\iota(X_i)\iota(X_j) + \iota(X_j)\iota(X_i) = 2 Y_{ij}$, on-shell null incidence $\iota(P(\ell))\iota(X_i) + \iota(X_i)\iota(P(\ell)) = m_i^2 - (\ell - x_i)^2$, exact $\mathrm{Spin}(2,d+1)$ dual-conformal invariance of the entire Symanzik Gram matrix, the Clifford 2-blade bubble Landau discriminant $(X_i \wedge X_j)^2 = Y_{ij}^2 - m_i^2 m_j^2$, and universal $\mathrm{SPN}_N$ + Triangle-Sufficiency for arbitrary $\mathrm{Cl}_{2,d+1}$ vector Gram matrices.
- **`cga_clifford_null_hyperplane_incidence`**, **`worldline_2pm_quadForm_eq_schwinger`**, & **`worldline_2pm_symanzik_all_N_spn_and_triangle_real`** ([WorldlineGravityCGA.lean](mathlib4/InertiaTwoMathlib/WorldlineGravityCGA.lean)):
  Unifies $n_Q$ quadratic graviton/matter propagators (CGA spheres, $X_i \cdot n_\infty = 1$) with $n_L$ linearized black-hole worldline / eikonal propagators (CGA flat hyperplanes, $H_a \cdot n_\infty = 0$) in 2PM Worldline QFT / HEFT, proving $n_+(Y_{\mathrm{PM}}) \le 2$, **zero Horn gap**, and **2PM Triangle-Sufficiency** for all $n_Q, n_L, d \in \mathbb{N}$.
- **`regge_cga_gram_eq_cayley_menger`**, **`regge_cayley_menger_det_eq_neg_edge_gram_det`**, & **`regge_simplex_cga_all_N_spn_and_triangle_real`** ([ReggeSimplexCGA.lean](mathlib4/InertiaTwoMathlib/ReggeSimplexCGA.lean)):
  Proves for **all** $k, N, d \in \mathbb{N}$ that adjoining $n_\infty$ to spacetime vertices $P(v_i)$ in $\mathrm{Cl}_{2,d+1}$ recovers the exact bordered Lorentzian Cayley–Menger matrix, with $\det(\mathrm{CM}(v_0, \dots, v_k)) = -\det(G_{\mathrm{edge}})$ (e.g., $\det(\mathrm{CM}) = (4!\,\mathrm{Vol}_{1,3}(\Delta))^2$ for a 4D Regge 4-simplex), $n_+ \le 2$, zero Horn gap, and Triangle-Sufficiency.
- **`weyl_duality_antisymmetry`**, **`weylMat6_pos_inertia_le_three`**, **`weyl_all_petrov_four_bivector_sufficiency_real`**, **`petrov_type_N_bivector_cone_all_N_spn_real`**, **`petrov_type_III_bivector_cone_all_N_spn_and_triangle_real`**, **`schwarzschild_petrov_type_D_exact_horn_H5`**, **`kerr_nut_petrov_type_D_exact_horn_H5`**, **`petrov_type_II_radiating_bh_exact_horn_H5`**, & **`petrov_type_I_general_exact_horn_H5`** ([PetrovWeylCopositivity.lean](mathlib4/InertiaTwoMathlib/PetrovWeylCopositivity.lean), [PetrovCompleteClassification.lean](mathlib4/InertiaTwoMathlib/PetrovCompleteClassification.lean)):
  Establishes the **Complete 6-Class Petrov Weyl Curvature Copositivity Dichotomy** in 4D Spacetime Algebra $\mathrm{Cl}_{1,3}$: Hodge-duality anti-symmetry forces $n_+(M_{\mathcal{W}}) \le 3$ universally, yielding **Universal 4-Bivector ($O(N^4)$) Sufficiency** across ALL 6 Petrov types; gravitational radiation fields (Types O, N, III: $n_+ \le 2$) collapse onto $\mathrm{SPN}_N$ with Triangle-Sufficiency on every $N$-bivector cone, whereas Type D (Schwarzschild & rotating Kerr / Taub-NUT for all $\Psi_2 = \alpha + i\beta \neq 0$), radiating Type II, and algebraically general Type I tidal fields ALL realize exact $H_5 \in \mathcal{C}_5 \setminus \mathrm{SPN}_5$ on 5 explicit bivectors.

### 5. Sharp Signature & Bipartiteness Obstructions (`lean4_core/`)
- **`kleinian_22_pentagon_in_horn_gap`** & **`bipartite_6x6_not_spn_sharp_inertia_separation`** ([CopositiveFeynmanLorentz.lean](lean4_core/LorentzianSymanzik/CopositiveFeynmanLorentz.lean)):
  Explicit integer Kleinian $\mathbb{Z}^{2,2}$ 1-loop pentagon ($N = 5$, $m = 15$, $n_+ = 3$, $\langle X_{\mathrm{Horn}}, 2 Y_{2,2} \rangle = -78 < 0$) and explicit $6 \times 6$ bipartite-negative matrix ($n_+ = 4$) strictly outside $\mathrm{SPN}_6$.

### 6. Universal All-Loop ($L \ge 1$) Cauchy–Binet Adjugate-SOS, Multi-Frame 2-Loop Euler Deletion, All-Loop Parity-Block Vanishing, & Kleinian Separations (`mathlib4/` & `lean4_core/`)
- **`all_loop_cauchy_binet_adjugate_sos`** & **`all_loop_single_wick_frame_level0_sos_real`** ([AllLoopCauchyBinet.lean](mathlib4/InertiaTwoMathlib/AllLoopCauchyBinet.lean)):
  Proved in Mathlib4 `v4.16.0` for **every loop order $L + 1 \ge 1$**, **every edge count $E \in \mathbb{N}$**, and **every connected graph (planar or nonplanar)** via `det_add_vecMulVec` and universal rectangular Cauchy–Binet (`det_mul_cauchy_binet`).
- **`euler_cubic_deletion_identity`**, **`two_loop_euler_deletion_multiframe_level0_sos_real`**, **`two_loop_theta_contraction_slice_inertia_two`**, & **`two_loop_theta_multiframe_level0_sos_real`** ([TwoLoopEulerDeletion.lean](mathlib4/InertiaTwoMathlib/TwoLoopEulerDeletion.lean)):
  Proves end-to-end (with no abstract inertia assumption!) that every 2-loop theta/figure-eight contraction-shifted Euler slice $D_k = \mathcal{F}_{G \setminus e_k}^{1,d} + m_k^2 \mathcal{U}_{G / e_k}$ retains $n_+(D_k) \le 2$ in $\mathbb{R}^{1,d}$, and whenever all slices $D_k$ are individually copositive (no single global Lorentz boost needed), $\mathcal{F}_G^{1,d}(\alpha)$ collapses onto Rank-$\le 2$ Level-0 Even-SOS$_6$.
- **`all_loop_parity_block_vanishing_real`** & **`all_loop_symanzik_vanishes_on_L_minus_1_coords`** ([AllLoopParityZero.lean](mathlib4/InertiaTwoMathlib/AllLoopParityZero.lean), generalizing [ThreeLoopParityZero.lean](mathlib4/InertiaTwoMathlib/ThreeLoopParityZero.lean)):
  Proves via Kronecker monomial encoding for **all loop orders $L \ge 1$** that every lower parity block ($|\pi| \le L - 3$, $h \ge 2$) vanishes identically and the top quadratic layer ($|\pi| = L - 1$, $h = 1$) reduces with zero loss of generality to $(E - L + 1)\times(E - L + 1)$ blocks.
- **`all_loop_banana_exact_threshold_and_level0_sos`** ([ThreeLoopCauchyBinetSOS.lean](lean4_core/LorentzianSymanzik/ThreeLoopCauchyBinetSOS.lean)) & **`kleinian_2loop_pentagon_bubble_all_massive_separation`** ([TwoLoopCubicSymanzik.lean](lean4_core/LorentzianSymanzik/TwoLoopCubicSymanzik.lean)):
  Exact all-loop unequal-mass Banana threshold & $\binom{E}{2}$-term Level-0 Even-SOS$_{2E}$ equivalence, and explicit all-massive Kleinian $\mathbb{Z}^{2,2}$ 2-loop separation ($\langle Y_{\mathrm{PB}}, T_6 \rangle = -71{,}812{,}800 < 0$).

---

## Methodological Credit: Sheldon Axler's Determinant-Free Perspective

The algebraic engine behind our proofs was directly shaped by **Sheldon Axler's determinant-free operator methodology** (*Linear Algebra Done Right*): rather than computing characteristic polynomials or bordered Cayley–Menger determinants (which explode combinatorially with $N$), we work directly with quadratic forms, explicit low-rank Gram decompositions, linear-map rank–nullity kernels (`pos_inertia_nonpos_on_high_dim_tangent`), a determinant-free $1 \times 1$ Schur complement inertia drop (`schur_complement_inertia_two_to_one`), and a 4×4 algebraic Lyapunov sign-invariance identity (`four_by_four_lyapunov_sign_invariance_real`).

---

## Repository Layout

| Path | Contents | Toolchain |
|---|---|---|
| [`mathlib4/`](mathlib4/) | Complete unified real $n_+ \le 2$ theorem, support $\le k+1$ / Triangle-Sufficiency, exact $O(N^3)$ causal certificate, $\mathrm{dS}$/$\mathrm{AdS}_3$/$\mathrm{AdS}_4$ dichotomy, all-$L$ Cauchy–Binet, end-to-end 2-loop theta Euler deletion, all-$L$ parity-block vanishing, $\mathrm{Cl}_{2,d+1}$ CGA, 2PM Worldline QFT/HEFT, Lorentzian Regge Cayley–Menger, & complete 6-class $\mathrm{Cl}_{1,3}$ Petrov Weyl dichotomy (**64 `#print axioms`-audited Class-A theorems across 20 modules**, 0 errors, 0 warnings, 0 `sorry`) | Lean 4 `v4.16.0` + Mathlib4 `v4.16.0` |
| [`lean4_core/`](lean4_core/) | Zero-dependency algebraic & multi-loop core (**25 `#print axioms`-audited Class-A theorems**, no Mathlib needed) | Lean 4 `v4.37.1` |
| [`scripts/`](scripts/) | 21 seeded Lean 4 mutation-refusal controls (15 `lean4_core` + 6 `mathlib4`) + numerical, curved-space ($\mathrm{dS}/\mathrm{AdS}$), exact $O(N^3)$ Floyd–Warshall, 2PM/Regge/STA gravity (`probe28`), $n_+ \le 3$ Parrilo Level-1 (`probe29`), cyclic-transfer & exact slice-rank (`probe30`, `probe32`), AdS phase diagram (`probe31`), & multi-loop SDP verification suites ($L = 1, 2, 3, 4$) | Python 3 + NumPy/SciPy |
| [`paper/main.tex`](paper/main.tex) | Self-contained arXiv-ready LaTeX preprint (`math.OC` / `math-ph` / `hep-th` / `gr-qc`) | LaTeX (`amsmath`, `amsthm`, `amssymb`) |
| [`AUDIT_LEDGER.md`](AUDIT_LEDGER.md) | Class A/B/C/D statement-content audit & Claims / Assumptions / Obstructions ledger | Markdown |
| [`LITERATURE_AUDIT.md`](LITERATURE_AUDIT.md) | Exhaustive OpenAlex citation-graph audit of Jargalsaikhan (2013) & Sturmfels–Telek (2025) | Markdown |
| [`MANIFEST.sha256`](MANIFEST.sha256) | SHA-256 integrity manifest of every source file | SHA-256 |

---

## Reproducing Every Check From Scratch

### 1. Zero-Dependency Lean 4 Core (~20 seconds, zero external packages)
```bash
cd lean4_core && lake build
```

### 2. Unified Mathlib4 Real Suite (fetches prebuilt Mathlib4 `.olean` cache)
```bash
cd mathlib4 && lake exe cache get && lake build
```

### 3. Seeded Lean 4 & Mathlib4 Mutation-Refusal Controls (21/21 must be rejected by Lean's kernel)
```bash
cd scripts && python3 verify_mutation_controls.py && python3 verify_mathlib4_mutation_controls.py
```

### 4. Curved-Space, Exact $O(N^3)$ Causal, GA Gravity, & Higher-Loop Numerical Verification
```bash
cd scripts && python3 verify_inertia_two_theorem.py && python3 probe23_ads_ds_cosmological_horn.py && python3 probe27_causal_floyd_warshall_test.py && python3 probe28_worldline_2pm_and_sta_gravity.py && python3 probe29_inertia_three_parrilo1_hunt.py && python3 probe32_double_escaping_sos_rank.py && python3 probe31_ads_phase_diagram.py
```

---

## Verification & Epistemic Hygiene

Inspired by the self-audit discipline of [`aarontrowbridge/QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity) (`docs/WHAT_IS_PROVED.md`) and the structured ledger methodology of Jonathan Oppenheim's [`lejono/quantum-gravity-test-suite`](https://github.com/lejono/quantum-gravity-test-suite), this repository publishes only **Class A** statements (non-trivial theorems verified directly on their textbook mathematical definitions, never vacuously satisfied or circularly assumed), backed by `#print axioms` audits across all 89 theorems and 21 seeded mutation-refusal tests confirming that weakening hypotheses or altering constants breaks Lean's kernel check. See [`AUDIT_LEDGER.md`](AUDIT_LEDGER.md) for the exact boundary between formally proved theorems and open conjectures.

## License

MIT License — see [`LICENSE`](LICENSE).
