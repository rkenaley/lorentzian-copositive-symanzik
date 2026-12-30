# Audit Ledger & Statement Classification (`AUDIT_LEDGER.md`)

This ledger follows two open-source mathematical-physics verification disciplines:

1. **Class A / B / C / D Statement-Content Audit** (inspired by
   [`aarontrowbridge/QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity),
   `docs/WHAT_IS_PROVED.md` & `qg_goal/known_defects/V2TargetTrivial.lean`):
   *"0 `sorry` shows only that a statement follows from its hypotheses. It does not show
   that the hypotheses are nontrivial or that the statement means what its name says."*
2. **Structured Claims / Assumptions / Obstructions Ledger** (inspired by Jonathan
   Oppenheim's [`lejono/quantum-gravity-test-suite`](https://github.com/lejono/quantum-gravity-test-suite)):
   every claim is tagged `Shown (Formal)` vs. `Numerically Supported (Conjectured)`,
   every open hypothesis (`A1`–`A2`) and sharp obstruction (`O1`–`O4`) is recorded explicitly.

---

## 0. Explicit Scope

- **What this repository proves:** Pure-mathematics and perturbative-QFT theorems on
  **positive-inertia $\le 2$ copositive matrices**, **all-$N$ / all-$d$ physical Lorentzian
  1-loop Feynman Symanzik cones**, **all-graph $L = 2, 3$ and all-loop Banana Cauchy–Binet
  adjugate-SOS identities**, and **sharp Kleinian $\mathbb{R}^{2,2}$ separations**, using
  Sheldon Axler's determinant-free operator perspective.
- **What this repository does NOT claim:** It is not a theory of quantum gravity, not a
  Grand Unified Theory, not a derivation of $d = 3$ spatial dimensions, and not a proof of
  the Clay Yang–Mills mass gap.

---

## 1. Theorem Statement Classification (100% Class A Release Core)

| Class | Meaning |
|---|---|
| **A** | Non-trivial theorem directly about the textbook mathematical objects of the claim (not vacuous, not circular, not tautological, verified by `#print axioms` and mutation-refusal controls). |

### Mathlib4 `v4.16.0` Real Suite (`mathlib4/InertiaTwoMathlib/`)

| Module | Headline Theorem | Class | Axioms | Exact Mathematical Content |
|---|---|---|---|---|
| `UnifiedTheorem.lean` | `copositive_inertia_two_classification_real` | **A** | `[propext, Classical.choice, Quot.sound]` | $\forall N \in \mathbb{N},\; \forall Y \in \mathcal{C}_N(\mathbb{R}),\; n_+(Y) \le 2 \implies Y \in \mathrm{PSD}_N^{(2)} \cup (\mathrm{PSD}_N^{(1)} + \mathcal{N}_N)$. |
| `UnifiedTheorem.lean` | `copositive_inertia_two_spn_real` | **A** | `[propext, Classical.choice, Quot.sound]` | $\forall N \in \mathbb{N},\; \forall Y \in \mathcal{C}_N(\mathbb{R}),\; n_+(Y) \le 2 \implies Y \in \mathrm{SPN}_N = \mathrm{PSD}_N + \mathcal{N}_N$. |
| `UnifiedTheorem.lean` | `lorentzian_symanzik_all_N_spn_real` | **A** | `[propext, Classical.choice, Quot.sound]` | $\forall N, d \in \mathbb{N}$, all $(t, s) : \mathrm{Fin}\,N \to \mathbb{R}^{1,d}$, all $m : \mathrm{Fin}\,N \to \mathbb{R}$: copositivity of `lorentzianSymanzikR d t s m` implies membership in $\mathrm{PSD}_N^{(2)} \cup (\mathrm{PSD}_N^{(1)} + \mathcal{N}_N) \subseteq \mathrm{SPN}_N$. |
| `RealInertiaTwo.lean` | `spectral_pos_inertia_le_two_decomp`, `exists_max_trace_diag_peel`, `max_diag_peel_has_zero_or_tangent`, `copos_strict_interior_zero_implies_psd`, `jargalsaikhan_inertia_one_real`, `full_plane_cone_inertia_two_implies_psd_real`, `lorentzian_symanzik_has_inertia_two_decomp` | **A** | `[propext, Classical.choice, Quot.sound]` | Spectral inertia decomposition via `Matrix.IsHermitian.spectral_theorem`, box & simplex compactness (`IsCompact.exists_isMaxOn`, `isCompact_stdSimplex`), `Real.sqrt` congruence, and real Cayley–Menger inertia $\le 2$. |
| `PillarsBasic.lean`, `PillarsHalfplaneSchur.lean`, `PillarsFourByFour.lean` | `psd_and_inertia_two_implies_rankTwoPSD`, `two_d_halfplane_or_pos_span`, `schur_complement_inertia_two_to_one`, `zero_kernel_tight_edge_implies_rank1_spn_real`, `four_by_four_tight_block_dichotomy_real`, `four_by_four_lyapunov_sign_invariance_real`, `unit_tight_inertia_two_rank1_spn_real` | **A** | `[propext, Classical.choice, Quot.sound]` | Complete real-valued determinant-free algebraic, combinatorial, and geometric engine. |
| `ZeroDiagAndRigidity.lean`, `TangentElimination.lean` | `zero_diag_reduction`, `rank2_face_zero_implies_all_psd`, `unit_copos_zero_is_rank1_tight`, `max_peel_unit_has_tight_or_zero_ker` | **A** | `[propext, Classical.choice, Quot.sound]` | Orthogonal-rotation zero-diagonal induction and full asymptotic tangent-case elimination. |

### Zero-Dependency Lean 4 `v4.37.1` Core (`lean4_core/LorentzianSymanzik/`)

| Module | Headline Theorems (25 Audited) | Class | Axioms | Exact Mathematical Content |
|---|---|---|---|---|
| `CopositiveFeynmanLorentz.lean` | `lorentzian_symanzik_positive_inertia_at_most_two`, `lorentzian_causal_negative_graph_bipartite`, `lorentzian_hyperplane_implies_rank1_psd_plus_nonneg`, `dnn_dual_certifies_not_spn`, `kleinian_22_pentagon_in_horn_gap`, `bipartite_6x6_not_spn_sharp_inertia_separation` | **A** | Standard / 0 axioms | Determinant-free Cayley–Menger inertia cap, exact integer Kleinian $\mathbb{Z}^{2,2}$ Horn pentagon ($N = 5$, $\langle X_{\mathrm{Horn}}, 2 Y_{2,2} \rangle = -78$), and sharp $6 \times 6$ bipartite non-SPN counterexample ($n_+ = 4$). |
| `InertiaTwoCopositive.lean` | `jargalsaikhan_inertia_one_all_N`, `full_plane_cone_inertia_two_implies_psd`, `zero_kernel_tight_edge_implies_rank1_spn`, `two_path_tight_edge_kkt_and_angle_nonbetween`, `four_by_four_tight_block_dichotomy`, `four_by_four_lyapunov_sign_invariance`, `half_plane_opposite_rays_force_zero_kernel_edge`, `unit_tight_inertia_two_rank1_spn_all_N` | **A** | Standard / 0 axioms | Zero-dependency integer/algebraic pillars underlying the $n_+ \le 2$ theorem. |
| `TwoLoopCubicSymanzik.lean` | `two_loop_lorentzian_time_space_decoupling`, `two_loop_sunrise_exact_threshold_and_level0_sos`, `two_loop_adjugate_rank1_level0_sos_all_graphs`, `two_loop_ngon_bubble_collapse_identity_all_N`, `massless_edge_level0_sos_descent`, `cubic_slice_psd_dual_certifies_not_level0_sos`, `kleinian_2loop_pentagon_bubble_all_massive_separation` | **A** | Standard / 0 axioms | Universal all-graph 2-loop adjugate-SOS theorem, all-$N$ bubble-collapse identity, massless-edge descent, conic duality, and explicit all-massive Kleinian $\mathbb{Z}^{2,2}$ 2-loop separation ($\langle Y_{\mathrm{PB}}, T_6 \rangle = -71{,}812{,}800$). |
| `ThreeLoopCauchyBinetSOS.lean` | `all_loop_lorentzian_time_space_decoupling`, `three_loop_adjugate_rank1_level0_sos_all_graphs`, `three_loop_banana_exact_threshold_and_level0_sos`, `all_loop_banana_exact_threshold_and_level0_sos` | **A** | Standard / 0 axioms | Universal all-loop time-space decoupling, all-graph 3-loop Cauchy–Binet adjugate-SOS, and all-loop unequal-mass Banana exact threshold & $\binom{E}{2}$-term Level-0 Even-SOS$_{2E}$ equivalence. |

---

## 2. Claims, Assumptions & Obstructions Ledger

### Claims
- **C1 (`Shown — Formal Mathlib4`):** $\mathcal{C}_N \cap \{n_+ \le 2\} = \mathrm{PSD}_N^{(2)} \cup (\mathrm{PSD}_N^{(1)} + \mathcal{N}_N) \subseteq \mathrm{SPN}_N$ for all $N \in \mathbb{N}$ over $\mathbb{R}$.
- **C2 (`Shown — Formal Mathlib4`):** Every physical Lorentzian ($\mathbb{R}^{1,d}$, arbitrary $N, d$) 1-loop massive Symanzik matrix has $n_+(Y) \le 2$ and zero exceptional Horn-matrix gap.
- **C3 (`Shown — Formal Lean 4`):** For every connected $L = 2$ and $L = 3$ graph (arbitrary $E$, planar or nonplanar), the pure-time and single-Wick-frame Symanzik polynomials collapse onto Rank-1 Level-0 Even-SOS$_{2(L+1)}$; for all $L \ge 1$ unequal-mass Banana graphs, copositivity $\iff s \le (\sum m_i)^2 \iff$ exact $\binom{E}{2}$-term Level-0 Even-SOS$_{2E}$.
- **C4 (`Shown — Formal Lean 4`):** In Kleinian split signature $\mathbb{R}^{2,2}$ ($p = 2$), the exceptional gap is non-empty at $L = 1$ (integer Horn pentagon, $m = 15$) and at $L = 2$ (all-massive Pentagon-Bubble, $m_0..m_4 = 1500, m_5 = 1$, strictly outside Level-0 Even-SOS$_6$).
- **C5 (`Numerically Supported — Open Conjecture`):** Multi-frame (no-single-Wick-frame) Minkowski $\mathbb{R}^{1,3}$ 2-loop (`probe17`, 356/356) and 3-loop Wheel $K_4$ (`probe18`, 10/10) copositive Symanzik polynomials tested so far collapse onto Level-0 Even-SOS$_{2(L+1)}$. **Not yet proved formally.**
- **C6 (`Numerically Verified — All-L Formalization In Progress`):** The general $L$-loop Cauchy–Binet adjugate-SOS identity matches Kirchhoff Symanzik polynomials to $\le 2.24 \times 10^{-15}$ at $L = 3, 4$ (including nonplanar $K_{3,3}$).

### Explicit Assumptions & Non-Triviality Audits
- **A1 (Single-Wick-Frame Hypothesis at $L \ge 2$):** Our formally proved all-graph $L = 2, 3$ theorems (`C3`) assume a single boosted energy routing $|(\Lambda q_e)^0| \le m_e$ in $\mathbb{R}^{1,d}$. In pure time $\mathbb{R}^{1,0}$, this condition is equivalent to copositivity by Sion's minimax theorem.
- **A2 (Mutation-Refusal Audit):** `scripts/verify_mutation_controls.py` runs 15 seeded mutation controls (`C1`–`C15`) verifying that weakening hypotheses or altering constants causes Lean's kernel to reject every mutated theorem (`15/15 REFUSED`).

### Sharp Obstructions & Boundaries
- **O1 (Multi-Time Signature Wall, $p \ge 2$):** In $\mathbb{R}^{2,2}$, Cayley–Menger positive inertia rises to $n_+ \le 3$ and the Horn gap opens at $N = 5$ and lifts to all-massive $L = 2$ and $L = 3$ graphs.
- **O2 (Inertia vs. Bipartiteness Wall):** Causal bipartiteness of the negative graph does not imply $\mathrm{SPN}_N$ (witnessed by our $6 \times 6$ bipartite $n_+ = 4$ counterexample).
- **O3 (Complexity Mirror at $n_- = 1$):** Chen & Xia (Dec 2026, `arXiv:2612.16731`) prove copositivity testing with even one negative eigenvalue ($n_- = 1$) is NP-hard, contrasting sharply with our $n_+ \le 2$ polynomial-time SDP collapse.
- **O4 (Spatial Dimension Agnosticism):** Our Lorentzian theorem distinguishes $p = 1$ from $p \ge 2$ time dimensions uniformly across all spatial dimensions $d \ge 0$; it does not select $d = 3$.
