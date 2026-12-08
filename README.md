# Definability Obstructions in $(\mathcal{D}, \le_T)$: Levels 2–5 Lower Bounds, Confinement & Bridge Barriers

Companion Lean 4.36 formalization and manuscript to `turing-degrees-delta6` and `turing-degrees-delta4`. This standalone, zero-dependency repository isolates **every Level 2–5 definability lower bound, witness-confinement theorem, and bridge-flattening obstruction** in the pure partial-order language $\mathcal{L} = \{\le\}$ of the Turing degrees $(\mathcal{D}, \le_T)$, with **zero dependency** on `Delta6Formula`, `Semantics`, `ForcingBridge`, or `ACA0Decode`.

## Verified Metrics (`Lean 4.36.0`, Pure Core)

- **6 modules + root (`7,077` LOC):** `SyntaxBase.lean` (999), `LermanShoreKP.lean` (579), `Level2And3.lean` (2,319), `Level2Confinement.lean` (1,771), `Sigma1Obstruction.lean` (765), `NonVacuity.lean` (638), `TuringObstructions.lean` (6).
- **`lake build`:** `16/16` jobs, `0` errors, `0` warnings, `0` `sorry`, no custom `axiom` declarations.
- **`lake env lean scripts/audit_axioms.lean`:** **`60/60` audited headline theorems** depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Non-Vacuity:** Explicit kernel-checked `Nonempty` consistency models for every abstract parameterized obstruction interface (`CofiniteColumns` for countable-admissible `IndependentColumnFamily`, `PowModFin` for fixed `0`-USL `LSExt`, and `SqModel` $2 \times 2$ witnesses for `ZeroRoundIdealCoding` with $d \ne 0$ and `RouteBModel`).

## Core Results & Honest Scope Boundaries

1. **Level 2 — $\Sigma_2$ Impossibility (`LermanShoreKP.lean`, `Level2And3.lean`):**
   - Mechanization of **Lerman–Shore (1988, *Trans. AMS* 310)** from the logic-free order-theoretic interface `LermanKPPoset`: no nonzero degree $\mathbf{d} > \mathbf{0}$ is `InSigma 2`-definable (`no_nonzero_inSigma2_definable_of_lerman_kp`), and neither the Turing jump $w = x'$ nor any iterated jump $w = x^{(n)}$ ($n \ge 1$) is $\Sigma_2$-definable (`jump_relation_not_sigma2`).
   - **Proposition S (`sigma_n_singleton_imp_pi_n`, `sigma_n_func_imp_pi_n`):** For any singleton $\{d\}$ or total function graph $w = F(x)$ and any $n \ge 1$, $\Sigma_n \implies \Pi_n$ (hence $\Delta_n$) automatically.
2. **Level 2 — $\Pi_2$ Lower Bounds & Confinement (`Level2And3.lean`, `Level2Confinement.lean`):**
   - **Full Theorem A (`AmalgamUSL`, `universal_finite_cone_degree_inPi2`):** For **every nontrivial** finite USL lower-cone type $L$ ($|L| \ge 2$, $\mathrm{top}(L) \neq \mathbf{0}$), the amalgam $W_L = \bigoplus_L V_i$ yields infinitely many universal degrees with lower cone $\simeq L$ that are not `InPi 2`-definable. *(Compare Mira-Cult 2026-12-07 `two-block-lower-bound.md`, an independent unrefereed paper-level proof placing two $\Pi_2/\Sigma_2$-indistinguishable minimal degrees below $\mathbf{0}'$ via Lerman Ch. XII Thm 5.1; our Lean-mechanized Theorem A covers arbitrary nontrivial finite USLs $L$ unconditionally modulo `LermanKPPoset` + Lachlan–Lebeuf.)*
   - **Shore's Countable $\Pi_2$ Class $C_\omega$ (`cOmega_inPi2`, `eval_cOmega_iff`, `countable_pi2_class_with_nonzero`):** Unlike $\Sigma_2$ classes (size $2^{\aleph_0}$ in $\mathcal{D}\setminus\{\mathbf{0}\}$), $\Pi_2$ classes containing $\mathbf{0}'$ can be **countable**: $C_\omega = \{x \mid \forall z\,(z \vee x\text{ is not a minimal cover of }z)\}$ is literally `InPi 2` in pure $\{\le\}$.
   - **Theorem W (`pi2_witness_confinement`):** Any witness $e \neq \mathbf{0}'$ to $\mathrm{Th}_{\Pi_2}(\mathcal{D}, \mathbf{0}') \subseteq \mathrm{Th}_{\Pi_2}(\mathcal{D}, e)$ must lie in $C_\omega$ (hence arithmetic), cannot be a minimal cover (`isMinimalCover_inSigma2`), and cannot have a strong minimal cover (`hasSMC_inSigma2`).
   - **Theorem L (`bounded_pi2_transfer_iff`) & First Undecided Instance $Q''$ (`fTau`, `tau_inSigma2`, `tau_false_of_end_extension`):** Below $\mathbf{0}''$, bounded-$\Pi_2$ transfer from $\mathbf{0}'$ is equivalent to finite-USL end-extension `LSExt` below $\mathbf{0}''$, with `fTau` isolating the concrete first undecided instance $Q''$.
   - **External Interface Scope (`LSInitCopy`/`LSExt`):** Lerman–Shore (1988, *Trans. AMS* 310(2):669–692, `doi:10.1090/S0002-9947-1988-0973174-0`) establish decidability of the $\forall\exists$-theory of $\mathcal{D}(\le \mathbf{0}')$ by combining finite-lattice initial-segment embeddings with top $\mathbf{0}'$ and extension-of-embeddings theorems below $\mathbf{0}'$. In Lean, Theorem L keeps `LSInitCopy` and `LSExt` as explicit parameterized hypotheses (witnessed non-vacuous by `PowModFin` in `NonVacuity.lean`); matching our general USL signature of `LSInitCopy` (omitting a least-element constraint on $U$ and allowing arbitrary finite non-distributive quotients joining to the top) to concrete instances in $\mathcal{D}(\le \mathbf{0}')$ or $\mathcal{D}(\le \mathbf{0}'')$ remains an explicit paper-level interface boundary.
3. **Levels 3–5 — $\Sigma_1$ Bridge, 0-Round, & One-Round Persistence Obstructions (`Sigma1Obstruction.lean`, `Level2And3.lean`, `Level2Confinement.lean`):**
   - **Lemmas C & D, Theorem 3.A (`theorem_3A_sigma1_bridge_nogo`), & Countable-Admissible Coordinate Shrinkability (`coordinate_config_shrinkable`):** No $\Sigma_1$ conjunction of $\{\le\}$-literals whose witnesses lie outside the strict lower cone $< e$ can pin any $e \ge \mathbf{0}'$ from below.
   - **Theorem R (`theorem_R_principal_and_iso`, `theorem_R_persistence_along`), Theorem Z (`theorem_Z_direct_sum_zero_round`), Zero-Round Ideal Coding Obstruction (`zero_round_ideal_coding_obstruction`, with explicit $d \ne \mathbf{0}$), Proposition B (`sigma5_budget`), & Syntactic Totality Lemma (`totality_inPi2_of_sigma1_graph`).**
   - **Boundary vs. Multi-Chart $\Sigma_2$-Decoder Approaches:** Proposition B, the Totality Lemma, and Theorem 3.A specifically constrain **one-round persistence formulas** ($\exists A_1\,[\alpha \land \forall z\,\exists A_2\,\beta]$) attempting to reach $\Delta_5$ by flattening a $\Sigma_2$ bridge graph to $\Sigma_1$. They do **not** rule out architectures that eliminate the outer universal degree quantifier $\forall z$ altogether — such as the unrefereed, non-formalized 4-block ($\Delta_4$) arithmetic-singleton note of Mira-Cult (Dec. 7, 2026) or our companion Lean 4.36 rigidity-free $\Delta_4$ formalization `turing-degrees-delta4`, which replaces external persistence quantification with three nested charts, a $\Sigma_2$ XOR-meet decoder, and internal Slaman–Woodin arithmetic exclusion inside $\Pi_3$.

## Quick Verification

```bash
lake build
lake env lean scripts/audit_axioms.lean
```

## AI-Assistance Disclosure

In preparing this formalization, documentation, and accompanying manuscript, the author used custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude), to assist with proof search, modular refactoring, literature cross-checking, and manuscript editing. All 60 audited headline theorems are deterministically kernel-checked by Lean 4.36.0 (`lake build`, `0` errors, `0` warnings, `0` `sorry`, standard axioms only); no LLM or external service is required to build or verify any result in this repository.
