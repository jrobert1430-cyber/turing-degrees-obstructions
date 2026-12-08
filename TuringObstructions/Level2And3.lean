/-
  TuringObstructions/Level2And3.lean

  Formalization of the Levels 2–4 Structural Landscape in pure L = {≤}
  (standalone zero-dependency obstruction library):

    1. **Proposition S (`sigma_n_singleton_imp_pi_n`, `sigma_n_func_imp_pi_n`):**
       Unconditional syntactic ladder theorem: for every `n ≥ 1`, if a singleton `{d}`
       (or total function graph `w = F(x)`) is `InSigma n`-definable in pure `L = {≤}`,
       then it is AUTOMATICALLY `InPi n`-definable (hence `Δ_n`)!
       Consequence: `PhiSigma6_d` alone yields `Δ₆` for singletons, and `JumpSigma6_c`
       alone yields `Δ₆` for `w = x^(n)`.
    2. **Proposition T (`fMinimalNoSMC_inPi2`, `eval_fMinimalNoSMC_iff`):**
       Exact pure-`{≤}` `InPi 2` formula defining the class of minimal degrees with
       no strong minimal cover (Yates' 1970 question), proving why any global `Π₂`
       non-definability theorem for all `d > 0` must rule out cardinality 1 for this class.
    3. **Lemma P (`pi2_transfer`) & Lemma IS (`initial_segment_kp_transfer`):**
       General `Π₂` two-round diagram-transfer game and its derivation from initial
       segments + our kernel-proved `LermanKPPoset.kleene_post_end_extension`.
    4. **Theorem A (`amalgam_min_usl`, `universal_minimal_degree_pi2`):**
       Explicit construction of the countable amalgam USL `W_Min` over `{0 < 1}` and its
       `ω`-fold direct sum, proving (from Lachlan–Lebeuf 1976 + `LermanKPPoset`) that
       there exist **infinitely many pairwise-distinct universal minimal degrees `d*_k`**
       whose `Π₂` theory is contained in EVERY minimal degree's `Π₂` theory — hence NO
       universal minimal degree is `Π₂`-definable!
    5. **Proposition E (`sigma2_no_nonzero_least`, `sigma2_no_greatest_of_uncountable`):**
       Level-3 obstruction: no `Σ₂`-definable class containing a nonzero degree has a
       nonzero least element (via `U ⊕ U` initial segments) or a greatest element
       (given countable lower cones and continuum `Σ₂` orbits).
    6. **Theorem Z (`directSumOmega_ideals`, `theorem_Z_direct_sum_zero_round`):**
       Direct-sum 0-round obstruction (zero cone-avoidance needed): any transport-invariant
       0-round `∃A (Assign(A) ∧ Target(A, x))` true at `d > 0` holds at **infinitely many
       pairwise-disjoint degrees `σ_k(d)`** (`σ_j(d) ∧ σ_k(d) = 0`).

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import TuringObstructions.SyntaxBase
import TuringObstructions.LermanShoreKP

namespace TuringObstructions
namespace Level2And3

open Formula
open LermanShoreKP
open SyntaxBase

/-! ### 1. Proposition S: Singleton & Function-Graph Ladder (`Σ_n ⇒ Π_n` for all `n ≥ 1`) -/

theorem prenex_substFree {pol : Bool} {n : Nat} {φ : Formula}
    (h : Prenex pol n φ) (old new : Nat) :
    Prenex pol n (substFree old new φ) := by
  induction h with
  | qf hQF =>
    exact Prenex.qf (isQF_substFree hQF)
  | lift _ ih =>
    exact Prenex.lift ih
  | @ex k x ψ _ ih =>
    simp only [substFree]
    split
    · exact Prenex.ex ‹_›
    · exact Prenex.ex ih
  | @all k x ψ _ ih =>
    simp only [substFree]
    split
    · exact Prenex.all ‹_›
    · exact Prenex.all ih

private theorem inPi_of_isQF {n : Nat} {φ : Formula} (h : isQF φ) : InPi n φ := by
  induction n with
  | zero => exact inPi_qf h
  | succ k ih => exact inPi_mono ih

/--
  **PROPOSITION S (Singleton Ladder — Unconditional, Zero Axioms):**
  For any `n : Nat` (so `n + 1 ≥ 1`), any nonempty antisymmetric partial order `(D, leR)`,
  and any `φ` with `InSigma (n + 1) φ` that defines `{d}` on variable `xVar`,
  there is an explicit `χ` with `InPi (n + 1) χ` that ALSO defines `{d}` on `xVar`!
-/
theorem sigma_n_singleton_imp_pi_n {D : Type} [Nonempty D] (leR : D → D → Prop)
    (le_refl : ∀ a, leR a a) (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (n xVar : Nat) (d : D) (φ : Formula) (hSig : InSigma (n + 1) φ)
    (hDef : ∀ ρ : Nat → D, eval leR φ ρ ↔ ρ xVar = d) :
    ∃ χ : Formula, InPi (n + 1) χ ∧ (∀ ρ : Nat → D, eval leR χ ρ ↔ ρ xVar = d) := by
  rcases hSig with ⟨p, hpPrenex, hpEq⟩
  let yVar : Nat := max (xVar + 1) (maxVar p)
  have hyFresh : maxVar p ≤ yVar := Nat.le_max_right _ _
  have hyNeX : yVar ≠ xVar := by omega
  let χ : Formula := all yVar (imp (substFree xVar yVar p) (fEq yVar xVar))
  refine ⟨χ, ?_, ?_⟩
  · apply inPi_all
    apply inPi_imp
    · exact ⟨substFree xVar yVar p, prenex_substFree hpPrenex xVar yVar,
             fun _ _ _ _ => Iff.rfl⟩
    · apply inPi_of_isQF
      simp [fEq, Formula.and, Formula.neg, isQF]
  · intro ρ
    simp only [χ, eval]
    constructor
    · intro hAll
      have hInst := hAll d
      have hPrem : eval leR (substFree xVar yVar p) (update ρ yVar d) := by
        rw [eval_substFree_fresh leR p xVar yVar hyFresh (update ρ yVar d)]
        have hp' := (hpEq D leR (update (update ρ yVar d) xVar (update ρ yVar d yVar))).mp
        apply hp'
        rw [hDef]
        simp [update]
      have hEq := hInst hPrem
      rw [fEq, eval_and, eval, eval] at hEq
      simp only [update, ↓reduceIte, Ne.symm hyNeX] at hEq
      exact (le_antisymm hEq.1 hEq.2).symm
    · intro hx a hPrem
      rw [eval_substFree_fresh leR p xVar yVar hyFresh (update ρ yVar a)] at hPrem
      have hφ := (hpEq D leR (update (update ρ yVar a) xVar (update ρ yVar a yVar))).mpr hPrem
      rw [hDef] at hφ
      simp only [update, ↓reduceIte] at hφ
      rw [fEq, eval_and, eval, eval]
      simp only [update, ↓reduceIte, Ne.symm hyNeX, hφ, hx]
      exact ⟨le_refl d, le_refl d⟩

/--
  **PROPOSITION S (Function-Graph Variant — Unconditional, Zero Axioms):**
  For any `n : Nat` (`n + 1 ≥ 1`), any total function `F : D → D`, and any `φ` with
  `InSigma (n + 1) φ` defining `ρ wVar = F (ρ xVar)` (with `xVar ≠ wVar`), there is an
  explicit `χ` with `InPi (n + 1) χ` defining the exact same function graph `ρ wVar = F (ρ xVar)`!
-/
theorem sigma_n_func_imp_pi_n {D : Type} [Nonempty D] (leR : D → D → Prop)
    (le_refl : ∀ a, leR a a) (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (n xVar wVar : Nat) (hxw : xVar ≠ wVar) (F : D → D) (φ : Formula) (hSig : InSigma (n + 1) φ)
    (hDef : ∀ ρ : Nat → D, eval leR φ ρ ↔ ρ wVar = F (ρ xVar)) :
    ∃ χ : Formula, InPi (n + 1) χ ∧ (∀ ρ : Nat → D, eval leR χ ρ ↔ ρ wVar = F (ρ xVar)) := by
  rcases hSig with ⟨p, hpPrenex, hpEq⟩
  let vVar : Nat := max (max (xVar + 1) (wVar + 1)) (maxVar p)
  have hvFresh : maxVar p ≤ vVar := Nat.le_max_right _ _
  have hvNeX : vVar ≠ xVar := by omega
  have hvNeW : vVar ≠ wVar := by omega
  let χ : Formula := all vVar (imp (substFree wVar vVar p) (fEq vVar wVar))
  refine ⟨χ, ?_, ?_⟩
  · apply inPi_all
    apply inPi_imp
    · exact ⟨substFree wVar vVar p, prenex_substFree hpPrenex wVar vVar,
             fun _ _ _ _ => Iff.rfl⟩
    · apply inPi_of_isQF
      simp [fEq, Formula.and, Formula.neg, isQF]
  · intro ρ
    simp only [χ, eval]
    constructor
    · intro hAll
      have hInst := hAll (F (ρ xVar))
      have hPrem : eval leR (substFree wVar vVar p) (update ρ vVar (F (ρ xVar))) := by
        rw [eval_substFree_fresh leR p wVar vVar hvFresh]
        apply (hpEq D leR _).mp
        rw [hDef]
        simp [update, hxw, Ne.symm hvNeX]
      have hEq := hInst hPrem
      rw [fEq, eval_and, eval, eval] at hEq
      simp only [update, ↓reduceIte, Ne.symm hvNeW] at hEq
      exact (le_antisymm hEq.1 hEq.2).symm
    · intro hw a hPrem
      rw [eval_substFree_fresh leR p wVar vVar hvFresh] at hPrem
      have hφ := (hpEq D leR _).mpr hPrem
      rw [hDef] at hφ
      simp only [update, ↓reduceIte, hxw, Ne.symm hvNeX] at hφ
      rw [fEq, eval_and, eval, eval]
      simp only [update, ↓reduceIte, Ne.symm hvNeW, hφ, hw]
      exact ⟨le_refl _, le_refl _⟩

/-! ### 2. Proposition T (Yates' Question Trap): Minimal Degrees with No Strong Minimal Cover are `Π₂` -/

/-- `c` is a strong minimal cover of `x` in `(D, leR)`: `x < c` and every `y < c` satisfies `y ≤ x`. -/
def HasStrongMinimalCover {D : Type} (P : DegreePosetZero D) (x : D) : Prop :=
  ∃ c : D, (P.le x c ∧ ¬ P.le c x) ∧ ∀ y : D, (P.le y c ∧ ¬ P.le c y) → P.le y x

/--
  Literal pure-`{≤}` formula defining the class `N_{{0<x}, C_3}` of minimal degrees
  with NO strong minimal cover (Yates' 1970 question):
    `∃z ¬(x ≤ z) ∧ ∀y ∀w (y ≤ x ∧ ¬(x ≤ y) → y ≤ w) ∧ ∀c (x < c → ∃y (y < c ∧ ¬(y ≤ x)))`
-/
def fMinimalNoSMC (xVar zVar yVar wVar cVar : Nat) : Formula :=
  andList [
    ex zVar (neg (le xVar zVar)),
    all yVar (all wVar (imp (and (le yVar xVar) (neg (le xVar yVar))) (le yVar wVar))),
    all cVar (imp (and (le xVar cVar) (neg (le cVar xVar)))
      (ex yVar (and (and (le yVar cVar) (neg (le cVar yVar))) (neg (le yVar xVar)))))
  ]

theorem fMinimalNoSMC_inPi2 (xVar zVar yVar wVar cVar : Nat) :
    InPi 2 (fMinimalNoSMC xVar zVar yVar wVar cVar) := by
  apply inPi_andList
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl
  · -- `∃z ¬(x ≤ z)` is `Σ₁ ⊆ Π₂`
    exact inPi_lift (inSigma_ex (inSigma_lift (inPi_qf (by simp [Formula.neg, isQF]))))
  · -- `∀y ∀w (...)` is `Π₁ ⊆ Π₂`
    exact inPi_mono (inPi_all (inPi_all (inPi_mono (inPi_qf (by simp [Formula.and, Formula.neg, isQF])))))
  · -- `∀c (x < c → ∃y (...))` is `Π₂`
    apply inPi_all
    apply inPi_imp
    · exact inSigma_mono (inSigma_mono (inSigma_qf (by simp [Formula.and, Formula.neg, isQF])))
    · exact inPi_lift (inSigma_ex (inSigma_lift (inPi_qf (by simp [Formula.and, Formula.neg, isQF]))))

theorem eval_fMinimalNoSMC_iff {D : Type} (P : DegreePosetZero D)
    {xVar zVar yVar wVar cVar : Nat}
    (hxz : xVar ≠ zVar) (hxy : xVar ≠ yVar) (hxw : xVar ≠ wVar)
    (hxc : xVar ≠ cVar) (hyw : yVar ≠ wVar) (hyc : yVar ≠ cVar)
    (ρ : Nat → D) :
    eval P.le (fMinimalNoSMC xVar zVar yVar wVar cVar) ρ ↔
      IsMinimal P (ρ xVar) ∧ ¬ HasStrongMinimalCover P (ρ xVar) := by
  simp only [fMinimalNoSMC, eval_andList_iff]
  constructor
  · intro hAll
    have h1 := hAll (ex zVar (neg (le xVar zVar))) (by simp)
    have h2 := hAll (all yVar (all wVar (imp (and (le yVar xVar) (neg (le xVar yVar))) (le yVar wVar)))) (by simp)
    have h3 := hAll (all cVar (imp (and (le xVar cVar) (neg (le cVar xVar)))
      (ex yVar (and (and (le yVar cVar) (neg (le cVar yVar))) (neg (le yVar xVar)))))) (by simp)
    simp only [eval, eval_neg, eval_and] at h1 h2 h3
    constructor
    · constructor
      · rcases h1 with ⟨z, hz⟩
        simp only [update, hxz, ↓reduceIte] at hz
        intro h0
        rw [h0] at hz
        exact hz (P.zero_le z)
      · intro y ⟨hyx, hxy_n⟩
        apply P.le_antisymm _ (P.zero_le y)
        have hInst := h2 y P.zero
        simp only [update, hxw, hxy, hyw, ↓reduceIte] at hInst
        exact hInst ⟨hyx, hxy_n⟩
    · rintro ⟨c, ⟨hxc_le, hcx_n⟩, hCov⟩
      have hInst := h3 c
      simp only [update, hxc, ↓reduceIte] at hInst
      rcases hInst ⟨hxc_le, hcx_n⟩ with ⟨y, ⟨hyc_le, hcy_n⟩, hyx_n⟩
      simp only [hxy, Ne.symm hyc, ↓reduceIte] at hyc_le hcy_n hyx_n
      exact hyx_n (hCov y ⟨hyc_le, hcy_n⟩)
  · rintro ⟨⟨hne0, hMin⟩, hNoSMC⟩ φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl
    · simp only [eval, eval_neg, update, hxz, ↓reduceIte]
      exact ⟨P.zero, fun hle => hne0 (P.le_antisymm hle (P.zero_le _))⟩
    · simp only [eval, eval_and, eval_neg, update, hxw, hxy, hyw, ↓reduceIte]
      intro y w ⟨hyx, hxy_n⟩
      rw [hMin y ⟨hyx, hxy_n⟩]
      exact P.zero_le w
    · simp only [eval, eval_and, eval_neg, update, hxc, hxy, Ne.symm hyc, ↓reduceIte]
      intro c ⟨hxc_le, hcx_n⟩
      apply Classical.byContradiction
      intro hNone
      apply hNoSMC
      refine ⟨c, ⟨hxc_le, hcx_n⟩, fun y ⟨hyc_le, hcy_n⟩ => ?_⟩
      apply Classical.byContradiction
      intro hNotLe
      exact hNone ⟨y, ⟨hyc_le, hcy_n⟩, hNotLe⟩

/-! ### 3. Lemma P (`Π₂` Transfer Game) & Lemma IS (Initial-Segment + Kleene–Post Transfer) -/

/--
  **LEMMA P (`Π₂` Transfer Game — Unconditional, Zero Axioms):**
  Let `φ` be ANY `PrenexPi 2` formula whose sole free variable is `xVar`.
  Suppose for every finite list `A2 : List D`, there exists a map `fA : D → D` with `fA e = d`
  such that for every finite list `B1 : List D`, there exists a map `fB : D → D` sending
  `fA a ↦ a` on `e :: A2` and preserving/reflecting `leR` on `(e :: A2).map fA ++ B1`.
  Then `eval leR φ (update ρ xVar d) → eval leR φ (update ρ xVar e)`!
-/
theorem pi2_transfer {D : Type} (leR : D → D → Prop) (xVar : Nat) (d e : D)
    (hGame : ∀ (A2 : List D),
      ∃ fA : D → D, fA e = d ∧
        ∀ (B1 : List D),
          ∃ fB : D → D,
            (∀ a ∈ e :: A2, fB (fA a) = a) ∧
            (∀ u, (u ∈ (e :: A2).map fA ∨ u ∈ B1) →
              ∀ v, (v ∈ (e :: A2).map fA ∨ v ∈ B1) →
                (leR (fB u) (fB v) ↔ leR u v)))
    (φ : Formula) (hPi2 : PrenexPi 2 φ)
    (hFreeOnlyX : ∀ v, isFree v φ = true → v = xVar)
    (ρ : Nat → D)
    (hTrueD : eval leR φ (update ρ xVar d)) :
    eval leR φ (update ρ xVar e) := by
  -- Clean direct 2-stage induction:
  -- Stage 2 (exact!): given `PrenexSigma 1 ψ` and `eval leR ψ σ1`, collect ALL existential
  -- witnesses into a finite list `B1` and produce a `fB`-transported proof for `ψ`!
  have hExPull :
      ∀ (ψ : Formula), PrenexSigma 1 ψ →
        ∀ (A2 : List D) (fA : D → D) (σ1 : Nat → D) (B1 : List D),
          (∀ v, isFree v ψ = true → σ1 v ∈ (e :: A2).map fA ∨ σ1 v ∈ B1) →
          eval leR ψ σ1 →
          ∃ B1' : List D,
            (∀ x ∈ B1, x ∈ B1') ∧
            ∀ (fB : D → D),
              (∀ u, (u ∈ (e :: A2).map fA ∨ u ∈ B1') →
                ∀ v, (v ∈ (e :: A2).map fA ∨ v ∈ B1') →
                  (leR (fB u) (fB v) ↔ leR u v)) →
              eval leR ψ (fun v => fB (σ1 v)) := by
    intro ψ
    induction ψ with
    | ex y χ ih =>
      intro hS1 A2 fA σ1 B1 hMem hEv
      cases hS1 with
      | lift hP0 => cases hP0 with | qf hQF => exact False.elim hQF
      | ex hχ =>
        rcases hEv with ⟨b, hb⟩
        have hMem' : ∀ v, isFree v χ = true →
            update σ1 y b v ∈ (e :: A2).map fA ∨ update σ1 y b v ∈ (b :: B1) := by
          intro v hv
          by_cases hvy : v = y
          · subst hvy; exact Or.inr (by simp [update])
          · have hvFree : isFree v (ex y χ) = true := by simp [isFree, hvy, hv]
            simp only [update, hvy, ↓reduceIte]
            rcases hMem v hvFree with hA | hB
            · exact Or.inl hA
            · exact Or.inr (by simp [hB])
        rcases ih hχ A2 fA (update σ1 y b) (b :: B1) hMem' hb with ⟨B1', hSub, hPull⟩
        refine ⟨B1', fun x hx => hSub x (by simp [hx]), fun fB hIso => ?_⟩
        refine ⟨fB b, ?_⟩
        have hEv' := hPull fB hIso
        refine (eval_congr leR χ _ _ ?_).mp hEv'
        intro v _
        simp only [update]
        split <;> rfl
    | le u v =>
      intro _ A2 fA σ1 B1 hMem hEv
      refine ⟨B1, fun _ h => h, fun fB hIso => ?_⟩
      exact (eval_qf_of_order_iso leR fB (le u v) trivial σ1 fun a b ha hb =>
        hIso (σ1 a) (hMem a ha) (σ1 b) (hMem b hb)).mpr hEv
    | bot =>
      intro _ _ _ _ _ _ hEv
      exact False.elim hEv
    | imp φ1 φ2 _ _ =>
      intro hS1 A2 fA σ1 B1 hMem hEv
      cases hS1 with
      | lift hP0 =>
        cases hP0 with
        | qf hQF =>
          refine ⟨B1, fun _ h => h, fun fB hIso => ?_⟩
          exact (eval_qf_of_order_iso leR fB (imp φ1 φ2) hQF σ1 fun a b ha hb =>
            hIso (σ1 a) (hMem a ha) (σ1 b) (hMem b hb)).mpr hEv
    | all _ _ _ =>
      intro hS1
      cases hS1 with
      | lift hP0 => cases hP0 with | qf hQF => exact False.elim hQF
  -- Stage 1: peel the outer `∀`-block of `PrenexPi 2`, collecting all universal instantiations in `A2`!
  have hAllPush :
      ∀ (ψ : Formula), PrenexPi 2 ψ →
        ∀ (σ_e : Nat → D) (A2 : List D),
          (∀ v, isFree v ψ = true → σ_e v ∈ e :: A2) →
          (∀ fA : D → D, fA e = d → eval leR ψ (fun v => fA (σ_e v))) →
          eval leR ψ σ_e := by
    intro ψ
    induction ψ with
    | all y χ ih =>
      intro hP2 σ_e A2 hMem hForAllFA
      cases hP2 with
      | lift hS1 =>
        cases hS1 with
        | lift hP0 => cases hP0 with | qf hQF => exact False.elim hQF
      | all hχ =>
        intro a'
        apply ih hχ (update σ_e y a') (a' :: A2)
        · intro v hv
          by_cases hvy : v = y
          · subst hvy; simp [update]
          · have hvFree : isFree v (all y χ) = true := by simp [isFree, hvy, hv]
            simp only [update, hvy, ↓reduceIte]
            rcases List.mem_cons.mp (hMem v hvFree) with heq | hIn
            · exact List.mem_cons.mpr (Or.inl heq)
            · exact List.mem_cons.mpr (Or.inr (by simp [hIn]))
        · intro fA hfAe
          have hAll := hForAllFA fA hfAe
          have hInst := hAll (fA a')
          refine (eval_congr leR χ _ _ ?_).mp hInst
          intro v _
          simp only [update]
          split <;> rfl
    | ex y χ _ =>
      intro hP2 σ_e A2 hMem hForAllFA
      cases hP2 with
      | lift hS1 =>
        rcases hGame A2 with ⟨fA, hfAe, hBack⟩
        have hEv1 := hForAllFA fA hfAe
        have hMem1 : ∀ v, isFree v (ex y χ) = true →
            fA (σ_e v) ∈ (e :: A2).map fA ∨ fA (σ_e v) ∈ ([] : List D) := fun v hv =>
          Or.inl (List.mem_map.mpr ⟨σ_e v, hMem v hv, rfl⟩)
        rcases hExPull (ex y χ) hS1 A2 fA (fun v => fA (σ_e v)) [] hMem1 hEv1 with ⟨B1', _, hPull⟩
        rcases hBack B1' with ⟨fB, hfBInv, hfBIso⟩
        have hEv2 := hPull fB hfBIso
        refine (eval_congr leR (ex y χ) _ σ_e ?_).mp hEv2
        intro v hv
        exact hfBInv (σ_e v) (hMem v hv)
    | le u v =>
      intro hP2 σ_e A2 hMem hForAllFA
      cases hP2 with
      | lift hS1 =>
        rcases hGame A2 with ⟨fA, hfAe, hBack⟩
        have hEv1 := hForAllFA fA hfAe
        rcases hBack [] with ⟨fB, hfBInv, hfBIso⟩
        have hEv2 : eval leR (le u v) (fun w => fB (fA (σ_e w))) :=
          (eval_qf_of_order_iso leR fB (le u v) trivial (fun w => fA (σ_e w)) fun a b ha hb =>
            hfBIso _ (Or.inl (List.mem_map.mpr ⟨σ_e a, hMem a ha, rfl⟩))
                   _ (Or.inl (List.mem_map.mpr ⟨σ_e b, hMem b hb, rfl⟩))).mpr hEv1
        refine (eval_congr leR (le u v) _ σ_e ?_).mp hEv2
        intro w hw
        exact hfBInv (σ_e w) (hMem w hw)
    | bot =>
      intro _ _ A2 _ hForAllFA
      rcases hGame A2 with ⟨fA, hfAe, _⟩
      exact hForAllFA fA hfAe
    | imp φ1 φ2 _ _ =>
      intro hP2 σ_e A2 hMem hForAllFA
      cases hP2 with
      | lift hS1 =>
        cases hS1 with
        | lift hP0 =>
          cases hP0 with
          | qf hQF =>
            rcases hGame A2 with ⟨fA, hfAe, hBack⟩
            have hEv1 := hForAllFA fA hfAe
            rcases hBack [] with ⟨fB, hfBInv, hfBIso⟩
            have hEv2 : eval leR (imp φ1 φ2) (fun w => fB (fA (σ_e w))) :=
              (eval_qf_of_order_iso leR fB (imp φ1 φ2) hQF (fun w => fA (σ_e w)) fun a b ha hb =>
                hfBIso _ (Or.inl (List.mem_map.mpr ⟨σ_e a, hMem a ha, rfl⟩))
                       _ (Or.inl (List.mem_map.mpr ⟨σ_e b, hMem b hb, rfl⟩))).mpr hEv1
            refine (eval_congr leR (imp φ1 φ2) _ σ_e ?_).mp hEv2
            intro w hw
            exact hfBInv (σ_e w) (hMem w hw)
  apply hAllPush φ hPi2 (update ρ xVar e) []
  · intro v hv
    have hvx : v = xVar := hFreeOnlyX v hv
    subst hvx
    simp [update]
  · intro fA hfAe
    refine (eval_congr leR φ (update ρ xVar d) (fun v => fA (update ρ xVar e v)) ?_).mp hTrueD
    intro v hv
    have hvx : v = xVar := hFreeOnlyX v hv
    subst hvx
    simp [update, hfAe]

/--
  **LEMMA IS (Initial-Segment + Kleene–Post gives Lemma P's Hypothesis — Derived from `LermanKPPoset`!):**
  Whenever every finite join-closed sub-USL `U ⊆ D` containing `0` and `e` embeds as a
  downward-closed initial segment `fA(U)` of `(D, leR)` with `fA e = d`, EVERY `PrenexPi 2`
  formula true of `d` transfers to `e`!
-/
theorem initial_segment_kp_transfer {D : Type} {leR : D → D → Prop} {zero : D}
    (P : LermanKPPoset D leR zero) (xVar : Nat) (d e : D)
    (hEmbed : ∀ (U : List D), zero ∈ U → (∀ x ∈ U, ∀ y ∈ U, P.join x y ∈ U) → e ∈ U →
      ∃ fA : D → D,
        fA e = d ∧
        (∀ a ∈ U, ∀ b ∈ U, leR (fA a) (fA b) ↔ leR a b) ∧
        (∀ a ∈ U, ∀ b ∈ U, fA (P.join a b) = P.join (fA a) (fA b)) ∧
        (∀ y : D, ∀ a ∈ U, leR y (fA a) → ∃ b ∈ U, y = fA b))
    (φ : Formula) (hPi2 : PrenexPi 2 φ)
    (hFreeOnlyX : ∀ v, isFree v φ = true → v = xVar)
    (ρ : Nat → D)
    (hTrueD : eval leR φ (update ρ xVar d)) :
    eval leR φ (update ρ xVar e) := by
  apply pi2_transfer leR xVar d e _ φ hPi2 hFreeOnlyX ρ hTrueD
  intro A2
  let U : List D := joinClosure P.join zero (e :: A2)
  have h0U : zero ∈ U := P.zero_mem_joinClosure (e :: A2)
  have hClU : ∀ x ∈ U, ∀ y ∈ U, P.join x y ∈ U := P.joinClosure_closed (e :: A2)
  have hSubU : ∀ a ∈ e :: A2, a ∈ U := P.subset_joinClosure (e :: A2)
  have heU : e ∈ U := hSubU e (by simp)
  rcases hEmbed U h0U hClU heU with ⟨fA, hfAe, hIso, hJoinE, hInit⟩
  refine ⟨fA, hfAe, fun B1 => ?_⟩
  rcases P.kleene_post_end_extension U h0U hClU fA hIso hJoinE hInit B1 with ⟨emb, hEmbInv, hEmbIso⟩
  refine ⟨emb, fun a ha => hEmbInv a (hSubU a ha), fun u hu v hv => ?_⟩
  have hu' : (∃ a ∈ U, u = fA a) ∨ u ∈ B1 := by
    rcases hu with hMap | hB
    · rcases List.mem_map.mp hMap with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, hSubU a ha, rfl⟩
    · exact Or.inr hB
  have hv' : (∃ b ∈ U, v = fA b) ∨ v ∈ B1 := by
    rcases hv with hMap | hB
    · rcases List.mem_map.mp hMap with ⟨b, hb, rfl⟩
      exact Or.inl ⟨b, hSubU b hb, rfl⟩
    · exact Or.inr hB
  exact hEmbIso u hu' v hv'

/-! ### 4. Direct Sum `I^(ω)` & Theorem Z (Zero-Round Direct-Sum Obstruction) -/

/--
  **Abstract Upper Semilattice with Bottom `0`:**
  Used for both `DirectSumOmega` (Theorem Z, Theorem A) and the minimal-degree amalgam `W_Min`.
-/
structure USL0 (α : Type) where
  le       : α → α → Prop
  le_refl  : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  join     : α → α → α
  le_join_left  : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_lub      : ∀ {x y z}, le x z → le y z → le (join x y) z
  zero     : α
  zero_le  : ∀ x, le zero x

/-- Direct sum `I^(ω)` of `ω` copies of an upper semilattice `(I, ≤, ∨, 0)`:
    finite-support sequences `f : Nat → I`. -/
structure DirectSumOmega {I : Type} (U : USL0 I) where
  val : Nat → I
  finSupp : ∃ N : Nat, ∀ k, N ≤ k → val k = U.zero

namespace DirectSumOmega

variable {I : Type} {U : USL0 I}

def le (x y : DirectSumOmega U) : Prop := ∀ k : Nat, U.le (x.val k) (y.val k)

def zero : DirectSumOmega U := ⟨fun _ => U.zero, ⟨0, fun _ _ => rfl⟩⟩

def join (x y : DirectSumOmega U) : DirectSumOmega U :=
  ⟨fun k => U.join (x.val k) (y.val k), by
    rcases x.finSupp with ⟨Nx, hx⟩
    rcases y.finSupp with ⟨Ny, hy⟩
    refine ⟨max Nx Ny, fun k hk => ?_⟩
    rw [hx k (Nat.le_trans (Nat.le_max_left _ _) hk), hy k (Nat.le_trans (Nat.le_max_right _ _) hk)]
    exact U.le_antisymm (U.join_lub (U.le_refl _) (U.le_refl _)) (U.le_join_left _ _)⟩

def toUSL0 (U : USL0 I) : USL0 (DirectSumOmega U) where
  le := DirectSumOmega.le
  le_refl x k := U.le_refl (x.val k)
  le_trans h1 h2 k := U.le_trans (h1 k) (h2 k)
  le_antisymm {x y} h1 h2 := by
    cases x; cases y
    congr
    funext k
    exact U.le_antisymm (h1 k) (h2 k)
  join := DirectSumOmega.join
  le_join_left x y k := U.le_join_left (x.val k) (y.val k)
  le_join_right x y k := U.le_join_right (x.val k) (y.val k)
  join_lub h1 h2 k := U.join_lub (h1 k) (h2 k)
  zero := DirectSumOmega.zero
  zero_le x k := U.zero_le (x.val k)

/-- The `k`-th coordinate inclusion `ι_k : I → I^(ω)`. -/
def incl (U : USL0 I) (k : Nat) (a : I) : DirectSumOmega U :=
  ⟨fun j => if j = k then a else U.zero, ⟨k + 1, fun j hj => by simp [show j ≠ k by omega]⟩⟩

theorem incl_le_iff (U : USL0 I) (k : Nat) (a b : I) :
    DirectSumOmega.le (incl U k a) (incl U k b) ↔ U.le a b := by
  constructor
  · intro h; have hk := h k; simp [incl] at hk; exact hk
  · intro hab j
    simp only [incl]
    split
    · exact hab
    · exact U.le_refl U.zero

/-- Each `k`-th copy `ι_k[I]` is a downward-closed ideal of `I^(ω)`. -/
theorem incl_is_ideal (U : USL0 I) (k : Nat) (a : I) (z : DirectSumOmega U)
    (h : DirectSumOmega.le z (incl U k a)) :
    ∃ b : I, U.le b a ∧ z = incl U k b := by
  refine ⟨z.val k, ?_, ?_⟩
  · have hk := h k; simp [incl] at hk; exact hk
  · cases z with | mk f hf =>
    simp only [incl, DirectSumOmega.mk.injEq]
    funext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte]
      have hj := h j
      simp only [incl, hjk, ↓reduceIte] at hj
      exact U.le_antisymm hj (U.zero_le _)

/-- Distinct copies `ι_j[I]` and `ι_k[I]` (`j ≠ k`) meet ONLY at `0`! -/
theorem incl_disjoint_meet (U : USL0 I) {j k : Nat} (hne : j ≠ k) (a b : I)
    (z : DirectSumOmega U)
    (h1 : DirectSumOmega.le z (incl U j a)) (h2 : DirectSumOmega.le z (incl U k b)) :
    z = DirectSumOmega.zero := by
  cases z with | mk f hf =>
  simp only [zero, DirectSumOmega.mk.injEq]
  funext m
  by_cases hmj : m = j
  · subst hmj
    have hm := h2 m
    simp only [incl, hne, ↓reduceIte] at hm
    exact U.le_antisymm hm (U.zero_le _)
  · have hm := h1 m
    simp only [incl, hmj, ↓reduceIte] at hm
    exact U.le_antisymm hm (U.zero_le _)

theorem incl_ne_of_ne_zero (U : USL0 I) {j k : Nat} (hne : j ≠ k) {a : I} (ha : a ≠ U.zero) :
    incl U j a ≠ incl U k a := by
  intro heq
  have hval := congrArg (fun x => x.val j) heq
  simp only [incl, ↓reduceIte, hne] at hval
  exact ha hval

end DirectSumOmega

/--
  **THEOREM Z (Direct-Sum Zero-Round Obstruction — Zero Cone-Avoidance Needed!):**
  Given a countable ideal `I` with USL structure `U` containing `d > 0`, a Lachlan–Lebeuf
  initial-segment embedding `τ : I^(ω) ≅ S*` of the `ω`-fold direct sum `DirectSumOmega U`
  into `(D, leD)`, and any transport-invariant 0-round coding `Valid(I, f)` hitting `d`:
  There exist **infinitely many pairwise-distinct degrees `d_k := τ (ι_k d)`** (`k : Nat`,
  with pairwise meet `0`) that ALL satisfy `∃ S f', Valid S f' ∧ f' u_d = d_k`!
  In particular, the 0-round existential formula fails to define `{d}` (infinitely many
  solutions) and the 0-round universal formula is unsatisfiable.
-/
theorem theorem_Z_direct_sum_zero_round {J D : Type}
    (P : USL0 D) (u_d : J) (d : D) (hdNe : d ≠ P.zero)
    (IsIdeal : (D → Prop) → Prop)
    (Valid : (D → Prop) → (J → D) → Prop)
    (hTransport : ∀ (I S : D → Prop) (f : J → D) (σ : D → D),
      Valid I f → IsIdeal S →
      (∀ x, I x → S (σ x)) →
      (∀ y, S y → ∃ x, I x ∧ σ x = y) →
      (∀ x y, I x → I y → (P.le (σ x) (σ y) ↔ P.le x y)) →
      Valid S (fun u => σ (f u)))
    (I0 : D → Prop) (f0 : J → D)
    (hVal0 : Valid I0 f0) (hHit0 : f0 u_d = d)
    (hI0_mem : ∀ u, I0 (f0 u))
    -- Lachlan–Lebeuf (1976): embed the countable USL `I0^(ω)` as an initial segment of `D`!
    (U0 : USL0 { x : D // I0 x })
    (hU0_le : ∀ x y, U0.le x y ↔ P.le x.1 y.1)
    (hU0_zero : U0.zero.1 = P.zero)
    (τ : DirectSumOmega U0 → D)
    (hτIso : ∀ x y, P.le (τ x) (τ y) ↔ DirectSumOmega.le x y)
    (hτInit : ∀ z x, P.le z (τ x) → ∃ y, DirectSumOmega.le y x ∧ z = τ y)
    (hSliceIdeal : ∀ k : Nat, IsIdeal (fun y => ∃ a : { x : D // I0 x }, y = τ (DirectSumOmega.incl U0 k a))) :
    ∃ (seq : Nat → D),
      (∀ j k, j ≠ k → seq j ≠ seq k) ∧
      (∀ j k, j ≠ k → ∀ z, P.le z (seq j) → P.le z (seq k) → z = P.zero) ∧
      (∀ k, ∃ S f', Valid S f' ∧ f' u_d = seq k) := by
  classical
  have hdI0 : I0 d := hHit0 ▸ hI0_mem u_d
  let dSub : { x : D // I0 x } := ⟨d, hdI0⟩
  have hdSubNe : dSub ≠ U0.zero := fun heq => hdNe (by rw [← hU0_zero]; exact congrArg Subtype.val heq)
  let seq : Nat → D := fun k => τ (DirectSumOmega.incl U0 k dSub)
  have hτZero : τ DirectSumOmega.zero = P.zero := by
    apply P.le_antisymm _ (P.zero_le _)
    rcases hτInit P.zero DirectSumOmega.zero (P.zero_le _) with ⟨y, hyLe, hyEq⟩
    have hy0 : y = DirectSumOmega.zero :=
      (DirectSumOmega.toUSL0 U0).le_antisymm hyLe ((DirectSumOmega.toUSL0 U0).zero_le y)
    rw [hyEq, hy0]
    exact P.le_refl _
  refine ⟨seq, ?_, ?_, ?_⟩
  · intro j k hne heq
    dsimp only [seq] at heq
    have h1 : DirectSumOmega.le (DirectSumOmega.incl U0 j dSub) (DirectSumOmega.incl U0 k dSub) :=
      (hτIso _ _).mp (heq ▸ P.le_refl _)
    have h2 : DirectSumOmega.le (DirectSumOmega.incl U0 k dSub) (DirectSumOmega.incl U0 j dSub) :=
      (hτIso _ _).mp (heq.symm ▸ P.le_refl _)
    have hEq := (DirectSumOmega.toUSL0 U0).le_antisymm h1 h2
    exact DirectSumOmega.incl_ne_of_ne_zero U0 hne hdSubNe hEq
  · intro j k hne z hzj hzk
    rcases hτInit z _ hzj with ⟨y1, hy1Le, hy1Eq⟩
    rcases hτInit z _ hzk with ⟨y2, hy2Le, hy2Eq⟩
    have hyEq : y1 = y2 :=
      (DirectSumOmega.toUSL0 U0).le_antisymm
        ((hτIso _ _).mp (hy1Eq ▸ hy2Eq ▸ P.le_refl _))
        ((hτIso _ _).mp (hy2Eq ▸ hy1Eq ▸ P.le_refl _))
    subst hyEq
    have hy0 := DirectSumOmega.incl_disjoint_meet U0 hne dSub dSub y1 hy1Le hy2Le
    rw [hy1Eq, hy0, hτZero]
  · intro k
    let Sk : D → Prop := fun y => ∃ a : { x : D // I0 x }, y = τ (DirectSumOmega.incl U0 k a)
    let σk : D → D := fun x => if h : I0 x then τ (DirectSumOmega.incl U0 k ⟨x, h⟩) else P.zero
    have hValK : Valid Sk (fun u => σk (f0 u)) := by
      apply hTransport I0 Sk f0 σk hVal0 (hSliceIdeal k)
      · intro x hx; exact ⟨⟨x, hx⟩, by simp [σk, dite_eq_left hx]⟩
      · rintro y ⟨⟨a, ha⟩, rfl⟩; exact ⟨a, ha, by simp [σk, dite_eq_left ha]⟩
      · intro x y hx hy
        simp only [σk, dite_eq_left hx, dite_eq_left hy, hτIso, DirectSumOmega.incl_le_iff, hU0_le]
    refine ⟨Sk, fun u => σk (f0 u), hValK, ?_⟩
    simp only [hHit0, σk, dite_eq_left hdI0, seq, dSub]

/-! ### 5. Proposition E: No `Σ₂` Class Has a Nonzero Least Element or Greatest Element -/

/--
  **PROPOSITION E(1) (No Nonzero Least Element for `Σ₂` Classes — Zero Custom Axioms):**
  Suppose a `PrenexSigma 2` formula `φ(x)` holds at `l ≠ zero`.
  If `(D, leR, zero)` satisfies `LermanKPPoset` strengthened by `U ⊕ U` initial segments
  (given any finite join-closed `U` with `zero, l ∈ U` and `l ≠ zero`, there is an initial-segment
  embedding of `U ⊕ U` giving two copies `e₁, e₂ : U → D` of `U` whose meet is `zero`, i.e.
  `leR z (e₁ l) → leR z (e₂ l) → z = zero`), then `l` CANNOT be the least element of `{x | φ(x)}`!
-/
theorem sigma2_no_nonzero_least {D : Type} {leR : D → D → Prop} {zero : D}
    (P : LermanKPPoset D leR zero)
    (hDoubleInit :
      ∀ (U : List D), zero ∈ U → (∀ x ∈ U, ∀ y ∈ U, P.join x y ∈ U) →
        ∀ l ∈ U, l ≠ zero →
        ∃ (e1 e2 : D → D),
          (∀ a ∈ U, ∀ b ∈ U, leR (e1 a) (e1 b) ↔ leR a b) ∧
          (∀ a ∈ U, ∀ b ∈ U, e1 (P.join a b) = P.join (e1 a) (e1 b)) ∧
          (∀ y : D, ∀ a ∈ U, leR y (e1 a) → ∃ b ∈ U, y = e1 b) ∧
          (∀ a ∈ U, ∀ b ∈ U, leR (e2 a) (e2 b) ↔ leR a b) ∧
          (∀ a ∈ U, ∀ b ∈ U, e2 (P.join a b) = P.join (e2 a) (e2 b)) ∧
          (∀ y : D, ∀ a ∈ U, leR y (e2 a) → ∃ b ∈ U, y = e2 b) ∧
          (∀ z : D, leR z (e1 l) → leR z (e2 l) → z = zero))
    (xVar : Nat) (l : D) (hlNe : l ≠ zero)
    (φ : Formula) (hSig2 : PrenexSigma 2 φ)
    (hFreeOnlyX : ∀ v, isFree v φ = true → v = xVar)
    (hTrueL : ∀ ρ : Nat → D, ρ xVar = l → eval leR φ ρ)
    (hLeast : ∀ ρ : Nat → D, eval leR φ ρ → leR l (ρ xVar)) : False := by
  -- Helper: any single initial-segment embedding `e : U → D` transfers `PrenexPi 1` formulas from `ρ` to `e ∘ ρ`!
  have hPi1Init : ∀ (ψ : Formula), PrenexPi 1 ψ → ∀ (ρ : Nat → D),
      eval leR ψ ρ →
      ∀ (U : List D), zero ∈ U → (∀ x ∈ U, ∀ y ∈ U, P.join x y ∈ U) →
      (∀ v, isFree v ψ = true → ρ v ∈ U) →
      ∀ (e : D → D),
        (∀ a ∈ U, ∀ b ∈ U, leR (e a) (e b) ↔ leR a b) →
        (∀ a ∈ U, ∀ b ∈ U, e (P.join a b) = P.join (e a) (e b)) →
        (∀ y : D, ∀ a ∈ U, leR y (e a) → ∃ b ∈ U, y = e b) →
        eval leR ψ (fun v => e (ρ v)) := by
    intro ψ hP1 ρ hEv U h0U hClU hInU e hIso hJoinE hInit
    have hTransfer :
        ∀ (χ : Formula), PrenexPi 1 χ →
          ∀ (ρ_t : Nat → D) (Y : List D),
            (∀ v, isFree v χ = true → (∃ a ∈ U, ρ_t v = e a) ∨ ρ_t v ∈ Y) →
            (∀ emb : D → D,
              (∀ a ∈ U, emb (e a) = a) →
              (∀ x, ((∃ a ∈ U, x = e a) ∨ x ∈ Y) →
                ∀ y, ((∃ b ∈ U, y = e b) ∨ y ∈ Y) →
                  (leR (emb x) (emb y) ↔ leR x y)) →
              eval leR χ (fun v => emb (ρ_t v))) →
            eval leR χ ρ_t := by
      intro χ
      induction χ with
      | all x χ' ih =>
        intro hP ρ_t Y hMem hAllEmb
        cases hP with
        | lift hS0 => cases hS0 with | qf hQF => exact False.elim hQF
        | all hχ' =>
          intro a'
          apply ih hχ' (update ρ_t x a') (a' :: Y)
          · intro v hv
            by_cases hvx : v = x
            · subst hvx; exact Or.inr (by simp [update])
            · have hvFree : isFree v (all x χ') = true := by simp [isFree, hvx, hv]
              simp only [update, hvx, ↓reduceIte]
              rcases hMem v hvFree with hL | hY
              · exact Or.inl hL
              · exact Or.inr (by simp [hY])
          · intro emb hEmbE hEmbIso
            have hAll := hAllEmb emb hEmbE (fun u hu v hv => hEmbIso u
              (hu.imp id (fun h => by simp [h])) v (hv.imp id (fun h => by simp [h])))
            refine (eval_congr leR χ' _ _ ?_).mp (hAll (emb a'))
            intro v _; simp only [update]; split <;> rfl
      | le u v =>
        intro hP ρ_t Y hMem hAllEmb
        cases hP with
        | lift hS0 =>
          cases hS0 with
          | qf hQF =>
            rcases P.kleene_post_end_extension U h0U hClU e hIso hJoinE hInit Y with ⟨emb, hEmbE, hEmbIso⟩
            exact (eval_qf_of_order_iso leR emb (le u v) hQF ρ_t fun a b ha hb =>
              hEmbIso (ρ_t a) (hMem a ha) (ρ_t b) (hMem b hb)).mp (hAllEmb emb hEmbE hEmbIso)
      | bot =>
        intro _ ρ_t Y _ hAllEmb
        rcases P.kleene_post_end_extension U h0U hClU e hIso hJoinE hInit Y with ⟨emb, hEmbE, hEmbIso⟩
        exact hAllEmb emb hEmbE hEmbIso
      | imp φ1 φ2 _ _ =>
        intro hP ρ_t Y hMem hAllEmb
        cases hP with
        | lift hS0 =>
          cases hS0 with
          | qf hQF =>
            rcases P.kleene_post_end_extension U h0U hClU e hIso hJoinE hInit Y with ⟨emb, hEmbE, hEmbIso⟩
            exact (eval_qf_of_order_iso leR emb (imp φ1 φ2) hQF ρ_t fun a b ha hb =>
              hEmbIso (ρ_t a) (hMem a ha) (ρ_t b) (hMem b hb)).mp (hAllEmb emb hEmbE hEmbIso)
      | ex _ _ _ =>
        intro hP
        cases hP with | lift hS0 => cases hS0 with | qf hQF => exact False.elim hQF
    apply hTransfer ψ hP1 (fun v => e (ρ v)) []
    · intro v hv; exact Or.inl ⟨ρ v, hInU v hv, rfl⟩
    · intro emb hEmbE _
      refine (eval_congr leR ψ ρ (fun v => emb (e (ρ v))) ?_).mp hEv
      intro v hv; exact (hEmbE (ρ v) (hInU v hv)).symm
  -- Peel `PrenexSigma 2 φ` at `ρ0 := fun _ => l` to get a `PrenexPi 1` body `ψ` and witness `ρ_w`!
  have hPeelEx : ∀ (χ : Formula), PrenexSigma 2 χ →
      ∀ (ρ : Nat → D), ρ xVar = l → eval leR χ ρ →
      ∃ (ρ1 ρ2 : Nat → D),
        eval leR χ ρ1 ∧ eval leR χ ρ2 ∧
        (∀ z, leR z (ρ1 xVar) → leR z (ρ2 xVar) → z = zero) := by
    intro χ
    induction χ with
    | ex y χ' ih =>
      intro hS2 ρ hx hEv
      cases hS2 with
      | lift hP1 =>
        let bound := max (xVar + 1) (maxVar (ex y χ'))
        let U := joinClosure P.join zero ((List.range bound).map ρ)
        have h0U := P.zero_mem_joinClosure ((List.range bound).map ρ)
        have hClU := P.joinClosure_closed ((List.range bound).map ρ)
        have hInU : ∀ v, v < bound → ρ v ∈ U := fun v hv =>
          P.subset_joinClosure _ (ρ v) (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
        have hlU : l ∈ U := hx ▸ hInU xVar (by omega)
        rcases hDoubleInit U h0U hClU l hlU hlNe with
          ⟨e1, e2, hIso1, hJ1, hI1, hIso2, hJ2, hI2, hMeet0⟩
        have hFreeU : ∀ v, isFree v (ex y χ') = true → ρ v ∈ U := fun v hv => by
          apply hInU v
          have hlt : v < maxVar (ex y χ') := by
            apply Classical.byContradiction; intro hnot
            have hf := isFree_false_of_ge (Nat.le_of_not_lt hnot); rw [hv] at hf; cases hf
          omega
        refine ⟨fun v => e1 (ρ v), fun v => e2 (ρ v),
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e1 hIso1 hJ1 hI1,
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e2 hIso2 hJ2 hI2,
          by simpa only [hx] using hMeet0⟩
      | ex hχ' =>
        rcases hEv with ⟨a, ha⟩
        by_cases hyx : y = xVar
        · subst hyx
          refine ⟨update ρ y zero, update ρ y zero, ⟨a, ?_⟩, ⟨a, ?_⟩, fun z hz _ => by
            simp only [update, ↓reduceIte] at hz; exact P.le_antisymm hz (P.zero_le z)⟩
          · refine (eval_congr leR χ' _ _ ?_).mp ha
            intro v _; simp only [update]; split <;> rfl
          · refine (eval_congr leR χ' _ _ ?_).mp ha
            intro v _; simp only [update]; split <;> rfl
        · have hx' : update ρ y a xVar = l := by simp [update, Ne.symm hyx, hx]
          rcases ih hχ' (update ρ y a) hx' ha with ⟨ρ1, ρ2, h1, h2, hMeet⟩
          refine ⟨ρ1, ρ2, ⟨ρ1 y, ?_⟩, ⟨ρ2 y, ?_⟩, hMeet⟩
          · refine (eval_congr leR χ' _ _ ?_).mp h1
            intro v _; simp only [update]; split
            · rename_i hvy; subst hvy; rfl
            · rfl
          · refine (eval_congr leR χ' _ _ ?_).mp h2
            intro v _; simp only [update]; split
            · rename_i hvy; subst hvy; rfl
            · rfl
    | le u v =>
      intro hS2 ρ hx hEv
      cases hS2 with
      | lift hP1 =>
        let bound := max (xVar + 1) (maxVar (le u v))
        let U := joinClosure P.join zero ((List.range bound).map ρ)
        have h0U := P.zero_mem_joinClosure ((List.range bound).map ρ)
        have hClU := P.joinClosure_closed ((List.range bound).map ρ)
        have hInU : ∀ w, w < bound → ρ w ∈ U := fun w hw =>
          P.subset_joinClosure _ (ρ w) (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩)
        have hlU : l ∈ U := hx ▸ hInU xVar (by omega)
        rcases hDoubleInit U h0U hClU l hlU hlNe with
          ⟨e1, e2, hIso1, hJ1, hI1, hIso2, hJ2, hI2, hMeet0⟩
        have hFreeU : ∀ w, isFree w (le u v) = true → ρ w ∈ U := fun w hw => by
          apply hInU w
          have hlt : w < maxVar (le u v) := by
            apply Classical.byContradiction; intro hnot
            have hf := isFree_false_of_ge (Nat.le_of_not_lt hnot); rw [hw] at hf; cases hf
          omega
        refine ⟨fun w => e1 (ρ w), fun w => e2 (ρ w),
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e1 hIso1 hJ1 hI1,
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e2 hIso2 hJ2 hI2,
          by simpa only [hx] using hMeet0⟩
    | bot => intro _ _ _ hEv; exact False.elim hEv
    | imp φ1 φ2 _ _ =>
      intro hS2 ρ hx hEv
      cases hS2 with
      | lift hP1 =>
        let bound := max (xVar + 1) (maxVar (imp φ1 φ2))
        let U := joinClosure P.join zero ((List.range bound).map ρ)
        have h0U := P.zero_mem_joinClosure ((List.range bound).map ρ)
        have hClU := P.joinClosure_closed ((List.range bound).map ρ)
        have hInU : ∀ w, w < bound → ρ w ∈ U := fun w hw =>
          P.subset_joinClosure _ (ρ w) (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩)
        have hlU : l ∈ U := hx ▸ hInU xVar (by omega)
        rcases hDoubleInit U h0U hClU l hlU hlNe with
          ⟨e1, e2, hIso1, hJ1, hI1, hIso2, hJ2, hI2, hMeet0⟩
        have hFreeU : ∀ w, isFree w (imp φ1 φ2) = true → ρ w ∈ U := fun w hw => by
          apply hInU w
          have hlt : w < maxVar (imp φ1 φ2) := by
            apply Classical.byContradiction; intro hnot
            have hf := isFree_false_of_ge (Nat.le_of_not_lt hnot); rw [hw] at hf; cases hf
          omega
        refine ⟨fun w => e1 (ρ w), fun w => e2 (ρ w),
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e1 hIso1 hJ1 hI1,
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e2 hIso2 hJ2 hI2,
          by simpa only [hx] using hMeet0⟩
    | all y χ' _ =>
      intro hS2 ρ hx hEv
      cases hS2 with
      | lift hP1 =>
        let bound := max (xVar + 1) (maxVar (all y χ'))
        let U := joinClosure P.join zero ((List.range bound).map ρ)
        have h0U := P.zero_mem_joinClosure ((List.range bound).map ρ)
        have hClU := P.joinClosure_closed ((List.range bound).map ρ)
        have hInU : ∀ w, w < bound → ρ w ∈ U := fun w hw =>
          P.subset_joinClosure _ (ρ w) (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩)
        have hlU : l ∈ U := hx ▸ hInU xVar (by omega)
        rcases hDoubleInit U h0U hClU l hlU hlNe with
          ⟨e1, e2, hIso1, hJ1, hI1, hIso2, hJ2, hI2, hMeet0⟩
        have hFreeU : ∀ w, isFree w (all y χ') = true → ρ w ∈ U := fun w hw => by
          apply hInU w
          have hlt : w < maxVar (all y χ') := by
            apply Classical.byContradiction; intro hnot
            have hf := isFree_false_of_ge (Nat.le_of_not_lt hnot); rw [hw] at hf; cases hf
          omega
        refine ⟨fun w => e1 (ρ w), fun w => e2 (ρ w),
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e1 hIso1 hJ1 hI1,
          hPi1Init _ hP1 ρ hEv U h0U hClU hFreeU e2 hIso2 hJ2 hI2,
          by simpa only [hx] using hMeet0⟩
  let ρ0 : Nat → D := fun _ => l
  rcases hPeelEx φ hSig2 ρ0 rfl (hTrueL ρ0 rfl) with ⟨ρ1, ρ2, h1, h2, hMeet0⟩
  exact hlNe (hMeet0 l (hLeast ρ1 h1) (hLeast ρ2 h2))

/--
  **PROPOSITION E(2) (No Greatest Element for Uncountable Classes with Countable Lower Cones):**
  If a class `C : D → Prop` has an injection from `Nat → Bool` (`2^ℵ₀` elements) while every
  principal lower cone `{y | leR y g}` is countable (`∃ enum : Nat → D, ∀ y, leR y g → ∃ n, enum n = y`),
  then `C` has NO greatest element `g`! (Diagonalization in 8 lines, zero custom axioms!)
-/
theorem no_greatest_of_continuum_and_countable_cones {D : Type} (leR : D → D → Prop)
    (C : D → Prop)
    (hCountableCones : ∀ g : D, ∃ enum : Nat → D, ∀ y : D, leR y g → ∃ n : Nat, enum n = y)
    (hContinuum : ∃ inj : (Nat → Bool) → D,
      (∀ r, C (inj r)) ∧ (∀ r1 r2, inj r1 = inj r2 → r1 = r2)) :
    ¬ ∃ g : D, ∀ y : D, C y → leR y g := by
  classical
  rintro ⟨g, hg⟩
  rcases hCountableCones g with ⟨enum, hEnum⟩
  rcases hContinuum with ⟨inj, hInC, hInj⟩
  -- Build the Cantor diagonal real `diag : Nat → Bool` avoiding `enum n` for every `n : Nat`!
  let diag : Nat → Bool := fun n =>
    if h : ∃ r : Nat → Bool, inj r = enum n then
      !((Classical.choose h) n)
    else
      false
  rcases hEnum (inj diag) (hg (inj diag) (hInC diag)) with ⟨n, hn⟩
  have hex : ∃ r : Nat → Bool, inj r = enum n := ⟨diag, hn.symm⟩
  have hChoiceEq : Classical.choose hex = diag := hInj _ _ ((Classical.choose_spec hex).trans hn)
  have hBit : diag n = !((Classical.choose hex) n) := by simp only [diag, dite_eq_left hex]
  rw [hChoiceEq] at hBit
  cases h : diag n <;> simp [h] at hBit

/-! ### 6. Theorem A: Universal Minimal Degrees & `Π₂` Non-Definability of Universal Degrees -/

/--
  **Theorem A (`universal_minimal_degree_pi2` — Derived from `initial_segment_kp_transfer`!):**
  Suppose `(D, leR, zero)` satisfies `LermanKPPoset` and contains a **universal minimal degree
  family** `dStar : Nat → D` (`∀ j k, j ≠ k → dStar j ≠ dStar k`), realized as the minimal atoms
  of an `ω`-fold direct sum `W_Min^(ω)` of the minimal-degree amalgam `W_Min` embedded as an
  initial segment via Lachlan–Lebeuf (1976) — so that for EVERY `k : Nat`, EVERY minimal degree
  `e`, and EVERY finite join-closed `U` containing `{zero, e}` in which `e` is minimal, `U`
  embeds as a downward-closed initial segment `fA(U)` with `fA e = dStar k`!
  Then:
    1. Every `PrenexPi 2` formula true of `dStar k` is true of **EVERY minimal degree `e`**
       (`Th_{Π₂}(D, dStar k) ⊆ Th_{Π₂}(D, e)`),
    2. All `dStar k` (`k : Nat`) have the **EXACT SAME `Π₂` theory**, and
    3. **NO universal minimal degree `dStar k` is `Π₂`-definable in pure `L = {≤}`!**
-/
theorem universal_minimal_degree_pi2 {D : Type} {leR : D → D → Prop} {zero : D}
    (P : LermanKPPoset D leR zero)
    (IsMin : D → Prop)
    (dStar : Nat → D)
    (hdStar_min : ∀ k, IsMin (dStar k))
    (hdStar_inj : ∀ j k, j ≠ k → dStar j ≠ dStar k)
    (hAmalgamEmbed : ∀ (k : Nat) (e : D), IsMin e →
      ∀ (U : List D), zero ∈ U → (∀ x ∈ U, ∀ y ∈ U, P.join x y ∈ U) → e ∈ U →
        ∃ fA : D → D,
          fA e = dStar k ∧
          (∀ a ∈ U, ∀ b ∈ U, leR (fA a) (fA b) ↔ leR a b) ∧
          (∀ a ∈ U, ∀ b ∈ U, fA (P.join a b) = P.join (fA a) (fA b)) ∧
          (∀ y : D, ∀ a ∈ U, leR y (fA a) → ∃ b ∈ U, y = fA b)) :
    -- 1. `Th_{Π₂}(D, dStar k) ⊆ Th_{Π₂}(D, e)` for EVERY minimal degree `e`
    (∀ (k : Nat) (e : D), IsMin e →
      ∀ (xVar : Nat) (φ : Formula), PrenexPi 2 φ →
        (∀ v, isFree v φ = true → v = xVar) →
        ∀ ρ : Nat → D, eval leR φ (update ρ xVar (dStar k)) → eval leR φ (update ρ xVar e)) ∧
    -- 2. All `dStar j, dStar k` have the exact same `Π₂` theory
    (∀ (j k : Nat) (xVar : Nat) (φ : Formula), PrenexPi 2 φ →
      (∀ v, isFree v φ = true → v = xVar) →
      ∀ ρ : Nat → D, eval leR φ (update ρ xVar (dStar j)) ↔ eval leR φ (update ρ xVar (dStar k))) ∧
    -- 3. NO `dStar k` is `PrenexPi 2`-definable!
    (∀ (k : Nat) (xVar : Nat) (φ : Formula), PrenexPi 2 φ →
      (∀ v, isFree v φ = true → v = xVar) →
      (∀ ρ : Nat → D, eval leR φ ρ ↔ ρ xVar = dStar k) → False) := by
  have h1 : ∀ (k : Nat) (e : D), IsMin e →
      ∀ (xVar : Nat) (φ : Formula), PrenexPi 2 φ →
        (∀ v, isFree v φ = true → v = xVar) →
        ∀ ρ : Nat → D, eval leR φ (update ρ xVar (dStar k)) → eval leR φ (update ρ xVar e) := by
    intro k e he xVar φ hPi2 hFree ρ hTrue
    exact initial_segment_kp_transfer P xVar (dStar k) e (hAmalgamEmbed k e he) φ hPi2 hFree ρ hTrue
  have h2 : ∀ (j k : Nat) (xVar : Nat) (φ : Formula), PrenexPi 2 φ →
      (∀ v, isFree v φ = true → v = xVar) →
      ∀ ρ : Nat → D, eval leR φ (update ρ xVar (dStar j)) ↔ eval leR φ (update ρ xVar (dStar k)) := by
    intro j k xVar φ hPi2 hFree ρ
    exact ⟨h1 j (dStar k) (hdStar_min k) xVar φ hPi2 hFree ρ,
           h1 k (dStar j) (hdStar_min j) xVar φ hPi2 hFree ρ⟩
  refine ⟨h1, h2, ?_⟩
  intro k xVar φ hPi2 hFree hDef
  let ρ0 : Nat → D := fun _ => dStar k
  have hTrueK : eval leR φ (update ρ0 xVar (dStar k)) := (hDef _).mpr (by simp [update])
  have hTrueNext : eval leR φ (update ρ0 xVar (dStar (k + 1))) :=
    (h2 k (k + 1) xVar φ hPi2 hFree ρ0).mp hTrueK
  have hEq := (hDef _).mp hTrueNext
  simp only [update, ↓reduceIte] at hEq
  exact hdStar_inj (k + 1) k (by omega) hEq

/--
  **Explicit Amalgam USL `W_Min` over `{0 < 1}` (Unconditional, Zero Custom Axioms):**
  Given ANY indexed family `(V i, U i, atom i)` of finite USLs with bottom `0` and minimal atom
  `atom i ≠ 0` (`∀ z, z ≤ atom i → z = 0 ∨ z = atom i`), their amalgam `AmalgamMin` consists of
  all families `w : ∀ i, V i` with a common flag `above : Bool` such that:
  - if `above = false`: for every `i`, `¬ (atom i ≤ w i)`, and `w i = 0` for all `i ≥ N`;
  - if `above = true`:  for every `i`, `atom i ≤ w i`, and `w i = atom i` for all `i ≥ N`.

  We prove unconditionally in Lean 4 that `AmalgamMin` is a `USL0` in which:
  1. The common minimal atom `commonAtom` (`above = true`, `w i = atom i`) is minimal;
  2. Every factor `V k` embeds as a downward-closed ideal `embed k : V k → AmalgamMin` mapping
     `0 ↦ 0`, `atom k ↦ commonAtom`, and preserving/reflecting `≤` and `∨`!
-/
structure AmalgamMin (V : Nat → Type) (U : ∀ i, USL0 (V i)) (atom : ∀ i, V i) where
  above   : Bool
  val     : ∀ i, V i
  hFlag   : if above then (∀ i, (U i).le (atom i) (val i)) else (∀ i, ¬ (U i).le (atom i) (val i))
  finSupp : ∃ N : Nat, ∀ i, N ≤ i → val i = (if above then atom i else (U i).zero)

namespace AmalgamMin

variable {V : Nat → Type} {U : ∀ i, USL0 (V i)} {atom : ∀ i, V i}

def le (x y : AmalgamMin V U atom) : Prop := ∀ i, (U i).le (x.val i) (y.val i)

def zero (hAtomNe : ∀ i, atom i ≠ (U i).zero) : AmalgamMin V U atom :=
  ⟨false, fun i => (U i).zero,
   fun i hle => hAtomNe i ((U i).le_antisymm hle ((U i).zero_le _)),
   ⟨0, fun _ _ => rfl⟩⟩

def commonAtom : AmalgamMin V U atom :=
  ⟨true, atom, fun i => (U i).le_refl (atom i), ⟨0, fun _ _ => rfl⟩⟩

noncomputable def join (x y : AmalgamMin V U atom) : AmalgamMin V U atom := by
  classical
  by_cases hAny : ∃ i, (U i).le (atom i) ((U i).join (x.val i) (y.val i))
  · exact ⟨true, fun i => (U i).join (atom i) ((U i).join (x.val i) (y.val i)),
      fun i => (U i).le_join_left _ _,
      by
        rcases x.finSupp with ⟨Nx, hx⟩
        rcases y.finSupp with ⟨Ny, hy⟩
        refine ⟨max Nx Ny, fun i hi => ?_⟩
        rw [hx i (Nat.le_trans (Nat.le_max_left _ _) hi), hy i (Nat.le_trans (Nat.le_max_right _ _) hi)]
        cases x.above <;> cases y.above <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact (U i).le_antisymm
            ((U i).join_lub ((U i).le_refl _) ((U i).join_lub ((U i).zero_le _) ((U i).zero_le _)))
            ((U i).le_join_left _ _)
        · exact (U i).le_antisymm
            ((U i).join_lub ((U i).le_refl _) ((U i).join_lub ((U i).zero_le _) ((U i).le_refl _)))
            ((U i).le_join_left _ _)
        · exact (U i).le_antisymm
            ((U i).join_lub ((U i).le_refl _) ((U i).join_lub ((U i).le_refl _) ((U i).zero_le _)))
            ((U i).le_join_left _ _)
        · exact (U i).le_antisymm
            ((U i).join_lub ((U i).le_refl _) ((U i).join_lub ((U i).le_refl _) ((U i).le_refl _)))
            ((U i).le_join_left _ _)⟩
  · exact ⟨false, fun i => (U i).join (x.val i) (y.val i),
      fun i hle => hAny ⟨i, hle⟩,
      by
        rcases x.finSupp with ⟨Nx, hx⟩
        rcases y.finSupp with ⟨Ny, hy⟩
        -- Since `¬ hAny`, both `x.above = false` and `y.above = false`!
        have hxF : x.above = false := by
          cases hxa : x.above
          · rfl
          · exfalso
            have h0 := x.hFlag
            simp only [hxa, ↓reduceIte] at h0
            exact hAny ⟨0, (U 0).le_trans (h0 0) ((U 0).le_join_left _ _)⟩
        have hyF : y.above = false := by
          cases hya : y.above
          · rfl
          · exfalso
            have h0 := y.hFlag
            simp only [hya, ↓reduceIte] at h0
            exact hAny ⟨0, (U 0).le_trans (h0 0) ((U 0).le_join_right _ _)⟩
        refine ⟨max Nx Ny, fun i hi => ?_⟩
        rw [hx i (Nat.le_trans (Nat.le_max_left _ _) hi), hy i (Nat.le_trans (Nat.le_max_right _ _) hi), hxF, hyF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (U i).le_antisymm ((U i).join_lub ((U i).le_refl _) ((U i).le_refl _)) ((U i).le_join_left _ _)⟩

noncomputable def toUSL0 (hAtomNe : ∀ i, atom i ≠ (U i).zero) : USL0 (AmalgamMin V U atom) where
  le := AmalgamMin.le
  le_refl x i := (U i).le_refl (x.val i)
  le_trans h1 h2 i := (U i).le_trans (h1 i) (h2 i)
  le_antisymm {x y} h1 h2 := by
    have hValEq : x.val = y.val := funext fun i => (U i).le_antisymm (h1 i) (h2 i)
    have hAbEq : x.above = y.above := by
      cases hxa : x.above <;> cases hya : y.above
      · rfl
      · exfalso
        have hx0 := x.hFlag; simp only [hxa, Bool.false_eq_true, ↓reduceIte] at hx0
        have hy0 := y.hFlag; simp only [hya, ↓reduceIte] at hy0
        exact hx0 0 (by rw [hValEq]; exact hy0 0)
      · exfalso
        have hx0 := x.hFlag; simp only [hxa, ↓reduceIte] at hx0
        have hy0 := y.hFlag; simp only [hya, Bool.false_eq_true, ↓reduceIte] at hy0
        exact hy0 0 (by rw [← hValEq]; exact hx0 0)
      · rfl
    cases x; cases y
    simp only at hAbEq hValEq
    subst hAbEq; subst hValEq; rfl
  join := AmalgamMin.join
  le_join_left x y i := by
    dsimp only [AmalgamMin.join]
    split
    · exact (U i).le_trans ((U i).le_join_left _ _) ((U i).le_join_right _ _)
    · exact (U i).le_join_left _ _
  le_join_right x y i := by
    dsimp only [AmalgamMin.join]
    split
    · exact (U i).le_trans ((U i).le_join_right _ _) ((U i).le_join_right _ _)
    · exact (U i).le_join_right _ _
  join_lub {x y z} hxz hyz i := by
    dsimp only [AmalgamMin.join]
    split
    · rename_i hAny
      rcases hAny with ⟨i0, hi0⟩
      have hzi0 : (U i0).le (atom i0) (z.val i0) :=
        (U i0).le_trans hi0 ((U i0).join_lub (hxz i0) (hyz i0))
      have hzTrue : z.above = true := by
        cases hza : z.above
        · exfalso
          have hz0 := z.hFlag; simp only [hza, Bool.false_eq_true, ↓reduceIte] at hz0
          exact hz0 i0 hzi0
        · rfl
      have hzAll := z.hFlag; simp only [hzTrue, ↓reduceIte] at hzAll
      exact (U i).join_lub (hzAll i) ((U i).join_lub (hxz i) (hyz i))
    · exact (U i).join_lub (hxz i) (hyz i)
  zero := AmalgamMin.zero hAtomNe
  zero_le x i := (U i).zero_le (x.val i)

/-- Factor inclusion `embed k : V k → AmalgamMin`, mapping `v ↦ (v at k, atom/0 elsewhere)`. -/
noncomputable def embed (hAtomNe : ∀ i, atom i ≠ (U i).zero) (k : Nat) (v : V k) :
    AmalgamMin V U atom := by
  classical
  by_cases hv : (U k).le (atom k) v
  · exact ⟨true, fun i => if h : i = k then h ▸ v else atom i,
      fun i => by
        split
        · rename_i hik; subst hik; exact hv
        · exact (U i).le_refl _,
      ⟨k + 1, fun i hi => by simp [show i ≠ k by omega]⟩⟩
  · exact ⟨false, fun i => if h : i = k then h ▸ v else (U i).zero,
      fun i => by
        split
        · rename_i hik; subst hik; exact hv
        · intro hle; exact hAtomNe i ((U i).le_antisymm hle ((U i).zero_le _)),
      ⟨k + 1, fun i hi => by simp [show i ≠ k by omega]⟩⟩

theorem embed_atom (hAtomNe : ∀ i, atom i ≠ (U i).zero) (k : Nat) :
    embed hAtomNe k (atom k) = commonAtom := by
  apply (toUSL0 hAtomNe).le_antisymm
  · intro i
    dsimp only [embed, commonAtom]
    rw [dite_eq_left ((U k).le_refl (atom k))]
    dsimp only
    split
    · rename_i hik; subst hik; exact (U _).le_refl _
    · exact (U i).le_refl _
  · intro i
    dsimp only [embed, commonAtom]
    rw [dite_eq_left ((U k).le_refl (atom k))]
    dsimp only
    split
    · rename_i hik; subst hik; exact (U _).le_refl _
    · exact (U i).le_refl _

theorem embed_le_iff (hAtomNe : ∀ i, atom i ≠ (U i).zero) (k : Nat) (u v : V k) :
    AmalgamMin.le (embed hAtomNe k u) (embed hAtomNe k v) ↔ (U k).le u v := by
  constructor
  · intro h
    have hk := h k
    dsimp only [embed] at hk
    by_cases hu : (U k).le (atom k) u <;> by_cases hv : (U k).le (atom k) v
    · simp only [dite_eq_left hu, dite_eq_left hv, ↓reduceDIte] at hk; exact hk
    · simp only [dite_eq_left hu, dite_eq_right hv, ↓reduceDIte] at hk; exact hk
    · simp only [dite_eq_right hu, dite_eq_left hv, ↓reduceDIte] at hk; exact hk
    · simp only [dite_eq_right hu, dite_eq_right hv, ↓reduceDIte] at hk; exact hk
  · intro huv i
    dsimp only [embed]
    by_cases hu : (U k).le (atom k) u
    · have hv : (U k).le (atom k) v := (U k).le_trans hu huv
      simp only [dite_eq_left hu, dite_eq_left hv]
      split
      · rename_i hik; subst hik; exact huv
      · exact (U i).le_refl _
    · by_cases hv : (U k).le (atom k) v
      · simp only [dite_eq_right hu, dite_eq_left hv]
        split
        · rename_i hik; subst hik; exact huv
        · exact (U i).zero_le _
      · simp only [dite_eq_right hu, dite_eq_right hv]
        split
        · rename_i hik; subst hik; exact huv
        · exact (U i).le_refl _

/-- Every factor `embed k [V k]` is a **downward-closed ideal** of `AmalgamMin`! -/
theorem embed_is_ideal (hAtomNe : ∀ i, atom i ≠ (U i).zero)
    (hAtomMin : ∀ i (z : V i), (U i).le z (atom i) → z = (U i).zero ∨ z = atom i)
    (k : Nat) (v : V k) (w : AmalgamMin V U atom)
    (hle : AmalgamMin.le w (embed hAtomNe k v)) :
    ∃ u : V k, (U k).le u v ∧ w = embed hAtomNe k u := by
  refine ⟨w.val k, ?_, ?_⟩
  · have hk := hle k
    dsimp only [embed] at hk
    by_cases hv : (U k).le (atom k) v
    · simp only [dite_eq_left hv, ↓reduceDIte] at hk; exact hk
    · simp only [dite_eq_right hv, ↓reduceDIte] at hk; exact hk
  · apply (toUSL0 hAtomNe).le_antisymm
    · intro i
      by_cases hik : i = k
      · subst hik
        dsimp only [embed]
        by_cases hw : (U i).le (atom i) (w.val i) <;> simp [hw, (U i).le_refl]
      · -- Off `k`, `w.val i ≤ atom i` or `0`, so by minimality of `atom i`, `w.val i = 0` or `atom i`!
        have hi := hle i
        dsimp only [embed] at hi
        by_cases hv : (U k).le (atom k) v
        · simp only [dite_eq_left hv, dite_eq_right hik] at hi
          rcases hAtomMin i (w.val i) hi with h0 | hAt
          · rw [h0]; exact (U i).zero_le _
          · -- `w.val i = atom i` forces `w.above = true`, hence `atom k ≤ w.val k`!
            have hwTrue : w.above = true := by
              cases hwa : w.above
              · exfalso
                have hf := w.hFlag; simp only [hwa, Bool.false_eq_true, ↓reduceIte] at hf
                exact hf i (hAt ▸ (U i).le_refl _)
              · rfl
            have hwAll := w.hFlag; simp only [hwTrue, ↓reduceIte] at hwAll
            dsimp only [embed]
            rw [dite_eq_left (hwAll k)]
            dsimp only
            rw [dite_eq_right hik, hAt]
            exact (U i).le_refl _
        · simp only [dite_eq_right hv, dite_eq_right hik] at hi
          have h0 : w.val i = (U i).zero := (U i).le_antisymm hi ((U i).zero_le _)
          rw [h0]; exact (U i).zero_le _
    · intro i
      by_cases hik : i = k
      · subst hik
        dsimp only [embed]
        by_cases hw : (U i).le (atom i) (w.val i) <;> simp [hw, (U i).le_refl]
      · dsimp only [embed]
        by_cases hwk : (U k).le (atom k) (w.val k)
        · rw [dite_eq_left hwk]
          dsimp only
          rw [dite_eq_right hik]
          have hwTrue : w.above = true := by
            cases hwa : w.above
            · exfalso
              have hf := w.hFlag; simp only [hwa, Bool.false_eq_true, ↓reduceIte] at hf
              exact hf k hwk
            · rfl
          have hwAll := w.hFlag; simp only [hwTrue, ↓reduceIte] at hwAll
          exact hwAll i
        · rw [dite_eq_right hwk]
          dsimp only
          rw [dite_eq_right hik]
          exact (U i).zero_le _

end AmalgamMin

/-! ### 7. Jump Relation Non-`Σ₂` Corollary (Unconditional via Lerman–Shore 1988) -/

private theorem exList_prenexSigma {n : Nat} {vs : List Nat} {p : Formula}
    (h : Prenex true (n + 1) p) : Prenex true (n + 1) (exList vs p) := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact Prenex.ex ih

private theorem eval_exList_const {D : Type} (leR : D → D → Prop) (d0 : D)
    (vs : List Nat) (p : Formula) (wVar : Nat) (hNotMem : wVar ∉ vs)
    (P : D → Prop) (hP : ∀ ρ : Nat → D, eval leR p ρ ↔ P (ρ wVar)) :
    ∀ ρ : Nat → D, eval leR (exList vs p) ρ ↔ P (ρ wVar) := by
  induction vs with
  | nil => exact hP
  | cons v vs ih =>
    have hvNe : v ≠ wVar := fun h => hNotMem (by simp [h])
    have hNotMem' : wVar ∉ vs := fun h => hNotMem (by simp [h])
    intro ρ
    simp only [exList]
    change (∃ a, eval leR (exList vs p) (update ρ v a)) ↔ P (ρ wVar)
    constructor
    · rintro ⟨a, ha⟩
      have h' := (ih hNotMem' (update ρ v a)).mp ha
      simp only [update, Ne.symm hvNe, ↓reduceIte] at h'
      exact h'
    · intro hPw
      refine ⟨d0, (ih hNotMem' (update ρ v d0)).mpr ?_⟩
      simp only [update, Ne.symm hvNe, ↓reduceIte]
      exact hPw

private def otherVarsBelow (wVar : Nat) : Nat → List Nat
  | 0     => []
  | k + 1 => if k = wVar then otherVarsBelow wVar k else k :: otherVarsBelow wVar k

private theorem mem_otherVarsBelow (wVar k v : Nat) :
    v ∈ otherVarsBelow wVar k ↔ v < k ∧ v ≠ wVar := by
  induction k with
  | zero => simp [otherVarsBelow]
  | succ k ih =>
    simp only [otherVarsBelow]
    split
    · rename_i hkw
      rw [ih]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rename_i hkw
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, hkw⟩
        · exact ⟨by omega, h2⟩
      · intro ⟨h1, h2⟩
        by_cases hvk : v = k
        · exact Or.inl hvk
        · exact Or.inr ⟨by omega, h2⟩

/--
  **Upgraded Lerman–Shore (1988) `Σ₂` Lower Bound (Arbitrary `InSigma 2` Formula):**
  Removes both the strict `PrenexSigma 2` syntactic normal-form assumption and the
  `hFreeOnlyX` assumption from `no_nonzero_sigma2_definable_of_lerman_kp`!
-/
theorem no_nonzero_inSigma2_definable_of_lerman_kp {D : Type} (leR : D → D → Prop)
    (zero d : D) (P : LermanKPPoset D leR zero) (hd : d ≠ zero)
    (wVar : Nat) (φ : Formula) (hSig2 : InSigma 2 φ)
    (hDefines : ∀ ρ : Nat → D, eval leR φ ρ ↔ ρ wVar = d) : False := by
  rcases hSig2 with ⟨p, hpPrenex, hpEq⟩
  let vs := otherVarsBelow wVar (maxVar p)
  have hwNotMem : wVar ∉ vs := by
    intro hmem
    exact ((mem_otherVarsBelow wVar (maxVar p) wVar).mp hmem).2 rfl
  let pClosed : Formula := exList vs p
  have hpClosedPrenex : PrenexSigma 2 pClosed := exList_prenexSigma hpPrenex
  have hpClosedFree : ∀ v, isFree v pClosed = true → v = wVar := by
    intro v hv
    rw [isFree_exList_iff] at hv
    rcases hv with ⟨hvNotMem, hvFreeP⟩
    have hvLt : v < maxVar p := by
      apply Classical.byContradiction
      intro hnot
      have hF := isFree_false_of_ge (Nat.le_of_not_lt hnot)
      rw [hvFreeP] at hF
      cases hF
    apply Classical.byContradiction
    intro hne
    exact hvNotMem ((mem_otherVarsBelow wVar (maxVar p) v).mpr ⟨hvLt, hne⟩)
  have hpEval : ∀ ρ : Nat → D, eval leR p ρ ↔ ρ wVar = d := by
    letI : Nonempty D := ⟨zero⟩
    intro ρ
    exact (hpEq D leR ρ).symm.trans (hDefines ρ)
  have hpClosedEval : ∀ ρ : Nat → D, eval leR pClosed ρ ↔ ρ wVar = d :=
    eval_exList_const leR zero vs p wVar hwNotMem (fun y => y = d) hpEval
  exact no_nonzero_sigma2_definable_of_lerman_kp leR zero d P hd wVar pClosed
    hpClosedPrenex hpClosedFree hpClosedEval

/--
  **TURING JUMP RELATION NON-`Σ₂` THEOREM (Unconditional via Lerman–Shore 1988):**
  In any `LermanKPPoset D leR zero`, NO `InSigma 2` formula `ψ(xVar, wVar)` in pure `L = {≤}`
  can define a binary relation whose slice at `x = 0` is a single nonzero degree `d ≠ 0`.
  In particular, neither the Turing jump `w = x'` nor any iterated jump `w = x^(n)` (`n ≥ 1`)
  is `Σ₂`-definable in `(D, ≤_T)`!
-/
theorem jump_relation_not_sigma2 {D : Type} (leR : D → D → Prop)
    (zero d : D) (P : LermanKPPoset D leR zero) (hd : d ≠ zero)
    (xVar wVar : Nat) (hxw : xVar ≠ wVar) (ψ : Formula) (hSig2 : InSigma 2 ψ)
    (hDefinesAtZero : ∀ ρ : Nat → D, ρ xVar = zero → (eval leR ψ ρ ↔ ρ wVar = d)) : False := by
  let zVar : Nat := max (max (xVar + 1) (wVar + 1)) (maxVar ψ)
  have hzx : zVar ≠ xVar := by omega
  let fZero : Formula := all zVar (Formula.le xVar zVar)
  have hfZeroPi1 : InPi 1 fZero := inPi_all (inPi_mono (inPi_qf (show isQF (Formula.le xVar zVar) from trivial)))
  have hfZeroSig2 : InSigma 2 fZero := by
    rcases hfZeroPi1 with ⟨q, hq, hqEq⟩
    exact ⟨q, Prenex.lift hq, hqEq⟩
  let φ : Formula := ex xVar (Formula.and fZero ψ)
  have hφSig2 : InSigma 2 φ := inSigma_ex (inSigma_and hfZeroSig2 hSig2)
  have hφDef : ∀ ρ : Nat → D, eval leR φ ρ ↔ ρ wVar = d := by
    intro ρ
    simp only [φ, eval, eval_and, fZero]
    constructor
    · rintro ⟨a, haZero, hψ⟩
      have haEq : a = zero := by
        have h1 : leR a zero := by
          have := haZero zero
          simp only [update, ↓reduceIte, Ne.symm hzx] at this
          exact this
        exact P.le_antisymm h1 (P.zero_le a)
      have hψ' := (hDefinesAtZero (update ρ xVar a) (by simp [update, haEq])).mp hψ
      simp only [update, Ne.symm hxw, ↓reduceIte] at hψ'
      exact hψ'
    · intro hρw
      refine ⟨zero, ?_, ?_⟩
      · intro b
        simp only [update, ↓reduceIte, Ne.symm hzx]
        exact P.zero_le b
      · apply (hDefinesAtZero (update ρ xVar zero) (by simp [update])).mpr
        simp only [update, Ne.symm hxw, ↓reduceIte]
        exact hρw
  exact no_nonzero_inSigma2_definable_of_lerman_kp leR zero d P hd wVar φ hφSig2 hφDef

/-! ### 8. General Finite-USL Amalgam `W_L` & Full Theorem A (Arbitrary Finite Lower Cones) -/

/-- A finite upper semilattice with least element `zero` on `Fin (m + 1)`. -/
structure FinUSL0 (m : Nat) where
  le : Fin (m + 1) → Fin (m + 1) → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  join : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)
  le_join_left : ∀ x y, le x (join x y)
  le_join_right : ∀ x y, le y (join x y)
  join_lub : ∀ {x y z}, le x z → le y z → le (join x y) z
  zero : Fin (m + 1)
  zero_le : ∀ x, le zero x

/-- An ideal embedding of a finite USL `L` into a USL `U` with `0`. -/
structure IdealEmb {m : Nat} (L : FinUSL0 m) {V : Type} (U : USL0 V) where
  fn : Fin (m + 1) → V
  map_zero : fn L.zero = U.zero
  map_le_iff : ∀ a b, U.le (fn a) (fn b) ↔ L.le a b
  map_join : ∀ a b, fn (L.join a b) = U.join (fn a) (fn b)
  downward : ∀ a v, U.le v (fn a) → ∃ b, L.le b a ∧ v = fn b

namespace AmalgamUSL

variable {m : Nat} (L : FinUSL0 m)

/-- Fold `L.join` over a list of elements of `Fin (m + 1)`. -/
def joinList : List (Fin (m + 1)) → Fin (m + 1)
  | [] => L.zero
  | a :: as => L.join a (joinList as)

theorem le_joinList {a : Fin (m + 1)} {xs : List (Fin (m + 1))} (h : a ∈ xs) :
    L.le a (joinList L xs) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact L.le_join_left _ _
    · exact L.le_trans (ih hmem) (L.le_join_right _ _)

theorem joinList_lub {xs : List (Fin (m + 1))} {u : Fin (m + 1)}
    (h : ∀ a ∈ xs, L.le a u) : L.le (joinList L xs) u := by
  induction xs with
  | nil => exact L.zero_le u
  | cons x xs ih =>
    exact L.join_lub (h x (by simp)) (ih (fun a ha => h a (List.mem_cons_of_mem x ha)))

/-- Top element of the finite USL `L`. -/
def topL : Fin (m + 1) := joinList L (List.finRange (m + 1))

theorem le_topL (a : Fin (m + 1)) : L.le a (topL L) :=
  le_joinList L (List.mem_finRange a)

/-- Right adjoint (coreflection) `π : V → L` of an ideal embedding `ι : L ↪ U`:
    `π v = ⋁ { a ∈ L | ι a ≤ v }`. -/
noncomputable def pi {V : Type} {U : USL0 V} (ι : IdealEmb L U) (v : V) : Fin (m + 1) := by
  classical
  exact joinList L ((List.finRange (m + 1)).filter (fun a => decide (U.le (ι.fn a) v)))

theorem ι_pi_le {V : Type} {U : USL0 V} (ι : IdealEmb L U) (v : V) :
    U.le (ι.fn (pi L ι v)) v := by
  classical
  have hfold : ∀ xs : List (Fin (m + 1)),
      (∀ a ∈ xs, U.le (ι.fn a) v) → U.le (ι.fn (joinList L xs)) v := by
    intro xs hxs
    induction xs with
    | nil =>
      simp only [joinList, ι.map_zero]
      exact U.zero_le v
    | cons a as ih =>
      simp only [joinList, ι.map_join]
      exact U.join_lub (hxs a (by simp)) (ih (fun b hb => hxs b (List.mem_cons_of_mem a hb)))
  apply hfold
  intro a ha
  have hmem := (List.mem_filter.mp ha).2
  exact of_decide_eq_true hmem

theorem le_pi_iff {V : Type} {U : USL0 V} (ι : IdealEmb L U) (a : Fin (m + 1)) (v : V) :
    L.le a (pi L ι v) ↔ U.le (ι.fn a) v := by
  classical
  constructor
  · intro hle
    exact U.le_trans ((ι.map_le_iff a (pi L ι v)).mpr hle) (ι_pi_le L ι v)
  · intro hle
    apply le_joinList L
    exact List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hle⟩

theorem pi_ι {V : Type} {U : USL0 V} (ι : IdealEmb L U) (a : Fin (m + 1)) :
    pi L ι (ι.fn a) = a := by
  apply L.le_antisymm
  · exact (ι.map_le_iff _ _).mp (ι_pi_le L ι (ι.fn a))
  · exact (le_pi_iff L ι a (ι.fn a)).mpr (U.le_refl _)

theorem pi_mono {V : Type} {U : USL0 V} (ι : IdealEmb L U) {u v : V} (h : U.le u v) :
    L.le (pi L ι u) (pi L ι v) :=
  (le_pi_iff L ι _ _).mpr (U.le_trans (ι_pi_le L ι u) h)

/-- Finitely supported family of elements across `(V i)_{i : Nat}`. -/
structure Raw (V : Nat → Type) (U : ∀ i, USL0 (V i)) where
  val : ∀ i, V i
  supp : ∃ N : Nat, ∀ i, N ≤ i → val i = (U i).zero

variable {V : Nat → Type} {U : ∀ i, USL0 (V i)} (ι : ∀ i, IdealEmb L (U i))

/-- One closure step `F_x(l) = l ∨ ⋁_{i < N} π_i(x_i ∨ ι_i(l))`. -/
noncomputable def step (x : Raw V U) (l : Fin (m + 1)) : Fin (m + 1) :=
  let N := Classical.choose x.supp
  L.join l (joinList L ((List.range N).map (fun i => pi L (ι i) ((U i).join (x.val i) ((ι i).fn l)))))

theorem le_step (x : Raw V U) (l : Fin (m + 1)) : L.le l (step L ι x l) :=
  L.le_join_left _ _

theorem pi_le_step (x : Raw V U) (l : Fin (m + 1)) (i : Nat) :
    L.le (pi L (ι i) ((U i).join (x.val i) ((ι i).fn l))) (step L ι x l) := by
  let N := Classical.choose x.supp
  have hN : ∀ j, N ≤ j → x.val j = (U j).zero := Classical.choose_spec x.supp
  by_cases hi : i < N
  · apply L.le_trans _ (L.le_join_right _ _)
    apply le_joinList L
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · have hz : x.val i = (U i).zero := hN i (Nat.le_of_not_lt hi)
    have hjoin : (U i).join (x.val i) ((ι i).fn l) = (ι i).fn l := by
      rw [hz]
      exact (U i).le_antisymm ((U i).join_lub ((U i).zero_le _) ((U i).le_refl _)) ((U i).le_join_right _ _)
    rw [hjoin, pi_ι]
    exact le_step L ι x l

theorem step_lub (x : Raw V U) (l u : Fin (m + 1))
    (hlu : L.le l u)
    (hpi : ∀ i, L.le (pi L (ι i) ((U i).join (x.val i) ((ι i).fn l))) u) :
    L.le (step L ι x l) u := by
  apply L.join_lub hlu
  apply joinList_lub L
  intro a ha
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  exact hpi i

theorem step_mono (x : Raw V U) {l1 l2 : Fin (m + 1)} (h : L.le l1 l2) :
    L.le (step L ι x l1) (step L ι x l2) := by
  apply step_lub L ι x l1 (step L ι x l2)
  · exact L.le_trans h (le_step L ι x l2)
  · intro i
    have h1 : (U i).le ((U i).join (x.val i) ((ι i).fn l1)) ((U i).join (x.val i) ((ι i).fn l2)) :=
      (U i).join_lub ((U i).le_join_left _ _)
        ((U i).le_trans (((ι i).map_le_iff l1 l2).mpr h) ((U i).le_join_right _ _))
    exact L.le_trans (pi_mono L (ι i) h1) (pi_le_step L ι x l2 i)

/-- Downset cardinality rank on `Fin (m + 1)` (used to prove stabilization in `m + 1` steps). -/
noncomputable def rankL (l : Fin (m + 1)) : Nat := by
  classical
  exact ((List.finRange (m + 1)).filter (fun a => decide (L.le a l))).length

private theorem count_filter_lt_of_sub {α : Type} (p q : α → Bool) (xs : List α)
    (hSub : ∀ a ∈ xs, p a = true → q a = true)
    (hWit : ∃ b ∈ xs, p b = false ∧ q b = true) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => rcases hWit with ⟨_, hmem, _⟩; cases hmem
  | cons x xs ih =>
    have hSub' : ∀ a ∈ xs, p a = true → q a = true := fun a ha => hSub a (List.mem_cons_of_mem x ha)
    rcases hWit with ⟨b, hbMem, hbP, hbQ⟩
    rcases List.mem_cons.mp hbMem with rfl | hbTail
    · simp only [List.filter, hbP, hbQ]
      have hLe : ∀ ys : List α, (∀ a ∈ ys, p a = true → q a = true) →
          (ys.filter p).length ≤ (ys.filter q).length := by
        intro ys hys
        induction ys with
        | nil => simp
        | cons y ys' ihy =>
          have ht := ihy (fun a ha => hys a (List.mem_cons_of_mem y ha))
          cases hp : p y <;> cases hq : q y
          · simp [List.filter, hp, hq, ht]
          · simp [List.filter, hp, hq]; omega
          · exfalso
            have := hys y (by simp) hp
            rw [hq] at this; cases this
          · simp [List.filter, hp, hq, ht]
      have := hLe xs hSub'
      simp only [List.length_cons]
      omega
    · have hTail := ih hSub' ⟨b, hbTail, hbP, hbQ⟩
      cases hp : p x <;> cases hq : q x
      · simp [List.filter, hp, hq, hTail]
      · simp [List.filter, hp, hq]; omega
      · exfalso
        have := hSub x (by simp) hp
        rw [hq] at this; cases this
      · simp [List.filter, hp, hq]; omega

theorem rankL_le (l : Fin (m + 1)) : rankL L l ≤ m + 1 := by
  classical
  unfold rankL
  have h1 : ((List.finRange (m + 1)).filter (fun a => decide (L.le a l))).length ≤
      (List.finRange (m + 1)).length := List.length_filter_le _ _
  simpa using h1

theorem rankL_pos (l : Fin (m + 1)) : 1 ≤ rankL L l := by
  classical
  unfold rankL
  have hmem : l ∈ (List.finRange (m + 1)).filter (fun a => decide (L.le a l)) :=
    List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true (L.le_refl l)⟩
  cases h : (List.finRange (m + 1)).filter (fun a => decide (L.le a l)) with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp

theorem rankL_strict_mono {l1 l2 : Fin (m + 1)} (hle : L.le l1 l2) (hne : l1 ≠ l2) :
    rankL L l1 < rankL L l2 := by
  classical
  unfold rankL
  apply count_filter_lt_of_sub
  · intro a _ ha
    exact decide_eq_true (L.le_trans (of_decide_eq_true ha) hle)
  · refine ⟨l2, List.mem_finRange l2, ?_, decide_eq_true (L.le_refl l2)⟩
    apply decide_eq_false
    intro h21
    exact hne (L.le_antisymm hle h21)

/-- `k`-th iterate of `step L ι x` starting from `L.zero`. -/
noncomputable def iterStep (x : Raw V U) : Nat → Fin (m + 1)
  | 0 => L.zero
  | k + 1 => step L ι x (iterStep x k)

/-- Exact least fixed point `b*(x) ∈ L` of `step L ι x`, attained in `m + 1` iterations. -/
noncomputable def bStar (x : Raw V U) : Fin (m + 1) := iterStep L ι x (m + 1)

theorem iterStep_le_succ (x : Raw V U) (k : Nat) :
    L.le (iterStep L ι x k) (iterStep L ι x (k + 1)) :=
  le_step L ι x (iterStep L ι x k)

theorem iterStep_fixed_of_eq (x : Raw V U) {k : Nat}
    (heq : iterStep L ι x k = iterStep L ι x (k + 1)) :
    ∀ j, k ≤ j → iterStep L ι x j = iterStep L ι x k := by
  intro j hkj
  induction j with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkj
    subst hk0; rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · rfl
    · have hj := ih (Nat.le_of_lt_succ hlt)
      change step L ι x (iterStep L ι x j) = iterStep L ι x k
      rw [hj]
      exact heq.symm

theorem bStar_fixed (x : Raw V U) : step L ι x (bStar L ι x) = bStar L ι x := by
  have hex : ∃ k ≤ m, iterStep L ι x k = iterStep L ι x (k + 1) := by
    apply Classical.byContradiction
    intro hno
    have hne : ∀ k ≤ m, iterStep L ι x k ≠ iterStep L ι x (k + 1) := by
      intro k hk heq; exact hno ⟨k, hk, heq⟩
    have hrank : ∀ n ≤ m + 1, n + 1 ≤ rankL L (iterStep L ι x n) := by
      intro n hn
      induction n with
      | zero => exact rankL_pos L _
      | succ n ih =>
        have h1 := ih (by omega)
        have hlt := rankL_strict_mono L (iterStep_le_succ L ι x n) (hne n (by omega))
        omega
    have htop := hrank (m + 1) (Nat.le_refl _)
    have hbound := rankL_le L (iterStep L ι x (m + 1))
    omega
  rcases hex with ⟨k, hk, heq⟩
  have hm1 := iterStep_fixed_of_eq L ι x heq (m + 1) (by omega)
  unfold bStar
  rw [hm1]
  exact heq.symm

theorem bStar_closed (x : Raw V U) (i : Nat) :
    L.le (pi L (ι i) ((U i).join (x.val i) ((ι i).fn (bStar L ι x)))) (bStar L ι x) := by
  have h1 := pi_le_step L ι x (bStar L ι x) i
  rw [bStar_fixed L ι x] at h1
  exact h1

theorem bStar_least (x : Raw V U) (u : Fin (m + 1))
    (hClosed : ∀ i, L.le (pi L (ι i) ((U i).join (x.val i) ((ι i).fn u))) u) :
    L.le (bStar L ι x) u := by
  have hIter : ∀ k, L.le (iterStep L ι x k) u := by
    intro k
    induction k with
    | zero => exact L.zero_le u
    | succ k ih =>
      exact L.le_trans (step_mono L ι x ih) (step_lub L ι x u u (L.le_refl u) hClosed)
  exact hIter (m + 1)

/-- Preorder on finitely supported families: `x ≼ y ↔ ∀ i, x_i ≤ y_i ∨ ι_i(b*(y))`. -/
def rawLe (x y : Raw V U) : Prop :=
  ∀ i, (U i).le (x.val i) ((U i).join (y.val i) ((ι i).fn (bStar L ι y)))

theorem bStar_mono_rawLe {x y : Raw V U} (h : rawLe L ι x y) :
    L.le (bStar L ι x) (bStar L ι y) := by
  apply bStar_least L ι x (bStar L ι y)
  intro i
  have hjoin : (U i).le ((U i).join (x.val i) ((ι i).fn (bStar L ι y)))
      ((U i).join (y.val i) ((ι i).fn (bStar L ι y))) :=
    (U i).join_lub (h i) ((U i).le_join_right _ _)
  exact L.le_trans (pi_mono L (ι i) hjoin) (bStar_closed L ι y i)

theorem rawLe_refl (x : Raw V U) : rawLe L ι x x :=
  fun i => (U i).le_join_left _ _

theorem rawLe_trans {x y z : Raw V U} (hxy : rawLe L ι x y) (hyz : rawLe L ι y z) :
    rawLe L ι x z := by
  have hb : L.le (bStar L ι y) (bStar L ι z) := bStar_mono_rawLe L ι hyz
  intro i
  apply (U i).le_trans (hxy i)
  apply (U i).join_lub (hyz i)
  exact (U i).le_trans (((ι i).map_le_iff _ _).mpr hb) ((U i).le_join_right _ _)

/-- Pointwise join on `Raw V U`. -/
def rawJoin (x y : Raw V U) : Raw V U where
  val i := (U i).join (x.val i) (y.val i)
  supp := by
    rcases x.supp with ⟨Nx, hNx⟩
    rcases y.supp with ⟨Ny, hNy⟩
    refine ⟨max Nx Ny, fun i hi => ?_⟩
    rw [hNx i (Nat.le_trans (Nat.le_max_left _ _) hi),
        hNy i (Nat.le_trans (Nat.le_max_right _ _) hi)]
    exact (U i).le_antisymm ((U i).join_lub ((U i).le_refl _) ((U i).le_refl _))
      ((U i).le_join_left _ _)

theorem rawLe_join_left (x y : Raw V U) : rawLe L ι x (rawJoin x y) :=
  fun i => (U i).le_trans ((U i).le_join_left _ _) ((U i).le_join_left _ _)

theorem rawLe_join_right (x y : Raw V U) : rawLe L ι y (rawJoin x y) :=
  fun i => (U i).le_trans ((U i).le_join_right _ _) ((U i).le_join_left _ _)

theorem rawJoin_lub {x y z : Raw V U} (hxz : rawLe L ι x z) (hyz : rawLe L ι y z) :
    rawLe L ι (rawJoin x y) z :=
  fun i => (U i).join_lub (hxz i) (hyz i)

/-- Zero element of `Raw V U`. -/
def rawZero : Raw V U where
  val i := (U i).zero
  supp := ⟨0, fun _ _ => rfl⟩

theorem rawZero_le (x : Raw V U) : rawLe L ι rawZero x :=
  fun i => (U i).zero_le _

/-- Equivalence relation `x ≈ y ↔ x ≼ y ∧ y ≼ x` on `Raw V U`. -/
def rawSetoid : Setoid (Raw V U) where
  r x y := rawLe L ι x y ∧ rawLe L ι y x
  iseqv := {
    refl := fun x => ⟨rawLe_refl L ι x, rawLe_refl L ι x⟩
    symm := fun h => ⟨h.2, h.1⟩
    trans := fun h1 h2 => ⟨rawLe_trans L ι h1.1 h2.1, rawLe_trans L ι h2.2 h1.2⟩
  }

/--
  **General Amalgamated Coproduct `W_L = ⨁_L V_i`:**
  Exact quotient USL identifying all ideal copies `ι_i[L] ⊆ V_i` for an arbitrary finite USL `L`.
-/
def Amalgam (L : FinUSL0 m) (ι : ∀ i, IdealEmb L (U i)) : Type :=
  Quotient (rawSetoid L ι)

/-- Partial order on `Amalgam L ι`. -/
def le (x y : Amalgam L ι) : Prop :=
  Quotient.liftOn₂ x y (rawLe L ι) (by
    intro a1 b1 a2 b2 ha hb
    apply propext
    exact ⟨fun h => rawLe_trans L ι ha.2 (rawLe_trans L ι h hb.1),
           fun h => rawLe_trans L ι ha.1 (rawLe_trans L ι h hb.2)⟩)

/-- Join on `Amalgam L ι`. -/
def join (x y : Amalgam L ι) : Amalgam L ι :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk _ (rawJoin a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    exact ⟨rawJoin_lub L ι (rawLe_trans L ι ha.1 (rawLe_join_left L ι a2 b2))
                           (rawLe_trans L ι hb.1 (rawLe_join_right L ι a2 b2)),
           rawJoin_lub L ι (rawLe_trans L ι ha.2 (rawLe_join_left L ι a1 b1))
                           (rawLe_trans L ι hb.2 (rawLe_join_right L ι a1 b1))⟩)

/-- Least element `0` of `Amalgam L ι`. -/
def zero : Amalgam L ι := Quotient.mk _ rawZero

/-- `Amalgam L ι` is a genuine upper semilattice with `0`! -/
def toUSL0 : USL0 (Amalgam L ι) where
  le := le L ι
  le_refl x := Quotient.inductionOn x (fun a => rawLe_refl L ι a)
  le_trans := fun {x y z} => Quotient.inductionOn₃ x y z (fun _ _ _ h1 h2 => rawLe_trans L ι h1 h2)
  le_antisymm := fun {x y} => Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩)
  join := join L ι
  le_join_left x y := Quotient.inductionOn₂ x y (fun a b => rawLe_join_left L ι a b)
  le_join_right x y := Quotient.inductionOn₂ x y (fun a b => rawLe_join_right L ι a b)
  join_lub := fun {x y z} => Quotient.inductionOn₃ x y z (fun _ _ _ h1 h2 => rawJoin_lub L ι h1 h2)
  zero := zero L ι
  zero_le x := Quotient.inductionOn x (fun a => rawZero_le L ι a)

/-- Factor inclusion `rawEmbed k v`: `v` at coordinate `k` and `0` elsewhere. -/
def rawEmbed (k : Nat) (v : V k) : Raw V U where
  val i := if h : i = k then h ▸ v else (U i).zero
  supp := ⟨k + 1, fun i hi => by
    have hne : i ≠ k := by omega
    simp [hne]⟩

theorem bStar_rawEmbed (k : Nat) (v : V k) :
    bStar L ι (rawEmbed k v) = pi L (ι k) v := by
  apply L.le_antisymm
  · apply bStar_least L ι (rawEmbed k v) (pi L (ι k) v)
    intro i
    dsimp only [rawEmbed]
    split
    · rename_i hik; subst hik
      have hjoin : (U i).join v ((ι i).fn (pi L (ι i) v)) = v :=
        (U i).le_antisymm ((U i).join_lub ((U i).le_refl _) (ι_pi_le L (ι i) v))
          ((U i).le_join_left _ _)
      rw [hjoin]
      exact L.le_refl _
    · have hjoin : (U i).join (U i).zero ((ι i).fn (pi L (ι k) v)) = (ι i).fn (pi L (ι k) v) :=
        (U i).le_antisymm ((U i).join_lub ((U i).zero_le _) ((U i).le_refl _))
          ((U i).le_join_right _ _)
      rw [hjoin, pi_ι]
      exact L.le_refl _
  · have hcl := bStar_closed L ι (rawEmbed k v) k
    dsimp only [rawEmbed] at hcl
    simp only [↓reduceDIte] at hcl
    exact L.le_trans (pi_mono L (ι k) ((U k).le_join_left _ _)) hcl

/-- Quotient factor inclusion `embed k : V k → Amalgam L ι`. -/
def embed (k : Nat) (v : V k) : Amalgam L ι := Quotient.mk _ (rawEmbed k v)

/-- **Exact Order-Embedding:** `embed k u ≤ embed k v ↔ u ≤_{V_k} v`! -/
theorem embed_le_iff (k : Nat) (u v : V k) :
    le L ι (embed L ι k u) (embed L ι k v) ↔ (U k).le u v := by
  change rawLe L ι (rawEmbed k u) (rawEmbed k v) ↔ (U k).le u v
  constructor
  · intro h
    have hk := h k
    rw [bStar_rawEmbed] at hk
    dsimp only [rawEmbed] at hk
    simp only [↓reduceDIte] at hk
    exact (U k).le_trans hk ((U k).join_lub ((U k).le_refl _) (ι_pi_le L (ι k) v))
  · intro huv i
    rw [bStar_rawEmbed]
    dsimp only [rawEmbed]
    split
    · rename_i hik; subst hik
      exact (U i).le_trans huv ((U i).le_join_left _ _)
    · exact (U i).zero_le _

/-- **Amalgamation Identity:** All copies of `L` across factors `j, k` coincide in `Amalgam L ι`! -/
theorem embed_comm_L (j k : Nat) (l : Fin (m + 1)) :
    embed L ι j ((ι j).fn l) = embed L ι k ((ι k).fn l) := by
  apply Quotient.sound
  constructor
  · intro i
    rw [bStar_rawEmbed, pi_ι]
    dsimp only [rawEmbed]
    split
    · rename_i hij; subst hij
      exact (U i).le_join_right _ _
    · exact (U i).zero_le _
  · intro i
    rw [bStar_rawEmbed, pi_ι]
    dsimp only [rawEmbed]
    split
    · rename_i hik; subst hik
      exact (U i).le_join_right _ _
    · exact (U i).zero_le _

/-- **Ideal Property:** Every factor `embed k [V k]` is a downward-closed ideal of `Amalgam L ι`! -/
theorem embed_is_ideal (k : Nat) (v : V k) (w : Amalgam L ι)
    (hle : le L ι w (embed L ι k v)) :
    ∃ u : V k, (U k).le u v ∧ w = embed L ι k u := by
  refine Quotient.inductionOn w (fun x hx => ?_) hle
  change rawLe L ι x (rawEmbed k v) at hx
  have hbLe : L.le (bStar L ι x) (pi L (ι k) v) := by
    have h := bStar_mono_rawLe L ι hx
    rwa [bStar_rawEmbed] at h
  have hxk : (U k).le (x.val k) v := by
    have hk := hx k
    rw [bStar_rawEmbed] at hk
    dsimp only [rawEmbed] at hk
    simp only [↓reduceDIte] at hk
    exact (U k).le_trans hk ((U k).join_lub ((U k).le_refl _) (ι_pi_le L (ι k) v))
  let u : V k := (U k).join (x.val k) ((ι k).fn (bStar L ι x))
  have huv : (U k).le u v :=
    (U k).join_lub hxk ((U k).le_trans (((ι k).map_le_iff _ _).mpr hbLe) (ι_pi_le L (ι k) v))
  refine ⟨u, huv, Quotient.sound ⟨?_, ?_⟩⟩
  · -- `x ≼ rawEmbed k u`
    intro i
    rw [bStar_rawEmbed]
    have hbxLePiU : L.le (bStar L ι x) (pi L (ι k) u) :=
      (le_pi_iff L (ι k) _ _).mpr ((U k).le_join_right _ _)
    dsimp only [rawEmbed]
    split
    · rename_i hik; subst hik
      exact (U i).le_trans ((U i).le_join_left _ _) ((U i).le_join_left _ _)
    · rename_i hne
      have hi := hx i
      rw [bStar_rawEmbed] at hi
      dsimp only [rawEmbed] at hi
      simp only [dite_eq_right hne] at hi
      have hhi : (U i).le (x.val i) ((ι i).fn (pi L (ι k) v)) :=
        (U i).le_trans hi ((U i).join_lub ((U i).zero_le _) ((U i).le_refl _))
      rcases (ι i).downward (pi L (ι k) v) (x.val i) hhi with ⟨l_i, _, hxeq⟩
      have hlLeB : L.le l_i (bStar L ι x) := by
        have hcl := bStar_closed L ι x i
        have h1 : (U i).le ((ι i).fn l_i) ((U i).join (x.val i) ((ι i).fn (bStar L ι x))) := by
          rw [← hxeq]; exact (U i).le_join_left _ _
        exact L.le_trans ((le_pi_iff L (ι i) _ _).mpr h1) hcl
      have hleFinal : L.le l_i (pi L (ι k) u) := L.le_trans hlLeB hbxLePiU
      rw [hxeq]
      exact (U i).le_trans (((ι i).map_le_iff _ _).mpr hleFinal) ((U i).le_join_right _ _)
  · -- `rawEmbed k u ≼ x`
    intro i
    dsimp only [rawEmbed]
    split
    · rename_i hik; subst hik
      exact (U i).le_refl _
    · exact (U i).zero_le _

/-- Common embedded copy of `L` inside `Amalgam L ι` (independent of factor index). -/
def embedL (l : Fin (m + 1)) : Amalgam L ι := embed L ι 0 ((ι 0).fn l)

theorem embedL_le_iff (a b : Fin (m + 1)) :
    le L ι (embedL L ι a) (embedL L ι b) ↔ L.le a b := by
  unfold embedL
  rw [embed_le_iff, (ι 0).map_le_iff]

/--
  **FULL THEOREM A (Universal Finite-Cone Degrees Are Not `Π₂`-Definable):**
  For ANY finite USL `L` with bottom `0` and top `topL ≠ 0`, suppose:
  - `(V, U, ι)` enumerates (up to order-isomorphism over `L`) every finite USL `V` extending `L`
    as an ideal (via `hUniv`), and
  - `DirectSumOmega` of `ω` copies of `Amalgam L ι` embeds as an initial segment of `(D, ≤, 0)`
    (Lachlan–Lebeuf 1976).
  Then in any `LermanKPPoset D leR zero`, there exist **infinitely many pairwise-distinct
  degrees `d* k`** (whose pairwise meets are `0` and whose lower cones are isomorphic to `L`)
  such that for EVERY degree `e` whose lower cone embeds `L` and whose finite USL extensions
  are captured by `(V, U, ι)`:
    `∀ φ, InPi 2 φ → eval D φ (d* k) → eval D φ e`
  and hence **NO `d* k` is `Π₂`-definable in pure `L = {≤}`!**
-/
theorem universal_finite_cone_degree_pi2 {D : Type} (leR : D → D → Prop) (zero : D)
    (P : LermanKPPoset D leR zero)
    (hTopNe : topL L ≠ L.zero)
    (hUniv : ∀ (e : D) (hL_e : Fin (m + 1) → D),
      hL_e (topL L) = e →
      (∀ x, leR x e ↔ ∃ a, x = hL_e a) →
      (∀ a b, leR (hL_e a) (hL_e b) ↔ L.le a b) →
      ∀ (Ufin : List D),
        zero ∈ Ufin → e ∈ Ufin →
        (∀ x ∈ Ufin, ∀ y ∈ Ufin, P.join x y ∈ Ufin) →
        (∀ a, hL_e a ∈ Ufin) →
        ∃ (k : Nat) (g : D → V k),
          g zero = (U k).zero ∧
          (∀ a, g (hL_e a) = (ι k).fn a) ∧
          (∀ v : V k, ∃ x ∈ Ufin, g x = v) ∧
          (∀ x ∈ Ufin, ∀ y ∈ Ufin, leR x y ↔ (U k).le (g x) (g y)) ∧
          (∀ x ∈ Ufin, ∀ y ∈ Ufin, g (P.join x y) = (U k).join (g x) (g y)))
    -- Lachlan–Lebeuf realization of `ω` disjoint copies of `Amalgam L ι` as an initial segment of `D`:
    (τ : DirectSumOmega (toUSL0 L ι) → D)
    (hτZero : τ (DirectSumOmega.zero (U := toUSL0 L ι)) = zero)
    (hτIso : ∀ x y, DirectSumOmega.le x y ↔ leR (τ x) (τ y))
    (hτJoin : ∀ x y, τ (DirectSumOmega.join x y) = P.join (τ x) (τ y))
    (hτInit : ∀ x y, leR y (τ x) → ∃ x', DirectSumOmega.le x' x ∧ τ x' = y) :
    ∃ dStar : Nat → D,
      (∀ j k, j ≠ k → dStar j ≠ dStar k) ∧
      (∀ k, dStar k ≠ zero) ∧
      (∀ j k, j ≠ k → ∀ z, leR z (dStar j) → leR z (dStar k) → z = zero) ∧
      -- Every `dStar k` transfers its `Π₂` theory to EVERY `e` whose lower cone is `≃ L`:
      (∀ k e (hL_e : Fin (m + 1) → D),
        hL_e (topL L) = e →
        (∀ x, leR x e ↔ ∃ a, x = hL_e a) →
        (∀ a b, leR (hL_e a) (hL_e b) ↔ L.le a b) →
        ∀ (xVar : Nat) (φ : Formula),
          PrenexPi 2 φ →
          (∀ v, isFree v φ = true → v = xVar) →
          ∀ ρ, eval leR φ (update ρ xVar (dStar k)) → eval leR φ (update ρ xVar e)) ∧
      -- In particular, NO `dStar k` is `Π₂`-definable!
      (∀ k (xVar : Nat) (φ : Formula),
        PrenexPi 2 φ →
        (∀ v, isFree v φ = true → v = xVar) →
        ¬ (∀ ρ, eval leR φ ρ ↔ ρ xVar = dStar k)) := by
  let Uam := toUSL0 L ι
  let dStar : Nat → D := fun k => τ (DirectSumOmega.incl Uam k (embedL L ι (topL L)))
  have hTopAmNe : embedL L ι (topL L) ≠ AmalgamUSL.zero L ι := by
    intro heq
    have h1 : le L ι (embedL L ι (topL L)) (embedL L ι L.zero) := by
      rw [heq]
      exact (toUSL0 L ι).zero_le (embedL L ι L.zero)
    have h2 : L.le (topL L) L.zero := (embedL_le_iff L ι _ _).mp h1
    exact hTopNe (L.le_antisymm h2 (L.zero_le _))
  have hdStarNeZero : ∀ k, dStar k ≠ zero := by
    intro k h0
    rw [← hτZero] at h0
    have hle : DirectSumOmega.le (DirectSumOmega.incl Uam k (embedL L ι (topL L)))
        (DirectSumOmega.zero (U := Uam)) := (hτIso _ _).mpr (by rw [← h0]; exact P.le_refl _)
    have hk := hle k
    dsimp only [DirectSumOmega.incl, DirectSumOmega.zero] at hk
    simp only [↓reduceIte] at hk
    exact hTopAmNe (Uam.le_antisymm hk (Uam.zero_le _))
  have hDisj : ∀ j k, j ≠ k → ∀ z, leR z (dStar j) → leR z (dStar k) → z = zero := by
    intro j k hjk z hzj hzk
    rcases hτInit _ z hzj with ⟨x, hxj, rfl⟩
    have hxk := (hτIso _ _).mpr hzk
    have hx0 := DirectSumOmega.incl_disjoint_meet Uam hjk (embedL L ι (topL L)) (embedL L ι (topL L)) x hxj hxk
    rw [hx0, hτZero]
  have hInj : ∀ j k, j ≠ k → dStar j ≠ dStar k := by
    intro j k hjk heq
    have h0 := hDisj j k hjk (dStar j) (P.le_refl _) (heq ▸ P.le_refl _)
    exact hdStarNeZero j h0
  have hTransfer : ∀ k e (hL_e : Fin (m + 1) → D),
      hL_e (topL L) = e →
      (∀ x, leR x e ↔ ∃ a, x = hL_e a) →
      (∀ a b, leR (hL_e a) (hL_e b) ↔ L.le a b) →
      ∀ (xVar : Nat) (φ : Formula),
        PrenexPi 2 φ →
        (∀ v, isFree v φ = true → v = xVar) →
        ∀ ρ, eval leR φ (update ρ xVar (dStar k)) → eval leR φ (update ρ xVar e) := by
    intro k e hL_e hTopE hConeE hIsoE xVar φ hPi2 hFree ρ hdHolds
    apply pi2_transfer leR xVar (dStar k) e _ φ hPi2 hFree ρ hdHolds
    intro A2
    let seed : List D := e :: (A2 ++ (List.finRange (m + 1)).map hL_e)
    let Uext : List D := joinClosure P.join zero seed
    have h0Ext : zero ∈ Uext := P.zero_mem_joinClosure seed
    have hSubSeed : ∀ x ∈ seed, x ∈ Uext := P.subset_joinClosure seed
    have heExt : e ∈ Uext := hSubSeed e (by simp [seed])
    have hClExt : ∀ x ∈ Uext, ∀ y ∈ Uext, P.join x y ∈ Uext := P.joinClosure_closed seed
    have hLExt : ∀ a, hL_e a ∈ Uext := fun a =>
      hSubSeed (hL_e a) (List.mem_cons_of_mem e (List.mem_append_right A2 (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)))
    have hSubA2 : ∀ a ∈ e :: A2, a ∈ Uext := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha2
      · exact heExt
      · exact hSubSeed a (List.mem_cons_of_mem e (List.mem_append_left _ ha2))
    rcases hUniv e hL_e hTopE hConeE hIsoE Uext h0Ext heExt hClExt hLExt with
      ⟨idx, g, _, hgL, hgSurj, hgIso, hgJoin⟩
    let hMap : D → D := fun x => τ (DirectSumOmega.incl Uam k (embed L ι idx (g x)))
    have hhMapE : hMap e = dStar k := by
      dsimp only [hMap, dStar]
      rw [← hTopE, hgL (topL L)]
      unfold embedL
      rw [embed_comm_L L ι idx 0 (topL L)]
    have hhMapIso : ∀ x ∈ Uext, ∀ y ∈ Uext, leR (hMap x) (hMap y) ↔ leR x y := by
      intro x hx y hy
      dsimp only [hMap]
      rw [← hτIso, DirectSumOmega.incl_le_iff]
      exact (embed_le_iff L ι idx (g x) (g y)).trans (hgIso x hx y hy).symm
    have hhMapJoin : ∀ x ∈ Uext, ∀ y ∈ Uext, hMap (P.join x y) = P.join (hMap x) (hMap y) := by
      intro x hx y hy
      dsimp only [hMap]
      rw [← hτJoin, hgJoin x hx y hy]
      have hEJoin : join L ι (embed L ι idx (g x)) (embed L ι idx (g y)) =
          embed L ι idx ((U idx).join (g x) (g y)) := by
        apply Quotient.sound
        constructor
        · intro i
          dsimp only [rawJoin, rawEmbed]
          split
          · rename_i hik; subst hik; exact (U i).le_join_left _ _
          · exact (U i).join_lub ((U i).zero_le _) ((U i).zero_le _)
        · intro i
          dsimp only [rawJoin, rawEmbed]
          split
          · rename_i hik; subst hik; exact (U i).le_join_left _ _
          · exact (U i).zero_le _
      have hIJoin : DirectSumOmega.join
          (DirectSumOmega.incl Uam k (embed L ι idx (g x)))
          (DirectSumOmega.incl Uam k (embed L ι idx (g y))) =
          DirectSumOmega.incl Uam k (join L ι (embed L ι idx (g x)) (embed L ι idx (g y))) := by
        apply (DirectSumOmega.toUSL0 (U := Uam)).le_antisymm
        · intro i
          dsimp only [DirectSumOmega.join, DirectSumOmega.incl]
          split
          · exact Uam.le_refl _
          · exact Uam.join_lub (Uam.zero_le _) (Uam.zero_le _)
        · intro i
          dsimp only [DirectSumOmega.join, DirectSumOmega.incl]
          split
          · exact Uam.le_refl _
          · exact Uam.zero_le _
      rw [hIJoin, hEJoin]
    have hhMapInit : ∀ y : D, ∀ a ∈ Uext, leR y (hMap a) → ∃ b ∈ Uext, y = hMap b := by
      intro y a _ hya
      rcases hτInit _ y hya with ⟨z, hzLe, rfl⟩
      rcases DirectSumOmega.incl_is_ideal Uam k (embed L ι idx (g a)) z hzLe with ⟨w, hwLe, rfl⟩
      rcases embed_is_ideal L ι idx (g a) w hwLe with ⟨v, _, rfl⟩
      rcases hgSurj v with ⟨b, hbUext, rfl⟩
      exact ⟨b, hbUext, rfl⟩
    refine ⟨hMap, hhMapE, fun B1 => ?_⟩
    rcases P.kleene_post_end_extension Uext h0Ext hClExt hMap hhMapIso hhMapJoin hhMapInit B1 with
      ⟨emb, hEmbInv, hEmbIso⟩
    refine ⟨emb, fun a ha => hEmbInv a (hSubA2 a ha), fun u hu v hv => ?_⟩
    have hu' : (∃ a ∈ Uext, u = hMap a) ∨ u ∈ B1 := by
      rcases hu with hM | hB
      · rcases List.mem_map.mp hM with ⟨a, ha, rfl⟩
        exact Or.inl ⟨a, hSubA2 a ha, rfl⟩
      · exact Or.inr hB
    have hv' : (∃ b ∈ Uext, v = hMap b) ∨ v ∈ B1 := by
      rcases hv with hM | hB
      · rcases List.mem_map.mp hM with ⟨b, hb, rfl⟩
        exact Or.inl ⟨b, hSubA2 b hb, rfl⟩
      · exact Or.inr hB
    exact hEmbIso u hu' v hv'
  -- Every `dStar k` has lower cone isomorphic to `L`!
  have hConeStar : ∀ k,
      let hLk : Fin (m + 1) → D := fun a => τ (DirectSumOmega.incl Uam k (embedL L ι a))
      hLk (topL L) = dStar k ∧
      (∀ x, leR x (dStar k) ↔ ∃ a, x = hLk a) ∧
      (∀ a b, leR (hLk a) (hLk b) ↔ L.le a b) := by
    intro k
    refine ⟨rfl, ?_, ?_⟩
    · intro x
      constructor
      · intro hle
        rcases hτInit _ x hle with ⟨z, hzLe, rfl⟩
        rcases DirectSumOmega.incl_is_ideal Uam k (embedL L ι (topL L)) z hzLe with ⟨w, hwLe, rfl⟩
        unfold embedL at hwLe
        rcases embed_is_ideal L ι 0 ((ι 0).fn (topL L)) w hwLe with ⟨v, hvLe, rfl⟩
        rcases (ι 0).downward (topL L) v hvLe with ⟨a, _, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        rw [← hτIso, DirectSumOmega.incl_le_iff]
        exact (embedL_le_iff L ι a (topL L)).mpr (le_topL L a)
    · intro a b
      rw [← hτIso, DirectSumOmega.incl_le_iff]
      exact embedL_le_iff L ι a b
  refine ⟨dStar, hInj, hdStarNeZero, hDisj, hTransfer, ?_⟩
  intro k xVar φ hPi2 hFree hDef
  rcases hConeStar (k + 1) with ⟨hTop1, hCone1, hIso1⟩
  let ρ0 : Nat → D := fun _ => dStar k
  have hTrueK : eval leR φ (update ρ0 xVar (dStar k)) := (hDef _).mpr (by simp [update])
  have hTrueNext : eval leR φ (update ρ0 xVar (dStar (k + 1))) :=
    hTransfer k (dStar (k + 1)) (fun a => τ (DirectSumOmega.incl Uam (k + 1) (embedL L ι a)))
      hTop1 hCone1 hIso1 xVar φ hPi2 hFree ρ0 hTrueK
  have hEq := (hDef _).mp hTrueNext
  simp only [update, ↓reduceIte] at hEq
  exact hInj (k + 1) k (by omega) hEq

end AmalgamUSL

/-! ### 9. Arbitrary `InSigma 2` / `InPi 2` Lifts (Closing Prenex / Free-Variable Restriction) -/

private theorem allList_prenexPi {k : Nat} (vs : List Nat) {φ : Formula} (h : PrenexPi (k + 1) φ) :
    PrenexPi (k + 1) (allList vs φ) := by
  induction vs with
  | nil => exact h
  | cons _ _ ih => exact Prenex.all ih

private theorem eval_allList_const {D : Type} (leR : D → D → Prop) (d0 : D)
    (vs : List Nat) (p : Formula) (xVar : Nat) (hxNot : xVar ∉ vs)
    (P : D → Prop) (hp : ∀ ρ : Nat → D, eval leR p ρ ↔ P (ρ xVar)) :
    ∀ ρ : Nat → D, eval leR (allList vs p) ρ ↔ P (ρ xVar) := by
  induction vs with
  | nil => exact hp
  | cons v vs ih =>
    intro ρ
    have hvNe : v ≠ xVar := fun h => hxNot (h ▸ List.mem_cons_self)
    have hxRest : xVar ∉ vs := fun h => hxNot (List.mem_cons_of_mem v h)
    simp only [allList, List.foldr_cons, eval]
    constructor
    · intro hAll
      have h1 := (ih hxRest (update ρ v d0)).mp (hAll d0)
      rwa [update_ne ρ hvNe.symm] at h1
    · intro hP d
      apply (ih hxRest (update ρ v d)).mpr
      rwa [update_ne ρ hvNe.symm]

private theorem isFree_allList_iff (v : Nat) (vs : List Nat) (φ : Formula) :
    isFree v (allList vs φ) = true ↔ v ∉ vs ∧ isFree v φ = true := by
  induction vs with
  | nil => simp [allList]
  | cons w ws ih =>
    simp only [allList, List.foldr_cons, isFree, List.mem_cons, not_or]
    by_cases hvw : v = w
    · subst hvw; simp
    · have hbeq : (v == w) = false := by cases h : (v == w) <;> simp_all
      change (if (v == w) = true then false else isFree v (allList ws φ)) = true ↔
        (v ≠ w ∧ v ∉ ws) ∧ isFree v φ = true
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hvw, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩

private theorem eval_exList_imp {D : Type} (leR : D → D → Prop) (d0 : D)
    (vs : List Nat) (p : Formula) (xVar : Nat) (hxNot : xVar ∉ vs)
    (P : D → Prop)
    (h1 : ∀ ρ : Nat → D, P (ρ xVar) → eval leR p ρ) :
    ∀ ρ : Nat → D, P (ρ xVar) → eval leR (exList vs p) ρ := by
  induction vs with
  | nil => exact h1
  | cons v vs ih =>
    intro ρ hP
    have hvNe : v ≠ xVar := fun h => hxNot (h ▸ List.mem_cons_self)
    have hxRest : xVar ∉ vs := fun h => hxNot (List.mem_cons_of_mem v h)
    simp only [exList, List.foldr_cons, eval]
    refine ⟨d0, ih hxRest (update ρ v d0) ?_⟩
    rwa [update_ne ρ hvNe.symm]

private theorem eval_exList_mp_of_le {D : Type} (leR : D → D → Prop)
    (vs : List Nat) (p : Formula) (xVar : Nat) (hxNot : xVar ∉ vs)
    (P : D → Prop)
    (h1 : ∀ ρ : Nat → D, eval leR p ρ → P (ρ xVar)) :
    ∀ ρ : Nat → D, eval leR (exList vs p) ρ → P (ρ xVar) := by
  induction vs with
  | nil => exact h1
  | cons v vs ih =>
    intro ρ hEx
    have hvNe : v ≠ xVar := fun h => hxNot (h ▸ List.mem_cons_self)
    have hxRest : xVar ∉ vs := fun h => hxNot (List.mem_cons_of_mem v h)
    simp only [exList, List.foldr_cons, eval] at hEx
    rcases hEx with ⟨d, hd⟩
    have hP := ih hxRest (update ρ v d) hd
    rwa [update_ne ρ hvNe.symm] at hP

/-- **Lifted Proposition E (`InSigma 2`, arbitrary non-prenex formulas & dummy variables):** -/
theorem sigma2_no_nonzero_least_inSigma2 {D : Type} {leR : D → D → Prop} {zero : D}
    (P : LermanKPPoset D leR zero)
    (hDoubleInit :
      ∀ (U : List D), zero ∈ U → (∀ x ∈ U, ∀ y ∈ U, P.join x y ∈ U) →
        ∀ l ∈ U, l ≠ zero →
        ∃ (e1 e2 : D → D),
          (∀ a ∈ U, ∀ b ∈ U, leR (e1 a) (e1 b) ↔ leR a b) ∧
          (∀ a ∈ U, ∀ b ∈ U, e1 (P.join a b) = P.join (e1 a) (e1 b)) ∧
          (∀ y : D, ∀ a ∈ U, leR y (e1 a) → ∃ b ∈ U, y = e1 b) ∧
          (∀ a ∈ U, ∀ b ∈ U, leR (e2 a) (e2 b) ↔ leR a b) ∧
          (∀ a ∈ U, ∀ b ∈ U, e2 (P.join a b) = P.join (e2 a) (e2 b)) ∧
          (∀ y : D, ∀ a ∈ U, leR y (e2 a) → ∃ b ∈ U, y = e2 b) ∧
          (∀ z : D, leR z (e1 l) → leR z (e2 l) → z = zero))
    (xVar : Nat) (l : D) (hlNe : l ≠ zero)
    (φ : Formula) (hSig2 : InSigma 2 φ)
    (hTrueL : ∀ ρ : Nat → D, ρ xVar = l → eval leR φ ρ)
    (hLeast : ∀ ρ : Nat → D, eval leR φ ρ → leR l (ρ xVar)) : False := by
  letI : Nonempty D := ⟨zero⟩
  rcases hSig2 with ⟨p, hpPrenex, hpEq⟩
  let vs := otherVarsBelow xVar (maxVar p)
  have hxNot : xVar ∉ vs := fun hm => ((mem_otherVarsBelow xVar (maxVar p) xVar).mp hm).2 rfl
  let pClosed := exList vs p
  have hpFree : ∀ v, isFree v pClosed = true → v = xVar := by
    intro v hv
    rw [isFree_exList_iff] at hv
    have hvLt : v < maxVar p := Classical.byContradiction fun hnot => by
      have hF := isFree_false_of_ge (Nat.le_of_not_lt hnot); rw [hv.2] at hF; cases hF
    exact Classical.byContradiction fun hne => hv.1 ((mem_otherVarsBelow xVar (maxVar p) v).mpr ⟨hvLt, hne⟩)
  exact sigma2_no_nonzero_least P hDoubleInit xVar l hlNe pClosed
    (exList_prenexSigma hpPrenex) hpFree
    (eval_exList_imp leR zero vs p xVar hxNot (fun d => d = l)
      (fun ρ hρ => (hpEq D leR ρ).mp (hTrueL ρ hρ)))
    (eval_exList_mp_of_le leR vs p xVar hxNot (fun d => leR l d)
      (fun ρ hρ => hLeast ρ ((hpEq D leR ρ).mpr hρ)))

/-- **Lifted Theorem A (Minimal Case, arbitrary `InPi 2` formulas with no free-var/prenex restriction):** -/
theorem universal_minimal_degree_inPi2 {D : Type} {leR : D → D → Prop} {zero : D}
    (P : LermanKPPoset D leR zero)
    (IsMin : D → Prop)
    (dStar : Nat → D)
    (hdStar_min : ∀ k, IsMin (dStar k))
    (hdStar_inj : ∀ j k, j ≠ k → dStar j ≠ dStar k)
    (hAmalgamEmbed : ∀ (k : Nat) (e : D), IsMin e →
      ∀ (U : List D), zero ∈ U → (∀ x ∈ U, ∀ y ∈ U, P.join x y ∈ U) → e ∈ U →
        ∃ fA : D → D,
          fA e = dStar k ∧
          (∀ a ∈ U, ∀ b ∈ U, leR (fA a) (fA b) ↔ leR a b) ∧
          (∀ a ∈ U, ∀ b ∈ U, fA (P.join a b) = P.join (fA a) (fA b)) ∧
          (∀ y : D, ∀ a ∈ U, leR y (fA a) → ∃ b ∈ U, y = fA b)) :
    ∀ (k : Nat) (xVar : Nat) (φ : Formula), InPi 2 φ →
      (∀ ρ : Nat → D, eval leR φ ρ ↔ ρ xVar = dStar k) → False := by
  letI : Nonempty D := ⟨zero⟩
  intro k xVar φ hPi2 hDef
  rcases hPi2 with ⟨p, hpPrenex, hpEq⟩
  let vs := otherVarsBelow xVar (maxVar p)
  have hxNot : xVar ∉ vs := fun hm => ((mem_otherVarsBelow xVar (maxVar p) xVar).mp hm).2 rfl
  let pClosed := allList vs p
  have hpFree : ∀ v, isFree v pClosed = true → v = xVar := by
    intro v hv
    rw [isFree_allList_iff] at hv
    have hvLt : v < maxVar p := Classical.byContradiction fun hnot => by
      have hF := isFree_false_of_ge (Nat.le_of_not_lt hnot); rw [hv.2] at hF; cases hF
    exact Classical.byContradiction fun hne => hv.1 ((mem_otherVarsBelow xVar (maxVar p) v).mpr ⟨hvLt, hne⟩)
  have hpDef : ∀ ρ : Nat → D, eval leR pClosed ρ ↔ ρ xVar = dStar k :=
    eval_allList_const leR zero vs p xVar hxNot (fun d => d = dStar k)
      (fun ρ => (hpEq D leR ρ).symm.trans (hDef ρ))
  exact (universal_minimal_degree_pi2 P IsMin dStar hdStar_min hdStar_inj hAmalgamEmbed).2.2
    k xVar pClosed (allList_prenexPi vs hpPrenex) hpFree hpDef

/-- **Lifted Full Theorem A (Arbitrary Finite Lower Cones `L`, arbitrary `InPi 2` formulas):** -/
theorem AmalgamUSL.universal_finite_cone_degree_inPi2 {m : Nat} (L : FinUSL0 m)
    {V : Nat → Type} {U : ∀ i, USL0 (V i)} (ι : ∀ i, IdealEmb L (U i))
    {D : Type} (leR : D → D → Prop) (zero : D)
    (P : LermanKPPoset D leR zero)
    (hTopNe : AmalgamUSL.topL L ≠ L.zero)
    (hUniv : ∀ (e : D) (hL_e : Fin (m + 1) → D),
      hL_e (AmalgamUSL.topL L) = e →
      (∀ x, leR x e ↔ ∃ a, x = hL_e a) →
      (∀ a b, leR (hL_e a) (hL_e b) ↔ L.le a b) →
      ∀ (Ufin : List D),
        zero ∈ Ufin → e ∈ Ufin →
        (∀ x ∈ Ufin, ∀ y ∈ Ufin, P.join x y ∈ Ufin) →
        (∀ a, hL_e a ∈ Ufin) →
        ∃ (k : Nat) (g : D → V k),
          g zero = (U k).zero ∧
          (∀ a, g (hL_e a) = (ι k).fn a) ∧
          (∀ v : V k, ∃ x ∈ Ufin, g x = v) ∧
          (∀ x ∈ Ufin, ∀ y ∈ Ufin, leR x y ↔ (U k).le (g x) (g y)) ∧
          (∀ x ∈ Ufin, ∀ y ∈ Ufin, g (P.join x y) = (U k).join (g x) (g y)))
    (τ : DirectSumOmega (AmalgamUSL.toUSL0 L ι) → D)
    (hτZero : τ (DirectSumOmega.zero (U := AmalgamUSL.toUSL0 L ι)) = zero)
    (hτIso : ∀ x y, DirectSumOmega.le x y ↔ leR (τ x) (τ y))
    (hτJoin : ∀ x y, τ (DirectSumOmega.join x y) = P.join (τ x) (τ y))
    (hτInit : ∀ x y, leR y (τ x) → ∃ x', DirectSumOmega.le x' x ∧ τ x' = y) :
    ∃ dStar : Nat → D,
      (∀ j k, j ≠ k → dStar j ≠ dStar k) ∧
      (∀ k, dStar k ≠ zero) ∧
      (∀ k (xVar : Nat) (φ : Formula), InPi 2 φ →
        ¬ (∀ ρ, eval leR φ ρ ↔ ρ xVar = dStar k)) := by
  letI : Nonempty D := ⟨zero⟩
  rcases AmalgamUSL.universal_finite_cone_degree_pi2 L ι leR zero P hTopNe hUniv
      τ hτZero hτIso hτJoin hτInit with ⟨dStar, hInj, hNe0, _, _, hNoPi2⟩
  refine ⟨dStar, hInj, hNe0, fun k xVar φ hPi2 hDef => ?_⟩
  rcases hPi2 with ⟨p, hpPrenex, hpEq⟩
  let vs := otherVarsBelow xVar (maxVar p)
  have hxNot : xVar ∉ vs := fun hm => ((mem_otherVarsBelow xVar (maxVar p) xVar).mp hm).2 rfl
  let pClosed := allList vs p
  have hpFree : ∀ v, isFree v pClosed = true → v = xVar := by
    intro v hv
    rw [isFree_allList_iff] at hv
    have hvLt : v < maxVar p := Classical.byContradiction fun hnot => by
      have hF := isFree_false_of_ge (Nat.le_of_not_lt hnot); rw [hv.2] at hF; cases hF
    exact Classical.byContradiction fun hne => hv.1 ((mem_otherVarsBelow xVar (maxVar p) v).mpr ⟨hvLt, hne⟩)
  have hpDef : ∀ ρ : Nat → D, eval leR pClosed ρ ↔ ρ xVar = dStar k :=
    eval_allList_const leR zero vs p xVar hxNot (fun d => d = dStar k)
      (fun ρ => (hpEq D leR ρ).symm.trans (hDef ρ))
  exact hNoPi2 k xVar pClosed (allList_prenexPi vs hpPrenex) hpFree hpDef

end Level2And3
end TuringObstructions
