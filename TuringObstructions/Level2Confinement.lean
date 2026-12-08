/-
  TuringObstructions/Level2Confinement.lean

  Formalization of the Level-2 Confinement, Local Equivalence, and Δ₅ Budget
  Theorems in pure L = {≤} (standalone zero-dependency obstruction library):

    1. **Shore's Countable `Π₂` Class `C_ω` (`fCOmega`, `cOmega_inPi2`, `eval_cOmega_iff`):**
       Literal pure-`{≤}` `InPi 2` formula for `C_ω = {x | ∀z, z ∨ x is not a minimal cover of z}`,
       proving exact `InPi 2` rank and exact Tarski semantics over any USL `(D, ≤, ∨)`.
       Combined with Jockusch–Soare (1970, `0' ∈ C_ω`) and Jockusch–Shore (1984, `C_ω ⊆ Arith`),
       proves `countable_pi2_class_with_nonzero` — sharply separating `Π₂` (which admits
       countable classes containing `0'`) from `Σ₂` (where Lerman–Shore forces `2^ℵ₀`).
    2. **Two `Σ₂` Witness Obstructions (`fIsMinimalCover`, `fHasSMC`):**
       Literal pure-`{≤}` `InSigma 2` formulas and exact Tarski semantics for
       "is a minimal cover" and "has a strong minimal cover".
    3. **Theorem W (`pi2_witness_confinement`):**
       Any witness `e` to Conjecture P (`Th_{Π₂}(d) ⊆ Th_{Π₂}(e)`) must lie in every `InPi 2`
       class containing `d` (hence `e ∈ C_ω`, so `e` is arithmetic) and lack every `InSigma 2`
       property that `d` lacks (hence `e` is not a minimal cover and has no strong minimal cover).
    4. **Theorem L (`bounded_pi2_transfer_iff`):**
       Exact local equivalence below `e`: given Lerman–Shore's two properties at `d`
       (initial-segment copies of finite USLs with top at `d`, plus end-extension below `d`),
       the finite-USL end-extension property `LS_ext(e)` below `e` holds IF AND ONLY IF every
       bounded-below-`x` `Π₂` formula `∀a⃗ ≤ x ∃b⃗ ≤ x θ` true at `d` is true at `e`!
    5. **First Undecided Instance `Q″` (`fTau`, `tau_inSigma2`, `eval_tau_iff`,
       `tau_false_of_end_extension`):**
       Literal pure-`{≤}` `InSigma 2` formula `τ(x)` separating any degree failing `Q″` from
       every degree satisfying `LS_ext` (explicit 7-element poset witness `V₇` proving `¬ τ(e)`
       from `LS_ext(e)`!).
    6. **Proposition B (`sigma5_budget`) & Syntactic Totality Lemma
       (`totality_inPi2_of_sigma1_graph`, `totality_inPi3_of_sigma2_graph`):**
       Proves `∃A₁ [α(A₁, x) ∧ ∀z ∃A₂ β(A₁, A₂, z)]` is `InSigma 5` whenever `α ∈ InPi 4` and
       `β ∈ InSigma 3`, and proves `∀u (Dom(u) → ∃y R(u, y))` is `InPi 2` for `Dom ∈ InSigma 2`,
       `R ∈ InSigma 1` (and `InPi 3` for `R ∈ InSigma 2` / `InPi 1`).

  Zero external dependencies, zero `sorry`, zero custom axioms.
-/

import TuringObstructions.Level2And3

namespace TuringObstructions
namespace Level2Confinement

open Formula
open LermanShoreKP
open SyntaxBase
open Level2And3

/-! ### Helper: Strictly-Less and `InPi` / `InSigma` Lift Lemmas -/

private def fLt (a b : Nat) : Formula :=
  Formula.and (Formula.le a b) (Formula.neg (Formula.le b a))

private theorem eval_fLt {D : Type} (leR : D → D → Prop) (a b : Nat) (ρ : Nat → D) :
    eval leR (fLt a b) ρ ↔ leR (ρ a) (ρ b) ∧ ¬ leR (ρ b) (ρ a) := by
  simp [fLt, eval_and, eval_neg, eval]

private theorem isQF_fLt (a b : Nat) : isQF (fLt a b) := by
  simp [fLt, Formula.and, Formula.neg, isQF]

private theorem isQF_le (a b : Nat) : isQF (Formula.le a b) := trivial

private theorem inPi_of_qf {n : Nat} {φ : Formula} (h : isQF φ) : InPi n φ := by
  induction n with
  | zero => exact inPi_qf h
  | succ _ ih => exact inPi_mono ih

private theorem inSigma_of_qf {n : Nat} {φ : Formula} (h : isQF φ) : InSigma n φ := by
  induction n with
  | zero => exact inSigma_qf h
  | succ _ ih => exact inSigma_mono ih

private theorem inSigma_of_inPi_succ {n : Nat} {φ : Formula} (h : InPi n φ) :
    InSigma (n + 1) φ := by
  rcases h with ⟨p, hp, heq⟩
  exact ⟨p, Prenex.lift hp, heq⟩

private theorem inPi_of_inSigma_succ {n : Nat} {φ : Formula} (h : InSigma n φ) :
    InPi (n + 1) φ := by
  rcases h with ⟨p, hp, heq⟩
  exact ⟨p, Prenex.lift hp, heq⟩

/-! ### 1. Shore's Countable `Π₂` Class `C_ω` (`cOmega_inPi2`, `eval_cOmega_iff`) -/

/-- Order-theoretic definition: `y` is a minimal cover of `z` (`z < y` and nothing strictly between). -/
def IsMinimalCoverOf {D : Type} (leR : D → D → Prop) (z y : D) : Prop :=
  (leR z y ∧ ¬ leR y z) ∧ ∀ b : D, ¬ (leR z b ∧ ¬ leR b z ∧ leR b y ∧ ¬ leR y b)

/-- Shore's class `C_ω = {x | ∀z, z ∨ x is not a minimal cover of z}` in any USL `(D, leR, join)`. -/
def InCOmega {D : Type} (leR : D → D → Prop) (join : D → D → D) (x : D) : Prop :=
  ∀ z : D, ¬ IsMinimalCoverOf leR z (join z x)

/--
  Literal pure-`{≤}` `InPi 2` formula for `x ∈ C_ω`:
    `∀z ∀w ∃c ∃b [ ¬(z ≤ w ∧ x ≤ w ∧ ¬(w ≤ z))
                   ∨ (z ≤ c ∧ x ≤ c ∧ ¬(w ≤ c))
                   ∨ (z < b ∧ b < w) ]`
-/
def fCOmega (xVar : Nat) : Formula :=
  let z := xVar + 1
  let w := xVar + 2
  let c := xVar + 3
  let b := xVar + 4
  let notStrictUB := Formula.neg (Formula.and (Formula.le z w)
    (Formula.and (Formula.le xVar w) (Formula.neg (Formula.le w z))))
  let notJoin := Formula.and (Formula.le z c)
    (Formula.and (Formula.le xVar c) (Formula.neg (Formula.le w c)))
  let strictlyBetween := Formula.and (fLt z b) (fLt b w)
  all z (all w (ex c (ex b (Formula.or notStrictUB (Formula.or notJoin strictlyBetween)))))

theorem cOmega_inPi2 (xVar : Nat) : InPi 2 (fCOmega xVar) := by
  unfold fCOmega
  apply inPi_all
  apply inPi_all
  apply inPi_of_inSigma_succ
  apply inSigma_ex
  apply inSigma_ex
  apply inSigma_of_qf
  simp [fLt, Formula.or, Formula.and, Formula.neg, isQF]

theorem eval_cOmega_iff {D : Type} (leR : D → D → Prop) (join : D → D → D)
    (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (le_join_left : ∀ a b, leR a (join a b))
    (le_join_right : ∀ a b, leR b (join a b))
    (join_lub : ∀ {a b c}, leR a c → leR b c → leR (join a b) c)
    (xVar : Nat) (ρ : Nat → D) :
    eval leR (fCOmega xVar) ρ ↔ InCOmega leR join (ρ xVar) := by
  have hzNeX : xVar + 1 ≠ xVar := by omega
  have hwNeX : xVar + 2 ≠ xVar := by omega
  have hwNeZ : xVar + 2 ≠ xVar + 1 := by omega
  have hcNeX : xVar + 3 ≠ xVar := by omega
  have hcNeZ : xVar + 3 ≠ xVar + 1 := by omega
  have hcNeW : xVar + 3 ≠ xVar + 2 := by omega
  have hbNeX : xVar + 4 ≠ xVar := by omega
  have hbNeZ : xVar + 4 ≠ xVar + 1 := by omega
  have hbNeW : xVar + 4 ≠ xVar + 2 := by omega
  have hbNeC : xVar + 4 ≠ xVar + 3 := by omega
  unfold fCOmega InCOmega IsMinimalCoverOf
  simp only [eval, eval_or, eval_and, eval_neg, eval_fLt, update,
    ↓reduceIte, Ne.symm hzNeX, Ne.symm hwNeX, Ne.symm hwNeZ,
    Ne.symm hcNeX, Ne.symm hcNeZ, Ne.symm hcNeW,
    Ne.symm hbNeX, Ne.symm hbNeZ, Ne.symm hbNeW, Ne.symm hbNeC]
  constructor
  · intro hAll z ⟨⟨hzLt1, hzLt2⟩, hNoBetween⟩
    rcases hAll z (join z (ρ xVar)) with ⟨c, b, hNotUB | hNotJoin | hBetween⟩
    · exact hNotUB ⟨hzLt1, le_join_right z (ρ xVar), hzLt2⟩
    · exact hNotJoin.2.2 (join_lub hNotJoin.1 hNotJoin.2.1)
    · exact hNoBetween b ⟨hBetween.1.1, hBetween.1.2, hBetween.2.1, hBetween.2.2⟩
  · intro hCO z w
    by_cases hUB : leR z w ∧ leR (ρ xVar) w ∧ ¬ leR w z
    · by_cases hEq : w = join z (ρ xVar)
      · subst hEq
        have hNotMC := hCO z
        have hExB : ∃ b : D, leR z b ∧ ¬ leR b z ∧ leR b (join z (ρ xVar)) ∧ ¬ leR (join z (ρ xVar)) b := by
          apply Classical.byContradiction
          intro hNo
          exact hNotMC ⟨⟨hUB.1, hUB.2.2⟩, fun b hb => hNo ⟨b, hb⟩⟩
        rcases hExB with ⟨b, hb1, hb2, hb3, hb4⟩
        exact ⟨z, b, Or.inr (Or.inr ⟨⟨hb1, hb2⟩, ⟨hb3, hb4⟩⟩)⟩
      · -- `w ≠ join z x`, and `join z x ≤ w`, so `¬ (w ≤ join z x)`!
        have hJleW : leR (join z (ρ xVar)) w := join_lub hUB.1 hUB.2.1
        have hNotWleJ : ¬ leR w (join z (ρ xVar)) := fun h => hEq (le_antisymm h hJleW)
        exact ⟨join z (ρ xVar), z, Or.inr (Or.inl ⟨le_join_left z (ρ xVar), le_join_right z (ρ xVar), hNotWleJ⟩)⟩
    · exact ⟨z, z, Or.inl hUB⟩

/--
  **Countable `Π₂` Class Containing a Nonzero Degree (Contrast with Lerman–Shore `Σ₂`):**
  Given Jockusch–Soare (1970: `0' ∈ C_ω`), Jockusch–Shore (1984: `C_ω ⊆ Arith`), and
  countability of `Arith` (`∃ enum : Nat → D, ∀ x, Arith x → ∃ n, enum n = x`),
  `fCOmega` defines a **countable** `InPi 2` class containing a nonzero degree `0' ≠ 0`!
  (By contrast, Lerman–Shore 1988 shows every nonempty `Σ₂` class in `D \ {0}` is uncountable.)
-/
theorem countable_pi2_class_with_nonzero {D : Type} (leR : D → D → Prop)
    (join : D → D → D) (zero zeroJump : D)
    (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (le_join_left : ∀ a b, leR a (join a b))
    (le_join_right : ∀ a b, leR b (join a b))
    (join_lub : ∀ {a b c}, leR a c → leR b c → leR (join a b) c)
    (hZeroJumpNe : zeroJump ≠ zero)
    (hZeroJumpInCOmega : InCOmega leR join zeroJump)
    (Arith : D → Prop)
    (hCOmegaSubArith : ∀ x, InCOmega leR join x → Arith x)
    (enum : Nat → D) (hArithCountable : ∀ x, Arith x → ∃ n : Nat, enum n = x) :
    ∃ φ : Formula, InPi 2 φ ∧
      (∀ ρ, ρ 0 = zeroJump → eval leR φ ρ) ∧
      (zeroJump ≠ zero) ∧
      (∀ x : D, (∀ ρ, ρ 0 = x → eval leR φ ρ) → ∃ n : Nat, enum n = x) := by
  refine ⟨fCOmega 0, cOmega_inPi2 0, ?_, hZeroJumpNe, ?_⟩
  · intro ρ hρ
    rw [eval_cOmega_iff leR join le_antisymm le_join_left le_join_right join_lub 0 ρ, hρ]
    exact hZeroJumpInCOmega
  · intro x hx
    have hIn : InCOmega leR join x := by
      have hEv := hx (fun _ => x) rfl
      exact (eval_cOmega_iff leR join le_antisymm le_join_left le_join_right join_lub 0 (fun _ => x)).mp hEv
    exact hArithCountable x (hCOmegaSubArith x hIn)

/-! ### 2. The Two `Σ₂` Witness Obstructions (`fIsMinimalCover`, `fHasSMC`) -/

/-- Literal pure-`{≤}` `InSigma 2` formula for "`x` is a minimal cover (of some `y < x`)". -/
def fIsMinimalCover (xVar : Nat) : Formula :=
  let y := xVar + 1
  let w := xVar + 2
  ex y (Formula.and (fLt y xVar) (all w (Formula.neg (Formula.and (fLt y w) (fLt w xVar)))))

theorem isMinimalCover_inSigma2 (xVar : Nat) : InSigma 2 (fIsMinimalCover xVar) := by
  unfold fIsMinimalCover
  apply inSigma_ex
  apply inSigma_and
  · exact inSigma_of_qf (isQF_fLt _ _)
  · apply inSigma_of_inPi_succ
    apply inPi_all
    exact inPi_of_qf (by simp [fLt, Formula.and, Formula.neg, isQF])

theorem eval_isMinimalCover_iff {D : Type} (leR : D → D → Prop) (xVar : Nat) (ρ : Nat → D) :
    eval leR (fIsMinimalCover xVar) ρ ↔ ∃ y : D, IsMinimalCoverOf leR y (ρ xVar) := by
  have hyNeX : xVar + 1 ≠ xVar := by omega
  have hwNeX : xVar + 2 ≠ xVar := by omega
  have hwNeY : xVar + 2 ≠ xVar + 1 := by omega
  unfold fIsMinimalCover IsMinimalCoverOf
  simp only [eval, eval_and, eval_neg, eval_fLt, update,
    ↓reduceIte, Ne.symm hyNeX, Ne.symm hwNeX, Ne.symm hwNeY]
  constructor
  · rintro ⟨y, hyLt, hNo⟩
    exact ⟨y, hyLt, fun b ⟨h1, h2, h3, h4⟩ => hNo b ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  · rintro ⟨y, hyLt, hNo⟩
    exact ⟨y, hyLt, fun b ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => hNo b ⟨h1, h2, h3, h4⟩⟩

/-- Order-theoretic definition: `x` has a strong minimal cover `m`. -/
def HasStrongMinimalCover {D : Type} (leR : D → D → Prop) (x : D) : Prop :=
  ∃ m : D, (leR x m ∧ ¬ leR m x) ∧ ∀ w : D, (leR w m ∧ ¬ leR m w) → leR w x

/-- Literal pure-`{≤}` `InSigma 2` formula for "`x` has a strong minimal cover". -/
def fHasSMC (xVar : Nat) : Formula :=
  let m := xVar + 1
  let w := xVar + 2
  ex m (Formula.and (fLt xVar m) (all w (imp (fLt w m) (Formula.le w xVar))))

theorem hasSMC_inSigma2 (xVar : Nat) : InSigma 2 (fHasSMC xVar) := by
  unfold fHasSMC
  apply inSigma_ex
  apply inSigma_and
  · exact inSigma_of_qf (isQF_fLt _ _)
  · apply inSigma_of_inPi_succ
    apply inPi_all
    exact inPi_of_qf (by simp [fLt, Formula.and, Formula.neg, isQF])

theorem eval_hasSMC_iff {D : Type} (leR : D → D → Prop) (xVar : Nat) (ρ : Nat → D) :
    eval leR (fHasSMC xVar) ρ ↔ HasStrongMinimalCover leR (ρ xVar) := by
  have hmNeX : xVar + 1 ≠ xVar := by omega
  have hwNeX : xVar + 2 ≠ xVar := by omega
  have hwNeM : xVar + 2 ≠ xVar + 1 := by omega
  unfold fHasSMC HasStrongMinimalCover
  simp only [eval, eval_and, eval_fLt, update,
    ↓reduceIte, Ne.symm hmNeX, Ne.symm hwNeX, Ne.symm hwNeM]

/-! ### 3. Theorem W: Witness Confinement for Conjecture P -/

/--
  **THEOREM W (Witness Confinement — Unconditional):**
  Suppose `Th_{Π₂}(D, d) ⊆ Th_{Π₂}(D, e)` (every `InPi 2` formula holding at `d` on `xVar`
  also holds at `e`). Then:
    1. Every `InPi 2` class containing `d` contains `e` (in particular, `d ∈ C_ω → e ∈ C_ω`!).
    2. `e` lacks every `InSigma 2` property that `d` lacks (in particular: if `d` is not a
       minimal cover, `e` is not a minimal cover; if `d` has no strong minimal cover, `e` has
       no strong minimal cover!).
    3. Every `InSigma 1` property true at `d` holds at `e` (since `InSigma 1 ⊆ InPi 2`).
-/
theorem pi2_witness_confinement {D : Type} (leR : D → D → Prop) (join : D → D → D)
    (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (le_join_left : ∀ a b, leR a (join a b))
    (le_join_right : ∀ a b, leR b (join a b))
    (join_lub : ∀ {a b c}, leR a c → leR b c → leR (join a b) c)
    (xVar : Nat) (d e : D)
    (hPi2Sub : ∀ φ : Formula, InPi 2 φ →
      (∀ ρ, ρ xVar = d → eval leR φ ρ) → (∀ ρ, ρ xVar = e → eval leR φ ρ)) :
    -- (1) `C_ω` confinement
    (InCOmega leR join d → InCOmega leR join e) ∧
    -- (2) No-minimal-cover confinement
    ((¬ ∃ y, IsMinimalCoverOf leR y d) → (¬ ∃ y, IsMinimalCoverOf leR y e)) ∧
    -- (3) No-strong-minimal-cover confinement
    ((¬ HasStrongMinimalCover leR d) → (¬ HasStrongMinimalCover leR e)) ∧
    -- (4) General contrapositive for ALL `InSigma 2` properties
    (∀ ψ : Formula, InSigma 2 ψ →
      (∀ ρ, ρ xVar = d → ¬ eval leR ψ ρ) → (∀ ρ, ρ xVar = e → ¬ eval leR ψ ρ)) := by
  have hGeneral : ∀ ψ : Formula, InSigma 2 ψ →
      (∀ ρ, ρ xVar = d → ¬ eval leR ψ ρ) → (∀ ρ, ρ xVar = e → ¬ eval leR ψ ρ) := by
    intro ψ hSig2 hNotD ρ hρe
    have hNegPi2 : InPi 2 (Formula.neg ψ) := inPi_neg hSig2
    have hEv := hPi2Sub (Formula.neg ψ) hNegPi2 (fun ρ' hρd => (eval_neg leR ψ ρ').mpr (hNotD ρ' hρd)) ρ hρe
    exact (eval_neg leR ψ ρ).mp hEv
  refine ⟨?_, ?_, ?_, hGeneral⟩
  · intro hd
    have hEv := hPi2Sub (fCOmega xVar) (cOmega_inPi2 xVar)
      (fun ρ hρd => (eval_cOmega_iff leR join le_antisymm le_join_left le_join_right join_lub xVar ρ).mpr (hρd ▸ hd))
      (fun _ => e) rfl
    exact (eval_cOmega_iff leR join le_antisymm le_join_left le_join_right join_lub xVar (fun _ => e)).mp hEv
  · intro hNotD hE
    have hNotE := hGeneral (fIsMinimalCover xVar) (isMinimalCover_inSigma2 xVar)
      (fun ρ hρd hEv => hNotD (hρd ▸ (eval_isMinimalCover_iff leR xVar ρ).mp hEv))
      (fun _ => e) rfl
    exact hNotE ((eval_isMinimalCover_iff leR xVar (fun _ => e)).mpr hE)
  · intro hNotD hE
    have hNotE := hGeneral (fHasSMC xVar) (hasSMC_inSigma2 xVar)
      (fun ρ hρd hEv => hNotD (hρd ▸ (eval_hasSMC_iff leR xVar ρ).mp hEv))
      (fun _ => e) rfl
    exact hNotE ((eval_hasSMC_iff leR xVar (fun _ => e)).mpr hE)

/-! ### 4. Theorem L: Local Equivalence Below `e` (`LS_ext(e) ↔ Bounded Π₂ Transfer`) -/

/-- Batch valuation update along a list of variables and values. -/
def updates {D : Type} (ρ : Nat → D) : List Nat → List D → (Nat → D)
  | v :: vs, a :: as => updates (update ρ v a) vs as
  | _,       _       => ρ

/-- Bounded universal quantifier list `∀v₁ ≤ x ... ∀vₖ ≤ x, φ`. -/
def boundedAllList (xVar : Nat) : List Nat → Formula → Formula
  | [],      φ => φ
  | v :: vs, φ => all v (imp (Formula.le v xVar) (boundedAllList xVar vs φ))

/-- Bounded existential quantifier list `∃v₁ ≤ x ... ∃vₖ ≤ x, φ`. -/
def boundedExList (xVar : Nat) : List Nat → Formula → Formula
  | [],      φ => φ
  | v :: vs, φ => ex v (Formula.and (Formula.le v xVar) (boundedExList xVar vs φ))

/-- Exact Tarski semantics of `boundedAllList`. -/
theorem eval_boundedAllList {D : Type} (leR : D → D → Prop) (xVar : Nat)
    (vs : List Nat) (hNotX : xVar ∉ vs) (φ : Formula) (ρ : Nat → D) :
    eval leR (boundedAllList xVar vs φ) ρ ↔
      ∀ (as : List D), as.length = vs.length →
        (∀ a ∈ as, leR a (ρ xVar)) →
        eval leR φ (updates ρ vs as) := by
  induction vs generalizing ρ with
  | nil =>
    simp only [boundedAllList, List.length_nil]
    constructor
    · intro h as hlen _
      cases as with
      | nil => exact h
      | cons _ _ => cases hlen
    · intro h
      exact h [] rfl (fun _ hm => by cases hm)
  | cons v vs ih =>
    have hvNe : v ≠ xVar := fun h => hNotX (by simp [h])
    have hNotX' : xVar ∉ vs := fun h => hNotX (by simp [h])
    simp only [boundedAllList, eval, update, Ne.symm hvNe, ↓reduceIte]
    constructor
    · intro h as hlen hle
      cases as with
      | nil => cases hlen
      | cons a as' =>
        have hlen' : as'.length = vs.length := by simpa using hlen
        have haLe : leR a (ρ xVar) := hle a (by simp)
        have hasLe : ∀ b ∈ as', leR b (update ρ v a xVar) := by
          intro b hb
          simp only [update, Ne.symm hvNe, ↓reduceIte]
          exact hle b (List.mem_cons_of_mem a hb)
        exact (ih hNotX' (update ρ v a)).mp (h a haLe) as' hlen' hasLe
    · intro h a haLe
      apply (ih hNotX' (update ρ v a)).mpr
      intro as' hlen' hasLe
      apply h (a :: as') (by simp [hlen'])
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact haLe
      · have := hasLe b hb'
        simp only [update, Ne.symm hvNe, ↓reduceIte] at this
        exact this

/-- Exact Tarski semantics of `boundedExList`. -/
theorem eval_boundedExList {D : Type} (leR : D → D → Prop) (xVar : Nat)
    (vs : List Nat) (hNotX : xVar ∉ vs) (φ : Formula) (ρ : Nat → D) :
    eval leR (boundedExList xVar vs φ) ρ ↔
      ∃ (as : List D), as.length = vs.length ∧
        (∀ a ∈ as, leR a (ρ xVar)) ∧
        eval leR φ (updates ρ vs as) := by
  induction vs generalizing ρ with
  | nil =>
    simp only [boundedExList, List.length_nil]
    constructor
    · intro h; exact ⟨[], rfl, (fun _ hm => by cases hm), h⟩
    · rintro ⟨as, hlen, _, h⟩
      cases as with
      | nil => exact h
      | cons _ _ => cases hlen
  | cons v vs ih =>
    have hvNe : v ≠ xVar := fun h => hNotX (by simp [h])
    have hNotX' : xVar ∉ vs := fun h => hNotX (by simp [h])
    simp only [boundedExList, eval, eval_and, update, Ne.symm hvNe, ↓reduceIte]
    constructor
    · rintro ⟨a, haLe, hRest⟩
      rcases (ih hNotX' (update ρ v a)).mp hRest with ⟨as', hlen', hasLe, hEv⟩
      refine ⟨a :: as', by simp [hlen'], ?_, hEv⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact haLe
      · have := hasLe b hb'
        simp only [update, Ne.symm hvNe, ↓reduceIte] at this
        exact this
    · rintro ⟨as, hlen, hle, hEv⟩
      cases as with
      | nil => cases hlen
      | cons a as' =>
        have hlen' : as'.length = vs.length := by simpa using hlen
        refine ⟨a, hle a (by simp), (ih hNotX' (update ρ v a)).mpr ⟨as', hlen', ?_, hEv⟩⟩
        intro b hb
        simp only [update, Ne.symm hvNe, ↓reduceIte]
        exact hle b (List.mem_cons_of_mem a hb)

/--
  **Abstract Finite-USL End-Extension Property `LSExt` below `top`:**
  For every finite sub-USL `U` of `D(≤ top)` containing `top`, and every finite extension
  `V` (represented as a finite list of elements `U ++ B` with a poset order `leV` on `Fin n`
  or directly as elements `U` + new elements `B : Fin k`) such that:
    (a) no new element lies below any element of `U \ {top}`, and
    (b) `V` respects all joins of `U` (every upper bound in `V` of `u1, u2 ∈ U` lies above `u1 ∨ u2`),
  there exists an embedding `g : Fin k → D` into `D(≤ top)` realizing the exact diagram of `V` over `U`!
-/
def LSExt {D : Type} (leR : D → D → Prop) (join : D → D → D) (zero top : D) : Prop :=
  ∀ (U : List D),
    zero ∈ U →
    top ∈ U →
    (∀ u ∈ U, leR u top) →
    (∀ u ∈ U, ∀ v ∈ U, join u v ∈ U) →
    ∀ (k : Nat)
      (leUB : D → Fin k → Prop)
      (leBB : Fin k → Fin k → Prop)
      (leBU : Fin k → D → Prop),
      -- `V = U ⊔ Fin k` is a poset with bottom `zero` and top `top`, extending `leR` on `U`:
      (∀ i, leBB i i) →
      (∀ u ∈ U, ∀ i j, leUB u i → leBB i j → leUB u j) →
      (∀ i j l, leBB i j → leBB j l → leBB i l) →
      (∀ u ∈ U, ∀ v ∈ U, ∀ i, leR u v → leUB v i → leUB u i) →
      -- Condition (a): no new element lies below `U \ {top}` (only below `top`)
      (∀ i, ∀ u ∈ U, leBU i u ↔ u = top) →
      -- Condition (a'): every new element lies strictly below `top` (never `top ≤_V i`)
      (∀ i, ¬ leUB top i) →
      -- Condition (a''): bottom `zero` lies below every new element (`zero ≤_V i`)
      (∀ i, leUB zero i) →
      -- Condition (b): `V` respects joins of `U` (if `u1, u2 ≤_V i` then `u1 ∨ u2 ≤_V i`)
      (∀ u1 ∈ U, ∀ u2 ∈ U, ∀ i, leUB u1 i → leUB u2 i → leUB (join u1 u2) i) →
      -- Conclusion: realized in `D(≤ top)` over `U`!
      ∃ g : Fin k → D,
        (∀ i, leR (g i) top) ∧
        (∀ u ∈ U, ∀ i, leR u (g i) ↔ leUB u i) ∧
        (∀ i, ∀ u ∈ U, leR (g i) u ↔ leBU i u) ∧
        (∀ i j, leR (g i) (g j) ↔ leBB i j)

/-- Lerman–Shore initial-segment copy property below `d`: every finite USL `U` with top `e`
    admits an order- and join-preserving copy inside `D(≤ d)` sending `e ↦ d` with
    `U \ {e}` realized as a downward-closed initial segment of `D`.
    *(External boundary: Lerman–Shore 1988, TAMS 310(2):669–692, proves finite-lattice
    initial-segment embeddings with top `0'`; matching this general USL signature without a
    bottom constraint to concrete intervals in `D(≤ 0')`/`D(≤ 0'')` remains paper-level.)* -/
def LSInitCopy {D : Type} (leR : D → D → Prop) (join : D → D → D) (d e : D) : Prop :=
  ∀ (U : List D),
    e ∈ U →
    (∀ u ∈ U, leR u e) →
    (∀ u ∈ U, ∀ v ∈ U, join u v ∈ U) →
    ∃ f : D → D,
      f e = d ∧
      (∀ u ∈ U, leR (f u) d) ∧
      (∀ u ∈ U, ∀ v ∈ U, leR (f u) (f v) ↔ leR u v) ∧
      (∀ u ∈ U, ∀ v ∈ U, f (join u v) = join (f u) (f v)) ∧
      (∀ u ∈ U, u ≠ e → ∀ y : D, leR y (f u) → ∃ v ∈ U, y = f v)

/-- Helper: `updates` lookup when `v` is at index `idx` in a `Nodup` list. -/
private theorem updates_getElem_of_nodup {D : Type} (ρ : Nat → D)
    (vs : List Nat) (as : List D) (hNodup : vs.Nodup) (hLen : as.length = vs.length)
    (idx : Nat) (hIdx : idx < vs.length) :
    updates ρ vs as (vs[idx]) = as[idx]'(hLen.symm ▸ hIdx) := by
  induction vs generalizing ρ as idx with
  | nil => cases hIdx
  | cons v vs ih =>
    cases as with
    | nil => cases hLen
    | cons a as' =>
      rcases List.nodup_cons.mp hNodup with ⟨hvNotMem, hNodup'⟩
      have hLen' : as'.length = vs.length := by simpa using hLen
      cases idx with
      | zero =>
        simp only [updates, List.getElem_cons_zero]
        have hNot : v ∉ vs := hvNotMem
        -- `updates (update ρ v a) vs as' v = update ρ v a v = a`
        have hPres : ∀ (ρ0 : Nat → D) (ws : List Nat) (bs : List D),
            v ∉ ws → updates ρ0 ws bs v = ρ0 v := by
          intro ρ0 ws bs hvm
          induction ws generalizing ρ0 bs with
          | nil => rfl
          | cons w ws' ihw =>
            cases bs with
            | nil => rfl
            | cons b bs' =>
              have hvw : v ≠ w := fun h => hvm (by simp [h])
              have hvm' : v ∉ ws' := fun h => hvm (List.mem_cons_of_mem w h)
              change updates (update ρ0 w b) ws' bs' v = ρ0 v
              rw [ihw (update ρ0 w b) bs' hvm']
              simp [update, hvw]
        rw [hPres (update ρ v a) vs as' hNot]
        simp [update]
      | succ k =>
        simp only [updates, List.getElem_cons_succ]
        exact ih (update ρ v a) as' hNodup' hLen' k (by simpa using hIdx)

private theorem updates_eq_of_not_mem {D : Type} (ρ : Nat → D)
    (vs : List Nat) (as : List D) (x : Nat) (hx : x ∉ vs) :
    updates ρ vs as x = ρ x := by
  induction vs generalizing ρ as with
  | nil => rfl
  | cons v vs ih =>
    cases as with
    | nil => rfl
    | cons a as' =>
      have hxv : x ≠ v := fun h => hx (by simp [h])
      have hx' : x ∉ vs := fun h => hx (List.mem_cons_of_mem v h)
      change updates (update ρ v a) vs as' x = ρ x
      rw [ih (update ρ v a) as' hx']
      simp [update, hxv]

/-- Helper: `updates` always maps variables in `vs` into `as` (for `as.length = vs.length`). -/
private theorem updates_mem_of_mem {D : Type} (ρ : Nat → D)
    (vs : List Nat) (as : List D) (hLen : as.length = vs.length)
    (x : Nat) (hx : x ∈ vs) :
    updates ρ vs as x ∈ as := by
  induction vs generalizing ρ as with
  | nil => cases hx
  | cons v vs ih =>
    cases as with
    | nil => cases hLen
    | cons a as' =>
      have hLen' : as'.length = vs.length := by simpa using hLen
      by_cases hTail : x ∈ vs
      · exact List.mem_cons_of_mem a (ih (update ρ v a) as' hLen' hTail)
      · rcases List.mem_cons.mp hx with rfl | hmem
        · change updates (update ρ x a) vs as' x ∈ a :: as'
          rw [updates_eq_of_not_mem (update ρ x a) vs as' x hTail]
          simp [update]
        · exact False.elim (hTail hmem)

/-- Bounded-below-`x` `Π₂` transfer property from `d` to `e`. -/
def BoundedPi2Transfer {D : Type} (leR : D → D → Prop) (xVar : Nat) (d e : D) : Prop :=
  ∀ (as bs : List Nat) (θ : Formula),
    isQF θ →
    xVar ∉ as → xVar ∉ bs →
    (∀ v, isFree v θ = true → v = xVar ∨ v ∈ as ∨ v ∈ bs) →
    ∀ ρ : Nat → D,
      eval leR (boundedAllList xVar as (boundedExList xVar bs θ)) (update ρ xVar d) →
      eval leR (boundedAllList xVar as (boundedExList xVar bs θ)) (update ρ xVar e)

private theorem isQF_neg {φ : Formula} (h : isQF φ) : isQF (Formula.neg φ) := ⟨h, trivial⟩
private theorem isQF_and {φ ψ : Formula} (h1 : isQF φ) (h2 : isQF ψ) : isQF (Formula.and φ ψ) :=
  ⟨⟨h1, ⟨h2, trivial⟩⟩, trivial⟩
private theorem isQF_or {φ ψ : Formula} (h1 : isQF φ) (h2 : isQF ψ) : isQF (Formula.or φ ψ) :=
  ⟨⟨h1, trivial⟩, h2⟩
private theorem isQF_imp {φ ψ : Formula} (h1 : isQF φ) (h2 : isQF ψ) : isQF (Formula.imp φ ψ) :=
  ⟨h1, h2⟩

private theorem isQF_andList (fs : List Formula) (h : ∀ f ∈ fs, isQF f) : isQF (andList fs) := by
  induction fs with
  | nil => simp [andList, Formula.top, isQF]
  | cons f fs ih =>
    cases fs with
    | nil => exact h f (by simp)
    | cons g gs =>
      exact isQF_and (h f (by simp)) (ih (fun χ hχ => h χ (List.mem_cons_of_mem f hχ)))

private theorem eval_andList_iff {D : Type} (leR : D → D → Prop) (fs : List Formula) (ρ : Nat → D) :
    eval leR (andList fs) ρ ↔ ∀ f ∈ fs, eval leR f ρ := by
  induction fs with
  | nil => simp [andList, Formula.top, eval]
  | cons f fs ih =>
    cases fs with
    | nil => simp [andList]
    | cons g gs =>
      simp only [andList, eval_and, ih, List.mem_cons, forall_eq_or_imp]

/-- Finite join closure seeded with a top element `top` (containing `top` and all `ws`). -/
private def joinClosureTop {D : Type} (join : D → D → D) (top : D) : List D → List D
  | [] => [top]
  | w :: ws =>
    let rest := joinClosureTop join top ws
    rest ++ (w :: rest.map (join w))

/--
  **THEOREM L (Local Equivalence Below `e` — Unconditional Modulo Lerman–Shore at `d`):**
  Let `(D, ≤, ∨)` be an upper semilattice satisfying the two Lerman–Shore properties at `d`:
    - `LSInitCopy leR join d e` (every finite USL `U` with top `e` has an initial-segment copy in `D(≤ d)`),
    - `LSExt leR join zero d` (finite end-extension below `d` with bottom `zero`).
  Then the following are **EQUIVALENT**:
    (i)  `LSExt leR join zero e` (finite end-extension below `e`),
    (ii) `BoundedPi2Transfer leR xVar d e` (every bounded `∀a⃗ ≤ x ∃b⃗ ≤ x θ` true at `d` is true at `e`)!
-/
theorem bounded_pi2_transfer_iff {D : Type} [Nonempty D]
    (leR : D → D → Prop) (join : D → D → D) (zero : D)
    (le_refl : ∀ a, leR a a)
    (le_trans : ∀ {a b c}, leR a b → leR b c → leR a c)
    (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (le_join_left : ∀ a b, leR a (join a b))
    (le_join_right : ∀ a b, leR b (join a b))
    (join_lub : ∀ {a b c}, leR a c → leR b c → leR (join a b) c)
    (zero_le : ∀ a, leR zero a)
    (xVar : Nat) (d e : D)
    (heNeZero : e ≠ zero)
    (hInitCopy : LSInitCopy leR join d e)
    (hExtD : LSExt leR join zero d) :
    LSExt leR join zero e ↔ BoundedPi2Transfer leR xVar d e := by
  classical
  constructor
  · -- `(i) ⇒ (ii)`: `LSExt(e)` implies bounded `Π₂` transfer from `d` to `e`!
    intro hExtE as bs θ hQF hxAs hxBs hFree ρ hTrueD
    rw [eval_boundedAllList leR xVar as hxAs _ (update ρ xVar e)]
    intro valsE hLenE hLeE
    simp only [update, ↓reduceIte] at hLeE
    -- Close `{zero, e} ∪ valsE` under joins in `D(≤ e)` using `joinClosureTop join e`.
    let U : List D := joinClosureTop join e (zero :: valsE)
    have heU : e ∈ U := by
      have hBase : ∀ (ws : List D), e ∈ joinClosureTop join e ws := by
        intro ws
        induction ws with
        | nil => simp [joinClosureTop]
        | cons w ws' ih => exact List.mem_append_left _ ih
      exact hBase (zero :: valsE)
    have hSubAll : ∀ a ∈ zero :: valsE, a ∈ U := by
      have hGen : ∀ (ws : List D), ∀ a ∈ ws, a ∈ joinClosureTop join e ws := by
        intro ws
        induction ws with
        | nil => intro _ hm; cases hm
        | cons w ws' ih =>
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_left _ (ih a ha')
      exact hGen (zero :: valsE)
    have hZeroU : zero ∈ U := hSubAll zero List.mem_cons_self
    have hSubVals : ∀ a ∈ valsE, a ∈ U := fun a ha => hSubAll a (List.mem_cons_of_mem zero ha)
    have hUleE : ∀ u ∈ U, leR u e := by
      have hGen : ∀ (ws : List D), (∀ w ∈ ws, leR w e) → ∀ u ∈ joinClosureTop join e ws, leR u e := by
        intro ws
        induction ws with
        | nil =>
          intro _ u hu
          simp only [joinClosureTop, List.mem_singleton] at hu
          rw [hu]; exact le_refl e
        | cons w ws' ih =>
          intro hws u hu
          have hwE : leR w e := hws w (by simp)
          have hPrev := ih (fun x hx => hws x (List.mem_cons_of_mem w hx))
          simp only [joinClosureTop, List.mem_append, List.mem_cons, List.mem_map] at hu
          rcases hu with h1 | huw | ⟨v, hv, rfl⟩
          · exact hPrev u h1
          · rw [huw]; exact hwE
          · exact join_lub hwE (hPrev v hv)
      exact hGen (zero :: valsE) (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact zero_le e
        · exact hLeE w hw')
    have hUcl : ∀ u ∈ U, ∀ v ∈ U, join u v ∈ U := by
      have hComm : ∀ a b, join a b = join b a := fun a b =>
        le_antisymm (join_lub (le_join_right b a) (le_join_left b a))
                    (join_lub (le_join_right a b) (le_join_left a b))
      have hAssoc : ∀ a b c, join (join a b) c = join a (join b c) := fun a b c =>
        le_antisymm (join_lub (join_lub (le_join_left _ _) (le_trans (le_join_left _ _) (le_join_right _ _)))
                              (le_trans (le_join_right _ _) (le_join_right _ _)))
                    (join_lub (le_trans (le_join_left _ _) (le_join_left _ _))
                              (join_lub (le_trans (le_join_right _ _) (le_join_left _ _)) (le_join_right _ _)))
      have hIdem : ∀ a, join a a = a := fun a =>
        le_antisymm (join_lub (le_refl a) (le_refl a)) (le_join_left a a)
      have hGen : ∀ (ws : List D), ∀ u ∈ joinClosureTop join e ws, ∀ v ∈ joinClosureTop join e ws,
          join u v ∈ joinClosureTop join e ws := by
        intro ws
        induction ws with
        | nil =>
          intro u hu v hv
          simp only [joinClosureTop, List.mem_singleton] at hu hv ⊢
          rw [hu, hv]; exact hIdem e
        | cons w ws' ih =>
          intro u hu v hv
          simp only [joinClosureTop] at hu hv ⊢
          have hL : ∀ z ∈ joinClosureTop join e ws',
              z ∈ joinClosureTop join e ws' ++ (w :: (joinClosureTop join e ws').map (join w)) :=
            fun z hz => List.mem_append_left _ hz
          have hW : w ∈ joinClosureTop join e ws' ++ (w :: (joinClosureTop join e ws').map (join w)) :=
            List.mem_append_right _ List.mem_cons_self
          have hM : ∀ z ∈ joinClosureTop join e ws',
              join w z ∈ joinClosureTop join e ws' ++ (w :: (joinClosureTop join e ws').map (join w)) :=
            fun z hz => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
          simp only [List.mem_append, List.mem_cons, List.mem_map] at hu hv
          rcases hu with hu1 | huw | ⟨u', hu', rfl⟩ <;> rcases hv with hv1 | hvw | ⟨v', hv', rfl⟩
          · exact hL _ (ih u hu1 v hv1)
          · rw [hvw, hComm]; exact hM u hu1
          · rw [hComm, hAssoc, hComm v' u]; exact hM _ (ih u hu1 v' hv')
          · rw [huw]; exact hM v hv1
          · rw [huw, hvw, hIdem]; exact hW
          · rw [huw, ← hAssoc, hIdem]; exact hM v' hv'
          · rw [hAssoc]; exact hM _ (ih u' hu' v hv1)
          · rw [hvw, hComm, ← hAssoc, hIdem]; exact hM u' hu'
          · have hEq : join (join w u') (join w v') = join w (join u' v') := by
              rw [hAssoc, ← hAssoc u' w v', hComm u' w, hAssoc w u' v', ← hAssoc w w, hIdem]
            rw [hEq]; exact hM _ (ih u' hu' v' hv')
      exact hGen (zero :: valsE)
    -- Step 1: Realize `U` as an initial-segment copy `f[U]` below `d` with `f e = d`!
    rcases hInitCopy U heU hUleE hUcl with ⟨f, hfe, hfLeD, hfIso, hfJoin, hfInit⟩
    -- Step 2: Evaluate `hTrueD` at `valsD := valsE.map f`!
    have hEvalD := (eval_boundedAllList leR xVar as hxAs _ (update ρ xVar d)).mp hTrueD
      (valsE.map f) (by simp [hLenE]) (fun a ha => by
        simp only [update, ↓reduceIte]
        rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
        exact hfLeD u (hSubVals u hu))
    rcases (eval_boundedExList leR xVar bs hxBs θ _).mp hEvalD with ⟨bValsD, hLenB, hBleD, hThetaD⟩
    have hBleD' : ∀ b ∈ bValsD, leR b d := by
      intro b hb
      have := hBleD b hb
      rw [updates_eq_of_not_mem _ as (valsE.map f) xVar hxAs] at this
      simp only [update, ↓reduceIte] at this
      exact this
    -- Step 3: Split `bValsD` into elements already in `f[U]` vs genuinely new elements `b ∉ f[U]`!
    let newList : List D := bValsD.filter (fun b => decide (¬ ∃ u ∈ U, b = f u))
    let k := newList.length
    -- Define the exact finite-poset extension `V = U ⊔ Fin k` induced by `newList` over `f[U]`!
    let leUB : D → Fin k → Prop := fun u i => leR (f u) (newList[i.val]'i.isLt)
    let leBB : Fin k → Fin k → Prop := fun i j => leR (newList[i.val]'i.isLt) (newList[j.val]'j.isLt)
    let leBU : Fin k → D → Prop := fun i u => u = e
    have hNewNotInF : ∀ i : Fin k, ¬ ∃ u ∈ U, newList[i.val]'i.isLt = f u := by
      intro i
      have hmem : newList[i.val]'i.isLt ∈ newList := List.getElem_mem i.isLt
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hNewLeD : ∀ i : Fin k, leR (newList[i.val]'i.isLt) d := by
      intro i
      have hmem : newList[i.val]'i.isLt ∈ bValsD := (List.mem_filter.mp (List.getElem_mem i.isLt)).1
      exact hBleD' _ hmem
    have hRealBU : ∀ i : Fin k, ∀ u ∈ U, leR (newList[i.val]'i.isLt) (f u) ↔ u = e := by
      intro i u hu
      constructor
      · intro hle
        by_cases hue : u = e
        · exact hue
        · exfalso
          exact hNewNotInF i (hfInit u hu hue _ hle)
      · rintro rfl; rw [hfe]; exact hNewLeD i
    -- Step 4: Apply `hExtE` (`LSExt e`) to realize `V` over `U` in `D(≤ e)`!
    have hfZero : f zero = zero := by
      rcases hfInit zero hZeroU heNeZero.symm zero (zero_le (f zero)) with ⟨u', hu', hfu'⟩
      have hle : leR u' zero := (hfIso u' hu' zero hZeroU).mp (hfu' ▸ zero_le (f zero))
      have hu'Eq : u' = zero := le_antisymm hle (zero_le u')
      rw [hu'Eq] at hfu'; exact hfu'.symm
    rcases hExtE U hZeroU heU hUleE hUcl k leUB leBB leBU
      (fun i => le_refl _)
      (fun u _ i j h1 h2 => le_trans h1 h2)
      (fun i j l h1 h2 => le_trans h1 h2)
      (fun u hu v hv i huv hvi => le_trans ((hfIso u hu v hv).mpr huv) hvi)
      (fun _ _ _ => Iff.rfl)
      (fun i hTopLe => by
        dsimp only [leUB] at hTopLe
        rw [hfe] at hTopLe
        have hEqD : newList[i.val]'i.isLt = d := le_antisymm (hNewLeD i) hTopLe
        exact hNewNotInF i ⟨e, heU, hEqD.trans hfe.symm⟩)
      (fun i => by dsimp only [leUB]; rw [hfZero]; exact zero_le _)
      (fun u1 hu1 u2 hu2 i h1 h2 => by
        dsimp only [leUB] at h1 h2 ⊢
        rw [hfJoin u1 hu1 u2 hu2]
        exact join_lub h1 h2) with ⟨g, hgLeE, hgUB, hgBU, hgBB⟩
    -- Step 5: Map every element `b ∈ bValsD` back to `D(≤ e)` via `backMap`:
    -- if `b = f u` (`u ∈ U`) send to `u`; else `b = newList[i]`, send to `g i`!
    let backMap : D → D := fun b =>
      if h : ∃ u ∈ U, b = f u then Classical.choose h
      else if h2 : ∃ i : Fin k, newList[i.val]'i.isLt = b then g (Classical.choose h2)
      else e
    have hBackF : ∀ u ∈ U, backMap (f u) = u := by
      intro u hu
      dsimp only [backMap]
      have hex : ∃ u' ∈ U, f u = f u' := ⟨u, hu, rfl⟩
      rw [dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      exact le_antisymm
        ((hfIso _ hspec.1 u hu).mp (hspec.2 ▸ le_refl _))
        ((hfIso u hu _ hspec.1).mp (hspec.2 ▸ le_refl _))
    have hBackNew : ∀ i : Fin k, backMap (newList[i.val]'i.isLt) = g i := by
      intro i
      dsimp only [backMap]
      rw [dite_eq_right (hNewNotInF i)]
      have hex : ∃ j : Fin k, newList[j.val]'j.isLt = newList[i.val]'i.isLt := ⟨i, rfl⟩
      rw [dite_eq_left hex]
      have hspec : newList[(Classical.choose hex).val]'(Classical.choose hex).isLt = newList[i.val]'i.isLt :=
        Classical.choose_spec hex
      exact le_antisymm
        ((hgBB _ i).mpr (by dsimp only [leBB]; rw [hspec]; exact le_refl _))
        ((hgBB i _).mpr (by dsimp only [leBB]; rw [hspec]; exact le_refl _))
    have hBackLeE : ∀ b ∈ bValsD, leR (backMap b) e := by
      intro b hb
      by_cases hex : ∃ u ∈ U, b = f u
      · rcases hex with ⟨u, hu, rfl⟩
        rw [hBackF u hu]; exact hUleE u hu
      · have hInNew : b ∈ newList := List.mem_filter.mpr ⟨hb, decide_eq_true hex⟩
        rcases List.getElem_of_mem hInNew with ⟨idx, hlt, hEq⟩
        rw [← hEq, hBackNew ⟨idx, hlt⟩]
        exact hgLeE ⟨idx, hlt⟩
    -- Step 6: `backMap` is an EXACT order-isomorphism on `f[U] ∪ bValsD`!
    have hBackIso : ∀ x y,
        ((∃ u ∈ U, x = f u) ∨ x ∈ bValsD) →
        ((∃ u ∈ U, y = f u) ∨ y ∈ bValsD) →
        (leR x y ↔ leR (backMap x) (backMap y)) := by
      intro x y hx hy
      by_cases hxf : ∃ u ∈ U, x = f u <;> by_cases hyf : ∃ v ∈ U, y = f v
      · rcases hxf with ⟨u, hu, rfl⟩; rcases hyf with ⟨v, hv, rfl⟩
        rw [hBackF u hu, hBackF v hv]; exact hfIso u hu v hv
      · rcases hxf with ⟨u, hu, rfl⟩
        have hyB : y ∈ bValsD := hy.resolve_left hyf
        have hyNew : y ∈ newList := List.mem_filter.mpr ⟨hyB, decide_eq_true hyf⟩
        rcases List.getElem_of_mem hyNew with ⟨j, hj, rfl⟩
        rw [hBackF u hu, hBackNew ⟨j, hj⟩]
        exact (hgUB u hu ⟨j, hj⟩).symm
      · rcases hyf with ⟨v, hv, rfl⟩
        have hxB : x ∈ bValsD := hx.resolve_left hxf
        have hxNew : x ∈ newList := List.mem_filter.mpr ⟨hxB, decide_eq_true hxf⟩
        rcases List.getElem_of_mem hxNew with ⟨i, hi, rfl⟩
        rw [hBackNew ⟨i, hi⟩, hBackF v hv]
        exact (hRealBU ⟨i, hi⟩ v hv).trans (hgBU ⟨i, hi⟩ v hv).symm
      · have hxB : x ∈ bValsD := hx.resolve_left hxf
        have hyB : y ∈ bValsD := hy.resolve_left hyf
        have hxNew : x ∈ newList := List.mem_filter.mpr ⟨hxB, decide_eq_true hxf⟩
        have hyNew : y ∈ newList := List.mem_filter.mpr ⟨hyB, decide_eq_true hyf⟩
        rcases List.getElem_of_mem hxNew with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hyNew with ⟨j, hj, rfl⟩
        rw [hBackNew ⟨i, hi⟩, hBackNew ⟨j, hj⟩]
        exact (hgBB ⟨i, hi⟩ ⟨j, hj⟩).symm
    -- Step 7: Transfer quantifier-free `θ` via `eval_qf_of_order_iso`!
    rw [eval_boundedExList leR xVar bs hxBs θ _]
    refine ⟨bValsD.map backMap, by simp [hLenB], ?_, ?_⟩
    · intro b hb
      rw [updates_eq_of_not_mem _ as valsE xVar hxAs]
      simp only [update, ↓reduceIte]
      rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
      exact hBackLeE b0 hb0
    · let ρD := updates (updates (update ρ xVar d) as (valsE.map f)) bs bValsD
      let ρE := updates (updates (update ρ xVar e) as valsE) bs (bValsD.map backMap)
      -- Direct pointwise agreement `ρE v = backMap (ρD v)` on every free variable of `θ`!
      have hUpdMap : ∀ (ρ1 ρ2 : Nat → D) (ws : List Nat) (xs : List D) (v : Nat),
          xs.length = ws.length →
          (v ∉ ws → ρ2 v = backMap (ρ1 v)) →
          updates ρ2 ws (xs.map backMap) v = backMap (updates ρ1 ws xs v) := by
        intro ρ1 ρ2 ws xs v hLen hBase
        induction ws generalizing ρ1 ρ2 xs with
        | nil => exact hBase (by simp)
        | cons w ws' ih =>
          cases xs with
          | nil => cases hLen
          | cons x xs' =>
            apply ih (update ρ1 w x) (update ρ2 w (backMap x)) xs' (by simpa using hLen)
            intro hvNot'
            simp only [update]
            split
            · rfl
            · rename_i hne
              exact hBase (fun hm => by rcases List.mem_cons.mp hm with rfl | ht; exact hne rfl; exact hvNot' ht)
      have hUpdF : ∀ (ρ1 ρ2 : Nat → D) (ws : List Nat) (xs : List D) (v : Nat),
          xs.length = ws.length →
          (∀ x ∈ xs, x ∈ U) →
          (v ∉ ws → ρ2 v = backMap (ρ1 v)) →
          updates ρ2 ws xs v = backMap (updates ρ1 ws (xs.map f) v) := by
        intro ρ1 ρ2 ws xs v hLen hInU hBase
        induction ws generalizing ρ1 ρ2 xs with
        | nil => exact hBase (by simp)
        | cons w ws' ih =>
          cases xs with
          | nil => cases hLen
          | cons x xs' =>
            apply ih (update ρ1 w (f x)) (update ρ2 w x) xs' (by simpa using hLen)
              (fun y hy => hInU y (List.mem_cons_of_mem x hy))
            intro hvNot'
            simp only [update]
            split
            · exact (hBackF x (hInU x (by simp))).symm
            · rename_i hne
              exact hBase (fun hm => by rcases List.mem_cons.mp hm with rfl | ht; exact hne rfl; exact hvNot' ht)
      have hFreeAgree : ∀ v, isFree v θ = true → ρE v = backMap (ρD v) := by
        intro v hv
        apply hUpdMap (updates (update ρ xVar d) as (valsE.map f)) (updates (update ρ xVar e) as valsE) bs bValsD v hLenB
        intro hvNotBs
        apply hUpdF (update ρ xVar d) (update ρ xVar e) as valsE v hLenE (fun a ha => hSubVals a ha)
        intro hvNotAs
        rcases hFree v hv with rfl | hAs | hBs
        · simp only [update, ↓reduceIte]
          rw [← hfe, hBackF e heU]
        · exact False.elim (hvNotAs hAs)
        · exact False.elim (hvNotBs hBs)
      have hFreeInDom : ∀ v, isFree v θ = true →
          (∃ u ∈ U, ρD v = f u) ∨ ρD v ∈ bValsD := by
        intro v hv
        by_cases hvB : v ∈ bs
        · exact Or.inr (updates_mem_of_mem _ bs bValsD hLenB v hvB)
        · dsimp only [ρD]
          rw [updates_eq_of_not_mem _ bs bValsD v hvB]
          by_cases hvA : v ∈ as
          · have hMem := updates_mem_of_mem (update ρ xVar d) as (valsE.map f) (by simp [hLenE]) v hvA
            rcases List.mem_map.mp hMem with ⟨u, hu, hEq⟩
            exact Or.inl ⟨u, hSubVals u hu, hEq.symm⟩
          · rw [updates_eq_of_not_mem _ as (valsE.map f) v hvA]
            rcases hFree v hv with rfl | h1 | h2
            · simp only [update, ↓reduceIte]
              exact Or.inl ⟨e, heU, hfe.symm⟩
            · exact False.elim (hvA h1)
            · exact False.elim (hvB h2)
      have hTransferQF : eval leR θ (fun v => backMap (ρD v)) :=
        (eval_qf_of_order_iso leR backMap θ hQF ρD (fun a b ha hb =>
          (hBackIso (ρD a) (ρD b) (hFreeInDom a ha) (hFreeInDom b hb)).symm)).mpr hThetaD
      exact (eval_congr leR θ (fun v => backMap (ρD v)) ρE (fun v hv => (hFreeAgree v hv).symm)).mp hTransferQF
  · -- `(ii) ⇒ (i)`: Bounded `Π₂` transfer from `d` to `e` implies `LSExt(e)`!
    intro hTrans U hZeroU heU hUleE hUcl k leUB leBB leBU
      hBBrefl hUBtrans hBBtrans hUtrans hCondA hNotTop hZeroBelow hCondB
    -- Deduplicate `U`? Not even needed: index `U` by `Fin m` with `m := U.length`!
    let m := U.length
    rcases List.getElem_of_mem heU with ⟨topIdxN, hTopLt, hTopEq⟩
    let topIdx : Fin m := ⟨topIdxN, hTopLt⟩
    rcases List.getElem_of_mem hZeroU with ⟨zeroIdxN, hZeroLt, hZeroEq⟩
    let zeroIdx : Fin m := ⟨zeroIdxN, hZeroLt⟩
    -- Pick join indices `joinMat i j : Fin m` for `join U[i] U[j] ∈ U`.
    have hJoinIdx : ∀ i j : Fin m, ∃ l : Fin m, U[l.val]'l.isLt = join (U[i.val]'i.isLt) (U[j.val]'j.isLt) := by
      intro i j
      have hm := hUcl _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)
      rcases List.getElem_of_mem hm with ⟨l, hl, hEq⟩
      exact ⟨⟨l, hl⟩, hEq⟩
    let joinMat : Fin m → Fin m → Fin m := fun i j => Classical.choose (hJoinIdx i j)
    have hJoinMatSpec : ∀ i j : Fin m,
        U[(joinMat i j).val]'(joinMat i j).isLt = join (U[i.val]'i.isLt) (U[j.val]'j.isLt) :=
      fun i j => Classical.choose_spec (hJoinIdx i j)
    let leMat : Fin m → Fin m → Bool := fun i j => decide (leR (U[i.val]'i.isLt) (U[j.val]'j.isLt))
    -- Variables: `u_i = xVar + 1 + i` (`i < m`), `w = xVar + 1 + m`, `b_r = xVar + 2 + m + r` (`r < k`)!
    let uVar : Fin m → Nat := fun i => xVar + 1 + i.val
    let wVar : Nat := xVar + 1 + m
    let bVar : Fin k → Nat := fun r => xVar + 2 + m + r.val
    let as : List Nat := (List.finRange m).map uVar
    let bs : List Nat := wVar :: (List.finRange k).map bVar
    have hxAs : xVar ∉ as := by
      intro hm; rcases List.mem_map.mp hm with ⟨i, _, hi⟩; dsimp only [uVar] at hi; omega
    have hxBs : xVar ∉ bs := by
      intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · dsimp only [wVar] at h1; omega
      · rcases List.mem_map.mp h2 with ⟨r, _, hr⟩; dsimp only [bVar] at hr; omega
    -- Quantifier-free matrix `θ`:
    -- "If `u⃗` satisfies the diagram of `U` with `u_{topIdx} = x` and `w` doesn't refute any join of `U`,
    --  then `b⃗` realizes the exact diagram of `V` over `u⃗`!"
    let fNotJoin : Formula :=
      Formula.neg (andList ((List.finRange m).flatMap fun i =>
        (List.finRange m).map fun j =>
          imp (Formula.and (Formula.le (uVar i) wVar) (Formula.le (uVar j) wVar))
              (Formula.le (uVar (joinMat i j)) wVar)))
    let fUDiag : Formula :=
      Formula.and (fEq (uVar topIdx) xVar) (andList ((List.finRange m).flatMap fun i =>
        (List.finRange m).map fun j =>
          if leMat i j then Formula.le (uVar i) (uVar j)
          else Formula.neg (Formula.le (uVar i) (uVar j))))
    let fVDiag : Formula :=
      Formula.and
        (andList ((List.finRange m).flatMap fun i =>
          (List.finRange k).map fun r =>
            if decide (leUB (U[i.val]'i.isLt) r) then Formula.le (uVar i) (bVar r)
            else Formula.neg (Formula.le (uVar i) (bVar r))))
      (Formula.and
        (andList ((List.finRange k).flatMap fun r =>
          (List.finRange m).map fun i =>
            if decide (leBU r (U[i.val]'i.isLt)) then Formula.le (bVar r) (uVar i)
            else Formula.neg (Formula.le (bVar r) (uVar i))))
        (andList ((List.finRange k).flatMap fun r =>
          (List.finRange k).map fun s =>
            if decide (leBB r s) then Formula.le (bVar r) (bVar s)
            else Formula.neg (Formula.le (bVar r) (bVar s)))))
    let θ : Formula := imp fUDiag (Formula.or fNotJoin fVDiag)
    have hθQF : isQF θ := by
      have hQFif : ∀ (c : Bool) (a b : Nat), isQF (if c then Formula.le a b else Formula.neg (Formula.le a b)) :=
        fun c a b => by cases c <;> simp [Formula.neg, isQF]
      apply isQF_imp
      · apply isQF_and (isQF_and (isQF_le _ _) (isQF_le _ _))
        apply isQF_andList
        intro f hf
        rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
        rcases List.mem_map.mp hf2 with ⟨j, _, rfl⟩
        exact hQFif _ _ _
      · apply isQF_or
        · apply isQF_neg
          apply isQF_andList
          intro f hf
          rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
          rcases List.mem_map.mp hf2 with ⟨j, _, rfl⟩
          exact isQF_imp (isQF_and (isQF_le _ _) (isQF_le _ _)) (isQF_le _ _)
        · apply isQF_and
          · apply isQF_andList; intro f hf
            rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
            rcases List.mem_map.mp hf2 with ⟨r, _, rfl⟩
            exact hQFif _ _ _
          · apply isQF_and
            · apply isQF_andList; intro f hf
              rcases List.mem_flatMap.mp hf with ⟨r, _, hf2⟩
              rcases List.mem_map.mp hf2 with ⟨i, _, rfl⟩
              exact hQFif _ _ _
            · apply isQF_andList; intro f hf
              rcases List.mem_flatMap.mp hf with ⟨r, _, hf2⟩
              rcases List.mem_map.mp hf2 with ⟨s, _, rfl⟩
              exact hQFif _ _ _
    have hFreeIf : ∀ (v a b : Nat) (c : Bool),
        isFree v (if c then Formula.le a b else Formula.neg (Formula.le a b)) = true → v = a ∨ v = b := by
      intro v a b c h
      cases c with
      | true => exact (isFree_le_iff v a b).mp h
      | false => exact (isFree_le_iff v a b).mp ((isFree_neg_iff v _).mp h)
    have hθFree : ∀ v, isFree v θ = true → v = xVar ∨ v ∈ as ∨ v ∈ bs := by
      intro v hv
      have hMemU : ∀ i : Fin m, uVar i ∈ as := fun i => List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hMemW : wVar ∈ bs := List.mem_cons_self
      have hMemB : ∀ r : Fin k, bVar r ∈ bs := fun r =>
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
      simp only [θ, isFree_imp_iff, isFree_or_iff] at hv
      rcases hv with hU | hNJ | hV
      · simp only [fUDiag, fEq, isFree_and_iff, isFree_le_iff, isFree_andList_iff] at hU
        rcases hU with ((rfl | rfl) | (rfl | rfl)) | ⟨f, hf, hfv⟩
        · exact Or.inr (Or.inl (hMemU topIdx))
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (hMemU topIdx))
        · rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
          rcases List.mem_map.mp hf2 with ⟨j, _, rfl⟩
          rcases hFreeIf v (uVar i) (uVar j) (leMat i j) hfv with rfl | rfl
          · exact Or.inr (Or.inl (hMemU i))
          · exact Or.inr (Or.inl (hMemU j))
      · simp only [fNotJoin, isFree_neg_iff, isFree_andList_iff] at hNJ
        rcases hNJ with ⟨f, hf, hfv⟩
        rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
        rcases List.mem_map.mp hf2 with ⟨j, _, rfl⟩
        simp only [isFree_imp_iff, isFree_and_iff, isFree_le_iff] at hfv
        rcases hfv with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl))
        · exact Or.inr (Or.inl (hMemU i))
        · exact Or.inr (Or.inr hMemW)
        · exact Or.inr (Or.inl (hMemU j))
        · exact Or.inr (Or.inr hMemW)
        · exact Or.inr (Or.inl (hMemU (joinMat i j)))
        · exact Or.inr (Or.inr hMemW)
      · simp only [fVDiag, isFree_and_iff, isFree_andList_iff] at hV
        rcases hV with ⟨f, hf, hfv⟩ | ⟨f, hf, hfv⟩ | ⟨f, hf, hfv⟩
        · rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
          rcases List.mem_map.mp hf2 with ⟨r, _, rfl⟩
          rcases hFreeIf v (uVar i) (bVar r) _ hfv with rfl | rfl
          · exact Or.inr (Or.inl (hMemU i))
          · exact Or.inr (Or.inr (hMemB r))
        · rcases List.mem_flatMap.mp hf with ⟨r, _, hf2⟩
          rcases List.mem_map.mp hf2 with ⟨i, _, rfl⟩
          rcases hFreeIf v (bVar r) (uVar i) _ hfv with rfl | rfl
          · exact Or.inr (Or.inr (hMemB r))
          · exact Or.inr (Or.inl (hMemU i))
        · rcases List.mem_flatMap.mp hf with ⟨r, _, hf2⟩
          rcases List.mem_map.mp hf2 with ⟨s, _, rfl⟩
          rcases hFreeIf v (bVar r) (bVar s) _ hfv with rfl | rfl
          · exact Or.inr (Or.inr (hMemB r))
          · exact Or.inr (Or.inr (hMemB s))
    have hAsNodup : as.Nodup := by
      have hInj : ∀ i j : Fin m, uVar i = uVar j → i = j := fun i j h => by
        apply Fin.ext; dsimp only [uVar] at h; omega
      exact (List.nodup_finRange m).map (f := uVar) (fun _ _ hne hEq => hne (hInj _ _ hEq))
    have hBsNodup : bs.Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, (List.nodup_finRange k).map (f := bVar) (fun i j hne hEq => hne (by
        apply Fin.ext; dsimp only [bVar] at hEq; omega))⟩
      rcases List.mem_map.mp hm with ⟨r, _, hr⟩
      dsimp only [wVar, bVar] at hr; omega
    have hAsBsDisj : ∀ v ∈ as, v ∉ bs := by
      intro v hv hb
      rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
      rcases List.mem_cons.mp hb with h1 | h2
      · dsimp only [uVar, wVar] at h1; have := i.isLt; omega
      · rcases List.mem_map.mp h2 with ⟨r, _, hr⟩; dsimp only [uVar, bVar] at hr; have := i.isLt; omega
    -- Step 1: Prove `boundedAllList xVar as (boundedExList xVar bs θ)` holds at `d` (using `hExtD`)!
    let ρ0 : Nat → D := fun _ => d
    have hTrueAtD : eval leR (boundedAllList xVar as (boundedExList xVar bs θ)) (update ρ0 xVar d) := by
      rw [eval_boundedAllList leR xVar as hxAs _ (update ρ0 xVar d)]
      intro uVals hLenU hUleD
      simp only [update, ↓reduceIte] at hUleD
      have hLenM : uVals.length = m := by simpa [as] using hLenU
      let uAt : Fin m → D := fun i => uVals[i.val]'(hLenM.symm ▸ i.isLt)
      -- Helper to evaluate `uVar i` in `ρU := updates (update ρ0 xVar d) as uVals`
      let ρU := updates (update ρ0 xVar d) as uVals
      have hρU_u : ∀ i : Fin m, ρU (uVar i) = uAt i := by
        intro i
        have hi : i.val < as.length := by simp [as]
        have hget := updates_getElem_of_nodup (update ρ0 xVar d) as uVals hAsNodup hLenU i.val hi
        have hasI : as[i.val]'hi = uVar i := by simp [as]
        rw [hasI] at hget
        exact hget
      have hρU_x : ρU xVar = d := by
        dsimp only [ρU]
        rw [updates_eq_of_not_mem _ as uVals xVar hxAs]; simp [update]
      -- Check if `uVals` satisfies `fUDiag` AND all joins of `U` hold in `D`!
      rw [eval_boundedExList leR xVar bs hxBs θ ρU]
      by_cases hDiag : eval leR fUDiag ρU
      · have hDiagAnd := (eval_and leR _ _ ρU).mp hDiag
        -- Check if every join `join (uAt i) (uAt j) = uAt (joinMat i j)` holds!
        by_cases hAllJoin : ∀ i j : Fin m, join (uAt i) (uAt j) = uAt (joinMat i j)
        · -- Then `uVals` is an exact finite sub-USL of `D(≤ d)` isomorphic to `U` with top `d`!
          have hTopD : uAt topIdx = d := by
            have h1 := hDiagAnd.1
            rw [fEq, eval_and, eval, eval, hρU_u, hρU_x] at h1
            exact le_antisymm h1.1 h1.2
          have hIsoU : ∀ i j : Fin m, leR (uAt i) (uAt j) ↔ leR (U[i.val]'i.isLt) (U[j.val]'j.isLt) := by
            intro i j
            have h2 := (eval_andList_iff leR _ ρU).mp hDiagAnd.2
            have hmem : (if leMat i j then Formula.le (uVar i) (uVar j)
              else Formula.neg (Formula.le (uVar i) (uVar j))) ∈
              (List.finRange m).flatMap (fun i' => (List.finRange m).map (fun j' =>
                if leMat i' j' then Formula.le (uVar i') (uVar j')
                else Formula.neg (Formula.le (uVar i') (uVar j')))) :=
              List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
            have hIJ := h2 _ hmem
            by_cases hle : leR (U[i.val]'i.isLt) (U[j.val]'j.isLt)
            · have hT : leMat i j = true := decide_eq_true hle
              simp only [hT, ↓reduceIte, eval, hρU_u] at hIJ
              exact ⟨fun _ => hle, fun _ => hIJ⟩
            · have hF : leMat i j = false := decide_eq_false hle
              simp only [hF, Bool.false_eq_true, ↓reduceIte, eval_neg, eval, hρU_u] at hIJ
              exact ⟨fun h => False.elim (hIJ h), fun h => False.elim (hle h)⟩
          -- Define `leUB_D` and `leBU_D` on `uVals` by transporting along `uAt i ↔ U[i]`!
          have hUniqueU : ∀ (i j : Fin m), uAt i = uAt j → U[i.val]'i.isLt = U[j.val]'j.isLt := by
            intro i j heq
            exact le_antisymm ((hIsoU i j).mp (heq ▸ le_refl _)) ((hIsoU j i).mp (heq ▸ le_refl _))
          have hUtoIdx : ∀ u ∈ uVals, ∃ i : Fin m, uAt i = u := by
            intro u hu
            rcases List.getElem_of_mem hu with ⟨idx, hlt, hEq⟩
            exact ⟨⟨idx, hLenM ▸ hlt⟩, hEq⟩
          let leUB_D : D → Fin k → Prop := fun u r => ∃ i : Fin m, uAt i = u ∧ leUB (U[i.val]'i.isLt) r
          let leBU_D : Fin k → D → Prop := fun r u => u = d
          have hDInU : d ∈ uVals := hTopD ▸ List.getElem_mem (hLenM.symm ▸ topIdx.isLt)
          have hClU : ∀ x ∈ uVals, ∀ y ∈ uVals, join x y ∈ uVals := by
            intro x hx y hy
            rcases hUtoIdx x hx with ⟨i, rfl⟩
            rcases hUtoIdx y hy with ⟨j, rfl⟩
            rw [hAllJoin i j]
            exact List.getElem_mem (hLenM.symm ▸ (joinMat i j).isLt)
          have hZeroJoin : ∀ x, join zero x = x := fun x =>
            le_antisymm (join_lub (zero_le x) (le_refl x)) (le_join_right zero x)
          have hJoinZero : ∀ x, join x zero = x := fun x =>
            le_antisymm (join_lub (le_refl x) (zero_le x)) (le_join_left x zero)
          have hdNeZero : d ≠ zero := by
            intro hdZ
            have hle1 : leR (uAt topIdx) (uAt zeroIdx) := by rw [hTopD, hdZ]; exact zero_le _
            have hle2 : leR (U[topIdx.val]'topIdx.isLt) (U[zeroIdx.val]'zeroIdx.isLt) := (hIsoU topIdx zeroIdx).mp hle1
            rw [hTopEq, hZeroEq] at hle2
            exact heNeZero (le_antisymm hle2 (zero_le e))
          let uVals' : List D := zero :: uVals
          let leUB_D' : D → Fin k → Prop := fun u r => u = zero ∨ leUB_D u r
          let leBU_D' : Fin k → D → Prop := fun r u => u = d
          have hZeroEqInU : ∀ u ∈ uVals, u = zero → ∀ r, leUB_D u r := by
            intro u hu huz r
            rcases hUtoIdx u hu with ⟨i, hi⟩
            have hle : leR (uAt i) (uAt zeroIdx) := by rw [hi, huz]; exact zero_le _
            have hleU : leR (U[i.val]'i.isLt) zero := by
              rw [← hZeroEq]; exact (hIsoU i zeroIdx).mp hle
            have hEqZ : U[i.val]'i.isLt = zero := le_antisymm hleU (zero_le _)
            exact ⟨i, hi, hEqZ ▸ hZeroBelow r⟩
          have hClU' : ∀ x ∈ uVals', ∀ y ∈ uVals', join x y ∈ uVals' := by
            intro x hx y hy
            rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
            · rw [hZeroJoin]; exact List.mem_cons_self
            · rw [hZeroJoin]; exact List.mem_cons_of_mem _ hy'
            · rw [hJoinZero]; exact List.mem_cons_of_mem _ hx'
            · exact List.mem_cons_of_mem zero (hClU x hx' y hy')
          -- Apply `hExtD` (`LSExt zero d`) to `uVals' = zero :: uVals`!
          rcases hExtD uVals' List.mem_cons_self (List.mem_cons_of_mem zero hDInU)
            (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact zero_le d
              · exact hUleD u hu')
            hClU' k leUB_D' leBB leBU_D'
            hBBrefl
            (fun u _ i j h1 hBB => by
              rcases h1 with rfl | ⟨idx, hEq, hUB⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨idx, hEq, hUBtrans _ (List.getElem_mem idx.isLt) i j hUB hBB⟩)
            hBBtrans
            (fun u hu v hv r huv hvi => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact Or.inl rfl
              · rcases hvi with rfl | ⟨j, hj, hUB⟩
                · exact Or.inl (le_antisymm huv (zero_le u))
                · rcases hUtoIdx u hu' with ⟨i, rfl⟩
                  subst hj
                  exact Or.inr ⟨i, rfl, hUtrans _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt) r
                    ((hIsoU i j).mp huv) hUB⟩)
            (fun _ _ _ => Iff.rfl)
            (fun r hTop => by
              rcases hTop with hdz | ⟨idx, hEqD, hUB⟩
              · exact hdNeZero hdz
              · have hEqTop : U[idx.val]'idx.isLt = e := by
                  rw [← hTopEq]
                  exact hUniqueU idx topIdx (hEqD.trans hTopD.symm)
                rw [hEqTop] at hUB
                exact hNotTop r hUB)
            (fun _ => Or.inl rfl)
            (fun u1 hu1 u2 hu2 r h1 h2 => by
              rcases h1 with rfl | ⟨i, hi, h1'⟩ <;> rcases h2 with rfl | ⟨j, hj, h2'⟩
              · rw [hZeroJoin]; exact Or.inl rfl
              · rw [hZeroJoin]; exact Or.inr ⟨j, hj, h2'⟩
              · rw [hJoinZero]; exact Or.inr ⟨i, hi, h1'⟩
              · subst hi; subst hj
                exact Or.inr ⟨joinMat i j, (hAllJoin i j).symm, by
                  rw [hJoinMatSpec i j]
                  exact hCondB _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt) r h1' h2'⟩)
            with ⟨gD, hgDleD, hgDUB', hgDBU', hgDBB⟩
          have hgDUB : ∀ u ∈ uVals, ∀ r, leR u (gD r) ↔ leUB_D u r := fun u hu r => by
            rw [hgDUB' u (List.mem_cons_of_mem zero hu) r]
            exact ⟨fun h => h.elim (fun hz => hZeroEqInU u hu hz r) id, Or.inr⟩
          have hgDBU : ∀ r, ∀ u ∈ uVals, leR (gD r) u ↔ leBU_D r u := fun r u hu =>
            hgDBU' r u (List.mem_cons_of_mem zero hu)
          refine ⟨d :: (List.finRange k).map gD, by simp [bs], ?_, ?_⟩
          · intro b hb
            rw [hρU_x]
            rcases List.mem_cons.mp hb with hbEq | hb'
            · rw [hbEq]; exact le_refl d
            · rcases List.mem_map.mp hb' with ⟨r, _, rfl⟩
              exact hgDleD r
          · let ρAll := updates ρU bs (d :: (List.finRange k).map gD)
            have hρAll_u : ∀ i : Fin m, ρAll (uVar i) = uAt i := by
              intro i
              dsimp only [ρAll]
              rw [updates_eq_of_not_mem _ bs _ (uVar i) (hAsBsDisj _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))]
              exact hρU_u i
            have hρAll_b : ∀ r : Fin k, ρAll (bVar r) = gD r := by
              intro r
              have hr : r.val + 1 < bs.length := by simp [bs]
              have hget := updates_getElem_of_nodup ρU bs (d :: (List.finRange k).map gD) hBsNodup (by simp [bs]) (r.val + 1) hr
              have hbsR : bs[r.val + 1]'hr = bVar r := by simp [bs]
              rw [hbsR] at hget
              simpa [ρAll] using hget
            intro _
            change eval leR (Formula.or fNotJoin fVDiag) ρAll
            rw [eval_or]
            right
            simp only [fVDiag, eval_and, eval_andList_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro f hf
              rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
              rcases List.mem_map.mp hf2 with ⟨r, _, rfl⟩
              by_cases h : leUB (U[i.val]'i.isLt) r
              · simp only [decide_eq_true h, ↓reduceIte]
                change leR (ρAll (uVar i)) (ρAll (bVar r))
                rw [hρAll_u, hρAll_b]
                exact (hgDUB (uAt i) (List.getElem_mem _) r).mpr ⟨i, rfl, h⟩
              · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, eval_neg]
                change ¬ leR (ρAll (uVar i)) (ρAll (bVar r))
                rw [hρAll_u, hρAll_b]
                intro hle
                rcases (hgDUB (uAt i) (List.getElem_mem _) r).mp hle with ⟨j, hj, hUBj⟩
                rw [hUniqueU j i hj] at hUBj
                exact h hUBj
            · intro f hf
              rcases List.mem_flatMap.mp hf with ⟨r, _, hf2⟩
              rcases List.mem_map.mp hf2 with ⟨i, _, rfl⟩
              have hBUiff : leBU r (U[i.val]'i.isLt) ↔ uAt i = d := by
                rw [hCondA r _ (List.getElem_mem i.isLt), ← hTopEq]
                constructor
                · intro hEq
                  have hle1 : leR (U[i.val]'i.isLt) (U[topIdx.val]'topIdx.isLt) := hEq ▸ le_refl _
                  have hle2 : leR (U[topIdx.val]'topIdx.isLt) (U[i.val]'i.isLt) := hEq ▸ le_refl _
                  rw [← hTopD]
                  exact le_antisymm ((hIsoU i topIdx).mpr hle1) ((hIsoU topIdx i).mpr hle2)
                · intro hEq
                  rw [← hTopD] at hEq
                  exact hUniqueU i topIdx hEq
              by_cases h : leBU r (U[i.val]'i.isLt)
              · simp only [decide_eq_true h, ↓reduceIte]
                change leR (ρAll (bVar r)) (ρAll (uVar i))
                rw [hρAll_u, hρAll_b]
                exact (hgDBU r (uAt i) (List.getElem_mem _)).mpr (hBUiff.mp h)
              · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, eval_neg]
                change ¬ leR (ρAll (bVar r)) (ρAll (uVar i))
                rw [hρAll_u, hρAll_b]
                intro hle
                exact h (hBUiff.mpr ((hgDBU r (uAt i) (List.getElem_mem _)).mp hle))
            · intro f hf
              rcases List.mem_flatMap.mp hf with ⟨r, _, hf2⟩
              rcases List.mem_map.mp hf2 with ⟨s, _, rfl⟩
              by_cases h : leBB r s
              · simp only [decide_eq_true h, ↓reduceIte]
                change leR (ρAll (bVar r)) (ρAll (bVar s))
                rw [hρAll_b, hρAll_b]
                exact (hgDBB r s).mpr h
              · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, eval_neg]
                change ¬ leR (ρAll (bVar r)) (ρAll (bVar s))
                rw [hρAll_b, hρAll_b]
                intro hle; exact h ((hgDBB r s).mp hle)
        · -- Some join `join (uAt i0) (uAt j0) ≠ uAt (joinMat i0 j0)` fails!
          -- Witness `w := join (uAt i0) (uAt j0) ≤ d` to satisfy `fNotJoin`!
          have hFail : ∃ i0 j0 : Fin m, join (uAt i0) (uAt j0) ≠ uAt (joinMat i0 j0) := by
            apply Classical.byContradiction
            intro h; exact hAllJoin (fun i j => Classical.byContradiction fun hn => h ⟨i, j, hn⟩)
          rcases hFail with ⟨i0, j0, hNe⟩
          have hIsoU : ∀ i j : Fin m, leR (uAt i) (uAt j) ↔ leR (U[i.val]'i.isLt) (U[j.val]'j.isLt) := by
            intro i j
            have h2 := (eval_andList_iff leR _ ρU).mp hDiagAnd.2
            have hmem : (if leMat i j then Formula.le (uVar i) (uVar j)
              else Formula.neg (Formula.le (uVar i) (uVar j))) ∈
              (List.finRange m).flatMap (fun i' => (List.finRange m).map (fun j' =>
                if leMat i' j' then Formula.le (uVar i') (uVar j')
                else Formula.neg (Formula.le (uVar i') (uVar j')))) :=
              List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
            have hIJ := h2 _ hmem
            by_cases hle : leR (U[i.val]'i.isLt) (U[j.val]'j.isLt)
            · have hT : leMat i j = true := decide_eq_true hle
              simp only [hT, ↓reduceIte, eval, hρU_u] at hIJ
              exact ⟨fun _ => hle, fun _ => hIJ⟩
            · have hF : leMat i j = false := decide_eq_false hle
              simp only [hF, Bool.false_eq_true, ↓reduceIte, eval_neg, eval, hρU_u] at hIJ
              exact ⟨fun h => False.elim (hIJ h), fun h => False.elim (hle h)⟩
          have hJleK : leR (join (uAt i0) (uAt j0)) (uAt (joinMat i0 j0)) := by
            apply join_lub
            · exact (hIsoU i0 (joinMat i0 j0)).mpr (by rw [hJoinMatSpec]; exact le_join_left _ _)
            · exact (hIsoU j0 (joinMat i0 j0)).mpr (by rw [hJoinMatSpec]; exact le_join_right _ _)
          have hNotKleJ : ¬ leR (uAt (joinMat i0 j0)) (join (uAt i0) (uAt j0)) :=
            fun h => hNe (le_antisymm hJleK h)
          let w0 : D := join (uAt i0) (uAt j0)
          have hw0LeD : leR w0 d := join_lub (hUleD _ (List.getElem_mem _)) (hUleD _ (List.getElem_mem _))
          refine ⟨w0 :: List.replicate k d, by simp [bs], ?_, ?_⟩
          · intro b hb
            rw [hρU_x]
            rcases List.mem_cons.mp hb with hbEq | hb'
            · rw [hbEq]; exact hw0LeD
            · rw [(List.mem_replicate.mp hb').2]; exact le_refl d
          · let ρAll := updates ρU bs (w0 :: List.replicate k d)
            have hρAll_u : ∀ i : Fin m, ρAll (uVar i) = uAt i := by
              intro i
              dsimp only [ρAll]
              rw [updates_eq_of_not_mem _ bs _ (uVar i) (hAsBsDisj _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))]
              exact hρU_u i
            have hρAll_w : ρAll wVar = w0 := by
              have h0 : 0 < bs.length := by simp [bs]
              have hget := updates_getElem_of_nodup ρU bs (w0 :: List.replicate k d) hBsNodup (by simp [bs]) 0 h0
              simpa [bs, ρAll] using hget
            intro _
            change eval leR (Formula.or fNotJoin fVDiag) ρAll
            rw [eval_or]
            left
            rw [eval_neg, eval_andList_iff]
            intro hAll
            have hmem : imp (Formula.and (Formula.le (uVar i0) wVar) (Formula.le (uVar j0) wVar))
                (Formula.le (uVar (joinMat i0 j0)) wVar) ∈
                (List.finRange m).flatMap (fun i => (List.finRange m).map (fun j =>
                  imp (Formula.and (Formula.le (uVar i) wVar) (Formula.le (uVar j) wVar))
                      (Formula.le (uVar (joinMat i j)) wVar))) :=
              List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩⟩
            have hInst := hAll _ hmem
            have hImp : leR (ρAll (uVar i0)) (ρAll wVar) ∧ leR (ρAll (uVar j0)) (ρAll wVar) →
                leR (ρAll (uVar (joinMat i0 j0))) (ρAll wVar) := by
              simpa [eval, eval_and] using hInst
            rw [hρAll_u, hρAll_u, hρAll_u, hρAll_w] at hImp
            exact hNotKleJ (hImp ⟨le_join_left _ _, le_join_right _ _⟩)
      · -- `¬ eval leR fUDiag ρU`: `θ` holds vacuously for any dummy witness!
        refine ⟨List.replicate (k + 1) d, by simp [bs], ?_, ?_⟩
        · intro b hb; rw [hρU_x, (List.mem_replicate.mp hb).2]; exact le_refl d
        · intro hD'
          exfalso
          apply hDiag
          refine (eval_congr leR fUDiag _ ρU ?_).mp hD'
          intro v hv
          have hvNotBs : v ∉ bs := by
            have hvIn : v = xVar ∨ v ∈ as := by
              simp only [fUDiag, fEq, isFree_and_iff, isFree_le_iff, isFree_andList_iff] at hv
              rcases hv with (((rfl | rfl) | (rfl | rfl)) | ⟨f, hf, hfv⟩)
              · exact Or.inr (List.mem_map.mpr ⟨topIdx, List.mem_finRange topIdx, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inl rfl
              · exact Or.inr (List.mem_map.mpr ⟨topIdx, List.mem_finRange topIdx, rfl⟩)
              · rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
                rcases List.mem_map.mp hf2 with ⟨j, _, rfl⟩
                rcases hFreeIf v (uVar i) (uVar j) (leMat i j) hfv with rfl | rfl
                · exact Or.inr (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
                · exact Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
            rcases hvIn with rfl | hAs
            · exact hxBs
            · exact hAsBsDisj v hAs
          exact updates_eq_of_not_mem ρU bs _ v hvNotBs
    -- Step 2: Transfer to `e` via `hTrans`, instantiate at `uVals := U`, extract `g : Fin k → D`!
    have hTrueAtE := hTrans as bs θ hθQF hxAs hxBs hθFree ρ0 hTrueAtD
    have hAtU := (eval_boundedAllList leR xVar as hxAs _ (update ρ0 xVar e)).mp hTrueAtE
      U (by simp [as, m]) (fun u hu => by simp only [update, ↓reduceIte]; exact hUleE u hu)
    rcases (eval_boundedExList leR xVar bs hxBs θ _).mp hAtU with ⟨bValsE, hLenBE, hBleE, hThetaE⟩
    let ρUE := updates (update ρ0 xVar e) as U
    have hρUE_u : ∀ i : Fin m, ρUE (uVar i) = U[i.val]'i.isLt := by
      intro i
      have hi : i.val < as.length := by simp [as]
      have hget := updates_getElem_of_nodup (update ρ0 xVar e) as U hAsNodup (by simp [as, m]) i.val hi
      have hasI : as[i.val]'hi = uVar i := by simp [as]
      rw [hasI] at hget
      exact hget
    have hρUE_x : ρUE xVar = e := by
      dsimp only [ρUE]
      rw [updates_eq_of_not_mem _ as U xVar hxAs]; simp [update]
    let ρAllE := updates ρUE bs bValsE
    have hρAllE_u : ∀ i : Fin m, ρAllE (uVar i) = U[i.val]'i.isLt := by
      intro i
      dsimp only [ρAllE]
      rw [updates_eq_of_not_mem _ bs bValsE (uVar i) (hAsBsDisj _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))]
      exact hρUE_u i
    have hρAllE_x : ρAllE xVar = e := by
      dsimp only [ρAllE]
      rw [updates_eq_of_not_mem _ bs bValsE xVar hxBs]; exact hρUE_x
    have hUDiagE : eval leR fUDiag ρAllE := by
      simp only [fUDiag, fEq, eval_and, eval, eval_andList_iff, hρAllE_u, hρAllE_x]
      refine ⟨⟨hTopEq ▸ le_refl e, hTopEq ▸ le_refl e⟩, fun f hf => ?_⟩
      rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
      rcases List.mem_map.mp hf2 with ⟨j, _, rfl⟩
      by_cases hle : leR (U[i.val]'i.isLt) (U[j.val]'j.isLt)
      · simp only [leMat, decide_eq_true hle, ↓reduceIte, eval, hρAllE_u]; exact hle
      · simp only [leMat, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, eval_neg, eval, hρAllE_u]; exact hle
    have hOrE : eval leR (Formula.or fNotJoin fVDiag) ρAllE := hThetaE hUDiagE
    rw [eval_or] at hOrE
    have hNotNotJoin : ¬ eval leR fNotJoin ρAllE := by
      rw [eval_neg, Classical.not_not, eval_andList_iff]
      intro f hf
      rcases List.mem_flatMap.mp hf with ⟨i, _, hf2⟩
      rcases List.mem_map.mp hf2 with ⟨j, _, rfl⟩
      simp only [eval, eval_and, hρAllE_u]
      intro ⟨hi, hj⟩
      rw [hJoinMatSpec i j]
      exact join_lub hi hj
    have hVDiagE : eval leR fVDiag ρAllE := hOrE.resolve_left hNotNotJoin
    have hV1 := (eval_and leR _ _ ρAllE).mp hVDiagE
    have hV2 := (eval_and leR _ _ ρAllE).mp hV1.2
    let g : Fin k → D := fun r => ρAllE (bVar r)
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro r
      have hMem : g r ∈ bValsE := updates_mem_of_mem ρUE bs bValsE hLenBE (bVar r)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
      have hle : leR (g r) (ρUE xVar) := hBleE (g r) hMem
      rwa [hρUE_x] at hle
    · intro u hu r
      rcases List.getElem_of_mem hu with ⟨idx, hlt, rfl⟩
      have h1 := (eval_andList_iff leR _ ρAllE).mp hV1.1
      have hInst := h1 _ (List.mem_flatMap.mpr ⟨⟨idx, hlt⟩, List.mem_finRange _,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩)
      by_cases h : leUB (U[idx]'hlt) r
      · simp only [decide_eq_true h, ↓reduceIte, eval, hρAllE_u] at hInst
        exact ⟨fun _ => h, fun _ => hInst⟩
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, eval_neg, eval, hρAllE_u] at hInst
        exact ⟨fun hle => False.elim (hInst hle), fun hh => False.elim (h hh)⟩
    · intro r u hu
      rcases List.getElem_of_mem hu with ⟨idx, hlt, rfl⟩
      have h2 := (eval_andList_iff leR _ ρAllE).mp hV2.1
      have hInst := h2 _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
        List.mem_map.mpr ⟨⟨idx, hlt⟩, List.mem_finRange _, rfl⟩⟩)
      by_cases h : leBU r (U[idx]'hlt)
      · simp only [decide_eq_true h, ↓reduceIte, eval, hρAllE_u] at hInst
        exact ⟨fun _ => h, fun _ => hInst⟩
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, eval_neg, eval, hρAllE_u] at hInst
        exact ⟨fun hle => False.elim (hInst hle), fun hh => False.elim (h hh)⟩
    · intro r s
      have h3 := (eval_andList_iff leR _ ρAllE).mp hV2.2
      have hInst := h3 _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
        List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩⟩)
      by_cases h : leBB r s
      · simp only [decide_eq_true h, ↓reduceIte, eval] at hInst
        exact ⟨fun _ => h, fun _ => hInst⟩
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, eval_neg, eval] at hInst
        exact ⟨fun hle => False.elim (hInst hle), fun hh => False.elim (h hh)⟩

/-! ### 5. First Undecided Instance `Q″`: `fTau` (`tau_inSigma2`, `tau_false_of_end_extension`) -/

/--
  Literal pure-`{≤}` `InSigma 2` formula for the first undecided instance `Q″`:
    `τ(x) ≡ ∃u, v < x [ (u ∨ v = x) ∧ ∀b < x (b ≤ u ∨ b ≤ v ∨ x ≤ b ∨ u ∨ x ≤ b ∨ v) ]`
  where `x ≤ a ∨ c` is expressed in `Π₁` as `∀w (a ≤ w ∧ c ≤ w → x ≤ w)`.
-/
def fTau (xVar : Nat) : Formula :=
  let u := xVar + 1
  let v := xVar + 2
  let b := xVar + 3
  let w := xVar + 4
  let fJoinGe (a c : Nat) : Formula :=
    all w (imp (Formula.and (Formula.le a w) (Formula.le c w)) (Formula.le xVar w))
  let body :=
    Formula.and (fLt u xVar)
      (Formula.and (fLt v xVar)
        (Formula.and (fJoinGe u v)
          (all b (imp (fLt b xVar)
            (Formula.or (Formula.le b u)
              (Formula.or (Formula.le b v)
                (Formula.or (fJoinGe b u) (fJoinGe b v))))))))
  ex u (ex v body)

theorem tau_inSigma2 (xVar : Nat) : InSigma 2 (fTau xVar) := by
  unfold fTau
  have hJoinPi1 : ∀ a c : Nat,
      InPi 1 (all (xVar + 4) (imp (Formula.and (Formula.le a (xVar + 4)) (Formula.le c (xVar + 4)))
        (Formula.le xVar (xVar + 4)))) := fun a c =>
    inPi_all (inPi_of_qf (by simp [Formula.and, Formula.neg, isQF]))
  apply inSigma_ex
  apply inSigma_ex
  apply inSigma_and (inSigma_of_qf (isQF_fLt _ _))
  apply inSigma_and (inSigma_of_qf (isQF_fLt _ _))
  apply inSigma_and (inSigma_of_inPi_succ (hJoinPi1 _ _))
  apply inSigma_of_inPi_succ
  apply inPi_all
  apply inPi_imp (inSigma_of_qf (isQF_fLt _ _))
  apply inPi_or (inPi_of_qf (isQF_le _ _))
  apply inPi_or (inPi_of_qf (isQF_le _ _))
  exact inPi_or (hJoinPi1 _ _) (hJoinPi1 _ _)

theorem eval_tau_iff {D : Type} (leR : D → D → Prop) (join : D → D → D)
    (le_refl : ∀ a, leR a a)
    (le_trans : ∀ {a b c}, leR a b → leR b c → leR a c)
    (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (le_join_left : ∀ a b, leR a (join a b))
    (le_join_right : ∀ a b, leR b (join a b))
    (join_lub : ∀ {a b c}, leR a c → leR b c → leR (join a b) c)
    (xVar : Nat) (ρ : Nat → D) :
    eval leR (fTau xVar) ρ ↔
      ∃ u v : D,
        (leR u (ρ xVar) ∧ ¬ leR (ρ xVar) u) ∧
        (leR v (ρ xVar) ∧ ¬ leR (ρ xVar) v) ∧
        join u v = ρ xVar ∧
        ∀ b : D, (leR b (ρ xVar) ∧ ¬ leR (ρ xVar) b) →
          leR b u ∨ leR b v ∨ leR (ρ xVar) (join b u) ∨ leR (ρ xVar) (join b v) := by
  have huX : xVar + 1 ≠ xVar := by omega
  have hvX : xVar + 2 ≠ xVar := by omega
  have hvU : xVar + 2 ≠ xVar + 1 := by omega
  have hbX : xVar + 3 ≠ xVar := by omega
  have hbU : xVar + 3 ≠ xVar + 1 := by omega
  have hbV : xVar + 3 ≠ xVar + 2 := by omega
  have hwX : xVar + 4 ≠ xVar := by omega
  have hwU : xVar + 4 ≠ xVar + 1 := by omega
  have hwV : xVar + 4 ≠ xVar + 2 := by omega
  have hwB : xVar + 4 ≠ xVar + 3 := by omega
  have hJiff : ∀ a c y : D, (∀ w : D, leR a w ∧ leR c w → leR y w) ↔ leR y (join a c) := by
    intro a c y
    exact ⟨fun h => h (join a c) ⟨le_join_left a c, le_join_right a c⟩,
           fun h w ⟨ha, hc⟩ => le_trans h (join_lub ha hc)⟩
  unfold fTau
  simp only [eval, eval_and, eval_or, eval_fLt, update,
    ↓reduceIte, Ne.symm huX, Ne.symm hvX, Ne.symm hvU,
    Ne.symm hbX, Ne.symm hbU, Ne.symm hbV,
    Ne.symm hwX, Ne.symm hwU, Ne.symm hwV, Ne.symm hwB]
  constructor
  · rintro ⟨u, v, huLt, hvLt, hUV, hAllB⟩
    have hUVeq : join u v = ρ xVar :=
      le_antisymm (join_lub huLt.1 hvLt.1) ((hJiff u v (ρ xVar)).mp hUV)
    refine ⟨u, v, huLt, hvLt, hUVeq, fun b hbLt => ?_⟩
    rcases hAllB b hbLt with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ((hJiff b u (ρ xVar)).mp h3)))
    · exact Or.inr (Or.inr (Or.inr ((hJiff b v (ρ xVar)).mp h4)))
  · rintro ⟨u, v, huLt, hvLt, hUVeq, hAllB⟩
    refine ⟨u, v, huLt, hvLt, (hJiff u v (ρ xVar)).mpr (hUVeq ▸ le_refl _), fun b hbLt => ?_⟩
    rcases hAllB b hbLt with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ((hJiff b u (ρ xVar)).mpr h3)))
    · exact Or.inr (Or.inr (Or.inr ((hJiff b v (ρ xVar)).mpr h4)))

/--
  **`tau_false_of_end_extension` (Explicit 7-Element Poset Witness):**
  In any USL `(D, ≤, ∨)` with bottom `0`, if a degree `e` satisfies `LSExt leR join zero e`,
  then `¬ eval leR (fTau xVar) (e)`!
  Proof: given `u, v < e` with `u ∨ v = e`, apply `LSExt(e)` to the 4-element USL `U = {0, u, v, e}`
  and the 3 new elements `{b, bu, bv}` (`b < bu, bv < e`, `u < bu`, `v < bv`, `bu | v`, `bv | u`):
  no new element lies below `U \ {e}`, joins of `U` are preserved, and the realization gives
  `b < e` avoiding `≤ u`, `≤ v`, `e ≤ b ∨ u`, and `e ≤ b ∨ v`!
-/
theorem tau_false_of_end_extension {D : Type} (leR : D → D → Prop) (join : D → D → D) (zero e : D)
    (le_refl : ∀ a, leR a a)
    (le_trans : ∀ {a b c}, leR a b → leR b c → leR a c)
    (le_antisymm : ∀ {a b}, leR a b → leR b a → a = b)
    (le_join_left : ∀ a b, leR a (join a b))
    (le_join_right : ∀ a b, leR b (join a b))
    (join_lub : ∀ {a b c}, leR a c → leR b c → leR (join a b) c)
    (zero_le : ∀ a, leR zero a)
    (hExt : LSExt leR join zero e)
    (xVar : Nat) (ρ : Nat → D) (hρx : ρ xVar = e) :
    ¬ eval leR (fTau xVar) ρ := by
  intro hTau
  rcases (eval_tau_iff leR join le_refl le_trans le_antisymm le_join_left le_join_right join_lub xVar ρ).mp hTau with
    ⟨u, v, ⟨huLe, hNotEu⟩, ⟨hvLe, hNotEv⟩, hUV, hAllB⟩
  rw [hρx] at huLe hNotEu hvLe hNotEv hUV hAllB
  have hNotUV : ¬ leR u v := fun h => hNotEv (hUV ▸ join_lub h (le_refl v))
  have hNotVU : ¬ leR v u := fun h => hNotEu (hUV ▸ join_lub (le_refl u) h)
  have hZeroJoin : ∀ a, join zero a = a := fun a => le_antisymm (join_lub (zero_le a) (le_refl a)) (le_join_right zero a)
  have hJoinZero : ∀ a, join a zero = a := fun a => le_antisymm (join_lub (le_refl a) (zero_le a)) (le_join_left a zero)
  have hIdem : ∀ a, join a a = a := fun a => le_antisymm (join_lub (le_refl a) (le_refl a)) (le_join_left a a)
  have hJoinE : ∀ a, leR a e → join a e = e := fun a ha => le_antisymm (join_lub ha (le_refl e)) (le_join_right a e)
  have hEJoin : ∀ a, leR a e → join e a = e := fun a ha => le_antisymm (join_lub (le_refl e) ha) (le_join_left e a)
  have hComm : ∀ a b, join a b = join b a := fun a b =>
    le_antisymm (join_lub (le_join_right b a) (le_join_left b a))
                (join_lub (le_join_right a b) (le_join_left a b))
  let U : List D := [zero, u, v, e]
  -- Three new elements: `0 = b`, `1 = bu` (`≥ b, u`), `2 = bv` (`≥ b, v`).
  let leUB : D → Fin 3 → Prop := fun x i =>
    match i.val with
    | 0 => x = zero
    | 1 => x = zero ∨ x = u
    | _ => x = zero ∨ x = v
  let leBB : Fin 3 → Fin 3 → Prop := fun i j => i = j ∨ i.val = 0
  let leBU : Fin 3 → D → Prop := fun _ x => x = e
  have hUcl : ∀ x ∈ U, ∀ y ∈ U, join x y ∈ U := by
    intro x hx y hy
    simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with hx0 | hxu | hxv | hxe <;> rcases hy with hy0 | hyu | hyv | hye
    · rw [hx0, hy0]; left; exact hIdem zero
    · rw [hx0, hyu]; right; left; exact hZeroJoin u
    · rw [hx0, hyv]; right; right; left; exact hZeroJoin v
    · rw [hx0, hye]; right; right; right; exact hZeroJoin e
    · rw [hxu, hy0]; right; left; exact hJoinZero u
    · rw [hxu, hyu]; right; left; exact hIdem u
    · rw [hxu, hyv]; right; right; right; exact hUV
    · rw [hxu, hye]; right; right; right; exact hJoinE u huLe
    · rw [hxv, hy0]; right; right; left; exact hJoinZero v
    · rw [hxv, hyu]; right; right; right; rw [hComm]; exact hUV
    · rw [hxv, hyv]; right; right; left; exact hIdem v
    · rw [hxv, hye]; right; right; right; exact hJoinE v hvLe
    · rw [hxe, hy0]; right; right; right; exact hJoinZero e
    · rw [hxe, hyu]; right; right; right; exact hEJoin u huLe
    · rw [hxe, hyv]; right; right; right; exact hEJoin v hvLe
    · rw [hxe, hye]; right; right; right; exact hIdem e
  have hExtRes := hExt U (by simp [U]) (by simp [U])
    (fun x hx => by
      simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx0 | hxu | hxv | hxe
      · rw [hx0]; exact zero_le e
      · rw [hxu]; exact huLe
      · rw [hxv]; exact hvLe
      · rw [hxe]; exact le_refl e)
    hUcl 3 leUB leBB leBU
    (fun i => Or.inl rfl)
    (fun x _ i j h1 h2 => by
      rcases h2 with rfl | hi0
      · exact h1
      · dsimp only [leUB] at h1 ⊢
        rw [hi0] at h1
        match j with
        | ⟨0, _⟩ => exact h1
        | ⟨1, _⟩ => exact Or.inl h1
        | ⟨2, _⟩ => exact Or.inl h1)
    (fun i j l h1 h2 => by
      rcases h1 with rfl | hi0
      · exact h2
      · exact Or.inr hi0)
    (fun x hx y hy i hxy hyi => by
      simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      dsimp only [leUB] at hyi ⊢
      match i with
      | ⟨0, _⟩ =>
        rw [hyi] at hxy
        exact le_antisymm hxy (zero_le x)
      | ⟨1, _⟩ =>
        rcases hyi with hy0 | hyu
        · rw [hy0] at hxy; exact Or.inl (le_antisymm hxy (zero_le x))
        · rw [hyu] at hxy
          rcases hx with hx0 | hxu | hxv | hxe
          · exact Or.inl hx0
          · exact Or.inr hxu
          · rw [hxv] at hxy; exact False.elim (hNotVU hxy)
          · rw [hxe] at hxy; exact False.elim (hNotEu hxy)
      | ⟨2, _⟩ =>
        rcases hyi with hy0 | hyv
        · rw [hy0] at hxy; exact Or.inl (le_antisymm hxy (zero_le x))
        · rw [hyv] at hxy
          rcases hx with hx0 | hxu | hxv | hxe
          · exact Or.inl hx0
          · rw [hxu] at hxy; exact False.elim (hNotUV hxy)
          · exact Or.inr hxv
          · rw [hxe] at hxy; exact False.elim (hNotEv hxy))
    (fun _ _ _ => Iff.rfl)
    (fun i hTopI => by
      dsimp only [leUB] at hTopI
      match i with
      | ⟨0, _⟩ => exact hNotEu (hTopI ▸ zero_le u)
      | ⟨1, _⟩ =>
        rcases hTopI with h0 | hu
        · exact hNotEu (h0 ▸ zero_le u)
        · exact hNotEu (hu ▸ le_refl u)
      | ⟨2, _⟩ =>
        rcases hTopI with h0 | hv
        · exact hNotEv (h0 ▸ zero_le v)
        · exact hNotEv (hv ▸ le_refl v))
    (fun i => by
      dsimp only [leUB]
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact Or.inl rfl
      | ⟨2, _⟩ => exact Or.inl rfl)
    (fun x _ y _ i hxi hyi => by
      dsimp only [leUB] at hxi hyi ⊢
      match i with
      | ⟨0, _⟩ => rw [hxi, hyi]; exact hIdem zero
      | ⟨1, _⟩ =>
        rcases hxi with hx0 | hxu <;> rcases hyi with hy0 | hyu
        · rw [hx0, hy0]; exact Or.inl (hIdem zero)
        · rw [hx0, hyu]; exact Or.inr (hZeroJoin u)
        · rw [hxu, hy0]; exact Or.inr (hJoinZero u)
        · rw [hxu, hyu]; exact Or.inr (hIdem u)
      | ⟨2, _⟩ =>
        rcases hxi with hx0 | hxv <;> rcases hyi with hy0 | hyv
        · rw [hx0, hy0]; exact Or.inl (hIdem zero)
        · rw [hx0, hyv]; exact Or.inr (hZeroJoin v)
        · rw [hxv, hy0]; exact Or.inr (hJoinZero v)
        · rw [hxv, hyv]; exact Or.inr (hIdem v))
  rcases hExtRes with ⟨g, hgLeE, hgUB, hgBU, hgBB⟩
  let b := g ⟨0, by omega⟩
  let bu := g ⟨1, by omega⟩
  let bv := g ⟨2, by omega⟩
  have hbNotGeE : ¬ leR e b := by
    intro hle
    have h1 := (hgUB e (by simp [U]) ⟨0, by omega⟩).mp hle
    dsimp only [leUB] at h1
    exact hNotEu (h1 ▸ zero_le u)
  rcases hAllB b ⟨hgLeE ⟨0, by omega⟩, hbNotGeE⟩ with hbu | hbv | hCupU | hCupV
  · have hEq := (hgBU ⟨0, by omega⟩ u (by simp [U])).mp hbu
    exact hNotEu (hEq ▸ le_refl e)
  · have hEq := (hgBU ⟨0, by omega⟩ v (by simp [U])).mp hbv
    exact hNotEv (hEq ▸ le_refl e)
  · -- `e ≤ b ∨ u ≤ bu`, contradicting `¬ (e ≤ bu)`!
    have hbLeBu : leR b bu := (hgBB ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inr rfl)
    have huLeBu : leR u bu := (hgUB u (by simp [U]) ⟨1, by omega⟩).mpr (Or.inr rfl)
    have heLeBu : leR e bu := le_trans hCupU (join_lub hbLeBu huLeBu)
    have h1 := (hgUB e (by simp [U]) ⟨1, by omega⟩).mp heLeBu
    rcases h1 with h0 | hEqU
    · exact hNotEu (h0 ▸ zero_le u)
    · exact hNotEu (hEqU ▸ le_refl u)
  · -- `e ≤ b ∨ v ≤ bv`, contradicting `¬ (e ≤ bv)`!
    have hbLeBv : leR b bv := (hgBB ⟨0, by omega⟩ ⟨2, by omega⟩).mpr (Or.inr rfl)
    have hvLeBv : leR v bv := (hgUB v (by simp [U]) ⟨2, by omega⟩).mpr (Or.inr rfl)
    have heLeBv : leR e bv := le_trans hCupV (join_lub hbLeBv hvLeBv)
    have h1 := (hgUB e (by simp [U]) ⟨2, by omega⟩).mp heLeBv
    rcases h1 with h0 | hEqV
    · exact hNotEv (h0 ▸ zero_le v)
    · exact hNotEv (hEqV ▸ le_refl v)

/-! ### 6. Proposition B (`Σ₅` Budget) & Syntactic Totality Lemma -/

/--
  **PROPOSITION B (`Σ₅` One-Round Budget — Unconditional):**
  `∃A₁ [ α(A₁, x) ∧ ∀z ∃A₂ β(A₁, A₂, z) ]` is in `InSigma 5` whenever `α ∈ InPi 4` and `β ∈ InSigma 3`!
  Consequently, the outer `Assign(A₁)` may stay `Π₃` (or even `Π₄`); ONLY the inner clause `β`
  controls whether a one-round persistence architecture can drop from `Δ₆` to `Δ₅`.
-/
theorem sigma5_budget (A1 A2 : List Nat) (zVar : Nat) (α β : Formula)
    (hα : InPi 4 α) (hβ : InSigma 3 β) :
    InSigma 5 (exList A1 (Formula.and α (all zVar (exList A2 β)))) := by
  apply inSigma_exList
  apply inSigma_and
  · exact inSigma_of_inPi_succ hα
  · apply inSigma_of_inPi_succ
    apply inPi_all
    exact inPi_of_inSigma_succ (inSigma_exList hβ)

/--
  **SYNTACTIC TOTALITY LEMMA (Unconditional):**
  1. `∀u (Dom(u) → ∃y R(u, y))` is `InPi 2` whenever `Dom ∈ InSigma 2` and `R ∈ InSigma 1`.
  2. When `R` is only `InPi 1` or `InSigma 2` (and `Dom ∈ InSigma 3`), `∀u (Dom(u) → ∃y R(u, y))`
     lands in `InPi 3`.
-/
theorem totality_inPi2_of_sigma1_graph (uVar yVar : Nat) (Dom R : Formula)
    (hDom : InSigma 2 Dom) (hR : InSigma 1 R) :
    InPi 2 (all uVar (imp Dom (ex yVar R))) := by
  apply inPi_all
  apply inPi_imp hDom
  exact inPi_of_inSigma_succ (inSigma_ex hR)

theorem totality_inPi3_of_sigma2_graph (uVar yVar : Nat) (Dom R : Formula)
    (hDom : InSigma 3 Dom) (hR : InSigma 2 R) :
    InPi 3 (all uVar (imp Dom (ex yVar R))) := by
  apply inPi_all
  apply inPi_imp hDom
  exact inPi_of_inSigma_succ (inSigma_ex hR)

end Level2Confinement
end TuringObstructions
