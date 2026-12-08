/-
  TuringObstructions/LermanShoreKP.lean

  Lean 4.36 mechanization of the Lerman–Shore (1988, Trans. AMS 310) Σ₂ lower bound
  in pure L = {≤}: logic-free order-theoretic `LermanKPPoset` -> `kleene_post_end_extension`
  -> `toSigma2Homogeneity` -> `no_nonzero_sigma2_definable_of_lerman_kp`.
-/
import TuringObstructions.SyntaxBase

namespace TuringObstructions
namespace LermanShoreKP

open Formula

/-! ### 3. `Σ₂` Lower Bound: No Non-Zero Degree `d > 0` is `PrenexSigma 2`-Definable -/

/--
  Minimal structural property from Lerman's Initial Segment Theorem (1971)
  plus 1-generic end-extensions of finite upper semilattices (Kleene–Post /
  Lerman–Shore 1988): for any finite tuple of degrees `(d, a₁, …, aₖ)` with
  `d > 0`, there is a tuple `(d', a'₁, …, a'ₖ)` with `d' ≠ d` such that every
  universal (`PrenexPi 1`) formula true of `(d, a₁, …, aₖ)` remains true of
  `(d', a'₁, …, a'ₖ)`.
  (Note: the full `2^ℵ₀` cardinality statement is proved on paper in
  `docs/VERIFICATION_BOUNDARY.md`; the Lean theorem below formally derives non-singletonhood.)
-/
structure Sigma2Homogeneity (D : Type) (leR : D → D → Prop) (zero : D) where
  shift_preserving_pi1 : ∀ (xVar : Nat) (ρ : Nat → D),
    ρ xVar ≠ zero →
    ∀ (φ : Formula), Formula.PrenexPi 1 φ →
      Formula.eval leR φ ρ →
      ∃ ρ' : Nat → D, ρ' xVar ≠ ρ xVar ∧ Formula.eval leR φ ρ'

/--
  **`Σ₂` LOWER BOUND THEOREM:**
  In any partial order `(D, ≤, 0)` with Lerman initial-segment / 1-generic
  end-extension homogeneity, NO non-zero element `d ≠ 0` is uniquely defined
  by any `PrenexSigma 2` formula in pure `L = {≤}`!
-/
theorem no_nonzero_sigma2_definable {D : Type} (leR : D → D → Prop) (zero d : D)
    (H : Sigma2Homogeneity D leR zero) (hd : d ≠ zero)
    (xVar : Nat) (φ : Formula) (hSig2 : Formula.PrenexSigma 2 φ)
    (hFreeOnlyX : ∀ v, Formula.isFree v φ = true → v = xVar)
    (hDefines : ∀ ρ : Nat → D, Formula.eval leR φ ρ ↔ ρ xVar = d) : False := by
  -- Peel off the outer existential quantifier block of `PrenexSigma 2` by induction on `ψ`!
  have hPeel : ∀ (ψ : Formula), Formula.PrenexSigma 2 ψ →
      ∀ (ρ : Nat → D), Formula.eval leR ψ ρ → ρ xVar = d →
      ∃ (ρ' : Nat → D), ρ' xVar ≠ d ∧ Formula.eval leR ψ ρ' := by
    intro ψ
    induction ψ with
    | ex y χ ih =>
      intro hψ ρ hEval hx
      cases hψ with
      | lift hPi1 =>
        have hne : ρ xVar ≠ zero := by rw [hx]; exact hd
        rcases H.shift_preserving_pi1 xVar ρ hne (Formula.ex y χ) hPi1 hEval with ⟨ρ', hneq, hEval'⟩
        rw [hx] at hneq
        exact ⟨ρ', hneq, hEval'⟩
      | ex hχ =>
        rcases hEval with ⟨a, ha⟩
        by_cases hyx : y = xVar
        · subst hyx
          refine ⟨Formula.update ρ y zero, ?_, ⟨a, ?_⟩⟩
          · simp [Formula.update, hd.symm]
          · refine (Formula.eval_congr leR χ _ _ ?_).mp ha
            intro v _
            simp only [Formula.update]
            split <;> rfl
        · have hupd : Formula.update ρ y a xVar = d := by
            simp [Formula.update, Ne.symm hyx, hx]
          rcases ih hχ (Formula.update ρ y a) ha hupd with ⟨ρ', hneq, hEval'⟩
          refine ⟨ρ', hneq, ⟨ρ' y, ?_⟩⟩
          refine (Formula.eval_congr leR χ _ _ ?_).mp hEval'
          intro v _
          simp only [Formula.update]
          split
          · rename_i hvy; subst hvy; rfl
          · rfl
    | le _ _ =>
      intro hψ ρ hEval hx
      cases hψ with
      | lift hPi1 =>
        have hne : ρ xVar ≠ zero := by rw [hx]; exact hd
        rcases H.shift_preserving_pi1 xVar ρ hne _ hPi1 hEval with ⟨ρ', hneq, hEval'⟩
        rw [hx] at hneq
        exact ⟨ρ', hneq, hEval'⟩
    | bot =>
      intro _ _ hEval _
      exact False.elim hEval
    | imp _ _ _ _ =>
      intro hψ ρ hEval hx
      cases hψ with
      | lift hPi1 =>
        have hne : ρ xVar ≠ zero := by rw [hx]; exact hd
        rcases H.shift_preserving_pi1 xVar ρ hne _ hPi1 hEval with ⟨ρ', hneq, hEval'⟩
        rw [hx] at hneq
        exact ⟨ρ', hneq, hEval'⟩
    | all _ _ _ =>
      intro hψ ρ hEval hx
      cases hψ with
      | lift hPi1 =>
        have hne : ρ xVar ≠ zero := by rw [hx]; exact hd
        rcases H.shift_preserving_pi1 xVar ρ hne _ hPi1 hEval with ⟨ρ', hneq, hEval'⟩
        rw [hx] at hneq
        exact ⟨ρ', hneq, hEval'⟩
  let ρ0 : Nat → D := fun _ => d
  have hEval0 : Formula.eval leR φ ρ0 := (hDefines ρ0).mpr rfl
  rcases hPeel φ hSig2 ρ0 hEval0 rfl with ⟨ρ', hneq, hEval'⟩
  exact hneq ((hDefines ρ').mp hEval')

/-! ### 4. Logic-Free Order-Theoretic Derivation of `Sigma2Homogeneity` (Lerman 1971 + Kleene–Post 1954) -/

/--
  **Quantifier-Free Order-Isomorphism Invariance (Unconditional, Zero Axioms):**
  If `g : D → D` preserves and reflects `leR` on all values `ρ v` of free variables of a
  quantifier-free formula `θ`, then `θ` has the exact same truth value under `ρ` and `g ∘ ρ`.
-/
theorem eval_qf_of_order_iso {D : Type} (leR : D → D → Prop) (g : D → D) :
    ∀ (θ : Formula), Formula.isQF θ →
      ∀ (ρ : Nat → D),
        (∀ u v, Formula.isFree u θ = true → Formula.isFree v θ = true →
          (leR (g (ρ u)) (g (ρ v)) ↔ leR (ρ u) (ρ v))) →
        (Formula.eval leR θ (fun v => g (ρ v)) ↔ Formula.eval leR θ ρ) := by
  intro θ
  induction θ with
  | le x y =>
    intro _ ρ hIso
    exact hIso x y (by simp [Formula.isFree]) (by simp [Formula.isFree])
  | bot =>
    intro _ _ _
    exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro hQF ρ hIso
    have ⟨h1, h2⟩ : Formula.isQF φ ∧ Formula.isQF ψ := hQF
    have hI1 := ih1 h1 ρ fun u v hu hv =>
      hIso u v (by simp [Formula.isFree, hu]) (by simp [Formula.isFree, hv])
    have hI2 := ih2 h2 ρ fun u v hu hv =>
      hIso u v (by simp [Formula.isFree, hu]) (by simp [Formula.isFree, hv])
    simp only [Formula.eval]
    exact ⟨fun h hp => hI2.mp (h (hI1.mpr hp)), fun h hp => hI2.mpr (h (hI1.mp hp))⟩
  | all _ _ _ =>
    intro hQF
    exact False.elim hQF
  | ex _ _ _ =>
    intro hQF
    exact False.elim hQF

/-- Finite join of a list of elements in an upper semilattice with bottom `zero`. -/
def listJoin {D : Type} (join : D → D → D) (zero : D) : List D → D
  | []      => zero
  | a :: as => join a (listJoin join zero as)

/-- Finite upper-semilattice closure of a list `A` containing `zero`. -/
def joinClosure {D : Type} (join : D → D → D) (zero : D) : List D → List D
  | []      => [zero]
  | a :: as =>
    let rest := joinClosure join zero as
    rest ++ rest.map (join a)

/--
  **Purely Order-Theoretic, Zero-Logic Axioms for Lerman (1971) Initial Segments
  + Kleene–Post (1954) Mutual Generics:**
  Contains NO mention of `Formula`, `PrenexPi`, `PrenexSigma`, or `Formula.eval`.
  Every logical consequence (`Sigma2Homogeneity`, `no_nonzero_sigma2_definable`) is
  derived from this structure inside Lean 4!
-/
structure LermanKPPoset (D : Type) (leR : D → D → Prop) (zero : D) where
  le_refl      : ∀ x, leR x x
  le_trans     : ∀ {x y z}, leR x y → leR y z → leR x z
  le_antisymm  : ∀ {x y}, leR x y → leR y x → x = y
  zero_le      : ∀ x, leR zero x
  join         : D → D → D
  le_join_left  : ∀ x y, leR x (join x y)
  le_join_right : ∀ x y, leR y (join x y)
  join_lub      : ∀ {x y z}, leR x z → leR y z → leR (join x y) z
  /--
    **Lerman (1971) Initial Segment Shifting:**
    Every finite join-closed sub-USL `L` containing `zero` and `d ≠ zero` embeds
    as a downward-closed initial segment `e(L)` of `(D, leR)` with `e d ≠ d`.
  -/
  lerman_initial_segment :
    ∀ (L : List D), zero ∈ L → (∀ x ∈ L, ∀ y ∈ L, join x y ∈ L) →
      ∀ d ∈ L, d ≠ zero →
      ∃ e : D → D,
        e d ≠ d ∧
        (∀ a ∈ L, ∀ b ∈ L, leR (e a) (e b) ↔ leR a b) ∧
        (∀ a ∈ L, ∀ b ∈ L, e (join a b) = join (e a) (e b)) ∧
        (∀ y : D, ∀ a ∈ L, leR y (e a) → ∃ b ∈ L, y = e b)
  /--
    **Kleene–Post (1954) Mutual 1-Genericity over a Finite USL `L`:**
    For any finite `L` and `n`, there exist `n` elements `g : Fin n → D` mutually
    independent over `L`: joining any subset of `g` to `b ∈ L` adds no new elements of `L`
    below `b`, and never puts an excluded `g i` below `b ∨ ⋁_{j ∈ S} g j`.
  -/
  kleene_post_mutual_generic :
    ∀ (L : List D) (n : Nat),
      ∃ g : Fin n → D,
        (∀ a ∈ L, ∀ b ∈ L, ∀ S : List (Fin n),
          leR a (join b (listJoin join zero (S.map g))) → leR a b) ∧
        (∀ b ∈ L, ∀ S : List (Fin n), ∀ i : Fin n,
          i ∉ S → ¬ leR (g i) (join b (listJoin join zero (S.map g))))

namespace LermanKPPoset

variable {D : Type} {leR : D → D → Prop} {zero : D} (P : LermanKPPoset D leR zero)

theorem join_zero_right (x : D) : P.join x zero = x :=
  P.le_antisymm (P.join_lub (P.le_refl x) (P.zero_le x)) (P.le_join_left x zero)

theorem join_zero_left (x : D) : P.join zero x = x :=
  P.le_antisymm (P.join_lub (P.zero_le x) (P.le_refl x)) (P.le_join_right zero x)

theorem join_comm (x y : D) : P.join x y = P.join y x :=
  P.le_antisymm
    (P.join_lub (P.le_join_right y x) (P.le_join_left y x))
    (P.join_lub (P.le_join_right x y) (P.le_join_left x y))

theorem join_assoc (x y z : D) : P.join (P.join x y) z = P.join x (P.join y z) :=
  P.le_antisymm
    (P.join_lub
      (P.join_lub (P.le_join_left _ _) (P.le_trans (P.le_join_left _ _) (P.le_join_right _ _)))
      (P.le_trans (P.le_join_right _ _) (P.le_join_right _ _)))
    (P.join_lub
      (P.le_trans (P.le_join_left _ _) (P.le_join_left _ _))
      (P.join_lub (P.le_trans (P.le_join_right _ _) (P.le_join_left _ _)) (P.le_join_right _ _)))

theorem join_idem (x : D) : P.join x x = x :=
  P.le_antisymm (P.join_lub (P.le_refl x) (P.le_refl x)) (P.le_join_left x x)

theorem le_listJoin {x : D} {xs : List D} (hx : x ∈ xs) :
    leR x (listJoin P.join zero xs) := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [listJoin]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact P.le_join_left _ _
    · exact P.le_trans (ih hmem) (P.le_join_right _ _)

theorem listJoin_lub {xs : List D} {z : D} (h : ∀ x ∈ xs, leR x z) :
    leR (listJoin P.join zero xs) z := by
  induction xs with
  | nil => exact P.zero_le z
  | cons a as ih =>
    simp only [listJoin]
    exact P.join_lub (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem listJoin_mem_of_closed {L : List D} (h0 : zero ∈ L)
    (hCl : ∀ x ∈ L, ∀ y ∈ L, P.join x y ∈ L) :
    ∀ {xs : List D}, (∀ x ∈ xs, x ∈ L) → listJoin P.join zero xs ∈ L := by
  intro xs
  induction xs with
  | nil => intro _; exact h0
  | cons a as ih =>
    intro hmem
    simp only [listJoin]
    exact hCl a (hmem a (by simp)) _ (ih fun x hx => hmem x (by simp [hx]))

theorem zero_mem_joinClosure (A : List D) : zero ∈ joinClosure P.join zero A := by
  induction A with
  | nil => simp [joinClosure]
  | cons a as ih => simp [joinClosure, ih]

theorem subset_joinClosure (A : List D) : ∀ a ∈ A, a ∈ joinClosure P.join zero A := by
  induction A with
  | nil => intro _ h; cases h
  | cons a as ih =>
    intro x hx
    simp only [joinClosure, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Or.inr ⟨zero, P.zero_mem_joinClosure as, P.join_zero_right x⟩
    · exact Or.inl (ih x hmem)

theorem joinClosure_closed {D : Type} {leR : D → D → Prop} {zero : D}
    (P : LermanKPPoset D leR zero) (A : List D) :
    ∀ x ∈ joinClosure P.join zero A, ∀ y ∈ joinClosure P.join zero A,
      P.join x y ∈ joinClosure P.join zero A := by
  induction A with
  | nil =>
    intro x hx y hy
    simp only [joinClosure, List.mem_singleton] at hx hy ⊢
    subst hx; subst hy
    exact P.join_idem _
  | cons a as ih =>
    intro x hx y hy
    simp only [joinClosure, List.mem_append, List.mem_map] at hx hy ⊢
    rcases hx with hx0 | ⟨x0, hx0, rfl⟩
    · rcases hy with hy0 | ⟨y0, hy0, rfl⟩
      · exact Or.inl (ih x hx0 y hy0)
      · refine Or.inr ⟨P.join x y0, ih x hx0 y0 hy0, ?_⟩
        rw [← P.join_assoc, P.join_comm a x, P.join_assoc]
    · rcases hy with hy0 | ⟨y0, hy0, rfl⟩
      · refine Or.inr ⟨P.join x0 y, ih x0 hx0 y hy0, ?_⟩
        rw [P.join_assoc]
      · refine Or.inr ⟨P.join x0 y0, ih x0 hx0 y0 hy0, ?_⟩
        calc
          P.join a (P.join x0 y0)
              = P.join (P.join a a) (P.join x0 y0) := by rw [P.join_idem]
          _   = P.join a (P.join a (P.join x0 y0)) := by rw [P.join_assoc]
          _   = P.join a (P.join (P.join a x0) y0) := by rw [← P.join_assoc a x0 y0]
          _   = P.join a (P.join (P.join x0 a) y0) := by rw [P.join_comm a x0]
          _   = P.join a (P.join x0 (P.join a y0)) := by rw [P.join_assoc x0 a y0]
          _   = P.join (P.join a x0) (P.join a y0) := by rw [← P.join_assoc]

/--
  **Kleene–Post Finite End-Extension Embedding over a Lerman Initial Segment (Proved in Lean!):**
  Given a finite join-closed `L` (`zero ∈ L`), a Lerman initial segment `e : L → D`, and ANY
  finite list `Y : List D`, there exists a map `emb : D → D` such that:
  1. `emb (e a) = a` for all `a ∈ L`, and
  2. `emb` preserves and reflects `leR` on `e(L) ∪ Y`!
-/
theorem kleene_post_end_extension
    (L : List D) (h0 : zero ∈ L) (hCl : ∀ x ∈ L, ∀ y ∈ L, P.join x y ∈ L)
    (e : D → D)
    (hIso : ∀ a ∈ L, ∀ b ∈ L, leR (e a) (e b) ↔ leR a b)
    (hJoinE : ∀ a ∈ L, ∀ b ∈ L, e (P.join a b) = P.join (e a) (e b))
    (hInit : ∀ y : D, ∀ a ∈ L, leR y (e a) → ∃ b ∈ L, y = e b)
    (Y : List D) :
    ∃ emb : D → D,
      (∀ a ∈ L, emb (e a) = a) ∧
      (∀ x, ((∃ a ∈ L, x = e a) ∨ x ∈ Y) →
        ∀ y, ((∃ b ∈ L, y = e b) ∨ y ∈ Y) →
          (leR (emb x) (emb y) ↔ leR x y)) := by
  classical
  -- Helper: `e` is injective on `L` by antisymmetry.
  have hInj : ∀ a ∈ L, ∀ b ∈ L, e a = e b → a = b := fun a ha b hb heq =>
    P.le_antisymm
      ((hIso a ha b hb).mp (heq ▸ P.le_refl _))
      ((hIso b hb a ha).mp (heq ▸ P.le_refl _))
  -- Helper: `e zero` is below `e a` for all `a ∈ L`, and `e` commutes with `listJoin` on non-empty/zero.
  have hE_listJoin : ∀ (xs : List D), (∀ x ∈ xs, x ∈ L) →
      e (listJoin P.join zero xs) = listJoin P.join (e zero) (xs.map e) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hmem
      simp only [listJoin, List.map_cons]
      rw [hJoinE a (hmem a (by simp)) _ (P.listJoin_mem_of_closed h0 hCl fun x hx => hmem x (by simp [hx]))]
      rw [ih fun x hx => hmem x (by simp [hx])]
  -- Helper: `e zero ≤ y` for every `y` (actually: `e zero = zero` because `zero ≤ e zero` and `e(L)` is an initial segment!).
  have hE_zero : e zero = zero := by
    rcases hInit zero zero h0 (P.zero_le (e zero)) with ⟨b, hbL, hzb⟩
    have hle : leR (e zero) (e b) := (hIso zero h0 b hbL).mpr (P.zero_le b)
    rw [← hzb] at hle
    exact P.le_antisymm hle (P.zero_le _)
  -- Exact maximum lower bound in `L` for any `y : D`.
  let lowerMax : D → D := fun y =>
    listJoin P.join zero (L.filter (fun a => decide (leR (e a) y)))
  have hLowerMaxMem : ∀ y, lowerMax y ∈ L := fun y =>
    P.listJoin_mem_of_closed h0 hCl fun a ha => (List.mem_filter.mp ha).1
  have hELowerMaxLe : ∀ y, leR (e (lowerMax y)) y := by
    intro y
    simp only [lowerMax]
    rw [hE_listJoin _ (fun a ha => (List.mem_filter.mp ha).1), hE_zero]
    apply P.listJoin_lub
    intro z hz
    rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  have hLeLowerMax : ∀ y, ∀ a ∈ L, leR (e a) y → leR a (lowerMax y) := by
    intro y a haL hle
    apply P.le_listJoin
    exact List.mem_filter.mpr ⟨haL, decide_eq_true hle⟩
  have hLowerMaxMono : ∀ x y, leR x y → leR (lowerMax x) (lowerMax y) := by
    intro x y hxy
    apply P.listJoin_lub
    intro a ha
    have ⟨haL, hax⟩ := List.mem_filter.mp ha
    exact hLeLowerMax y a haL (P.le_trans (of_decide_eq_true hax) hxy)
  -- Pick `Y.length` mutually generic elements over `L`.
  rcases P.kleene_post_mutual_generic L Y.length with ⟨g, hGen1, hGen2⟩
  -- Subset of `Fin Y.length` of indices `i` with `Y[i] ∉ e(L)` and `Y[i] ≤ y`.
  let genSet : D → List (Fin Y.length) := fun y =>
    (List.finRange Y.length).filter (fun i =>
      decide (leR Y[i.1] y ∧ ¬ ∃ a ∈ L, Y[i.1] = e a))
  let emb : D → D := fun y =>
    if h : ∃ a ∈ L, y = e a then
      Classical.choose h
    else
      P.join (lowerMax y) (listJoin P.join zero ((genSet y).map g))
  have hEmbE : ∀ a ∈ L, emb (e a) = a := by
    intro a haL
    have hex : ∃ b ∈ L, e a = e b := ⟨a, haL, rfl⟩
    simp only [emb, dite_eq_left hex]
    have hSpec := Classical.choose_spec hex
    exact (hInj a haL (Classical.choose hex) hSpec.1 hSpec.2).symm
  refine ⟨emb, hEmbE, ?_⟩
  intro x hx y hy
  by_cases hxE : ∃ a ∈ L, x = e a
  · rcases hxE with ⟨a, haL, rfl⟩
    rw [hEmbE a haL]
    by_cases hyE : ∃ b ∈ L, y = e b
    · rcases hyE with ⟨b, hbL, rfl⟩
      rw [hEmbE b hbL]
      exact (hIso a haL b hbL).symm
    · simp only [emb, dite_eq_right hyE]
      constructor
      · intro hle
        have hleMax : leR a (lowerMax y) := hGen1 a haL (lowerMax y) (hLowerMaxMem y) (genSet y) hle
        exact P.le_trans ((hIso a haL (lowerMax y) (hLowerMaxMem y)).mpr hleMax) (hELowerMaxLe y)
      · intro hle
        exact P.le_trans (hLeLowerMax y a haL hle) (P.le_join_left _ _)
  · -- `x ∉ e(L)`, so `x ∈ Y`, hence `x = Y[ix]` for some `ix : Fin Y.length`!
    have hxY : x ∈ Y := hx.resolve_left hxE
    rcases List.getElem_of_mem hxY with ⟨ix, hixLt, rfl⟩
    let iFin : Fin Y.length := ⟨ix, hixLt⟩
    have hiInX : iFin ∈ genSet Y[ix] := by
      simp only [genSet, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨P.le_refl _, hxE⟩
    have hGiLeEmbX : leR (g iFin) (emb Y[ix]) := by
      simp only [emb, dite_eq_right hxE]
      exact P.le_trans (P.le_listJoin (List.mem_map.mpr ⟨iFin, hiInX, rfl⟩)) (P.le_join_right _ _)
    by_cases hyE : ∃ b ∈ L, y = e b
    · rcases hyE with ⟨b, hbL, rfl⟩
      rw [hEmbE b hbL]
      constructor
      · intro hle
        exfalso
        have hNot := hGen2 b hbL [] iFin (by simp)
        simp only [List.map_nil, listJoin, P.join_zero_right] at hNot
        exact hNot (P.le_trans hGiLeEmbX hle)
      · intro hle
        exfalso
        exact hxE (hInit Y[ix] b hbL hle)
    · simp only [emb, dite_eq_right hxE, dite_eq_right hyE]
      constructor
      · intro hle
        apply Classical.byContradiction
        intro hNotLe
        have hiNotY : iFin ∉ genSet y := by
          simp only [genSet, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          intro h
          exact hNotLe h.1
        have hNot := hGen2 (lowerMax y) (hLowerMaxMem y) (genSet y) iFin hiNotY
        have hGiLe : leR (g iFin) (P.join (lowerMax Y[ix]) (listJoin P.join zero ((genSet Y[ix]).map g))) := by
          simpa only [emb, dite_eq_right hxE] using hGiLeEmbX
        exact hNot (P.le_trans hGiLe hle)
      · intro hle
        apply P.join_lub
        · exact P.le_trans (hLowerMaxMono Y[ix] y hle) (P.le_join_left _ _)
        · refine P.le_trans (P.listJoin_lub ?_) (P.le_join_right _ _)
          intro z hz
          rcases List.mem_map.mp hz with ⟨j, hjX, rfl⟩
          apply P.le_listJoin
          refine List.mem_map.mpr ⟨j, ?_, rfl⟩
          simp only [genSet, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hjX ⊢
          exact ⟨P.le_trans hjX.1 hle, hjX.2⟩

/--
  **MAIN REDUCTION (Fixes Opus 5.5 Finding 3 — Zero Tautology!):**
  From the purely order-theoretic, logic-free `LermanKPPoset D leR zero` (Lerman 1971
  initial segments + Kleene–Post 1954 mutual generics), Lean **proves** `Sigma2Homogeneity D leR zero`!
-/
theorem toSigma2Homogeneity (P : LermanKPPoset D leR zero) : Sigma2Homogeneity D leR zero where
  shift_preserving_pi1 := by
    intro xVar ρ hxNe φ hPi1 hEval
    -- Collect all free-variable values of `φ` plus `ρ xVar`, and take their finite USL closure `L`.
    let bound : Nat := max (xVar + 1) (Formula.maxVar φ)
    let A : List D := (List.range bound).map ρ
    let L : List D := joinClosure P.join zero A
    have h0L : zero ∈ L := P.zero_mem_joinClosure A
    have hClL : ∀ x ∈ L, ∀ y ∈ L, P.join x y ∈ L := P.joinClosure_closed A
    have hInL : ∀ v, v < bound → ρ v ∈ L := fun v hv =>
      P.subset_joinClosure A (ρ v) (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
    have hxInL : ρ xVar ∈ L := hInL xVar (by omega)
    -- Apply Lerman (1971) initial-segment shifting to `(L, ρ xVar)`.
    rcases P.lerman_initial_segment L h0L hClL (ρ xVar) hxInL hxNe with
      ⟨e, hMove, hIso, hJoinE, hInit⟩
    let ρ' : Nat → D := fun v => e (ρ v)
    refine ⟨ρ', hMove, ?_⟩
    -- Peel the `∀`-block of `PrenexPi 1`, collecting universally chosen witnesses in `Y : List D`,
    -- then apply `kleene_post_end_extension` + `eval_qf_of_order_iso`!
    have hPi1Transfer :
        ∀ (ψ : Formula), Formula.PrenexPi 1 ψ →
          ∀ (ρ_t : Nat → D) (Y : List D),
            (∀ v, Formula.isFree v ψ = true →
              (∃ a ∈ L, ρ_t v = e a) ∨ ρ_t v ∈ Y) →
            (∀ emb : D → D,
              (∀ a ∈ L, emb (e a) = a) →
              (∀ x, ((∃ a ∈ L, x = e a) ∨ x ∈ Y) →
                ∀ y, ((∃ b ∈ L, y = e b) ∨ y ∈ Y) →
                  (leR (emb x) (emb y) ↔ leR x y)) →
              Formula.eval leR ψ (fun v => emb (ρ_t v))) →
            Formula.eval leR ψ ρ_t := by
      intro ψ
      induction ψ with
      | all x χ ih =>
        intro hP ρ_t Y hMem hAllEmb
        cases hP with
        | lift hSig0 =>
          cases hSig0 with
          | qf hQF => exact False.elim hQF
        | all hχ =>
          intro a'
          apply ih hχ (Formula.update ρ_t x a') (a' :: Y)
          · intro v hv
            by_cases hvx : v = x
            · subst hvx
              exact Or.inr (by simp [Formula.update])
            · have hvFree : Formula.isFree v (Formula.all x χ) = true := by
                simp [Formula.isFree, hvx, hv]
              simp only [Formula.update, hvx, ↓reduceIte]
              rcases hMem v hvFree with hL | hY
              · exact Or.inl hL
              · exact Or.inr (by simp [hY])
          · intro emb hEmbE hEmbIso
            have hAll := hAllEmb emb hEmbE (fun u hu v hv => hEmbIso u
              (hu.imp id (fun h => by simp [h])) v (hv.imp id (fun h => by simp [h])))
            have hInst := hAll (emb a')
            refine (Formula.eval_congr leR χ _ _ ?_).mp hInst
            intro v _
            simp only [Formula.update]
            split <;> rfl
      | le u v =>
        intro hP ρ_t Y hMem hAllEmb
        cases hP with
        | lift hSig0 =>
          cases hSig0 with
          | qf hQF =>
            rcases P.kleene_post_end_extension L h0L hClL e hIso hJoinE hInit Y with ⟨emb, hEmbE, hEmbIso⟩
            have hEv := hAllEmb emb hEmbE hEmbIso
            refine (eval_qf_of_order_iso leR emb _ hQF ρ_t ?_).mp hEv
            intro a b ha hb
            exact hEmbIso (ρ_t a) (hMem a ha) (ρ_t b) (hMem b hb)
      | bot =>
        intro _ ρ_t Y _ hAllEmb
        rcases P.kleene_post_end_extension L h0L hClL e hIso hJoinE hInit Y with ⟨emb, hEmbE, hEmbIso⟩
        exact hAllEmb emb hEmbE hEmbIso
      | imp φ1 φ2 _ _ =>
        intro hP ρ_t Y hMem hAllEmb
        cases hP with
        | lift hSig0 =>
          cases hSig0 with
          | qf hQF =>
            rcases P.kleene_post_end_extension L h0L hClL e hIso hJoinE hInit Y with ⟨emb, hEmbE, hEmbIso⟩
            have hEv := hAllEmb emb hEmbE hEmbIso
            refine (eval_qf_of_order_iso leR emb _ hQF ρ_t ?_).mp hEv
            intro a b ha hb
            exact hEmbIso (ρ_t a) (hMem a ha) (ρ_t b) (hMem b hb)
      | ex _ _ _ =>
        intro hP
        cases hP with
        | lift hSig0 =>
          cases hSig0 with
          | qf hQF => exact False.elim hQF
    have hFreeLt : ∀ v, Formula.isFree v φ = true → v < bound := by
      intro v hv
      have hlt : v < Formula.maxVar φ := by
        apply Classical.byContradiction
        intro hnot
        have hFalse := Formula.isFree_false_of_ge (Nat.le_of_not_lt hnot)
        rw [hv] at hFalse
        cases hFalse
      omega
    apply hPi1Transfer φ hPi1 ρ' []
    · intro v hv
      exact Or.inl ⟨ρ v, hInL v (hFreeLt v hv), rfl⟩
    · intro emb hEmbE _
      refine (Formula.eval_congr leR φ ρ (fun v => emb (ρ' v)) ?_).mp hEval
      intro v hv
      exact (hEmbE (ρ v) (hInL v (hFreeLt v hv))).symm

end LermanKPPoset

/--
  **`Σ₂` LOWER BOUND THEOREM (Derived from Logic-Free `LermanKPPoset`!):**
  In any upper semilattice `(D, ≤, 0)` satisfying the purely order-theoretic Lerman (1971)
  initial-segment shifting property and Kleene–Post (1954) mutual 1-genericity over finite USLs,
  NO non-zero element `d ≠ 0` is uniquely defined by any `PrenexSigma 2` formula in pure `L = {≤}`.
-/
theorem no_nonzero_sigma2_definable_of_lerman_kp {D : Type} (leR : D → D → Prop) (zero d : D)
    (P : LermanKPPoset D leR zero) (hd : d ≠ zero)
    (xVar : Nat) (φ : Formula) (hSig2 : Formula.PrenexSigma 2 φ)
    (hFreeOnlyX : ∀ v, Formula.isFree v φ = true → v = xVar)
    (hDefines : ∀ ρ : Nat → D, Formula.eval leR φ ρ ↔ ρ xVar = d) : False :=
  no_nonzero_sigma2_definable leR zero d P.toSigma2Homogeneity hd xVar φ hSig2 hFreeOnlyX hDefines

end LermanShoreKP
end TuringObstructions
