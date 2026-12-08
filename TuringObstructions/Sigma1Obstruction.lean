/-
  TuringObstructions/Sigma1Obstruction.lean

  Formalization of the Δ₅ Frontier Obstruction (Lemma C, Lemma D, and Theorem 3.A):
  Proves in Lean 4 (zero `sorry`, zero custom axioms) why the `Σ₂` bridge graph
  in a one-round Δ₆ persistence formula cannot simply be flattened to a `Σ₁` graph of the same
  shape to obtain `Δ₅` definability:

    1. **Lemma C (`lemma_C_shrinking`):** Elementary shrinking lemma for any
       conjunction of positive/negative order literals `(posLits, negLits)` in `{≤}`.
    2. **Lemma D (`lemma_D_growing`):** Dual growing lemma for upper-cone stability
       under joins with an external degree `v ≰ e`.
    3. **Theorem 3.A (`theorem_3A_sigma1_bridge_nogo`):** Given a cupping family
       below `e` above the join `j` of strictly-below witness coordinates (Lemma E,
       standard `E`-recursive forcing / Posner–Robinson 1981 when `j < e` and
       `j' ≤ e`), NO `Σ₁` conjunction of `{≤}`-literals can pin `e` from below!
       In particular, any `Σ₁` graph defining `f(u) = e` for `e ≥ 0'` MUST look
       inside the lower cone `< e` and exhibit witnesses whose join `j` satisfies
       `j = e` or `j' ≰ e`.

  Mechanized in standalone zero-dependency Lean 4.36 with explicit Nonempty witnesses.
-/

namespace TuringObstructions
namespace Sigma1Obstruction

/-- A quantifier-free conjunction of `{≤}` order literals: positive `(x, y)` means `x ≤ y`,
    negative `(x, y)` means `¬ (x ≤ y)`. Every `Σ₁` formula in `{≤}` is a finite disjunction
    of existential projections of such literal conjunctions (DNF). -/
structure OrderConj where
  posLits : List (Nat × Nat)
  negLits : List (Nat × Nat)

def OrderConj.sat {D : Type} (le : D → D → Prop) (C : OrderConj) (ρ : Nat → D) : Prop :=
  (∀ p ∈ C.posLits, le (ρ p.1) (ρ p.2)) ∧
  (∀ p ∈ C.negLits, ¬ le (ρ p.1) (ρ p.2))

def OrderConj.varsIn (C : OrderConj) (X : List Nat) : Prop :=
  (∀ p ∈ C.posLits, p.1 ∈ X ∧ p.2 ∈ X) ∧
  (∀ p ∈ C.negLits, p.1 ∈ X ∧ p.2 ∈ X)

/-! ### 1. Lemma C (Shrinking Lemma — Zero Custom Axioms) -/

/--
  **LEMMA C (SHRINKING LEMMA):**
  Let `C` be a conjunction of `{≤}`-literals over variables `X`, satisfied by `ρ` in a
  partial order `(D, ≤)` with target variable `eVar`. Let `B v := le (ρ v) (ρ eVar)` be
  the set of variables currently at or below `ρ eVar`. If `φ : D → D` satisfies:
    (1) `φ (ρ x) ≤ ρ x` for all `x ∈ B`;
    (2) `ρ x ≤ ρ y → φ (ρ x) ≤ φ (ρ y)` for all `x, y ∈ B`;
    (3) `¬ (ρ x ≤ ρ t) → ¬ (φ (ρ x) ≤ ρ t)` for all `x ∈ B`, `t ∈ X`;
  then extending `φ` by the identity off `B` (`ρ' v := if B v then φ (ρ v) else ρ v`)
  preserves `C.sat le ρ'`!
-/
theorem lemma_C_shrinking {D : Type} (le : D → D → Prop)
    (le_trans : ∀ {a b c : D}, le a b → le b c → le a c)
    (C : OrderConj) (X : List Nat) (hVars : C.varsIn X)
    (ρ : Nat → D) (eVar : Nat) (hSat : C.sat le ρ)
    (φ : D → D)
    (hDown : ∀ x, x ∈ X → le (ρ x) (ρ eVar) → le (φ (ρ x)) (ρ x))
    (hMono : ∀ x y, x ∈ X → y ∈ X → le (ρ x) (ρ eVar) → le (ρ y) (ρ eVar) →
      le (ρ x) (ρ y) → le (φ (ρ x)) (φ (ρ y)))
    (hNle  : ∀ x t, x ∈ X → t ∈ X → le (ρ x) (ρ eVar) →
      ¬ le (ρ x) (ρ t) → ¬ le (φ (ρ x)) (ρ t)) :
    letI := Classical.propDecidable
    let ρ' : Nat → D := fun v => if le (ρ v) (ρ eVar) then φ (ρ v) else ρ v
    C.sat le ρ' := by
  classical
  constructor
  · intro p hp
    have hxy := hSat.1 p hp
    have hmem := hVars.1 p hp
    by_cases h1 : le (ρ p.1) (ρ eVar) <;> by_cases h2 : le (ρ p.2) (ρ eVar)
    · simp only [h1, h2, ↓reduceIte]
      exact hMono p.1 p.2 hmem.1 hmem.2 h1 h2 hxy
    · simp only [h1, h2, ↓reduceIte]
      exact le_trans (hDown p.1 hmem.1 h1) hxy
    · exact False.elim (h1 (le_trans hxy h2))
    · simp only [h1, h2, ↓reduceIte]; exact hxy
  · intro p hp
    have hxy := hSat.2 p hp
    have hmem := hVars.2 p hp
    by_cases h1 : le (ρ p.1) (ρ eVar) <;> by_cases h2 : le (ρ p.2) (ρ eVar)
    · simp only [h1, h2, ↓reduceIte]
      intro hle
      exact hNle p.1 p.2 hmem.1 hmem.2 h1 hxy (le_trans hle (hDown p.2 hmem.2 h2))
    · simp only [h1, h2, ↓reduceIte]
      exact hNle p.1 p.2 hmem.1 hmem.2 h1 hxy
    · simp only [h1, h2, ↓reduceIte]
      intro hle
      exact hxy (le_trans hle (hDown p.2 hmem.2 h2))
    · simp only [h1, h2, ↓reduceIte]; exact hxy

/-! ### 2. Lemma D (Growing Lemma — Zero Custom Axioms) -/

/--
  **LEMMA D (GROWING LEMMA):**
  Dual to Lemma C for an upper semilattice `(D, ≤, ∨)`. Let `A v := le (ρ eVar) (ρ v)`
  be the variables at or above `ρ eVar`, and let `v : D`. If every negative literal
  `¬ (ρ t ≤ ρ x)` with `x ∈ A` survives joining `x` with `v` (`¬ (ρ t ≤ ρ x ∨ v)`),
  then `ρ' x := if A x then join (ρ x) v else ρ x` preserves `C.sat le ρ'`!
-/
theorem lemma_D_growing {D : Type} (le : D → D → Prop) (join : D → D → D)
    (le_trans : ∀ {a b c : D}, le a b → le b c → le a c)
    (le_join_left  : ∀ a b : D, le a (join a b))
    (le_join_right : ∀ a b : D, le b (join a b))
    (join_lub      : ∀ {a b c : D}, le a c → le b c → le (join a b) c)
    (C : OrderConj) (X : List Nat) (hVars : C.varsIn X)
    (ρ : Nat → D) (eVar : Nat) (hSat : C.sat le ρ) (v : D)
    (hNoCup : ∀ t x, t ∈ X → x ∈ X → le (ρ eVar) (ρ x) →
      ¬ le (ρ t) (ρ x) → ¬ le (ρ t) (join (ρ x) v)) :
    letI := Classical.propDecidable
    let ρ' : Nat → D := fun x => if le (ρ eVar) (ρ x) then join (ρ x) v else ρ x
    C.sat le ρ' := by
  classical
  constructor
  · intro p hp
    have hxy := hSat.1 p hp
    by_cases h1 : le (ρ eVar) (ρ p.1) <;> by_cases h2 : le (ρ eVar) (ρ p.2)
    · simp only [h1, h2, ↓reduceIte]
      exact join_lub (le_trans hxy (le_join_left _ _)) (le_join_right _ _)
    · exact False.elim (h2 (le_trans h1 hxy))
    · simp only [h1, h2, ↓reduceIte]
      exact le_trans hxy (le_join_left _ _)
    · simp only [h1, h2, ↓reduceIte]; exact hxy
  · intro p hp
    have hxy := hSat.2 p hp
    have hmem := hVars.2 p hp
    by_cases h1 : le (ρ eVar) (ρ p.1) <;> by_cases h2 : le (ρ eVar) (ρ p.2)
    · simp only [h1, h2, ↓reduceIte]
      intro hle
      exact hNoCup p.1 p.2 hmem.1 hmem.2 h2 hxy (le_trans (le_join_left _ _) hle)
    · simp only [h1, h2, ↓reduceIte]
      intro hle
      exact hxy (le_trans (le_join_left _ _) hle)
    · simp only [h1, h2, ↓reduceIte]
      exact hNoCup p.1 p.2 hmem.1 hmem.2 h2 hxy
    · simp only [h1, h2, ↓reduceIte]; exact hxy

/-! ### 3. Finite Pigeonhole & Theorem 3.A (Partial No-Go for `Σ₁` Bridge Graphs) -/

/--
  Finite pigeonhole for a list `L` of size `≤ m`: if each `t ∈ L` can cover at most one
  index `i : Fin (m + 1)`, then there exists an uncovered index `i : Fin (m + 1)`.
-/
private theorem fin_pigeonhole_uncovered {α : Type} (R : α → Nat → Prop)
    (L : List α)
    (hAtMostOne : ∀ t ∈ L, ∀ i j : Nat, R t i → R t j → i = j) :
    ∃ i : Nat, i ≤ L.length ∧ ∀ t ∈ L, ¬ R t i := by
  -- Proof by induction on L using a bijection-free counting argument over `List.range (L.length + 1)`.
  have hMain : ∀ (S : List Nat), S.Nodup → L.length < S.length →
      ∃ i ∈ S, ∀ t ∈ L, ¬ R t i := by
    induction L with
    | nil =>
      intro S _ hlen
      cases S with
      | nil => simp at hlen
      | cons a _ => exact ⟨a, by simp, fun _ ht => by simp at ht⟩
    | cons a as ih =>
      intro S hNodup hlen
      have hSubAtMost : ∀ t ∈ as, ∀ i j, R t i → R t j → i = j :=
        fun t ht => hAtMostOne t (List.mem_cons_of_mem a ht)
      classical
      by_cases hHit : ∃ i0 ∈ S, R a i0
      · rcases hHit with ⟨i0, hi0, hRai0⟩
        let S' := S.erase i0
        have hNodup' : S'.Nodup := List.Nodup.erase i0 hNodup
        have hLen' : as.length < S'.length := by
          dsimp only [S']
          rw [List.length_erase_of_mem hi0]
          simp only [List.length_cons] at hlen
          omega
        rcases ih hSubAtMost S' hNodup' hLen' with ⟨i, hiS', hNotAs⟩
        have hiNe : i ≠ i0 := by
          intro heq; subst heq
          exact (List.Nodup.not_mem_erase hNodup) hiS'
        have hiS : i ∈ S := List.mem_of_mem_erase hiS'
        refine ⟨i, hiS, fun t ht => ?_⟩
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht'
        · intro hRai; exact hiNe (hAtMostOne t (by simp) i i0 hRai hRai0)
        · exact hNotAs t ht'
      · have hLen' : as.length < S.length := by simp only [List.length_cons] at hlen; omega
        rcases ih hSubAtMost S hNodup hLen' with ⟨i, hiS, hNotAs⟩
        refine ⟨i, hiS, fun t ht => ?_⟩
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht'
        · intro hRai; exact hHit ⟨i, hiS, hRai⟩
        · exact hNotAs t ht'
  rcases hMain (List.range (L.length + 1)) List.nodup_range (by simp) with ⟨i, hiMem, hUncov⟩
  have hle : i ≤ L.length := by
    have hlt := List.mem_range.mp hiMem
    omega
  exact ⟨i, hle, hUncov⟩

/--
  **LEMMA E INTERFACE (Cupping Family below `e` above `j`, Posner–Robinson 1981 / `E`-recursive forcing):**
  Whenever `j < e` and `j' ≤ e` in `(D, ≤_T)`, for every `m : Nat` there exist `m + 1` degrees
  `z 0, ..., z m` strictly between `j` and `e` whose pairwise joins equal `e` (so any upper bound
  of two distinct `z i, z k` must bound `e`).
-/
structure HasCuppingFamily {D : Type} (le : D → D → Prop) (j e : D) (m : Nat) where
  z        : Nat → D
  gt_j     : ∀ i, i ≤ m → le j (z i) ∧ ¬ le (z i) j
  lt_e     : ∀ i, i ≤ m → le (z i) e ∧ ¬ le e (z i)
  cup_pair : ∀ i k, i ≤ m → k ≤ m → i ≠ k → ∀ t : D, le (z i) t → le (z k) t → le e t

/--
  **THEOREM 3.A (PARTIAL NO-GO FOR `Σ₁` BRIDGE GRAPHS — Zero Custom Axioms):**
  Let `C` be any conjunction of `{≤}`-literals over finite variable set `X` satisfied by `ρ`
  in a partial order `(D, ≤)`, with target variable `eVar ∈ X` (`e := ρ eVar`) distinct in
  value from every fixed variable (`fixed x → ρ x ≠ e`).
  Suppose `j : D` bounds every variable strictly below `e` (`∀ x ∈ X, ρ x ≤ e → ρ x ≠ e → ρ x ≤ j`),
  and `(j, e)` admits a cupping family of size `X.length + 1` (which holds whenever `j < e`
  and `j' ≤ e` by Lemma E).
  Then there exists a **strictly smaller** target `z < e` and a modified assignment `ρ'` such that:
    1. `ρ'` agrees with `ρ` on EVERY fixed variable (`∀ x, fixed x → ρ' x = ρ x`);
    2. `ρ' eVar = z` with `le z e ∧ ¬ le e z` (`z < e`);
    3. `C.sat le ρ'` STILL HOLDS!

  **Immediate Consequence for Δ₅:** No `Σ₁` formula of the bridge's shape (where all witnesses
  lie outside the strict lower cone `< e`, so `j = 0`) can pin any `e ≥ 0'` from below!
-/
theorem theorem_3A_sigma1_bridge_nogo {D : Type} (le : D → D → Prop)
    (le_refl     : ∀ a : D, le a a)
    (le_trans    : ∀ {a b c : D}, le a b → le b c → le a c)
    (le_antisymm : ∀ {a b : D}, le a b → le b a → a = b)
    (C : OrderConj) (X : List Nat) (hVars : C.varsIn X)
    (fixed : Nat → Prop) (ρ : Nat → D) (eVar : Nat)
    (hFixNe : ∀ x, fixed x → ρ x ≠ ρ eVar)
    (hSat : C.sat le ρ)
    (j : D) (hJBounds : ∀ x ∈ X, le (ρ x) (ρ eVar) → ρ x ≠ ρ eVar → le (ρ x) j)
    (cup : HasCuppingFamily le j (ρ eVar) X.length) :
    ∃ (z : D) (ρ' : Nat → D),
      le z (ρ eVar) ∧ ¬ le (ρ eVar) z ∧
      (∀ x, fixed x → ρ' x = ρ x) ∧
      ρ' eVar = z ∧
      C.sat le ρ' := by
  classical
  -- Filter X to variables `t` that do NOT bound `ρ eVar`: each can bound at most one `cup.z i`!
  let R : Nat → Nat → Prop := fun t i => i ≤ X.length ∧ ¬ le (ρ eVar) (ρ t) ∧ le (cup.z i) (ρ t)
  have hAtMost : ∀ t ∈ X, ∀ i k, R t i → R t k → i = k := by
    intro t _ i k ⟨hi, hne, hti⟩ ⟨hk, _, htk⟩
    apply Classical.byContradiction
    intro hneq
    exact hne (cup.cup_pair i k hi hk hneq (ρ t) hti htk)
  rcases fin_pigeonhole_uncovered R X hAtMost with ⟨i0, hi0Le, hUncov⟩
  let z := cup.z i0
  have hzLt : le z (ρ eVar) ∧ ¬ le (ρ eVar) z := cup.lt_e i0 hi0Le
  have hzGtJ : le j z ∧ ¬ le z j := cup.gt_j i0 hi0Le
  -- Define φ(x) := if x = ρ eVar then z else x
  let φ : D → D := fun d => if d = ρ eVar then z else d
  have hDown : ∀ x, x ∈ X → le (ρ x) (ρ eVar) → le (φ (ρ x)) (ρ x) := by
    intro x _ _
    dsimp only [φ]
    by_cases hEq : ρ x = ρ eVar
    · simp only [hEq, ↓reduceIte]; exact hzLt.1
    · simp only [hEq, ↓reduceIte]; exact le_refl _
  have hMono : ∀ x y, x ∈ X → y ∈ X → le (ρ x) (ρ eVar) → le (ρ y) (ρ eVar) →
      le (ρ x) (ρ y) → le (φ (ρ x)) (φ (ρ y)) := by
    intro x y hx _ hxe hye hxy
    dsimp only [φ]
    by_cases h1 : ρ x = ρ eVar <;> by_cases h2 : ρ y = ρ eVar
    · simp only [h1, h2, ↓reduceIte]; exact le_refl _
    · -- ρ eVar = ρ x ≤ ρ y ≤ ρ eVar contradicts ρ y ≠ ρ eVar!
      rw [h1] at hxy
      exact False.elim (h2 (le_antisymm hye hxy))
    · simp only [h1, h2, ↓reduceIte]
      exact le_trans (hJBounds x hx hxe h1) hzGtJ.1
    · simp only [h1, h2, ↓reduceIte]; exact hxy
  have hNle : ∀ x t, x ∈ X → t ∈ X → le (ρ x) (ρ eVar) →
      ¬ le (ρ x) (ρ t) → ¬ le (φ (ρ x)) (ρ t) := by
    intro x t _ ht _ hnt
    dsimp only [φ]
    by_cases hEq : ρ x = ρ eVar
    · simp only [hEq, ↓reduceIte]
      rw [hEq] at hnt
      intro hzt
      exact hUncov t ht ⟨hi0Le, hnt, hzt⟩
    · simp only [hEq, ↓reduceIte]; exact hnt
  let ρ' : Nat → D := fun v => if le (ρ v) (ρ eVar) then φ (ρ v) else ρ v
  refine ⟨z, ρ', hzLt.1, hzLt.2, ?_, ?_,
          lemma_C_shrinking le le_trans C X hVars ρ eVar hSat φ hDown hMono hNle⟩
  · intro x hfix
    dsimp only [ρ', φ]
    by_cases hle : le (ρ x) (ρ eVar)
    · simp only [hle, hFixNe x hfix, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
  · dsimp only [ρ', φ]
    simp only [le_refl, ↓reduceIte]

/-! ### 4. Coordinate-Configuration Shrinkability (Zero Custom Axioms) -/

/--
  An independent family of degrees indexed by an **admissible** (e.g., computable or cofinite —
  hence countable!) family `Adm` of subsets `S : Nat → Prop` of `Nat` containing `univ` and
  closed under single-column deletion `S \ {i}` (modeling `g_S := deg (⊕_{i ∈ S} G^[i])` for
  a 1-generic `G`, whose principal lower cone in `(D, ≤_T)` is countable).
-/
structure IndependentColumnFamily {D : Type} (le : D → D → Prop) where
  Adm       : (Nat → Prop) → Prop
  adm_univ  : Adm (fun _ => True)
  adm_erase : ∀ (S : Nat → Prop) (i : Nat), Adm S → Adm (fun k => S k ∧ k ≠ i)
  g         : (Nat → Prop) → D
  g_le_iff  : ∀ {S S' : Nat → Prop}, Adm S → Adm S' → (le (g S) (g S') ↔ ∀ k, S k → S' k)
  g_remove_join : ∀ (S : Nat → Prop) (i j : Nat) (t : D),
    Adm S → i ≠ j →
    le (g (fun k => S k ∧ k ≠ i)) t →
    le (g (fun k => S k ∧ k ≠ j)) t →
    le (g S) t

/--
  **COORDINATE-CONFIGURATION SHRINKABILITY (Zero Custom Axioms):**
  Let `fam` be an independent column family over a countable/admissible index class `fam.Adm`
  (`g_S ≤ g_{S'} ↔ S ⊆ S'` for admissible `S, S'`, and removing two different columns joins
  back to `g_S`). Let `C` be any conjunction of `{≤}`-literals over finite variable set `X`
  satisfied by `ρ`, where every variable `x ∈ X` with `ρ x ≤ g univ` is an admissible
  coordinate degree `ρ x = g S_x` (`fam.Adm S_x`), and `ρ eVar = g univ`.
  Then there exists a column `i0 : Nat` such that shrinking every coordinate variable
  by removing column `i0` (`g S ↦ g (S \ {i0})`) strictly shrinks `ρ eVar`
  (`g (univ \ {i0}) < g univ`) while preserving `C.sat le ρ'`!
-/
theorem coordinate_config_shrinkable {D : Type} (le : D → D → Prop)
    (le_trans : ∀ {a b c : D}, le a b → le b c → le a c)
    (fam : IndependentColumnFamily le)
    (C : OrderConj) (X : List Nat) (hVars : C.varsIn X)
    (ρ : Nat → D) (eVar : Nat) (hSat : C.sat le ρ)
    (hTarget : ρ eVar = fam.g (fun _ => True))
    (hCoords : ∀ x ∈ X, le (ρ x) (ρ eVar) → ∃ S : Nat → Prop, fam.Adm S ∧ ρ x = fam.g S) :
    ∃ (i0 : Nat) (ρ' : Nat → D),
      le (ρ' eVar) (fam.g (fun k => True ∧ k ≠ i0)) ∧
      le (ρ' eVar) (ρ eVar) ∧ ¬ le (ρ eVar) (ρ' eVar) ∧
      (∀ x ∈ X, ¬ le (ρ x) (ρ eVar) → ρ' x = ρ x) ∧
      C.sat le ρ' := by
  classical
  -- Choose a canonical admissible coordinate set `SOf x` for every `x ∈ X` below `ρ eVar`.
  let SOf : Nat → (Nat → Prop) := fun x =>
    if h : x ∈ X ∧ le (ρ x) (ρ eVar) then
      Classical.choose (hCoords x h.1 h.2)
    else
      fun _ => True
  have hSOf_adm : ∀ x, fam.Adm (SOf x) := by
    intro x
    dsimp only [SOf]
    split
    · rename_i h; exact (Classical.choose_spec (hCoords x h.1 h.2)).1
    · exact fam.adm_univ
  have hSOf_eq : ∀ x, x ∈ X → le (ρ x) (ρ eVar) → ρ x = fam.g (SOf x) := by
    intro x hx hle
    have h : x ∈ X ∧ le (ρ x) (ρ eVar) := ⟨hx, hle⟩
    simp only [SOf, dite_eq_left h]
    exact (Classical.choose_spec (hCoords x hx hle)).2
  let pairs : List (Nat × Nat) := X.flatMap (fun x => X.map (fun y => (x, y)))
  have hMemPairs : ∀ x ∈ X, ∀ y ∈ X, (x, y) ∈ pairs := by
    intro x hx y hy
    simp only [pairs, List.mem_flatMap, List.mem_map]
    exact ⟨x, hx, y, hy, rfl⟩
  let Bad : (Nat × Nat) → Nat → Prop := fun p i =>
    p.1 ∈ X ∧ p.2 ∈ X ∧ le (ρ p.1) (ρ eVar) ∧
    ¬ le (ρ p.1) (ρ p.2) ∧
    le (fam.g (fun k => SOf p.1 k ∧ k ≠ i)) (ρ p.2)
  have hAtMostOne : ∀ p ∈ pairs, ∀ i j : Nat, Bad p i → Bad p j → i = j := by
    intro ⟨x, y⟩ _ i j ⟨hx, _, hxE, hNotLe, hLeI⟩ ⟨_, _, _, _, hLeJ⟩
    apply Classical.byContradiction
    intro hne
    apply hNotLe
    rw [hSOf_eq x hx hxE]
    exact fam.g_remove_join (SOf x) i j (ρ y) (hSOf_adm x) hne hLeI hLeJ
  rcases fin_pigeonhole_uncovered Bad pairs hAtMostOne with ⟨i0, _, hGood⟩
  -- Define `φ : D → D` on admissible coordinate degrees by removing column `i0`.
  let φ : D → D := fun d =>
    if h : ∃ S : Nat → Prop, fam.Adm S ∧ d = fam.g S then
      fam.g (fun k => Classical.choose h k ∧ k ≠ i0)
    else
      d
  have hPhiLe : ∀ S : Nat → Prop, fam.Adm S →
      le (φ (fam.g S)) (fam.g (fun k => S k ∧ k ≠ i0)) ∧
      le (fam.g (fun k => S k ∧ k ≠ i0)) (φ (fam.g S)) := by
    intro S hS
    have hex : ∃ S' : Nat → Prop, fam.Adm S' ∧ fam.g S = fam.g S' := ⟨S, hS, rfl⟩
    simp only [φ, dite_eq_left hex]
    let S' : Nat → Prop := Classical.choose hex
    have hS' : fam.Adm S' := (Classical.choose_spec hex).1
    have hEq : fam.g S = fam.g S' := (Classical.choose_spec hex).2
    have hIff : ∀ k, S k ↔ S' k := by
      have h1 : le (fam.g S) (fam.g S') := by
        rw [hEq]; exact (fam.g_le_iff hS' hS').mpr (fun _ h => h)
      have h2 : le (fam.g S') (fam.g S) := by
        rw [hEq]; exact (fam.g_le_iff hS' hS').mpr (fun _ h => h)
      intro k
      exact ⟨(fam.g_le_iff hS hS').mp h1 k, (fam.g_le_iff hS' hS).mp h2 k⟩
    change le (fam.g (fun k => S' k ∧ k ≠ i0)) (fam.g (fun k => S k ∧ k ≠ i0)) ∧
           le (fam.g (fun k => S k ∧ k ≠ i0)) (fam.g (fun k => S' k ∧ k ≠ i0))
    constructor
    · exact (fam.g_le_iff (fam.adm_erase S' i0 hS') (fam.adm_erase S i0 hS)).mpr
        fun k ⟨hc, hne⟩ => ⟨(hIff k).mpr hc, hne⟩
    · exact (fam.g_le_iff (fam.adm_erase S i0 hS) (fam.adm_erase S' i0 hS')).mpr
        fun k ⟨hs, hne⟩ => ⟨(hIff k).mp hs, hne⟩
  have hDown : ∀ x, x ∈ X → le (ρ x) (ρ eVar) → le (φ (ρ x)) (ρ x) := by
    intro x hx hle
    rw [hSOf_eq x hx hle]
    exact le_trans (hPhiLe (SOf x) (hSOf_adm x)).1
      ((fam.g_le_iff (fam.adm_erase _ i0 (hSOf_adm x)) (hSOf_adm x)).mpr fun _ h => h.1)
  have hMono : ∀ x y, x ∈ X → y ∈ X → le (ρ x) (ρ eVar) → le (ρ y) (ρ eVar) →
      le (ρ x) (ρ y) → le (φ (ρ x)) (φ (ρ y)) := by
    intro x y hx hy hxE hyE hxy
    rw [hSOf_eq x hx hxE, hSOf_eq y hy hyE] at hxy ⊢
    have hSub : ∀ k, SOf x k → SOf y k := (fam.g_le_iff (hSOf_adm x) (hSOf_adm y)).mp hxy
    exact le_trans (hPhiLe (SOf x) (hSOf_adm x)).1
      (le_trans ((fam.g_le_iff (fam.adm_erase _ i0 (hSOf_adm x)) (fam.adm_erase _ i0 (hSOf_adm y))).mpr
                  fun k ⟨hk, hne⟩ => ⟨hSub k hk, hne⟩)
                (hPhiLe (SOf y) (hSOf_adm y)).2)
  have hNle : ∀ x t, x ∈ X → t ∈ X → le (ρ x) (ρ eVar) →
      ¬ le (ρ x) (ρ t) → ¬ le (φ (ρ x)) (ρ t) := by
    intro x t hx ht hxE hnt hlePhi
    have hleRem : le (fam.g (fun k => SOf x k ∧ k ≠ i0)) (ρ t) := by
      rw [hSOf_eq x hx hxE] at hlePhi
      exact le_trans (hPhiLe (SOf x) (hSOf_adm x)).2 hlePhi
    exact hGood (x, t) (hMemPairs x hx t ht) ⟨hx, ht, hxE, hnt, hleRem⟩
  let ρ' : Nat → D := fun v => if le (ρ v) (ρ eVar) then φ (ρ v) else ρ v
  have hReflTarget : le (ρ eVar) (ρ eVar) := by
    rw [hTarget]; exact (fam.g_le_iff fam.adm_univ fam.adm_univ).mpr fun _ h => h
  have hRho'Target : ρ' eVar = φ (fam.g (fun _ => True)) := by
    dsimp only [ρ']
    split
    · rw [hTarget]
    · rename_i h; exact False.elim (h hReflTarget)
  have hAdmEraseUniv : fam.Adm (fun k => True ∧ k ≠ i0) := fam.adm_erase _ i0 fam.adm_univ
  refine ⟨i0, ρ', ?_, ?_, ?_, ?_,
          lemma_C_shrinking le le_trans C X hVars ρ eVar hSat φ hDown hMono hNle⟩
  · rw [hRho'Target]
    exact (hPhiLe (fun _ => True) fam.adm_univ).1
  · rw [hRho'Target, hTarget]
    exact le_trans (hPhiLe (fun _ => True) fam.adm_univ).1
      ((fam.g_le_iff hAdmEraseUniv fam.adm_univ).mpr fun _ _ => trivial)
  · rw [hRho'Target, hTarget]
    intro hBack
    have hAll : le (fam.g (fun _ => True)) (fam.g (fun k => True ∧ k ≠ i0)) :=
      le_trans hBack (hPhiLe (fun _ => True) fam.adm_univ).1
    exact ((fam.g_le_iff fam.adm_univ hAdmEraseUniv).mp hAll i0 trivial).2 rfl
  · intro x _ hNot
    simp only [ρ', hNot, ↓reduceIte]

/-! ### 5. Theorem R: Minimal-Generated Isomorphism `J* ≅ I*` (Zero Custom Axioms) -/

/-- Minimal element of an upper semilattice with bottom `zero`. -/
def IsMinimal {α : Type} (le : α → α → Prop) (zero a : α) : Prop :=
  a ≠ zero ∧ ∀ z, le z a → z = zero ∨ z = a

/-- The minimal-generated sub-USL `J*`: finite joins of minimal elements (plus `0` if desired, here non-empty joins of minimal elements). -/
inductive MinGen {α : Type} (le : α → α → Prop) (join : α → α → α) (zero : α) : α → Prop where
  | atom : ∀ {a}, IsMinimal le zero a → MinGen le join zero a
  | join : ∀ {p q}, MinGen le join zero p → MinGen le join zero q → MinGen le join zero (join p q)

/--
  **Four `Π₂` Axioms (`A7`, `GenJoin`, `PR`, `MinSurj`):**
  An ideal-valued map `Θ : J → D → Prop` between upper semilattices `(J, leJ, joinJ, zeroJ)`
  and `(D, leD, joinD, zeroD)` with target ideal `I ⊆ D` satisfying the 4 genuine `Π₂` axioms.
-/
structure RouteBModel (J D : Type) where
  leJ       : J → J → Prop
  leJ_refl  : ∀ x, leJ x x
  leJ_trans : ∀ {x y z}, leJ x y → leJ y z → leJ x z
  joinJ     : J → J → J
  leJ_join_left  : ∀ x y, leJ x (joinJ x y)
  leJ_join_right : ∀ x y, leJ y (joinJ x y)
  joinJ_lub      : ∀ {x y z}, leJ x z → leJ y z → leJ (joinJ x y) z
  zeroJ     : J
  zeroJ_le  : ∀ x, leJ zeroJ x
  leD       : D → D → Prop
  leD_refl  : ∀ x, leD x x
  leD_trans : ∀ {x y z}, leD x y → leD y z → leD x z
  leD_antisymm : ∀ {x y}, leD x y → leD y x → x = y
  joinD     : D → D → D
  leD_join_left  : ∀ x y, leD x (joinD x y)
  leD_join_right : ∀ x y, leD y (joinD x y)
  joinD_lub      : ∀ {x y z}, leD x z → leD y z → leD (joinD x y) z
  zeroD     : D
  zeroD_le  : ∀ x, leD zeroD x
  I         : D → Prop
  I_down    : ∀ {x y}, I y → leD x y → I x
  I_join    : ∀ {x y}, I x → I y → I (joinD x y)
  Θ         : J → D → Prop
  Θ_sub_I   : ∀ u d, Θ u d → I d
  Θ_down    : ∀ u {d d'}, Θ u d' → leD d d' → Θ u d
  Θ_directed : ∀ u d1 d2, Θ u d1 → Θ u d2 → Θ u (joinD d1 d2)
  Θ_mono    : ∀ {u v}, leJ u v → ∀ d, Θ u d → Θ v d
  /-- **A7:** For every minimal `a ∈ J`, `Θ(a) = {0, m_a}` with `m_a ≠ 0`. -/
  A7        : ∀ a, IsMinimal leJ zeroJ a → ∃ m : D, m ≠ zeroD ∧ ∀ d, Θ a d ↔ d = zeroD ∨ d = m
  /-- **GenJoin:** Joining two codes cannot exceed the join of any pair of their tops. -/
  GenJoin   : ∀ p q d d1 d2, Θ (joinJ p q) d → Θ p d1 → Θ q d2 → ¬ leD d (joinD d1 d2) →
    (∃ e, Θ p e ∧ ¬ leD e d1) ∨ (∃ e, Θ q e ∧ ¬ leD e d2)
  /-- **PR (Partial Reflection):** If `u ≰_J v` and `e ∈ Θ(v)`, either `e` is not top of `Θ(v)` or some `d ∈ Θ(u)` escapes `≤ e`. -/
  PR        : ∀ u v e, ¬ leJ u v → Θ v e →
    (∃ e', Θ v e' ∧ ¬ leD e' e) ∨ (∃ d, Θ u d ∧ ¬ leD d e)
  /-- **MinSurj:** Every minimal degree in `I` lies in `Θ(a)` for some minimal `a ∈ J`. -/
  MinSurj   : ∀ m, I m → IsMinimal leD zeroD m → ∃ a, IsMinimal leJ zeroJ a ∧ Θ a m

/-- `Θ(w)` is principal with top `t`: `∀ d, Θ w d ↔ leD d t`. -/
def HasTop {J D : Type} (M : RouteBModel J D) (w : J) (t : D) : Prop :=
  ∀ d : D, M.Θ w d ↔ M.leD d t

/--
  **THEOREM R (Zero Custom Axioms):**
  In any `RouteBModel J D` satisfying the 4 genuine `Π₂` axioms (`A7`, `GenJoin`, `PR`, `MinSurj`):
  1. For every minimal-generated `w ∈ J*`, `Θ(w)` is principal with a unique top `g(w) ∈ I*`;
  2. `g` preserves joins (`g(p ∨ q) = g(p) ∨ g(q)`) and maps minimal atoms of `J` to minimal atoms of `D` in `I`;
  3. `g : J* → I*` is a surjective order-isomorphism (`u ≤_J v ↔ g(u) ≤_D g(v)` for all `u, v ∈ J*`);
  4. **Extension Persistence:** If another model `M₂` on the same posets satisfies `Θ₁(u) ⊆ Θ₂(u)` for
     all `u`, then `g₂(w) = g₁(w)` for EVERY `w ∈ J*`!
-/
theorem theorem_R_principal_and_iso {J D : Type} (M : RouteBModel J D) :
    (∀ w, MinGen M.leJ M.joinJ M.zeroJ w →
      ∃ t : D, HasTop M w t ∧ M.I t ∧ MinGen M.leD M.joinD M.zeroD t) ∧
    (∀ u v tu tv, HasTop M u tu → HasTop M v tv → (M.leJ u v ↔ M.leD tu tv)) ∧
    (∀ p q tp tq, HasTop M p tp → HasTop M q tq → HasTop M (M.joinJ p q) (M.joinD tp tq)) ∧
    (∀ t, M.I t → MinGen M.leD M.joinD M.zeroD t →
      ∃ w, MinGen M.leJ M.joinJ M.zeroJ w ∧ HasTop M w t) := by
  have hJoinTop : ∀ p q tp tq, HasTop M p tp → HasTop M q tq →
      HasTop M (M.joinJ p q) (M.joinD tp tq) := by
    intro p q tp tq hp hq d
    constructor
    · intro hd
      apply Classical.byContradiction
      intro hNot
      have htp : M.Θ p tp := (hp tp).mpr (M.leD_refl tp)
      have htq : M.Θ q tq := (hq tq).mpr (M.leD_refl tq)
      rcases M.GenJoin p q d tp tq hd htp htq hNot with ⟨e, he, hne⟩ | ⟨e, he, hne⟩
      · exact hne ((hp e).mp he)
      · exact hne ((hq e).mp he)
    · intro hle
      have htp : M.Θ (M.joinJ p q) tp := M.Θ_mono (M.leJ_join_left p q) tp ((hp tp).mpr (M.leD_refl tp))
      have htq : M.Θ (M.joinJ p q) tq := M.Θ_mono (M.leJ_join_right p q) tq ((hq tq).mpr (M.leD_refl tq))
      exact M.Θ_down (M.joinJ p q) (M.Θ_directed (M.joinJ p q) tp tq htp htq) hle
  have hAtomTop : ∀ a, IsMinimal M.leJ M.zeroJ a →
      ∃ m : D, HasTop M a m ∧ M.I m ∧ IsMinimal M.leD M.zeroD m := by
    intro a ha
    rcases M.A7 a ha with ⟨m, hmNe, hmSpec⟩
    have hmIn : M.Θ a m := (hmSpec m).mpr (Or.inr rfl)
    have hmMin : IsMinimal M.leD M.zeroD m := by
      refine ⟨hmNe, fun z hzm => (hmSpec z).mp (M.Θ_down a hmIn hzm)⟩
    refine ⟨m, ?_, M.Θ_sub_I a m hmIn, hmMin⟩
    intro d
    rw [hmSpec d]
    constructor
    · rintro (rfl | rfl)
      · exact M.zeroD_le _
      · exact M.leD_refl _
    · exact hmMin.2 d
  have hExTop : ∀ w, MinGen M.leJ M.joinJ M.zeroJ w →
      ∃ t : D, HasTop M w t ∧ M.I t ∧ MinGen M.leD M.joinD M.zeroD t := by
    intro w hw
    induction hw with
    | atom ha =>
      rcases hAtomTop _ ha with ⟨m, hTop, hIm, hMin⟩
      exact ⟨m, hTop, hIm, MinGen.atom hMin⟩
    | join _ _ ih1 ih2 =>
      rcases ih1 with ⟨t1, hT1, hI1, hMG1⟩
      rcases ih2 with ⟨t2, hT2, hI2, hMG2⟩
      exact ⟨M.joinD t1 t2, hJoinTop _ _ t1 t2 hT1 hT2, M.I_join hI1 hI2, MinGen.join hMG1 hMG2⟩
  have hOrder : ∀ u v tu tv, HasTop M u tu → HasTop M v tv → (M.leJ u v ↔ M.leD tu tv) := by
    intro u v tu tv hu hv
    constructor
    · intro huv
      exact (hv tu).mp (M.Θ_mono huv tu ((hu tu).mpr (M.leD_refl tu)))
    · intro hle
      apply Classical.byContradiction
      intro hNot
      have htv : M.Θ v tv := (hv tv).mpr (M.leD_refl tv)
      rcases M.PR u v tv hNot htv with ⟨e', he', hne'⟩ | ⟨d, hd, hnd⟩
      · exact hne' ((hv e').mp he')
      · exact hnd (M.leD_trans ((hu d).mp hd) hle)
  have hSurj : ∀ t, M.I t → MinGen M.leD M.joinD M.zeroD t →
      ∃ w, MinGen M.leJ M.joinJ M.zeroJ w ∧ HasTop M w t := by
    intro t htI htMG
    induction htMG with
    | atom hMin =>
      rename_i m0
      rcases M.MinSurj m0 htI hMin with ⟨a, haMin, haMem⟩
      rcases hAtomTop a haMin with ⟨m, hTop, _, hmMin⟩
      have hEq : m0 = m := by
        rcases hmMin.2 m0 ((hTop m0).mp haMem) with h0 | heq
        · exact False.elim (hMin.1 h0)
        · exact heq
      rw [hEq]
      exact ⟨a, MinGen.atom haMin, hTop⟩
    | join _ _ ih1 ih2 =>
      rename_i t1 t2 _ _
      rcases ih1 (M.I_down htI (M.leD_join_left t1 t2)) with ⟨w1, hW1, hT1⟩
      rcases ih2 (M.I_down htI (M.leD_join_right t1 t2)) with ⟨w2, hW2, hT2⟩
      exact ⟨M.joinJ w1 w2, MinGen.join hW1 hW2, hJoinTop w1 w2 t1 t2 hT1 hT2⟩
  exact ⟨hExTop, hOrder, hJoinTop, hSurj⟩

/--
  **THEOREM R(4) PERSISTENCE ALONG AN EXTENSION `ι : J₁ → J₂` (Zero Custom Axioms):**
  If `ι : J₁ → J₂` preserves joins and minimality (`IsMinimal`), `M₁` and `M₂` share the ambient
  join/zero on `D`, and `∀ u d, M₁.Θ u d → M₂.Θ (ι u) d`, then for every minimal-generated code
  `w ∈ J₁*`, the unique Theorem-R tops agree: `HasTop M1 w t1 → HasTop M2 (ι w) t2 → t2 = t1`.
  (Note: Theorem R produces an isomorphism `J* ≅ I*` with persistence under extension; forcing
  `g = id` on `D_T` requires additional rigidity/avoidance beyond `RouteBModel`.)
-/
theorem minGen_map {J1 J2 D : Type} (M1 : RouteBModel J1 D) (M2 : RouteBModel J2 D)
    (ι : J1 → J2)
    (hJoin : ∀ p q, ι (M1.joinJ p q) = M2.joinJ (ι p) (ι q))
    (hMin : ∀ a, IsMinimal M1.leJ M1.zeroJ a → IsMinimal M2.leJ M2.zeroJ (ι a)) :
    ∀ w, MinGen M1.leJ M1.joinJ M1.zeroJ w → MinGen M2.leJ M2.joinJ M2.zeroJ (ι w) := by
  intro w hw
  induction hw with
  | atom ha => exact MinGen.atom (hMin _ ha)
  | join _ _ ih1 ih2 => rw [hJoin]; exact MinGen.join ih1 ih2

theorem theorem_R_persistence_along {J1 J2 D : Type}
    (M1 : RouteBModel J1 D) (M2 : RouteBModel J2 D) (ι : J1 → J2)
    (hJoin : ∀ p q, ι (M1.joinJ p q) = M2.joinJ (ι p) (ι q))
    (hMin : ∀ a, IsMinimal M1.leJ M1.zeroJ a → IsMinimal M2.leJ M2.zeroJ (ι a))
    (hJoinD : M2.joinD = M1.joinD) (hZeroD : M2.zeroD = M1.zeroD)
    (hSub : ∀ u d, M1.Θ u d → M2.Θ (ι u) d) :
    ∀ w, MinGen M1.leJ M1.joinJ M1.zeroJ w →
      ∀ t1 t2, HasTop M1 w t1 → HasTop M2 (ι w) t2 → t2 = t1 := by
  intro w hw
  induction hw with
  | atom ha =>
    rename_i a0
    intro t1 t2 hT1 hT2
    have h1In1 : M1.Θ a0 t1 := (hT1 t1).mpr (M1.leD_refl t1)
    have h1In2 : M2.Θ (ι a0) t1 := hSub a0 t1 h1In1
    rcases M1.A7 a0 ha with ⟨m1, hm1Ne, hm1Spec⟩
    have hm1Eq : t1 = m1 := by
      have hm1Le : M1.leD m1 t1 := (hT1 m1).mp ((hm1Spec m1).mpr (Or.inr rfl))
      rcases (hm1Spec t1).mp h1In1 with rfl | heq
      · exact False.elim (hm1Ne (M1.leD_antisymm hm1Le (M1.zeroD_le _)))
      · exact heq
    rcases M2.A7 (ι a0) (hMin a0 ha) with ⟨m2, hm2Ne, hm2Spec⟩
    have hm2Eq : t2 = m2 := by
      have h2In2 : M2.Θ (ι a0) t2 := (hT2 t2).mpr (M2.leD_refl t2)
      have hm2Le : M2.leD m2 t2 := (hT2 m2).mp ((hm2Spec m2).mpr (Or.inr rfl))
      rcases (hm2Spec t2).mp h2In2 with rfl | heq
      · exact False.elim (hm2Ne (M2.leD_antisymm hm2Le (M2.zeroD_le _)))
      · exact heq
    rcases (hm2Spec t1).mp h1In2 with h0 | heq
    · exfalso
      rw [hZeroD] at h0
      exact hm1Ne (hm1Eq ▸ h0)
    · rw [hm2Eq, heq]
  | join _ _ ih1 ih2 =>
    rename_i p q hp hq
    intro t1 t2 hT1 hT2
    rcases (theorem_R_principal_and_iso M1).1 p hp with ⟨tp1, hTp1, _, _⟩
    rcases (theorem_R_principal_and_iso M1).1 q hq with ⟨tq1, hTq1, _, _⟩
    have hp2 := minGen_map M1 M2 ι hJoin hMin p hp
    have hq2 := minGen_map M1 M2 ι hJoin hMin q hq
    rcases (theorem_R_principal_and_iso M2).1 (ι p) hp2 with ⟨tp2, hTp2, _, _⟩
    rcases (theorem_R_principal_and_iso M2).1 (ι q) hq2 with ⟨tq2, hTq2, _, _⟩
    have hEqP : tp2 = tp1 := ih1 tp1 tp2 hTp1 hTp2
    have hEqQ : tq2 = tq1 := ih2 tq1 tq2 hTq1 hTq2
    have hTop1' : HasTop M1 (M1.joinJ p q) (M1.joinD tp1 tq1) :=
      (theorem_R_principal_and_iso M1).2.2.1 p q tp1 tq1 hTp1 hTq1
    have hTop2' : HasTop M2 (M2.joinJ (ι p) (ι q)) (M2.joinD tp2 tq2) :=
      (theorem_R_principal_and_iso M2).2.2.1 (ι p) (ι q) tp2 tq2 hTp2 hTq2
    have hT1Eq : t1 = M1.joinD tp1 tq1 :=
      M1.leD_antisymm
        ((hTop1' t1).mp ((hT1 t1).mpr (M1.leD_refl t1)))
        ((hT1 _).mp ((hTop1' _).mpr (M1.leD_refl _)))
    have hTop2'' : HasTop M2 (ι (M1.joinJ p q)) (M1.joinD tp1 tq1) := by
      rw [hJoin, ← hJoinD, ← hEqP, ← hEqQ]; exact hTop2'
    have hT2Eq : t2 = M1.joinD tp1 tq1 :=
      M2.leD_antisymm
        ((hTop2'' t2).mp ((hT2 t2).mpr (M2.leD_refl t2)))
        ((hT2 _).mp ((hTop2'' _).mpr (M2.leD_refl _)))
    rw [hT2Eq, hT1Eq]

/--
  **THEOREM R(4) PERSISTENCE (Special Case `ι = id`):**
  Immediate specialization of `theorem_R_persistence_along` when `M₁` and `M₂` share the same code type `J`.
-/
theorem theorem_R_persistence {J D : Type} (M1 M2 : RouteBModel J D)
    (hLeJ : M2.leJ = M1.leJ) (hJoinJ : M2.joinJ = M1.joinJ) (hZeroJ : M2.zeroJ = M1.zeroJ)
    (hJoinD : M2.joinD = M1.joinD) (hZeroD : M2.zeroD = M1.zeroD)
    (hSub : ∀ u d, M1.Θ u d → M2.Θ u d) :
    ∀ w, MinGen M1.leJ M1.joinJ M1.zeroJ w →
      ∀ t1 t2, HasTop M1 w t1 → HasTop M2 w t2 → t2 = t1 :=
  theorem_R_persistence_along M1 M2 id
    (fun p q => by show M1.joinJ p q = M2.joinJ p q; rw [hJoinJ])
    (fun a ha => by show IsMinimal M2.leJ M2.zeroJ a; rw [hLeJ, hZeroJ]; exact ha)
    hJoinD hZeroD hSub

/-! ### 6. Zero-Extension-Round Coding Obstruction (Why `ExtClause` Is Needed Below `Δ₆`) -/

/--
  Abstract 0-round ideal-isomorphism coding schema (modeling an isomorphism-invariant predicate
  `Valid` on countable ideals without a persistence/extension round) for a **nonzero** target `d ≠ zero`:
  - Because any order-isomorphism between downward-closed ideals containing a least element `zero`
    fixes `zero`, `d ≠ zero` is mathematically necessary (indeed, `∀ I f, Valid I f → f u_0 = x`
    defines `{zero}`).
  - **Ideal Re-Embedding + Avoidance (`ideal_reembed_shift`):** For `d ≠ zero`, every countable ideal
    `I ⊆ D` containing `d` admits an order-isomorphism `σ : I ≃ S` onto a countable ideal `S ⊆ D`
    with `σ d ≠ d` (in `D_T`, ideal re-embedding comes from Lachlan–Lebeuf 1976 / Lerman 1983
    combined with avoiding `d` on a disjoint copy).
  - Note: `Valid` and `IsCountableIdeal` are abstract interface fields (not wired to `Formula.eval`);
    this record captures the pure isomorphism-invariance mechanism explaining why 0-round coding
    cannot isolate a nonzero degree `d ≠ 0`.
-/
structure ZeroRoundIdealCoding (J D : Type) (leJ : J → J → Prop) (leD : D → D → Prop)
    (zero : D) (u_d : J) (d : D) where
  zero_le          : ∀ x : D, leD zero x
  hdNeZero         : d ≠ zero
  IsCountableIdeal : (D → Prop) → Prop
  Valid : (I : D → Prop) → (J → D) → Prop
  /-- Every valid model gives an order-isomorphism `f : J ≃ I` onto a countable ideal `I`. -/
  valid_iso : ∀ I f, Valid I f →
    IsCountableIdeal I ∧ (∀ u, I (f u)) ∧ (∀ y, I y → ∃ u, f u = y) ∧
    (∀ u v, leJ u v ↔ leD (f u) (f v))
  /--
    **Isomorphism-Invariance of 0-Round Coding:**
    Post-composing a valid `f : J ≃ I` with any order-isomorphism `σ : I ≃ S` onto another
    countable ideal `S` yields another valid 0-round model `(S, σ ∘ f)`.
  -/
  valid_transport : ∀ I S f (σ : D → D),
    Valid I f → IsCountableIdeal S →
    (∀ x, I x → S (σ x)) →
    (∀ y, S y → ∃ x, I x ∧ σ x = y) →
    (∀ x y, I x → I y → (leD (σ x) (σ y) ↔ leD x y)) →
    Valid S (fun u => σ (f u))
  /-- Existence of an honest 0-round model hitting `d` at `u_d`. -/
  honest : ∃ I f, Valid I f ∧ f u_d = d
  /-- Ideal re-embedding + avoidance for `d ≠ zero`: every countable ideal `I` containing `d`
      re-embeds onto a countable ideal `S` via an order-isomorphism `σ : I ≃ S` moving `d` (`σ d ≠ d`). -/
  lachlan_lebeuf_shift : ∀ I, IsCountableIdeal I → I d →
    ∃ (S : D → Prop) (σ : D → D),
      IsCountableIdeal S ∧
      σ d ≠ d ∧
      (∀ x, I x → S (σ x)) ∧
      (∀ y, S y → ∃ x, I x ∧ σ x = y) ∧
      (∀ x y, I x → I y → (leD (σ x) (σ y) ↔ leD x y))

/--
  **ZERO-ROUND OBSTRUCTION THEOREM (For Nonzero `d ≠ zero` — Abstract Interface):**
  Under any isomorphism-invariant 0-round ideal-coding schema with ideal re-embedding + avoidance:
  1. The 0-round existential formula `∃ I f, Valid I f ∧ f u_d = x` (`Σ₄`-shaped) is satisfied
     by at least **two distinct** degrees (`d` and `σ d ≠ d`), so it cannot uniquely define `{d}`.
  2. The 0-round universal formula `∀ I f, Valid I f → f u_d = x` (`Π₄`-shaped) is
     **unsatisfiable** (false for every `x : D`), so it cannot define `{d}`.
-/
theorem zero_round_ideal_coding_obstruction {J D : Type}
    {leJ : J → J → Prop} {leD : D → D → Prop} {zero : D} {u_d : J} {d : D}
    (Z : ZeroRoundIdealCoding J D leJ leD zero u_d d) :
    (∃ d' : D, d' ≠ d ∧
      (∃ I f, Z.Valid I f ∧ f u_d = d) ∧
      (∃ I' f', Z.Valid I' f' ∧ f' u_d = d')) ∧
    (¬ ∃ x : D, ∀ I f, Z.Valid I f → f u_d = x) := by
  rcases Z.honest with ⟨I0, f0, hVal0, hHit0⟩
  have ⟨hCI0, hMem0, _, _⟩ := Z.valid_iso I0 f0 hVal0
  have hdI0 : I0 d := hHit0 ▸ hMem0 u_d
  rcases Z.lachlan_lebeuf_shift I0 hCI0 hdI0 with ⟨S, σ, hCIS, hMove, hMap, hSurj, hIso⟩
  have hVal1 : Z.Valid S (fun u => σ (f0 u)) :=
    Z.valid_transport I0 S f0 σ hVal0 hCIS hMap hSurj hIso
  have hHit1 : (fun u => σ (f0 u)) u_d = σ d := by simp [hHit0]
  refine ⟨⟨σ d, hMove, ⟨I0, f0, hVal0, hHit0⟩, ⟨S, fun u => σ (f0 u), hVal1, hHit1⟩⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h1 : d = x := hHit0 ▸ hx I0 f0 hVal0
  have h2 : σ d = x := hHit1 ▸ hx S (fun u => σ (f0 u)) hVal1
  exact hMove (h2.trans h1.symm)

end Sigma1Obstruction
end TuringObstructions
