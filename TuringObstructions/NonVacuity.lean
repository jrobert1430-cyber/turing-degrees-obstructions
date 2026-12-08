/-
  TuringObstructions/NonVacuity.lean

  Explicit `Nonempty` consistency witnesses (0 `sorry`, standard Lean axioms only) for ALL
  parameterized obstruction interfaces in `turing-degrees-obstructions`:
    1. `CofiniteColumns`: countable cofinite `Sigma1Obstruction.IndependentColumnFamily` (`nonempty_independentColumnFamily`)
    2. `PowModFin`: fixed `0`-USL `Level2Confinement.LSExt` on `P(ℕ)/Fin` (`PowModFin.lsExt_holds`, `nonempty_LSExt`)
    3. `SqModel`: genuine-ideal `2 × 2` witnesses for `ZeroRoundIdealCoding` (`d ≠ 0`) and `RouteBModel`
       (`nonempty_zeroRoundIdealCoding`, `nonempty_routeBModel`)
-/
import TuringObstructions.Level2And3
import TuringObstructions.Level2Confinement
import TuringObstructions.Sigma1Obstruction

namespace TuringObstructions
namespace NonVacuity

open Level2And3
open Level2Confinement
open Sigma1Obstruction

/-! ### 5. Explicit Countable Cofinite Model of `Sigma1Obstruction.IndependentColumnFamily` -/

namespace CofiniteColumns

/-- Admissible (cofinite) subsets of `Nat`: complements of finite lists (strictly countable!). -/
def IsCofinite (S : Nat → Prop) : Prop :=
  ∃ L : List Nat, ∀ k, S k ↔ k ∉ L

/-- Countable carrier of cofinite subsets of `Nat`. -/
abbrev CofiniteSet := { S : Nat → Prop // IsCofinite S }

def le (A B : CofiniteSet) : Prop := ∀ k, A.1 k → B.1 k

theorem isCofinite_univ : IsCofinite (fun _ => True) :=
  ⟨[], fun _ => by simp⟩

theorem isCofinite_erase (S : Nat → Prop) (i : Nat) (hS : IsCofinite S) :
    IsCofinite (fun k => S k ∧ k ≠ i) := by
  rcases hS with ⟨L, hL⟩
  refine ⟨i :: L, fun k => ?_⟩
  simp only [List.mem_cons, not_or, hL k]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

open Classical in
/-- Concrete countable `IndependentColumnFamily` over cofinite subsets of `Nat`. -/
noncomputable def toFamily : IndependentColumnFamily le where
  Adm := IsCofinite
  adm_univ := isCofinite_univ
  adm_erase := isCofinite_erase
  g S :=
    if h : IsCofinite S then ⟨S, h⟩ else ⟨fun _ => True, isCofinite_univ⟩
  g_le_iff {S S'} hS hS' := by
    simp only [le, hS, hS', ↓reduceDIte]
  g_remove_join S i j t hS hij h1 h2 := by
    have hSi := isCofinite_erase S i hS
    have hSj := isCofinite_erase S j hS
    simp only [le, hS, hSi, hSj, ↓reduceDIte] at h1 h2 ⊢
    intro k hk
    by_cases hki : k = i
    · exact h2 k ⟨hk, hki ▸ hij⟩
    · exact h1 k ⟨hk, hki⟩

end CofiniteColumns

/-- **NON-VACUITY THEOREM 4:** `Sigma1Obstruction.IndependentColumnFamily` is inhabited on
    a genuinely countable poset (cofinite subsets of `Nat`, mirroring countable principal
    lower cones in `(D, ≤_T)`)! -/
theorem nonempty_independentColumnFamily :
    Nonempty (Σ (D : Type) (le : D → D → Prop), IndependentColumnFamily le) :=
  ⟨⟨CofiniteColumns.CofiniteSet, CofiniteColumns.le, CofiniteColumns.toFamily⟩⟩

/-! ### 6. Explicit Model of Fixed `Level2Confinement.LSExt` on `P(ℕ) / Fin` -/

namespace PowModFin

def leRaw (A B : Nat → Prop) : Prop := ∃ N : Nat, ∀ n, N ≤ n → A n → B n

def equivRaw (A B : Nat → Prop) : Prop := leRaw A B ∧ leRaw B A

theorem leRaw_refl (A : Nat → Prop) : leRaw A A := ⟨0, fun _ _ h => h⟩

theorem leRaw_trans {A B C : Nat → Prop} (h1 : leRaw A B) (h2 : leRaw B C) : leRaw A C := by
  rcases h1 with ⟨N1, h1⟩
  rcases h2 with ⟨N2, h2⟩
  exact ⟨max N1 N2, fun n hn hA => h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    (h1 n (Nat.le_trans (Nat.le_max_left _ _) hn) hA)⟩

instance setoid : Setoid (Nat → Prop) where
  r := equivRaw
  iseqv :=
    { refl := fun A => ⟨leRaw_refl A, leRaw_refl A⟩
      symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨leRaw_trans h1 h3, leRaw_trans h4 h2⟩ }

abbrev T := Quotient setoid

def leQ : T → T → Prop :=
  Quotient.lift₂ leRaw (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    propext ⟨fun h => leRaw_trans h2 (leRaw_trans h h3),
             fun h => leRaw_trans h1 (leRaw_trans h h4)⟩)

def joinRaw (A B : Nat → Prop) : Nat → Prop := fun n => A n ∨ B n

def joinQ : T → T → T :=
  Quotient.lift₂ (fun A B => Quotient.mk setoid (joinRaw A B))
    (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ => Quotient.sound
      ⟨by
        rcases h1 with ⟨N1, h1⟩; rcases h3 with ⟨N3, h3⟩
        exact ⟨max N1 N3, fun n hn h => h.elim
          (fun ha => Or.inl (h1 n (Nat.le_trans (Nat.le_max_left _ _) hn) ha))
          (fun hb => Or.inr (h3 n (Nat.le_trans (Nat.le_max_right _ _) hn) hb))⟩,
       by
        rcases h2 with ⟨N2, h2⟩; rcases h4 with ⟨N4, h4⟩
        exact ⟨max N2 N4, fun n hn h => h.elim
          (fun ha => Or.inl (h2 n (Nat.le_trans (Nat.le_max_left _ _) hn) ha))
          (fun hb => Or.inr (h4 n (Nat.le_trans (Nat.le_max_right _ _) hn) hb))⟩⟩)

def zeroQ : T := Quotient.mk setoid (fun _ => False)
def topQ  : T := Quotient.mk setoid (fun _ => True)

theorem leQ_refl (x : T) : leQ x x :=
  Quotient.inductionOn x fun A => leRaw_refl A

theorem leQ_trans {x y z : T} : leQ x y → leQ y z → leQ x z :=
  Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => leRaw_trans h1 h2

theorem leQ_antisymm {x y : T} : leQ x y → leQ y x → x = y :=
  Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩

theorem leQ_join_left (x y : T) : leQ x (joinQ x y) :=
  Quotient.inductionOn₂ x y fun _ _ => ⟨0, fun _ _ h => Or.inl h⟩

theorem leQ_join_right (x y : T) : leQ y (joinQ x y) :=
  Quotient.inductionOn₂ x y fun _ _ => ⟨0, fun _ _ h => Or.inr h⟩

theorem joinQ_lub {x y z : T} : leQ x z → leQ y z → leQ (joinQ x y) z :=
  Quotient.inductionOn₃ x y z fun _ _ _ ⟨N1, h1⟩ ⟨N2, h2⟩ =>
    ⟨max N1 N2, fun n hn h => h.elim
      (fun ha => h1 n (Nat.le_trans (Nat.le_max_left _ _) hn) ha)
      (fun hb => h2 n (Nat.le_trans (Nat.le_max_right _ _) hn) hb)⟩

theorem zeroQ_le (x : T) : leQ zeroQ x :=
  Quotient.inductionOn x fun _ => ⟨0, fun _ _ h => False.elim h⟩

theorem leQ_top (x : T) : leQ x topQ :=
  Quotient.inductionOn x fun _ => ⟨0, fun _ _ _ => trivial⟩

noncomputable def rep (x : T) : Nat → Prop := Classical.choose (Quotient.exists_rep x)

theorem rep_mk (x : T) : Quotient.mk setoid (rep x) = x := Classical.choose_spec (Quotient.exists_rep x)

private theorem leQ_iff_rep (x y : T) : leQ x y ↔ leRaw (rep x) (rep y) := by
  have h1 : leQ (Quotient.mk setoid (rep x)) (Quotient.mk setoid (rep y)) ↔ leRaw (rep x) (rep y) := Iff.rfl
  rwa [rep_mk x, rep_mk y] at h1

private theorem not_leRaw_iff (A B : Nat → Prop) :
    ¬ leRaw A B ↔ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ A n ∧ ¬ B n := by
  classical
  constructor
  · intro hNot N
    apply Classical.byContradiction
    intro hNo
    apply hNot
    refine ⟨N, fun n hn hA => Classical.byContradiction fun hNB => hNo ⟨n, hn, hA, hNB⟩⟩
  · rintro hInf ⟨N, hN⟩
    rcases hInf N with ⟨n, hn, hA, hNB⟩
    exact hNB (hN n hn hA)

/-- Fold-join of a list of elements in `PowModFin.T`, starting from `zeroQ`. -/
def foldJoin : List T → T
  | []      => zeroQ
  | x :: xs => joinQ x (foldJoin xs)

private theorem foldJoin_mem {U : List T} (hZero : zeroQ ∈ U)
    (hCl : ∀ u ∈ U, ∀ v ∈ U, joinQ u v ∈ U) :
    ∀ L : List T, (∀ x ∈ L, x ∈ U) → foldJoin L ∈ U := by
  intro L
  induction L with
  | nil => intro _; exact hZero
  | cons x xs ih =>
    intro hSub
    exact hCl x (hSub x List.mem_cons_self) _ (ih fun y hy => hSub y (List.mem_cons_of_mem x hy))

private theorem le_foldJoin_of_mem {L : List T} {x : T} (hx : x ∈ L) : leQ x (foldJoin L) := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact leQ_join_left _ _
    · exact leQ_trans (ih hrest) (leQ_join_right _ _)

private theorem foldJoin_le_of_all {L : List T} {z : T} (hz : ∀ x ∈ L, leQ x z) :
    leQ (foldJoin L) z := by
  induction L with
  | nil => exact zeroQ_le z
  | cons y ys ih =>
    exact joinQ_lub (hz y List.mem_cons_self) (ih fun x hx => hz x (List.mem_cons_of_mem y hx))

private theorem foldJoin_leUB {U : List T} {k : Nat} {leUB : T → Fin k → Prop}
    (hZero : zeroQ ∈ U) (hCl : ∀ u ∈ U, ∀ v ∈ U, joinQ u v ∈ U)
    (hZeroB : ∀ i, leUB zeroQ i)
    (hCondB : ∀ u1 ∈ U, ∀ u2 ∈ U, ∀ i, leUB u1 i → leUB u2 i → leUB (joinQ u1 u2) i)
    (i : Fin k) :
    ∀ L : List T, (∀ x ∈ L, x ∈ U) → (∀ x ∈ L, leUB x i) → leUB (foldJoin L) i := by
  intro L
  induction L with
  | nil => intro _ _; exact hZeroB i
  | cons x xs ih =>
    intro hSub hB
    exact hCondB x (hSub x List.mem_cons_self) (foldJoin xs)
      (foldJoin_mem hZero hCl xs fun y hy => hSub y (List.mem_cons_of_mem x hy)) i
      (hB x List.mem_cons_self)
      (ih (fun y hy => hSub y (List.mem_cons_of_mem x hy)) (fun y hy => hB y (List.mem_cons_of_mem x hy)))

/-- Strictly increasing diagonal sequence hitting each infinite target set `targets[t % L]` at step `t`. -/
noncomputable def diagSeq (targets : List (Nat → Prop)) (hLen : 0 < targets.length)
    (hInf : ∀ m : Fin targets.length, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (targets[m.val]'m.isLt) n) :
    Nat → Nat
  | 0     => Classical.choose (hInf ⟨0, hLen⟩ 0)
  | t + 1 => Classical.choose (hInf ⟨(t + 1) % targets.length, Nat.mod_lt _ hLen⟩ (diagSeq targets hLen hInf t + 1))

private theorem diagSeq_step_lt (targets : List (Nat → Prop)) (hLen : 0 < targets.length)
    (hInf : ∀ m : Fin targets.length, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (targets[m.val]'m.isLt) n)
    (t : Nat) :
    diagSeq targets hLen hInf t < diagSeq targets hLen hInf (t + 1) := by
  have h := (Classical.choose_spec (hInf ⟨(t + 1) % targets.length, Nat.mod_lt _ hLen⟩
    (diagSeq targets hLen hInf t + 1))).1
  exact Nat.lt_of_succ_le h

private theorem diagSeq_strictMono (targets : List (Nat → Prop)) (hLen : 0 < targets.length)
    (hInf : ∀ m : Fin targets.length, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (targets[m.val]'m.isLt) n)
    {t1 t2 : Nat} (h : t1 < t2) :
    diagSeq targets hLen hInf t1 < diagSeq targets hLen hInf t2 := by
  induction t2 with
  | zero => omega
  | succ t2 ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · exact Nat.lt_trans (ih hlt) (diagSeq_step_lt targets hLen hInf t2)
    · exact diagSeq_step_lt targets hLen hInf t1

private theorem diagSeq_inj (targets : List (Nat → Prop)) (hLen : 0 < targets.length)
    (hInf : ∀ m : Fin targets.length, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (targets[m.val]'m.isLt) n)
    {t1 t2 : Nat} (h : diagSeq targets hLen hInf t1 = diagSeq targets hLen hInf t2) :
    t1 = t2 := by
  rcases Nat.lt_trichotomy t1 t2 with hlt | heq | hgt
  · exact False.elim (Nat.ne_of_lt (diagSeq_strictMono targets hLen hInf hlt) h)
  · exact heq
  · exact False.elim (Nat.ne_of_gt (diagSeq_strictMono targets hLen hInf hgt) h)

private theorem diagSeq_ge (targets : List (Nat → Prop)) (hLen : 0 < targets.length)
    (hInf : ∀ m : Fin targets.length, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (targets[m.val]'m.isLt) n)
    (t : Nat) :
    t ≤ diagSeq targets hLen hInf t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hlt := diagSeq_step_lt targets hLen hInf t
    omega

private theorem diagSeq_hits (targets : List (Nat → Prop)) (hLen : 0 < targets.length)
    (hInf : ∀ m : Fin targets.length, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (targets[m.val]'m.isLt) n)
    (t : Nat) :
    (targets[t % targets.length]'(Nat.mod_lt t hLen)) (diagSeq targets hLen hInf t) := by
  cases t with
  | zero =>
    have h := (Classical.choose_spec (hInf ⟨0, hLen⟩ 0)).2
    have hMod : 0 % targets.length = 0 := Nat.zero_mod _
    have hEqT : targets[0 % targets.length]'(Nat.mod_lt 0 hLen) = targets[0]'hLen := by congr 1
    rw [hEqT]
    exact h
  | succ t =>
    exact (Classical.choose_spec (hInf ⟨(t + 1) % targets.length, Nat.mod_lt _ hLen⟩
      (diagSeq targets hLen hInf t + 1))).2

/--
  **EXPLICIT MODEL OF FIXED `LSExt` ON `P(ℕ) / Fin` (Defeats ALL Vacuity Attacks!):**
  Proves that `PowModFin.T = P(ℕ) / Fin` with bottom `zeroQ = [∅]` and top `topQ = [ℕ]`
  genuinely satisfies `Level2Confinement.LSExt leQ joinQ zeroQ topQ`!
-/
theorem lsExt_holds : LSExt leQ joinQ zeroQ topQ := by
  classical
  intro U hZeroU hTopU _ hUcl k leUB leBB leBU
    hBBrefl hUBtrans hBBtrans hUtrans hCondA hNotTop hZeroBelow hCondB
  cases k with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k' =>
    let k := k' + 1
    let uMax : Fin k → T := fun i => foldJoin (U.filter (fun v => decide (leUB v i)))
    have huMaxMem : ∀ i : Fin k, uMax i ∈ U := fun i =>
      foldJoin_mem hZeroU hUcl _ (fun x hx => (List.mem_filter.mp hx).1)
    have huMaxUB : ∀ i : Fin k, leUB (uMax i) i := fun i =>
      foldJoin_leUB hZeroU hUcl hZeroBelow hCondB i _
        (fun x hx => (List.mem_filter.mp hx).1)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have huMaxGe : ∀ u ∈ U, ∀ i : Fin k, leUB u i → leQ u (uMax i) := fun u hu i hub =>
      le_foldJoin_of_mem (List.mem_filter.mpr ⟨hu, decide_eq_true hub⟩)
    -- Build finite list of infinite target sets:
    --   (1) `Nat \ rep u` for `u ∈ U` with `u ≠ topQ`,
    --   (2) `rep u \ rep (uMax i)` for `u ∈ U, i : Fin k` with `¬ leUB u i`.
    let targets1 : List (Nat → Prop) :=
      (U.filter (fun u => decide (u ≠ topQ))).map (fun u n => ¬ rep u n)
    let targets2 : List (Nat → Prop) :=
      U.flatMap fun u =>
        ((List.finRange k).filter (fun i => decide (¬ leUB u i))).map
          (fun i n => rep u n ∧ ¬ rep (uMax i) n)
    let targets : List (Nat → Prop) := targets1 ++ targets2
    have hZeroNeTop : zeroQ ≠ topQ := by
      intro hEq
      exact hNotTop ⟨0, Nat.zero_lt_succ k'⟩ (hEq ▸ hZeroBelow ⟨0, Nat.zero_lt_succ k'⟩)
    have hLenPos : 0 < targets.length := by
      have hMem1 : (fun n => ¬ rep zeroQ n) ∈ targets1 :=
        List.mem_map.mpr ⟨zeroQ, List.mem_filter.mpr ⟨hZeroU, decide_eq_true hZeroNeTop⟩, rfl⟩
      have hMem : (fun n => ¬ rep zeroQ n) ∈ targets := List.mem_append_left _ hMem1
      cases hT : targets with
      | nil => rw [hT] at hMem; cases hMem
      | cons _ _ => exact Nat.zero_lt_succ _
    have hTargetInf : ∀ Tset ∈ targets, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ Tset n := by
      intro Tset hTset N
      rcases List.mem_append.mp hTset with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, huF, rfl⟩
        have huNe : u ≠ topQ := of_decide_eq_true (List.mem_filter.mp huF).2
        have hNotLe : ¬ leQ topQ u := fun hle => huNe (leQ_antisymm (leQ_top u) hle)
        rw [leQ_iff_rep, not_leRaw_iff] at hNotLe
        rcases hNotLe N with ⟨n, hn, _, hNu⟩
        exact ⟨n, hn, hNu⟩
      · rcases List.mem_flatMap.mp h2 with ⟨u, huU, h2'⟩
        rcases List.mem_map.mp h2' with ⟨i, hiF, rfl⟩
        have hNotUB : ¬ leUB u i := of_decide_eq_true (List.mem_filter.mp hiF).2
        have hNotLe : ¬ leQ u (uMax i) := fun hle => hNotUB (hUtrans u huU (uMax i) (huMaxMem i) i hle (huMaxUB i))
        rw [leQ_iff_rep, not_leRaw_iff] at hNotLe
        exact hNotLe N
    have hInfFin : ∀ m : Fin targets.length, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (targets[m.val]'m.isLt) n :=
      fun m => hTargetInf _ (List.getElem_mem m.isLt)
    let s := diagSeq targets hLenPos hInfFin
    let L := targets.length
    -- Disjoint infinite slots `Slot m r` for `m : Fin L`, `r : Fin (k + 1)`:
    let Slot : Fin L → Fin (k + 1) → Nat → Prop := fun m r n =>
      ∃ q : Nat, n = s ((q * (k + 1) + r.val) * L + m.val)
    have hSlotDisj : ∀ m1 m2 r1 r2 n, Slot m1 r1 n → Slot m2 r2 n → r1 = r2 := by
      rintro m1 m2 r1 r2 n ⟨q1, rfl⟩ ⟨q2, hEq⟩
      have hIdx := diagSeq_inj targets hLenPos hInfFin hEq
      have hDiv : q1 * (k + 1) + r1.val = q2 * (k + 1) + r2.val := by
        have h1 : ((q1 * (k + 1) + r1.val) * L + m1.val) / L = q1 * (k + 1) + r1.val := by
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLenPos, Nat.div_eq_of_lt m1.isLt, Nat.add_zero]
        have h2 : ((q2 * (k + 1) + r2.val) * L + m2.val) / L = q2 * (k + 1) + r2.val := by
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLenPos, Nat.div_eq_of_lt m2.isLt, Nat.add_zero]
        rw [← h1, ← h2, hIdx]
      have hMod : r1.val = r2.val := by
        have h1 : (q1 * (k + 1) + r1.val) % (k + 1) = r1.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r1.isLt]
        have h2 : (q2 * (k + 1) + r2.val) % (k + 1) = r2.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r2.isLt]
        rw [← h1, ← h2, hDiv]
      exact Fin.ext hMod
    have hSlotHits : ∀ m r n, Slot m r n → (targets[m.val]'m.isLt) n := by
      rintro m r n ⟨q, rfl⟩
      have hHit := diagSeq_hits targets hLenPos hInfFin ((q * (k + 1) + r.val) * L + m.val)
      have hMod : ((q * (k + 1) + r.val) * L + m.val) % L = m.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m.isLt]
      have hEqT : targets[((q * (k + 1) + r.val) * L + m.val) % L]'(Nat.mod_lt _ hLenPos) =
          targets[m.val]'m.isLt := by
        congr 1
      rw [← hEqT]
      exact hHit
    have hSlotInf : ∀ m r N, ∃ n, N ≤ n ∧ Slot m r n := by
      intro m r N
      let idx := (N * (k + 1) + r.val) * L + m.val
      refine ⟨s idx, ?_, ⟨N, rfl⟩⟩
      have hGe := diagSeq_ge targets hLenPos hInfFin idx
      have hNle : N ≤ idx := by
        have h1 : N ≤ N * (k + 1) := Nat.le_mul_of_pos_right N (Nat.zero_lt_succ k)
        have h2 : N * (k + 1) ≤ (N * (k + 1) + r.val) * L :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hLenPos)
        omega
      exact Nat.le_trans hNle hGe
    let E : Fin k → Nat → Prop := fun j n => ∃ m : Fin L, Slot m ⟨j.val, by omega⟩ n
    let gRaw : Fin k → Nat → Prop := fun i n =>
      rep (uMax i) n ∨ ∃ j : Fin k, leBB j i ∧ E j n
    let g : Fin k → T := fun i => Quotient.mk setoid (gRaw i)
    refine ⟨g, fun i => leQ_top (g i), ?_, ?_, ?_⟩
    · -- `leQ u (g i) ↔ leUB u i`
      intro u hu i
      constructor
      · intro hle
        apply Classical.byContradiction
        intro hNotUB
        have hMemT : (fun n => rep u n ∧ ¬ rep (uMax i) n) ∈ targets :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr
            ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hNotUB⟩, rfl⟩⟩)
        rcases List.getElem_of_mem hMemT with ⟨mIdx, hmLt, hmEq⟩
        let mFin : Fin L := ⟨mIdx, hmLt⟩
        have hleR : leRaw (rep u) (gRaw i) := by
          have hx := rep_mk u
          rw [← hx] at hle; exact hle
        rcases hleR with ⟨N, hN⟩
        rcases hSlotInf mFin ⟨k, Nat.lt_succ_self k⟩ N with ⟨n, hn, hSn⟩
        have hHit : rep u n ∧ ¬ rep (uMax i) n := by
          have := hSlotHits mFin ⟨k, Nat.lt_succ_self k⟩ n hSn
          rwa [hmEq] at this
        rcases hN n hn hHit.1 with hUmax | ⟨j, _, m', hSm'⟩
        · exact hHit.2 hUmax
        · have hEqR := hSlotDisj mFin m' ⟨k, Nat.lt_succ_self k⟩ ⟨j.val, by omega⟩ n hSn hSm'
          have hVal := congrArg Fin.val hEqR
          dsimp only at hVal
          have := j.isLt; omega
      · intro hub
        have h1 : leQ u (uMax i) := huMaxGe u hu i hub
        have h2 : leQ (uMax i) (g i) := by
          have hx := rep_mk (uMax i)
          rw [← hx]
          exact ⟨0, fun _ _ h => Or.inl h⟩
        exact leQ_trans h1 h2
    · -- `leQ (g i) u ↔ leBU i u`
      intro i u hu
      rw [hCondA i u hu]
      constructor
      · intro hle
        apply Classical.byContradiction
        intro huNe
        have hMemT : (fun n => ¬ rep u n) ∈ targets :=
          List.mem_append_left _ (List.mem_map.mpr
            ⟨u, List.mem_filter.mpr ⟨hu, decide_eq_true huNe⟩, rfl⟩)
        rcases List.getElem_of_mem hMemT with ⟨mIdx, hmLt, hmEq⟩
        let mFin : Fin L := ⟨mIdx, hmLt⟩
        have hleR : leRaw (gRaw i) (rep u) := by
          have hx := rep_mk u
          rw [← hx] at hle; exact hle
        rcases hleR with ⟨N, hN⟩
        rcases hSlotInf mFin ⟨i.val, by omega⟩ N with ⟨n, hn, hSn⟩
        have hHit : ¬ rep u n := by
          have := hSlotHits mFin ⟨i.val, by omega⟩ n hSn
          rwa [hmEq] at this
        exact hHit (hN n hn (Or.inr ⟨i, hBBrefl i, mFin, hSn⟩))
      · rintro rfl; exact leQ_top (g i)
    · -- `leQ (g i) (g l) ↔ leBB i l`
      intro i l
      constructor
      · intro hle
        apply Classical.byContradiction
        intro hNotBB
        have huMaxLNeTop : uMax l ≠ topQ := fun hEq =>
          hNotTop l (hEq ▸ huMaxUB l)
        have hMemT : (fun n => ¬ rep (uMax l) n) ∈ targets :=
          List.mem_append_left _ (List.mem_map.mpr
            ⟨uMax l, List.mem_filter.mpr ⟨huMaxMem l, decide_eq_true huMaxLNeTop⟩, rfl⟩)
        rcases List.getElem_of_mem hMemT with ⟨mIdx, hmLt, hmEq⟩
        let mFin : Fin L := ⟨mIdx, hmLt⟩
        rcases hle with ⟨N, hN⟩
        rcases hSlotInf mFin ⟨i.val, by omega⟩ N with ⟨n, hn, hSn⟩
        have hHit : ¬ rep (uMax l) n := by
          have := hSlotHits mFin ⟨i.val, by omega⟩ n hSn
          rwa [hmEq] at this
        rcases hN n hn (Or.inr ⟨i, hBBrefl i, mFin, hSn⟩) with hUmax | ⟨j, hjL, m', hSm'⟩
        · exact hHit hUmax
        · have hEqR := hSlotDisj mFin m' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ n hSn hSm'
          have hVal : i.val = j.val := congrArg (Fin.val (n := k + 1)) hEqR
          have hij : i = j := Fin.ext hVal
          exact hNotBB (hij ▸ hjL)
      · intro hil
        have hUmaxLe : leRaw (rep (uMax i)) (rep (uMax l)) := by
          rw [← leQ_iff_rep]
          exact foldJoin_le_of_all fun x hx =>
            huMaxGe x (List.mem_filter.mp hx).1 l
              (hUBtrans x (List.mem_filter.mp hx).1 i l (of_decide_eq_true (List.mem_filter.mp hx).2) hil)
        rcases hUmaxLe with ⟨N, hN⟩
        refine ⟨N, fun n hn hgi => ?_⟩
        rcases hgi with hU | ⟨j, hji, hEj⟩
        · exact Or.inl (hN n hn hU)
        · exact Or.inr ⟨j, hBBtrans j i l hji hil, hEj⟩

end PowModFin

/-- **NON-VACUITY THEOREM 5:** The fixed `Level2Confinement.LSExt` property is genuinely
    inhabited on `P(ℕ) / Fin` (a `0`-USL with bottom `zeroQ` and top `topQ`)! -/
theorem nonempty_LSExt :
    Nonempty (Σ (D : Type) (leR : D → D → Prop) (join : D → D → D) (zero top : D),
      PLift (LSExt leR join zero top)) :=
  ⟨⟨PowModFin.T, PowModFin.leQ, PowModFin.joinQ, PowModFin.zeroQ, PowModFin.topQ,
    PLift.up PowModFin.lsExt_holds⟩⟩


/-! ### 8. Genuine-Ideal Finite Witnesses for `ZeroRoundIdealCoding` and `RouteBModel` (`2 × 2`) -/

namespace SqModel

abbrev Sq := Bool × Bool

def sqLe (p q : Sq) : Prop := (p.1 = true → q.1 = true) ∧ (p.2 = true → q.2 = true)

def sqJoin (p q : Sq) : Sq := (p.1 || q.1, p.2 || q.2)

def sqSwap (p : Sq) : Sq := (p.2, p.1)

def chainLe (u v : Bool) : Prop := u = true → v = true

def SqIdeal (I : Sq → Prop) : Prop :=
  (∃ x, I x) ∧ (∀ x y, I y → sqLe x y → I x) ∧ (∀ x y, I x → I y → I (sqJoin x y))

def SqValid (I : Sq → Prop) (f : Bool → Sq) : Prop :=
  SqIdeal I ∧ (∀ u, I (f u)) ∧ (∀ y, I y → ∃ u, f u = y) ∧ (∀ u v, chainLe u v ↔ sqLe (f u) (f v))

theorem sqSwap_swap (p : Sq) : sqSwap (sqSwap p) = p := by cases p; rfl

theorem sqLe_swap_iff (x y : Sq) : sqLe (sqSwap x) (sqSwap y) ↔ sqLe x y := by
  unfold sqLe sqSwap
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

theorem sqSwap_join (x y : Sq) : sqSwap (sqJoin x y) = sqJoin (sqSwap x) (sqSwap y) := by
  cases x; cases y; rfl

theorem sqIdeal_swap {I : Sq → Prop} (hI : SqIdeal I) : SqIdeal (fun p => I (sqSwap p)) := by
  rcases hI with ⟨⟨x, hx⟩, hDown, hJoin⟩
  refine ⟨⟨sqSwap x, by simpa [sqSwap_swap] using hx⟩, ?_, ?_⟩
  · intro x y hy hxy
    exact hDown (sqSwap x) (sqSwap y) hy ((sqLe_swap_iff x y).mpr hxy)
  · intro x y hx hy
    show I (sqSwap (sqJoin x y))
    rw [sqSwap_join]
    exact hJoin _ _ hx hy

theorem sq_honest : SqValid (fun p => p.2 = false) (fun u => (u, false)) := by
  refine ⟨⟨⟨(false, false), rfl⟩, ?_, ?_⟩, fun _ => rfl, ?_, ?_⟩
  · intro x y hy hxy
    cases hx2 : x.2
    · rfl
    · exact absurd (hxy.2 hx2) (by rw [hy]; decide)
  · intro x y hx hy
    show (x.2 || y.2) = false
    rw [hx, hy]; rfl
  · intro y hy
    exact ⟨y.1, by cases y; simp_all⟩
  · intro u v
    unfold chainLe sqLe
    exact ⟨fun h => ⟨h, id⟩, fun h => h.1⟩

/-- Genuine-ideal witness of `ZeroRoundIdealCoding` on `2 × 2` with `zero = (false, false)`
    and nonzero target `d = (true, false) ≠ zero`. -/
def toZeroRound : ZeroRoundIdealCoding Bool Sq chainLe sqLe (false, false) true (true, false) where
  zero_le := fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  hdNeZero := by decide
  IsCountableIdeal := SqIdeal
  Valid := SqValid
  valid_iso := fun _ _ h => h
  valid_transport := by
    intro I S f σ hVal hCIS hMap hSurj hIso
    rcases hVal with ⟨_, hMem, hOnto, hOrd⟩
    refine ⟨hCIS, fun u => hMap _ (hMem u), ?_, ?_⟩
    · intro y hy
      rcases hSurj y hy with ⟨x, hxI, hσx⟩
      rcases hOnto x hxI with ⟨u, hu⟩
      exact ⟨u, by rw [← hσx, ← hu]⟩
    · intro u v
      rw [hOrd u v]
      exact (hIso (f u) (f v) (hMem u) (hMem v)).symm
  honest := ⟨fun p => p.2 = false, fun u => (u, false), sq_honest, rfl⟩
  lachlan_lebeuf_shift := by
    intro I hI _
    refine ⟨fun p => I (sqSwap p), sqSwap, sqIdeal_swap hI, by decide, ?_, ?_, ?_⟩
    · intro x hx
      show I (sqSwap (sqSwap x))
      rw [sqSwap_swap]; exact hx
    · intro y hy
      exact ⟨sqSwap y, hy, sqSwap_swap y⟩
    · intro x y _ _
      exact sqLe_swap_iff x y

/-- Honest `RouteBModel` on `2 × 2` (`Θ(u) = ideal(u)`, `I = univ`). -/
def toRouteBModel : RouteBModel Sq Sq where
  leJ := sqLe
  leJ_refl := fun _ => ⟨id, id⟩
  leJ_trans := fun h1 h2 => ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  joinJ := sqJoin
  leJ_join_left := by intro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold sqLe sqJoin; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
  leJ_join_right := by intro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold sqLe sqJoin; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
  joinJ_lub := by intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ h1 h2; unfold sqLe at h1 h2; unfold sqLe sqJoin; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> simp_all
  zeroJ := (false, false)
  zeroJ_le := fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  leD := sqLe
  leD_refl := fun _ => ⟨id, id⟩
  leD_trans := fun h1 h2 => ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  leD_antisymm := by intro ⟨x1, x2⟩ ⟨y1, y2⟩ h1 h2; unfold sqLe at h1 h2; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all
  joinD := sqJoin
  leD_join_left := by intro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold sqLe sqJoin; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
  leD_join_right := by intro ⟨x1, x2⟩ ⟨y1, y2⟩; unfold sqLe sqJoin; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp
  joinD_lub := by intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ h1 h2; unfold sqLe at h1 h2; unfold sqLe sqJoin; cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> simp_all
  zeroD := (false, false)
  zeroD_le := fun _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  I := fun _ => True
  I_down := fun _ _ => trivial
  I_join := fun _ _ => trivial
  Θ := fun u d => sqLe d u
  Θ_sub_I := fun _ _ _ => trivial
  Θ_down := fun {u d d'} h1 h2 => ⟨fun h => h1.1 (h2.1 h), fun h => h1.2 (h2.2 h)⟩
  Θ_directed := by intro u d1 d2 h1 h2; rcases u with ⟨u1, u2⟩; rcases d1 with ⟨x1, x2⟩; rcases d2 with ⟨y1, y2⟩; unfold sqLe at h1 h2; unfold sqLe sqJoin; cases u1 <;> cases u2 <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp_all
  Θ_mono := fun huv _ hd => ⟨fun h => huv.1 (hd.1 h), fun h => huv.2 (hd.2 h)⟩
  A7 := by
    intro a ha
    refine ⟨a, ha.1, fun d => ⟨fun hd => ha.2 d hd, ?_⟩⟩
    rintro (rfl | rfl)
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨id, id⟩
  GenJoin := by
    intro p q d d1 d2 hd _ _ hNot
    by_cases hp : sqLe p d1
    · by_cases hq : sqLe q d2
      · exfalso; apply hNot
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; rcases d with ⟨d1', d2'⟩
        rcases d1 with ⟨a1, a2⟩; rcases d2 with ⟨b1, b2⟩
        unfold sqLe at hd hp hq ⊢; unfold sqJoin at hd ⊢
        cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> cases d1' <;> cases d2' <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all
      · exact Or.inr ⟨q, ⟨id, id⟩, hq⟩
    · exact Or.inl ⟨p, ⟨id, id⟩, hp⟩
  PR := by
    intro u v e huv he
    by_cases hve : sqLe v e
    · exact Or.inr ⟨u, ⟨id, id⟩, fun hue => huv ⟨fun h => he.1 (hue.1 h), fun h => he.2 (hue.2 h)⟩⟩
    · exact Or.inl ⟨v, ⟨id, id⟩, hve⟩
  MinSurj := fun m _ hm => ⟨m, hm, ⟨id, id⟩⟩

end SqModel

/-- **NON-VACUITY THEOREM 7:** `Sigma1Obstruction.ZeroRoundIdealCoding` is inhabited with genuine
    ideals and nonzero target `d ≠ zero` on `2 × 2`. -/
theorem nonempty_zeroRoundIdealCoding :
    Nonempty (ZeroRoundIdealCoding Bool SqModel.Sq SqModel.chainLe SqModel.sqLe
      (false, false) true (true, false)) :=
  ⟨SqModel.toZeroRound⟩

/-- **NON-VACUITY THEOREM 8:** `Sigma1Obstruction.RouteBModel` is inhabited on `2 × 2`. -/
theorem nonempty_routeBModel : Nonempty (RouteBModel SqModel.Sq SqModel.Sq) :=
  ⟨SqModel.toRouteBModel⟩

end NonVacuity
end TuringObstructions
