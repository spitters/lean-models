/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.Sound

/-!
# The finite stages are full power sets

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical
`L.fin_of_noLimit` is recovered at `Univ.classic em o`.

At a stage `w` whose `L_w` is finite (listed by a list), every subset of `L_w` is defined over `L_w`
by a finite disjunction of equations, so `L_{w+1}` is the full power set of `L_w`; and finiteness
propagates along successor stages.

* `sublistsL`: the sublists of a list (`mem_sublistsL`, `sublist_of_mem_sublistsL`);
* `eqAnyF k`: the formula `v₀ = v₁ ∨ … ∨ v₀ = v_k`; `sat_eqAnyF`;
* `stage_of_sub_fin`: if `L_w` is listed by a list, every set whose members lie in `L_w` lies in
  every later stage;
* `fin_succ`: if `L_w` is listed by a list, so is `L_{w+1}`;
* `fin_of_noLimit`: **a stage with no nonzero limit at or below it is listed by a list**;
* `stageSet_succ_fin`: **`L_{w+1} = 𝒫(L_w)`** at those stages.

Counterpart: Devlin, *Constructibility*, II.1 (`L_n = V_n` for finite `n`); Jech, *Set Theory*,
Lemma 13.2.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `v₀ = v₁ ∨ … ∨ v₀ = v_k` (false for `k = 0`). -/
def eqAnyF : Nat → Form
  | 0 => .neg (.eq 0 0)
  | k + 1 => .or (eqAnyF k) (.eq 0 (k + 1))

/-- All sublists of a list. -/
def sublistsL {α : Type u} : List α → List (List α)
  | [] => [[]]
  | a :: l => (sublistsL l).map (a :: ·) ++ sublistsL l

theorem mem_sublistsL {α : Type u} {a l : List α} (h : List.Sublist a l) : a ∈ sublistsL l := by
  induction h with
  | slnil => exact List.mem_singleton.2 rfl
  | cons x _ ih => exact List.mem_append_right _ ih
  | cons_cons x _ ih => exact List.mem_append_left _ (List.mem_map.2 ⟨_, ih, rfl⟩)

theorem sublist_of_mem_sublistsL {α : Type u} : ∀ {l a : List α}, a ∈ sublistsL l → List.Sublist a l
  | [], a, h => by
    rw [sublistsL, List.mem_singleton] at h
    subst h
    exact List.Sublist.slnil
  | x :: l, a, h => by
    rw [sublistsL, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | h
    · exact (sublist_of_mem_sublistsL hb).cons_cons x
    · exact (sublist_of_mem_sublistsL h).cons x

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form eqAnyF sublistsL mem_sublistsL sublist_of_mem_sublistsL)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

theorem sat_eqAnyF {D : S → Prop} (x : S) (a : List S) :
    ∀ k, k ≤ a.length → (SatR D M.mem Eq (eqAnyF k) (x :: a) ↔ J (∃ i, i < k ∧ a[i]? = some x)) := by
  have := M.eqS_closed
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun h => absurd' (h ((SatR_eq_at (a := x) (b := x) rfl rfl).2 rfl)), fun h _ => ?_⟩
    exact map (fun ⟨i, hi, _⟩ => Nat.not_lt_zero i hi) h
  | succ k ih =>
    intro hk
    have hka : k < a.length := hk
    have hy : a[k]? = some a[k] := List.getElem?_eq_getElem hka
    refine (SatR_or _ _ _).trans ⟨fun h => ?_, fun h => ?_⟩
    · jcases h with h | h
      · exact map (fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_succ_of_lt hi, h⟩) ((ih (Nat.le_of_lt hka)).1 h)
      · have e := (SatR_eq_at (a := x) (b := a[k]) rfl (by simpa using hy)).1 h
        exact ret ⟨k, Nat.lt_succ_self k, e ▸ hy⟩
    · jobtain ⟨i, hi, hx⟩ := h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ret (Or.inl ((ih (Nat.le_of_lt hka)).2 (ret ⟨i, hi, hx⟩)))
      · rw [hy] at hx
        exact ret (Or.inr ((SatR_eq_at (a := x) (b := a[i]) rfl (by simpa using hy)).2
          (Option.some.inj hx).symm))

theorem sat_eqAnyF_mem {D : S → Prop} (x : S) (a : List S) :
    SatR D M.mem Eq (eqAnyF a.length) (x :: a) ↔ J (x ∈ a) := by
  refine (M.sat_eqAnyF x a a.length (Nat.le_refl _)).trans (J_congr ⟨?_, fun h => ?_⟩)
  · rintro ⟨i, _, h⟩
    exact List.mem_of_getElem? h
  · obtain ⟨i, hi, h'⟩ := List.getElem_of_mem h
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, h']⟩

/-- The stage `L_w` is listed by `l`. -/
abbrev Listed (w : V) (l : List S) : Prop := ∀ x, M.stageLt w x ↔ J (x ∈ l)

variable {M}

/-- The members of a set with members in a listed stage are listed by a sublist. -/
theorem exists_sublist_members {w : V} {l : List S} (hl : M.Listed w l)
    {y : S} (hy : ∀ z, M.mem z y → M.stageLt w z) :
    J (∃ a, List.Sublist a l ∧ ∀ z, J (z ∈ a) ↔ M.mem z y) := by
  have key : ∀ l' : List S, J (∃ a, List.Sublist a l' ∧ ∀ z, J (z ∈ a) ↔ J (z ∈ l') ∧ M.mem z y) := by
    intro l'
    induction l' with
    | nil => exact ret ⟨[], List.Sublist.slnil, fun z => ⟨fun h => absurd' (map (by simp) h), fun h => h.1⟩⟩
    | cons z₀ l' ih =>
      jobtain ⟨a, ha, haz⟩ := ih
      jcases Truth.em (M.mem z₀ y) with h | h
      · refine ret ⟨z₀ :: a, ha.cons_cons z₀, fun z => ⟨fun k => ?_, fun ⟨k, h2⟩ => ?_⟩⟩
        · jobtain k := k
          rcases List.mem_cons.1 k with rfl | k
          · exact ⟨ret List.mem_cons_self, h⟩
          · obtain ⟨h1, h2⟩ := (haz z).1 (ret k)
            exact ⟨map (List.mem_cons_of_mem _) h1, h2⟩
        · jobtain k := k
          rcases List.mem_cons.1 k with rfl | k
          · exact ret List.mem_cons_self
          · exact map (List.mem_cons_of_mem _) ((haz z).2 ⟨ret k, h2⟩)
      · refine ret ⟨a, ha.cons z₀, fun z => (haz z).trans ⟨fun ⟨h1, h2⟩ =>
          ⟨map (List.mem_cons_of_mem _) h1, h2⟩, fun ⟨k, h2⟩ => ?_⟩⟩
        jobtain k := k
        rcases List.mem_cons.1 k with rfl | k
        · exact absurd' (h h2)
        · exact ⟨ret k, h2⟩
  exact map (fun ⟨a, ha, haz⟩ => ⟨a, ha, fun z => (haz z).trans
    ⟨fun h => h.2, fun h => ⟨(hl z).1 (hy z h), h⟩⟩⟩) (key l)

/-- The set of the elements of a sublist of a listed stage lies in every later stage. -/
theorem exists_set_of_sublist {w : V} {l : List S} (hl : M.Listed w l) {a : List S} (ha : List.Sublist a l) :
    J (∃ y, (∀ z, M.mem z y ↔ J (z ∈ a)) ∧ ∀ w', M.o.lt w w' → M.stageLt w' y) := by
  have haw : ∀ p ∈ a, M.stageLt w p := fun p hp => (hl p).2 (ret (ha.subset hp))
  refine map (fun ⟨y, hd, hy⟩ => ⟨y, fun z => (hd.2 z).trans
    ((and_congr Iff.rfl (M.sat_eqAnyF_mem z a)).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩), hy⟩)
    (M.exists_defines w (eqAnyF a.length) a haw)
  exact elim h (haw z)

/-- **At a listed stage, every set with members in `L_w` lies in every later stage.** -/
theorem stage_of_sub_fin {w : V} {l : List S} (hl : M.Listed w l)
    {y : S} (hy : ∀ z, M.mem z y → M.stageLt w z) : ∀ w', M.o.lt w w' → M.stageLt w' y := by
  jobtain ⟨a, ha, haz⟩ := exists_sublist_members hl hy
  jobtain ⟨y', hy', hst⟩ := exists_set_of_sublist hl ha
  have e : y' = y := M.ext _ _ fun z => (hy' z).trans (haz z)
  exact e ▸ hst

/-- The members of an element of `L_{w+1}` lie in `L_w`. -/
theorem mem_of_succ {w w' : V} (hs : M.o.IsSucc w w') {x z : S} (hx : M.stageLt w' x)
    (hz : M.mem z x) : M.stageLt w z := by
  jobtain ⟨n, rfl, hn⟩ := hx
  exact M.stageLt_mono (hs.2 _ hn) (M.mem_stage hz)

/-- **Finiteness propagates along successors**: if `L_w` is listed, so is `L_{w+1}`. -/
theorem fin_succ {w w' : V} (hs : M.o.IsSucc w w') {l : List S} (hl : M.Listed w l) :
    J (∃ l' : List S, M.Listed w' l') := by
  -- one set for each sublist
  have hlist : ∀ ss : List (List S), (∀ a ∈ ss, List.Sublist a l) →
      J (∃ l' : List S, (∀ y ∈ l', M.stageLt w' y) ∧
        ∀ a ∈ ss, ∃ y ∈ l', ∀ z, M.mem z y ↔ J (z ∈ a)) := by
    intro ss
    induction ss with
    | nil => exact fun _ => ret ⟨[], fun y hy => absurd hy List.not_mem_nil,
        fun a ha => absurd ha List.not_mem_nil⟩
    | cons a ss ih =>
      intro hss
      jobtain ⟨l', hl'1, hl'2⟩ := ih fun b hb => hss b (List.mem_cons_of_mem _ hb)
      jobtain ⟨y, hy, hyw⟩ := exists_set_of_sublist hl (hss a List.mem_cons_self)
      refine ret ⟨y :: l', fun y' hy' => ?_, fun b hb => ?_⟩
      · rcases List.mem_cons.1 hy' with rfl | hy'
        · exact hyw w' hs.1
        · exact hl'1 y' hy'
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨y, List.mem_cons_self, hy⟩
        · obtain ⟨y', hy', h⟩ := hl'2 b hb
          exact ⟨y', List.mem_cons_of_mem _ hy', h⟩
  jobtain ⟨l', hl'1, hl'2⟩ := hlist (sublistsL l) (fun a ha => sublist_of_mem_sublistsL ha)
  refine ret ⟨l', fun x => ⟨fun hx => ?_, fun hx => elim hx (hl'1 x)⟩⟩
  jobtain ⟨a, ha, haz⟩ := exists_sublist_members hl (fun z hz => mem_of_succ hs hx hz)
  obtain ⟨y, hy, hyz⟩ := hl'2 a (mem_sublistsL ha)
  have e : y = x := M.ext _ _ fun z => (hyz z).trans (haz z)
  exact ret (e ▸ hy)

variable (M)

/-- No nonzero limit at or below `w`. -/
def FinStage (w : V) : Prop := ∀ v, M.o.le v w → (M.o.IsLimit v ∧ ∃ v', M.o.lt v' v) → J False

instance (w : V) : Closed (M.FinStage w) := inferInstanceAs (Closed (∀ v, _ → _ → J False))

variable {M}

theorem FinStage.mono {v w : V} (hw : M.FinStage w) (h : M.o.le v w) : M.FinStage v := fun v' hv' => by
  refine hw v' ?_
  jcases hv' with hv' | rfl
  · exact M.o.le_of_lt (M.o.lt_of_lt_of_le hv' h)
  · exact h

/-- **A stage with no nonzero limit at or below it is listed by a list.** -/
theorem fin_of_noLimit (w : V) : M.FinStage w → J (∃ l : List S, M.Listed w l) := by
  refine M.o.wf.induction (C := fun w => M.FinStage w → J (∃ l : List S, M.Listed w l)) w fun w ih hnl => ?_
  jcases M.stage_cases w with hmin | ⟨w', hw'⟩ | hlim
  · refine ret ⟨[], fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · jobtain ⟨n, _, hn⟩ := h
      exact absurd' (hmin _ hn)
    · exact absurd' (map (by simp) h)
  · jobtain ⟨l, hl⟩ := ih w' hw'.1 (hnl.mono (M.o.le_of_lt hw'.1))
    exact fin_succ hw' hl
  · exact absurd' (hnl w (M.o.le_refl w) hlim)

/-- **`L_{w+1} = 𝒫(L_w)` at the finite stages**: below the first nonzero limit, the members of the
next stage are exactly the sets with members in `L_w`. -/
theorem stageSet_succ_fin {w w' : V} (hs : M.o.IsSucc w w') (hnl : M.FinStage w) (y : S) :
    M.mem y (M.stageSet w') ↔ ∀ z, M.mem z y → M.mem z (M.stageSet w) := by
  jobtain ⟨l, hl⟩ := fin_of_noLimit w hnl
  rw [M.mem_stageSet]
  constructor
  · intro hy z hz
    exact (M.mem_stageSet w z).2 (mem_of_succ hs hy hz)
  · intro h
    exact stage_of_sub_fin hl (fun z hz => (M.mem_stageSet w z).1 (h z hz)) w' hs.1

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

/-- **A stage with no nonzero limit at or below it is listed by a list.** -/
theorem fin_of_noLimit {W : Type u} {o : WO W} (em : ∀ p : Prop, p ∨ ¬ p) :
    ∀ w : W, (∀ v, o.le v w → ¬ (o.IsLimit v ∧ ∃ v', o.lt v' v)) →
      ∃ l : List (L o), ∀ x, stageLt o w x ↔ x ∈ l := by
  recover em => Univ.fin_of_noLimit (M := Univ.classic em o)

end Constructible.Hierarchy.L
