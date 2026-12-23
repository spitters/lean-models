/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.DefinablePowerSet

/-!
# The stage sets satisfy the recursion of `Def`

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o` or proved without `em`.

`stageSet w` is `L_w` as an element of the universe (`Constructible.Ordinal`). In terms of `DefMem`
(membership in the internal `Def`, `Constructible.Coding.DefinablePowerSet`):

* `stageSet_least`: `L_m = ∅` for the least stage `m`;
* `stageSet_succ`: **`L_{w'} = Def(L_w)`** for `w'` the successor of `w`;
* `stageSet_limit`: `L_w = ⋃_{v < w} L_v` for a limit `w`.

These are the clauses of the recursion `β ↦ L_β` that the formula `y = L_β` states internally.

Counterpart: Devlin, *Constructibility*, II.1; Paulson, Isabelle/ZF `L_axioms.thy` (`Lset_succ`,
`Lset_Union`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

theorem stageSet_least {m : V} (hm : ∀ v, M.o.lt v m → J False) (y : S) : M.mem y (M.stageSet m) → J False := by
  rw [M.mem_stageSet]
  exact fun h => bind h fun ⟨n, _, hn⟩ => hm _ hn

/-- Satisfaction in `(L_w, ∈)` as an element is satisfaction over the stage. -/
theorem satIn_stageSet (w : V) (φ : Form) (v : List S) :
    M.SatIn (M.stageSet w) φ v ↔ SatR (M.stageLt w) M.mem Eq φ v := by
  have : (fun x => M.mem x (M.stageSet w)) = M.stageLt w := funext fun x => propext (M.mem_stageSet w x)
  unfold SatIn
  rw [this]

/-- The members of `Def(L_w)` are the sets defined over `L_w`. -/
theorem defMem_stageSet_iff (w : V) (y : S) :
    M.DefMem (M.stageSet w) y ↔ J (∃ (φ : Form) (a : List S), M.Defines w φ a y) := by
  refine J_congr (exists_congr fun φ => exists_congr fun a => and_congr ?_ (forall_congr' fun z => ?_))
  · exact forall_congr' fun x => imp_congr Iff.rfl (M.mem_stageSet w x)
  · rw [M.satIn_stageSet, M.mem_stageSet]

/-- **`L_{w'} = Def(L_w)`** for `w'` the successor of `w`. -/
theorem stageSet_succ {w w' : V} (hs : M.o.IsSucc w w') (y : S) :
    M.mem y (M.stageSet w') ↔ M.DefMem (M.stageSet w) y := by
  rw [M.mem_stageSet, M.defMem_stageSet_iff]
  constructor
  · intro h
    jobtain ⟨n, rfl, hn⟩ := h
    jcases hs.2 _ hn with hlt | heq
    · -- `y ∈ L_w`: defined by `v₀ ∈ v₁` with the parameter `y`
      have hy : M.stageLt w (M.denote n) := ret ⟨n, rfl, hlt⟩
      refine ret ⟨.mem 0 1, [M.denote n], ?_, fun z => ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact hy
      · rw [Sat, SatR_mem01]
        exact ⟨fun h => ⟨M.trans_stage hy h, h⟩, fun h => h.2⟩
    · obtain ⟨ψ, qs, hd⟩ := M.isNode_exists n
      have hd := M.defines_denote hd
      rw [heq] at hd
      exact ret ⟨ψ, _, hd⟩
  · intro h
    jobtain ⟨φ, a, hd⟩ := h
    exact M.stageLt_of_defines hd hs.1

/-- At a limit, `L_w` is the union of the earlier stages. -/
theorem stageSet_limit {w : V} (hl : M.o.IsLimit w) (y : S) :
    M.mem y (M.stageSet w) ↔ J (∃ v, M.o.lt v w ∧ M.mem y (M.stageSet v)) := by
  rw [M.mem_stageSet]
  constructor
  · intro h
    jobtain ⟨n, hn, hnw⟩ := h
    exact map (fun ⟨v, hnv, hvw⟩ => ⟨v, hvw, (M.mem_stageSet v y).2 (ret ⟨n, hn, hnv⟩)⟩) (hl _ hnw)
  · intro h
    jobtain ⟨v, hvw, hy⟩ := h
    exact M.stageLt_mono (M.o.le_of_lt hvw) ((M.mem_stageSet v y).1 hy)

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

theorem stageSet_least {m : W} (hm : ∀ v, ¬ o.lt v m) (y : L o) : ¬ mem o y (stageSet o m) := by
  rw [mem_stageSet]
  rintro ⟨n, _, hn⟩
  exact hm _ hn

/-- Satisfaction in `(L_w, ∈)` as an element is satisfaction over the stage. -/
theorem satIn_stageSet (w : W) (φ : Form) (v : List (L o)) :
    SatIn o (stageSet o w) φ v ↔ SatR (stageLt o w) (mem o) Eq φ v := by
  have : (fun x => mem o x (stageSet o w)) = stageLt o w := funext fun x => propext (mem_stageSet o w x)
  unfold SatIn
  rw [this]

/-- **`L_{w'} = Def(L_w)`** for `w'` the successor of `w`. -/
theorem stageSet_succ {w w' : W} (hs : o.IsSucc w w') (y : L o) :
    mem o y (stageSet o w') ↔ DefMem (stageSet o w) y := by
  rw [mem_stageSet]
  constructor
  · rintro ⟨n, rfl, hn⟩
    rcases hs.2 _ hn with hlt | heq
    · -- `y ∈ L_w`: defined by `v₀ ∈ v₁` with the parameter `y`
      have hy : stageLt o w (mk o n) := ⟨n, rfl, hlt⟩
      refine ⟨.mem 0 1, [mk o n], ?_, fun z => ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact (mem_stageSet o w _).2 hy
      · rw [satIn_stageSet, SatR_mem01, mem_stageSet]
        exact ⟨fun h => ⟨trans_stage o hy h, h⟩, fun h => h.2⟩
    · obtain ⟨ψ, b, hd⟩ := name_defines o n
      rw [heq] at hd
      refine ⟨ψ, b, fun x hx => (mem_stageSet o w x).2 (hd.1 x hx), fun z => ?_⟩
      rw [hd.2 z, satIn_stageSet, mem_stageSet]
  · rintro ⟨φ, a, ha, hy⟩
    have hd : Defines o w φ a y := by
      refine ⟨fun x hx => (mem_stageSet o w x).1 (ha x hx), fun z => ?_⟩
      rw [hy z, satIn_stageSet, mem_stageSet]
    exact stageLt_of_defines o hd hs.1

/-- At a limit, `L_w` is the union of the earlier stages. -/
theorem stageSet_limit {w : W} (hl : o.IsLimit w) (y : L o) :
    mem o y (stageSet o w) ↔ ∃ v, o.lt v w ∧ mem o y (stageSet o v) := by
  rw [mem_stageSet, limit_eq_union o hl]
  exact exists_congr fun v => and_congr Iff.rfl (mem_stageSet o v y).symm

end L

end Constructible.Hierarchy
