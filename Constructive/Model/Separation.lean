/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Graph
import Constructive.Majorant.UniverseSeparation
import Constructible.Modal.LeastElement

/-!
# The cut of an arbitrary set by `P r` is a set

`cut_set_core` (`Constructive.Majorant.UniverseSeparation`) cuts the sets of the stage `lev 0`. The fields `lev`,
`lev_lt`, `top_lt` of `TowerCore` are not used by `c.data`, so they may be replaced: `c.nx w` is the least stage
above `w` (it exists by `unb`; it is an element by unique choice in the complete type `HasUC.Val W`), and
`c.above v hv` is the core with the stages `v, nx v, nx (nx v), …` for `lev`. Its data are the data of `c` by
`rfl`.

* `TowerCore.cut_any`: **for every set `a` and every shape `r`, the members of `a` that satisfy `P r` are a
  set.**
* So `lev`, `lev_lt`, `top_lt` follow from the other fields of `TowerCore` and the existence of one stage above
  `top`: `TowerCore.above`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-- **The least stage above `w`.** -/
def TowerCore.nx (w : HasUC.Val W) : HasUC.Val W :=
  Complete.the (o.val.Least fun w' => o.val.lt w w') (fun _ => inferInstance) (o.val.exists_min _ (c.unb w))
    fun _ _ hx hy => of_J (o.val.least_unique _ hx hy)

theorem TowerCore.nx_lt (w : HasUC.Val W) : o.val.lt w (c.nx w) :=
  (Complete.the_spec (o.val.Least fun w' => o.val.lt w w') (fun _ => inferInstance) (o.val.exists_min _ (c.unb w))
    fun _ _ hx hy => of_J (o.val.least_unique _ hx hy)).1

/-- The stages `v, nx v, nx (nx v), …`. -/
def TowerCore.levAt (v : HasUC.Val W) : Nat → HasUC.Val W
  | 0 => v
  | k + 1 => c.nx (TowerCore.levAt v k)

/-- **The core with the tower moved to a stage `v` above `top`.** -/
def TowerCore.above (v : HasUC.Val W) (hv : o.val.lt c.top v) : TowerCore o B :=
  { c with lev := c.levAt v, lev_lt := fun k => c.nx_lt (c.levAt v k), top_lt := hv }

theorem TowerCore.above_data (v : HasUC.Val W) (hv : o.val.lt c.top v) : (c.above v hv).data = c.data := rfl

/-- **The cut of an arbitrary set by `P r` is a set.** -/
theorem TowerCore.cut_any (r : RSh) (a : U o) : ∃ s : U o, ∀ x, U.mem o x s ↔ U.mem o x a ∧ P c.base r x := by
  apply U.desc o fun x => U.mem o x a ∧ P c.base r x
  jobtain ⟨v, hv⟩ := c.stages [a]
  jobtain ⟨m, h1, h2, _⟩ := o.val.exists_max v c.top
  jobtain ⟨m', hm⟩ := c.unb m
  have ht : o.val.lt c.top m' := o.val.lt_of_le_of_lt h2 hm
  obtain ⟨_, s, _, hs⟩ := cut_set_core (c.above m' ht) r (a := a)
    (st_lt hm (U.stageLt_mono o h1 (hv a (by simp))))
  exact ret ⟨s, hs⟩

/-- The members of the cut by `P r` of a class that is a set. For such a class the default `emp` of `setOr` is not
taken. -/
theorem TowerCore.mem_cut {Q : U o → Prop} [∀ z, Closed (Q z)] (r : RSh) (h : J (∃ s : U o, ∀ z, U.mem o z s ↔ Q z))
    (z : U o) : U.mem o z (setOr o (fun p => P c.base r p ∧ Q p) c.emp) ↔ P c.base r z ∧ Q z := by
  refine mem_setOr o ?_ z
  jobtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := c.cut_any r s
  exact ret ⟨t, fun z => (ht z).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, (hs z).1 h1⟩, fun ⟨h1, h2⟩ => ⟨(hs z).2 h2, h1⟩⟩⟩

end Constructive
