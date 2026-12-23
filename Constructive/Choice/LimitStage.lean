/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.LeastElement
import Constructible.Ordinal

/-!
# The stage `top` of a `TowerCore` is a limit of limit stages

The classical proof that `<_L` on `L_δ` is definable over `L_δ` (`Constructible.WellOrder.OverStage`) asks that `δ`
be a limit of limit stages. For the stage `top` of a `TowerCore` this follows from the fields `pow`, `top_iff` and
`supN_le`, with no hypothesis on the order above `top`:

* `TowerCore.pos_lt_nxt`, `TowerCore.pos_lt_top`, `TowerCore.lt_pos`: the stages of the bounds increase along
  `nxt`, lie below `top`, and are cofinal in `top`. The stages are compared through their ordinals: the
  ordinal of the stage `pos b` is a subset of that stage, so by `pow` it is a set of the stage `pos (nxt b)`.
* `TowerCore.top_limit`: `top` is a limit stage.
* `TowerCore.top_limLim`: between a stage below `top` and `top` there is a limit stage: the least stage above
  the stages of `b, nxt b, nxt (nxt b), …`, which is at most the stage of their supremum `supN`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

/-- The ordinal of a stage, in `U o`. -/
abbrev ordS (o : WO W) (v : HasUC.Val W) : U o := (Univ.values o).ordL v

theorem ordS_stage {v w : HasUC.Val W} (h : o.val.lt v w) : U.stageLt o w (ordS o v) :=
  (Univ.values o).ordL_stage h

theorem ordS_not (v : HasUC.Val W) : U.stageLt o v (ordS o v) → J False :=
  (Univ.values o).not_stageLt_ordL v

theorem ordS_sub (v : HasUC.Val W) (z : U o) (hz : U.mem o z (ordS o v)) : U.stageLt o v z :=
  (((Univ.values o).mem_ordL v z).1 hz).1

/-- A stage that contains the ordinal of `v` is above `v`. -/
theorem lt_of_ordS {v w : HasUC.Val W} (h : U.stageLt o w (ordS o v)) : o.val.lt v w := by
  jcases o.val.tri v w with h1 | h1 | h1
  · exact h1
  · subst h1
    exact absurd' (ordS_not v h)
  · exact absurd' (ordS_not v (U.stageLt_mono o (o.val.le_of_lt h1) h))

/-- The stages of the bounds increase along `nxt`. -/
theorem TowerCore.pos_lt_nxt (b : B) : o.val.lt (c.pos b) (c.pos (c.nxt b)) :=
  lt_of_ordS (c.pow b _ (ordS_sub _))

/-- The stages of the bounds lie below `top`. -/
theorem TowerCore.pos_lt_top (b : B) : o.val.lt (c.pos b) c.top :=
  lt_of_ordS ((c.top_iff _).2 (ret ⟨c.nxt b, c.pow b _ (ordS_sub _)⟩))

/-- The stages of the bounds are cofinal in `top`. -/
theorem TowerCore.lt_pos {v : HasUC.Val W} (h : o.val.lt v c.top) : J (∃ b, o.val.lt v (c.pos b)) := by
  jobtain ⟨b, hb⟩ := (c.top_iff _).1 (ordS_stage h)
  exact ret ⟨b, lt_of_ordS hb⟩

/-- **`top` is a limit stage.** -/
theorem TowerCore.top_limit : o.val.IsLimit c.top := fun v hv => by
  jobtain ⟨b, hb⟩ := c.lt_pos hv
  exact ret ⟨c.pos b, hb, c.pos_lt_top b⟩

/-- `top` is not the least stage. -/
theorem TowerCore.top_pos : ∃ v, o.val.lt v c.top := ⟨c.pos c.b0, c.pos_lt_top c.b0⟩

/-- **`top` is a limit of limit stages.** -/
theorem TowerCore.top_limLim {w : HasUC.Val W} (hw : o.val.lt w c.top) :
    J (∃ l, o.val.IsLimit l ∧ o.val.lt w l ∧ o.val.lt l c.top) := by
  jobtain ⟨b, hb⟩ := c.lt_pos hw
  let g : Nat → B := itr c.nxt b
  have hg : ∀ k, o.val.lt (c.pos (g k)) (c.pos (g (k + 1))) := fun k => c.pos_lt_nxt (g k)
  have hs : ∀ k, o.val.lt (c.pos (g k)) (c.pos (c.supN g)) := fun k =>
    lt_of_ordS (c.supN_le g (k + 1) _ (c.pow (g k) _ (ordS_sub _)))
  jobtain ⟨l, hl, hmin⟩ := o.val.exists_min (fun l => ∀ k, o.val.lt (c.pos (g k)) l) (ret ⟨_, hs⟩)
  have hls : o.val.le l (c.pos (c.supN g)) := by
    jcases o.val.tri l (c.pos (c.supN g)) with h | h | h
    · exact o.val.le_of_lt h
    · exact ret (Or.inr h)
    · exact absurd' (hmin _ hs h)
  refine ret ⟨l, fun v hv => ?_, o.val.trans hb (hl 0), o.val.lt_of_le_of_lt hls (c.pos_lt_top _)⟩
  jcases Truth.em (∃ k, o.val.le v (c.pos (g k))) with ⟨k, hk⟩ | hn
  · exact ret ⟨c.pos (g (k + 1)), o.val.lt_of_le_of_lt hk (hg k), hl (k + 1)⟩
  · refine absurd' (hmin v (fun k => ?_) hv)
    jcases o.val.tri (c.pos (g k)) v with h | h | h
    · exact h
    · exact absurd' (hn ⟨k, ret (Or.inr h.symm)⟩)
    · exact absurd' (hn ⟨k, o.val.le_of_lt h⟩)

end Constructive
