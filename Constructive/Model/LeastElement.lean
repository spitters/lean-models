/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Recursion

/-!
# Least elements from a choice function that is a set

The field `dt_least` asks that `least` map every definable term to a definable term. For `least α :=` the least
member of `α` in the well-order of `U o` (`TowerCore.least`, `Constructive.Model.Sets`) this needs the
definability of that well-order inside `U o`.

Here `least` is taken from a choice function. `c.ChS`: **there is a set `F` such that `app F α` is a member of `α` for
every inhabited set `α` of the stage `top`.** `c.chF` is the least such set in the well-order of `U o` (a
definition by unique choice; no definability of the order is used), and `c.lst α := app chF α`. Then
`least_mem` is the property of `F`, and `dt_least` is the rule of application.

`c.ChS` is proved in `Constructive.Choice.Instance`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-- `F` is a choice function for the inhabited sets of the stage `top`. -/
def TowerCore.IsCh (F : U o) : Prop :=
  ∀ α, U.stageLt o c.top α → J (∃ a, U.mem o a α) → U.mem o (c.app F α) α

instance (F : U o) : Closed (c.IsCh F) :=
  inferInstanceAs (Closed (∀ α, U.stageLt o c.top α → J (∃ a, U.mem o a α) → U.mem o (c.app F α) α))

/-- **The stage `top` has a choice function that is a set**, under the modality. -/
def TowerCore.ChS : Prop := J (∃ F : U o, c.IsCh F)

/-- The least choice function in the well-order of `U o`, or `emp`. -/
def TowerCore.chF : U o := sel o (U.LeastIn o c.IsCh) c.emp

theorem TowerCore.chF_spec (hC : c.ChS) : c.IsCh c.chF := by
  intro α hα hne
  jobtain ⟨x, hx⟩ := U.leastIn_nonempty o c.IsCh hC
  have e : c.chF = x := sel_eq o hx fun x' hx' => U.leastIn_subsingleton o c.IsCh x' x hx' hx
  rw [e]
  exact hx.1 α hα hne

/-- **The chosen member.** -/
def TowerCore.lst (α : U o) : U o := c.app c.chF α

theorem TowerCore.lst_mem (hC : c.ChS) (α : U o) (hα : U.stageLt o c.top α) (h : J (∃ a, U.mem o a α)) :
    U.mem o (c.lst α) α := c.chF_spec hC α hα h

theorem TowerCore.dt_lst {E : Type u} {V : (E → U o) → Prop} {α : E → U o} (hα : c.DT V α) :
    c.DT V fun e => c.lst (α e) :=
  fun D ε hv => c.rep_app (c.rep_const D c.chF) (hα D ε hv)

end Constructive
