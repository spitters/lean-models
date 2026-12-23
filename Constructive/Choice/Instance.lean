/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Choice.OrderSet
import Constructible.WellOrder.Universe.OverStage
import Constructive.Model.Instance
import Constructive.Interpretation.Interface
import Constructive.Model.Arithmetic

/-!
# `ChS` holds for every `TowerCore`

* `TowerCore.ordS`: **the order `U.lt` of the stage `top` is a set of `U o`**, for every `TowerCore`, over every
  `Truth` with unique choice. It follows from `UnivC.exists_orderSet`
  (`Constructible.WellOrder.Universe.OverStage`) at the universe `UnivC.values o` and the stage `top`, which is a
  nonzero limit of limit stages (`Constructive.Choice.LimitStage`).
* `TowerCore.chS`: **`c.ChS`**, with no hypothesis.
* `TowerCore.frameP`: the instance of `GFrame` from `PowS o` alone.
* `pi02_of_choice_tower_pow`: `pi02_of_choice_tower` without the hypothesis `ChS`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe u w

section

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

/-- **The order of the stage `top` is a set.** -/
theorem TowerCore.ordS : c.OrdS :=
  c.ordS_of_exact ((UnivC.values o).exists_orderSet c.unb c.top_limit (fun _ hw => c.top_limLim hw) c.top_pos)

/-- **The stage `top` has a choice function that is a set.** -/
theorem TowerCore.chS : c.ChS := c.chS_of_ordS c.ordS

/-- **The instance of `GFrame` from a power set at every stage.** -/
def TowerCore.frameP (hP : PowS o) : GFrame (U o) (LB (groundOf c.data)) := c.frame hP c.chS

theorem TowerCore.frameP_base (hP : PowS o) : (c.frameP hP).toBase = c.base := rfl

end

/-- **True `Π⁰₂` statements from the stages, without `ChS`.** If at each modality `J P := (P → A) → A` there are unique
choice and a well-order of stages with `TowerCore` and `PowS`, then every `Π⁰₂` statement that the type theory derives
from `choice` at `Type`, by a derivation with the sorts `Sort 0`, `Sort 1`, `Sort 2`, is true. -/
theorem pi02_of_choice_tower_pow
    (H : ∀ A : Prop, ∃ (uc : @HasUC.{u} (Truth.friedman A)) (W : Type u) (o : @WO (Truth.friedman A) W)
      (B : Type w) (_ : @TowerCore (Truth.friedman A) uc W o B), @PowS (Truth.friedman A) uc W o)
    {e : Tm 1} {a b : Tm 3}
    (d : TypeTheory.Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, ∃ j, f k j = g k j :=
  pi02_of_choice_tower.{u, w} (fun A => by
    obtain ⟨uc, W, o, B, c, hP⟩ := H A
    exact ⟨uc, W, o, B, c, hP, @TowerCore.chS (Truth.friedman A) uc W o B c⟩) d hd f g da db

end Constructive
