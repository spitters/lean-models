/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Choice.OfOrder
import Constructive.Choice.LimitStage
import Constructible.Function

/-!
# From the well-order of a universe to `OrdS`

The definable well-order is stated over a universe `M : Univ V S`
(`Constructible.WellOrder.Universe.OverStage`). Here its result at `Univ.values o` is brought to the form `c.OrdS` of
`Constructive.Choice.OfOrder`:

* `isPair_iff`: the pair of `Constructible.Function` (`Univ.IsPair`) is the pair `prU`;
* `lt_values`: the order `Univ.lt` is `U.lt`;
* `TowerCore.ordS_of_exact`: a set that is exactly the order on the stage `top` gives `c.OrdS`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-- The order `Univ.lt` at `Univ.values o` is `U.lt`. -/
theorem lt_values (x y : U o) : (Univ.values o).lt x y ↔ U.lt o x y := Iff.rfl

/-- The pair `c.pr a b` is a pair in the sense of `Univ.IsPair`. -/
theorem TowerCore.isPair_pr (a b : U o) : (Univ.values o).IsPair (c.pr a b) a b := by
  have h : KpU o (c.pr a b) a b := prU_spec o c.unb a b
  jobtain ⟨s, hs, h⟩ := h
  jobtain ⟨d, hd, hp⟩ := h
  intro z
  refine (hp z).trans (J_congr (or_congr ⟨fun e => ?_, fun hz => ?_⟩ ⟨fun e => ?_, fun hz => ?_⟩))
  · rw [e]
    exact hs
  · exact U.ext o _ _ fun t => (hz t).trans (hs t).symm
  · rw [e]
    exact hd
  · exact U.ext o _ _ fun t => (hz t).trans (hd t).symm

/-- **The pair of `Univ.IsPair` is `c.pr`.** -/
theorem TowerCore.isPair_iff (p a b : U o) : (Univ.values o).IsPair p a b ↔ p = c.pr a b :=
  ⟨fun h => (Univ.values o).pair_unique h (c.isPair_pr a b), fun e => e ▸ c.isPair_pr a b⟩

/-- **A set that is exactly the order on the stage `top` gives `OrdS`.** The hypothesis is `ExactLt top R` at
`Univ.values o`. -/
theorem TowerCore.ordS_of_exact
    (h : J (∃ R : U o, ∀ p, U.mem o p R ↔ J (∃ x y, (Univ.values o).stageLt c.top x ∧
      (Univ.values o).stageLt c.top y ∧ (Univ.values o).IsPair p x y ∧ (Univ.values o).lt x y))) : c.OrdS := by
  unfold TowerCore.OrdS
  jobtain ⟨R, hR⟩ := h
  refine ret ⟨R, fun x y hx hy => ⟨fun hm => ?_, fun hlt => (hR _).2 (ret ⟨x, y, hx, hy, c.isPair_pr x y, hlt⟩)⟩⟩
  jobtain ⟨x', y', _, _, hp, hlt⟩ := (hR _).1 hm
  obtain ⟨e1, e2⟩ := prU_inj o c.unb ((c.isPair_iff _ x' y').1 hp)
  rw [e1, e2]
  exact hlt

end Constructive
