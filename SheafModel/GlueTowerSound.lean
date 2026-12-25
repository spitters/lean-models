/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTowerStep
import SheafModel.GlueTowerBase
import SheafModel.GlueTowerEM
import SheafModel.GlueTowerAcc
import SheafModel.FullConsistency

/-!
# The sheaf model with several universes: the theorems of a tower

For a tower `tw : SheafTower K Goal hG m` over a preorder `K` with a topology, the model `tw.model` is a
`FullModelCore Goal K (m + 1)`, so the general theorems of `FullSoundness` and `FullConsistency` hold in it. They are
restated here for towers (`SheafTower.sound`, `SheafTower.consistent`, `SheafTower.consistent_false`,
`SheafTower.numerals`).

The towers with two, three and four universes are the base tower and one, two and three steps. A step takes a
comparison of the W-types of the level and the level above (`(rawStep K Goal hG).WHyp`); the towers here take the
comparisons as arguments (`tower2Of`, `tower3Of`, `tower4Of`), so that the universe levels of the three steps are
checked independently of the proof of the comparison.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue TypeTheory Full

namespace SheafTower

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {Goal : Prop}
  {hG : ∀ p : K.P, Bot p → Goal} {m : Nat} (tw : SheafTower.{v, u} K Goal hG m)

include tw

/-- **Soundness in the model of a tower**: a derivation within `m + 1` universes denotes related elements of a code
that its type denotes, or equal codes. -/
theorem sound {k : Nat} {Γ : Ctx k} {e₁ e₂ t : Tm k} (d : Der Γ e₁ e₂ t) (hd : d.Within (m + 1)) (p : K.P)
    (ρ : Valuation tw.model.C p k) (hρ : Valid tw.model Γ p ρ) :
    (∃ (ℓ : Nat) (T : (tw.model.C.S p).U ℓ) (x₁ x₂ : (tw.model.C.S p).El T), DenotesTy tw.model t p ρ ℓ T ∧
      Denotes tw.model e₁ p ρ ℓ T x₁ ∧ Denotes tw.model e₂ p ρ ℓ T x₂ ∧ (tw.model.C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : (tw.model.C.S p).U l), t = .sort l ∧ DenotesTy tw.model e₁ p ρ l T₁ ∧
      DenotesTy tw.model e₂ p ρ l T₂ ∧ (tw.model.C.S p).CodeEq T₁ T₂) :=
  soundness tw.model d hd p ρ hρ

/-- **Consistency of the theory with `m + 1` universes, up to `Goal`**: no closed term of `0 = 1`. -/
theorem consistent (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within (m + 1)) : Goal :=
  consistency tw.model p d hd

/-- **No closed term of `∀ P : Sort 0, P`** within `m + 1` universes, up to `Goal`. -/
theorem consistent_false (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (hd : d.Within (m + 1)) : Goal :=
  consistency_false tw.model p d hd

/-- **Derivably equal numerals are equal**, within `m + 1` universes, up to `Goal`. -/
theorem numerals {k : Nat} {Γ : Ctx k} {a b : Nat} (d : Der Γ (numeral a) (numeral b) .nat)
    (hd : d.Within (m + 1)) (p : K.P) (ρ : Valuation tw.model.C p k) (hρ : Valid tw.model Γ p ρ)
    (hk : a = b → Goal) : Goal :=
  numerals_sound tw.model d hd p ρ hρ hk

/-- Derivably equal closed numerals are equal, within `m + 1` universes, up to `Goal`. -/
theorem numerals_closed (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within (m + 1)) (hk : a = b → Goal) : Goal :=
  tw.numerals d hd p (emptyValuation p) (valid_nil p _) hk

end SheafTower

/-! ## The base codes of the first four levels -/

section Extras

variable (K : BasePreorder.{v}) [Topology K]

/-- The base codes of the level with one universe. -/
@[reducible] def extra1 : ExtraBase.{v, u} K := ExtraBase.single.{v, u} K

/-- The base codes of the level with two universes. -/
@[reducible] def extra2 : ExtraBase.{v, max v u + 1} K := @nextExtra.{v, u} K _ (extra1.{v, u} K)

/-- The base codes of the level with three universes. -/
@[reducible] def extra3 : ExtraBase.{v, (max v u + 1) + 1} K := @nextExtra.{v, max v u + 1} K _ (extra2.{v, u} K)

/-- The base codes of the level with four universes. -/
@[reducible] def extra4 : ExtraBase.{v, ((max v u + 1) + 1) + 1} K :=
  @nextExtra.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K)

end Extras

/-! ## The towers with two, three and four universes, from comparisons of W-types -/

section Towers

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

/-- The tower with one universe. -/
def tower1 : @SheafTower.{v, u} K _ (extra1.{v, u} K) Goal hG 0 :=
  @SheafTower.base.{v, u} K _ (extra1.{v, u} K) Goal hG

variable {K Goal hG}

/-- The tower with two universes, from a comparison of the W-types of the first two levels. -/
def tower2Of (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp) :
    @SheafTower.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 :=
  @SheafTower.stepOf.{v, u} K _ (extra1.{v, u} K) Goal hG 0 (tower1.{v, u} K Goal hG) c₁

/-- The tower with three universes. -/
def tower3Of (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp)
    (c₂ : (@rawStep.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG).WHyp) :
    @SheafTower.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG 2 :=
  @SheafTower.stepOf.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2Of.{v, u} c₁) c₂

/-- The tower with four universes. -/
def tower4Of (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp)
    (c₂ : (@rawStep.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG).WHyp)
    (c₃ : (@rawStep.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG).WHyp) :
    @SheafTower.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K) Goal hG 3 :=
  @SheafTower.stepOf.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG 2 (tower3Of.{v, u} c₁ c₂) c₃

/-- The model with four universes of these comparisons is a model of the theory with four universes over `K`. -/
example (c₁ : (@rawStep.{v, u} K _ (extra1.{v, u} K) Goal hG).WHyp)
    (c₂ : (@rawStep.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG).WHyp)
    (c₃ : (@rawStep.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG).WHyp) :
    FullModelCore.{v, (((max v u + 1) + 1) + 1) + 1} Goal K 4 :=
  @SheafTower.model.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K) Goal hG 3 (tower4Of.{v, u} c₁ c₂ c₃)

end Towers

end SheafModel
