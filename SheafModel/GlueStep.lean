/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueLift
import SheafModel.GlueFull
import SheafModel.GlueWElim
import SheafModel.StepFib

/-!
# The step between two levels of the sheaf model, on the codes without names

For a preorder `K` with a topology and a level `modelLevelE K` of the universe of sheaves (with further base codes
`XE : ExtraBase K`):

* `sheafCoreE K Goal hG : FullModelCore Goal K 1`: the sheaf model with one universe on the level, with the
  indexed W-types of the level;
* `rawStep K Goal hG : StepBase Goal K 1`: the data of a step whose model below is `sheafCoreE` on the level and
  whose model above is `sheafCoreE` on the level above (`nextExtra K`). The code of a code `A` of the level is
  `liftU A`. It carries the functions, isomorphisms and relations of the level to the level above
  (`StepBase.fibFun`, `StepBase.fibIso`, `StepBase.relB`).
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-- **The sheaf model with one universe on a level with further base codes.** -/
def sheafCoreE (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) : FullModelCore.{v, max v u + 1} Goal K 1 :=
  sheafFullCoreOfE.{v, u} K Goal hG (glueFullW (modelLevelE.{v, u} K))

/-- **The data of the step between a level and the level above**, on the codes without names. -/
def rawStep (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) : StepBase.{v, max v u + 1} Goal K 1 where
  T := sheafCoreE.{v, u} K Goal hG
  B := sheafCoreE.{v, max v u + 1} (XE := nextExtra.{v, u} K) K Goal hG
  pos := Nat.le_refl 1
  fib := fun {_ _} X => liftU X
  fib_eq := fun {_ _} X Y => liftU_eq X Y
  fib_res := fun {_ _} h {_} X => liftU_res h X
  toT := fun {_ _ _} x => liftDownEl x
  ofT := fun {_ _ _} y => liftUpEl y
  toT_rel := fun {_ _ _ _} x y => liftDownEl_rel x y
  toT_ofT := fun {_ _ _} y => liftDownEl_up y
  toT_res := fun {_ _} h {_ _} x => liftDownEl_res h x
  prp := fun {_} A => prpDown A
  prp' := fun {_} X => prpUp X
  prp_eq := fun {_} A A' => prpDown_eq A A'
  prp_res := fun {_ _} h A => prpDown_res h A
  prp_prp' := fun {_} X => prpDown_up X
  prpEl := fun {_ _} x => prpDownEl x
  prpEl' := fun {_ _} y => prpDownEl' y
  uni := fun p => uniU.{v, u} K 1 p
  uniIn := fun {_} X => uniIn X
  uniOut := fun {_} x => uniOut x
  uniOut_in := fun {_} X => uniOut_in X
  uni_eqv := fun {_} x y => uni_eqv x y
  uni_along := fun {_ _} h => uni_along h
  uniOut_along := fun {_ _} h a a₁ r => uniOut_along h a a₁ r

end SheafModel
