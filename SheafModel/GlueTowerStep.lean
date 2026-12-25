/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTower
import SheafModel.GlueLiftSum
import SheafModel.GlueLiftQuot
import SheafModel.StepWInd

/-!
# The step of a tower of universes in the sheaf model

* `rawCmp K Goal hG : (rawStep K Goal hG).Cmp`: the natural numbers, the sums and the quotients of a level of the
  sheaf model, as codes of the level above, are isomorphic to those of the level above (`natLift`, `sumLift`,
  `quotLift`);
* `SheafTower.stepOf tw cw`: **the step**, from a tower with `m + 1` universes on a level to a tower with `m + 2`
  universes on the level above, over the same preorder with the same topology, from a comparison `cw` of the
  indexed W-types of the two levels. Its codes are the codes of the level above with the names of
  `StepBase.deco`: at a level up to `m + 1` a code of the tower below, no condition at level `0` and above
  `m + 1`. The universe of level `m + 1` is the base code `NT.univ` of the level above, whose elements are the
  codes of the level below: a universe of sheaves is a sheaf.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-- **The comparisons of two consecutive levels of the sheaf model**, for the natural numbers, the sums and the
quotients. -/
def rawCmp (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) : (rawStep.{v, u} K Goal hG).Cmp where
  nat := fun p => natLift.{v, u} Goal hG p
  nat_along := fun {_ _} h => natLift_along.{v, u} Goal hG h
  sum := fun {_ _} _ X Y => sumLift.{v, u} X Y
  sum_along := fun {_ _} h {_} _ {_ _ _ _} cX cY => sumLift_along.{v, u} h cX cY
  quot := fun {_ _} X R => quotLift.{v, u} Goal hG X R
  quot_along := fun {_ _} h {_ _ _ _ _} cX cR => quotLift_along.{v, u} Goal hG h cX cR

namespace SheafTower

variable {K} {Goal : Prop} {hG : ∀ p : K.P, Bot p → Goal} {m : Nat}

/-- **The step of a tower**: from `m + 1` universes on a level to `m + 2` universes on the level above, from a
comparison of the indexed W-types of the two levels. -/
def stepOf (tw : SheafTower.{v, u} K Goal hG m) (cw : (rawStep.{v, u} K Goal hG).WHyp) :
    @SheafTower.{v, max v u + 1} K _ (nextExtra.{v, u} K) Goal hG (m + 1) :=
  @SheafTower.mk.{v, max v u + 1} K _ (nextExtra.{v, u} K) Goal hG (m + 1)
    tw.stepBase.deco
    (fun {_} _ => PUnit.unit)
    (fun {_} _ => .hi (Nat.lt_succ_self (m + 1)))
    (stepUniv tw.stepBase)
    (step_prop_ext tw.stepBase)
    (stepPi tw.stepBase)
    (fun {p _} _ _ _ => ((modelCoreE.{v, max v u + 1} (XE := nextExtra.{v, u} K) K).S p).codeEq_refl _)
    (stepSig tw.stepBase)
    (stepUnit tw.stepBase)
    (stepEq tw.stepBase)
    (stepNatCmp tw.stepBase (tw.stepCmp (rawCmp.{v, u} K Goal hG)))
    (stepSumCmp tw.stepBase (tw.stepCmp (rawCmp.{v, u} K Goal hG)))
    (stepQuotCmp tw.stepBase (tw.stepCmp (rawCmp.{v, u} K Goal hG)))
    (stepWCmp tw.stepBase (tw.stepWHyp cw))

end SheafTower

end SheafModel
