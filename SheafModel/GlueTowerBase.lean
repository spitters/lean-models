/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTower
import SheafModel.DecoFull
import SheafModel.StepWInd

/-!
# The base of the towers: the sheaf model with one universe as a tower

* `trivDeco C`: the names of a core with one name for every code;
* `SheafTower.base K Goal hG : SheafTower K Goal hG 0`: the sheaf model with one universe on a level
  (`sheafCoreE K Goal hG`), as a tower: every code has the one name, every former is that of the sheaf model on the
  first components, and the comparisons of the inductive types are identities.
-/

set_option autoImplicit false

universe v u w

namespace SheafModel

open Sheaf Sheaf.Glue

/-- **The names with one name for every code.** -/
def trivDeco {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) : Deco C where
  Nm := fun _ _ _ => PUnit
  res := fun {_ _} _ {_ _} _ => PUnit.unit

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-- **The sheaf model with one universe on a level, as a tower.** -/
def SheafTower.base (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) : SheafTower.{v, u} K Goal hG 0 where
  D := trivDeco (modelCoreE.{v, u} K)
  nm0 := fun {_} _ => PUnit.unit
  top := fun {_} _ => PUnit.unit
  univ := (trivDeco (modelCoreE.{v, u} K)).fullUniv (fun {_ _} _ => PUnit.unit) (glueFullUniv.{v, u} K)
  prop_ext := (trivDeco (modelCoreE.{v, u} K)).full_prop_ext (glue_prop_ext (modelLevelE.{v, u} K))
  pi := (trivDeco (modelCoreE.{v, u} K)).fullPi (fun {_ _} _ => PUnit.unit) (glueFullPi (modelLevelE.{v, u} K))
  pi_fst := fun {p _} _ _ _ => ((modelCoreE.{v, u} K).S p).codeEq_refl _
  sig := (trivDeco (modelCoreE.{v, u} K)).fullSig (fun {_ _} _ => PUnit.unit) (glueFullSig (modelLevelE.{v, u} K))
  unit := (trivDeco (modelCoreE.{v, u} K)).fullUnit (fun {_ _} _ => PUnit.unit)
    (glueFullUnit (modelLevelE.{v, u} K))
  eq := (trivDeco (modelCoreE.{v, u} K)).fullEq (fun {_ _} _ => PUnit.unit) (glueFullEq (modelLevelE.{v, u} K))
  nat :=
    { natC := fun p => ⟨(glueFullNatE.{v, u} K Goal hG).natC p, PUnit.unit⟩
      nat_along := fun {_ _} h => (glueFullNatE.{v, u} K Goal hG).nat_along h
      iso := fun _ => KIso.refl _
      iso_along := fun {_ _} h => KIso.Along.ofCodeEq h _ _ }
  sum :=
    { sum := fun {_ _} hℓ A B => ⟨(glueFullSum.{v, u} K).sum hℓ A.1 B.1, PUnit.unit⟩
      sum_along := fun {_ _} h {_} hℓ {_ _ _ _} cA cB => (glueFullSum.{v, u} K).sum_along h hℓ cA cB
      iso := fun {_ _} _ _ _ => KIso.refl _
      iso_along := fun {_ _} h {_} _ {_ _ _ _} _ _ => KIso.Along.ofCodeEq h _ _ }
  quot :=
    { quot := fun {_ _} A R => ⟨(glueFullQuot (modelLevelE.{v, u} K)).quot A.1
        ((trivDeco (modelCoreE.{v, u} K)).relFst R), PUnit.unit⟩
      quot_along := fun {_ _} h {_ _ _ _ _} cA cR => (glueFullQuot (modelLevelE.{v, u} K)).quot_along h cA
        (fun {_} h' x y x₁ y₁ rx ry => cR h' x y x₁ y₁ rx ry)
      iso := fun {_ _} _ _ => KIso.refl _
      iso_along := fun {_ _} h {_ _ _ _ _} _ _ => KIso.Along.ofCodeEq h _ _ }
  w :=
    { w := fun {_ _ _ _ _} lv X => (trivDeco (modelCoreE.{v, u} K)).famOfFst (fun {_ _} _ => PUnit.unit)
        ((glueFullW (modelLevelE.{v, u} K)).w lv ((trivDeco (modelCoreE.{v, u} K)).wsigFst X))
      w_along := fun {_ _} h {_ _ _ _} lv {_ _} c => fun {_} h' y y₁ r =>
        (glueFullW (modelLevelE.{v, u} K)).w_along h lv ((trivDeco (modelCoreE.{v, u} K)).wsigFst_along h c) h' y y₁ r
      iso := fun {_ _ _ _ _} _ _ => FamIso.refl _
      iso_along := fun {_ _} h {_ _ _ _} _ {_ _} _ => FamIso.refl_along h _ _ }

end SheafModel
