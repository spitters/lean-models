/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.GluePi
import Cwf.HomFormers
import Cwf.Instances.Set
import Cwf.Instances.GroupoidFormers

/-!
# The constructions at the models of sets and of families over groupoids

The product, the gluing along global sections and its `Π`, and the projections, applied to the set
model and to the model of families over groupoids.
-/

namespace Cwf

universe u

/-- The product of the set model and the model of families over groupoids has `Π`-types. -/
def setGpdPi : (SetCwF.cwf.{u}.prod GpdCwF.cwf.{u}).PiF Level.imax :=
  SetCwF.pi.prod GpdCwF.pi

/-- The first projection of the product preserves them. -/
theorem setGpdPi_fst :
    (CwF.prodFst SetCwF.cwf.{u} GpdCwF.cwf.{u}).PresPi setGpdPi SetCwF.pi :=
  CwF.prodFst_pi _ _

/-- The set model glued along its global sections has `Π`-types. -/
def glueSetPi : (Cwf.glueCwF SetCwF.cwf.{u}).PiF Level.imax := Cwf.gluePi SetCwF.pi

/-- The model of families over groupoids glued along its global sections has `Π`-types. -/
def glueGpdPi : (Cwf.glueCwF GpdCwF.cwf.{u}).PiF Level.imax := Cwf.gluePi GpdCwF.pi

/-- The projection of the glued set model. -/
def glueSetProj : (Cwf.glueCwF SetCwF.cwf.{u}).Hom SetCwF.cwf.{u} := Cwf.glueProj _

/-- The binary relational model of the set model with itself has `Π`-types. -/
def relSetPi : (Cwf.relCwF SetCwF.cwf.{u} SetCwF.cwf.{u}).PiF Level.imax :=
  Cwf.gluePi (SetCwF.pi.prod SetCwF.pi)

/-- `β` for application in the set model: `(λ b) a = b[a]`, an equation of terms over `Γ`. -/
example {ℓ ℓ' : Nat} {Γ : Type u} (A : SetCwF.cwf.{u}.Ty ℓ Γ)
    (b : SetCwF.cwf.{u}.Tm ℓ' (SetCwF.cwf.ext Γ A)) (a : SetCwF.cwf.{u}.Tm ℓ Γ)
    (ha : SetCwF.cwf.tp a = A) :
    SetCwF.pi.app A (SetCwF.cwf.tp b) (SetCwF.pi.lam A b) (SetCwF.pi.tp_lam A b) a ha =
      SetCwF.cwf.subTm (SetCwF.cwf.sec a ha) b :=
  SetCwF.pi.app_lam A b _ a ha

end Cwf
