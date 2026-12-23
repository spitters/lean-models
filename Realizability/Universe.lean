/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Mathlib.Logic.Small.Basic
import Realizability.NaturalModel
import Cwf.Formers

/-!
# The model of all families has no universes

In `assemblyCwF P` the types of positive level are all families of assemblies in `Type w`. A universe
would code all of them, among them the constant families at each `X : Type w`, by the elements of one
type in `Type w`. That is impossible, because `Type w` is not small (`univ_false`).
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- The ∇ assembly of a type: every element realised by every value. -/
def nablaType (X : Type w) : Assembly.{u, w} P where
  X := X
  R _ a := P.D a
  total _ := ⟨P.k, P.k_D⟩
  val _ _ h := h

/-- The constant family `nablaType X` over the terminal assembly, at level `ℓ + 1`. -/
def constNablaType (ℓ : Nat) (X : Type w) : (assemblyCwF.{u, w} P).Ty (ℓ + 1) (assemblyCwF.{u, w} P).one :=
  ⟨fun _ => nablaType P X, fun h => absurd h (by omega)⟩

/-- **The natural model of all families of assemblies has no universe tower.** -/
theorem univ_false : (assemblyCwF.{u, w} P).Univ → False := by
  intro V
  let U := V.U 1 (assemblyCwF.{u, w} P).one
  let g : Type w → (U.1 PUnit.unit).X := fun X =>
    castCarrier (V.tp_code (constNablaType P 0 X)) PUnit.unit ((V.code (constNablaType P 0 X)).sec PUnit.unit)
  have hg : Function.Injective g := by
    intro X Y h
    have hc : V.code (constNablaType P 0 X) = V.code (constNablaType P 0 Y) := by
      refine Tm.ext' ((V.tp_code _).trans (V.tp_code _).symm) fun γ => ?_
      cases γ
      exact (castCarrier_heq _ _ _).symm.trans ((heq_of_eq h).trans (castCarrier_heq _ _ _))
    have hT := V.code_injective hc
    exact congrArg Assembly.X (congrFun (congrArg Subtype.val hT) PUnit.unit)
  have : Small.{w} (Type w) := small_of_injective hg
  exact not_small_type.{w, w} this

end Realizability
