/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Mathlib.Logic.Small.Basic
import Cwf.Glue

/-!
# Universes of the glued model

In `glueCwF B` the families of the types of every level take their values in one universe `Type w`.
Then the glued model has no universes as soon as `B` has a term of some type of level `1` over the
terminal object (`glue_univ_false`). For each `X : Type w` there is a type with the constant family `X`
(`constFamily`). A universe would code these types injectively by elements of one type in `Type w`, and
`Type w` is not small.

A universe of the relational model needs families whose values are bounded by the level of the type, as
in the hierarchy of relations of Atkey, Ghani and Johann (POPL 2014, §4).
-/

namespace Cwf

open Cwf

universe u v w

variable {D : Cat.{u, v}} (B : CwF.{u, v, w} D)

/-- The constant family `X` over a type `A₀` of `B` over the terminal context, at level `1`. -/
def constFamily (A₀ : B.Ty 1 B.one) (X : Type w) : (glueCwF B).Ty 1 (glueCwF B).one :=
  ⟨A₀, fun _ _ _ => X, fun h => absurd h (by omega)⟩

/-- **The glued model has no universe tower** when `B` has a global element at level `1`. -/
theorem glue_univ_false {A₀ : B.Ty 1 B.one} (t₀ : B.Tm 1 B.one) (h₀ : B.tp t₀ = A₀) :
    (glueCwF B).Univ → False := by
  intro V
  let O := (glueCwF B).one
  let γ₀ : GlobalPt B B.one := D.id B.one
  let U := V.U 1 O
  let g : Type w → Σ c : {c : B.Tm 2 B.one // B.tp c = U.base},
      U.rel γ₀ PUnit.unit ⟨B.subTm γ₀ c.1, by rw [B.tp_subTm, c.2]⟩ := fun X =>
    ⟨⟨(V.code (constFamily B A₀ X)).base,
      (V.code (constFamily B A₀ X)).tp_base.trans (congrArg GTy.base (V.tp_code _))⟩,
      cast (GTy.rel_eq (V.tp_code (constFamily B A₀ X)) γ₀ PUnit.unit rfl)
        ((V.code (constFamily B A₀ X)).rel γ₀ PUnit.unit)⟩
  have hpt : ∀ γ : GlobalPt B B.one, γ = γ₀ := fun γ =>
    (B.bang_unique γ).trans (B.bang_unique γ₀).symm
  have hg : Function.Injective g := by
    intro X Y h
    have h₁ := congrArg (fun z => z.1.1) h
    have h₂ := (Sigma.mk.inj h).2
    have hc : V.code (constFamily B A₀ X) = V.code (constFamily B A₀ Y) := by
      refine GTm.ext' ((V.tp_code _).trans (V.tp_code _).symm) h₁ fun γ r => ?_
      obtain rfl := hpt γ
      cases r
      exact (cast_heq _ _).symm.trans (h₂.trans (cast_heq _ _))
    have hT : constFamily B A₀ X = constFamily B A₀ Y := V.code_injective hc
    have ht₀ : B.tp t₀ = B.subTy γ₀ A₀ := by rw [h₀, B.subTy_id]
    exact GTy.rel_eq hT γ₀ PUnit.unit (a := ⟨t₀, ht₀⟩) (a' := ⟨t₀, ht₀⟩) rfl
  have : Small.{w} (Type w) := small_of_injective hg
  exact not_small_type.{w, w} this

end Cwf
