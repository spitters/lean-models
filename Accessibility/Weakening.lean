/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Model
import Cwf.Basic
import Cwf.Quot
import Cwf.Bool
import Cwf.TyIso
import Cwf.Formers
import Cwf.Formers2
import Cwf.InductiveFamily
import Accessibility.Relation

/-!
# Weakening along identities and composites

`wk_id_eq` and `wk_comp` compute the weakening of an identity and of a composite; `heq_subTy_reext` and `heq_subTm_reext`
compare a type and a term with their images under the comparison `reext` of two equal extensions.
-/

namespace Cwf

open Cat

universe u₁ v₁ w₁

namespace CwF

variable {C : Cat.{u₁, v₁}} {M : CwF.{u₁, v₁, w₁} C}

/-- Weakening along the identity is the morphism between the extensions by `subTy id X` and
`X`. -/
theorem wk_id_eq {ℓ : Nat} {Γ : C.Obj} (X : M.Ty ℓ Γ) :
    M.wk (C.id Γ) X = M.reext (M.subTy_id X) := by
  apply M.hom_ext
  · rw [M.wk_p, C.comp_id, M.reext_p]
  · rw [M.wk_q, M.reext_q]

/-- Weakening along a composite. -/
theorem wk_comp {ℓ : Nat} {Δ' Δ Γ : C.Obj} (ρ : C.Hom Δ' Δ) (τ : C.Hom Δ Γ) (X : M.Ty ℓ Γ) :
    M.wk (C.comp ρ τ) X = C.comp (M.reext (M.subTy_comp ρ τ X))
      (C.comp (M.wk ρ (M.subTy τ X)) (M.wk τ X)) := by
  apply M.hom_ext
  · rw [M.wk_p, C.assoc, C.assoc, M.wk_p, ← C.assoc (M.wk ρ _), M.wk_p, ← C.assoc (M.reext _),
      ← C.assoc (M.reext _) (M.p _), M.reext_p, C.assoc]
  · rw [M.wk_q, M.subTm_comp, M.subTm_comp, M.wk_q, M.wk_q, M.reext_q]

/-- A type carried along `reext` is heterogeneously equal to itself. -/
theorem heq_subTy_reext {ℓ k : Nat} {Γ : C.Obj} {X Y : M.Ty ℓ Γ} (e : X = Y)
    (B : M.Ty k (M.ext Γ Y)) : HEq (M.subTy (M.reext e) B) B := by
  subst e
  rw [M.reext_rfl, M.subTy_id]

/-- A term carried along `reext` is heterogeneously equal to itself. -/
theorem heq_subTm_reext {ℓ k : Nat} {Γ : C.Obj} {X Y : M.Ty ℓ Γ} (e : X = Y)
    (t : M.Tm k (M.ext Γ Y)) : HEq (M.subTm (M.reext e) t) t := by
  subst e
  rw [M.reext_rfl, M.subTm_id]

end CwF

end Cwf
