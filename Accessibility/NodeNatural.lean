/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.MinorPremise
import Accessibility.GenericContext
import Accessibility.Universe
import Accessibility.Weakening

/-!
# The node of an element is natural in the context
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) {Δ₀ : C.Obj} (σ : C.Hom Δ₀ Γ)

theorem nodeAt_base : C.comp (M.nodeAt (M.toCwF.subTy σ α)) (M.baseChange₁ α σ) = C.comp (M.toCwF.wk σ α) (M.nodeAt α) := by
  have hp : C.comp (C.comp (M.nodeAt (M.toCwF.subTy σ α)) (M.baseChange₁ α σ)) (M.toCwF.p (M.shapeTy α)) =
      C.comp (C.comp (M.toCwF.wk σ α) (M.nodeAt α)) (M.toCwF.p (M.shapeTy α)) := by
    rw [C.assoc, baseChange₁, C.assoc, M.toCwF.wk_p, ← C.assoc (M.toCwF.reext _), M.toCwF.reext_p,
      ← C.assoc, M.toCwF.sec_p, C.id_comp, C.assoc, M.toCwF.sec_p, C.comp_id]
  apply M.toCwF.hom_ext
  · exact hp
  · apply M.omega.prop_irrel
    rw [M.toCwF.tp_subTm, M.toCwF.tp_subTm, M.toCwF.tp_q,
      ← M.toCwF.subTy_comp _ (M.toCwF.p (M.shapeTy α)),
      ← M.toCwF.subTy_comp (C.comp (M.toCwF.wk σ α) _) (M.toCwF.p (M.shapeTy α)), hp]

end Model

end

end Cwf
