/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.Projections
import Accessibility.Universe

/-!
# The classifying proposition is natural

The proposition that classifies a type with at most one element is stable under substitution (`subTy_classify`). This follows
from the uniqueness of the classifying proposition.
-/

namespace Cwf

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

/-- A subsingleton stays a subsingleton along a substitution. -/
theorem isSubsingleton_subTy {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) {A : M.toCwF.Ty ℓ Γ}
    (h : M.toCwF.IsSubsingleton A) : M.toCwF.IsSubsingleton (M.toCwF.subTy σ A) := by
  intro Θ τ s t hs ht
  exact h (C.comp τ σ) s t (hs.trans (M.toCwF.subTy_comp _ _ _).symm)
    (ht.trans (M.toCwF.subTy_comp _ _ _).symm)

/-- **The classifying proposition is natural**, by `prop_ext` (no naturality field needed). -/
theorem subTy_classify {ℓ : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.toCwF.Ty ℓ Γ)
    (h : M.toCwF.IsSubsingleton A) (hI : M.omega.NoContent A) :
    M.toCwF.subTy σ (M.omega.classify A h hI) =
      M.omega.classify (M.toCwF.subTy σ A) (M.isSubsingleton_subTy σ h)
        (M.omega.noContent_subTy σ A hI) := by
  have hx : M.toCwF.tp (M.toCwF.subTm (M.toCwF.wk σ (M.omega.classify A h hI))
      (M.omega.classifyOut A h hI)) =
      M.toCwF.subTy (M.toCwF.p (M.toCwF.subTy σ (M.omega.classify A h hI)))
        (M.toCwF.subTy σ A) := by
    rw [M.toCwF.tp_subTm, M.omega.tp_classifyOut, ← M.toCwF.subTy_comp, M.toCwF.wk_p,
      M.toCwF.subTy_comp]
  have hy : M.toCwF.tp (M.omega.classifyOut (M.toCwF.subTy σ A) (M.isSubsingleton_subTy σ h)
      (M.omega.noContent_subTy σ A hI)) =
      M.toCwF.subTy (C.comp (M.toCwF.p (M.omega.classify (M.toCwF.subTy σ A)
        (M.isSubsingleton_subTy σ h) (M.omega.noContent_subTy σ A hI))) σ) A := by
    rw [M.omega.tp_classifyOut, M.toCwF.subTy_comp]
  refine M.omega.prop_ext _ _
    (M.toCwF.subTm (M.toCwF.pair _ _ hx) (M.omega.classifyIn _ (M.isSubsingleton_subTy σ h)
      (M.omega.noContent_subTy σ A hI)))
    (M.toCwF.subTm (M.toCwF.pair _ _ hy) (M.omega.classifyIn A h hI)) ?_ ?_
  · rw [M.toCwF.tp_subTm, M.omega.tp_classifyIn, ← M.toCwF.subTy_comp, M.toCwF.p_pair]
  · rw [M.toCwF.tp_subTm, M.omega.tp_classifyIn, ← M.toCwF.subTy_comp, M.toCwF.p_pair,
      M.toCwF.subTy_comp]

end Model

end Cwf
