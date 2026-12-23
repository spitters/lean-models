/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.FamilyNatural
import Accessibility.GenericIntro

/-!
# The type of the argument of `Acc.intro` is natural in the context
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

theorem subTm_wk_p {ℓ k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.Ty ℓ Γ) (t : M.Tm k Γ) :
    M.subTm (M.wk σ A) (M.subTm (M.p A) t) = M.subTm (M.p (M.subTy σ A)) (M.subTm σ t) := by
  rw [← M.subTm_comp, M.wk_p, M.subTm_comp]

theorem subTm_reext_p {ℓ k : Nat} {Γ : C.Obj} {A B : M.Ty ℓ Γ} (e : A = B) (t : M.Tm k Γ) :
    M.subTm (M.reext e) (M.subTm (M.p B) t) = M.subTm (M.p A) t := by
  rw [← M.subTm_comp, M.reext_p]

end CwF

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C) (W : M.toCwF.InductiveF M.pi)

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

variable {Δ₀ : C.Obj} (σ : C.Hom Δ₀ Γ) {Δ : C.Obj}
  (τ' : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Δ₀ (M.toCwF.subTy σ α))
    (M.shapeTy (M.toCwF.subTy σ α))))

theorem argCarrier_base : M.argCarrier α (C.comp τ' (M.baseChange₁ α σ)) =
    M.argCarrier (M.toCwF.subTy σ α) τ' := by
  rw [argCarrier, argCarrier, M.carrierOverShape_sub α σ, M.toCwF.subTy_comp]

theorem argCarrier_base_wk :
    C.comp (M.toCwF.wk τ' (M.carrierOverShape (M.toCwF.subTy σ α))) (M.baseChange₃ α σ) =
      C.comp (M.toCwF.reext (M.argCarrier_base α σ τ').symm)
        (M.toCwF.wk (C.comp τ' (M.baseChange₁ α σ)) (M.carrierOverShape α)) := by
  apply M.toCwF.hom_ext
  · simp only [baseChange₃, C.assoc, CwF.wk_p_assoc, CwF.reext_p_assoc, M.toCwF.wk_p]
  · simp only [M.toCwF.subTm_comp, baseChange₃, M.toCwF.wk_q, M.toCwF.reext_q]

theorem argRelation_base : M.argRelation (M.toCwF.subTy σ α) (M.relationAlong α R σ) τ' =
    M.toCwF.subTy (M.toCwF.reext (M.argCarrier_base α σ τ').symm)
      (M.argRelation α R (C.comp τ' (M.baseChange₁ α σ))) := by
  rw [argRelation, argRelation, relationAlong, ← M.toCwF.subTy_comp (M.swapVars _) (M.baseChange₂ α σ),
    ← M.swapVars_sub, M.toCwF.subTy_comp, ← M.toCwF.subTy_comp _ (M.baseChange₃ α σ),
    M.argCarrier_base_wk, M.toCwF.subTy_comp]

variable [M.omega.Total]

omit [M.omega.Total] in
theorem predecessorHom_base :
    C.comp (M.predecessorHom (M.toCwF.subTy σ α) (M.relationAlong α R σ) τ') (M.toCwF.wk σ α) =
      C.comp (C.comp (M.toCwF.reext (M.argRelation_base α R σ τ'))
        (M.toCwF.wk (M.toCwF.reext (M.argCarrier_base α σ τ').symm)
          (M.argRelation α R (C.comp τ' (M.baseChange₁ α σ)))))
        (M.predecessorHom α R (C.comp τ' (M.baseChange₁ α σ))) := by
  apply M.toCwF.hom_ext
  · simp only [predecessorHom, predecessorBase, baseChange₁, C.assoc, M.toCwF.wk_p, CwF.wk_p_assoc, M.toCwF.p_pair,
      CwF.p_pair_assoc, CwF.reext_p_assoc]
  · simp only [predecessorHom, M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.q_pair, M.toCwF.reext_q,
      CwF.subTm_wk_p, CwF.subTm_reext_p]

end Model

end

end Cwf
