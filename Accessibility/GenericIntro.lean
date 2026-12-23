/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.ProofArgument
import Accessibility.GenericContext
import Accessibility.Weakening

/-!
# `Acc.intro` in the generic context

The proof of `Acc r x` over the context `(α, r, x, h)`.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

/-- The proof of `True` (`False → False`, the identity). -/
def trueTm (Γ : C.Obj) : M.toCwF.Tm 0 Γ :=
  M.pi.lam (M.empty.Empty Γ) (M.toCwF.q (M.empty.Empty Γ))

theorem tp_trueTm (Γ : C.Obj) : M.toCwF.tp (M.trueTm Γ) = M.trueTy Γ :=
  (M.pi.tp_lam _ _).trans (congrArg _ (M.toCwF.tp_q _))

section Nat

variable (W : M.toCwF.InductiveF M.pi)

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

variable {Δ : C.Obj} (τ : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)))

variable {Δ' : C.Obj} (σ : C.Hom Δ' Δ)

theorem argCarrier_comp : M.argCarrier α (C.comp σ τ) = M.toCwF.subTy σ (M.argCarrier α τ) :=
  M.toCwF.subTy_comp _ _ _

/-- The substitution `σ` extended by the first binder of the argument type. -/
abbrev argBaseChange : C.Hom (M.toCwF.ext Δ' (M.argCarrier α (C.comp σ τ)))
    (M.toCwF.ext Δ (M.argCarrier α τ)) :=
  C.comp (M.toCwF.reext (M.argCarrier_comp α τ σ)) (M.toCwF.wk σ (M.argCarrier α τ))

theorem argBaseChange_wk : C.comp (M.argBaseChange α τ σ) (M.toCwF.wk τ (M.carrierOverShape α)) =
    M.toCwF.wk (C.comp σ τ) (M.carrierOverShape α) := by
  rw [CwF.wk_comp, argBaseChange, C.assoc]

theorem argRelation_comp : M.argRelation α R (C.comp σ τ) =
    M.toCwF.subTy (M.argBaseChange α τ σ) (M.argRelation α R τ) := by
  rw [argRelation, argRelation, ← M.toCwF.subTy_comp (M.argBaseChange α τ σ), M.argBaseChange_wk]

variable [M.omega.Total]

omit [M.omega.Total] in
theorem predecessorHom_comp :
    C.comp (C.comp (M.toCwF.reext (M.argRelation_comp α R τ σ))
      (M.toCwF.wk (M.argBaseChange α τ σ) (M.argRelation α R τ))) (M.predecessorHom α R τ) =
      M.predecessorHom α R (C.comp σ τ) := by
  apply M.toCwF.hom_ext
  · rw [predecessorHom, predecessorHom, C.assoc, M.toCwF.p_pair, M.toCwF.p_pair]
    simp only [predecessorBase, ← C.assoc]
    rw [C.assoc (M.toCwF.reext _), M.toCwF.wk_p, ← C.assoc, M.toCwF.reext_p]
    simp only [argBaseChange, C.assoc]
    rw [← C.assoc (M.toCwF.wk σ _), M.toCwF.wk_p, C.assoc (M.toCwF.p (M.toCwF.subTy σ _)) σ,
      ← C.assoc (M.toCwF.reext _) (M.toCwF.p _), M.toCwF.reext_p]
  · rw [predecessorHom, predecessorHom, M.toCwF.subTm_comp, M.toCwF.q_pair, M.toCwF.q_pair,
      ← M.toCwF.subTm_comp, C.assoc, M.toCwF.wk_p, ← C.assoc,
      M.toCwF.reext_p, M.toCwF.subTm_comp, argBaseChange, M.toCwF.subTm_comp, M.toCwF.wk_q,
      M.toCwF.reext_q]

/-- **Lean's argument type is natural in the node**: `(proofArgTy τ)[σ] = proofArgTy (σ ; τ)`. -/
theorem proofArgTy_sub :
    M.toCwF.subTy σ (M.proofArgTy W α R τ) = M.proofArgTy W α R (C.comp σ τ) := by
  rw [proofArgTy, proofArgTy, M.pi.subTy_Pi, ← M.toCwF.pi_reext M.pi (M.argCarrier_comp α τ σ),
    ← M.toCwF.subTy_comp (M.toCwF.reext _), M.pi.subTy_Pi,
    ← M.toCwF.pi_reext M.pi (M.argRelation_comp α R τ σ)]
  refine congrArg (M.pi.Pi _) (congrArg (M.pi.Pi _) ?_)
  rw [← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp, M.predecessorHom_comp]

end Nat

section Closed

variable (W : M.toCwF.InductiveF M.pi) (ℓ : Nat)

variable [M.omega.Total]

/-- The context `(α, r, x)`. -/
abbrev pointCtx : C.Obj := M.toCwF.ext (M.relationCtx ℓ) (M.carrier ℓ)

/-- The node `(x, trivial)` over `(α, r, x)`. -/
abbrev pointNode : C.Hom (M.pointCtx ℓ) (M.toCwF.ext (M.pointCtx ℓ) (M.shapeTy (M.carrier ℓ))) :=
  M.toCwF.sec (M.trueTm _) (M.tp_trueTm _)

/-- The type of `h`: `Π (y : α), r y x → Acc r y` over `(α, r, x)`. -/
abbrev genericArgTy := M.proofArgTy W (M.carrier ℓ) (M.relation ℓ) (M.pointNode ℓ)

theorem tp_q_genericArgTy : M.toCwF.tp (M.toCwF.q (M.genericArgTy W ℓ)) =
    M.proofArgTy W (M.carrier ℓ) (M.relation ℓ)
      (C.comp (M.toCwF.p (M.genericArgTy W ℓ)) (M.pointNode ℓ)) :=
  (M.toCwF.tp_q _).trans (M.proofArgTy_sub W _ _ _ _)

/-- The body: the proof of `Acc r x` over `(α, r, x, h)`. -/
def genericIntro : M.toCwF.Tm 0 (M.toCwF.ext (M.pointCtx ℓ) (M.genericArgTy W ℓ)) :=
  M.toCwF.subTm (M.introOfProofs W (M.carrier ℓ) (M.relation ℓ)
    (C.comp (M.toCwF.p (M.genericArgTy W ℓ)) (M.pointNode ℓ)) (M.toCwF.q _) (M.tp_q_genericArgTy W ℓ))
    (M.toCwF.q (M.accProp W (M.carrier ℓ) (M.relation ℓ)))

/-- The body has the type `Acc r x` over `(α, r, x, h)`. -/
theorem tp_genericIntro : M.toCwF.tp (M.genericIntro W ℓ) =
    M.toCwF.subTy (M.toCwF.p (M.genericArgTy W ℓ)) (M.accProp W (M.carrier ℓ) (M.relation ℓ)) := by
  rw [genericIntro, M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp,
    M.introOfProofs_p, C.assoc, M.toCwF.sec_p, C.comp_id]

end Closed

end Model

end

end Cwf
