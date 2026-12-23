/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.ArgumentNatural

/-!
# The recursor of `Acc` from Lean's minor premise

The minor premise of `Acc.rec` has the type `∀ x (h : ∀ y, R y x → Acc R y), (∀ y hy, motive y (h y hy)) → motive x (intro x h)`
(`minorPremiseTy`). It gives the case of the recursor of the family, with `h` and the recursive calls read off the children and
the induction hypotheses. `recOfMinor` is the resulting recursor.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C) (W : M.toCwF.InductiveF M.pi)

variable [M.omega.Total]

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

variable {Δ : C.Obj} (τ : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)))

omit [M.omega.Total] in
/-- The type of the uncurried children at `τ`, as a `Π` over `Σ y, r y x`. -/
theorem tp_children_sig {k : M.toCwF.Tm (Level.imax (max 1 (max ℓ 0)) (max 1 (max 0 (max 1 (max ℓ 0)))))
      Δ}
    (hk : M.toCwF.tp k = M.toCwF.subTy τ
      (M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
        (M.accFamily W α R))) :
    M.toCwF.tp k = M.pi.Pi (M.sig.Sig (M.argCarrier α τ) (M.argRelation α R τ)) (M.argFamily W α R τ) :=
  hk.trans ((M.pi.subTy_Pi _ _ _).trans (M.toCwF.pi_reext M.pi (M.predecessorTy_sub α R τ) _).symm)

/-- **The children, curried.** -/
abbrev curriedChildren
    (k : M.toCwF.Tm (Level.imax (max 1 (max ℓ 0)) (max 1 (max 0 (max 1 (max ℓ 0))))) Δ)
    (hk : M.toCwF.tp k = M.toCwF.subTy τ
      (M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
        (M.accFamily W α R))) :=
  M.toCwF.sigCurry M.sig M.pi (M.argCarrier α τ) (M.argRelation α R τ) (M.argFamily W α R τ) k
    (M.tp_children_sig W α R τ hk)

/-- The child at `(y, hy)`, in the family at `y`. -/
abbrev childAt
    (k : M.toCwF.Tm (Level.imax (max 1 (max ℓ 0)) (max 1 (max 0 (max 1 (max ℓ 0))))) Δ)
    (hk : M.toCwF.tp k = M.toCwF.subTy τ
      (M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
        (M.accFamily W α R))) :=
  M.pi.unlam _ _ (M.pi.unlam _ _ (M.curriedChildren W α R τ k hk)
    (M.toCwF.tp_sigCurry _ _ _ _ _ _ _)) (M.pi.tp_unlam _ _ _ _)

omit [M.omega.Total] in
theorem tp_childAt
    (k : M.toCwF.Tm (Level.imax (max 1 (max ℓ 0)) (max 1 (max 0 (max 1 (max ℓ 0))))) Δ)
    (hk : M.toCwF.tp k = M.toCwF.subTy τ
      (M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
        (M.accFamily W α R))) :
    M.toCwF.tp (M.childAt W α R τ k hk) = M.toCwF.subTy (M.predecessorHom α R τ) (M.accFamily W α R) := by
  rw [M.pi.tp_unlam, M.curryCod_argFamily]

/-- **Lean's proof-valued argument read off the children**: `λ y hy, classifyIn (k ⟨y, hy⟩)`. -/
def proofsOfChildren
    (k : M.toCwF.Tm (Level.imax (max 1 (max ℓ 0)) (max 1 (max 0 (max 1 (max ℓ 0))))) Δ)
    (hk : M.toCwF.tp k = M.toCwF.subTy τ
      (M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
        (M.accFamily W α R))) : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ :=
  M.pi.lam _ (M.pi.lam _ (M.toCwF.subTm
    (M.toCwF.pair (M.predecessorHom α R τ) (M.childAt W α R τ k hk) (M.tp_childAt W α R τ k hk))
    (M.omega.classifyIn (M.accFamily W α R) (M.isSubsingleton_accFamily W α R) (M.omega.noContent_of_total _))))

theorem tp_proofsOfChildren
    (k : M.toCwF.Tm (Level.imax (max 1 (max ℓ 0)) (max 1 (max 0 (max 1 (max ℓ 0))))) Δ)
    (hk : M.toCwF.tp k = M.toCwF.subTy τ
      (M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
        (M.accFamily W α R))) :
    M.toCwF.tp (M.proofsOfChildren W α R τ k hk) = M.proofArgTy W α R τ := by
  rw [proofsOfChildren, M.pi.tp_lam, M.pi.tp_lam, M.toCwF.tp_subTm, M.omega.tp_classifyIn,
    ← M.toCwF.subTy_comp, M.toCwF.p_pair]

section IH

variable {k : Nat} (Q : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)))

/-- **The type of Lean's recursive calls** at a node `τ` and an argument `h`:
`Π (y : α) (hy : r y x), motive y (h y hy)`. -/
abbrev recCallsTy (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) : M.toCwF.Ty (Level.imax ℓ (Level.imax 0 k)) Δ :=
  M.pi.Pi (M.argCarrier α τ) (M.pi.Pi (M.argRelation α R τ)
    (M.toCwF.subTy (M.proofArgHom W α R τ h hh) Q))

theorem recCallsTy_congr {τ₁ τ₂ : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α))}
    (eτ : τ₁ = τ₂) {h₁ h₂ : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ} (eh : h₁ = h₂)
    (hh₁ : M.toCwF.tp h₁ = M.proofArgTy W α R τ₁) (hh₂ : M.toCwF.tp h₂ = M.proofArgTy W α R τ₂) :
    M.recCallsTy W α R τ₁ Q h₁ hh₁ = M.recCallsTy W α R τ₂ Q h₂ hh₂ := by
  subst eτ eh
  rfl

variable {Δ' : C.Obj} (σ : C.Hom Δ' Δ)

theorem proofArgHom_comp (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ)
    (hh' : M.toCwF.tp (M.toCwF.subTm σ h) = M.proofArgTy W α R (C.comp σ τ)) :
    C.comp (C.comp (M.toCwF.reext (M.argRelation_comp α R τ σ))
      (M.toCwF.wk (M.argBaseChange α τ σ) (M.argRelation α R τ))) (M.proofArgHom W α R τ h hh) =
      M.proofArgHom W α R (C.comp σ τ) (M.toCwF.subTm σ h) hh' := by
  apply M.toCwF.hom_ext
  · rw [C.assoc, proofArgHom, M.toCwF.p_pair, M.predecessorHom_comp, proofArgHom, M.toCwF.p_pair]
  · apply M.omega.prop_irrel
    rw [M.toCwF.tp_subTm, M.toCwF.tp_subTm, M.toCwF.tp_q,
      ← M.toCwF.subTy_comp (C.comp _ _) (M.toCwF.p _), ← M.toCwF.subTy_comp _ (M.toCwF.p _),
      C.assoc, proofArgHom, M.toCwF.p_pair, M.predecessorHom_comp, proofArgHom, M.toCwF.p_pair]

/-- **The type of the recursive calls is natural in the node.** -/
theorem recCallsTy_sub (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ)
    (hh' : M.toCwF.tp (M.toCwF.subTm σ h) = M.proofArgTy W α R (C.comp σ τ)) :
    M.toCwF.subTy σ (M.recCallsTy W α R τ Q h hh) =
      M.recCallsTy W α R (C.comp σ τ) Q (M.toCwF.subTm σ h) hh' := by
  rw [recCallsTy, recCallsTy, M.pi.subTy_Pi, ← M.toCwF.pi_reext M.pi (M.argCarrier_comp α τ σ),
    ← M.toCwF.subTy_comp (M.toCwF.reext _), M.pi.subTy_Pi,
    ← M.toCwF.pi_reext M.pi (M.argRelation_comp α R τ σ)]
  refine congrArg (M.pi.Pi _) (congrArg (M.pi.Pi _) ?_)
  rw [← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp, ← M.proofArgHom_comp W α R τ σ h hh hh']

end IH

section Case

variable {k : Nat} (Pm : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)))

/-- The type of the children in the argument context of the family's recursor. -/
abbrev accChildrenTy := M.toCwF.childrenTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
  (M.tp_predecessorIndex α R) (M.accFamily W α R)

/-- The induction hypotheses of the family's recursor. -/
abbrev familyHyps := M.toCwF.inductionHyps M.pi W α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
  (M.tp_predecessorIndex α R) (M.toCwF.subTy (M.familyToProp W α R) Pm)

/-- The context of the case of the family's recursor. -/
abbrev caseCtx : C.Obj := M.toCwF.ext (M.toCwF.argCtx M.pi α (M.shapeTy α) (M.predecessorTy α R)
  (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R)) (M.familyHyps W α R Pm)

/-- The node of the case. -/
abbrev caseNode : C.Hom (M.caseCtx W α R Pm) (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) :=
  C.comp (M.toCwF.p (M.familyHyps W α R Pm)) (M.toCwF.p (M.accChildrenTy W α R))

/-- The children of the case. -/
abbrev caseChildren := M.toCwF.subTm (M.toCwF.p (M.familyHyps W α R Pm)) (M.toCwF.q (M.accChildrenTy W α R))

theorem tp_caseChildren : M.toCwF.tp (M.caseChildren W α R Pm) =
    M.toCwF.subTy (M.caseNode W α R Pm) (M.accChildrenTy W α R) := by
  rw [M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp]

/-- Lean's `h` at the node of the case. -/
abbrev caseArg := M.proofsOfChildren W α R (M.caseNode W α R Pm) (M.caseChildren W α R Pm)
  (M.tp_caseChildren W α R Pm)

theorem predecessorTy_IH : M.sig.Sig (M.argCarrier α (M.caseNode W α R Pm)) (M.argRelation α R (M.caseNode W α R Pm)) =
    M.toCwF.subTy (M.toCwF.p (M.familyHyps W α R Pm)) (M.toCwF.positionTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R)) :=
  (M.predecessorTy_sub α R _).trans (M.toCwF.subTy_comp _ _ _)

/-- The family of the induction hypotheses over the positions `Σ y, r y x`. -/
abbrev caseHypsFamily := M.toCwF.subTy (M.toCwF.reext (M.predecessorTy_IH W α R Pm))
  (M.toCwF.subTy (M.toCwF.wk (M.toCwF.p (M.familyHyps W α R Pm)) (M.toCwF.positionTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R)))
    (M.toCwF.subTy (M.toCwF.childHom M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
      (M.tp_predecessorIndex α R) (M.accFamily W α R)) (M.toCwF.subTy (M.familyToProp W α R) Pm)))

theorem tp_q_familyHyps : M.toCwF.tp (M.toCwF.q (M.familyHyps W α R Pm)) =
    M.pi.Pi (M.sig.Sig (M.argCarrier α (M.caseNode W α R Pm)) (M.argRelation α R (M.caseNode W α R Pm)))
      (M.caseHypsFamily W α R Pm) :=
  (M.toCwF.tp_q _).trans ((M.pi.subTy_Pi _ _ _).trans
    (M.toCwF.pi_reext M.pi (M.predecessorTy_IH W α R Pm) _).symm)

/-- **Lean's recursive calls read off the induction hypotheses**, curried. -/
abbrev caseRecCalls := M.toCwF.sigCurry M.sig M.pi (M.argCarrier α (M.caseNode W α R Pm))
  (M.argRelation α R (M.caseNode W α R Pm)) (M.caseHypsFamily W α R Pm) (M.toCwF.q (M.familyHyps W α R Pm))
  (M.tp_q_familyHyps W α R Pm)

theorem recCallsHom :
    C.comp (M.toCwF.sigPack M.sig (M.argCarrier α (M.caseNode W α R Pm))
      (M.argRelation α R (M.caseNode W α R Pm))) (C.comp (M.toCwF.reext (M.predecessorTy_IH W α R Pm))
      (C.comp (M.toCwF.wk (M.toCwF.p (M.familyHyps W α R Pm)) (M.toCwF.positionTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R)))
        (C.comp (M.toCwF.childHom M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
          (M.tp_predecessorIndex α R) (M.accFamily W α R)) (M.familyToProp W α R)))) =
      M.proofArgHom W α R (M.caseNode W α R Pm) (M.caseArg W α R Pm)
        (M.tp_proofsOfChildren W α R _ _ _) := by
  have hp : C.comp (C.comp (M.toCwF.sigPack M.sig (M.argCarrier α (M.caseNode W α R Pm))
      (M.argRelation α R (M.caseNode W α R Pm))) (C.comp (M.toCwF.reext (M.predecessorTy_IH W α R Pm))
      (C.comp (M.toCwF.wk (M.toCwF.p (M.familyHyps W α R Pm)) (M.toCwF.positionTy M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R)))
        (C.comp (M.toCwF.childHom M.pi α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R)
          (M.tp_predecessorIndex α R) (M.accFamily W α R)) (M.familyToProp W α R))))) (M.toCwF.p (M.accProp W α R)) =
      C.comp (M.proofArgHom W α R (M.caseNode W α R Pm) (M.caseArg W α R Pm)
        (M.tp_proofsOfChildren W α R _ _ _)) (M.toCwF.p (M.accProp W α R)) := by
    rw [proofArgHom, M.toCwF.p_pair, ← M.packedChildIndex_eq]
    simp only [packedChildIndex, CwF.wk_comp, C.assoc, CwF.childHom, M.toCwF.p_pair]
    rw [← C.assoc (M.toCwF.reext _) (M.toCwF.reext _), CwF.reext_comp]
  apply M.toCwF.hom_ext
  · exact hp
  · apply M.omega.prop_irrel
    rw [M.toCwF.tp_subTm, M.toCwF.tp_subTm, M.toCwF.tp_q,
      ← M.toCwF.subTy_comp _ (M.toCwF.p (M.accProp W α R)),
      ← M.toCwF.subTy_comp (M.proofArgHom W α R _ _ _) (M.toCwF.p (M.accProp W α R)), hp]

theorem tp_caseRecCalls : M.toCwF.tp (M.caseRecCalls W α R Pm) =
    M.recCallsTy W α R (M.caseNode W α R Pm) Pm (M.caseArg W α R Pm) (M.tp_proofsOfChildren W α R _ _ _) := by
  rw [M.toCwF.tp_sigCurry, CwF.curryCod, caseHypsFamily, recCallsTy, ← M.recCallsHom]
  simp only [M.toCwF.subTy_comp]

/-- The node `(x, trivial)` over `Γ.α`. -/
abbrev nodeAt : C.Hom (M.toCwF.ext Γ α) (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) :=
  M.toCwF.sec (M.trueTm _) (M.tp_trueTm _)

/-- The type of `h` over `Γ.α`: `Π (y : α), r y x → Acc r y`. -/
abbrev argTy := M.proofArgTy W α R (M.nodeAt α)

/-- The node over `Γ.α.h`. -/
abbrev nodeAtArg := C.comp (M.toCwF.p (M.argTy W α R)) (M.nodeAt α)

theorem tp_q_argTy : M.toCwF.tp (M.toCwF.q (M.argTy W α R)) =
    M.proofArgTy W α R (M.nodeAtArg W α R) :=
  (M.toCwF.tp_q _).trans (M.proofArgTy_sub W α R _ _)

/-- The type of Lean's recursive calls over `Γ.α.h`. -/
abbrev recCallsAtArg := M.recCallsTy W α R (M.nodeAtArg W α R) Pm (M.toCwF.q _) (M.tp_q_argTy W α R)

/-- The type of the result of the minor premise: `motive x (Acc.intro x h)`. -/
abbrev minorResultTy := M.toCwF.subTy (C.comp (M.toCwF.p (M.recCallsAtArg W α R Pm))
  (M.introOfProofs W α R (M.nodeAtArg W α R) (M.toCwF.q _) (M.tp_q_argTy W α R))) Pm

/-- **Lean's type of the minor premise of `Acc.rec`**: `Π (x : α)
(h : Π (y : α), r y x → Acc r y) (ih : Π (y : α) (hy : r y x), motive y (h y hy)),
motive x (Acc.intro x h)`. -/
abbrev minorPremiseTy := M.pi.Pi α (M.pi.Pi (M.argTy W α R)
  (M.pi.Pi (M.recCallsAtArg W α R Pm) (M.minorResultTy W α R Pm)))

/-- The index `x` of the node of the case. -/
abbrev caseIndex : C.Hom (M.caseCtx W α R Pm) (M.toCwF.ext Γ α) :=
  C.comp (M.caseNode W α R Pm) (M.toCwF.p (M.shapeTy α))

theorem caseNode_τx : C.comp (M.caseIndex W α R Pm) (M.nodeAt α) = M.caseNode W α R Pm := by
  have hp : C.comp (C.comp (M.caseIndex W α R Pm) (M.nodeAt α)) (M.toCwF.p (M.shapeTy α)) =
      C.comp (M.caseNode W α R Pm) (M.toCwF.p (M.shapeTy α)) := by
    rw [C.assoc, M.toCwF.sec_p, C.comp_id]
  apply M.toCwF.hom_ext
  · exact hp
  · apply M.omega.prop_irrel
    rw [M.toCwF.tp_subTm, M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp,
      ← M.toCwF.subTy_comp (M.caseNode W α R Pm), hp]

theorem tp_caseArg : M.toCwF.tp (M.caseArg W α R Pm) =
    M.toCwF.subTy (M.caseIndex W α R Pm) (M.argTy W α R) := by
  rw [M.tp_proofsOfChildren, argTy, M.proofArgTy_sub, M.caseNode_τx]

/-- The point `(x, h)` of the case. -/
abbrev casePoint : C.Hom (M.caseCtx W α R Pm) (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTy W α R)) :=
  M.toCwF.pair (M.caseIndex W α R Pm) (M.caseArg W α R Pm) (M.tp_caseArg W α R Pm)

theorem casePoint_τh : C.comp (M.casePoint W α R Pm) (M.nodeAtArg W α R) = M.caseNode W α R Pm := by
  rw [nodeAtArg, ← C.assoc, M.toCwF.p_pair, M.caseNode_τx]

theorem tp_caseRecCallsAtPoint : M.toCwF.tp (M.caseRecCalls W α R Pm) =
    M.toCwF.subTy (M.casePoint W α R Pm) (M.recCallsAtArg W α R Pm) := by
  have hh' : M.toCwF.tp (M.toCwF.subTm (M.casePoint W α R Pm) (M.toCwF.q (M.argTy W α R))) =
      M.proofArgTy W α R (C.comp (M.casePoint W α R Pm) (M.nodeAtArg W α R)) := by
    rw [M.toCwF.q_pair, M.casePoint_τh, M.tp_proofsOfChildren]
  rw [M.tp_caseRecCalls, recCallsAtArg, M.recCallsTy_sub W α R _ Pm _ _ _ hh']
  exact M.recCallsTy_congr W α R Pm (M.casePoint_τh W α R Pm).symm (M.toCwF.q_pair _ _ _).symm _ _

/-- The point `(x, h, ih)` of the case. -/
abbrev caseMinorArgs : C.Hom (M.caseCtx W α R Pm)
    (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Γ α) (M.argTy W α R)) (M.recCallsAtArg W α R Pm)) :=
  M.toCwF.pair (M.casePoint W α R Pm) (M.caseRecCalls W α R Pm) (M.tp_caseRecCallsAtPoint W α R Pm)

variable (F : M.toCwF.Tm (Level.imax ℓ (Level.imax (Level.imax ℓ (Level.imax 0 0))
    (Level.imax (Level.imax ℓ (Level.imax 0 k)) k))) Γ)
  (hF : M.toCwF.tp F = M.minorPremiseTy W α R Pm)

/-- The minor premise under its three binders. -/
abbrev minorBody := M.pi.unlam _ _ (M.pi.unlam _ _ (M.pi.unlam _ _ F hF) (M.pi.tp_unlam _ _ _ _))
  (M.pi.tp_unlam _ _ _ _)

/-- **The case of the family's recursor from Lean's minor premise**: `F x h ih` at the node,
with `h` and `ih` read off the children and the induction hypotheses. -/
abbrev caseOfMinor := M.toCwF.subTm (M.caseMinorArgs W α R Pm) (M.minorBody W α R Pm F hF)

theorem caseMinorArgs_intro : C.comp (C.comp (M.caseMinorArgs W α R Pm) (M.toCwF.p (M.recCallsAtArg W α R Pm)))
    (M.introOfProofs W α R (M.nodeAtArg W α R) (M.toCwF.q _) (M.tp_q_argTy W α R)) =
    C.comp (C.comp (M.toCwF.p (M.familyHyps W α R Pm))
      (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)))
      (M.familyToProp W α R) := by
  have hp : C.comp (C.comp (C.comp (M.caseMinorArgs W α R Pm) (M.toCwF.p (M.recCallsAtArg W α R Pm)))
      (M.introOfProofs W α R (M.nodeAtArg W α R) (M.toCwF.q _) (M.tp_q_argTy W α R)))
      (M.toCwF.p (M.accProp W α R)) =
      C.comp (C.comp (C.comp (M.toCwF.p (M.familyHyps W α R Pm))
        (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)))
        (M.familyToProp W α R)) (M.toCwF.p (M.accProp W α R)) := by
    have hin : C.comp (M.familyToProp W α R) (M.toCwF.p (M.accProp W α R)) = M.toCwF.p (M.accFamily W α R) :=
      M.toCwF.p_pair _ _ _
    have h1 : C.comp (C.comp (C.comp (M.caseMinorArgs W α R Pm) (M.toCwF.p (M.recCallsAtArg W α R Pm)))
        (M.introOfProofs W α R (M.nodeAtArg W α R) (M.toCwF.q _) (M.tp_q_argTy W α R)))
        (M.toCwF.p (M.accProp W α R)) =
        C.comp (M.caseNode W α R Pm) (M.toCwF.p (M.shapeTy α)) := by
      rw [C.assoc, M.introOfProofs_p, caseMinorArgs, M.toCwF.p_pair, ← C.assoc, M.casePoint_τh]
    have h2 : C.comp (C.comp (C.comp (M.toCwF.p (M.familyHyps W α R Pm))
        (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)))
        (M.familyToProp W α R)) (M.toCwF.p (M.accProp W α R)) =
        C.comp (M.caseNode W α R Pm) (M.toCwF.p (M.shapeTy α)) := by
      rw [C.assoc, hin, C.assoc, W.supHom_p, ← C.assoc]
    exact h1.trans h2.symm
  apply M.toCwF.hom_ext
  · exact hp
  · apply M.omega.prop_irrel
    rw [M.toCwF.tp_subTm, M.toCwF.tp_subTm, M.toCwF.tp_q,
      ← M.toCwF.subTy_comp _ (M.toCwF.p (M.accProp W α R)),
      ← M.toCwF.subTy_comp (C.comp (C.comp (M.toCwF.p _) _) _) (M.toCwF.p (M.accProp W α R)), hp]

theorem tp_caseOfMinor : M.toCwF.tp (M.caseOfMinor W α R Pm F hF) =
    M.toCwF.subTy (C.comp (M.toCwF.p _)
      (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)))
      (M.toCwF.subTy (M.familyToProp W α R) Pm) := by
  rw [M.toCwF.tp_subTm, M.pi.tp_unlam, minorResultTy, ← M.toCwF.subTy_comp, ← C.assoc, M.caseMinorArgs_intro,
    M.toCwF.subTy_comp]

/-- **Lean's `Acc.rec F`** over `Γ`: the family's recursor at the case from the minor premise. -/
abbrev recOfMinor := M.accPropRec W α R Pm (M.caseOfMinor W α R Pm F hF) (M.tp_caseOfMinor W α R Pm F hF)

theorem tp_recOfMinor : M.toCwF.tp (M.recOfMinor W α R Pm F hF) = Pm := M.tp_accPropRec W α R Pm _ _

end Case

end Model

end

end Cwf
