/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.CurriedArgument

/-!
# The argument of `Acc.intro` with values in proofs

The argument of Lean's `Acc.intro x h` is a function `h : ∀ y, R y x → Acc R y` into the proposition `accProp`. The
isomorphism of the proposition with the family gives the children of the node, and `introOfProofs` is the proof of `Acc R x`.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C) (W : M.toCwF.InductiveF M.pi)

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

variable {Δ : C.Obj} (τ : C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)))

variable [M.omega.Total]

/-- The projection of the children context to the index of the node's context `Γ`. -/
abbrev predecessorBase : C.Hom (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ)) Γ :=
  C.comp (M.toCwF.p (M.argRelation α R τ)) (C.comp (M.toCwF.p (M.argCarrier α τ))
    (C.comp τ (C.comp (M.toCwF.p (M.shapeTy α)) (M.toCwF.p α))))

omit [M.omega.Total] in
theorem tp_predecessorVar : M.toCwF.tp (M.toCwF.subTm (M.toCwF.p (M.argRelation α R τ))
      (M.toCwF.q (M.argCarrier α τ))) = M.toCwF.subTy (M.predecessorBase α R τ) α := by
  rw [M.toCwF.tp_subTm, M.toCwF.tp_q]
  simp only [← M.toCwF.subTy_comp]

/-- **The index `y` of the child at `(y, hy)`.** -/
def predecessorHom : C.Hom (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ))
    (M.toCwF.ext Γ α) :=
  M.toCwF.pair (M.predecessorBase α R τ)
    (M.toCwF.subTm (M.toCwF.p (M.argRelation α R τ)) (M.toCwF.q (M.argCarrier α τ))) (M.tp_predecessorVar α R τ)

/-- The child index computed through the packing and `src`. -/
abbrev packedChildIndex : C.Hom (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ))
    (M.toCwF.ext Γ α) :=
  C.comp (M.toCwF.sigPack M.sig (M.argCarrier α τ) (M.argRelation α R τ))
    (C.comp (M.toCwF.reext (M.predecessorTy_sub α R τ))
      (C.comp (M.toCwF.wk τ (M.predecessorTy α R))
        (M.toCwF.childIndexHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R))))

omit [M.omega.Total] in
theorem packedChildIndex_eq : M.packedChildIndex α R τ = M.predecessorHom α R τ := by
  apply M.toCwF.hom_ext
  · rw [predecessorHom, M.toCwF.p_pair]
    simp only [C.assoc, M.toCwF.p_pair, CwF.wk_p_assoc, CwF.reext_p_assoc]
    rw [← C.assoc, M.toCwF.sigPack_p, CwF.baseProj, C.assoc]
  · rw [predecessorHom, M.toCwF.q_pair]
    let κ := C.comp (M.toCwF.sigPack M.sig (M.argCarrier α τ) (M.argRelation α R τ))
      (C.comp (M.toCwF.reext (M.predecessorTy_sub α R τ)) (M.toCwF.wk τ (M.predecessorTy α R)))
    have hk : C.comp κ (M.toCwF.p (M.predecessorTy α R)) =
        C.comp (M.toCwF.baseProj (M.argCarrier α τ) (M.argRelation α R τ)) τ := by
      simp only [κ, C.assoc]
      rw [← C.assoc, M.toCwF.wk_p, ← C.assoc, C.assoc (M.toCwF.sigPack _ _ _), M.toCwF.reext_p,
        M.toCwF.sigPack_p, CwF.baseProj, C.assoc]
    have hq : M.toCwF.subTm κ (M.toCwF.q (M.predecessorTy α R)) =
        M.toCwF.sigPackTm M.sig (M.argCarrier α τ) (M.argRelation α R τ) := by
      simp only [κ, M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.reext_q, M.toCwF.subTm_sigPack_q]
    have e0 : M.packedChildIndex α R τ = C.comp κ
        (M.toCwF.childIndexHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)) := by
      simp only [κ, C.assoc]
    have e1 := CwF.subTm_fstAt (S := M.sig) (A₀ := M.carrierOverShape α) (B₀ := M.toCwF.subTy (M.swapVars α) R)
      κ (M.toCwF.p (M.predecessorTy α R)) (M.toCwF.q (M.predecessorTy α R)) (M.toCwF.tp_q _)
      (by rw [M.toCwF.tp_subTm, M.toCwF.tp_q]; simp only [κ, ← M.toCwF.subTy_comp, C.assoc])
    have e2 := CwF.fstAt_congr (S := M.sig) (A₀ := M.carrierOverShape α) (B₀ := M.toCwF.subTy (M.swapVars α) R)
      hk hq (by rw [M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp])
      (by rw [M.toCwF.tp_sigPackTm, M.toCwF.subTy_comp _ τ, M.sig.subTy_Sig τ])
    have e3 := CwF.fstAt_comp (S := M.sig) (A₀ := M.carrierOverShape α) (B₀ := M.toCwF.subTy (M.swapVars α) R)
      (M.toCwF.baseProj (M.argCarrier α τ) (M.argRelation α R τ)) τ
      (M.toCwF.sigPackTm M.sig (M.argCarrier α τ) (M.argRelation α R τ))
      (by rw [M.toCwF.tp_sigPackTm, M.toCwF.subTy_comp _ τ, M.sig.subTy_Sig τ])
      (M.toCwF.tp_sigPackTm M.sig _ _)
    have e4 : CwF.fstAt (S := M.sig) (A₀ := M.argCarrier α τ) (B₀ := M.argRelation α R τ)
        (M.toCwF.baseProj (M.argCarrier α τ) (M.argRelation α R τ))
        (M.toCwF.sigPackTm M.sig (M.argCarrier α τ) (M.argRelation α R τ))
        (M.toCwF.tp_sigPackTm M.sig _ _) =
        M.toCwF.subTm (M.toCwF.p (M.argRelation α R τ)) (M.toCwF.q (M.argCarrier α τ)) :=
      CwF.fstAt_pr _ _ _ _ _ _
    rw [e0, M.toCwF.subTm_comp, M.toCwF.q_pair]
    exact ((e1.trans e2).trans e3).trans e4

omit [M.omega.Total] in
/-- **The children's codomain is the family at the child index.** -/
theorem curryCod_argFamily :
    M.toCwF.curryCod M.sig (M.argCarrier α τ) (M.argRelation α R τ) (M.argFamily W α R τ) =
      M.toCwF.subTy (M.predecessorHom α R τ) (M.accFamily W α R) := by
  rw [CwF.curryCod, argFamily, ← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp,
    ← M.toCwF.subTy_comp, ← M.packedChildIndex_eq α R τ]
  simp only [packedChildIndex, C.assoc]

/-- **Lean's type of the argument of `Acc.intro`** at `τ`: `Π (y : α), r y x → Acc r y`, with
`Acc r y` the proposition `accProp`. -/
abbrev proofArgTy : M.toCwF.Ty (Level.imax ℓ (Level.imax 0 0)) Δ :=
  M.pi.Pi (M.argCarrier α τ) (M.pi.Pi (M.argRelation α R τ)
    (M.toCwF.subTy (M.predecessorHom α R τ) (M.accProp W α R)))

/-- The proof of `Acc r y` given by Lean's argument at `(y, hy)`. -/
abbrev proofArgAt (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ)) :=
  M.pi.unlam _ _ (M.pi.unlam _ _ h hh) (M.pi.tp_unlam _ _ _ _)

/-- The point `(y, h y hy)` of the context of `Acc`'s proofs. -/
abbrev proofArgHom (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    C.Hom (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ))
      (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)) :=
  M.toCwF.pair (M.predecessorHom α R τ) (M.proofArgAt W α R τ h hh) (M.pi.tp_unlam _ _ _ _)

/-- The child in the family at `(y, hy)`: `classifyOut` of the proof `h y hy`. -/
abbrev childOfProof (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    M.toCwF.Tm (max 1 (max 0 (max 1 (max ℓ 0))))
      (M.toCwF.ext (M.toCwF.ext Δ (M.argCarrier α τ)) (M.argRelation α R τ)) :=
  M.toCwF.subTm (M.proofArgHom W α R τ h hh)
    (M.omega.classifyOut (M.accFamily W α R) (M.isSubsingleton_accFamily W α R) (M.omega.noContent_of_total _))

theorem tp_childOfProof (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    M.toCwF.tp (M.childOfProof W α R τ h hh) =
      M.toCwF.curryCod M.sig (M.argCarrier α τ) (M.argRelation α R τ) (M.argFamily W α R τ) := by
  rw [M.toCwF.tp_subTm, M.omega.tp_classifyOut, ← M.toCwF.subTy_comp, M.toCwF.p_pair,
    M.curryCod_argFamily]

/-- **Lean's proof-valued argument as curried children in the family.** -/
def childrenOfProofs (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    M.toCwF.Tm (Level.imax ℓ (Level.imax 0 (max 1 (max 0 (max 1 (max ℓ 0)))))) Δ :=
  M.pi.lam _ (M.pi.lam _ (M.childOfProof W α R τ h hh))

theorem tp_childrenOfProofs (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    M.toCwF.tp (M.childrenOfProofs W α R τ h hh) = M.curriedArgTy W α R τ := by
  rw [childrenOfProofs, M.pi.tp_lam, M.pi.tp_lam, M.tp_childOfProof]

/-- **The proof of `Acc.intro x h`** for Lean's argument `h : ∀ y, r y x → Acc r y`. -/
abbrev introOfProofs (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    C.Hom Δ (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)) :=
  M.introOfCurried W α R τ (M.childrenOfProofs W α R τ h hh) (M.tp_childrenOfProofs W α R τ h hh)

theorem introOfProofs_p (h : M.toCwF.Tm (Level.imax ℓ (Level.imax 0 0)) Δ)
    (hh : M.toCwF.tp h = M.proofArgTy W α R τ) :
    C.comp (M.introOfProofs W α R τ h hh) (M.toCwF.p (M.accProp W α R)) =
      C.comp τ (M.toCwF.p (M.shapeTy α)) := by
  rw [introOfProofs, introOfCurried, introHom, C.assoc, C.assoc, M.toCwF.p_pair, W.supHom_p, ← C.assoc,
    nodeOfCurried, M.toCwF.p_pair]

variable {k : Nat} (Pm : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accProp W α R)))
  (c : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.argCtx M.pi α (M.shapeTy α) (M.predecessorTy α R)
    (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R))
    (M.toCwF.inductionHyps M.pi W α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
      (M.toCwF.subTy (M.familyToProp W α R) Pm))))
  (hc : M.toCwF.tp c = M.toCwF.subTy (C.comp (M.toCwF.p _)
    (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)))
    (M.toCwF.subTy (M.familyToProp W α R) Pm))

end Model

end

end Cwf
