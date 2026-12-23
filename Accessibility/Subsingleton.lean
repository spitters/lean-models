/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.Destructor

/-!
# Inductive families with at most one shape at an index

If the shapes at every index have at most one element, then the inductive family has at most one element at every index
(`isSubsingleton_inductive`). The proof is by induction into the proposition `uniqueAtIndex`: every element at the index of `w`
is equal to `w`.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C) (W : M.toCwF.InductiveF M.pi)

variable {ℓI ℓA ℓB : Nat} {Γ : C.Obj} (I : M.toCwF.Ty ℓI Γ) (A : M.toCwF.Ty ℓA (M.toCwF.ext Γ I))
  (B : M.toCwF.Ty ℓB (M.toCwF.ext (M.toCwF.ext Γ I) A))
  (src : M.toCwF.Tm ℓI (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Γ I) A) B))
  (h : M.toCwF.tp src = M.toCwF.subTy (M.toCwF.positionProj I A B) I)

/-- The family at the index of an element. -/
abbrev familyAtIndex : M.toCwF.Ty (max 1 (max ℓA ℓB)) (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  M.toCwF.subTy (M.toCwF.p (W.W I A B src h)) (W.W I A B src h)

/-- Pairs of elements at the same index. -/
abbrev pairsCtx : C.Obj :=
  M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) (M.familyAtIndex W I A B src h)

theorem tp_q_familyAtIndex : M.toCwF.tp (M.toCwF.q (M.familyAtIndex W I A B src h)) =
    M.toCwF.subTy (C.comp (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.toCwF.p (W.W I A B src h)))
      (W.W I A B src h) := by
  rw [M.toCwF.tp_q, M.toCwF.subTy_comp]

/-- The second element of a pair. -/
abbrev secondElement : C.Hom (M.pairsCtx W I A B src h) (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  M.toCwF.pair (C.comp (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.toCwF.p (W.W I A B src h)))
    (M.toCwF.q (M.familyAtIndex W I A B src h)) (M.tp_q_familyAtIndex W I A B src h)

/-- **Subsingleton from the pairs**: if the two projections from the pairs agree, the family is a
subsingleton. -/
theorem isSubsingleton_of_pairs
    (e : M.toCwF.p (M.familyAtIndex W I A B src h) = M.secondElement W I A B src h) :
    M.toCwF.IsSubsingleton (W.W I A B src h) := by
  intro Δ σ s t hs ht
  have ht' : M.toCwF.tp t = M.toCwF.subTy (M.toCwF.pair σ s hs) (M.familyAtIndex W I A B src h) := by
    rw [ht, ← M.toCwF.subTy_comp, M.toCwF.p_pair]
  have e' := congrArg (fun τ => M.toCwF.subTm
    (C.comp (M.toCwF.pair (M.toCwF.pair σ s hs) t ht') τ) (M.toCwF.q (W.W I A B src h))) e
  rw [M.toCwF.p_pair, M.toCwF.q_pair, M.toCwF.subTm_comp, M.toCwF.q_pair, M.toCwF.q_pair] at e'
  exact e'

/-- **"Every element at my index is me"**, a proposition over the family. -/
abbrev uniqueAtIndex : M.toCwF.Ty 0 (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  M.pi.piProp (M.familyAtIndex W I A B src h)
    (M.id.Id (M.toCwF.subTy (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.familyAtIndex W I A B src h))
      (M.toCwF.subTm (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.toCwF.q (W.W I A B src h)))
      (M.toCwF.q (M.familyAtIndex W I A B src h)))

theorem tp_p_q_familyAtIndex : M.toCwF.tp (M.toCwF.subTm (M.toCwF.p (M.familyAtIndex W I A B src h))
      (M.toCwF.q (W.W I A B src h))) =
    M.toCwF.subTy (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.familyAtIndex W I A B src h) := by
  rw [M.toCwF.tp_subTm, M.toCwF.tp_q]

/-- A proof of `uniqueAtIndex` makes the two projections from the pairs agree. -/
theorem pairs_of_uniqueAtIndex (r : M.toCwF.Tm 0 (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)))
    (hr : M.toCwF.tp r = M.uniqueAtIndex W I A B src h) :
    M.toCwF.p (M.familyAtIndex W I A B src h) = M.secondElement W I A B src h := by
  have e := M.id.eq_of_id _ _ _ (M.pi.unlam _ _ r hr) (M.tp_p_q_familyAtIndex W I A B src h)
    (M.toCwF.tp_q _) (M.pi.tp_unlam _ _ _ _)
  apply M.toCwF.hom_ext
  · rw [M.toCwF.p_pair]
  · rw [M.toCwF.q_pair]
    exact e

/-- **Elimination of a proposition `Π`** (application, as inhabitation): a proof of
`Π (x : X), P x` gives a proof of `P x` at every `x`. -/
theorem piProp_elim {ℓ : Nat} {Γ' Γ₀ Θ : C.Obj} (X : M.toCwF.Ty ℓ Γ')
    (P : M.toCwF.Ty 0 (M.toCwF.ext Γ' X)) (τ : C.Hom Γ₀ Γ') (r : M.toCwF.Tm 0 Γ₀)
    (hr : M.toCwF.tp r = M.toCwF.subTy τ (M.pi.piProp X P)) (ρ : C.Hom Θ Γ₀)
    (x : M.toCwF.Tm ℓ Θ) (hx : M.toCwF.tp x = M.toCwF.subTy (C.comp ρ τ) X) :
    ∃ t : M.toCwF.Tm 0 Θ, M.toCwF.tp t = M.toCwF.subTy (M.toCwF.pair (C.comp ρ τ) x hx) P := by
  have hr' : M.toCwF.tp (M.toCwF.subTm ρ r) =
      M.pi.Pi (M.toCwF.subTy (C.comp ρ τ) X) (M.toCwF.subTy (M.toCwF.wk (C.comp ρ τ) X) P) := by
    rw [M.toCwF.tp_subTm, hr, ← M.toCwF.subTy_comp]
    exact M.pi.subTy_Pi _ _ _
  refine ⟨M.toCwF.subTm (M.toCwF.sec x hx) (M.pi.unlam _ _ _ hr'), ?_⟩
  refine (M.toCwF.tp_subTm _ _).trans ?_
  refine (congrArg (M.toCwF.subTy _) (M.pi.tp_unlam _ _ _ hr')).trans ?_
  rw [← M.toCwF.subTy_comp, M.sec_wk_pair]

/-! ## The induction step -/

/-- The induction hypothesis of `uniqueAtIndex`. -/
abbrev uniqueHyps : M.toCwF.Ty 0 (M.nodeCtx W I A B src h) :=
  M.pi.piProp (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h))
    (M.toCwF.subTy (M.toCwF.childHom M.pi I A B src h (W.W I A B src h)) (M.uniqueAtIndex W I A B src h))

/-- The node, under the induction hypothesis. -/
abbrev stepNode : C.Hom (M.toCwF.ext (M.nodeCtx W I A B src h) (M.uniqueHyps W I A B src h))
    (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  C.comp (M.toCwF.p (M.uniqueHyps W I A B src h)) (W.supHom I A B src h)

/-- A second element at the node's index. -/
abbrev stepSecondTy := M.toCwF.subTy (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h)

/-- The node, in the context with the second element. -/
abbrev stepFirstArgs : C.Hom (M.toCwF.ext (M.toCwF.ext (M.nodeCtx W I A B src h) (M.uniqueHyps W I A B src h))
    (M.stepSecondTy W I A B src h)) (M.nodeCtx W I A B src h) :=
  C.comp (M.toCwF.p (M.stepSecondTy W I A B src h)) (M.toCwF.p (M.uniqueHyps W I A B src h))

/-- The second element. -/
abbrev stepSecond : C.Hom (M.toCwF.ext (M.toCwF.ext (M.nodeCtx W I A B src h) (M.uniqueHyps W I A B src h))
    (M.stepSecondTy W I A B src h)) (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  C.comp (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h)) (M.secondElement W I A B src h)

/-- The node of the second element. -/
abbrev stepSecondArgs := C.comp (M.stepSecond W I A B src h) (M.nodeHom W I A B src h)

/-- Both elements are at the node's index. -/
theorem stepSecond_p : C.comp (M.stepSecond W I A B src h) (M.toCwF.p (W.W I A B src h)) =
    C.comp (M.stepFirstArgs W I A B src h) (M.nodeCtxProj W I A B src h) := by
  unfold stepSecond secondElement stepFirstArgs stepNode
  rw [C.assoc, M.toCwF.p_pair, ← C.assoc, M.toCwF.wk_p, C.assoc, C.assoc, W.supHom_p]
  simp only [C.assoc]

variable {A} in
/-- With subsingleton shapes, both elements have the node's shape. -/
theorem shapes_eq (hA : M.toCwF.IsSubsingleton A) :
    C.comp (M.stepFirstArgs W I A B src h) (M.toCwF.p (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) =
      C.comp (M.stepSecond W I A B src h) (M.shapeHom W I A B src h) := by
  apply M.toCwF.hom_ext
  · rw [C.assoc (M.stepSecond W I A B src h), M.toCwF.p_pair, M.stepSecond_p]
    exact C.assoc _ _ _
  · refine hA (C.comp (M.stepFirstArgs W I A B src h) (M.nodeCtxProj W I A B src h)) _ _ ?_ ?_
    · rw [M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp, C.assoc]
    · rw [M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp, C.assoc, M.toCwF.p_pair,
        M.stepSecond_p]

variable {A} in
/-- With subsingleton shapes, both elements have the node's children: by the induction
hypothesis at each position, applied to the second element's child there. -/
theorem children_eq (hA : M.toCwF.IsSubsingleton A) :
    M.toCwF.subTm (M.stepFirstArgs W I A B src h)
        (M.toCwF.q (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) =
      M.toCwF.subTm (M.stepSecondArgs W I A B src h)
        (M.toCwF.q (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) := by
  have hφψ : C.comp (M.stepFirstArgs W I A B src h)
      (M.toCwF.p (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) =
      C.comp (M.stepSecondArgs W I A B src h)
        (M.toCwF.p (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) := by
    rw [M.shapes_eq W I B src h hA]
    exact (congrArg (C.comp (M.stepSecond W I A B src h)) (M.toCwF.p_pair _ _ _).symm).trans
      (C.assoc _ _ _).symm
  have hf := (M.toCwF.tp_subTm _ _).trans (congrArg (M.toCwF.subTy (M.stepFirstArgs W I A B src h))
    (M.toCwF.tp_q_childrenTy M.pi I A B src h (W.W I A B src h)) |>.trans
    (M.pi.subTy_Pi _ _ _))
  have hg : M.toCwF.tp (M.toCwF.subTm (M.stepSecondArgs W I A B src h)
      (M.toCwF.q (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h)))) =
      M.pi.Pi (M.toCwF.subTy (M.stepFirstArgs W I A B src h)
          (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)))
        (M.toCwF.subTy (M.toCwF.wk (M.stepFirstArgs W I A B src h)
            (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)))
          (M.toCwF.subTy (M.toCwF.wk (M.toCwF.p
              (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) B)
            (M.toCwF.subTy (M.toCwF.childIndexHom I A B src h) (W.W I A B src h)))) := by
    refine Eq.trans ?_ hf
    rw [M.toCwF.tp_subTm, M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp,
      ← M.toCwF.subTy_comp, hφψ]
  rw [← M.pi.lam_unlam _ _ _ hf, ← M.pi.lam_unlam _ _ _ hg]
  refine congrArg _ ?_
  have u := (M.pi.subTm_unlam (M.stepFirstArgs W I A B src h) _ _ _
    (M.toCwF.tp_q_childrenTy M.pi I A B src h (W.W I A B src h)) hf).symm
  have hx : M.toCwF.tp (M.toCwF.q (M.toCwF.subTy (M.stepFirstArgs W I A B src h)
      (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)))) =
      M.toCwF.subTy (C.comp (C.comp (M.toCwF.p (M.toCwF.subTy (M.stepFirstArgs W I A B src h)
          (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h))))
          (M.toCwF.p (M.stepSecondTy W I A B src h))) (M.toCwF.p (M.uniqueHyps W I A B src h)))
        (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)) := by
    exact (M.toCwF.tp_q _).trans ((M.toCwF.subTy_comp _ _ _).symm.trans
      (congrArg (fun σ => M.toCwF.subTy σ _) (C.assoc _ _ _).symm))
  obtain ⟨t₁, ht₁⟩ := M.piProp_elim _ _ (M.toCwF.p (M.uniqueHyps W I A B src h))
    (M.toCwF.q (M.uniqueHyps W I A B src h)) (M.toCwF.tp_q _) _ _ hx
  have key : M.toCwF.pair _ _ hx = M.toCwF.wk (M.stepFirstArgs W I A B src h)
      (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)) := by
    rw [CwF.wk]
    exact M.toCwF.pair_congr (C.assoc _ _ _) rfl _ _
  have ht₁' : M.toCwF.tp t₁ = M.toCwF.subTy (C.comp (M.toCwF.wk (M.stepFirstArgs W I A B src h)
        (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)))
        (M.toCwF.childHom M.pi I A B src h (W.W I A B src h))) (M.uniqueAtIndex W I A B src h) := by
    refine ht₁.trans ?_
    rw [key]
    exact (M.toCwF.subTy_comp _ _ _).symm
  have hx₂ : M.toCwF.tp (M.pi.unlam _ _ _ hg) = M.toCwF.subTy (C.comp (C.id _)
      (C.comp (M.toCwF.wk (M.stepFirstArgs W I A B src h)
        (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)))
        (M.toCwF.childHom M.pi I A B src h (W.W I A B src h)))) (M.familyAtIndex W I A B src h) := by
    refine (M.pi.tp_unlam _ _ _ _).trans ?_
    rw [C.id_comp, ← M.toCwF.subTy_comp (C.comp (M.toCwF.wk (M.stepFirstArgs W I A B src h)
        (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h)))
        (M.toCwF.childHom M.pi I A B src h (W.W I A B src h))) (M.toCwF.p (W.W I A B src h)),
      C.assoc, CwF.childHom, M.toCwF.p_pair]
    exact ((congrArg (M.toCwF.subTy _) (M.toCwF.subTy_comp _ _ _).symm).trans
      (M.toCwF.subTy_comp _ _ _).symm)
  obtain ⟨t₂, ht₂⟩ := M.piProp_elim _ _ _ t₁ ht₁' _ _ hx₂
  rw [M.id.subTy_Id] at ht₂
  have e := M.id.eq_of_id _ _ _ t₂ (by rw [M.toCwF.tp_subTm, M.tp_p_q_familyAtIndex])
    (by rw [M.toCwF.tp_subTm, M.toCwF.tp_q]) ht₂
  rw [M.toCwF.q_pair, ← M.toCwF.subTm_comp, M.toCwF.p_pair, C.id_comp, M.toCwF.subTm_comp,
    CwF.childHom, M.toCwF.q_pair] at e
  exact u.trans e

variable {A} in
/-- With subsingleton shapes, the second element has the node as its node. -/
theorem nodes_eq (hA : M.toCwF.IsSubsingleton A) :
    M.stepFirstArgs W I A B src h = M.stepSecondArgs W I A B src h := by
  apply M.toCwF.hom_ext
  · rw [M.shapes_eq W I B src h hA]
    exact (congrArg (C.comp (M.stepSecond W I A B src h)) (M.toCwF.p_pair _ _ _).symm).trans
      (C.assoc _ _ _).symm
  · exact M.children_eq W I B src h hA

variable {A} in
/-- With subsingleton shapes, the second element is the node. -/
theorem step_core (hA : M.toCwF.IsSubsingleton A) :
    C.comp (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
        (M.toCwF.p (M.familyAtIndex W I A B src h)) =
      C.comp (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
        (M.secondElement W I A B src h) := by
  rw [M.toCwF.wk_p]
  have e₁ : C.comp (M.toCwF.p (M.stepSecondTy W I A B src h)) (M.stepNode W I A B src h) =
      C.comp (M.stepFirstArgs W I A B src h) (W.supHom I A B src h) := (C.assoc _ _ _).symm
  have e₂ : C.comp (M.stepSecondArgs W I A B src h) (W.supHom I A B src h) =
      C.comp (M.stepSecond W I A B src h) (M.destructSup W I A B src h) := C.assoc _ _ _
  refine e₁.trans ((congrArg (fun τ => C.comp τ (W.supHom I A B src h))
    (M.nodes_eq W I B src h hA)).trans (e₂.trans ?_))
  rw [M.destructSup_eq_id, C.comp_id]

variable {A} in
/-- **Indexed W-types with subsingleton shapes are subsingletons**: by induction into
`uniqueAtIndex`, whose step is `step_core`. -/
theorem isSubsingleton_inductive (hA : M.toCwF.IsSubsingleton A) :
    M.toCwF.IsSubsingleton (W.W I A B src h) := by
  have ha : M.toCwF.tp (M.toCwF.subTm (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
      (M.toCwF.subTm (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.toCwF.q (W.W I A B src h)))) =
      M.toCwF.subTy (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
        (M.toCwF.subTy (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.familyAtIndex W I A B src h)) := by
    rw [M.toCwF.tp_subTm, M.tp_p_q_familyAtIndex]
  have eq : M.toCwF.subTm (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
      (M.toCwF.subTm (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.toCwF.q (W.W I A B src h))) =
      M.toCwF.subTm (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
        (M.toCwF.q (M.familyAtIndex W I A B src h)) := by
    rw [← M.toCwF.subTm_comp, M.step_core W I B src h hA, M.toCwF.subTm_comp, M.toCwF.q_pair]
  have hm : M.toCwF.tp (M.pi.lam (M.stepSecondTy W I A B src h)
      (M.id.refl (M.toCwF.subTy (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
        (M.toCwF.subTy (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.familyAtIndex W I A B src h)))
        (M.toCwF.subTm (M.toCwF.wk (M.stepNode W I A B src h) (M.familyAtIndex W I A B src h))
        (M.toCwF.subTm (M.toCwF.p (M.familyAtIndex W I A B src h)) (M.toCwF.q (W.W I A B src h)))))) =
      M.toCwF.subTy (M.stepNode W I A B src h) (M.uniqueAtIndex W I A B src h) := by
    rw [M.pi.tp_lam, M.id.tp_refl _ _ ha]
    refine Eq.trans ?_ (M.pi.subTy_Pi _ _ _).symm
    rw [M.id.subTy_Id, eq]
  intro Δ
  exact M.isSubsingleton_of_pairs W I A B src h
    (M.pairs_of_uniqueAtIndex W I A B src h (W.ind I A B src h _ _ hm) (W.tp_ind _ _ _ _ _ _ _ _))

end Model

end

end Cwf
