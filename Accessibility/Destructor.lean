/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.DependentRecursor

/-!
# The destructor of an inductive family

`destructor` gives the shape and the children of an element. The node of these is the element itself (`destructSup_eq_id`).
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

/-- Shapes and children at an index: `Σ (a : A i), Π (b : B i a), W (src b)`. -/
abbrev nodeTy : M.toCwF.Ty (max 1 (max ℓA (Level.imax ℓB (max 1 (max ℓA ℓB))))) (M.toCwF.ext Γ I) :=
  M.sig.Sig A (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))

/-- The motive of the destructor, constant in the element. -/
abbrev destructorMotive := M.toCwF.subTy (M.toCwF.p (W.W I A B src h)) (M.nodeTy W I A B src h)

/-- The argument context of the family. -/
abbrev nodeCtx : C.Obj := M.toCwF.argCtx M.pi I A B src h (W.W I A B src h)

/-- The projection of the argument context to `ext Γ I`. -/
abbrev nodeCtxProj : C.Hom (M.nodeCtx W I A B src h) (M.toCwF.ext Γ I) :=
  C.comp (M.toCwF.p (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) (M.toCwF.p A)

/-- The shape of the generic node. -/
abbrev genericShape : M.toCwF.Tm ℓA (M.nodeCtx W I A B src h) :=
  M.toCwF.subTm (M.toCwF.p (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))) (M.toCwF.q A)

theorem tp_genericShape : M.toCwF.tp (M.genericShape W I A B src h) =
    M.toCwF.subTy (M.nodeCtxProj W I A B src h) A := by
  rw [M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp]

theorem sec_genericShape :
    C.comp (M.toCwF.sec (M.genericShape W I A B src h) (M.tp_genericShape W I A B src h))
        (M.toCwF.wk (M.nodeCtxProj W I A B src h) A) =
      M.toCwF.p (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h)) := by
  apply M.toCwF.hom_ext
  · rw [C.assoc, M.toCwF.wk_p, ← C.assoc, M.toCwF.sec_p, C.id_comp]
  · rw [M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.sec_q]

/-- The shape and the children of the generic node, as an element of `nodeTy`. -/
def genericNode : M.toCwF.Tm (max 1 (max ℓA (Level.imax ℓB (max 1 (max ℓA ℓB))))) (M.nodeCtx W I A B src h) :=
  M.sig.pr (M.toCwF.subTy (M.nodeCtxProj W I A B src h) A)
    (M.toCwF.subTy (M.toCwF.wk (M.nodeCtxProj W I A B src h) A)
      (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h)))
    (M.genericShape W I A B src h) (M.tp_genericShape W I A B src h)
    (M.toCwF.q (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h)))
    (by rw [M.toCwF.tp_q, ← M.toCwF.subTy_comp, M.sec_genericShape])

theorem tp_genericNode : M.toCwF.tp (M.genericNode W I A B src h) =
    M.toCwF.subTy (M.nodeCtxProj W I A B src h) (M.nodeTy W I A B src h) := by
  rw [genericNode, M.sig.tp_pr, M.sig.subTy_Sig]

/-- The case of the destructor: the node, ignoring the induction hypotheses. -/
def destructorCase : M.toCwF.Tm (max 1 (max ℓA (Level.imax ℓB (max 1 (max ℓA ℓB))))) (M.toCwF.ext (M.nodeCtx W I A B src h)
    (M.toCwF.inductionHyps M.pi W I A B src h (M.destructorMotive W I A B src h))) :=
  M.toCwF.subTm (M.toCwF.p _) (M.genericNode W I A B src h)

theorem tp_destructorCase : M.toCwF.tp (M.destructorCase W I A B src h) =
    M.toCwF.subTy (C.comp (M.toCwF.p _) (W.supHom I A B src h)) (M.destructorMotive W I A B src h) := by
  rw [destructorCase, M.toCwF.tp_subTm, M.tp_genericNode, ← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp,
    C.assoc, W.supHom_p]

/-- **The destructor**: shape and children of an element. -/
def destructor : M.toCwF.Tm (max 1 (max ℓA (Level.imax ℓB (max 1 (max ℓA ℓB)))))
    (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  M.toCwF.dependentRec M.pi M.sig W I A B src h (M.destructorMotive W I A B src h)
    (M.destructorCase W I A B src h) (M.tp_destructorCase W I A B src h)

theorem tp_destructor : M.toCwF.tp (M.destructor W I A B src h) = M.destructorMotive W I A B src h :=
  M.toCwF.tp_dependentRec _ _ _ _ _ _ _ _ _ _ _ M.id

/-- **`ι` of the destructor**: at a node, the node's shape and children. -/
theorem destructor_sup :
    M.toCwF.subTm (W.supHom I A B src h) (M.destructor W I A B src h) = M.genericNode W I A B src h := by
  rw [destructor, M.toCwF.dependentRec_ι _ _ _ _ _ _ _ _ _ _ _ M.id]
  show M.toCwF.subTm _ (M.toCwF.subTm (M.toCwF.p _) (M.genericNode W I A B src h)) = _
  rw [← M.toCwF.subTm_comp, CwF.dependentRecArgs, M.toCwF.p_pair, M.toCwF.subTm_id]

/-! ## Every element is a node -/

theorem sec_wk_pair {ℓ : Nat} {Θ Γ' : C.Obj} (τ : C.Hom Θ Γ') (A₀ : M.toCwF.Ty ℓ Γ')
    (a : M.toCwF.Tm ℓ Θ) (ha : M.toCwF.tp a = M.toCwF.subTy τ A₀) :
    C.comp (M.toCwF.sec a ha) (M.toCwF.wk τ A₀) = M.toCwF.pair τ a ha := by
  apply M.toCwF.hom_ext
  · rw [C.assoc, M.toCwF.wk_p, ← C.assoc, M.toCwF.sec_p, C.id_comp, M.toCwF.p_pair]
  · rw [M.toCwF.subTm_comp, M.toCwF.wk_q, M.toCwF.sec_q, M.toCwF.q_pair]

/-- The shape of an element. -/
abbrev shapeOf : M.toCwF.Tm ℓA (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  CwF.fstAt (S := M.sig) (M.toCwF.p (W.W I A B src h)) (M.destructor W I A B src h)
    (M.tp_destructor W I A B src h)

/-- The shape, paired with the index. -/
abbrev shapeHom : C.Hom (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h))
    (M.toCwF.ext (M.toCwF.ext Γ I) A) :=
  M.toCwF.pair (M.toCwF.p (W.W I A B src h)) (M.shapeOf W I A B src h) (CwF.tp_fstAt _ _ _)

/-- The children of an element. -/
abbrev childrenOf := CwF.sndAt (S := M.sig) (M.toCwF.p (W.W I A B src h)) (M.destructor W I A B src h)
    (M.tp_destructor W I A B src h)

theorem tp_childrenOf : M.toCwF.tp (M.childrenOf W I A B src h) =
    M.toCwF.subTy (M.shapeHom W I A B src h) (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h)) := by
  refine (M.sig.tp_snd _ _ _ _).trans ?_
  rw [← M.toCwF.subTy_comp]
  exact congrArg (fun σ => M.toCwF.subTy σ _) (M.sec_wk_pair _ _ _ _)

/-- **The node of an element**: its index, shape and children. -/
abbrev nodeHom : C.Hom (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) (M.nodeCtx W I A B src h) :=
  M.toCwF.pair (M.shapeHom W I A B src h) (M.childrenOf W I A B src h) (M.tp_childrenOf W I A B src h)

/-- At a node, the node of the element is the node. -/
theorem supHom_nodeHom :
    C.comp (W.supHom I A B src h) (M.nodeHom W I A B src h) = C.id (M.nodeCtx W I A B src h) := by
  have hs : M.toCwF.tp (M.toCwF.subTm (W.supHom I A B src h) (M.destructor W I A B src h)) =
      M.toCwF.subTy (C.comp (W.supHom I A B src h) (M.toCwF.p (W.W I A B src h)))
        (M.nodeTy W I A B src h) := by
    rw [M.toCwF.tp_subTm, M.tp_destructor, ← M.toCwF.subTy_comp]
  have hs' : M.toCwF.tp (M.genericNode W I A B src h) =
      M.toCwF.subTy (M.nodeCtxProj W I A B src h) (M.nodeTy W I A B src h) := M.tp_genericNode W I A B src h
  have ef : M.toCwF.subTm (W.supHom I A B src h) (M.shapeOf W I A B src h) =
      M.genericShape W I A B src h := by
    rw [CwF.subTm_fstAt _ _ _ _ hs, CwF.fstAt_congr (W.supHom_p I A B src h)
      (M.destructor_sup W I A B src h) hs hs']
    exact CwF.fstAt_pr _ _ _ _ _ _
  have es : M.toCwF.subTm (W.supHom I A B src h) (M.childrenOf W I A B src h) =
      M.toCwF.q (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h)) := by
    rw [CwF.subTm_sndAt _ _ _ _ hs, CwF.sndAt_congr (W.supHom_p I A B src h)
      (M.destructor_sup W I A B src h) hs hs']
    exact CwF.sndAt_pr _ _ _ _ _ _
  rw [M.toCwF.comp_pair, ← M.toCwF.pair_p_q (M.toCwF.childrenTy M.pi I A B src h (W.W I A B src h))]
  refine M.toCwF.pair_congr ?_ es _ _
  rw [M.toCwF.comp_pair, ← M.toCwF.pair_eta (M.toCwF.p (M.toCwF.childrenTy M.pi I A B src h
    (W.W I A B src h)))]
  exact M.toCwF.pair_congr (W.supHom_p I A B src h) ef _ _

/-- The node of an element, followed by the constructor. -/
abbrev destructSup : C.Hom (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h))
    (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) :=
  C.comp (M.nodeHom W I A B src h) (W.supHom I A B src h)

theorem nodeHom_argP :
    C.comp (M.nodeHom W I A B src h) (M.nodeCtxProj W I A B src h) = M.toCwF.p (W.W I A B src h) := by
  unfold nodeHom nodeCtxProj shapeHom
  rw [← C.assoc, M.toCwF.p_pair, M.toCwF.p_pair]

theorem destructSup_p :
    C.comp (M.destructSup W I A B src h) (M.toCwF.p (W.W I A B src h)) =
      M.toCwF.p (W.W I A B src h) := by
  unfold destructSup
  rw [C.assoc, W.supHom_p]
  exact M.nodeHom_argP W I A B src h

/-- **Every element is a node** (`η` of the indexed W-type): the constructor at the node of an
element is the element. By induction into the identity proposition and equality reflection. -/
theorem destructSup_eq_id :
    M.destructSup W I A B src h = C.id (M.toCwF.ext (M.toCwF.ext Γ I) (W.W I A B src h)) := by
  have hq₁ : M.toCwF.tp (M.toCwF.q (W.W I A B src h)) =
      M.toCwF.subTy (M.toCwF.p (W.W I A B src h)) (W.W I A B src h) := M.toCwF.tp_q _
  have hq₂ : M.toCwF.tp (M.toCwF.subTm (M.destructSup W I A B src h) (M.toCwF.q (W.W I A B src h))) =
      M.toCwF.subTy (M.toCwF.p (W.W I A B src h)) (W.W I A B src h) := by
    rw [M.toCwF.tp_subTm, M.toCwF.tp_q, ← M.toCwF.subTy_comp, M.destructSup_p]
  have hc : ∀ {Θ : C.Obj} (ρ : C.Hom Θ (M.nodeCtx W I A B src h)),
      C.comp (C.comp ρ (W.supHom I A B src h)) (M.destructSup W I A B src h) =
        C.comp ρ (W.supHom I A B src h) := by
    intro Θ ρ
    unfold destructSup
    rw [C.assoc, ← C.assoc (W.supHom I A B src h), M.supHom_nodeHom, C.id_comp]
  let Q := M.id.Id (M.toCwF.subTy (M.toCwF.p (W.W I A B src h)) (W.W I A B src h))
    (M.toCwF.q (W.W I A B src h))
    (M.toCwF.subTm (M.destructSup W I A B src h) (M.toCwF.q (W.W I A B src h)))
  let σ := C.comp (M.toCwF.p (M.pi.piProp
    (M.toCwF.positionTy M.pi I A B src h (W.W I A B src h))
    (M.toCwF.subTy (M.toCwF.childHom M.pi I A B src h (W.W I A B src h)) Q)))
    (W.supHom I A B src h)
  have hm : M.toCwF.tp (M.id.refl (M.toCwF.subTy σ
      (M.toCwF.subTy (M.toCwF.p (W.W I A B src h)) (W.W I A B src h)))
      (M.toCwF.subTm σ (M.toCwF.q (W.W I A B src h)))) = M.toCwF.subTy σ Q := by
    rw [M.id.tp_refl _ _ (by rw [M.toCwF.tp_subTm, M.toCwF.tp_q])]
    refine Eq.trans ?_ (M.id.subTy_Id σ _ _ _).symm
    rw [← M.toCwF.subTm_comp σ (M.destructSup W I A B src h), hc]
  have e := M.id.eq_of_id _ _ _ (W.ind I A B src h Q _ hm) hq₁ hq₂ (W.tp_ind _ _ _ _ _ _ _ _)
  apply M.toCwF.hom_ext
  · rw [M.destructSup_p, C.id_comp]
  · rw [M.toCwF.subTm_id]
    exact e.symm

end Model

end

end Cwf
