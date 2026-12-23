/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.PairFamily

/-!
# The dependent recursor of an inductive family

The first component of the fold into the family of pairs is the identity: this is proved by induction into the propositions
`fst (fold w) = w`, by means of the identity types with reflection (`recFoldFst_eq`). The second component is therefore a term
of the motive at `w`, the dependent recursor `dependentRec`, with its computation rule `dependentRec_ι`.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C) (P : M.PiF Level.imax) (S : M.SigF) (W : M.InductiveF P)

variable {ℓI ℓA ℓB k : Nat} {Γ : C.Obj} (I : M.Ty ℓI Γ) (A : M.Ty ℓA (M.ext Γ I))
  (B : M.Ty ℓB (M.ext (M.ext Γ I) A)) (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B))
  (h : M.tp src = M.subTy (M.positionProj I A B) I) (Pm : M.Ty k (M.ext (M.ext Γ I) (W.W I A B src h)))

section Ind

variable (I' : M.ExtIdAll) (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
  (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm)

/-- The shape projection under the induction hypotheses. -/
abbrev shapeUnderHyps : C.Hom (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.recFoldFstHyps P S W I A B src h Pm I' c hc)) (M.ext (M.ext Γ I) A) :=
  C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
    (M.p (M.childrenTy P I A B src h (W.W I A B src h)))

/-- The positions under the induction hypotheses. -/
abbrev positionsUnderHyps : M.Ty ℓB (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.recFoldFstHyps P S W I A B src h Pm I' c hc)) :=
  M.subTy (M.shapeUnderHyps P S W I A B src h Pm I' c hc) B

theorem positionsUnderHyps_eq :
    M.positionsUnderHyps P S W I A B src h Pm I' c hc =
      M.subTy (M.forgetHyps P S W I A B src h Pm I' c hc)
        (M.positionTy P I A B src h (W.W I A B src h)) :=
  M.subTy_comp _ _ _

/-- The folded children under the induction hypotheses. -/
abbrev foldedUnderHyps : C.Hom (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.recFoldFstHyps P S W I A B src h Pm I' c hc))
    (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  C.comp (M.forgetHyps P S W I A B src h Pm I' c hc) (M.foldedArgs P S W I A B src h Pm c hc)

theorem positionsUnderHyps_eq' :
    M.positionsUnderHyps P S W I A B src h Pm I' c hc =
      M.subTy (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
        (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)) := by
  rw [positionTy, ← M.subTy_comp, C.assoc, foldedArgs, M.p_pair]

/-- The `b`-th child under the induction hypotheses, over the positions `positionsUnderHyps`. -/
abbrev childUnderHyps : C.Hom (M.ext (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.recFoldFstHyps P S W I A B src h Pm I' c hc)) (M.positionsUnderHyps P S W I A B src h Pm I' c hc))
    (M.ext (M.ext Γ I) (W.W I A B src h)) :=
  C.comp (M.reext (M.positionsUnderHyps_eq P S W I A B src h Pm I' c hc))
    (M.childUnderHyps₀ P S W I A B src h Pm I' c hc)

/-- The `b`-th folded child under the induction hypotheses, over the positions `positionsUnderHyps`. -/
abbrev foldedChild : C.Hom (M.ext (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.recFoldFstHyps P S W I A B src h Pm I' c hc)) (M.positionsUnderHyps P S W I A B src h Pm I' c hc))
    (M.ext (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
      (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm))) :=
  C.comp (M.reext (M.positionsUnderHyps_eq' P S W I A B src h Pm I' c hc))
    (M.wk (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
      (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))

/-- The positions of both, into `ext (ext (ext Γ I) A) B`. -/
theorem foldedChild_pos :
    C.comp (M.foldedChild P S W I A B src h Pm I' c hc)
        (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B) =
      C.comp (M.reext (M.positionsUnderHyps_eq P S W I A B src h Pm I' c hc))
        (C.comp (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
          (M.wk (M.p (M.childrenTy P I A B src h (W.W I A B src h))) B)) := by
  apply M.hom_ext
  · simp only [foldedChild, foldedUnderHyps, C.assoc, M.wk_p, wk_p_assoc, reext_p_assoc]
    rw [foldedArgs, M.p_pair]
  · simp only [M.subTm_comp, M.wk_q, M.reext_q]

theorem foldedChild_τ :
    C.comp (M.foldedChild P S W I A B src h Pm I' c hc) (M.pairChildIndex P S W I A B src h Pm) =
      C.comp (M.childUnderHyps P S W I A B src h Pm I' c hc) (M.p (W.W I A B src h)) := by
  rw [pairChildIndex, ← C.assoc, M.foldedChild_pos, childUnderHyps, childUnderHyps₀, childHom]
  simp only [C.assoc, M.p_pair]

theorem positionsUnderHyps_eq₄ :
    M.subTy (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
        (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)) =
      M.subTy (M.forgetHyps P S W I A B src h Pm I' c hc)
        (M.positionTy P I A B src h (W.W I A B src h)) :=
  (M.positionsUnderHyps_eq' P S W I A B src h Pm I' c hc).symm.trans
    (M.positionsUnderHyps_eq P S W I A B src h Pm I' c hc)

/-- The positions along the folded children are those along the projection. -/
theorem wk_foldedUnderHyps_pos :
    C.comp (M.wk (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
        (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
        (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B) =
      C.comp (M.reext (M.positionsUnderHyps_eq₄ P S W I A B src h Pm I' c hc))
        (C.comp (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
          (M.wk (M.p (M.childrenTy P I A B src h (W.W I A B src h))) B)) := by
  apply M.hom_ext
  · simp only [foldedUnderHyps, C.assoc, M.wk_p, wk_p_assoc, reext_p_assoc]
    rw [foldedArgs, M.p_pair]
  · simp only [M.subTm_comp, M.wk_q, M.reext_q]

/-- **The folded child**: along `foldedChild`, the generic child of the argument context of the
`Σ`-family is the fold at the `b`-th child. -/
theorem foldedChild_child :
    M.subTm (M.foldedChild P S W I A B src h Pm I' c hc)
        (M.child P I A B src h (M.pairFamily P S W I A B src h Pm)) =
      M.subTm (M.childUnderHyps P S W I A B src h Pm I' c hc) (M.recFold P S W I A B src h Pm c hc) := by
  have h'' : M.tp (M.subTm (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
      (M.q (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm)))) =
      P.Pi (M.subTy (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
        (M.subTy (M.wk (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
          (M.subTy (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)
            (M.subTy (M.childIndexHom I A B src h) (M.pairFamily P S W I A B src h Pm)))) := by
    rw [M.tp_subTm, M.tp_q_childrenTy, P.subTy_Pi]
  have e4 := M.positionsUnderHyps_eq₄ P S W I A B src h Pm I' c hc
  have hf : M.subTm (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
      (M.q (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) =
      P.lam (M.subTy (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
        (M.subTm (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
          (M.subTm (M.childHom P I A B src h (W.W I A B src h))
            (M.recFold P S W I A B src h Pm c hc))) := by
    rw [M.subTm_comp, foldedArgs, M.q_pair, P.subTm_lam]
  have eB4 : M.subTy (M.wk (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
        (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
        (M.subTy (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)
          (M.subTy (M.childIndexHom I A B src h) (M.pairFamily P S W I A B src h Pm))) =
      M.subTy (M.reext e4) (M.tp (M.subTm (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
        (M.subTm (M.childHom P I A B src h (W.W I A B src h))
          (M.recFold P S W I A B src h Pm c hc)))) := by
    rw [M.tp_subTm, M.tp_subTm, M.tp_recFold_X, ← M.subTy_comp (M.childHom _ _ _ _ _ _ _),
      ← M.subTy_comp (M.wk _ _) (C.comp _ _), ← M.subTy_comp (M.reext _),
      ← M.subTy_comp (M.wk _ _) (M.childIndexHom _ _ _ _ _), ← M.subTy_comp (M.wk _ _)]
    congr 1
    rw [childHom, M.p_pair, ← C.assoc, M.wk_foldedUnderHyps_pos]
    simp only [C.assoc]
  rw [foldedChild, M.subTm_comp, child, P.subTm_unlam _ _ _ _ _ h'',
    M.unlam_eq_reext P e4 _ _ hf _ eB4 h'', ← M.subTm_comp, reext_comp, childUnderHyps, childUnderHyps₀,
    M.subTm_comp, M.subTm_comp]

/-- The positions under the induction hypotheses, through the folded children. -/
theorem wk_shapeUnderHyps_eq' :
    C.comp (M.reext (M.positionsUnderHyps_eq' P S W I A B src h Pm I' c hc))
        (C.comp (M.wk (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
          (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)) =
      M.wk (M.shapeUnderHyps P S W I A B src h Pm I' c hc) B := by
  apply M.hom_ext
  · simp only [foldedUnderHyps, shapeUnderHyps, C.assoc, M.wk_p, wk_p_assoc, reext_p_assoc]
    rw [foldedArgs, M.p_pair]
  · simp only [M.subTm_comp, M.wk_q, M.reext_q]

/-- The positions under the induction hypotheses, through the projection. -/
theorem wk_shapeUnderHyps_eq :
    C.comp (M.reext (M.positionsUnderHyps_eq P S W I A B src h Pm I' c hc))
        (C.comp (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
          (M.wk (M.p (M.childrenTy P I A B src h (W.W I A B src h))) B)) =
      M.wk (M.shapeUnderHyps P S W I A B src h Pm I' c hc) B := by
  apply M.hom_ext
  · simp only [shapeUnderHyps, C.assoc, M.wk_p, wk_p_assoc, reext_p_assoc]
  · simp only [M.subTm_comp, M.wk_q, M.reext_q]

theorem foldedChild_fst :
    M.subTm (M.foldedChild P S W I A B src h Pm I' c hc) (M.childFst P S W I A B src h Pm) =
      M.subTm (M.childUnderHyps P S W I A B src h Pm I' c hc)
        (M.recFoldFst P S W I A B src h Pm c hc) := by
  have hs : M.tp (M.subTm (M.foldedChild P S W I A B src h Pm I' c hc)
      (M.child P I A B src h (M.pairFamily P S W I A B src h Pm))) =
      M.subTy (C.comp (M.foldedChild P S W I A B src h Pm I' c hc) (M.pairChildIndex P S W I A B src h Pm))
        (M.pairFamily P S W I A B src h Pm) := by
    rw [M.tp_subTm, M.tp_child]
    exact (M.subTy_comp _ _ _).symm
  have hs2 : M.tp (M.subTm (M.childUnderHyps P S W I A B src h Pm I' c hc)
      (M.recFold P S W I A B src h Pm c hc)) =
      M.subTy (C.comp (M.childUnderHyps P S W I A B src h Pm I' c hc) (M.p (W.W I A B src h)))
        (M.pairFamily P S W I A B src h Pm) := by
    rw [M.tp_subTm, M.tp_recFold_X]
    exact (M.subTy_comp _ _ _).symm
  have e : M.childFst P S W I A B src h Pm =
      fstAt (M.pairChildIndex P S W I A B src h Pm)
        (M.child P I A B src h (M.pairFamily P S W I A B src h Pm)) (M.tp_child P I A B src h _) :=
    rfl
  rw [e, subTm_fstAt _ _ _ _ hs,
    fstAt_congr (M.foldedChild_τ P S W I A B src h Pm I' c hc)
      (M.foldedChild_child P S W I A B src h Pm I' c hc) hs hs2,
    recFoldFst, ← subTm_fstAt _ _ _ _ hs2]

/-- The shape projection of the folded-then-projected children. -/
theorem foldedArgsFst_p :
    C.comp (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
        (C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.fstArgs P S W I A B src h Pm)))
        (M.p (M.childrenTy P I A B src h (W.W I A B src h))) =
      M.shapeUnderHyps P S W I A B src h Pm I' c hc := by
  rw [C.assoc, C.assoc, fstArgs, M.p_pair, foldedArgs, M.p_pair]

/-- **Under the induction hypotheses, the first components of the folded children are the
children.** -/
theorem foldedArgsFst :
    C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
        (C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.fstArgs P S W I A B src h Pm)) =
      M.forgetHyps P S W I A B src h Pm I' c hc := by
  apply M.hom_ext
  · exact M.foldedArgsFst_p P S W I A B src h Pm I' c hc
  · have hv : M.tp (M.subTm (M.forgetHyps P S W I A B src h Pm I' c hc)
        (M.q (M.childrenTy P I A B src h (W.W I A B src h)))) =
        P.Pi (M.positionsUnderHyps P S W I A B src h Pm I' c hc)
          (M.subTy (M.wk (M.shapeUnderHyps P S W I A B src h Pm I' c hc) B)
            (M.subTy (M.childIndexHom I A B src h) (W.W I A B src h))) := by
      rw [M.tp_subTm, M.tp_q, ← M.subTy_comp]
      exact P.subTy_Pi _ _ _
    have hu : M.tp (M.subTm (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
        (C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.fstArgs P S W I A B src h Pm)))
          (M.q (M.childrenTy P I A B src h (W.W I A B src h)))) =
        P.Pi (M.positionsUnderHyps P S W I A B src h Pm I' c hc)
          (M.subTy (M.wk (M.shapeUnderHyps P S W I A B src h Pm I' c hc) B)
            (M.subTy (M.childIndexHom I A B src h) (W.W I A B src h))) := by
      rw [M.tp_subTm, M.tp_q, ← M.subTy_comp, M.foldedArgsFst_p]
      exact P.subTy_Pi _ _ _
    have h'v : M.tp (M.subTm (M.forgetHyps P S W I A B src h Pm I' c hc)
        (M.q (M.childrenTy P I A B src h (W.W I A B src h)))) =
        P.Pi (M.subTy (M.forgetHyps P S W I A B src h Pm I' c hc)
            (M.positionTy P I A B src h (W.W I A B src h)))
          (M.subTy (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
            (M.positionTy P I A B src h (W.W I A B src h)))
            (M.subTy (M.wk (M.p (M.childrenTy P I A B src h (W.W I A B src h))) B)
              (M.subTy (M.childIndexHom I A B src h) (W.W I A B src h)))) := by
      rw [M.tp_subTm, M.tp_q_childrenTy, P.subTy_Pi]
    have hf_u : M.subTm (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
        (C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.fstArgs P S W I A B src h Pm)))
          (M.q (M.childrenTy P I A B src h (W.W I A B src h))) =
        P.lam (M.subTy (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
            (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
          (M.subTm (M.wk (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
            (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
            (M.childFst P S W I A B src h Pm)) := by
      rw [← C.assoc, M.subTm_comp, fstArgs, M.q_pair, childrenFst, P.subTm_lam]
    have eB3 : M.subTy (M.wk (M.shapeUnderHyps P S W I A B src h Pm I' c hc) B)
          (M.subTy (M.childIndexHom I A B src h) (W.W I A B src h)) =
        M.subTy (M.reext (M.positionsUnderHyps_eq' P S W I A B src h Pm I' c hc))
          (M.tp (M.subTm (M.wk (M.foldedUnderHyps P S W I A B src h Pm I' c hc)
            (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
            (M.childFst P S W I A B src h Pm))) := by
      rw [M.tp_subTm, M.tp_childFst]
      simp only [← M.subTy_comp]
      rw [← M.wk_shapeUnderHyps_eq' P S W I A B src h Pm I' c hc]
      simp only [pairChildIndex, C.assoc]
    have eE : M.subTy (M.wk (M.shapeUnderHyps P S W I A B src h Pm I' c hc) B)
          (M.subTy (M.childIndexHom I A B src h) (W.W I A B src h)) =
        M.subTy (M.reext (M.positionsUnderHyps_eq P S W I A B src h Pm I' c hc))
          (M.subTy (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
            (M.positionTy P I A B src h (W.W I A B src h)))
            (M.subTy (M.wk (M.p (M.childrenTy P I A B src h (W.W I A B src h))) B)
              (M.subTy (M.childIndexHom I A B src h) (W.W I A B src h)))) := by
      simp only [← M.subTy_comp]
      rw [← M.wk_shapeUnderHyps_eq P S W I A B src h Pm I' c hc]
      simp only [C.assoc]
    have eu : P.unlam _ _ _ hu =
        M.subTm (M.foldedChild P S W I A B src h Pm I' c hc) (M.childFst P S W I A B src h Pm) := by
      rw [M.unlam_eq_reext P (M.positionsUnderHyps_eq' P S W I A B src h Pm I' c hc) _ _ hf_u _ eB3 hu,
        ← M.subTm_comp]
    have ev : P.unlam _ _ _ hv =
        M.subTm (M.childUnderHyps P S W I A B src h Pm I' c hc) (M.q (W.W I A B src h)) := by
      rw [M.unlam_reext P (M.positionsUnderHyps_eq P S W I A B src h Pm I' c hc) eE _ hv h'v,
        ← P.subTm_unlam _ _ _ _ (M.tp_q_childrenTy P I A B src h (W.W I A B src h)) h'v, childUnderHyps,
        childUnderHyps₀, M.subTm_comp, M.subTm_comp, childHom, M.q_pair]
      rfl
    have ek : M.subTm (M.childUnderHyps P S W I A B src h Pm I' c hc)
        (M.recFoldFst P S W I A B src h Pm c hc) =
        M.subTm (M.childUnderHyps P S W I A B src h Pm I' c hc) (M.q (W.W I A B src h)) := by
      rw [childUnderHyps, M.subTm_comp, M.subTm_comp (M.reext _)]
      exact congrArg (M.subTm _) (M.childrenSnd_reflect P S W I A B src h Pm I' c hc)
    refine ((P.lam_unlam _ _ _ hu).symm.trans ?_).trans (P.lam_unlam _ _ _ hv)
    exact congrArg (P.lam _)
      (eu.trans ((M.foldedChild_fst P S W I A B src h Pm I' c hc).trans (ek.trans ev.symm)))

/-- The induction step: under the induction hypotheses, the first component of the fold at the
node is the node. -/
theorem recFold_sup_IH :
    M.subTm (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc) (W.supHom I A B src h))
        (M.recFoldFst P S W I A B src h Pm c hc) =
      M.subTm (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc) (W.supHom I A B src h))
        (M.q (W.W I A B src h)) := by
  have e : C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
      (C.comp (M.foldedArgs P S W I A B src h Pm c hc)
        (C.comp (M.fstArgs P S W I A B src h Pm) (W.supHom I A B src h))) =
      C.comp (M.forgetHyps P S W I A B src h Pm I' c hc) (W.supHom I A B src h) := by
    rw [← C.assoc (M.foldedArgs P S W I A B src h Pm c hc), ← C.assoc, M.foldedArgsFst]
  rw [M.subTm_comp, M.fst_recFold_sup, ← M.subTm_comp, e]

theorem tp_recFoldFst :
    M.tp (M.recFoldFst P S W I A B src h Pm c hc) =
      M.subTy (M.p (W.W I A B src h)) (W.W I A B src h) := by
  rw [recFoldFst, tp_fstAt]

include I' in
/-- **The first component of the fold is the generic element**, by `InductiveF.ind` and equality
reflection. -/
theorem recFoldFst_eq :
    M.recFoldFst P S W I A B src h Pm c hc = M.q (W.W I A B src h) := by
  have hr : M.tp (M.subTm (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
      (W.supHom I A B src h)) (M.q (W.W I A B src h))) =
      M.subTy (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc) (W.supHom I A B src h))
        (M.subTy (M.p (W.W I A B src h)) (W.W I A B src h)) := by
    rw [M.tp_subTm, M.tp_q]
  have hm : M.tp (I'.refl (M.subTy (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc)
        (W.supHom I A B src h)) (M.subTy (M.p (W.W I A B src h)) (W.W I A B src h)))
        (M.subTm (C.comp (M.forgetHyps P S W I A B src h Pm I' c hc) (W.supHom I A B src h))
          (M.q (W.W I A B src h)))) =
      M.subTy (C.comp (M.p _) (W.supHom I A B src h))
        (M.recFoldFstEq P S W I A B src h Pm I' c hc) := by
    rw [I'.tp_refl _ _ hr, I'.subTy_Id, M.recFold_sup_IH]
  exact I'.eq_of_id (M.subTy (M.p (W.W I A B src h)) (W.W I A B src h)) _ _
    (W.ind I A B src h _ _ hm) (M.tp_recFoldFst P S W I A B src h Pm c hc) (M.tp_q _)
    (W.tp_ind I A B src h _ _ hm)

end Ind

/-! ## The dependent recursor -/

section Rec

variable (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
  (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm)

/-- **The dependent recursor of an inductive family**: the second component of the fold, over
`ext (ext Γ I) (W I A B src)`. -/
def dependentRec : M.Tm k (M.ext (M.ext Γ I) (W.W I A B src h)) :=
  S.snd _ _ (M.recFold P S W I A B src h Pm c hc)
    ((M.tp_recFold_X P S W I A B src h Pm c hc).trans (S.subTy_Sig _ _ _))

/-- **The recursor has the motive as its type**, since the first component of the fold is the
generic element. -/
theorem tp_dependentRec (I' : M.ExtIdAll) : M.tp (M.dependentRec P S W I A B src h Pm c hc) = Pm := by
  refine (S.tp_snd _ _ _ _).trans ?_
  rw [← M.subTy_comp]
  refine (congrArg (fun σ => M.subTy σ Pm) ?_).trans (M.subTy_id Pm)
  apply M.hom_ext
  · rw [C.assoc, M.wk_p, ← C.assoc, M.sec_p, C.id_comp]
  · rw [M.subTm_comp, M.wk_q, M.sec_q, M.subTm_id]
    exact M.recFoldFst_eq P S W I A B src h Pm I' c hc

/-- **The first components of the folded children are the children.** -/
theorem foldedArgs_fstArgs (I' : M.ExtIdAll) :
    C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.fstArgs P S W I A B src h Pm) =
      C.id (M.argCtx P I A B src h (W.W I A B src h)) := by
  have hrefl : M.tp (I'.refl (M.subTy (M.p (W.W I A B src h)) (W.W I A B src h))
      (M.q (W.W I A B src h))) = M.recFoldFstEq P S W I A B src h Pm I' c hc := by
    rw [I'.tp_refl _ _ (M.tp_q _)]
    exact congrArg (fun t => I'.Id _ t _) (M.recFoldFst_eq P S W I A B src h Pm I' c hc).symm
  have hh : M.tp (P.lam (M.positionTy P I A B src h (W.W I A B src h))
      (M.subTm (M.childHom P I A B src h (W.W I A B src h))
        (I'.refl (M.subTy (M.p (W.W I A B src h)) (W.W I A B src h)) (M.q (W.W I A B src h))))) =
      M.recFoldFstHyps P S W I A B src h Pm I' c hc := by
    rw [P.tp_lam, M.tp_subTm, hrefl]
    rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : C.Hom (M.argCtx P I A B src h (W.W I A B src h))
      (M.ext (M.argCtx P I A B src h (W.W I A B src h)) (M.recFoldFstHyps P S W I A B src h Pm I' c hc)),
      C.comp σ (M.forgetHyps P S W I A B src h Pm I' c hc) = C.id _ := ⟨M.sec _ hh, M.sec_p _ _⟩
  rw [← C.id_comp (C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.fstArgs P S W I A B src h Pm)),
    ← hσ, C.assoc, M.foldedArgsFst P S W I A B src h Pm I' c hc]

/-- `ι` of the second component: after the constructor, the recursor is the case at the folded
children. -/
theorem dependentRec_sup :
    M.subTm (W.supHom I A B src h) (M.dependentRec P S W I A B src h Pm c hc) =
      M.subTm (C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.caseArgs P S W I A B src h Pm)) c := by
  have hA : M.tp (M.subTm (W.supHom I A B src h) (M.recFold P S W I A B src h Pm c hc)) =
      M.subTy (C.comp (W.supHom I A B src h) (M.p (W.W I A B src h)))
        (M.pairFamily P S W I A B src h Pm) := by
    rw [M.tp_subTm, M.tp_recFold_X]
    exact (M.subTy_comp _ _ _).symm
  have h1 : M.tp (M.subTm (M.foldedArgs P S W I A B src h Pm c hc)
      (M.recAlgebra P S W I A B src h Pm c hc)) =
      M.subTy (C.comp (M.foldedArgs P S W I A B src h Pm c hc)
        (C.comp (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) (M.p A)))
        (M.pairFamily P S W I A B src h Pm) := by
    rw [M.tp_subTm, M.tp_recAlgebra]
    exact (M.subTy_comp _ _ _).symm
  have eσ : C.comp (W.supHom I A B src h) (M.p (W.W I A B src h)) =
      C.comp (M.foldedArgs P S W I A B src h Pm c hc)
        (C.comp (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) (M.p A)) := by
    rw [W.supHom_p, ← C.assoc, foldedArgs, M.p_pair]
  have e : M.dependentRec P S W I A B src h Pm c hc =
      sndAt (M.p (W.W I A B src h)) (M.recFold P S W I A B src h Pm c hc)
        (M.tp_recFold_X P S W I A B src h Pm c hc) := rfl
  rw [e, subTm_sndAt (W.supHom I A B src h) (M.p (W.W I A B src h)) _ _ hA,
    sndAt_congr eσ (M.supHom_recFold P S W I A B src h Pm c hc) hA h1,
    ← subTm_sndAt _ _ _ (M.tp_recAlgebra P S W I A B src h Pm c hc) h1, M.subTm_comp]
  exact congrArg (M.subTm _) (sndAt_pr _ _ _ _ _ _)

theorem foldedArgs_positionTy (I' : M.ExtIdAll) :
    M.subTy (M.foldedArgs P S W I A B src h Pm c hc)
        (M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h))) =
      M.positionTy P I A B src h (W.W I A B src h) := by
  rw [← M.subTy_comp, M.foldedArgs_fstArgs P S W I A B src h Pm c hc I', M.subTy_id]

/-- The positions along the folded children. -/
theorem wk_foldedArgs_pos (I' : M.ExtIdAll) :
    C.comp (M.wk (M.foldedArgs P S W I A B src h Pm c hc)
        (M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h))))
        (C.comp (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
          (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)) =
      C.comp (M.reext (M.foldedArgs_positionTy P S W I A B src h Pm c hc I'))
        (M.wk (M.p (M.childrenTy P I A B src h (W.W I A B src h))) B) := by
  apply M.hom_ext
  · simp only [C.assoc, M.wk_p, wk_p_assoc, reext_p_assoc]
    rw [foldedArgs, M.p_pair]
  · simp only [M.subTm_comp, M.wk_q, M.reext_q]

/-- The `b`-th folded child at the folded children, over the positions of the family. -/
abbrev foldedChild' (I' : M.ExtIdAll) : C.Hom (M.ext (M.argCtx P I A B src h (W.W I A B src h))
      (M.positionTy P I A B src h (W.W I A B src h)))
    (M.ext (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
      (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm))) :=
  C.comp (M.reext (M.foldedArgs_positionTy P S W I A B src h Pm c hc I').symm)
    (C.comp (M.wk (M.foldedArgs P S W I A B src h Pm c hc)
      (M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h))))
      (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm)))

theorem foldedChild'_τ (I' : M.ExtIdAll) :
    C.comp (M.foldedChild' P S W I A B src h Pm c hc I') (M.pairChildIndex P S W I A B src h Pm) =
      C.comp (M.childHom P I A B src h (W.W I A B src h)) (M.p (W.W I A B src h)) := by
  have e := M.wk_foldedArgs_pos P S W I A B src h Pm c hc I'
  simp only [foldedChild', pairChildIndex, C.assoc, childHom, M.p_pair]
  rw [← C.assoc (M.wk _ _) (M.reext _), ← C.assoc (C.comp (M.wk _ _) (M.reext _)), ← C.assoc,
    C.assoc (M.wk _ _), e, ← C.assoc, reext_comp, M.reext_rfl, C.id_comp]

theorem foldedChild'_child (I' : M.ExtIdAll) :
    M.subTm (M.foldedChild' P S W I A B src h Pm c hc I')
        (M.child P I A B src h (M.pairFamily P S W I A B src h Pm)) =
      M.subTm (M.childHom P I A B src h (W.W I A B src h))
        (M.recFold P S W I A B src h Pm c hc) := by
  have h' : M.tp (M.q (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) =
      P.Pi (M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h)))
        (M.subTy (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
          (M.subTy (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)
            (M.subTy (M.childIndexHom I A B src h) (M.pairFamily P S W I A B src h Pm)))) :=
    (M.tp_q_childrenTy P I A B src h _).trans (M.pi_reext P _ _).symm
  have h'' : M.tp (M.subTm (M.foldedArgs P S W I A B src h Pm c hc)
      (M.q (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm)))) =
      P.Pi (M.subTy (M.foldedArgs P S W I A B src h Pm c hc)
          (M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h))))
        (M.subTy (M.wk (M.foldedArgs P S W I A B src h Pm c hc)
            (M.subTy (M.fstArgs P S W I A B src h Pm)
              (M.positionTy P I A B src h (W.W I A B src h))))
          (M.subTy (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
            (M.subTy (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)
              (M.subTy (M.childIndexHom I A B src h) (M.pairFamily P S W I A B src h Pm))))) := by
    rw [M.tp_subTm, h', P.subTy_Pi]
  have hf : M.subTm (M.foldedArgs P S W I A B src h Pm c hc)
      (M.q (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) =
      P.lam (M.positionTy P I A B src h (W.W I A B src h))
        (M.subTm (M.childHom P I A B src h (W.W I A B src h))
          (M.recFold P S W I A B src h Pm c hc)) := by
    rw [foldedArgs, M.q_pair]
  have eB : M.subTy (M.wk (M.foldedArgs P S W I A B src h Pm c hc)
        (M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h))))
        (M.subTy (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
          (M.subTy (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)
            (M.subTy (M.childIndexHom I A B src h) (M.pairFamily P S W I A B src h Pm)))) =
      M.subTy (M.reext (M.foldedArgs_positionTy P S W I A B src h Pm c hc I'))
        (M.tp (M.subTm (M.childHom P I A B src h (W.W I A B src h))
          (M.recFold P S W I A B src h Pm c hc))) := by
    rw [M.tp_subTm, M.tp_recFold_X]
    simp only [← M.subTy_comp]
    have e := M.wk_foldedArgs_pos P S W I A B src h Pm c hc I'
    rw [childHom, M.p_pair]
    congr 1
    rw [← C.assoc (M.reext _) (M.wk _ _), ← C.assoc (M.wk _ _), e, C.assoc]
  have ec : M.subTm (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
      (M.child P I A B src h (M.pairFamily P S W I A B src h Pm)) =
      P.unlam _ _ (M.q (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) h' :=
    (M.unlam_reext P (M.subTy_fstArgs_positionTy P S W I A B src h Pm) rfl _ h'
      (M.tp_q_childrenTy P I A B src h _)).symm
  rw [foldedChild', M.subTm_comp, M.subTm_comp, ec, P.subTm_unlam _ _ _ _ _ h'',
    M.unlam_eq_reext P (M.foldedArgs_positionTy P S W I A B src h Pm c hc I') _ _ hf _ eB h'',
    ← M.subTm_comp, reext_comp, M.subTm_reext_self]

/-- The folded induction hypotheses are `λ b, rec (g b)`. -/
theorem foldedArgs_IH (I' : M.ExtIdAll) :
    M.subTm (M.foldedArgs P S W I A B src h Pm c hc) (M.childrenSnd P S W I A B src h Pm) =
      P.lam (M.positionTy P I A B src h (W.W I A B src h))
        (M.subTm (M.childHom P I A B src h (W.W I A B src h))
          (M.dependentRec P S W I A B src h Pm c hc)) := by
  have hs : M.tp (M.subTm (M.foldedChild' P S W I A B src h Pm c hc I')
      (M.child P I A B src h (M.pairFamily P S W I A B src h Pm))) =
      M.subTy (C.comp (M.foldedChild' P S W I A B src h Pm c hc I') (M.pairChildIndex P S W I A B src h Pm))
        (M.pairFamily P S W I A B src h Pm) := by
    rw [M.tp_subTm, M.tp_child]
    exact (M.subTy_comp _ _ _).symm
  have hs2 : M.tp (M.subTm (M.childHom P I A B src h (W.W I A B src h))
      (M.recFold P S W I A B src h Pm c hc)) =
      M.subTy (C.comp (M.childHom P I A B src h (W.W I A B src h)) (M.p (W.W I A B src h)))
        (M.pairFamily P S W I A B src h Pm) := by
    rw [M.tp_subTm, M.tp_recFold_X]
    exact (M.subTy_comp _ _ _).symm
  have e : M.childSnd P S W I A B src h Pm =
      sndAt (M.pairChildIndex P S W I A B src h Pm)
        (M.child P I A B src h (M.pairFamily P S W I A B src h Pm)) (M.tp_child P I A B src h _) :=
    rfl
  have eb : M.subTm (M.foldedChild' P S W I A B src h Pm c hc I') (M.childSnd P S W I A B src h Pm) =
      M.subTm (M.childHom P I A B src h (W.W I A B src h))
        (M.dependentRec P S W I A B src h Pm c hc) := by
    rw [e, subTm_sndAt _ _ _ _ hs,
      sndAt_congr (M.foldedChild'_τ P S W I A B src h Pm c hc I')
        (M.foldedChild'_child P S W I A B src h Pm c hc I') hs hs2,
      ← subTm_sndAt _ _ _ (M.tp_recFold_X P S W I A B src h Pm c hc) hs2]
    rfl
  rw [childrenSnd, P.subTm_lam, ← M.lam_reext_dom P (M.foldedArgs_positionTy P S W I A B src h Pm c hc I').symm,
    childSndAtFst, ← M.subTm_comp, ← M.subTm_comp]
  exact congrArg (P.lam _) ((congrArg (fun σ => M.subTm σ _) (C.assoc _ _ _)).trans eb)

theorem tp_lam_childHom_rec (I' : M.ExtIdAll) :
    M.tp (P.lam (M.positionTy P I A B src h (W.W I A B src h))
        (M.subTm (M.childHom P I A B src h (W.W I A B src h))
          (M.dependentRec P S W I A B src h Pm c hc))) =
      M.subTy (C.id _) (M.inductionHyps P W I A B src h Pm) := by
  rw [P.tp_lam, M.tp_subTm, M.tp_dependentRec P S W I A B src h Pm c hc I', M.subTy_id]

/-- The arguments of the case in the `ι`-rule: the shape, the children and
`λ b, rec (g b)`. -/
def dependentRecArgs (I' : M.ExtIdAll) :
    C.Hom (M.argCtx P I A B src h (W.W I A B src h))
      (M.ext (M.argCtx P I A B src h (W.W I A B src h)) (M.inductionHyps P W I A B src h Pm)) :=
  M.pair (C.id _) (P.lam (M.positionTy P I A B src h (W.W I A B src h))
    (M.subTm (M.childHom P I A B src h (W.W I A B src h)) (M.dependentRec P S W I A B src h Pm c hc)))
    (M.tp_lam_childHom_rec P S W I A B src h Pm c hc I')

theorem foldedArgs_arg (I' : M.ExtIdAll) :
    C.comp (M.foldedArgs P S W I A B src h Pm c hc) (M.caseArgs P S W I A B src h Pm) =
      M.dependentRecArgs P S W I A B src h Pm c hc I' := by
  apply M.hom_ext
  · rw [C.assoc, caseArgs, M.p_pair, M.foldedArgs_fstArgs P S W I A B src h Pm c hc I', dependentRecArgs,
      M.p_pair]
  · rw [M.subTm_comp, caseArgs, M.q_pair, dependentRecArgs, M.q_pair]
    exact M.foldedArgs_IH P S W I A B src h Pm c hc I'

/-- **`ι` for the dependent recursor of an inductive family**:
`rec (sup a g) = c a g (λ b, rec (g b))`, at every index. -/
theorem dependentRec_ι (I' : M.ExtIdAll) :
    M.subTm (W.supHom I A B src h) (M.dependentRec P S W I A B src h Pm c hc) =
      M.subTm (M.dependentRecArgs P S W I A B src h Pm c hc I') c := by
  rw [M.dependentRec_sup, M.foldedArgs_arg P S W I A B src h Pm c hc I']

end Rec

end CwF

end

end Cwf
