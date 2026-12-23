/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.InductiveFamily
import Accessibility.Projections

/-!
# The recursor of an inductive family from its fold: the algebra

Let `W` be an inductive family and `Pm` a motive that depends on the elements of `W`. The recursor into `Pm` is obtained from
the fold into the family `pairFamily` of the pairs of an element `w` and a term of `Pm w`. Its algebra `recAlgebra` sends the
folded children to the node of their first components, together with the value of the case at the second components.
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

/-- The `Σ`-family `Σ (w : W I A B src), Pm w` over `ext Γ I`. -/
abbrev pairFamily : M.Ty (max 1 (max (max 1 (max ℓA ℓB)) k)) (M.ext Γ I) :=
  S.Sig (W.W I A B src h) Pm

/-- The projection of the positions of the argument context of `pairFamily` to `ext Γ I` (the index
of the child). -/
abbrev pairChildIndex : C.Hom (M.ext (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
    (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm))) (M.ext Γ I) :=
  C.comp (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B)
    (M.childIndexHom I A B src h)

theorem tp_child_pairFamily :
    M.tp (M.child P I A B src h (M.pairFamily P S W I A B src h Pm)) =
      S.Sig (M.subTy (M.pairChildIndex P S W I A B src h Pm) (W.W I A B src h))
        (M.subTy (M.wk (M.pairChildIndex P S W I A B src h Pm) (W.W I A B src h)) Pm) :=
  (M.tp_child P I A B src h _).trans (S.subTy_Sig _ _ _)

/-- The first component of the generic child, over the positions. -/
def childFst : M.Tm (max 1 (max ℓA ℓB))
    (M.ext (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
      (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm))) :=
  S.fst _ _ (M.child P I A B src h _) (M.tp_child_pairFamily P S W I A B src h Pm)

theorem tp_childFst :
    M.tp (M.childFst P S W I A B src h Pm) =
      M.subTy (M.pairChildIndex P S W I A B src h Pm) (W.W I A B src h) :=
  S.tp_fst _ _ _ _

/-- The children's first components, `λ b, fst (g' b)`. -/
def childrenFst : M.Tm (Level.imax ℓB (max 1 (max ℓA ℓB)))
    (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  P.lam _ (M.childFst P S W I A B src h Pm)

theorem tp_childrenFst :
    M.tp (M.childrenFst P S W I A B src h Pm) =
      M.subTy (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
        (M.childrenTy P I A B src h (W.W I A B src h)) := by
  rw [childrenFst, P.tp_lam, M.tp_childFst]
  exact ((P.subTy_Pi _ _ _).trans (congrArg (P.Pi _) (M.subTy_comp _ _ _).symm)).symm

/-- **The first components of the children**: from the argument context of the `Σ`-family to
that of the family, keeping the shape. -/
def fstArgs : C.Hom (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
    (M.argCtx P I A B src h (W.W I A B src h)) :=
  M.pair (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
    (M.childrenFst P S W I A B src h Pm) (M.tp_childrenFst P S W I A B src h Pm)

/-- `fstArgs` commutes with the projections to `ext (ext Γ I) A`. -/
theorem fstArgs_argP :
    C.comp (M.fstArgs P S W I A B src h Pm) (M.p (M.childrenTy P I A B src h (W.W I A B src h))) =
      M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  M.p_pair _ _ _

/-- The positions of the argument context of the family, substituted along `fstArgs`, are those
of the argument context of the `Σ`-family. -/
theorem subTy_fstArgs_positionTy :
    M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h)) =
      M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm) := by
  rw [positionTy, positionTy, ← M.subTy_comp, M.fstArgs_argP]

theorem wk_fstArgs_posHom :
    C.comp (M.wk (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h)))
        (M.wk (M.p (M.childrenTy P I A B src h (W.W I A B src h))) B) =
      C.comp (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
        (M.wk (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) B) := by
  apply M.hom_ext
  · rw [C.assoc, M.wk_p, wk_p_assoc, M.fstArgs_argP, C.assoc, M.wk_p, reext_p_assoc]
  · rw [M.subTm_comp, M.wk_q, M.wk_q, M.subTm_comp, M.wk_q, M.reext_q]

/-- The generic child of the argument context of the family, along `fstArgs`, is the first
component of the generic child of the argument context of the `Σ`-family. -/
theorem wk_fstArgs_childHom :
    C.comp (M.wk (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h)))
        (M.childHom P I A B src h (W.W I A B src h)) =
      C.comp (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
        (C.comp (M.sec (M.childFst P S W I A B src h Pm)
          (M.tp_childFst P S W I A B src h Pm))
          (M.wk (M.pairChildIndex P S W I A B src h Pm) (W.W I A B src h))) := by
  apply M.hom_ext
  · rw [C.assoc, childHom, M.p_pair, ← C.assoc, M.wk_fstArgs_posHom, C.assoc, C.assoc, C.assoc,
      M.wk_p, ← C.assoc (M.sec _ _), M.sec_p, C.id_comp]
  · rw [M.subTm_comp, childHom, M.q_pair, M.subTm_comp, M.subTm_comp, M.wk_q, M.sec_q, child,
      P.subTm_unlam _ _ _ _ _ (by rw [M.tp_subTm, M.tp_q_childrenTy, P.subTy_Pi])]
    refine M.unlam_eq_reext P _ _ _ (M.q_pair _ _ _) _ ?_ _
    rw [M.tp_childFst, ← M.subTy_comp (M.wk _ _) (M.wk _ _),
      ← M.subTy_comp (C.comp (M.wk _ _) (M.wk _ _)) (M.childIndexHom _ _ _ _ _), M.wk_fstArgs_posHom,
      ← M.subTy_comp (M.reext _) (C.comp _ _), C.assoc]

/-! ## The induction hypotheses and the algebra -/

/-- The type of the induction hypotheses, `Π (b : B a), Pm (g b)`. -/
abbrev inductionHyps : M.Ty (Level.imax ℓB k) (M.argCtx P I A B src h (W.W I A B src h)) :=
  P.Pi (M.positionTy P I A B src h (W.W I A B src h))
    (M.subTy (M.childHom P I A B src h (W.W I A B src h)) Pm)

/-- The second component of the generic child, over the positions. -/
def childSnd : M.Tm k (M.ext (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
    (M.positionTy P I A B src h (M.pairFamily P S W I A B src h Pm))) :=
  S.snd _ _ (M.child P I A B src h _) (M.tp_child_pairFamily P S W I A B src h Pm)

/-- The second component of the generic child, over the positions along `fstArgs`. -/
def childSndAtFst : M.Tm k (M.ext (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
    (M.subTy (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h)))) :=
  M.subTm (M.reext (M.subTy_fstArgs_positionTy P S W I A B src h Pm))
    (M.childSnd P S W I A B src h Pm)

theorem tp_childSndAtFst :
    M.tp (M.childSndAtFst P S W I A B src h Pm) =
      M.subTy (M.wk (M.fstArgs P S W I A B src h Pm) (M.positionTy P I A B src h (W.W I A B src h)))
        (M.subTy (M.childHom P I A B src h (W.W I A B src h)) Pm) := by
  rw [childSndAtFst, M.tp_subTm, childSnd, S.tp_snd, ← M.subTy_comp (M.sec _ _),
    ← M.subTy_comp (M.reext _), ← M.subTy_comp (M.wk _ _), M.wk_fstArgs_childHom]
  rfl

/-- **The induction hypotheses** `λ b, snd (g' b)`. -/
def childrenSnd : M.Tm (Level.imax ℓB k) (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  P.lam _ (M.childSndAtFst P S W I A B src h Pm)

theorem tp_childrenSnd :
    M.tp (M.childrenSnd P S W I A B src h Pm) =
      M.subTy (M.fstArgs P S W I A B src h Pm) (M.inductionHyps P W I A B src h Pm) := by
  rw [childrenSnd, P.tp_lam, M.tp_childSndAtFst]
  exact (P.subTy_Pi _ _ _).symm

/-- The shape, the first components of the children and the induction hypotheses. -/
def caseArgs : C.Hom (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm))
    (M.ext (M.argCtx P I A B src h (W.W I A B src h)) (M.inductionHyps P W I A B src h Pm)) :=
  M.pair (M.fstArgs P S W I A B src h Pm) (M.childrenSnd P S W I A B src h Pm)
    (M.tp_childrenSnd P S W I A B src h Pm)

/-- The node `sup a (λ b, fst (g' b))`. -/
def pairNode : M.Tm (max 1 (max ℓA ℓB)) (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  M.subTm (C.comp (M.fstArgs P S W I A B src h Pm) (W.supHom I A B src h))
    (M.q (W.W I A B src h))

theorem tp_pairNode :
    M.tp (M.pairNode P S W I A B src h Pm) =
      M.subTy (C.comp (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) (M.p A))
        (W.W I A B src h) := by
  rw [pairNode, M.tp_subTm, M.tp_q, ← M.subTy_comp, C.assoc, W.supHom_p, ← C.assoc,
    M.fstArgs_argP]

theorem sec_pairNode :
    C.comp (M.sec (M.pairNode P S W I A B src h Pm) (M.tp_pairNode P S W I A B src h Pm))
        (M.wk (C.comp (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) (M.p A))
          (W.W I A B src h)) =
      C.comp (M.fstArgs P S W I A B src h Pm) (W.supHom I A B src h) := by
  apply M.hom_ext
  · rw [C.assoc, M.wk_p, ← C.assoc, M.sec_p, C.id_comp, C.assoc, W.supHom_p, ← C.assoc,
      M.fstArgs_argP]
  · rw [M.subTm_comp, M.wk_q, M.sec_q]
    rfl

/-- The case applied to the arguments. -/
def caseAtPair (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm))) :
    M.Tm k (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  M.subTm (M.caseArgs P S W I A B src h Pm) c

theorem tp_caseAtPair (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
    (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm) :
    M.tp (M.caseAtPair P S W I A B src h Pm c) =
      M.subTy (M.sec (M.pairNode P S W I A B src h Pm) (M.tp_pairNode P S W I A B src h Pm))
        (M.subTy (M.wk (C.comp (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm)))
          (M.p A)) (W.W I A B src h)) Pm) := by
  rw [caseAtPair, M.tp_subTm, hc, ← M.subTy_comp, ← C.assoc, caseArgs, M.p_pair,
    ← M.subTy_comp (M.sec _ _), M.sec_pairNode]

/-- **The algebra of the recursor of a family.** -/
def recAlgebra (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
    (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm) :
    M.Tm (max 1 (max (max 1 (max ℓA ℓB)) k))
      (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  S.pr _ _ (M.pairNode P S W I A B src h Pm) (M.tp_pairNode P S W I A B src h Pm)
    (M.caseAtPair P S W I A B src h Pm c) (M.tp_caseAtPair P S W I A B src h Pm c hc)

theorem tp_recAlgebra (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
    (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm) :
    M.tp (M.recAlgebra P S W I A B src h Pm c hc) =
      M.subTy (C.comp (M.p (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm))) (M.p A))
        (M.pairFamily P S W I A B src h Pm) := by
  rw [recAlgebra, S.tp_pr, pairFamily, S.subTy_Sig]

/-- `fold` of the algebra: a term of the `Σ`-family over `ext (ext Γ I) (W I A B src)`. -/
def recFold (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
    (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm) :
    M.Tm (max 1 (max (max 1 (max ℓA ℓB)) k)) (M.ext (M.ext Γ I) (W.W I A B src h)) :=
  W.fold I A B src h _ (M.recAlgebra P S W I A B src h Pm c hc)
    (M.tp_recAlgebra P S W I A B src h Pm c hc)

/-! ## The first component of the fold after the constructor -/

section FoldFst

variable (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
  (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm)

theorem tp_recFold_X :
    M.tp (M.recFold P S W I A B src h Pm c hc) =
      M.subTy (M.p (W.W I A B src h)) (M.pairFamily P S W I A B src h Pm) :=
  W.tp_fold _ _ _ _ _ _ _ _

theorem tp_lam_childHom_recFold :
    M.tp (P.lam (M.positionTy P I A B src h (W.W I A B src h))
        (M.subTm (M.childHom P I A B src h (W.W I A B src h))
          (M.recFold P S W I A B src h Pm c hc))) =
      M.subTy (M.p (M.childrenTy P I A B src h (W.W I A B src h)))
        (M.childrenTy P I A B src h (M.pairFamily P S W I A B src h Pm)) := by
  rw [P.tp_lam, M.tp_subTm, M.tp_recFold_X, ← M.subTy_comp (M.childHom _ _ _ _ _ _ _),
    childHom, M.p_pair]
  exact ((P.subTy_Pi _ _ _).trans (congrArg (P.Pi _) (M.subTy_comp _ _ _).symm)).symm

/-- The folded children: from the argument context of the family to that of the `Σ`-family. -/
def foldedArgs : C.Hom (M.argCtx P I A B src h (W.W I A B src h))
    (M.argCtx P I A B src h (M.pairFamily P S W I A B src h Pm)) :=
  M.pair (M.p (M.childrenTy P I A B src h (W.W I A B src h)))
    (P.lam (M.positionTy P I A B src h (W.W I A B src h))
      (M.subTm (M.childHom P I A B src h (W.W I A B src h))
        (M.recFold P S W I A B src h Pm c hc)))
    (M.tp_lam_childHom_recFold P S W I A B src h Pm c hc)

/-- `ι` of the fold: after the constructor, the algebra at the folded children. -/
theorem supHom_recFold :
    M.subTm (W.supHom I A B src h) (M.recFold P S W I A B src h Pm c hc) =
      M.subTm (M.foldedArgs P S W I A B src h Pm c hc) (M.recAlgebra P S W I A B src h Pm c hc) :=
  W.fold_sup _ _ _ _ _ _ _ _ _

/-- The first component of the fold, over `ext (ext Γ I) (W I A B src)`. -/
def recFoldFst : M.Tm (max 1 (max ℓA ℓB)) (M.ext (M.ext Γ I) (W.W I A B src h)) :=
  fstAt (M.p (W.W I A B src h)) (M.recFold P S W I A B src h Pm c hc)
    (M.tp_recFold_X P S W I A B src h Pm c hc)

/-- **The first component of the fold after the constructor** is the constructor at the first
components of the folded children. -/
theorem fst_recFold_sup :
    M.subTm (W.supHom I A B src h) (M.recFoldFst P S W I A B src h Pm c hc) =
      M.subTm (C.comp (M.foldedArgs P S W I A B src h Pm c hc)
        (C.comp (M.fstArgs P S W I A B src h Pm) (W.supHom I A B src h)))
        (M.q (W.W I A B src h)) := by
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
  rw [recFoldFst, subTm_fstAt (W.supHom I A B src h) (M.p (W.W I A B src h)) _ _ hA,
    fstAt_congr eσ (M.supHom_recFold P S W I A B src h Pm c hc) hA h1,
    ← subTm_fstAt _ _ _ (M.tp_recAlgebra P S W I A B src h Pm c hc) h1, M.subTm_comp]
  exact congrArg (M.subTm _) (fstAt_pr _ _ _ _ _ _)

end FoldFst

/-! ## The induction hypothesis of `fst (fold w) = w`, reflected -/

section Ind

variable (I' : M.ExtIdAll) (c : M.Tm k (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.inductionHyps P W I A B src h Pm)))
  (hc : M.tp c = M.subTy (C.comp (M.p _) (W.supHom I A B src h)) Pm)

/-- The proposition `fst (fold w) = w` over `ext (ext Γ I) (W I A B src)`. -/
abbrev recFoldFstEq : M.Ty 0 (M.ext (M.ext Γ I) (W.W I A B src h)) :=
  I'.Id (M.subTy (M.p (W.W I A B src h)) (W.W I A B src h))
    (M.recFoldFst P S W I A B src h Pm c hc) (M.q (W.W I A B src h))

/-- The induction hypotheses of `recFoldFstEq`. -/
abbrev recFoldFstHyps : M.Ty 0 (M.argCtx P I A B src h (W.W I A B src h)) :=
  P.piProp (M.positionTy P I A B src h (W.W I A B src h))
    (M.subTy (M.childHom P I A B src h (W.W I A B src h)) (M.recFoldFstEq P S W I A B src h Pm I' c hc))

/-- The projection forgetting the induction hypotheses. -/
abbrev forgetHyps : C.Hom (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.recFoldFstHyps P S W I A B src h Pm I' c hc)) (M.argCtx P I A B src h (W.W I A B src h)) :=
  M.p (M.recFoldFstHyps P S W I A B src h Pm I' c hc)

/-- The `b`-th child of the generic node, under the induction hypotheses. -/
abbrev childUnderHyps₀ : C.Hom (M.ext (M.ext (M.argCtx P I A B src h (W.W I A B src h))
    (M.recFoldFstHyps P S W I A B src h Pm I' c hc))
    (M.subTy (M.forgetHyps P S W I A B src h Pm I' c hc) (M.positionTy P I A B src h (W.W I A B src h))))
    (M.ext (M.ext Γ I) (W.W I A B src h)) :=
  C.comp (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc) (M.positionTy P I A B src h (W.W I A B src h)))
    (M.childHom P I A B src h (W.W I A B src h))

/-- **The induction hypothesis, reflected**: at every child, the first component of the fold is
the child. -/
theorem childrenSnd_reflect :
    M.subTm (M.childUnderHyps₀ P S W I A B src h Pm I' c hc) (M.recFoldFst P S W I A B src h Pm c hc) =
      M.subTm (M.childUnderHyps₀ P S W I A B src h Pm I' c hc) (M.q (W.W I A B src h)) := by
  have hq : M.tp (M.q (M.recFoldFstHyps P S W I A B src h Pm I' c hc)) =
      P.Pi (M.subTy (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
        (M.subTy (M.wk (M.forgetHyps P S W I A B src h Pm I' c hc)
          (M.positionTy P I A B src h (W.W I A B src h)))
          (M.subTy (M.childHom P I A B src h (W.W I A B src h))
            (M.recFoldFstEq P S W I A B src h Pm I' c hc))) := by
    rw [M.tp_q]
    exact P.subTy_Pi _ _ _
  refine I'.eq_of_id (M.subTy (M.childUnderHyps₀ P S W I A B src h Pm I' c hc)
    (M.subTy (M.p (W.W I A B src h)) (W.W I A B src h))) _ _ (P.unlam _ _ (M.q _) hq) ?_ ?_ ?_
  · rw [M.tp_subTm, recFoldFst, tp_fstAt]
  · rw [M.tp_subTm, M.tp_q]
  · refine (P.tp_unlam _ _ _ _).trans ?_
    rw [← M.subTy_comp (M.wk _ _), I'.subTy_Id]

end Ind

end CwF

end

end Cwf
