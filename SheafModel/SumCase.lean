/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GluedInjection

/-!
# The case analysis of the sum code

An element of the sum code is, at the members of a cover, the left or the right injection of an element (`caseDescent`): its
Boolean is locally constant.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K]

variable {Γ : Ctx (BasePreorder.lift K)} {Goal : Prop} (hJ : Topology.PointedCollapsing K Goal)

/-- **Where the Boolean of `z` is `true`, `z` is the left injection of `caseX`.** -/
theorem caseInl_R {p q : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ)
    (h : (BasePreorder.lift K).le q p) (eF : (setoidPresheafOf (boolTy K)).R h (sumF z) (boolNum K q.down true)) :
    (ElDescent (sumGeneric K Γ)).R ((Γ2 Γ).res_R h δ) z (inlDescent hJ (caseX z h eF)) := by
  have bq := boolElSub_R (Δ := Γ2 Γ) (b := sumBool z)
    (b' := (boolElΓ K (Γ2 Γ) true).V q ((Γ2 Γ).res h δ)) ((Γ2 Γ).res_R h δ) eF
  have rε : (Γ3 K Γ).R h ⟨δ, sumBool z⟩ (trueCtx ((Γ2 Γ).res h δ)) := ⟨(Γ2 Γ).res_R h δ, bq⟩
  have P₁ : Ty.PiR _ _ rε (sumFun₁ z) (inlFun (caseX z h eF)) := by
    intro s h' ε' r' a
    have i₁ : (ElCode (Tm.descentCode (sumI K Γ true))).R r' (trueRefl ((Γ2 Γ).res h δ))
        ((ElDescent.descentIdIso _ _ _).inv s ε' ((ElDescent.descentIdIso _ _ _).to s ε' a)) :=
      (ElDescent.descentIdIso _ _ _).inv_R r' trivial
    have i₂ : (ElCode (Tm.descentCode (sumI K Γ true))).R ((Γ3 K Γ).R_refl s ε')
        ((ElDescent.descentIdIso _ _ _).inv s ε' ((ElDescent.descentIdIso _ _ _).to s ε' a)) a :=
      (ElDescent.descentIdIso _ _ _).inv_to s ε' a
    have ra := (ElCode (Tm.descentCode (sumI K Γ true))).R_trans i₁ i₂
    have n : (ElDescent (sumX Γ)).R r'.fst (caseX z h eF)
        ((sumFun₁ z).1 s ((BasePreorder.lift K).trans h' h) ε' ((Γ3 K Γ).R_trans rε r') a) :=
      (sumFun₁ z).2 q s h h' _ ε' rε r' (trueRefl _) a ra
    exact (ElDescent (sumX Γ)).R_func n ((ElDescent (sumX Γ)).res_R r'.fst (caseX z h eF))
  have P₂ : Ty.PiR _ _ rε (sumFun₂ z) (inlAbs hJ ((Γ2 Γ).res h δ)) :=
    fun _ _ _ r' a =>
      (Ty.IsSheaf.elDescent _).R_ofEmptyCover hJ.lift.collapse (sumFalse_absurd hJ r' a) _ _ _
  have f₁ : (ElDescent (sumP₁ K Γ)).R rε _ ((ElDescent.descentPiIso _ _).inv q _ (inlFun (caseX z h eF))) :=
    (ElDescent (sumP₁ K Γ)).R_trans ((ElDescent (sumP₁ K Γ)).R_symm ((ElDescent.descentPiIso _ _).inv_to p _ _))
      ((ElDescent.descentPiIso _ _).inv_R rε P₁)
  have f₂ : (ElDescent (sumP₂ K Γ)).R rε _
      ((ElDescent.descentPiIso _ _).inv q _ (inlAbs hJ ((Γ2 Γ).res h δ))) :=
    (ElDescent (sumP₂ K Γ)).R_trans ((ElDescent (sumP₂ K Γ)).R_symm ((ElDescent.descentPiIso _ _).inv_to p _ _))
      ((ElDescent.descentPiIso _ _).inv_R rε P₂)
  have Q : (Ty.sigma (ElDescent (sumP₁ K Γ)) (ElDescent ((sumP₂ K Γ).sub (wk _)))).R rε
      ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to p _
        ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to p δ z).2)
      (inlIn hJ (caseX z h eF)) := ⟨f₁, f₂⟩
  have W : (Ty.sigma (ElDescent (boolΓ K (Γ2 Γ))) (ElDescent (sumPr K Γ))).R ((Γ2 Γ).res_R h δ)
      ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to p δ z) (inlPair hJ (caseX z h eF)) :=
    ⟨bq, (ElDescent (sumPr K Γ)).R_trans
      ((ElDescent (sumPr K Γ)).R_symm ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv_to
        p _ _))
      ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv_R rε Q)⟩
  exact (ElDescent (sumGeneric K Γ)).R_trans
    ((ElDescent (sumGeneric K Γ)).R_symm ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv_to p δ z))
    ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv_R _ W)

/-- **Where the Boolean of `z` is `false`, `z` is the right injection of `caseY`.** -/
theorem caseInr_R {p q : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ)
    (h : (BasePreorder.lift K).le q p) (eF : (setoidPresheafOf (boolTy K)).R h (sumF z) (boolNum K q.down false)) :
    (ElDescent (sumGeneric K Γ)).R ((Γ2 Γ).res_R h δ) z (inrDescent hJ (caseY z h eF)) := by
  have bq := boolElSub_R (Δ := Γ2 Γ) (b := sumBool z)
    (b' := (boolElΓ K (Γ2 Γ) false).V q ((Γ2 Γ).res h δ)) ((Γ2 Γ).res_R h δ) eF
  have rε : (Γ3 K Γ).R h ⟨δ, sumBool z⟩ (falseCtx ((Γ2 Γ).res h δ)) := ⟨(Γ2 Γ).res_R h δ, bq⟩
  have P₁ : Ty.PiR _ _ rε (sumFun₁ z) (inrAbs hJ ((Γ2 Γ).res h δ)) :=
    fun _ _ _ r' a =>
      (Ty.IsSheaf.elDescent _).R_ofEmptyCover hJ.lift.collapse (sumTrue_absurd hJ r' a) _ _ _
  have P₂ : Ty.PiR _ _ rε (sumFun₂ z) (inrFun (caseY z h eF)) := by
    intro s h' ε' r' a
    have i₁ : (ElCode (Tm.descentCode (sumI K Γ false))).R r' (falseRefl ((Γ2 Γ).res h δ))
        ((ElDescent.descentIdIso _ _ _).inv s ε' ((ElDescent.descentIdIso _ _ _).to s ε' a)) :=
      (ElDescent.descentIdIso _ _ _).inv_R r' trivial
    have i₂ : (ElCode (Tm.descentCode (sumI K Γ false))).R ((Γ3 K Γ).R_refl s ε')
        ((ElDescent.descentIdIso _ _ _).inv s ε' ((ElDescent.descentIdIso _ _ _).to s ε' a)) a :=
      (ElDescent.descentIdIso _ _ _).inv_to s ε' a
    have ra := (ElCode (Tm.descentCode (sumI K Γ false))).R_trans i₁ i₂
    have n : (ElDescent (sumY Γ)).R r'.fst (caseY z h eF)
        ((sumFun₂ z).1 s ((BasePreorder.lift K).trans h' h) ε' ((Γ3 K Γ).R_trans rε r') a) :=
      (sumFun₂ z).2 q s h h' _ ε' rε r' (falseRefl _) a ra
    exact (ElDescent (sumY Γ)).R_func n ((ElDescent (sumY Γ)).res_R r'.fst (caseY z h eF))
  have f₁ : (ElDescent (sumP₁ K Γ)).R rε _
      ((ElDescent.descentPiIso _ _).inv q _ (inrAbs hJ ((Γ2 Γ).res h δ))) :=
    (ElDescent (sumP₁ K Γ)).R_trans ((ElDescent (sumP₁ K Γ)).R_symm ((ElDescent.descentPiIso _ _).inv_to p _ _))
      ((ElDescent.descentPiIso _ _).inv_R rε P₁)
  have f₂ : (ElDescent (sumP₂ K Γ)).R rε _ ((ElDescent.descentPiIso _ _).inv q _ (inrFun (caseY z h eF))) :=
    (ElDescent (sumP₂ K Γ)).R_trans ((ElDescent (sumP₂ K Γ)).R_symm ((ElDescent.descentPiIso _ _).inv_to p _ _))
      ((ElDescent.descentPiIso _ _).inv_R rε P₂)
  have Q : (Ty.sigma (ElDescent (sumP₁ K Γ)) (ElDescent ((sumP₂ K Γ).sub (wk _)))).R rε
      ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to p _
        ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to p δ z).2)
      (inrIn hJ (caseY z h eF)) := ⟨f₁, f₂⟩
  have W : (Ty.sigma (ElDescent (boolΓ K (Γ2 Γ))) (ElDescent (sumPr K Γ))).R ((Γ2 Γ).res_R h δ)
      ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to p δ z) (inrPair hJ (caseY z h eF)) :=
    ⟨bq, (ElDescent (sumPr K Γ)).R_trans
      ((ElDescent (sumPr K Γ)).R_symm ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv_to
        p _ _))
      ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv_R rε Q)⟩
  exact (ElDescent (sumGeneric K Γ)).R_trans
    ((ElDescent (sumGeneric K Γ)).R_symm ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv_to p δ z))
    ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv_R _ W)

/-- **The local case analysis of the sum code**: a cover on whose members the element is the left
or the right injection of an element. -/
noncomputable def caseDescent {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ) :
    (C : Cover (BasePreorder.lift K) p) × ((q : (BasePreorder.lift K).P) → (h : (BasePreorder.lift K).le q p) → C.C q h →
      PSum {x : (ElDescent (sumX Γ)).V q ((Γ2 Γ).res h δ) //
          (ElDescent (sumGeneric K Γ)).R ((Γ2 Γ).res_R h δ) z (inlDescent hJ x)}
        {y : (ElDescent (sumY Γ)).V q ((Γ2 Γ).res h δ) //
          (ElDescent (sumGeneric K Γ)).R ((Γ2 Γ).res_R h δ) z (inrDescent hJ y)}) :=
  ⟨Cover.lift (sheafCover (Γ := unit K) (γ := ⟨⟩) (sumF z)), fun q h m =>
    match sheaf_mem (Γ := unit K) (γ := ⟨⟩) (sumF z) q.down h ⟨Wit.down m.1, m.2⟩ with
    | ⟨⟨true⟩, eF⟩ => PSum.inl ⟨caseX z h eF, caseInl_R hJ z h eF⟩
    | ⟨⟨false⟩, eF⟩ => PSum.inr ⟨caseY z h eF, caseInr_R hJ z h eF⟩⟩

end SheafModel
