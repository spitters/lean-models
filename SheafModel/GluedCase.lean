/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SumCase

/-!
# The case analysis of the sum of two glued codes

An element of the sum of two glued codes is, at the members of a composite cover, a left or a right injection (`gluedCase`).
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A₁ A₂ : Ty Γ}

/-! ## At a member of the composite cover of an element of a glued sum -/

section Member

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx (BasePreorder.lift K)} {Goal : Prop} (hJ : Topology.PointedCollapsing K Goal)

/-- **At a member where the element of the sum code is a left injection, the element of the glued
sum is the left injection of `gluedZ₁`.** -/
theorem gluedCaseInl_R {p t u : (BasePreorder.lift K).P} (ht : (BasePreorder.lift K).le t p)
    (k : (BasePreorder.lift K).le u t) {γ : Γ.V p} (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (s : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩) (a : (DescentPair Γ).V t (Γ.res ht γ))
    (eF : (Ty.sheafify (DescentPair Γ)).R (Γ.res_R ht γ) (Ty.sheafifyProdIso.inv p γ x)
      (plusUnit _ (plusUnit _ a)))
    (b : (ElDescent (sumGeneric K Γ)).V t ⟨Γ.res ht γ, a⟩)
    (eY : (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R (γ := ⟨γ, Ty.sheafifyProdIso.inv p γ x⟩)
      (γ' := ⟨Γ.res ht γ, plusUnit _ (plusUnit _ a)⟩) ⟨Γ.res_R ht γ, eF⟩ (gluedSumElTo x s)
      (depUnit (Ty.plusDep (ElDescent (sumGeneric K Γ))) (plusUnit _ a)
        (depUnit (ElDescent (sumGeneric K Γ)) a b)))
    (x' : (ElGeneric Γ).V u ⟨Γ.res k (Γ.res ht γ), ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1⟩)
    (hb : (ElDescent (sumGeneric K Γ)).R ((Γ2 Γ).res_R k ⟨Γ.res ht γ, a⟩) b (inlDescent hJ x')) :
    (Ty.sheafDep (ElGeneric Γ)).R
      (edge (Γ.res_R ((BasePreorder.lift K).trans k ht) γ)
        (gluedSum_R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ)
          ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res_R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x)))
      s (gluedInl hJ _ (gluedZ₁ ht k x a eF x')) := by
  have ea := (DescentPair Γ).res_R (Γ.res_R k (Γ.res ht γ)) a
  have e₂ := depUnit_R (Ty.plusDep (ElDescent (sumGeneric K Γ))) (r := Γ.res_R k (Γ.res ht γ))
    (plusUnit_R (r := Γ.res_R k (Γ.res ht γ)) ea)
    (depUnit_R (ElDescent (sumGeneric K Γ)) (r := Γ.res_R k (Γ.res ht γ)) ea hb)
  have e₃ := (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_symm
    (sheafInjLeft_unit (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ) (E := ElDescent (sumGeneric K Γ))
      (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e)
      ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a) x'
      (Ty.sheafifyProdIso.inv_to _ _ (plusUnit _ (plusUnit _ _))))
  have e₄ := sheafInjLeft_R (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e) _
    (res_of_eF ht k x a eF)
    ((Ty.sheafDep (ElGeneric Γ)).res_R
      (γ := ⟨Γ.res k (Γ.res ht γ),
        plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1)⟩)
      (γ' := ⟨Γ.res ((BasePreorder.lift K).trans k ht) γ,
        ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).1⟩)
      ⟨Γ.R_func (Γ.R_trans (Γ.res_R ht γ) (Γ.res_R k _)) (Γ.res_R ((BasePreorder.lift K).trans k ht) γ),
        (res_of_eF ht k x a eF).1⟩
      (depUnit (Ty.plusDep (ElGeneric Γ)) (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1)
        (depUnit (ElGeneric Γ) _ x')))
  have E := (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans eY
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans e₂
      ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans e₃ e₄))
  have I := sheafDepMap_R (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElInv
    (fun _ _ _ _ _ _ e => e) (Γ.res_R ((BasePreorder.lift K).trans k ht) γ)
    (Ty.sheafifyProdIso.inv_R _
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res_R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x)) E
  exact (Ty.sheafDep (ElGeneric Γ)).R_trans ((Ty.sheafDep (ElGeneric Γ)).R_symm (gluedSumElInv_to x s)) I

/-- **At a member where the element of the sum code is a right injection, the element of the
glued sum is the right injection of `gluedZ₂`.** -/
theorem gluedCaseInr_R {p t u : (BasePreorder.lift K).P} (ht : (BasePreorder.lift K).le t p)
    (k : (BasePreorder.lift K).le u t) {γ : Γ.V p} (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (s : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩) (a : (DescentPair Γ).V t (Γ.res ht γ))
    (eF : (Ty.sheafify (DescentPair Γ)).R (Γ.res_R ht γ) (Ty.sheafifyProdIso.inv p γ x)
      (plusUnit _ (plusUnit _ a)))
    (b : (ElDescent (sumGeneric K Γ)).V t ⟨Γ.res ht γ, a⟩)
    (eY : (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R (γ := ⟨γ, Ty.sheafifyProdIso.inv p γ x⟩)
      (γ' := ⟨Γ.res ht γ, plusUnit _ (plusUnit _ a)⟩) ⟨Γ.res_R ht γ, eF⟩ (gluedSumElTo x s)
      (depUnit (Ty.plusDep (ElDescent (sumGeneric K Γ))) (plusUnit _ a)
        (depUnit (ElDescent (sumGeneric K Γ)) a b)))
    (x' : (ElGeneric Γ).V u ⟨Γ.res k (Γ.res ht γ), ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2⟩)
    (hb : (ElDescent (sumGeneric K Γ)).R ((Γ2 Γ).res_R k ⟨Γ.res ht γ, a⟩) b (inrDescent hJ x')) :
    (Ty.sheafDep (ElGeneric Γ)).R
      (edge (Γ.res_R ((BasePreorder.lift K).trans k ht) γ)
        (gluedSum_R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ)
          ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res_R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x)))
      s (gluedInr hJ _ (gluedZ₂ ht k x a eF x')) := by
  have ea := (DescentPair Γ).res_R (Γ.res_R k (Γ.res ht γ)) a
  have e₂ := depUnit_R (Ty.plusDep (ElDescent (sumGeneric K Γ))) (r := Γ.res_R k (Γ.res ht γ))
    (plusUnit_R (r := Γ.res_R k (Γ.res ht γ)) ea)
    (depUnit_R (ElDescent (sumGeneric K Γ)) (r := Γ.res_R k (Γ.res ht γ)) ea hb)
  have e₃ := (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_symm
    (sheafInjRight_unit (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ) (E := ElDescent (sumGeneric K Γ))
      (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e)
      ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a) x'
      (Ty.sheafifyProdIso.inv_to _ _ (plusUnit _ (plusUnit _ _))))
  have e₄ := sheafInjRight_R (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e) _
    (res_of_eF ht k x a eF)
    ((Ty.sheafDep (ElGeneric Γ)).res_R
      (γ := ⟨Γ.res k (Γ.res ht γ),
        plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2)⟩)
      (γ' := ⟨Γ.res ((BasePreorder.lift K).trans k ht) γ,
        ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).2⟩)
      ⟨Γ.R_func (Γ.R_trans (Γ.res_R ht γ) (Γ.res_R k _)) (Γ.res_R ((BasePreorder.lift K).trans k ht) γ),
        (res_of_eF ht k x a eF).2⟩
      (depUnit (Ty.plusDep (ElGeneric Γ)) (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2)
        (depUnit (ElGeneric Γ) _ x')))
  have E := (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans eY
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans e₂
      ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans e₃ e₄))
  have I := sheafDepMap_R (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElInv
    (fun _ _ _ _ _ _ e => e) (Γ.res_R ((BasePreorder.lift K).trans k ht) γ)
    (Ty.sheafifyProdIso.inv_R _
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res_R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x)) E
  exact (Ty.sheafDep (ElGeneric Γ)).R_trans ((Ty.sheafDep (ElGeneric Γ)).R_symm (gluedSumElInv_to x s)) I

/-- **The local case analysis of an element of the sum of two glued codes**: a cover on whose
members the element is the left or the right injection of an element of the restricted glued
code (the composite cover of `sheafDep_mem` and `caseDescent`). -/
noncomputable def gluedCase {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (s : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩) :
    (C : Cover (BasePreorder.lift K) p) × ((u : (BasePreorder.lift K).P) → (hu : (BasePreorder.lift K).le u p) → C.C u hu →
      PSum {z : (Ty.sheafDep (ElGeneric Γ)).V u ⟨Γ.res hu γ,
            ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R hu γ) x).1⟩ //
          (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.res_R hu γ)
            (gluedSum_R (Γ.res_R hu γ) ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res_R (Γ.res_R hu γ) x)))
            s (gluedInl hJ _ z)}
        {z : (Ty.sheafDep (ElGeneric Γ)).V u ⟨Γ.res hu γ,
            ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R hu γ) x).2⟩ //
          (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.res_R hu γ)
            (gluedSum_R (Γ.res_R hu γ) ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res_R (Γ.res_R hu γ) x)))
            s (gluedInr hJ _ z)}) :=
  ⟨Cover.bind (sheafDepCover (ElDescent (sumGeneric K Γ)) (gluedSumElTo x s)) (fun t ht mw =>
      (caseDescent hJ (sheafDep_mem (ElDescent (sumGeneric K Γ)) (gluedSumElTo x s) t ht mw).b).1),
    fun u _ m => match m with
      | ⟨.leaf, hw⟩ => hw.elim
      | ⟨.node t mt w, hw⟩ =>
        match (caseDescent hJ (sheafDep_mem (ElDescent (sumGeneric K Γ)) (gluedSumElTo x s) t hw.hq
            ⟨mt, hw.hm⟩).b).2 u hw.k ⟨w, hw.hw⟩ with
        | PSum.inl ⟨x', hb⟩ =>
          PSum.inl ⟨gluedZ₁ hw.hq hw.k x _
              (sheafDep_mem (ElDescent (sumGeneric K Γ)) (gluedSumElTo x s) t hw.hq ⟨mt, hw.hm⟩).eF x',
            gluedCaseInl_R hJ hw.hq hw.k x s _ _ _
              (sheafDep_mem (ElDescent (sumGeneric K Γ)) (gluedSumElTo x s) t hw.hq ⟨mt, hw.hm⟩).eY x' hb⟩
        | PSum.inr ⟨y', hb⟩ =>
          PSum.inr ⟨gluedZ₂ hw.hq hw.k x _
              (sheafDep_mem (ElDescent (sumGeneric K Γ)) (gluedSumElTo x s) t hw.hq ⟨mt, hw.hm⟩).eF y',
            gluedCaseInr_R hJ hw.hq hw.k x s _ _ _
              (sheafDep_mem (ElDescent (sumGeneric K Γ)) (gluedSumElTo x s) t hw.hq ⟨mt, hw.hm⟩).eY y' hb⟩⟩

end Member

end SheafModel
