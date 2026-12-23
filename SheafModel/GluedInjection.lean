/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SumInjection

/-!
# The injections into the sum of two glued codes

`gluedInl` and `gluedInr`, the images of `inlDescent` and `inrDescent` under the dependent sheafification. They respect the
relations, are injective, and are disjoint up to the proposition of the topology.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

section Inj

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A₁ A₂ : Ty Γ} {B₁ : Ty (ext Γ A₁)}
  {B₂ : Ty (ext Γ A₂)} {E : Ty (ext Γ (Ty.prod A₁ A₂))}

section Disj

variable {Goal : Prop} (φ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₁.V p ⟨γ, a.1⟩ → E.V p ⟨γ, a⟩)
  (φ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₁.R (edge r s.fst) x y →
      E.R (edge r s) (φ p γ a x) (φ q γ' a' y))
  (ψ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₂.V p ⟨γ, a.2⟩ → E.V p ⟨γ, a⟩)
  (ψ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₂.R (edge r s.snd) x y →
      E.R (edge r s) (ψ p γ a x) (ψ q γ' a' y))
  (disj : ∀ p γ (a a' : (Ty.prod A₁ A₂).V p γ) (s : (Ty.prod A₁ A₂).R (Γ.R_refl p γ) a a') x y,
    E.R (edge (Γ.R_refl p γ) s) (φ p γ a x) (ψ p γ a' y) → Goal)
  (hJ : Topology.PointedCollapsing K Goal)

include disj hJ in
/-- **The two carried elements are disjoint**, over related pairs. -/
theorem depInj_disj {p : K.P} {γ : Γ.V p} {F₁ G₁ : PlusEl A₁ p γ} {F₂ G₂ : PlusEl A₂ p γ}
    (s : (Ty.plus (Ty.prod A₁ A₂)).R (Γ.R_refl p γ) (pP F₁ F₂) (pP G₁ G₂))
    (Y₁ : PlusDepEl B₁ F₁) (Y₂ : PlusDepEl B₂ G₂)
    (e : (Ty.plusDep E).R (edge (Γ.R_refl p γ) s) (depInjLeft φ φ_R Y₁ F₂) (depInjRight ψ ψ_R G₁ Y₂)) :
    Goal := by
  obtain ⟨T, hT, H⟩ := e
  obtain ⟨S, hS, HS⟩ := s
  refine hJ.pointed p _ (((hT.and hS).and (Cover.prod Y₁.D F₂.C).sieve_dense).and
    (Cover.prod G₁.C Y₂.D).sieve_dense) ?_
  rintro t k ⟨⟨⟨mT, mS⟩, ⟨mY⟩⟩, ⟨mZ⟩⟩
  have a := HS t k mS ((depInjLeft φ φ_R Y₁ F₂).π t _ mY) ((depInjRight ψ ψ_R G₁ Y₂).π t k mZ)
    (Γ.res k γ) (Γ.res_R k γ)
  exact disj t (Γ.res k γ) _ _ a _ _ (H t k mT mY mZ (Γ.res k γ) (Γ.res_R k γ) a)

include disj hJ in
/-- **The two carried elements of the dependent associated sheaf are disjoint.** -/
theorem sheafInj_disj {p : K.P} {γ : Γ.V p} {T₁ : (Ty.sheafify A₁).V p γ}
    {T₂ : (Ty.sheafify A₂).V p γ} (Y₁ : (Ty.sheafDep B₁).V p ⟨γ, T₁⟩)
    (Y₂ : (Ty.sheafDep B₂).V p ⟨γ, T₂⟩)
    (e : (Ty.sheafDep E).R (edge (Γ.R_refl p γ)
        ((Ty.sheafify (Ty.prod A₁ A₂)).R_refl p γ (Ty.sheafifyProdIso.inv p γ ⟨T₁, T₂⟩)))
      (sheafInjLeft φ φ_R Y₁ T₂) (sheafInjRight ψ ψ_R T₁ Y₂)) : Goal := by
  obtain ⟨T, hT, H⟩ := e
  exact depInj_disj (A₁ := Ty.plus A₁) (A₂ := Ty.plus A₂) (B₁ := Ty.plusDep B₁)
    (B₂ := Ty.plusDep B₂) (E := (Ty.plusDep E).sub (pinvHom A₁ A₂))
    (fun _ _ a Y => depInjLeft φ φ_R (F₁ := a.1) Y a.2) (fun r _ _ s _ _ e => depInjLeft_R φ φ_R r s e)
    (fun _ _ a Y => depInjRight ψ ψ_R a.1 (F₂ := a.2) Y) (fun r _ _ s _ _ e => depInjRight_R ψ ψ_R r s e)
    (fun p γ a a' s x y e => depInj_disj φ φ_R ψ ψ_R disj hJ
      (Ty.plusProdIso.inv_R (Γ.R_refl p γ) s) x y e) hJ
    ((Ty.plus (Ty.prod (Ty.plus A₁) (Ty.plus A₂))).R_refl p γ (pP T₁ T₂)) Y₁ Y₂
    ⟨T, hT, fun t k mt mY mZ γt rt a => H t k mt mY mZ γt rt
      (Ty.plusProdIso.inv_R (Γ.R_refl t γt) a)⟩

end Disj

end Inj

/-! ## The left injection into the sum of two glued codes -/

section Glued

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx (BasePreorder.lift K)} {Goal : Prop} (hJ : Topology.PointedCollapsing K Goal)

/-- `inlDescent` as a fibre map over the pairs of codes. -/
noncomputable def inlFiber (p : (BasePreorder.lift K).P) (γ : Γ.V p) (a : (DescentPair Γ).V p γ)
    (z : (ElGeneric Γ).V p ⟨γ, a.1⟩) : (ElDescent (sumGeneric K Γ)).V p ⟨γ, a⟩ :=
  inlDescent hJ (δ := ⟨γ, a⟩) z

/-- **The left injection into the decoding of the sum of two glued codes.** -/
noncomputable def gluedInl {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) (z : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.1⟩) :
    (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩ :=
  gluedSumElInv x (sheafInjLeft (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e)
    (T₁ := x.1) z x.2)

/-- **The left injection is natural.** -/
theorem gluedInl_R {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') {x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ}
    {x' : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V q γ'} (s : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).R r x x')
    {z : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.1⟩} {z' : (Ty.sheafDep (ElGeneric Γ)).V q ⟨γ', x'.1⟩}
    (e : (Ty.sheafDep (ElGeneric Γ)).R (edge r s.fst) z z') :
    (Ty.sheafDep (ElGeneric Γ)).R (edge r (gluedSum_R r s)) (gluedInl hJ x z) (gluedInl hJ x' z') :=
  sheafDepMap_R (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElInv
    (fun _ _ _ _ _ _ e => e) r (Ty.sheafifyProdIso.inv_R r s)
    (sheafInjLeft_R (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ) (E := ElDescent (sumGeneric K Γ))
      (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e) (T₁ := x.1) (T₂ := x.2)
      (T₁' := x'.1) (T₂' := x'.2) r s e)

/-- `inrDescent` as a fibre map over the pairs of codes. -/
noncomputable def inrFiber (p : (BasePreorder.lift K).P) (γ : Γ.V p) (a : (DescentPair Γ).V p γ)
    (z : (ElGeneric Γ).V p ⟨γ, a.2⟩) : (ElDescent (sumGeneric K Γ)).V p ⟨γ, a⟩ :=
  inrDescent hJ (δ := ⟨γ, a⟩) z

/-- **The right injection into the decoding of the sum of two glued codes.** -/
noncomputable def gluedInr {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) (z : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.2⟩) :
    (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, gluedSum x⟩ :=
  gluedSumElInv x (sheafInjRight (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e)
    x.1 (T₂ := x.2) z)

/-- **The right injection is natural.** -/
theorem gluedInr_R {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {γ : Γ.V p} {γ' : Γ.V q}
    (r : Γ.R h γ γ') {x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ}
    {x' : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V q γ'} (s : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).R r x x')
    {z : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.2⟩} {z' : (Ty.sheafDep (ElGeneric Γ)).V q ⟨γ', x'.2⟩}
    (e : (Ty.sheafDep (ElGeneric Γ)).R (edge r s.snd) z z') :
    (Ty.sheafDep (ElGeneric Γ)).R (edge r (gluedSum_R r s)) (gluedInr hJ x z) (gluedInr hJ x' z') :=
  sheafDepMap_R (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElInv
    (fun _ _ _ _ _ _ e => e) r (Ty.sheafifyProdIso.inv_R r s)
    (sheafInjRight_R (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ) (E := ElDescent (sumGeneric K Γ))
      (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e) (T₁ := x.1) (T₂ := x.2)
      (T₁' := x'.1) (T₂' := x'.2) r s e)

include hJ in
/-- **The injections into the sum of two glued codes are disjoint.** -/
theorem gluedInl_inr {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) (z : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.1⟩)
    (w : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.2⟩)
    (e : (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.R_refl p γ) ((Ty.sheafUniverse Γ).R_refl p γ (gluedSum x)))
      (gluedInl hJ x z) (gluedInr hJ x w)) : Goal := by
  have h₁ := sheafDepUnmap_R (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElTo
    (fun _ _ _ _ _ _ e => e) (Γ.R_refl p γ)
    ((Ty.sheafify (DescentPair Γ)).R_refl p γ (Ty.sheafifyProdIso.inv p γ x)) e
  have h₂ := gluedSumElTo_inv x (sheafInjLeft (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e)
    (T₁ := x.1) z x.2)
  have h₃ := gluedSumElTo_inv x (sheafInjRight (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e)
    x.1 (T₂ := x.2) w)
  have h₄ := (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_symm h₂)
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans h₁ h₃)
  exact sheafInj_disj (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ) (B₂ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e)
    (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e)
    (fun _ _ _ _ s x y e => inlDescent_inrDescent_R hJ (edge _ s) x y e) (hJ.lift)
    (T₁ := x.1) (T₂ := x.2) z w h₄

/-- **The left injection into the sum of two glued codes is injective.** -/
theorem gluedInl_inj {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) {z z' : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.1⟩}
    (e : (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.R_refl p γ) ((Ty.sheafUniverse Γ).R_refl p γ (gluedSum x)))
      (gluedInl hJ x z) (gluedInl hJ x z')) :
    (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.R_refl p γ) ((Ty.sheafUniverse Γ).R_refl p γ x.1)) z z' := by
  have h₁ := sheafDepUnmap_R (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElTo
    (fun _ _ _ _ _ _ e => e) (Γ.R_refl p γ)
    ((Ty.sheafify (DescentPair Γ)).R_refl p γ (Ty.sheafifyProdIso.inv p γ x)) e
  have h₂ := gluedSumElTo_inv x (sheafInjLeft (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e)
    (T₁ := x.1) z x.2)
  have h₃ := gluedSumElTo_inv x (sheafInjLeft (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e)
    (T₁ := x.1) z' x.2)
  have h₄ := (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_symm h₂)
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans h₁ h₃)
  exact sheafInjLeft_inj (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₁ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inlFiber hJ) (fun r _ _ s _ _ e => inlDescent_R hJ (edge r s) e)
    (fun _ _ _ _ s _ _ e => inlDescent_inj_R hJ (edge _ s) e) (T₁ := x.1) (T₂ := x.2) h₄

/-- **The right injection into the sum of two glued codes is injective.** -/
theorem gluedInr_inj {p : (BasePreorder.lift K).P} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) {w w' : (Ty.sheafDep (ElGeneric Γ)).V p ⟨γ, x.2⟩}
    (e : (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.R_refl p γ) ((Ty.sheafUniverse Γ).R_refl p γ (gluedSum x)))
      (gluedInr hJ x w) (gluedInr hJ x w')) :
    (Ty.sheafDep (ElGeneric Γ)).R (edge (Γ.R_refl p γ) ((Ty.sheafUniverse Γ).R_refl p γ x.2)) w w' := by
  have h₁ := sheafDepUnmap_R (A := DescentPair Γ) (A' := Ty.descentUniverse Γ) (fun _ _ a => descentSum a)
    (fun r _ _ e => descentSum_R r e) (B := ElDescent (sumGeneric K Γ)) (B' := ElGeneric Γ) sumElTo
    (fun _ _ _ _ _ _ e => e) (Γ.R_refl p γ)
    ((Ty.sheafify (DescentPair Γ)).R_refl p γ (Ty.sheafifyProdIso.inv p γ x)) e
  have h₂ := gluedSumElTo_inv x (sheafInjRight (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e)
    x.1 (T₂ := x.2) w)
  have h₃ := gluedSumElTo_inv x (sheafInjRight (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e)
    x.1 (T₂ := x.2) w')
  have h₄ := (Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_symm h₂)
    ((Ty.sheafDep (ElDescent (sumGeneric K Γ))).R_trans h₁ h₃)
  exact sheafInjRight_inj (A₁ := Ty.descentUniverse Γ) (A₂ := Ty.descentUniverse Γ) (B₂ := ElGeneric Γ)
    (E := ElDescent (sumGeneric K Γ)) (inrFiber hJ) (fun r _ _ s _ _ e => inrDescent_R hJ (edge r s) e)
    (fun _ _ _ _ s _ _ e => inrDescent_inj_R hJ (edge _ s) e) (T₁ := x.1) (T₂ := x.2) h₄

end Glued

end SheafModel
