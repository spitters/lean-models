/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.BooleanCase
import SheafModel.FibreMap
import SheafModel.CompositeCover

/-!
# Fibre maps on units

On the unit of the unit of an element, the maps `sheafInjLeft` and `sheafInjRight` give the unit of the unit of its image. The
elements `gluedZ₁` and `gluedZ₂` of the decodings of two glued codes come from elements of the codes at a member of a cover.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A₁ A₂ : Ty Γ}

section Units

variable {B₁ : Ty (ext Γ A₁)} {E : Ty (ext Γ (Ty.prod A₁ A₂))}
  (φ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₁.V p ⟨γ, a.1⟩ → E.V p ⟨γ, a⟩)
  (φ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₁.R (edge r s.fst) x y →
      E.R (edge r s) (φ p γ a x) (φ q γ' a' y))

/-- **On units, carrying over the pair is the unit of the image.** -/
theorem depInjLeft_unit {p : K.P} {γ : Γ.V p} (a : (Ty.prod A₁ A₂).V p γ) (y : B₁.V p ⟨γ, a.1⟩)
    (s₀ : (Ty.plus (Ty.prod A₁ A₂)).R (Γ.R_refl p γ) (pP (plusUnit A₁ a.1) (plusUnit A₂ a.2))
      (plusUnit _ a)) :
    (Ty.plusDep E).R (edge (Γ.R_refl p γ) s₀)
      (depInjLeft φ φ_R (depUnit B₁ a.1 y) (plusUnit A₂ a.2)) (depUnit E a (φ p γ a y)) := by
  refine ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mY mZ γt rt _ => ?_⟩
  have s' : (Ty.prod A₁ A₂).R rt a ⟨A₁.res rt a.1, A₂.res rt a.2⟩ :=
    ⟨A₁.res_R rt a.1, A₂.res_R rt a.2⟩
  have e₁ := φ_R rt s' (B₁.res_R (edge rt (A₁.res_R rt a.1)) y)
  have e₂ := E.res_R (edge rt ((Ty.prod A₁ A₂).res_R rt a)) (φ p γ a y)
  exact E.R_func e₁ e₂

/-- **On units of units, carrying over the pair is the unit of the unit of the image.** -/
theorem sheafInjLeft_unit {p : K.P} {γ : Γ.V p} (a : (Ty.prod A₁ A₂).V p γ) (y : B₁.V p ⟨γ, a.1⟩)
    (s₁ : (Ty.sheafify (Ty.prod A₁ A₂)).R (Γ.R_refl p γ)
      (Ty.sheafifyProdIso.inv p γ ⟨plusUnit _ (plusUnit A₁ a.1), plusUnit _ (plusUnit A₂ a.2)⟩)
      (plusUnit _ (plusUnit _ a))) :
    (Ty.sheafDep E).R (edge (Γ.R_refl p γ) s₁)
      (sheafInjLeft φ φ_R (depUnit (Ty.plusDep B₁) (plusUnit A₁ a.1) (depUnit B₁ a.1 y))
        (plusUnit _ (plusUnit A₂ a.2)))
      (depUnit (Ty.plusDep E) (plusUnit _ a) (depUnit E a (φ p γ a y))) := by
  refine ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mY mZ γt rt _ => ?_⟩
  have s' : (Ty.prod A₁ A₂).R rt a ⟨A₁.res rt a.1, A₂.res rt a.2⟩ :=
    ⟨A₁.res_R rt a.1, A₂.res_R rt a.2⟩
  -- the unit of the image, restricted
  have z₁ := depUnit_R E (r := rt) s' (φ_R rt s' (B₁.res_R (edge rt (A₁.res_R rt a.1)) y))
  have z₂ := (Ty.plusDep E).res_R (edge rt ((Ty.plus (Ty.prod A₁ A₂)).res_R rt (plusUnit _ a)))
    (depUnit E a (φ p γ a y))
  have z₃ := (Ty.plusDep E).R_func z₁ z₂
  -- carrying the restricted unit
  have u := depInjLeft_unit φ φ_R (⟨A₁.res rt a.1, A₂.res rt a.2⟩ : (Ty.prod A₁ A₂).V t γt)
    (B₁.res (edge rt (A₁.res_R rt a.1)) y)
    (Ty.plusProdIso.inv_to t γt (plusUnit _ ⟨A₁.res rt a.1, A₂.res rt a.2⟩))
  -- the first argument, related to the restricted unit
  have y₁ := depUnit_R B₁ (r := rt) (A₁.res_R rt a.1) (B₁.res_R (edge rt (A₁.res_R rt a.1)) y)
  have y₂ := (Ty.plusDep B₁).res_R (edge rt ((Ty.plus A₁).res_R rt (plusUnit A₁ a.1)))
    (depUnit B₁ a.1 y)
  have y₃ := (Ty.plusDep B₁).R_func y₂ y₁
  have f₀ : (Ty.plus A₂).R rt (plusUnit A₂ a.2) (plusUnit A₂ (A₂.res rt a.2)) :=
    plusUnit_R (A₂.res_R rt a.2)
  have f₁ := (Ty.plus A₂).R_func ((Ty.plus A₂).res_R rt (plusUnit A₂ a.2)) f₀
  have g₀ : (Ty.plus A₁).R rt (plusUnit A₁ a.1) (plusUnit A₁ (A₁.res rt a.1)) :=
    plusUnit_R (A₁.res_R rt a.1)
  have g₁ := (Ty.plus A₁).R_func ((Ty.plus A₁).res_R rt (plusUnit A₁ a.1)) g₀
  have w := depInjLeft_R φ φ_R (Γ.R_refl t γt) ⟨g₁, f₁⟩ y₃
  exact (Ty.plusDep E).R_trans w ((Ty.plusDep E).R_trans u z₃)

end Units

section UnitsR

variable {B₂ : Ty (ext Γ A₂)} {E : Ty (ext Γ (Ty.prod A₁ A₂))}
  (ψ : ∀ p γ (a : (Ty.prod A₁ A₂).V p γ), B₂.V p ⟨γ, a.2⟩ → E.V p ⟨γ, a⟩)
  (ψ_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {a a'}
    (s : (Ty.prod A₁ A₂).R r a a') {x y}, B₂.R (edge r s.snd) x y →
      E.R (edge r s) (ψ p γ a x) (ψ q γ' a' y))

/-- **On units, carrying over the pair is the unit of the image** (second factor). -/
theorem depInjRight_unit {p : K.P} {γ : Γ.V p} (a : (Ty.prod A₁ A₂).V p γ) (y : B₂.V p ⟨γ, a.2⟩)
    (s₀ : (Ty.plus (Ty.prod A₁ A₂)).R (Γ.R_refl p γ) (pP (plusUnit A₁ a.1) (plusUnit A₂ a.2))
      (plusUnit _ a)) :
    (Ty.plusDep E).R (edge (Γ.R_refl p γ) s₀)
      (depInjRight ψ ψ_R (plusUnit A₁ a.1) (depUnit B₂ a.2 y)) (depUnit E a (ψ p γ a y)) := by
  refine ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mY mZ γt rt _ => ?_⟩
  have s' : (Ty.prod A₁ A₂).R rt a ⟨A₁.res rt a.1, A₂.res rt a.2⟩ :=
    ⟨A₁.res_R rt a.1, A₂.res_R rt a.2⟩
  have e₁ := ψ_R rt s' (B₂.res_R (edge rt (A₂.res_R rt a.2)) y)
  have e₂ := E.res_R (edge rt ((Ty.prod A₁ A₂).res_R rt a)) (ψ p γ a y)
  exact E.R_func e₁ e₂

/-- **On units of units, carrying over the pair is the unit of the unit of the image** (second
factor). -/
theorem sheafInjRight_unit {p : K.P} {γ : Γ.V p} (a : (Ty.prod A₁ A₂).V p γ) (y : B₂.V p ⟨γ, a.2⟩)
    (s₁ : (Ty.sheafify (Ty.prod A₁ A₂)).R (Γ.R_refl p γ)
      (Ty.sheafifyProdIso.inv p γ ⟨plusUnit _ (plusUnit A₁ a.1), plusUnit _ (plusUnit A₂ a.2)⟩)
      (plusUnit _ (plusUnit _ a))) :
    (Ty.sheafDep E).R (edge (Γ.R_refl p γ) s₁)
      (sheafInjRight ψ ψ_R (plusUnit _ (plusUnit A₁ a.1))
        (depUnit (Ty.plusDep B₂) (plusUnit A₂ a.2) (depUnit B₂ a.2 y)))
      (depUnit (Ty.plusDep E) (plusUnit _ a) (depUnit E a (ψ p γ a y))) := by
  refine ⟨Sieve.top _, Sieve.top_dense _, fun t k _ mY mZ γt rt _ => ?_⟩
  have s' : (Ty.prod A₁ A₂).R rt a ⟨A₁.res rt a.1, A₂.res rt a.2⟩ :=
    ⟨A₁.res_R rt a.1, A₂.res_R rt a.2⟩
  have z₁ := depUnit_R E (r := rt) s' (ψ_R rt s' (B₂.res_R (edge rt (A₂.res_R rt a.2)) y))
  have z₂ := (Ty.plusDep E).res_R (edge rt ((Ty.plus (Ty.prod A₁ A₂)).res_R rt (plusUnit _ a)))
    (depUnit E a (ψ p γ a y))
  have z₃ := (Ty.plusDep E).R_func z₁ z₂
  have u := depInjRight_unit ψ ψ_R (⟨A₁.res rt a.1, A₂.res rt a.2⟩ : (Ty.prod A₁ A₂).V t γt)
    (B₂.res (edge rt (A₂.res_R rt a.2)) y)
    (Ty.plusProdIso.inv_to t γt (plusUnit _ ⟨A₁.res rt a.1, A₂.res rt a.2⟩))
  have y₁ := depUnit_R B₂ (r := rt) (A₂.res_R rt a.2) (B₂.res_R (edge rt (A₂.res_R rt a.2)) y)
  have y₂ := (Ty.plusDep B₂).res_R (edge rt ((Ty.plus A₂).res_R rt (plusUnit A₂ a.2)))
    (depUnit B₂ a.2 y)
  have y₃ := (Ty.plusDep B₂).R_func y₂ y₁
  have f₀ : (Ty.plus A₁).R rt (plusUnit A₁ a.1) (plusUnit A₁ (A₁.res rt a.1)) :=
    plusUnit_R (A₁.res_R rt a.1)
  have f₁ := (Ty.plus A₁).R_func ((Ty.plus A₁).res_R rt (plusUnit A₁ a.1)) f₀
  have g₀ : (Ty.plus A₂).R rt (plusUnit A₂ a.2) (plusUnit A₂ (A₂.res rt a.2)) :=
    plusUnit_R (A₂.res_R rt a.2)
  have g₁ := (Ty.plus A₂).R_func ((Ty.plus A₂).res_R rt (plusUnit A₂ a.2)) g₀
  have w := depInjRight_R ψ ψ_R (Γ.R_refl t γt) ⟨f₁, g₁⟩ y₃
  exact (Ty.plusDep E).R_trans w ((Ty.plusDep E).R_trans u z₃)

end UnitsR

/-! ## At a member of the composite cover of an element of a glued sum -/

section Member

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx (BasePreorder.lift K)}

/-- The first glued code of a pair is related to the unit of the unit of the first code of any
pair to which the pair is related. -/
theorem fst_of_eF {p t : (BasePreorder.lift K).P} {ht : (BasePreorder.lift K).le t p} {γ : Γ.V p}
    (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) (a : (DescentPair Γ).V t (Γ.res ht γ))
    (eF : (Ty.sheafify (DescentPair Γ)).R (Γ.res_R ht γ) (Ty.sheafifyProdIso.inv p γ x)
      (plusUnit _ (plusUnit _ a))) :
    (Ty.sheafUniverse Γ).R (Γ.res_R ht γ) x.1 (plusUnit _ (plusUnit _ a.1)) ∧
      (Ty.sheafUniverse Γ).R (Γ.res_R ht γ) x.2 (plusUnit _ (plusUnit _ a.2)) := by
  have e := (Ty.sheafifyProdIso (A := Ty.descentUniverse Γ) (B := Ty.descentUniverse Γ)).to_R (Γ.res_R ht γ) eF
  have e₀ := (Ty.sheafifyProdIso (A := Ty.descentUniverse Γ) (B := Ty.descentUniverse Γ)).to_inv p γ x
  have e₁ : (Ty.sheafUniverse Γ).R (Γ.res_R ht γ)
      (Ty.sheafifyProdIso.to p γ (Ty.sheafifyProdIso.inv p γ x)).1
      (plusUnit _ (plusUnit _ a.1)) := e.fst
  have e₂ : (Ty.sheafUniverse Γ).R (Γ.res_R ht γ)
      (Ty.sheafifyProdIso.to p γ (Ty.sheafifyProdIso.inv p γ x)).2
      (plusUnit _ (plusUnit _ a.2)) := e.snd
  have d₁ : (Ty.sheafUniverse Γ).R (Γ.R_refl p γ)
      (Ty.sheafifyProdIso.to p γ (Ty.sheafifyProdIso.inv p γ x)).1 x.1 := e₀.fst
  have d₂ : (Ty.sheafUniverse Γ).R (Γ.R_refl p γ)
      (Ty.sheafifyProdIso.to p γ (Ty.sheafifyProdIso.inv p γ x)).2 x.2 := e₀.snd
  exact ⟨(Ty.sheafUniverse Γ).R_trans ((Ty.sheafUniverse Γ).R_symm d₁) e₁,
    (Ty.sheafUniverse Γ).R_trans ((Ty.sheafUniverse Γ).R_symm d₂) e₂⟩

/-- The pair of glued codes, restricted, is related to the units of the units of the restricted
member pair. -/
theorem res_of_eF {p t u : (BasePreorder.lift K).P} (ht : (BasePreorder.lift K).le t p) (k : (BasePreorder.lift K).le u t)
    {γ : Γ.V p} (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) (a : (DescentPair Γ).V t (Γ.res ht γ))
    (eF : (Ty.sheafify (DescentPair Γ)).R (Γ.res_R ht γ) (Ty.sheafifyProdIso.inv p γ x)
      (plusUnit _ (plusUnit _ a))) :
    (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).R
      (Γ.R_func (Γ.R_trans (Γ.res_R ht γ) (Γ.res_R k _)) (Γ.res_R ((BasePreorder.lift K).trans k ht) γ))
      ⟨plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1),
        plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2)⟩
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x) := by
  have c := fst_of_eF x a eF
  have ea := (DescentPair Γ).res_R (Γ.res_R k (Γ.res ht γ)) a
  have u₁ : (Ty.plus (Ty.descentUniverse Γ)).R (Γ.res_R k (Γ.res ht γ)) (plusUnit _ a.1)
      (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1) := plusUnit_R ea.fst
  have ea₂ : (Ty.descentUniverse Γ).R (Γ.res_R k (Γ.res ht γ)) a.2
      ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2 := ea.snd
  have u₂ : (Ty.plus (Ty.descentUniverse Γ)).R (Γ.res_R k (Γ.res ht γ)) (plusUnit _ a.2)
      (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2) := plusUnit_R ea₂
  have v₁ : (Ty.sheafUniverse Γ).R (Γ.res_R k (Γ.res ht γ)) (plusUnit _ (plusUnit _ a.1))
      (plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1)) := plusUnit_R u₁
  have v₂ : (Ty.sheafUniverse Γ).R (Γ.res_R k (Γ.res ht γ)) (plusUnit _ (plusUnit _ a.2))
      (plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2)) := plusUnit_R u₂
  have r := (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res_R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x
  have r₁ : (Ty.sheafUniverse Γ).R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x.1
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).1 := r.fst
  have r₂ : (Ty.sheafUniverse Γ).R (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x.2
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).2 := r.snd
  exact ⟨(Ty.sheafUniverse Γ).R_func ((Ty.sheafUniverse Γ).R_trans c.1 v₁) r₁,
    (Ty.sheafUniverse Γ).R_func ((Ty.sheafUniverse Γ).R_trans c.2 v₂) r₂⟩

/-- **The element of the restricted first glued code given by an element of the restricted
member code.** -/
noncomputable def gluedZ₁ {p t u : (BasePreorder.lift K).P} (ht : (BasePreorder.lift K).le t p)
    (k : (BasePreorder.lift K).le u t) {γ : Γ.V p} (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (a : (DescentPair Γ).V t (Γ.res ht γ))
    (eF : (Ty.sheafify (DescentPair Γ)).R (Γ.res_R ht γ) (Ty.sheafifyProdIso.inv p γ x)
      (plusUnit _ (plusUnit _ a)))
    (x' : (ElGeneric Γ).V u ⟨Γ.res k (Γ.res ht γ), ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1⟩) :
    (Ty.sheafDep (ElGeneric Γ)).V u ⟨Γ.res ((BasePreorder.lift K).trans k ht) γ,
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).1⟩ :=
  (Ty.sheafDep (ElGeneric Γ)).res
    (γ := ⟨Γ.res k (Γ.res ht γ),
      plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1)⟩)
    (γ' := ⟨Γ.res ((BasePreorder.lift K).trans k ht) γ,
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).1⟩)
    ⟨Γ.R_func (Γ.R_trans (Γ.res_R ht γ) (Γ.res_R k _)) (Γ.res_R ((BasePreorder.lift K).trans k ht) γ),
      (res_of_eF ht k x a eF).1⟩
    (depUnit (Ty.plusDep (ElGeneric Γ)) (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).1)
      (depUnit (ElGeneric Γ) _ x'))

/-- **The element of the restricted second glued code given by an element of the restricted
member code.** -/
noncomputable def gluedZ₂ {p t u : (BasePreorder.lift K).P} (ht : (BasePreorder.lift K).le t p)
    (k : (BasePreorder.lift K).le u t) {γ : Γ.V p} (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ)
    (a : (DescentPair Γ).V t (Γ.res ht γ))
    (eF : (Ty.sheafify (DescentPair Γ)).R (Γ.res_R ht γ) (Ty.sheafifyProdIso.inv p γ x)
      (plusUnit _ (plusUnit _ a)))
    (x' : (ElGeneric Γ).V u ⟨Γ.res k (Γ.res ht γ), ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2⟩) :
    (Ty.sheafDep (ElGeneric Γ)).V u ⟨Γ.res ((BasePreorder.lift K).trans k ht) γ,
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).2⟩ :=
  (Ty.sheafDep (ElGeneric Γ)).res
    (γ := ⟨Γ.res k (Γ.res ht γ),
      plusUnit _ (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2)⟩)
    (γ' := ⟨Γ.res ((BasePreorder.lift K).trans k ht) γ,
      ((Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).res (Γ.res_R ((BasePreorder.lift K).trans k ht) γ) x).2⟩)
    ⟨Γ.R_func (Γ.R_trans (Γ.res_R ht γ) (Γ.res_R k _)) (Γ.res_R ((BasePreorder.lift K).trans k ht) γ),
      (res_of_eF ht k x a eF).2⟩
    (depUnit (Ty.plusDep (ElGeneric Γ)) (plusUnit _ ((DescentPair Γ).res (Γ.res_R k (Γ.res ht γ)) a).2)
      (depUnit (ElGeneric Γ) _ x'))

end Member

end SheafModel
