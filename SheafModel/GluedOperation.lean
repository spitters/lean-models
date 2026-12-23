/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SheafLevel

/-!
# Binary operations on glued codes

A map `A × B → C` that respects the relations extends to the sheafifications (`sheafMap₂`), because sheafification preserves
products. For codes with descent data this extends a binary operation to glued codes (`gluedOp₂`).
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K}

section Map

variable {A B : Ty Γ} (f : ∀ p γ, A.V p γ → B.V p γ)
  (f_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y}, A.R r x y →
    B.R r (f p γ x) (f q γ' y))

/-- `plusMap` respects the relation of the plus construction. -/
theorem plusMap_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {F : PlusEl A p γ} {G : PlusEl A q γ'} (e : (Ty.plus A).R r F G) :
    (Ty.plus B).R r (plusMap f f_R F) (plusMap f f_R G) := by
  obtain ⟨T, hT, H⟩ := e
  exact ⟨T, hT, fun t k mt mF mG γt rt => f_R (Γ.R_refl t γt) (H t k mt mF mG γt rt)⟩

/-- **A map that respects the relations, extended to the associated sheaves.** -/
def sheafMap {p : K.P} {γ : Γ.V p} (x : (Ty.sheafify A).V p γ) : (Ty.sheafify B).V p γ :=
  plusMap (A := Ty.plus A) (B := Ty.plus B) (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) x

/-- `sheafMap` respects the relations. -/
theorem sheafMap_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {x : (Ty.sheafify A).V p γ} {y : (Ty.sheafify A).V q γ'} (e : (Ty.sheafify A).R r x y) :
    (Ty.sheafify B).R r (sheafMap f f_R x) (sheafMap f f_R y) :=
  plusMap_R (A := Ty.plus A) (B := Ty.plus B) (fun _ _ F => plusMap f f_R F)
    (fun r _ _ e => plusMap_R f f_R r e) r e

end Map

section Map₂

variable {A B C : Ty Γ} (f : ∀ p γ, (Ty.prod A B).V p γ → C.V p γ)
  (f_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y}, (Ty.prod A B).R r x y →
    C.R r (f p γ x) (f q γ' y))

/-- **A binary map that respects the relations, extended to the associated sheaves.** -/
def sheafMap₂ {p : K.P} {γ : Γ.V p} (x : (Ty.prod (Ty.sheafify A) (Ty.sheafify B)).V p γ) :
    (Ty.sheafify C).V p γ :=
  sheafMap f f_R (Ty.sheafifyProdIso.inv p γ x)

/-- `sheafMap₂` respects the relations. -/
theorem sheafMap₂_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {x : (Ty.prod (Ty.sheafify A) (Ty.sheafify B)).V p γ}
    {y : (Ty.prod (Ty.sheafify A) (Ty.sheafify B)).V q γ'}
    (e : (Ty.prod (Ty.sheafify A) (Ty.sheafify B)).R r x y) :
    (Ty.sheafify C).R r (sheafMap₂ f f_R x) (sheafMap₂ f f_R y) :=
  sheafMap_R f f_R r (Ty.sheafifyProdIso.inv_R r e)

end Map₂

section Glued

variable {K : BasePreorder.{u + 1}} [Topology K] {Γ : Ctx K}

/-- **A binary operation on glued codes from one on codes with descent data** that respects
their relation. -/
noncomputable def gluedOp₂ (f : ∀ p γ, (Ty.prod (Ty.descentUniverse Γ) (Ty.descentUniverse Γ)).V p γ → (Ty.descentUniverse Γ).V p γ)
    (f_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y},
      (Ty.prod (Ty.descentUniverse Γ) (Ty.descentUniverse Γ)).R r x y → (Ty.descentUniverse Γ).R r (f p γ x) (f q γ' y))
    {p : K.P} {γ : Γ.V p} (x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ) : (Ty.sheafUniverse Γ).V p γ :=
  sheafMap₂ f f_R x

/-- `gluedOp₂` respects the relations. -/
theorem gluedOp₂_R (f : ∀ p γ, (Ty.prod (Ty.descentUniverse Γ) (Ty.descentUniverse Γ)).V p γ → (Ty.descentUniverse Γ).V p γ)
    (f_R : ∀ {p q} {h : K.le q p} {γ γ'} (r : Γ.R h γ γ') {x y},
      (Ty.prod (Ty.descentUniverse Γ) (Ty.descentUniverse Γ)).R r x y → (Ty.descentUniverse Γ).R r (f p γ x) (f q γ' y))
    {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
    {x : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V p γ} {y : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).V q γ'}
    (e : (Ty.prod (Ty.sheafUniverse Γ) (Ty.sheafUniverse Γ)).R r x y) :
    (Ty.sheafUniverse Γ).R r (gluedOp₂ f f_R x) (gluedOp₂ f f_R y) :=
  sheafMap₂_R f f_R r e

/-! ## Pairs of codes -/

/-- A pair of codes with descent data. -/
noncomputable abbrev DescentPair (Γ : Ctx K) : Ty Γ := Ty.prod (Ty.descentUniverse Γ) (Ty.descentUniverse Γ)

end Glued

end SheafModel
