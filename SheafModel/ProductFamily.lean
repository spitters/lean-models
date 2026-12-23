/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SheafificationMap

/-!
# Pairs in the plus construction of a product

`pP F₁ F₂` is the element of the plus construction of `A₁ × A₂` given by elements of those of `A₁` and `A₂`.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K}

section Prod

variable {A₁ A₂ : Ty Γ}

/-- The first member of a member of the intersection of two covers. -/
def mfst {p : K.P} {C₁ C₂ : Cover K p} {t : K.P} {k : K.le t p} :
    (Cover.prod C₁ C₂).C t k → C₁.C t k
  | ⟨.leaf, hw⟩ => hw.elim
  | ⟨.node _ w₁ _, hw⟩ => ⟨w₁, hw.1⟩

/-- The second member of a member of the intersection of two covers. -/
def msnd {p : K.P} {C₁ C₂ : Cover K p} {t : K.P} {k : K.le t p} :
    (Cover.prod C₁ C₂).C t k → C₂.C t k
  | ⟨.leaf, hw⟩ => hw.elim
  | ⟨.node _ _ w₂, hw⟩ => ⟨w₂, hw.2⟩

/-- The member of the intersection given by two members. -/
def mpair {p : K.P} {C₁ C₂ : Cover K p} {t : K.P} {k : K.le t p} (m₁ : C₁.C t k)
    (m₂ : C₂.C t k) : (Cover.prod C₁ C₂).C t k :=
  ⟨.node t m₁.1 m₂.1, m₁.2, m₂.2⟩

/-- The pair of families over the intersection of their covers. -/
abbrev pP {p : K.P} {γ : Γ.V p} (F₁ : PlusEl A₁ p γ) (F₂ : PlusEl A₂ p γ) :
    PlusEl (Ty.prod A₁ A₂) p γ :=
  Ty.plusProdIso.inv p γ ⟨F₁, F₂⟩

variable {B₁ : Ty (ext Γ A₁)} {B₂ : Ty (ext Γ A₂)}

/-! ## The maps respect the relations -/

variable {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ')
  {F₁ : PlusEl A₁ p γ} {F₂ : PlusEl A₂ p γ} {G₁ : PlusEl A₁ q γ'} {G₂ : PlusEl A₂ q γ'}
  (s : (Ty.prod (Ty.plus A₁) (Ty.plus A₂)).R r ⟨F₁, F₂⟩ ⟨G₁, G₂⟩)

end Prod

end SheafModel
