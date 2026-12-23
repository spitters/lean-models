/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.SheafificationFamily

/-!
# The unit of the dependent sheafification

`depUnit` is the unit of the plus construction of a family `B` over a type `A`, over the unit of an element of `A`; it
respects the relations (`depUnit_R`).
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} (A : Ty Γ)

/-! ## The dependent plus construction -/

section Dep

variable {A} (B : Ty (ext Γ A))

/-- The family of restrictions of an element of `B` over the unit of an element of `A`. -/
def depUnit {p : K.P} {γ : Γ.V p} (a : A.V p γ) (b : B.V p ⟨γ, a⟩) :
    PlusDepEl B (plusUnit A a) where
  D := Cover.top p
  π := fun _ _ m => m
  y := fun _ _ _ _ rt => B.res (edge rt (A.res_R rt a)) b
  c := fun _ _ _ _ _ _ _ _ _ rs =>
    B.R_div (edge rs (A.R_div rs (A.res_R _ a) (A.res_R _ a))) (B.res_R _ b) (B.res_R _ b)

/-- Units of related elements are related. -/
theorem depUnit_R {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} {r : Γ.R h γ γ'}
    {a : A.V p γ} {a' : A.V q γ'} (e : A.R r a a') {b : B.V p ⟨γ, a⟩} {b' : B.V q ⟨γ', a'⟩}
    (eb : B.R (edge r e) b b') :
    (Ty.plusDep B).R (γ := ⟨γ, plusUnit A a⟩) (γ' := ⟨γ', plusUnit A a'⟩)
      ⟨r, (plusUnit_R e : (Ty.plus A).R r _ _)⟩ (depUnit B a b) (depUnit B a' b') :=
  ⟨Sieve.top _, Sieve.top_dense _, fun _ _ _ _ _ _ rt _ =>
    B.R_func (B.res_R (edge (Γ.R_trans r rt) (A.res_R (Γ.R_trans r rt) a)) b)
      (B.R_trans eb (B.res_R (edge rt (A.res_R rt a')) b'))⟩

end Dep

end SheafModel
