/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.CoverSystem

/-!
# The members of a dependent sheafification

An element of the sheafification of a family is a compatible family, over a cover, of compatible families over covers. At
the members of the composite cover (`sheafDepCover`) it is related to the unit of the unit of an element of the family
(`sheafDep_mem`), and this element is data (`DepSheafMember`). The local case analyses of the natural numbers and of the
sums read their numeral and their injection from it. (Mac Lane and Moerdijk, *Sheaves in Geometry and Logic*, III.5.)
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

/-! ## An element of a dependent sheafification at the members of its composite cover -/

section Dep

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx K} {A : Ty Γ} (B : Ty (ext Γ A))

/-- The composite cover of an element of a dependent sheafification: its cover, and at each
member the cover of its value there. -/
def sheafDepCover {p : K.P} {γ : Γ.V p} {F : (Ty.sheafify A).V p γ}
    (Y : (Ty.sheafDep B).V p ⟨γ, F⟩) : Cover K p :=
  Cover.bind Y.D fun q h m => (Y.y q h m (Γ.res h γ) (Γ.res_R h γ)).D

/-- **The data of an element of a dependent sheafification at a member of its composite cover**:
the element of `A` and the element of `B` over it whose unit of the unit the element is related
to there. -/
structure DepSheafMember {p : K.P} {γ : Γ.V p} {F : (Ty.sheafify A).V p γ}
    (Y : (Ty.sheafDep B).V p ⟨γ, F⟩) (t : K.P) (ht : K.le t p) : Type u where
  /-- The element of `A`. -/
  a : A.V t (Γ.res ht γ)
  /-- The element of `B` over it. -/
  b : B.V t ⟨Γ.res ht γ, a⟩
  /-- `F` is related to the unit of the unit of `a`. -/
  eF : (Ty.sheafify A).R (Γ.res_R ht γ) F (plusUnit (Ty.plus A) (plusUnit A a))
  /-- When `F` is the unit of the unit of `c`, the element of `A` is related to `c`. -/
  eA : ∀ c : A.V p γ, F = plusUnit (Ty.plus A) (plusUnit A c) → A.R (Γ.res_R ht γ) c a
  /-- `Y` is related to the unit of the unit of `b`. -/
  eY : (Ty.sheafDep B).R (γ := ⟨γ, F⟩)
    (γ' := ⟨Γ.res ht γ, plusUnit (Ty.plus A) (plusUnit A a)⟩) ⟨Γ.res_R ht γ, eF⟩ Y
    (depUnit (Ty.plusDep B) (plusUnit A a) (depUnit B a b))

/-- **The data at a member**, from the values of the element at the two levels. -/
def sheafDep_mem {p : K.P} {γ : Γ.V p} {F : (Ty.sheafify A).V p γ}
    (Y : (Ty.sheafDep B).V p ⟨γ, F⟩) (t : K.P) (ht : K.le t p)
    (mw : (sheafDepCover B Y).C t ht) : DepSheafMember B Y t ht := by
  obtain ⟨w, hw⟩ := mw
  cases w with
  | leaf => exact hw.elim
  | node q m w =>
    have hq : K.le q p := hw.hq
    have k : K.le t q := hw.k
    let m' : Y.D.C q hq := ⟨m, hw.hm⟩
    let G := F.x q hq (Y.π q hq m') (Γ.res hq γ) (Γ.res_R hq γ)
    have eG : (Ty.sheafify A).R (Γ.res_R hq γ) F (plusUnit (Ty.plus A) G) :=
      ⟨Sieve.top q, Sieve.top_dense q, fun t' k' _ mF _ γt rt =>
        (Ty.plus A).R_func (F.c q t' hq k' (Y.π q hq m') mF (Γ.res hq γ) γt (Γ.res_R hq γ) rt)
          ((Ty.plus A).res_R rt _)⟩
    let Y' := Y.y q hq m' (Γ.res hq γ) (Γ.res_R hq γ)
    have eY : (Ty.sheafDep B).R (γ := ⟨γ, F⟩) (γ' := ⟨Γ.res hq γ, plusUnit (Ty.plus A) G⟩)
        ⟨Γ.res_R hq γ, eG⟩ Y (depUnit (Ty.plusDep B) G Y') :=
      ⟨Sieve.top q, Sieve.top_dense q, fun t' k' _ mY _ γt rt _ =>
        (Ty.plusDep B).R_func (Y.c q t' hq k' m' mY (Γ.res hq γ) γt (Γ.res_R hq γ) rt)
          ((Ty.plusDep B).res_R (edge rt ((Ty.plus A).res_R rt G)) Y')⟩
    let w' : Y'.D.C t k := ⟨w, hw.hw⟩
    let a := G.x t k (Y'.π t k w') (Γ.res k (Γ.res hq γ)) (Γ.res_R k _)
    have ea : (Ty.plus A).R (Γ.res_R k (Γ.res hq γ)) G (plusUnit A a) :=
      ⟨Sieve.top t, Sieve.top_dense t, fun t' k' _ mF _ γt rt =>
        A.R_func (G.c t t' k k' (Y'.π t k w') mF (Γ.res k (Γ.res hq γ)) γt (Γ.res_R k _) rt)
          (A.res_R rt _)⟩
    let b := Y'.y t k w' (Γ.res k (Γ.res hq γ)) (Γ.res_R k _)
    have eb : (Ty.plusDep B).R (γ := ⟨Γ.res hq γ, G⟩) (γ' := ⟨Γ.res k (Γ.res hq γ), plusUnit A a⟩)
        ⟨Γ.res_R k _, ea⟩ Y' (depUnit B a b) :=
      ⟨Sieve.top t, Sieve.top_dense t, fun t' k' _ mY _ γt rt _ =>
        B.R_func (Y'.c t t' k k' w' mY (Γ.res k (Γ.res hq γ)) γt (Γ.res_R k _) rt)
          (B.res_R (edge rt (A.res_R rt a)) b)⟩
    have E : Γ.R (K.refl t) (Γ.res k (Γ.res hq γ)) (Γ.res ht γ) :=
      Γ.R_func (Γ.R_trans (Γ.res_R hq γ) (Γ.res_R k (Γ.res hq γ))) (Γ.res_R ht γ)
    have eE : A.R E a (A.res E a) := A.res_R E a
    have bE : B.R (edge E eE) b (B.res (edge E eE) b) := B.res_R _ b
    have eE2 : (Ty.plus A).R E (plusUnit A a) (plusUnit A (A.res E a)) := plusUnit_R eE
    have f₁ := plusUnit_R (A := Ty.plus A) (r := Γ.res_R k (Γ.res hq γ)) ea
    have f₂ := plusUnit_R (A := Ty.plus A) (r := E) eE2
    have eF := (Ty.sheafify A).R_trans (r₁ := Γ.res_R hq γ)
      (r₂ := Γ.R_trans (Γ.res_R k (Γ.res hq γ)) E) eG
      ((Ty.sheafify A).R_trans (r₁ := Γ.res_R k (Γ.res hq γ)) (r₂ := E) f₁ f₂)
    refine ⟨A.res E a, B.res (edge E eE) b, eF, ?_, ?_⟩
    · intro c hF
      subst hF
      exact A.R_trans (A.res_R _ c) eE
    have g₁ := depUnit_R (Ty.plusDep B) (r := Γ.res_R k (Γ.res hq γ)) ea eb
    have g₂ := depUnit_R (Ty.plusDep B) eE2 (depUnit_R B eE bE)
    exact (Ty.sheafDep B).R_trans (γ₂ := ⟨Γ.res hq γ, plusUnit (Ty.plus A) G⟩)
      (r₁ := ⟨Γ.res_R hq γ, eG⟩) eY ((Ty.sheafDep B).R_trans g₁ g₂)

end Dep


end SheafModel
