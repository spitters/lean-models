/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SumCode

/-!
# The components of an injection

The first component of `inl x` is the constant function `x` on the proofs of `b = true` (`inlFun`); `inrFun` is its counterpart for
the second.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

/-- A relation from `x` along a composite and a relation from `x` along its first edge give a
relation along the second edge. -/
theorem tyR_desc {K' : BasePreorder.{u}} {Δ : Ctx K'} (A : Ty Δ) {p q s : K'.P} {h : K'.le q p}
    {h' : K'.le s q} {δ : Δ.V p} {δ₁ : Δ.V q} {δ₂ : Δ.V s} {r₁ : Δ.R h δ δ₁} (r' : Δ.R h' δ₁ δ₂)
    {r₂ : Δ.R (K'.trans h' h) δ δ₂} {x : A.V p δ} {y₁ : A.V q δ₁} {y₂ : A.V s δ₂}
    (e₁ : A.R r₁ x y₁) (e₂ : A.R r₂ x y₂) : A.R r' y₁ y₂ :=
  A.R_trans (A.res_R r' y₁) (A.R_func (A.R_trans e₁ (A.res_R r' y₁)) e₂)

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx (BasePreorder.lift K)}

/-- The constant function at the restrictions of `x`, on the elements of `b = true`. -/
noncomputable def inlFun {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (x : (ElDescent (sumX Γ)).V p δ) :
    Ty.PiV (ElCode (Tm.descentCode (sumI K Γ true))) (ElDescent (((sumX Γ).sub (wk _)).sub (wk _))) p
      ⟨δ, (boolElΓ K (Γ2 Γ) true).V p δ⟩ :=
  ⟨fun _ _ _ r _ => (ElDescent (sumX Γ)).res r.fst x,
    fun _ _ _ _ _ _ r r' _ _ _ => tyR_desc (ElDescent (sumX Γ)) r'.fst
      ((ElDescent (sumX Γ)).res_R r.fst x) ((ElDescent (sumX Γ)).res_R ((Γ3 K Γ).R_trans r r').fst x)⟩

/-- The constant function at the restrictions of `y`, on the elements of `b = false`. -/
noncomputable def inrFun {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (y : (ElDescent (sumY Γ)).V p δ) :
    Ty.PiV (ElCode (Tm.descentCode (sumI K Γ false))) (ElDescent (((sumY Γ).sub (wk _)).sub (wk _))) p
      ⟨δ, (boolElΓ K (Γ2 Γ) false).V p δ⟩ :=
  ⟨fun _ _ _ r _ => (ElDescent (sumY Γ)).res r.fst y,
    fun _ _ _ _ _ _ r r' _ _ _ => tyR_desc (ElDescent (sumY Γ)) r'.fst
      ((ElDescent (sumY Γ)).res_R r.fst y) ((ElDescent (sumY Γ)).res_R ((Γ3 K Γ).R_trans r r').fst y)⟩

end SheafModel
