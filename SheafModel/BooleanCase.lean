/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.BooleanCode
import SheafModel.LocallyConstant

/-!
# The components of an element of a sum

The Boolean of an element of the sum code (`sumBool`), and the values of its two functions where the Boolean is `true` (`caseX`)
or `false` (`caseY`).
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K]

/-- Two elements of the Boolean code are related when their values are. -/
theorem boolElSub_R {Δ : Ctx (BasePreorder.lift K)} {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p}
    {δ : Δ.V p} {δ' : Δ.V q} (r : Δ.R h δ δ') {b : (ElDescent (boolΓ K Δ)).V p δ}
    {b' : (ElDescent (boolΓ K Δ)).V q δ'}
    (e : (setoidPresheafOf (boolTy K)).R h ((elcCodeIso (setoidPresheafOf (boolTy K))).inv p ⟨⟩ b).down
      ((elcCodeIso (setoidPresheafOf (boolTy K))).inv q ⟨⟩ b').down) :
    (ElDescent (boolΓ K Δ)).R r b b' := by
  have m : (ElDescent (boolΓ K Δ)).R r
      ((elcCodeIso (setoidPresheafOf (boolTy K))).to p ⟨⟩ ((elcCodeIso (setoidPresheafOf (boolTy K))).inv p ⟨⟩ b))
      ((elcCodeIso (setoidPresheafOf (boolTy K))).to q ⟨⟩ ((elcCodeIso (setoidPresheafOf (boolTy K))).inv q ⟨⟩ b')) :=
    (elcCodeIso (setoidPresheafOf (boolTy K))).to_R (γ := ⟨⟩) (γ' := ⟨⟩) trivial e
  have l₀ : (ElDescent (boolΓ K Δ)).R (Δ.R_refl p δ)
      ((elcCodeIso (setoidPresheafOf (boolTy K))).to p ⟨⟩ ((elcCodeIso (setoidPresheafOf (boolTy K))).inv p ⟨⟩ b)) b :=
    (elcCodeIso (setoidPresheafOf (boolTy K))).to_inv p ⟨⟩ b
  have l := (ElDescent (boolΓ K Δ)).R_symm l₀
  have r' : (ElDescent (boolΓ K Δ)).R (Δ.R_refl q δ')
      ((elcCodeIso (setoidPresheafOf (boolTy K))).to q ⟨⟩ ((elcCodeIso (setoidPresheafOf (boolTy K))).inv q ⟨⟩ b'))
      b' :=
    (elcCodeIso (setoidPresheafOf (boolTy K))).to_inv q ⟨⟩ b'
  exact (ElDescent (boolΓ K Δ)).R_trans l ((ElDescent (boolΓ K Δ)).R_trans m r')

variable {Γ : Ctx (BasePreorder.lift K)}

/-- The Boolean of an element of the sum code. -/
noncomputable def sumBool {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ) :
    (ElDescent (boolΓ K (Γ2 Γ))).V p δ :=
  ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to p δ z).1

/-- Its value, a locally constant Boolean. -/
noncomputable def sumF {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ) :
    (setoidPresheafOf (boolTy K)).V p.down :=
  ((elcCodeIso (setoidPresheafOf (boolTy K))).inv p ⟨⟩ (sumBool z)).down

/-- The first function of an element of the sum code. -/
noncomputable def sumFun₁ {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ) :
    Ty.PiV (ElCode (Tm.descentCode (sumI K Γ true))) (ElDescent (((sumX Γ).sub (wk _)).sub (wk _))) p
      ⟨δ, sumBool z⟩ :=
  (ElDescent.descentPiIso _ _).to p _ ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to p _
    ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to p δ z).2).1

/-- The context point below an element whose Boolean is `true` at a later stage. -/
noncomputable abbrev trueCtx {q : (BasePreorder.lift K).P} (δ' : (Γ2 Γ).V q) : (Γ3 K Γ).V q :=
  ⟨δ', (boolElΓ K (Γ2 Γ) true).V q δ'⟩

/-- The proof of `b = true` at `trueCtx`. -/
noncomputable def trueRefl {q : (BasePreorder.lift K).P} (δ' : (Γ2 Γ).V q) :
    (ElCode (Tm.descentCode (sumI K Γ true))).V q (trueCtx δ') :=
  (ElDescent.descentIdIso _ _ _).inv q _ ⟨⟨(ElDescent (boolΓ K (Γ2 Γ))).R_refl q δ' _⟩⟩

/-- **The element of the first code where the Boolean of `z` is `true`.** -/
noncomputable def caseX {p q : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ)
    (h : (BasePreorder.lift K).le q p) (eF : (setoidPresheafOf (boolTy K)).R h (sumF z) (boolNum K q.down true)) :
    (ElDescent (sumX Γ)).V q ((Γ2 Γ).res h δ) :=
  (sumFun₁ z).1 q h (trueCtx ((Γ2 Γ).res h δ))
    ⟨(Γ2 Γ).res_R h δ, boolElSub_R ((Γ2 Γ).res_R h δ) eF⟩ (trueRefl ((Γ2 Γ).res h δ))

/-- The second function of an element of the sum code. -/
noncomputable def sumFun₂ {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ) :
    Ty.PiV (ElCode (Tm.descentCode (sumI K Γ false))) (ElDescent (((sumY Γ).sub (wk _)).sub (wk _))) p
      ⟨δ, sumBool z⟩ :=
  (ElDescent.descentPiIso _ _).to p _ ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to p _
    ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to p δ z).2).2

/-- The context point below an element whose Boolean is `false` at a later stage. -/
noncomputable abbrev falseCtx {q : (BasePreorder.lift K).P} (δ' : (Γ2 Γ).V q) : (Γ3 K Γ).V q :=
  ⟨δ', (boolElΓ K (Γ2 Γ) false).V q δ'⟩

/-- The proof of `b = false` at `falseCtx`. -/
noncomputable def falseRefl {q : (BasePreorder.lift K).P} (δ' : (Γ2 Γ).V q) :
    (ElCode (Tm.descentCode (sumI K Γ false))).V q (falseCtx δ') :=
  (ElDescent.descentIdIso _ _ _).inv q _ ⟨⟨(ElDescent (boolΓ K (Γ2 Γ))).R_refl q δ' _⟩⟩

/-- **The element of the second code where the Boolean of `z` is `false`.** -/
noncomputable def caseY {p q : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (z : (ElDescent (sumGeneric K Γ)).V p δ)
    (h : (BasePreorder.lift K).le q p) (eF : (setoidPresheafOf (boolTy K)).R h (sumF z) (boolNum K q.down false)) :
    (ElDescent (sumY Γ)).V q ((Γ2 Γ).res h δ) :=
  (sumFun₂ z).1 q h (falseCtx ((Γ2 Γ).res h δ))
    ⟨(Γ2 Γ).res_R h δ, boolElSub_R ((Γ2 Γ).res_R h δ) eF⟩ (falseRefl ((Γ2 Γ).res h δ))

end SheafModel
