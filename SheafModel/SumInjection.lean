/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.EmptyCover

/-!
# The injections into the sum code

`inlDescent x` is the element `(true, x, ⊥)` of the sum code. The third component is a function on the proofs of `true = false`; such a
proof gives `A`, and under `A` every sheaf has an element (`Ty.IsSheaf.ofEmptyCover`). The injections are injective and disjoint
up to `A`.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K : BasePreorder.{u}} [Topology K] {Γ : Ctx (BasePreorder.lift K)} {Goal : Prop} (hJ : Topology.PointedCollapsing K Goal)

include hJ in
/-- At a stage below the Boolean `true`, an element of `b = false` is absurd. -/
theorem sumFalse_absurd {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {δ : (Γ2 Γ).V p}
    {ε : (Γ3 K Γ).V q} (r : (Γ3 K Γ).R h ⟨δ, (boolElΓ K (Γ2 Γ) true).V p δ⟩ ε)
    (i : (ElCode (Tm.descentCode (sumI K Γ false))).V q ε) : Goal := by
  have e₁ := ((ElDescent.descentIdIso _ _ _).to q ε i).down.down
  have h₁ := (elcCodeIso (setoidPresheafOf (boolTy K))).inv_R (γ := ⟨⟩) (γ' := ⟨⟩) trivial e₁
  have h₂ := (elcCodeIso (setoidPresheafOf (boolTy K))).inv_R (γ := ⟨⟩) (γ' := ⟨⟩) trivial r.snd
  have h₄ := (setoidPresheafOf (boolTy K)).R_func (boolNum_R K h true) h₂
  exact boolNum_ne hJ ((setoidPresheafOf (boolTy K)).R_trans (h' := K.refl q.down) h₄ h₁)

include hJ in
/-- The vacuous function on the elements of `b = false`, at `b = true`. -/
noncomputable def inlAbs {p : (BasePreorder.lift K).P} (δ : (Γ2 Γ).V p) :
    Ty.PiV (ElCode (Tm.descentCode (sumI K Γ false))) (ElDescent (((sumY Γ).sub (wk _)).sub (wk _))) p
      ⟨δ, (boolElΓ K (Γ2 Γ) true).V p δ⟩ :=
  ⟨fun _ _ _ r i => (Ty.IsSheaf.elDescent _).ofEmptyCover hJ.lift.collapse (sumFalse_absurd hJ r i) _,
    fun _ _ _ _ _ _ r _ i _ _ =>
      (Ty.IsSheaf.elDescent _).R_ofEmptyCover hJ.lift.collapse (sumFalse_absurd hJ r i) _ _ _⟩

/-- The pair of functions of the left injection. -/
noncomputable def inlIn {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (x : (ElDescent (sumX Γ)).V p δ) :
    (Ty.sigma (ElDescent (sumP₁ K Γ)) (ElDescent ((sumP₂ K Γ).sub (wk _)))).V p
      ⟨δ, (boolElΓ K (Γ2 Γ) true).V p δ⟩ :=
  ⟨(ElDescent.descentPiIso _ _).inv p _ (inlFun x), (ElDescent.descentPiIso _ _).inv p _ (inlAbs hJ δ)⟩

/-- The left injection, as a Boolean with a pair of functions. -/
noncomputable def inlPair {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (x : (ElDescent (sumX Γ)).V p δ) :
    (Ty.sigma (ElDescent (boolΓ K (Γ2 Γ))) (ElDescent (sumPr K Γ))).V p δ :=
  ⟨(boolElΓ K (Γ2 Γ) true).V p δ,
    (ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv p _ (inlIn hJ x)⟩

/-- **The left injection into the sum code with descent data.** -/
noncomputable def inlDescent {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (x : (ElDescent (sumX Γ)).V p δ) :
    (ElDescent (sumGeneric K Γ)).V p δ :=
  (ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv p δ (inlPair hJ x)

/-- **The left injection is natural.** -/
theorem inlDescent_R {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {δ : (Γ2 Γ).V p}
    {δ' : (Γ2 Γ).V q} (r : (Γ2 Γ).R h δ δ') {x : (ElDescent (sumX Γ)).V p δ}
    {x' : (ElDescent (sumX Γ)).V q δ'} (e : (ElDescent (sumX Γ)).R r x x') :
    (ElDescent (sumGeneric K Γ)).R r (inlDescent hJ x) (inlDescent hJ x') := by
  have rb := (boolElΓ K (Γ2 Γ) true).R r
  refine (ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv_R r ⟨rb, ?_⟩
  refine (ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv_R (edge r rb) ⟨?_, ?_⟩
  · refine (ElDescent.descentPiIso _ _).inv_R (edge r rb) ?_
    intro s h' ε r' _
    exact (ElDescent (sumX Γ)).R_func ((ElDescent (sumX Γ)).res_R ((Γ2 Γ).R_trans r r'.fst) x)
      ((ElDescent (sumX Γ)).R_trans e ((ElDescent (sumX Γ)).res_R r'.fst x'))
  · refine (ElDescent.descentPiIso _ _).inv_R (edge r rb) ?_
    intro s h' ε r' i
    exact (Ty.IsSheaf.elDescent _).R_ofEmptyCover hJ.lift.collapse (sumFalse_absurd hJ r' i) _ _ _

include hJ in
/-- At a stage below the Boolean `false`, an element of `b = true` is absurd. -/
theorem sumTrue_absurd {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {δ : (Γ2 Γ).V p}
    {ε : (Γ3 K Γ).V q} (r : (Γ3 K Γ).R h ⟨δ, (boolElΓ K (Γ2 Γ) false).V p δ⟩ ε)
    (i : (ElCode (Tm.descentCode (sumI K Γ true))).V q ε) : Goal := by
  have e₁ := ((ElDescent.descentIdIso _ _ _).to q ε i).down.down
  have h₁ := (elcCodeIso (setoidPresheafOf (boolTy K))).inv_R (γ := ⟨⟩) (γ' := ⟨⟩) trivial e₁
  have h₂ := (elcCodeIso (setoidPresheafOf (boolTy K))).inv_R (γ := ⟨⟩) (γ' := ⟨⟩) trivial r.snd
  have h₄ := (setoidPresheafOf (boolTy K)).R_func (boolNum_R K h false) h₂
  exact boolNum_ne hJ ((setoidPresheafOf (boolTy K)).R_symm
    ((setoidPresheafOf (boolTy K)).R_trans (h' := K.refl q.down) h₄ h₁))

/-- The vacuous function on the elements of `b = true`, at `b = false`. -/
noncomputable def inrAbs {p : (BasePreorder.lift K).P} (δ : (Γ2 Γ).V p) :
    Ty.PiV (ElCode (Tm.descentCode (sumI K Γ true))) (ElDescent (((sumX Γ).sub (wk _)).sub (wk _))) p
      ⟨δ, (boolElΓ K (Γ2 Γ) false).V p δ⟩ :=
  ⟨fun _ _ _ r i => (Ty.IsSheaf.elDescent _).ofEmptyCover hJ.lift.collapse (sumTrue_absurd hJ r i) _,
    fun _ _ _ _ _ _ r _ i _ _ =>
      (Ty.IsSheaf.elDescent _).R_ofEmptyCover hJ.lift.collapse (sumTrue_absurd hJ r i) _ _ _⟩

/-- The pair of functions of the right injection. -/
noncomputable def inrIn {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (y : (ElDescent (sumY Γ)).V p δ) :
    (Ty.sigma (ElDescent (sumP₁ K Γ)) (ElDescent ((sumP₂ K Γ).sub (wk _)))).V p
      ⟨δ, (boolElΓ K (Γ2 Γ) false).V p δ⟩ :=
  ⟨(ElDescent.descentPiIso _ _).inv p _ (inrAbs hJ δ), (ElDescent.descentPiIso _ _).inv p _ (inrFun y)⟩

/-- The right injection, as a Boolean with a pair of functions. -/
noncomputable def inrPair {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (y : (ElDescent (sumY Γ)).V p δ) :
    (Ty.sigma (ElDescent (boolΓ K (Γ2 Γ))) (ElDescent (sumPr K Γ))).V p δ :=
  ⟨(boolElΓ K (Γ2 Γ) false).V p δ,
    (ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv p _ (inrIn hJ y)⟩

/-- **The right injection into the sum code with descent data.** -/
noncomputable def inrDescent {p : (BasePreorder.lift K).P} {δ : (Γ2 Γ).V p} (y : (ElDescent (sumY Γ)).V p δ) :
    (ElDescent (sumGeneric K Γ)).V p δ :=
  (ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv p δ (inrPair hJ y)

/-- **The right injection is natural.** -/
theorem inrDescent_R {p q : (BasePreorder.lift K).P} {h : (BasePreorder.lift K).le q p} {δ : (Γ2 Γ).V p}
    {δ' : (Γ2 Γ).V q} (r : (Γ2 Γ).R h δ δ') {y : (ElDescent (sumY Γ)).V p δ}
    {y' : (ElDescent (sumY Γ)).V q δ'} (e : (ElDescent (sumY Γ)).R r y y') :
    (ElDescent (sumGeneric K Γ)).R r (inrDescent hJ y) (inrDescent hJ y') := by
  have rb := (boolElΓ K (Γ2 Γ) false).R r
  refine (ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).inv_R r ⟨rb, ?_⟩
  refine (ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).inv_R (edge r rb) ⟨?_, ?_⟩
  · refine (ElDescent.descentPiIso _ _).inv_R (edge r rb) ?_
    intro s h' ε r' i
    exact (Ty.IsSheaf.elDescent _).R_ofEmptyCover hJ.lift.collapse (sumTrue_absurd hJ r' i) _ _ _
  · refine (ElDescent.descentPiIso _ _).inv_R (edge r rb) ?_
    intro s h' ε r' _
    exact (ElDescent (sumY Γ)).R_func ((ElDescent (sumY Γ)).res_R ((Γ2 Γ).R_trans r r'.fst) y)
      ((ElDescent (sumY Γ)).R_trans e ((ElDescent (sumY Γ)).res_R r'.fst y'))

include hJ in
/-- **The injections are disjoint**, at related pairs of codes. -/
theorem inlDescent_inrDescent_R {p : (BasePreorder.lift K).P} {δ δ' : (Γ2 Γ).V p}
    (r : (Γ2 Γ).R ((BasePreorder.lift K).refl p) δ δ') (x : (ElDescent (sumX Γ)).V p δ)
    (y : (ElDescent (sumY Γ)).V p δ')
    (e : (ElDescent (sumGeneric K Γ)).R r (inlDescent hJ x) (inrDescent hJ y)) : Goal := by
  have e₁ := ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_R _ e).fst
  have t₁ := ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_inv p δ (inlPair hJ x)).fst
  have t₂ := ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_inv p δ' (inrPair hJ y)).fst
  have e₂ := (ElDescent (boolΓ K (Γ2 Γ))).R_trans ((ElDescent (boolΓ K (Γ2 Γ))).R_symm t₁)
    ((ElDescent (boolΓ K (Γ2 Γ))).R_trans e₁ t₂)
  have h₁ := (elcCodeIso (setoidPresheafOf (boolTy K))).inv_R (γ := ⟨⟩) (γ' := ⟨⟩) trivial e₂
  exact boolNum_ne hJ h₁

/-- **The left injection is injective**, at related pairs of codes. -/
theorem inlDescent_inj_R {p : (BasePreorder.lift K).P} {δ δ' : (Γ2 Γ).V p}
    (r : (Γ2 Γ).R ((BasePreorder.lift K).refl p) δ δ') {x : (ElDescent (sumX Γ)).V p δ}
    {x' : (ElDescent (sumX Γ)).V p δ'} (e : (ElDescent (sumGeneric K Γ)).R r (inlDescent hJ x) (inlDescent hJ x')) :
    (ElDescent (sumX Γ)).R r x x' := by
  have S := (Ty.sigma (ElDescent (boolΓ K (Γ2 Γ))) (ElDescent (sumPr K Γ))).R_trans
    ((Ty.sigma _ _).R_symm ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_inv p δ
      (inlPair hJ x)))
    ((Ty.sigma _ _).R_trans ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_R _ e)
      ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_inv p δ' (inlPair hJ x')))
  have S₂ := (Ty.sigma (ElDescent (sumP₁ K Γ)) (ElDescent ((sumP₂ K Γ).sub (wk _)))).R_trans
    ((Ty.sigma _ _).R_symm ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to_inv p _
      (inlIn hJ x)))
    ((Ty.sigma _ _).R_trans ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to_R _ S.snd)
      ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to_inv p _ (inlIn hJ x')))
  have S₃ := (Ty.pi _ _).R_trans ((Ty.pi _ _).R_symm ((ElDescent.descentPiIso _ _).to_inv p _ (inlFun x)))
    ((Ty.pi _ _).R_trans ((ElDescent.descentPiIso _ _).to_R _ S₂.fst)
      ((ElDescent.descentPiIso _ _).to_inv p _ (inlFun x')))
  have a : (ElCode (Tm.descentCode (sumI K Γ true))).V p ⟨δ', (boolElΓ K (Γ2 Γ) true).V p δ'⟩ :=
    (ElDescent.descentIdIso _ _ _).inv p _ ⟨⟨(ElDescent (boolΓ K (Γ2 Γ))).R_refl p δ' _⟩⟩
  have v : (ElDescent (sumX Γ)).R ((Γ2 Γ).R_refl p δ') ((ElDescent (sumX Γ)).res r x)
      ((ElDescent (sumX Γ)).res ((Γ2 Γ).R_refl p δ') x') :=
    S₃ p ((BasePreorder.lift K).refl p) _ ((Γ3 K Γ).R_refl p _) a
  exact (ElDescent (sumX Γ)).R_trans ((ElDescent (sumX Γ)).res_R r x)
    ((ElDescent (sumX Γ)).R_trans v
      ((ElDescent (sumX Γ)).R_symm ((ElDescent (sumX Γ)).res_R ((Γ2 Γ).R_refl p δ') x')))

/-- **The right injection is injective**, at related pairs of codes. -/
theorem inrDescent_inj_R {p : (BasePreorder.lift K).P} {δ δ' : (Γ2 Γ).V p}
    (r : (Γ2 Γ).R ((BasePreorder.lift K).refl p) δ δ') {y : (ElDescent (sumY Γ)).V p δ}
    {y' : (ElDescent (sumY Γ)).V p δ'} (e : (ElDescent (sumGeneric K Γ)).R r (inrDescent hJ y) (inrDescent hJ y')) :
    (ElDescent (sumY Γ)).R r y y' := by
  have S := (Ty.sigma (ElDescent (boolΓ K (Γ2 Γ))) (ElDescent (sumPr K Γ))).R_trans
    ((Ty.sigma _ _).R_symm ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_inv p δ
      (inrPair hJ y)))
    ((Ty.sigma _ _).R_trans ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_R _ e)
      ((ElDescent.descentSigmaIso (boolΓ K (Γ2 Γ)) (sumPr K Γ)).to_inv p δ' (inrPair hJ y')))
  have S₂ := (Ty.sigma (ElDescent (sumP₁ K Γ)) (ElDescent ((sumP₂ K Γ).sub (wk _)))).R_trans
    ((Ty.sigma _ _).R_symm ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to_inv p _
      (inrIn hJ y)))
    ((Ty.sigma _ _).R_trans ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to_R _ S.snd)
      ((ElDescent.descentSigmaIso (sumP₁ K Γ) ((sumP₂ K Γ).sub (wk _))).to_inv p _ (inrIn hJ y')))
  have S₃ := (Ty.pi _ _).R_trans ((Ty.pi _ _).R_symm ((ElDescent.descentPiIso _ _).to_inv p _ (inrFun y)))
    ((Ty.pi _ _).R_trans ((ElDescent.descentPiIso _ _).to_R (edge r S.fst) S₂.snd)
      ((ElDescent.descentPiIso _ _).to_inv p _ (inrFun y')))
  have a : (ElCode (Tm.descentCode (sumI K Γ false))).V p ⟨δ', (boolElΓ K (Γ2 Γ) false).V p δ'⟩ :=
    (ElDescent.descentIdIso _ _ _).inv p _ ⟨⟨(ElDescent (boolΓ K (Γ2 Γ))).R_refl p δ' _⟩⟩
  have v : (ElDescent (sumY Γ)).R ((Γ2 Γ).R_refl p δ') ((ElDescent (sumY Γ)).res r y)
      ((ElDescent (sumY Γ)).res ((Γ2 Γ).R_refl p δ') y') :=
    S₃ p ((BasePreorder.lift K).refl p) _ ((Γ3 K Γ).R_refl p _) a
  exact (ElDescent (sumY Γ)).R_trans ((ElDescent (sumY Γ)).res_R r y)
    ((ElDescent (sumY Γ)).R_trans v
      ((ElDescent (sumY Γ)).R_symm ((ElDescent (sumY Γ)).res_R ((Γ2 Γ).R_refl p δ') y')))

end SheafModel
