/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesPi

/-!
# Soundness of the rules of the natural numbers in a full model

`natDF`, `zeroDF`, `succDF`, `recDF`, `iotaZero`, `iotaSucc`: each rule takes the interpretations of its premises to
the interpretation of its conclusion.

The motive of a recursion is the Kripke family of the codes of `C` under the binder (`natMotive`); the step is a
`StepSection` whose value at a later stage is the element of `s` at the valuation extended by the predecessor and the
value at the predecessor (`natStep₁`, `natStep₂`), in the code of the motive at the successor, which `C.instSucc`
denotes there (`denotesTy_instSucc`).
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## What the terms of the natural numbers denote -/

theorem denotesTy_nat {m : Nat} (p : K.P) (ρ : Valuation M.C p m) : DenotesTy M .nat p ρ 1 (M.nat.natC p) :=
  Or.inl (cl_of rfl)

theorem denotes_zero {m : Nat} (p : K.P) (ρ : Valuation M.C p m) :
    Denotes M .zero p ρ 1 (M.nat.natC p) (M.nat.zero p) :=
  Or.inl (cl_of rfl)

theorem denotes_succ {m : Nat} {e : Tm m} {p : K.P} {ρ : Valuation M.C p m} {x₀ : (M.C.S p).El (M.nat.natC p)}
    (he : Denotes M e p ρ 1 (M.nat.natC p) x₀) :
    Denotes M (.succ e) p ρ 1 (M.C.resU (K.refl p) (M.nat.natC p)) ((M.nat.succ p).f (K.refl p) (atR M.C x₀)) :=
  Or.inl (cl_of ⟨x₀, he, rfl⟩)

/-- The successor as an element of the code of the natural numbers. -/
def succEl {p : K.P} (x : (M.C.S p).El (M.nat.natC p)) : (M.C.S p).El (M.nat.natC p) :=
  (M.C.S p).cast (M.C.resU_refl (M.nat.natC p)) ((M.nat.succ p).f (K.refl p) (atR M.C x))

theorem succEl_related {p : K.P} (x : (M.C.S p).El (M.nat.natC p)) :
    Related (M.C.S p) ((M.nat.succ p).f (K.refl p) (atR M.C x)) (succEl x) :=
  Related.cast _ _

theorem denotes_succEl {m : Nat} {e : Tm m} {p : K.P} {ρ : Valuation M.C p m} {x₀ : (M.C.S p).El (M.nat.natC p)}
    (he : Denotes M e p ρ 1 (M.nat.natC p) x₀) : Denotes M (.succ e) p ρ 1 (M.nat.natC p) (succEl x₀) :=
  elW_closed (denotes_succ he) (valueRel_iff.mpr (succEl_related x₀))

theorem denotes_natRec {m : Nat} {l : Nat} {C : Tm (m + 1)} {z e : Tm m} {s : Tm (m + 2)} {p : K.P}
    {ρ : Valuation M.C p m} {C₀ : KripkeFamily M.C (M.nat.natC p) l} {z₀ : (M.C.S p).El (C₀.at (M.nat.zero p))}
    {s₀ : StepSection M.C C₀ (M.nat.succ p)} {x₀ : (M.C.S p).El (M.nat.natC p)}
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.nat.natC p))),
      DenotesTy M C q (extendAt ρ (M.nat.natC p) hq y) l (C₀.fam hq y))
    (hz : Denotes M z p ρ l (C₀.at (M.nat.zero p)) z₀)
    (hs : ∀ (q : K.P) (hq : K.le q p) (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p)))
      (y : (M.C.S q).El (C₀.fam hq k)),
      Denotes M s q (extendValuation (extendAt ρ (M.nat.natC p) hq k) ⟨l, C₀.fam hq k, y⟩) l
        (C₀.fam hq ((M.nat.succ p).f hq k)) (s₀.f hq k y))
    (he : Denotes M e p ρ 1 (M.nat.natC p) x₀) :
    Denotes M (.natRec l C z s e) p ρ l (C₀.fam (K.refl p) (atR M.C x₀))
      ((M.nat.natRec C₀ z₀ s₀).f (K.refl p) (atR M.C x₀)) :=
  Or.inl (cl_of ⟨C₀, z₀, s₀, x₀, hC, hz, hs, he, rfl⟩)

/-- A Kripke function has related values at related elements of one stage. -/
theorem kripkeFunction_related {p : K.P} {ℓ ℓ' : Nat} {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'}
    (f : KripkeFunction M.C A B) {q : K.P} (hq : K.le q p) {y y' : (M.C.S q).El (M.C.resU hq A)}
    (r : Related (M.C.S q) y y') : Related (M.C.S q) (f.f hq y) (f.f hq y') :=
  ⟨_, f.resp hq (Related.eqv r)⟩

/-! ## The motive at the successor -/

/-- The successor of the variable of the predecessor denotes the successor of its value, at every later stage. -/
theorem denotes_succ_var {m : Nat} {p q : K.P} (hq : K.le q p) (ρ' : Valuation M.C q m)
    (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p))) (w : Value M.C q) :
    Denotes M (.succ (.var (Fin.succ fz))) q
      (extendValuation (extendValuation ρ' ⟨1, M.C.resU hq (M.nat.natC p), k⟩) w) 1
      (M.C.resU hq (M.nat.natC p)) ((M.nat.succ p).f hq k) := by
  have hv : Denotes M (.var (Fin.succ fz)) q
      (extendValuation (extendValuation ρ' ⟨1, M.C.resU hq (M.nat.natC p), k⟩) w) 1
      (M.C.resU hq (M.nat.natC p)) k := Or.inl (cl_of rfl)
  have hv' := elW_closed hv (valueRel_cast (M.nat.nat_along hq) k)
  refine elW_closed (denotes_succ hv') (valueRel_iff.mpr (Related.symm ?_))
  exact M.nat.succ_along hq (K.refl q) k (atR M.C _) (Related.trans (Related.cast _ k) (Related.cast _ _))

/-- The substitution of `Tm.instSucc` denotes the valuation extended by the successor. -/
theorem substDenotes_instSucc {m : Nat} {p q : K.P} (hq : K.le q p) (ρ' : Valuation M.C q m)
    (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p))) (w : Value M.C q) :
    SubstDenotes (M := M) (fcases (.succ (.var (Fin.succ fz))) (fun i => .var i.succ.succ))
      (extendValuation (extendValuation ρ' ⟨1, M.C.resU hq (M.nat.natC p), k⟩) w)
      (extendValuation ρ' ⟨1, M.C.resU hq (M.nat.natC p), (M.nat.succ p).f hq k⟩) :=
  fcases (denotes_succ_var hq ρ' k w) (fun i => Or.inl (cl_of (rfl : Canon M (.var i.succ.succ) q
    (extendValuation (extendValuation ρ' ⟨1, M.C.resU hq (M.nat.natC p), k⟩) w) _)))

/-- **`C.instSucc` denotes the code of `C` at the successor**, in the context of the predecessor and the induction
hypothesis. -/
theorem denotesTy_instSucc {m : Nat} (C : Tm (m + 1)) {p q : K.P} (hq : K.le q p) (ρ' : Valuation M.C q m)
    (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p))) (w : Value M.C q) {ℓ : Nat} {T : (M.C.S q).U ℓ} :
    DenotesTy M C.instSucc q (extendValuation (extendValuation ρ' ⟨1, M.C.resU hq (M.nat.natC p), k⟩) w) ℓ T ↔
      DenotesTy M C q (extendValuation ρ' ⟨1, M.C.resU hq (M.nat.natC p), (M.nat.succ p).f hq k⟩) ℓ T :=
  denotesTy_subst (substDenotes_instSucc hq ρ' k w)

/-! ## The step of a recursion -/

variable {m : Nat} {Γ : Ctx m}

/-- The valuation of the step is valid. -/
theorem valid_step {C : Tm (m + 1)} {l : Nat} {p : K.P} {ρ : Valuation M.C p m} (h : Valid M Γ p ρ)
    {C₀ : KripkeFamily M.C (M.nat.natC p) l}
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.nat.natC p))),
      DenotesTy M C q (extendAt ρ (M.nat.natC p) hq y) l (C₀.fam hq y))
    {q : K.P} (hq : K.le q p) (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p))) (y : (M.C.S q).El (C₀.fam hq k)) :
    Valid M ((Γ.snoc .nat).snoc C) q (extendValuation (extendAt ρ (M.nat.natC p) hq k) ⟨l, C₀.fam hq k, y⟩) :=
  valid_ext (valid_extendAt h (denotesTy_nat p ρ) hq k) (hC q hq k)

/-- The type of the step denotes the motive at the successor. -/
theorem denotesTy_step {C : Tm (m + 1)} {l : Nat} {p : K.P} {ρ : Valuation M.C p m}
    {C₀ : KripkeFamily M.C (M.nat.natC p) l}
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.nat.natC p))),
      DenotesTy M C q (extendAt ρ (M.nat.natC p) hq y) l (C₀.fam hq y))
    {q : K.P} (hq : K.le q p) (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p))) (y : (M.C.S q).El (C₀.fam hq k)) :
    DenotesTy M C.instSucc q (extendValuation (extendAt ρ (M.nat.natC p) hq k) ⟨l, C₀.fam hq k, y⟩) l
      (C₀.fam hq ((M.nat.succ p).f hq k)) :=
  (denotesTy_instSucc C hq _ k _).mpr (hC q hq ((M.nat.succ p).f hq k))

/-- The restriction of the valuation of the step is the valuation of the step at the later stage, at related
arguments. -/
theorem valuationRel_step_res {l : Nat} {p q s : K.P} (ρ : Valuation M.C p m)
    (C₀ : KripkeFamily M.C (M.nat.natC p) l) (hq : K.le q p) (h' : K.le s q)
    (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p))) (y : (M.C.S q).El (C₀.fam hq k))
    (k' : (M.C.S s).El (M.C.resU (K.trans h' hq) (M.nat.natC p))) (y' : (M.C.S s).El (C₀.fam (K.trans h' hq) k'))
    (rk : Related (M.C.S s) (M.C.resEl h' k) k') (ry : Related (M.C.S s) (M.C.resEl h' y) y') :
    ValuationRel
      (restrictValuation h' (extendValuation (extendAt ρ (M.nat.natC p) hq k) ⟨l, C₀.fam hq k, y⟩))
      (extendValuation (extendAt ρ (M.nat.natC p) (K.trans h' hq) k') ⟨l, C₀.fam (K.trans h' hq) k', y'⟩) :=
  fcases (valueRel_iff.mpr ry) (fcases (valueRel_iff.mpr rk) (fun i => valueRel_restrictValue_trans hq h' (ρ i)))

/-- The valuations of the step at related arguments of one stage are related. -/
theorem valuationRel_step {l : Nat} {p q : K.P} (ρ : Valuation M.C p m)
    (C₀ : KripkeFamily M.C (M.nat.natC p) l) (hq : K.le q p)
    (k k' : (M.C.S q).El (M.C.resU hq (M.nat.natC p))) (y : (M.C.S q).El (C₀.fam hq k))
    (y' : (M.C.S q).El (C₀.fam hq k')) (rk : Related (M.C.S q) k k') (ry : Related (M.C.S q) y y') :
    ValuationRel
      (extendValuation (extendAt ρ (M.nat.natC p) hq k) ⟨l, C₀.fam hq k, y⟩)
      (extendValuation (extendAt ρ (M.nat.natC p) hq k') ⟨l, C₀.fam hq k', y'⟩) :=
  valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr rk))
    (valueRel_iff.mpr ry)

/-- **The step of a recursion as a `StepSection`**, from the first side of a judgement in the context of the
predecessor and the induction hypothesis, over a motive whose values the type `C` denotes. -/
def natStep₁ {C : Tm (m + 1)} {s s' : Tm (m + 2)} {l : Nat}
    (ss : Interp M ((Γ.snoc .nat).snoc C) s s' C.instSucc) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) (C₀ : KripkeFamily M.C (M.nat.natC p) l)
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.nat.natC p))),
      DenotesTy M C q (extendAt ρ (M.nat.natC p) hq y) l (C₀.fam hq y)) :
    StepSection M.C C₀ (M.nat.succ p) where
  f hq k y := ss.el₁ _ _ (valid_step h hC hq k y) _ (denotesTy_step hC hq k y)
  coh := fun {_ _} hq h' k y k' y' rk ry => valueRel_iff.mp (ss.el₁_res h' (valid_step h hC hq k y)
    (valid_step h hC (K.trans h' hq) k' y') (valuationRel_step_res ρ C₀ hq h' k y k' y' rk ry) _ _
    (denotesTy_step hC hq k y) (denotesTy_step hC (K.trans h' hq) k' y'))

/-- The step of a recursion as a `StepSection`, from the second side. -/
def natStep₂ {C : Tm (m + 1)} {s s' : Tm (m + 2)} {l : Nat}
    (ss : Interp M ((Γ.snoc .nat).snoc C) s s' C.instSucc) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) (C₀ : KripkeFamily M.C (M.nat.natC p) l)
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.nat.natC p))),
      DenotesTy M C q (extendAt ρ (M.nat.natC p) hq y) l (C₀.fam hq y)) :
    StepSection M.C C₀ (M.nat.succ p) where
  f hq k y := ss.el₂ _ _ (valid_step h hC hq k y) _ (denotesTy_step hC hq k y)
  coh := fun {_ _} hq h' k y k' y' rk ry => valueRel_iff.mp (ss.el₂_res h' (valid_step h hC hq k y)
    (valid_step h hC (K.trans h' hq) k' y') (valuationRel_step_res ρ C₀ hq h' k y k' y' rk ry) _ _
    (denotesTy_step hC hq k y) (denotesTy_step hC (K.trans h' hq) k' y'))

/-- The steps of the two sides are related. -/
theorem natStep_along {C : Tm (m + 1)} {s s' : Tm (m + 2)} {l : Nat}
    (ss : Interp M ((Γ.snoc .nat).snoc C) s s' C.instSucc) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) (C₀ : KripkeFamily M.C (M.nat.natC p) l)
    (hC : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.nat.natC p))),
      DenotesTy M C q (extendAt ρ (M.nat.natC p) hq y) l (C₀.fam hq y)) :
    StepAlong M.C (K.refl p) (natStep₁ ss p ρ h C₀ hC) (natStep₂ ss p ρ h C₀ hC) :=
  fun {_} h' k y k₁ y₁ rk ry => Related.trans
    (valueRel_iff.mp (ss.el₁_congr (valid_step h hC (K.trans h' (K.refl p)) k y) (valid_step h hC h' k₁ y₁)
      (valuationRel_step ρ C₀ h' k k₁ y y₁ rk ry) _ _ (denotesTy_step hC (K.trans h' (K.refl p)) k y)
      (denotesTy_step hC h' k₁ y₁)))
    (ss.el_rel _ _ (valid_step h hC h' k₁ y₁) _ (denotesTy_step hC h' k₁ y₁))

/-! ## The rules -/

/-- `Der.natDF`. -/
def natDF : Interp M Γ .nat .nat (.sort 1) :=
  Interp.mkTy (fun p _ _ => M.nat.natC p) (fun p _ _ => M.nat.natC p) (fun p ρ _ => denotesTy_nat p ρ)
    (fun p ρ _ => denotesTy_nat p ρ) (fun p _ _ => (M.C.S p).codeEq_refl _)

/-- `Der.zeroDF`. -/
def zeroDF : Interp M Γ .zero .zero .nat :=
  Interp.mk (fun p _ _ => M.nat.natC p) (fun p _ _ => M.nat.zero p) (fun p _ _ => M.nat.zero p)
    (fun p ρ _ => denotesTy_nat p ρ) (fun p ρ _ => denotes_zero p ρ) (fun p ρ _ => denotes_zero p ρ)
    (fun _ _ _ => Related.refl _)

theorem succEl_congr {p : K.P} {x x' : (M.C.S p).El (M.nat.natC p)} (r : Related (M.C.S p) x x') :
    Related (M.C.S p) (succEl (M := M) x) (succEl x') :=
  Related.trans (Related.symm (succEl_related x))
    (Related.trans (kripkeFunction_related (M.nat.succ p) (K.refl p) (atR_congr r)) (succEl_related x'))

/-- `Der.succDF`. -/
def succDF {e₁ e₂ : Tm m} (s : Interp M Γ e₁ e₂ .nat) : Interp M Γ (.succ e₁) (.succ e₂) .nat :=
  Interp.mk (fun p _ _ => M.nat.natC p)
    (fun p ρ h => succEl (s.el₁ p ρ h _ (denotesTy_nat p ρ)))
    (fun p ρ h => succEl (s.el₂ p ρ h _ (denotesTy_nat p ρ)))
    (fun p ρ _ => denotesTy_nat p ρ)
    (fun p ρ h => denotes_succEl (s.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_succEl (s.den_el₂ p ρ h _ _))
    (fun p ρ h => succEl_congr (s.el_rel p ρ h _ _))

/-- The motive of a recursion: the Kripke family of the codes of `C` over the natural numbers. -/
abbrev natMotive {C₁ C₂ : Tm (m + 1)} {l : Nat} (sC : Interp M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) : KripkeFamily M.C (M.nat.natC p) l :=
  sC.fam₁ p ρ h (M.nat.natC p) (denotesTy_nat p ρ)

/-- The type of the base case denotes the motive at zero. -/
theorem denotesTy_motive_zero {C₁ C₂ : Tm (m + 1)} {l : Nat} (sC : Interp M (Γ.snoc .nat) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M (C₁.inst .zero) p ρ l ((natMotive sC p ρ h).at (M.nat.zero p)) :=
  denotesTy_inst_fam (sC.den_fam₁ p ρ h _ _) (denotes_zero p ρ)

/-- `Der.recDF`. -/
def recDF (l : Nat) {C₁ C₂ : Tm (m + 1)} {z₁ z₂ e₁ e₂ : Tm m} {s₁ s₂ : Tm (m + 2)}
    (sC : Interp M (Γ.snoc .nat) C₁ C₂ (.sort l)) (sz : Interp M Γ z₁ z₂ (C₁.inst .zero))
    (ss : Interp M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc) (se : Interp M Γ e₁ e₂ .nat) :
    Interp M Γ (.natRec l C₁ z₁ s₁ e₁) (.natRec l C₂ z₂ s₂ e₂) (C₁.inst e₁) :=
  .el
    { val₁ := fun p ρ h => ⟨l, _, (M.nat.natRec (natMotive sC p ρ h)
        (sz.el₁ p ρ h _ (denotesTy_motive_zero sC p ρ h))
        (natStep₁ ss p ρ h _ (sC.den_fam₁ p ρ h _ _))).f (K.refl p)
        (atR M.C (se.el₁ p ρ h _ (denotesTy_nat p ρ)))⟩
      val₂ := fun p ρ h => ⟨l, _, (M.nat.natRec (natMotive sC p ρ h)
        (sz.el₂ p ρ h _ (denotesTy_motive_zero sC p ρ h))
        (natStep₂ ss p ρ h _ (sC.den_fam₁ p ρ h _ _))).f (K.refl p)
        (atR M.C (se.el₂ p ρ h _ (denotesTy_nat p ρ)))⟩
      den₁ := fun p ρ h => denotes_natRec (sC.den_fam₁ p ρ h _ _) (sz.den_el₁ p ρ h _ _)
        (fun _ hq k y => ss.den_el₁ _ _ (valid_step h (sC.den_fam₁ p ρ h _ _) hq k y) _ _)
        (se.den_el₁ p ρ h _ _)
      den₂ := fun p ρ h => denotes_natRec (sC.den_fam₁₂ p ρ h _ _) (sz.den_el₂ p ρ h _ _)
        (fun _ hq k y => ss.den_el₂ _ _ (valid_step h (sC.den_fam₁ p ρ h _ _) hq k y) _ _)
        (se.den_el₂ p ρ h _ _)
      rel := fun p ρ h => valueRel_iff.mpr (M.nat.natRec_along (K.refl p) (familyAlong_refl _)
        (elAlong_refl (sz.el_rel p ρ h _ _)) (natStep_along ss p ρ h _ _) (K.refl p) _ _
        (atR_congr (se.el_rel p ρ h _ _)))
      ty := fun p ρ h => denotesTy_inst_fam (B₀ := natMotive sC p ρ h) (sC.den_fam₁ p ρ h _ _)
        (se.den_el₁ p ρ h _ _) }

/-- The recursor at zero is the base case. -/
theorem natRec_zero_related {p : K.P} {l : Nat} (C₀ : KripkeFamily M.C (M.nat.natC p) l)
    (z₀ : (M.C.S p).El (C₀.at (M.nat.zero p))) (s₀ : StepSection M.C C₀ (M.nat.succ p)) :
    Related (M.C.S p) ((M.nat.natRec C₀ z₀ s₀).f (K.refl p) (atR M.C (M.nat.zero p))) z₀ :=
  Related.trans
    (kripkeFunction_related _ (K.refl p)
      (Related.trans (Related.symm (Related.cast _ _)) (Related.symm (M.C.resEl_refl_related _))))
    (Related.trans (M.nat.natRec_zero C₀ z₀ s₀ (K.refl p)) (M.C.resEl_refl_related z₀))

/-- `Der.iotaZero`. -/
def iotaZero (l : Nat) {C : Tm (m + 1)} {z : Tm m} {s : Tm (m + 2)}
    (sC : Interp M (Γ.snoc .nat) C C (.sort l)) (sz : Interp M Γ z z (C.inst .zero))
    (ss : Interp M ((Γ.snoc .nat).snoc C) s s C.instSucc) :
    Interp M Γ (.natRec l C z s .zero) z (C.inst .zero) :=
  Interp.mk (fun p ρ h => (natMotive sC p ρ h).at (M.nat.zero p))
    (fun p ρ h => (M.nat.natRec (natMotive sC p ρ h) (sz.el₁ p ρ h _ (denotesTy_motive_zero sC p ρ h))
      (natStep₁ ss p ρ h _ (sC.den_fam₁ p ρ h _ _))).f (K.refl p) (atR M.C (M.nat.zero p)))
    (fun p ρ h => sz.el₁ p ρ h _ (denotesTy_motive_zero sC p ρ h))
    (fun p ρ h => denotesTy_motive_zero sC p ρ h)
    (fun p ρ h => denotes_natRec (sC.den_fam₁ p ρ h _ _) (sz.den_el₁ p ρ h _ _)
      (fun _ hq k y => ss.den_el₁ _ _ (valid_step h (sC.den_fam₁ p ρ h _ _) hq k y) _ _) (denotes_zero p ρ))
    (fun p ρ h => sz.den_el₁ p ρ h _ _)
    (fun _ _ _ => natRec_zero_related _ _ _)

/-- The recursor at a successor is the step at the value of the recursor. -/
theorem natRec_succ_related {p : K.P} {l : Nat} (C₀ : KripkeFamily M.C (M.nat.natC p) l)
    (z₀ : (M.C.S p).El (C₀.at (M.nat.zero p))) (s₀ : StepSection M.C C₀ (M.nat.succ p))
    (x : (M.C.S p).El (M.nat.natC p)) :
    Related (M.C.S p) ((M.nat.natRec C₀ z₀ s₀).f (K.refl p) (atR M.C (succEl x)))
      (s₀.f (K.refl p) (atR M.C x) ((M.nat.natRec C₀ z₀ s₀).f (K.refl p) (atR M.C x))) :=
  Related.trans
    (kripkeFunction_related _ (K.refl p)
      (Related.trans (Related.symm (Related.cast _ _)) (Related.symm (succEl_related x))))
    (Related.of_eqv (M.nat.natRec_succ C₀ z₀ s₀ (K.refl p) (atR M.C x)))

/-- The step at the value of the recursor is what the instance of the step denotes. -/
theorem denotes_inst2_step {l : Nat} {e r : Tm m} {s' : Tm (m + 2)} {p : K.P}
    {ρ : Valuation M.C p m} {C₀ : KripkeFamily M.C (M.nat.natC p) l} {s₀ : StepSection M.C C₀ (M.nat.succ p)}
    {x₀ : (M.C.S p).El (M.nat.natC p)} {y₀ : (M.C.S p).El (C₀.fam (K.refl p) (atR M.C x₀))}
    (hs : ∀ (q : K.P) (hq : K.le q p) (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p)))
      (y : (M.C.S q).El (C₀.fam hq k)),
      Denotes M s' q (extendValuation (extendAt ρ (M.nat.natC p) hq k) ⟨l, C₀.fam hq k, y⟩) l
        (C₀.fam hq ((M.nat.succ p).f hq k)) (s₀.f hq k y))
    (he : Denotes M e p ρ 1 (M.nat.natC p) x₀)
    (hr : Denotes M r p ρ l (C₀.fam (K.refl p) (atR M.C x₀)) y₀) :
    Denotes M (s'.inst2 e r) p ρ l (C₀.fam (K.refl p) ((M.nat.succ p).f (K.refl p) (atR M.C x₀)))
      (s₀.f (K.refl p) (atR M.C x₀) y₀) :=
  (denotes_inst2 s' e r ρ (v := ⟨1, M.nat.natC p, x₀⟩) (w := ⟨l, C₀.fam (K.refl p) (atR M.C x₀), y₀⟩) he hr).mpr
    (denotes_resp_env (valuationRel_extendValuation (valuationRel_extendAt_refl x₀) (valueRel_refl _))
      (hs p (K.refl p) (atR M.C x₀) y₀))

/-- `Der.iotaSucc`. -/
def iotaSucc (l : Nat) {C : Tm (m + 1)} {z e : Tm m} {s : Tm (m + 2)}
    (sC : Interp M (Γ.snoc .nat) C C (.sort l)) (sz : Interp M Γ z z (C.inst .zero))
    (ss : Interp M ((Γ.snoc .nat).snoc C) s s C.instSucc) (se : Interp M Γ e e .nat) :
    Interp M Γ (.natRec l C z s (.succ e)) (s.inst2 e (.natRec l C z s e)) (C.inst (.succ e)) :=
  .el
    { val₁ := fun p ρ h => ⟨l, _, (M.nat.natRec (natMotive sC p ρ h)
        (sz.el₁ p ρ h _ (denotesTy_motive_zero sC p ρ h))
        (natStep₁ ss p ρ h _ (sC.den_fam₁ p ρ h _ _))).f (K.refl p)
        (atR M.C (succEl (se.el₁ p ρ h _ (denotesTy_nat p ρ))))⟩
      val₂ := fun p ρ h => ⟨l, _, (natStep₁ ss p ρ h (natMotive sC p ρ h) (sC.den_fam₁ p ρ h _ _)).f (K.refl p)
        (atR M.C (se.el₁ p ρ h _ (denotesTy_nat p ρ)))
        ((M.nat.natRec (natMotive sC p ρ h) (sz.el₁ p ρ h _ (denotesTy_motive_zero sC p ρ h))
          (natStep₁ ss p ρ h _ (sC.den_fam₁ p ρ h _ _))).f (K.refl p)
          (atR M.C (se.el₁ p ρ h _ (denotesTy_nat p ρ))))⟩
      den₁ := fun p ρ h => denotes_natRec (sC.den_fam₁ p ρ h _ _) (sz.den_el₁ p ρ h _ _)
        (fun _ hq k y => ss.den_el₁ _ _ (valid_step h (sC.den_fam₁ p ρ h _ _) hq k y) _ _)
        (denotes_succEl (se.den_el₁ p ρ h _ _))
      den₂ := fun p ρ h => denotes_inst2_step (s' := s)
        (s₀ := natStep₁ ss p ρ h (natMotive sC p ρ h) (sC.den_fam₁ p ρ h _ _))
        (fun _ hq k y => ss.den_el₁ _ _ (valid_step h (sC.den_fam₁ p ρ h _ _) hq k y) _ _)
        (se.den_el₁ p ρ h _ _)
        (denotes_natRec (sC.den_fam₁ p ρ h _ _) (sz.den_el₁ p ρ h _ _)
          (fun _ hq k y => ss.den_el₁ _ _ (valid_step h (sC.den_fam₁ p ρ h _ _) hq k y) _ _)
          (se.den_el₁ p ρ h _ _))
      rel := fun _ _ _ => valueRel_iff.mpr (natRec_succ_related _ _ _ _)
      ty := fun p ρ h => denotesTy_inst_fam (B₀ := natMotive sC p ρ h) (sC.den_fam₁ p ρ h _ _)
        (denotes_succEl (se.den_el₁ p ρ h _ _)) }

end Full

end SheafModel
