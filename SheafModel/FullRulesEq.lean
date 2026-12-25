/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesPi

/-!
# Soundness of the rules of equality in a full model

`eqDF`, `reflDF`, `eqRecDF`, `eqIota`: each rule takes the interpretations of its premises to the interpretation of
its conclusion. The model is extensional: `eqRec … r …` denotes the elements that `r` denotes, and the rule of the
recursor is the equality of the codes of the motive at related valuations.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## What the terms of equality denote -/

theorem denotesTy_eq {m : Nat} {l : Nat} {A a b : Tm m} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {x y : (M.C.S p).El A₀} (hA : DenotesTy M A p ρ l A₀) (ha : Denotes M a p ρ l A₀ x)
    (hb : Denotes M b p ρ l A₀ y) : DenotesTy M (.eq l A a b) p ρ 0 (M.eq.eq A₀ x y) :=
  Or.inl (cl_of ⟨A₀, x, y, hA, ha, hb, rfl⟩)

theorem denotes_refl {m : Nat} {l : Nat} {A a : Tm m} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {x : (M.C.S p).El A₀} (hA : DenotesTy M A p ρ l A₀) (ha : Denotes M a p ρ l A₀ x) :
    Denotes M (.refl l A a) p ρ 0 (M.eq.eq A₀ x x) (M.eq.eq_intro ((M.C.S p).eqv_refl A₀ x)) :=
  Or.inl (cl_of ⟨A₀, x, hA, ha, rfl⟩)

/-- The recursor of equality denotes the elements that its branch denotes. -/
theorem denotes_eqRec {m : Nat} (l₁ l : Nat) (A a : Tm m) (C : Tm (m + 2)) {r : Tm m} (b e : Tm m) {p : K.P}
    {ρ : Valuation M.C p m} {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} (hr : Denotes M r p ρ ℓ T x) :
    Denotes M (.eqRec l₁ l A a C r b e) p ρ ℓ T x :=
  Or.inl (cl_of ⟨ℓ, T, x, hr, rfl⟩)

/-- **The codes of the equalities of related elements are equal.** -/
theorem codeEq_eq {p : K.P} {l : Nat} {A₀ : (M.C.S p).U l} {x x' y y' : (M.C.S p).El A₀}
    (rx : Related (M.C.S p) x x') (ry : Related (M.C.S p) y y') :
    (M.C.S p).CodeEq (M.eq.eq A₀ x y) (M.eq.eq A₀ x' y') :=
  codeEq_of_along_refl (M.eq.eq_along (K.refl p) (elAlong_refl rx) (elAlong_refl ry))

/-- The valuation of the context of the motive of the recursor: an element `y` and a proof `e` of `x = y`. -/
abbrev eqValuation {m : Nat} {l₁ : Nat} {p : K.P} (ρ : Valuation M.C p m) (A₀ : (M.C.S p).U l₁)
    (x y : (M.C.S p).El A₀) (e : (M.C.S p).El (M.eq.eq A₀ x y)) : Valuation M.C p (m + 2) :=
  extendValuation (extendValuation ρ ⟨l₁, A₀, y⟩) ⟨0, M.eq.eq A₀ x y, e⟩

theorem valid_eqValuation {m : Nat} {Γ : Ctx m} {l₁ : Nat} {A a : Tm m} {p : K.P} {ρ : Valuation M.C p m}
    (h : Valid M Γ p ρ) {A₀ : (M.C.S p).U l₁} {x : (M.C.S p).El A₀} (hA : DenotesTy M A p ρ l₁ A₀)
    (ha : Denotes M a p ρ l₁ A₀ x) (y : (M.C.S p).El A₀) (e : (M.C.S p).El (M.eq.eq A₀ x y)) :
    Valid M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) p (eqValuation ρ A₀ x y e) :=
  valid_ext (v := ⟨0, M.eq.eq A₀ x y, e⟩) (valid_ext (v := ⟨l₁, A₀, y⟩) h hA)
    (denotesTy_eq ((denotesTy_wk A ρ _).mpr hA) ((denotes_wk a ρ _).mpr ha)
      (Or.inl (cl_of (rfl : Canon M (.var fz) p (extendValuation ρ ⟨l₁, A₀, y⟩) _))))

/-- The valuations of the motive at related elements are related. -/
theorem valuationRel_eqValuation {m : Nat} {l₁ : Nat} {p : K.P} (ρ : Valuation M.C p m) {A₀ : (M.C.S p).U l₁}
    {x y y' : (M.C.S p).El A₀} (r : Related (M.C.S p) y y') (e : (M.C.S p).El (M.eq.eq A₀ x y))
    (e' : (M.C.S p).El (M.eq.eq A₀ x y')) : ValuationRel (eqValuation ρ A₀ x y e) (eqValuation ρ A₀ x y' e') :=
  valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_refl ρ) (valueRel_iff.mpr r))
    (valueRel_iff.mpr (related_of_prop (codeEq_eq (Related.refl x) r) e e'))

/-! ## The rules -/

variable {m : Nat} {Γ : Ctx m}

/-- `Der.eqDF`. -/
def eqDF (l : Nat) {A₁ A₂ a₁ a₂ b₁ b₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l)) (sa : Interp M Γ a₁ a₂ A₁)
    (sb : Interp M Γ b₁ b₂ A₁) : Interp M Γ (.eq l A₁ a₁ b₁) (.eq l A₂ a₂ b₂) (.sort 0) :=
  Interp.mkTy
    (fun p ρ h => M.eq.eq (sA.code₁ p ρ h) (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))
      (sb.el₁ p ρ h _ (sA.den_code₁ p ρ h)))
    (fun p ρ h => M.eq.eq (sA.code₁ p ρ h) (sa.el₂ p ρ h _ (sA.den_code₁ p ρ h))
      (sb.el₂ p ρ h _ (sA.den_code₁ p ρ h)))
    (fun p ρ h => denotesTy_eq (sA.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ _))
    (fun p ρ h => denotesTy_eq (sA.den_code₁₂ p ρ h) (sa.den_el₂ p ρ h _ _) (sb.den_el₂ p ρ h _ _))
    (fun p ρ h => codeEq_eq (sa.el_rel p ρ h _ _) (sb.el_rel p ρ h _ _))

/-- `Der.reflDF`. -/
def reflDF (l : Nat) {A₁ A₂ a₁ a₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l)) (sa : Interp M Γ a₁ a₂ A₁) :
    Interp M Γ (.refl l A₁ a₁) (.refl l A₂ a₂) (.eq l A₁ a₁ a₁) :=
  .el
    { val₁ := fun p ρ h => ⟨0, _, M.eq.eq_intro ((M.C.S p).eqv_refl (sA.code₁ p ρ h)
        (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)))⟩
      val₂ := fun p ρ h => ⟨0, _, M.eq.eq_intro ((M.C.S p).eqv_refl (sA.code₁ p ρ h)
        (sa.el₂ p ρ h _ (sA.den_code₁ p ρ h)))⟩
      den₁ := fun p ρ h => denotes_refl (sA.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _)
      den₂ := fun p ρ h => denotes_refl (sA.den_code₁₂ p ρ h) (sa.den_el₂ p ρ h _ _)
      rel := fun p ρ h => valueRel_iff.mpr (related_of_prop
        (codeEq_eq (sa.el_rel p ρ h _ _) (sa.el_rel p ρ h _ _)) _ _)
      ty := fun p ρ h => denotesTy_eq (sA.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _) }

/-- The code of the motive of the recursor at the base point and the proof by reflexivity. -/
abbrev motiveCode {l₁ l : Nat} {A a : Tm m} {C₁ C₂ : Tm (m + 2)} (sA : Interp M Γ A A (.sort l₁))
    (sa : Interp M Γ a a A) (sC : Interp M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  sC.code₁ p (eqValuation ρ (sA.code₁ p ρ h) (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))
      (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)) (M.eq.eq_intro ((M.C.S p).eqv_refl _ _)))
    (valid_eqValuation h (sA.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _) _ _)

/-- The type of the branch of the recursor denotes the code of the motive at the base point. -/
theorem den_motiveCode {l₁ l : Nat} {A a : Tm m} {C₁ C₂ : Tm (m + 2)} (sA : Interp M Γ A A (.sort l₁))
    (sa : Interp M Γ a a A) (sC : Interp M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M (C₁.inst2 a (.refl l₁ A a)) p ρ l (motiveCode sA sa sC p ρ h) :=
  (denotesTy_inst2 C₁ a (.refl l₁ A a) ρ (v := ⟨l₁, _, _⟩) (w := ⟨0, _, _⟩) (sa.den_el₁ p ρ h _ _)
    (denotes_refl (sA.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _))).mpr (sC.den_code₁ _ _ _)

/-- **The type of the conclusion of the recursor denotes the code of the motive at the base point**: a proof of the
equality gives that the two points are related, and the codes of the motive at related valuations are equal. -/
theorem den_motiveCode_at {l₁ l : Nat} {A a b e : Tm m} {C₁ C₂ : Tm (m + 2)} (sA : Interp M Γ A A (.sort l₁))
    (sa : Interp M Γ a a A) (sC : Interp M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) {y : (M.C.S p).El (sA.code₁ p ρ h)}
    {q : (M.C.S p).El (M.eq.eq (sA.code₁ p ρ h) (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)) y)}
    (hb : Denotes M b p ρ l₁ (sA.code₁ p ρ h) y) (he : Denotes M e p ρ 0 _ q) :
    DenotesTy M (C₁.inst2 b e) p ρ l (motiveCode sA sa sC p ρ h) :=
  (denotesTy_inst2 C₁ b e ρ (v := ⟨l₁, _, y⟩) (w := ⟨0, _, q⟩) hb he).mpr
    (denotesTy_resp_env (valuationRel_eqValuation ρ (Related.of_eqv (M.eq.eq_elim q)) _ q) (sC.den_code₁ _ _ _))

/-- `Der.eqRecDF`. -/
def eqRecDF (l₁ l : Nat) {A a : Tm m} {C₁ C₂ : Tm (m + 2)} {r₁ r₂ b₁ b₂ p₁ p₂ : Tm m}
    (sA : Interp M Γ A A (.sort l₁)) (sa : Interp M Γ a a A)
    (sC : Interp M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (C₁.inst2 a (.refl l₁ A a))) (sb : Interp M Γ b₁ b₂ A)
    (sp : Interp M Γ p₁ p₂ (.eq l₁ A a b₁)) :
    Interp M Γ (.eqRec l₁ l A a C₁ r₁ b₁ p₁) (.eqRec l₁ l A a C₂ r₂ b₂ p₂) (C₁.inst2 b₁ p₁) :=
  Interp.mk (motiveCode sA sa sC)
    (fun p ρ h => sr.el₁ p ρ h _ (den_motiveCode sA sa sC p ρ h))
    (fun p ρ h => sr.el₂ p ρ h _ (den_motiveCode sA sa sC p ρ h))
    (fun p ρ h => den_motiveCode_at sA sa sC p ρ h (sb.den_el₁ p ρ h _ (sA.den_code₁ p ρ h))
      (sp.den_el₁ p ρ h _ (denotesTy_eq (sA.den_code₁ p ρ h) (sa.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ _))))
    (fun p ρ h => denotes_eqRec _ _ _ _ _ _ _ (sr.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_eqRec _ _ _ _ _ _ _ (sr.den_el₂ p ρ h _ _))
    (fun p ρ h => sr.el_rel p ρ h _ _)

/-- `Der.eqIota`. -/
def eqIota (l₁ l : Nat) {A a r : Tm m} {C : Tm (m + 2)} (sA : Interp M Γ A A (.sort l₁))
    (sa : Interp M Γ a a A) (sC : Interp M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C C (.sort l))
    (sr : Interp M Γ r r (C.inst2 a (.refl l₁ A a))) :
    Interp M Γ (.eqRec l₁ l A a C r a (.refl l₁ A a)) r (C.inst2 a (.refl l₁ A a)) :=
  Interp.mk (motiveCode sA sa sC)
    (fun p ρ h => sr.el₁ p ρ h _ (den_motiveCode sA sa sC p ρ h))
    (fun p ρ h => sr.el₁ p ρ h _ (den_motiveCode sA sa sC p ρ h))
    (fun p ρ h => den_motiveCode sA sa sC p ρ h)
    (fun p ρ h => denotes_eqRec _ _ _ _ _ _ _ (sr.den_el₁ p ρ h _ _))
    (fun p ρ h => sr.den_el₁ p ρ h _ _)
    (fun _ _ _ => Related.refl _)

end Full

end SheafModel
