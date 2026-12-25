/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesQuotBasic
import SheafModel.FullRulesEq

/-!
# Soundness of the rules of quotients in a full model

`quotDF`, `quotMkDF`, `quotSoundDF`, `quotIndDF`: each rule takes the interpretations of its premises to the
interpretation of its conclusion. A model has quotients by the relations with values in its universe of propositions,
so every rule takes the hypothesis `0 < n`.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## What the terms of quotients denote -/

theorem denotesTy_quot {m : Nat} {l : Nat} {A r : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} (hA : DenotesTy M A p ρ l A₀)
    (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) :
    DenotesTy M (.quot l A r) p ρ l (M.quot.quot A₀ (M.relOf h0 r₀)) :=
  Or.inl (cl_of ⟨h0, A₀, r₀, hA, hr, rfl⟩)

/-- The quotient denotes the restriction of its code along the identity, the code of the classes at the stage. -/
theorem denotesTy_quot_refl {m : Nat} {l : Nat} {A r : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} (hA : DenotesTy M A p ρ l A₀)
    (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) :
    DenotesTy M (.quot l A r) p ρ l (M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀))) :=
  tyW_closed (denotesTy_quot h0 hA hr) (((M.C.S p).codeEq_equiv l).symm (M.C.resU_refl _))

theorem denotes_quotMk {m : Nat} {l : Nat} {A r a : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {a₀ : (M.C.S p).El A₀}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (ha : Denotes M a p ρ l A₀ a₀) :
    Denotes M (.quotMk l A r a) p ρ l (M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)))
      ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀)) :=
  Or.inl (cl_of ⟨h0, A₀, r₀, a₀, hA, hr, ha, rfl⟩)

/-- `Quot.sound` denotes every element of its proposition. -/
theorem denotes_quotSound {m : Nat} {l : Nat} {A r a b : Tm m} (e : Tm m) (h0 : 0 < n) {p : K.P}
    {ρ : Valuation M.C p m} {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {a₀ b₀ : (M.C.S p).El A₀}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (ha : Denotes M a p ρ l A₀ a₀)
    (hb : Denotes M b p ρ l A₀ b₀)
    (w : (M.C.S p).El (M.eq.eq (M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)))
      ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀))
      ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C b₀)))) :
    Denotes M (.quotSound l A r a b e) p ρ 0 _ w :=
  Or.inl (cl_of ⟨h0, A₀, r₀, a₀, b₀, w, hA, hr, ha, hb, rfl⟩)

/-- `Quot.ind` denotes every element of the motive at the value of its argument. -/
theorem denotes_quotInd {m : Nat} {l : Nat} {A r e : Tm m} {β : Tm (m + 1)} (g : Tm m) (h0 : 0 < n) {p : K.P}
    {ρ : Valuation M.C p m} {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)}
    {β₀ : KripkeFamily M.C (M.quot.quot A₀ (M.relOf h0 r₀)) 0} {x₀ : (M.C.S p).El (M.quot.quot A₀ (M.relOf h0 r₀))}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀)
    (hβ : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.quot.quot A₀ (M.relOf h0 r₀)))),
      DenotesTy M β q (extendAt ρ (M.quot.quot A₀ (M.relOf h0 r₀)) hq y) 0 (β₀.fam hq y))
    (he : Denotes M e p ρ l (M.quot.quot A₀ (M.relOf h0 r₀)) x₀)
    (w : (M.C.S p).El (β₀.fam (K.refl p) (atR M.C x₀))) :
    Denotes M (.quotInd l A r β g e) p ρ 0 _ w :=
  Or.inl (cl_of ⟨h0, A₀, r₀, β₀, x₀, w, hA, hr, hβ, he, rfl⟩)

/-! ## Congruence of the quotient and of the classes in the relation -/

/-- Related elements of `A → A → Prop` have the same relation. -/
theorem relationAlong_refl (h0 : 0 < n) {p : K.P} {l : Nat} {A₀ : (M.C.S p).U l}
    {r₀ r₀' : (M.C.S p).El (M.relCode h0 A₀)} (rr : Related (M.C.S p) r₀ r₀') :
    RelationAlong M.C (K.refl p) (M.relOf h0 r₀) (M.relOf h0 r₀') :=
  M.relOf_along h0 (K.refl p) (codeAlong_refl ((M.C.S p).codeEq_refl A₀)) r₀ r₀' (elAlong_refl rr)

/-- **The quotients by related elements of `A → A → Prop` are equal codes.** -/
theorem codeEq_quot (h0 : 0 < n) {p : K.P} {l : Nat} {A₀ : (M.C.S p).U l}
    {r₀ r₀' : (M.C.S p).El (M.relCode h0 A₀)} (rr : Related (M.C.S p) r₀ r₀') :
    (M.C.S p).CodeEq (M.quot.quot A₀ (M.relOf h0 r₀)) (M.quot.quot A₀ (M.relOf h0 r₀')) :=
  codeEq_of_along_refl (M.quot.quot_along (K.refl p) (codeAlong_refl ((M.C.S p).codeEq_refl A₀))
    (relationAlong_refl h0 rr))

/-- **Related elements have related classes**, in the quotients by related elements of `A → A → Prop`. -/
theorem related_cls (h0 : 0 < n) {p : K.P} {l : Nat} {A₀ : (M.C.S p).U l}
    {r₀ r₀' : (M.C.S p).El (M.relCode h0 A₀)} (rr : Related (M.C.S p) r₀ r₀') {a₀ a₀' : (M.C.S p).El A₀}
    (ra : Related (M.C.S p) a₀ a₀') :
    Related (M.C.S p) ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀))
      ((M.quot.cls A₀ (M.relOf h0 r₀')).f (K.refl p) (atR M.C a₀')) :=
  M.quot.cls_along (K.refl p) (codeAlong_refl ((M.C.S p).codeEq_refl A₀)) (relationAlong_refl h0 rr) (K.refl p)
    (atR M.C a₀) (atR M.C a₀') (atR_congr ra)

/-! ## The rules of the formation, of the classes and of `Quot.sound` -/

section Rules

variable {m : Nat} {Γ : Ctx m}

/-- The element of `A → A → Prop` of the first side of the relation of a quotient. -/
abbrev relEl₁ {l : Nat} {A₁ A₂ r₁ r₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.relCode h0 (sA.code₁ p ρ h)) :=
  sr.el₁ p ρ h (M.relCode h0 (sA.code₁ p ρ h)) (denotesTy_relTy h0 (sA.den_code₁ p ρ h))

/-- The element of `A → A → Prop` of the second side of the relation of a quotient. -/
abbrev relEl₂ {l : Nat} {A₁ A₂ r₁ r₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El (M.relCode h0 (sA.code₁ p ρ h)) :=
  sr.el₂ p ρ h (M.relCode h0 (sA.code₁ p ρ h)) (denotesTy_relTy h0 (sA.den_code₁ p ρ h))

/-- The code of a quotient from the interpretations of the type and of the relation. -/
abbrev quotCode {l : Nat} {A₁ A₂ r₁ r₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).U l :=
  M.quot.quot (sA.code₁ p ρ h) (M.relOf h0 (relEl₁ h0 sA sr p ρ h))

theorem den_quotCode {l : Nat} {A₁ A₂ r₁ r₂ : Tm m} (h0 : 0 < n) (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M (.quot l A₁ r₁) p ρ l (quotCode h0 sA sr p ρ h) :=
  denotesTy_quot h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _)

/-- `Der.quotDF`. -/
def quotDF (l : Nat) (h0 : 0 < n) {A₁ A₂ r₁ r₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) : Interp M Γ (.quot l A₁ r₁) (.quot l A₂ r₂) (.sort l) :=
  Interp.mkTy (quotCode h0 sA sr)
    (fun p ρ h => M.quot.quot (sA.code₁ p ρ h) (M.relOf h0 (relEl₂ h0 sA sr p ρ h)))
    (den_quotCode h0 sA sr)
    (fun p ρ h => denotesTy_quot h0 (sA.den_code₁₂ p ρ h) (sr.den_el₂ p ρ h _ _))
    (fun p ρ h => codeEq_quot h0 (sr.el_rel p ρ h _ _))

/-- `Der.quotMkDF`. -/
def quotMkDF (l : Nat) (h0 : 0 < n) {A₁ A₂ r₁ r₂ a₁ a₂ : Tm m} (sA : Interp M Γ A₁ A₂ (.sort l))
    (sr : Interp M Γ r₁ r₂ (Tm.relTy l A₁)) (sa : Interp M Γ a₁ a₂ A₁) :
    Interp M Γ (.quotMk l A₁ r₁ a₁) (.quotMk l A₂ r₂ a₂) (.quot l A₁ r₁) :=
  .el
    { val₁ := fun p ρ h => ⟨l, _, (M.quot.cls (sA.code₁ p ρ h) (M.relOf h0 (relEl₁ h0 sA sr p ρ h))).f (K.refl p)
        (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)))⟩
      val₂ := fun p ρ h => ⟨l, _, (M.quot.cls (sA.code₁ p ρ h) (M.relOf h0 (relEl₂ h0 sA sr p ρ h))).f (K.refl p)
        (atR M.C (sa.el₂ p ρ h _ (sA.den_code₁ p ρ h)))⟩
      den₁ := fun p ρ h => denotes_quotMk h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)
      den₂ := fun p ρ h => denotes_quotMk h0 (sA.den_code₁₂ p ρ h) (sr.den_el₂ p ρ h _ _) (sa.den_el₂ p ρ h _ _)
      rel := fun p ρ h => valueRel_iff.mpr (related_cls h0 (sr.el_rel p ρ h _ _) (sa.el_rel p ρ h _ _))
      ty := fun p ρ h => denotesTy_quot_refl h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) }

/-- `Der.quotSoundDF`. -/
def quotSoundDF (l : Nat) (h0 : 0 < n) {A r a b e : Tm m} (sA : Interp M Γ A A (.sort l))
    (sr : Interp M Γ r r (Tm.relTy l A)) (sa : Interp M Γ a a A) (sb : Interp M Γ b b A)
    (sp : Interp M Γ e e (Tm.relApp l A r a b)) :
    Interp M Γ (.quotSound l A r a b e) (.quotSound l A r a b e)
      (.eq l (.quot l A r) (.quotMk l A r a) (.quotMk l A r b)) :=
  Interp.mk
    (fun p ρ h => M.eq.eq (M.C.resU (K.refl p) (quotCode h0 sA sr p ρ h))
      ((M.quot.cls (sA.code₁ p ρ h) (M.relOf h0 (relEl₁ h0 sA sr p ρ h))).f (K.refl p)
        (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))))
      ((M.quot.cls (sA.code₁ p ρ h) (M.relOf h0 (relEl₁ h0 sA sr p ρ h))).f (K.refl p)
        (atR M.C (sb.el₁ p ρ h _ (sA.den_code₁ p ρ h)))))
    (fun p ρ h => M.eq.eq_intro (M.quot.sound (M.relOf h0 (relEl₁ h0 sA sr p ρ h)) (K.refl p)
      (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))) (atR M.C (sb.el₁ p ρ h _ (sA.den_code₁ p ρ h)))
      (sp.el₁ p ρ h _ (denotesTy_relApp h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)
        (sb.den_el₁ p ρ h _ _)))))
    (fun p ρ h => M.eq.eq_intro (M.quot.sound (M.relOf h0 (relEl₁ h0 sA sr p ρ h)) (K.refl p)
      (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))) (atR M.C (sb.el₁ p ρ h _ (sA.den_code₁ p ρ h)))
      (sp.el₁ p ρ h _ (denotesTy_relApp h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)
        (sb.den_el₁ p ρ h _ _)))))
    (fun p ρ h => denotesTy_eq (denotesTy_quot_refl h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _))
      (denotes_quotMk h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _))
      (denotes_quotMk h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ _)))
    (fun p ρ h => denotes_quotSound e h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)
      (sb.den_el₁ p ρ h _ _) _)
    (fun p ρ h => denotes_quotSound e h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)
      (sb.den_el₁ p ρ h _ _) _)
    (fun _ _ _ => Related.refl _)

end Rules

/-! ## The motive at the class of the variable -/

/-- **The family of a motive over a quotient at the classes**, a family over the code. -/
def clsFam {p : K.P} {l l' : Nat} (A₀ : (M.C.S p).U l) (R : KripkeRelation M.C A₀)
    (β₀ : KripkeFamily M.C (M.quot.quot A₀ R) l') : KripkeFamily M.C A₀ l' where
  fam hq a := β₀.fam hq ((M.quot.cls A₀ R).f hq a)
  resp := fun {_} hq {_ _} r => β₀.resp hq (Related.eqv ⟨_, (M.quot.cls A₀ R).resp hq r⟩)
  nat hq h' x := ((M.C.S _).codeEq_equiv _).trans (β₀.nat hq h' _)
    (β₀.resp_related _ _ (Related.trans (Related.symm (Related.cast _ _)) ⟨_, (M.quot.cls A₀ R).nat hq h' x⟩))

/-- **`Tm.instMk`**: if `β` denotes the family `β₀` over the quotient, then under the binder of `a : A` the type
`Tm.instMk l A r β` denotes the value of `β₀` at the class. -/
theorem denotesTy_instMk {m : Nat} {l l' : Nat} {A r : Tm m} {β : Tm (m + 1)} (h0 : 0 < n) {p : K.P}
    {ρ : Valuation M.C p m} {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)}
    {β₀ : KripkeFamily M.C (M.quot.quot A₀ (M.relOf h0 r₀)) l'}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀)
    (hβ : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.quot.quot A₀ (M.relOf h0 r₀)))),
      DenotesTy M β q (extendAt ρ (M.quot.quot A₀ (M.relOf h0 r₀)) hq y) l' (β₀.fam hq y))
    (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)) :
    DenotesTy M (Tm.instMk l A r β) q (extendAt ρ A₀ hq y) l'
      ((clsFam A₀ (M.relOf h0 r₀) β₀).fam hq y) := by
  have hmk : Denotes M (.quotMk l A.wk r.wk (.var fz)) q (extendAt ρ A₀ hq y) l
      (M.C.resU hq (M.quot.quot A₀ (M.relOf h0 r₀))) ((M.quot.cls A₀ (M.relOf h0 r₀)).f hq y) :=
    elW_closed
      (denotes_quotMk h0 (A₀ := M.C.resU hq A₀) (r₀ := relRes M h0 hq r₀) (a₀ := y)
        (denotesTy_wk_extendAt hA hq y)
        (elW_closed (denotes_wk_extendAt hr hq y) (valueRel_iff.mpr (relRes_related h0 hq r₀)))
        (Or.inl (cl_of (rfl : Canon M (.var fz) q (extendAt ρ A₀ hq y) _))))
      (valueRel_iff.mpr (Related.symm (M.quot.cls_along hq ((M.C.S q).codeEq_refl _)
        (relRes_along h0 hq r₀) (K.refl q) y (atR M.C y) (Related.cast _ _))))
  have hσ : SubstDenotes (M := M) (fcases (.quotMk l A.wk r.wk (.var fz)) (fun i => .var i.succ))
      (extendAt ρ A₀ hq y)
      (extendAt ρ (M.quot.quot A₀ (M.relOf h0 r₀)) hq ((M.quot.cls A₀ (M.relOf h0 r₀)).f hq y)) :=
    fcases hmk (fun i => Or.inl (cl_of (rfl : Canon M (.var i.succ) q (extendAt ρ A₀ hq y) _)))
  exact (denotesTy_subst hσ).mpr (hβ q hq _)

/-! ## The rule of `Quot.ind` -/

section Ind

variable {m : Nat} {Γ : Ctx m}

/-- The motive of `Quot.ind` as a family over the quotient. -/
abbrev indFam {l : Nat} {A r : Tm m} {β : Tm (m + 1)} (h0 : 0 < n) (sA : Interp M Γ A A (.sort l))
    (sr : Interp M Γ r r (Tm.relTy l A)) (sβ : Interp M (Γ.snoc (.quot l A r)) β β (.sort 0)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) : KripkeFamily M.C (quotCode h0 sA sr p ρ h) 0 :=
  sβ.fam₁ p ρ h (quotCode h0 sA sr p ρ h) (den_quotCode h0 sA sr p ρ h)

/-- The type of the hypothesis of `Quot.ind` denotes the code of the functions into the motive at the classes. -/
theorem den_indHyp {l : Nat} {A r : Tm m} {β : Tm (m + 1)} (h0 : 0 < n) (sA : Interp M Γ A A (.sort l))
    (sr : Interp M Γ r r (Tm.relTy l A)) (sβ : Interp M (Γ.snoc (.quot l A r)) β β (.sort 0)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M (.pi l 0 A (Tm.instMk l A r β)) p ρ (TypeTheory.imax l 0)
      (M.pi.pi rfl (sA.code₁ p ρ h) (clsFam _ (M.relOf h0 (relEl₁ h0 sA sr p ρ h)) (indFam h0 sA sr sβ p ρ h))) :=
  denotesTy_pi (sA.den_code₁ p ρ h)
    (denotesTy_instMk h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sβ.den_fam₁ p ρ h _ _))

/-- The element of `Quot.ind`: the induction principle of the model at the value of the hypothesis. -/
abbrev indEl {l : Nat} {A r g e : Tm m} {β : Tm (m + 1)} (h0 : 0 < n) (sA : Interp M Γ A A (.sort l))
    (sr : Interp M Γ r r (Tm.relTy l A)) (sβ : Interp M (Γ.snoc (.quot l A r)) β β (.sort 0))
    (sh : Interp M Γ g g (.pi l 0 A (Tm.instMk l A r β))) (sq : Interp M Γ e e (.quot l A r)) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).El ((indFam h0 sA sr sβ p ρ h).fam (K.refl p)
      (atR M.C (sq.el₁ p ρ h _ (den_quotCode h0 sA sr p ρ h)))) :=
  M.quot.ind (M.relOf h0 (relEl₁ h0 sA sr p ρ h)) (indFam h0 sA sr sβ p ρ h)
    (fun hq a => (M.pi.app rfl (sh.el₁ p ρ h _ (den_indHyp h0 sA sr sβ p ρ h))).f hq a) (K.refl p)
    (atR M.C (sq.el₁ p ρ h _ (den_quotCode h0 sA sr p ρ h)))

/-- `Der.quotIndDF`. -/
def quotIndDF (l : Nat) (h0 : 0 < n) {A r g e : Tm m} {β : Tm (m + 1)} (sA : Interp M Γ A A (.sort l))
    (sr : Interp M Γ r r (Tm.relTy l A)) (sβ : Interp M (Γ.snoc (.quot l A r)) β β (.sort 0))
    (sh : Interp M Γ g g (.pi l 0 A (Tm.instMk l A r β))) (sq : Interp M Γ e e (.quot l A r)) :
    Interp M Γ (.quotInd l A r β g e) (.quotInd l A r β g e) (β.inst e) :=
  Interp.mk
    (fun p ρ h => (indFam h0 sA sr sβ p ρ h).fam (K.refl p)
      (atR M.C (sq.el₁ p ρ h _ (den_quotCode h0 sA sr p ρ h))))
    (indEl h0 sA sr sβ sh sq) (indEl h0 sA sr sβ sh sq)
    (fun p ρ h => denotesTy_inst_fam (B₀ := indFam h0 sA sr sβ p ρ h) (sβ.den_fam₁ p ρ h _ _)
      (sq.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_quotInd g h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sβ.den_fam₁ p ρ h _ _)
      (sq.den_el₁ p ρ h _ _) _)
    (fun p ρ h => denotes_quotInd g h0 (sA.den_code₁ p ρ h) (sr.den_el₁ p ρ h _ _) (sβ.den_fam₁ p ρ h _ _)
      (sq.den_el₁ p ρ h _ _) _)
    (fun _ _ _ => Related.refl _)

end Ind

end Full

end SheafModel
