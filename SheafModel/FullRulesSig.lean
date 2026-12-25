/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesPi

/-!
# Soundness of the rules of `Σ` in a full model

`sigDF`, `pairDF`, `fstDF`, `sndDF`, `fstBeta`, `sndBeta`, `sigEta`: each rule takes the interpretations of its premises
to the interpretation of its conclusion.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## What the terms of `Σ` denote -/

theorem denotesTy_sig {m : Nat} {l₁ l₂ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂} (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y)) :
    DenotesTy M (.sig l₁ l₂ A B) p ρ (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀) :=
  Or.inl (cl_of ⟨A₀, B₀, hA, hB, rfl⟩)

theorem denotes_pair {m : Nat} {l₁ l₂ : Nat} {A a b : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂} {x : (M.C.S p).El A₀} {y : (M.C.S p).El (B₀.at x)}
    (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y))
    (ha : Denotes M a p ρ l₁ A₀ x) (hb : Denotes M b p ρ l₂ (B₀.at x) y) :
    Denotes M (.pair l₁ l₂ A B a b) p ρ (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀) (M.sig.pair rfl x y) :=
  Or.inl (cl_of ⟨A₀, B₀, x, y, hA, hB, ha, hb, rfl⟩)

theorem denotes_fst {m : Nat} {l₁ l₂ : Nat} {A e : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂}
    {P : (M.C.S p).El (M.sig.sig (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂)) A₀ B₀)}
    (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y))
    (he : Denotes M e p ρ (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀) P) :
    Denotes M (.fst l₁ l₂ A B e) p ρ l₁ A₀ (M.sig.fst rfl P) :=
  Or.inl (cl_of ⟨A₀, B₀, P, hA, hB, he, rfl⟩)

theorem denotes_snd {m : Nat} {l₁ l₂ : Nat} {A e : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂}
    {P : (M.C.S p).El (M.sig.sig (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂)) A₀ B₀)}
    (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y))
    (he : Denotes M e p ρ (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀) P) :
    Denotes M (.snd l₁ l₂ A B e) p ρ l₂ (B₀.at (M.sig.fst rfl P)) (M.sig.snd rfl P) :=
  Or.inl (cl_of ⟨A₀, B₀, P, hA, hB, he, rfl⟩)

/-- **Related components have related pairs.** -/
theorem related_pair {p : K.P} {ℓ ℓ' : Nat} {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'}
    {x x' : (M.C.S p).El A} {y : (M.C.S p).El (B.at x)} {y' : (M.C.S p).El (B.at x')}
    (rx : Related (M.C.S p) x x') (ry : Related (M.C.S p) y y') :
    Related (M.C.S p) (M.sig.pair (rfl : max 1 (max ℓ ℓ') = max 1 (max ℓ ℓ')) x y) (M.sig.pair rfl x' y') :=
  related_of_along_refl (M.sig.pair_along (K.refl p) rfl (codeAlong_refl ((M.C.S p).codeEq_refl A))
    (familyAlong_refl B) x y x' y' (elAlong_refl rx) (elAlong_refl ry))

/-- **Related pairs have related first components.** -/
theorem related_fst {p : K.P} {ℓ ℓ' : Nat} {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'}
    {P P' : (M.C.S p).El (M.sig.sig (rfl : max 1 (max ℓ ℓ') = max 1 (max ℓ ℓ')) A B)}
    (r : Related (M.C.S p) P P') : Related (M.C.S p) (M.sig.fst rfl P) (M.sig.fst rfl P') :=
  related_of_along_refl (M.sig.fst_along (K.refl p) rfl (codeAlong_refl ((M.C.S p).codeEq_refl A))
    (familyAlong_refl B) P P' (elAlong_refl r))

/-- **Related pairs have related second components.** -/
theorem related_snd {p : K.P} {ℓ ℓ' : Nat} {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'}
    {P P' : (M.C.S p).El (M.sig.sig (rfl : max 1 (max ℓ ℓ') = max 1 (max ℓ ℓ')) A B)}
    (r : Related (M.C.S p) P P') : Related (M.C.S p) (M.sig.snd rfl P) (M.sig.snd rfl P') :=
  related_of_along_refl (M.sig.snd_along (K.refl p) rfl (codeAlong_refl ((M.C.S p).codeEq_refl A))
    (familyAlong_refl B) P P' (elAlong_refl r))

/-- The values of a family at related elements of the stage itself are equal codes. -/
theorem at_congr {p : K.P} {ℓ ℓ' : Nat} {A : (M.C.S p).U ℓ} (B : KripkeFamily M.C A ℓ') {x x' : (M.C.S p).El A}
    (r : Related (M.C.S p) x x') : (M.C.S p).CodeEq (B.at x) (B.at x') :=
  B.resp_related _ _ (atR_congr r)

/-- A term that denotes an element denotes its cast along an equality of codes. -/
theorem denotes_cast {m : Nat} {e : Tm m} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat} {T T' : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T} (h : Denotes M e p ρ ℓ T x) (c : (M.C.S p).CodeEq T T') :
    Denotes M e p ρ ℓ T' ((M.C.S p).cast c x) :=
  denotes_of_valueRel (v := ⟨ℓ, T, x⟩) (w := ⟨ℓ, T', (M.C.S p).cast c x⟩) h
    (valueRel_iff.mpr (Related.cast c x))

/-! ## The rules -/

variable {m : Nat} {Γ : Ctx m}

/-- The code of a `Σ`-type from the interpretations of the two components. -/
abbrev sigCode {l₁ l₂ : Nat} {A₁ A₂ : Tm m} {B₁ B₂ : Tm (m + 1)} (sA : Interp M Γ A₁ A₂ (.sort l₁))
    (sB : Interp M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).U (max 1 (max l₁ l₂)) :=
  M.sig.sig rfl (sA.code₁ p ρ h) (sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h))

theorem den_sigCode {l₁ l₂ : Nat} {A : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    DenotesTy M (.sig l₁ l₂ A B) p ρ (max 1 (max l₁ l₂)) (sigCode sA sB p ρ h) :=
  denotesTy_sig (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)

/-- `Der.sigDF`. -/
def sigDF (l₁ l₂ : Nat) {A₁ A₂ : Tm m} {B₁ B₂ : Tm (m + 1)} (sA : Interp M Γ A₁ A₂ (.sort l₁))
    (sB : Interp M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) :
    Interp M Γ (.sig l₁ l₂ A₁ B₁) (.sig l₁ l₂ A₂ B₂) (.sort (max 1 (max l₁ l₂))) :=
  Interp.mkTy (sigCode sA sB) (sigCode sA sB)
    (fun p ρ h => denotesTy_sig (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _))
    (fun p ρ h => denotesTy_sig (sA.den_code₁₂ p ρ h) (sB.den_fam₁₂ p ρ h _ _))
    (fun p _ _ => (M.C.S p).codeEq_refl _)

/-- The type of the second component: `B.inst a₁` denotes the value of the family at the first component. -/
theorem den_instTy {l₁ l₂ : Nat} {A a₁ a₂ : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sa : Interp M Γ a₁ a₂ A) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) :
    DenotesTy M (B.inst a₁) p ρ l₂
      ((sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h)).at (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))) :=
  denotesTy_inst_fam (B₀ := sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h)) (sB.den_fam₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)

/-- `Der.pairDF`. -/
def pairDF (l₁ l₂ : Nat) {A a₁ a₂ b₁ b₂ : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sa : Interp M Γ a₁ a₂ A) (sb : Interp M Γ b₁ b₂ (B.inst a₁)) :
    Interp M Γ (.pair l₁ l₂ A B a₁ b₁) (.pair l₁ l₂ A B a₂ b₂) (.sig l₁ l₂ A B) :=
  Interp.mk (sigCode sA sB)
    (fun p ρ h => M.sig.pair rfl (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)) (sb.el₁ p ρ h _ (den_instTy sA sB sa p ρ h)))
    (fun p ρ h => M.sig.pair rfl (sa.el₂ p ρ h _ (sA.den_code₁ p ρ h))
      ((M.C.S p).cast (at_congr (sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h)) (sa.el_rel p ρ h _ _))
        (sb.el₂ p ρ h _ (den_instTy sA sB sa p ρ h))))
    (den_sigCode sA sB)
    (fun p ρ h => denotes_pair (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _)
      (sb.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_pair (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sa.den_el₂ p ρ h _ _)
      (denotes_cast (sb.den_el₂ p ρ h _ _) _))
    (fun p ρ h => related_pair (sa.el_rel p ρ h _ _)
      (Related.trans (sb.el_rel p ρ h _ _) (Related.cast _ _)))

/-- `Der.fstDF`. -/
def fstDF (l₁ l₂ : Nat) {A p₁ p₂ : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sp : Interp M Γ p₁ p₂ (.sig l₁ l₂ A B)) :
    Interp M Γ (.fst l₁ l₂ A B p₁) (.fst l₁ l₂ A B p₂) A :=
  Interp.mk (fun p ρ h => sA.code₁ p ρ h)
    (fun p ρ h => M.sig.fst rfl (sp.el₁ p ρ h (sigCode sA sB p ρ h) (den_sigCode sA sB p ρ h)))
    (fun p ρ h => M.sig.fst rfl (sp.el₂ p ρ h (sigCode sA sB p ρ h) (den_sigCode sA sB p ρ h)))
    (fun p ρ h => sA.den_code₁ p ρ h)
    (fun p ρ h => denotes_fst (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sp.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_fst (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sp.den_el₂ p ρ h _ _))
    (fun p ρ h => related_fst (sp.el_rel p ρ h _ _))

/-- `Der.sndDF`. -/
def sndDF (l₁ l₂ : Nat) {A p₁ p₂ : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sp : Interp M Γ p₁ p₂ (.sig l₁ l₂ A B)) :
    Interp M Γ (.snd l₁ l₂ A B p₁) (.snd l₁ l₂ A B p₂) (B.inst (.fst l₁ l₂ A B p₁)) :=
  .el
    { val₁ := fun p ρ h => ⟨l₂, _,
        M.sig.snd rfl (sp.el₁ p ρ h (sigCode sA sB p ρ h) (den_sigCode sA sB p ρ h))⟩
      val₂ := fun p ρ h => ⟨l₂, _,
        M.sig.snd rfl (sp.el₂ p ρ h (sigCode sA sB p ρ h) (den_sigCode sA sB p ρ h))⟩
      den₁ := fun p ρ h => denotes_snd (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sp.den_el₁ p ρ h _ _)
      den₂ := fun p ρ h => denotes_snd (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sp.den_el₂ p ρ h _ _)
      rel := fun p ρ h => valueRel_iff.mpr (related_snd (sp.el_rel p ρ h _ _))
      ty := fun p ρ h => denotesTy_inst_fam (B₀ := sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h))
        (sB.den_fam₁ p ρ h _ _)
        (denotes_fst (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sp.den_el₁ p ρ h _ _)) }

/-- `Der.fstBeta`. -/
def fstBeta (l₁ l₂ : Nat) {A a b : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sa : Interp M Γ a a A) (sb : Interp M Γ b b (B.inst a)) :
    Interp M Γ (.fst l₁ l₂ A B (.pair l₁ l₂ A B a b)) a A :=
  Interp.mk (fun p ρ h => sA.code₁ p ρ h)
    (fun p ρ h => M.sig.fst (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂))
      (B := sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h))
      (M.sig.pair rfl (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)) (sb.el₁ p ρ h _ (den_instTy sA sB sa p ρ h))))
    (fun p ρ h => sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))
    (fun p ρ h => sA.den_code₁ p ρ h)
    (fun p ρ h => denotes_fst (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)
      (denotes_pair (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ _)))
    (fun p ρ h => sa.den_el₁ p ρ h _ _)
    (fun _ _ _ => Related.of_eqv (M.sig.fst_pair rfl _ _))

/-- `Der.sndBeta`. -/
def sndBeta (l₁ l₂ : Nat) {A a b : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sa : Interp M Γ a a A) (sb : Interp M Γ b b (B.inst a)) :
    Interp M Γ (.snd l₁ l₂ A B (.pair l₁ l₂ A B a b)) b (B.inst a) :=
  .el
    { val₁ := fun p ρ h => ⟨l₂, _, M.sig.snd (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂))
        (B := sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h))
        (M.sig.pair rfl (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)) (sb.el₁ p ρ h _ (den_instTy sA sB sa p ρ h)))⟩
      val₂ := fun p ρ h => ⟨l₂, _, sb.el₁ p ρ h _ (den_instTy sA sB sa p ρ h)⟩
      den₁ := fun p ρ h => denotes_snd (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)
        (denotes_pair (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ _))
      den₂ := fun p ρ h => sb.den_el₁ p ρ h _ _
      rel := fun _ _ _ => valueRel_iff.mpr (M.sig.snd_pair rfl _ _)
      ty := fun p ρ h => denotesTy_of_codeEq (den_instTy sA sB sa p ρ h)
        (at_congr _ (Related.symm (Related.of_eqv (M.sig.fst_pair rfl _ _)))) }

/-- `Der.sigEta`. -/
def sigEta (l₁ l₂ : Nat) {A p : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sp : Interp M Γ p p (.sig l₁ l₂ A B)) :
    Interp M Γ (.pair l₁ l₂ A B (.fst l₁ l₂ A B p) (.snd l₁ l₂ A B p)) p (.sig l₁ l₂ A B) :=
  Interp.mk (sigCode sA sB)
    (fun q ρ h => M.sig.pair rfl (M.sig.fst rfl (sp.el₁ q ρ h (sigCode sA sB q ρ h) (den_sigCode sA sB q ρ h)))
      (M.sig.snd rfl (sp.el₁ q ρ h (sigCode sA sB q ρ h) (den_sigCode sA sB q ρ h))))
    (fun q ρ h => sp.el₁ q ρ h (sigCode sA sB q ρ h) (den_sigCode sA sB q ρ h))
    (den_sigCode sA sB)
    (fun q ρ h => denotes_pair (sA.den_code₁ q ρ h) (sB.den_fam₁ q ρ h _ _)
      (denotes_fst (sA.den_code₁ q ρ h) (sB.den_fam₁ q ρ h _ _) (sp.den_el₁ q ρ h _ _))
      (denotes_snd (sA.den_code₁ q ρ h) (sB.den_fam₁ q ρ h _ _) (sp.den_el₁ q ρ h _ _)))
    (fun q ρ h => sp.den_el₁ q ρ h _ _)
    (fun _ _ _ => Related.of_eqv (M.sig.pair_eta rfl _))

end Full

end SheafModel
