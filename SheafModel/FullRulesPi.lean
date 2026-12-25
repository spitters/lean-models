/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullInterp

/-!
# Soundness of the rules of `Π` in a full model

`sortDF`, `piDF`, `lamDF`, `appDF`, `beta`: each rule takes the interpretations of its premises to the interpretation
of its conclusion.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## What the terms of `Π` denote -/

theorem denotesTy_pi {m : Nat} {l₁ l₂ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂} (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y)) :
    DenotesTy M (.pi l₁ l₂ A B) p ρ (TypeTheory.imax l₁ l₂) (M.pi.pi rfl A₀ B₀) :=
  Or.inl (cl_of ⟨A₀, B₀, hA, hB, rfl⟩)

theorem denotes_lam {m : Nat} {l₁ l₂ : Nat} {A : Tm m} {B b : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂} {f : KripkeFunction M.C A₀ B₀}
    (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y))
    (hb : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      Denotes M b q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y) (f.f hq y)) :
    Denotes M (.lam l₁ l₂ A B b) p ρ (TypeTheory.imax l₁ l₂) (M.pi.pi rfl A₀ B₀) (M.pi.lam rfl f) :=
  Or.inl (cl_of ⟨A₀, B₀, f, hA, hB, hb, rfl⟩)

theorem denotes_app {m : Nat} {l₁ l₂ : Nat} {A f a : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂}
    {F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l₁ l₂ = TypeTheory.imax l₁ l₂) A₀ B₀)} {y : (M.C.S p).El A₀}
    (hA : DenotesTy M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y))
    (hf : Denotes M f p ρ (TypeTheory.imax l₁ l₂) (M.pi.pi rfl A₀ B₀) F) (ha : Denotes M a p ρ l₁ A₀ y) :
    Denotes M (.app l₁ l₂ A B f a) p ρ l₂ (B₀.fam (K.refl p) (atR M.C y))
      ((M.pi.app rfl F).f (K.refl p) (atR M.C y)) :=
  Or.inl (cl_of ⟨A₀, B₀, F, y, hA, hB, hf, ha, rfl⟩)

/-- **The type of an instance**: if `B` denotes the family `B₀` under the binder and `a` denotes `y`, then `B.inst a`
denotes the value of `B₀` at `y`. -/
theorem denotesTy_inst_fam {m : Nat} {l₁ l₂ : Nat} {a : Tm m} {B : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂} {y : (M.C.S p).El A₀}
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y))
    (ha : Denotes M a p ρ l₁ A₀ y) : DenotesTy M (B.inst a) p ρ l₂ (B₀.fam (K.refl p) (atR M.C y)) :=
  (denotesTy_inst B a ρ (v := ⟨l₁, A₀, y⟩) ha).mpr
    (denotesTy_resp_env (valuationRel_extendAt_refl y) (hB p (K.refl p) (atR M.C y)))

/-- The element of an instance: if `b` denotes the function `f` under the binder and `a` denotes `y`, then `b.inst a`
denotes the value of `f` at `y`. -/
theorem denotes_inst_fun {m : Nat} {l₁ l₂ : Nat} {a : Tm m} {b : Tm (m + 1)} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂} {f : KripkeFunction M.C A₀ B₀} {y : (M.C.S p).El A₀}
    (hb : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      Denotes M b q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y) (f.f hq y))
    (ha : Denotes M a p ρ l₁ A₀ y) :
    Denotes M (b.inst a) p ρ l₂ (B₀.fam (K.refl p) (atR M.C y)) (f.f (K.refl p) (atR M.C y)) :=
  (denotes_inst b a ρ (v := ⟨l₁, A₀, y⟩) ha).mpr
    (denotes_resp_env (valuationRel_extendAt_refl y) (hb p (K.refl p) (atR M.C y)))

/-- A family is a family along the identity. -/
theorem familyAlong_refl {p : K.P} {ℓ ℓ' : Nat} {A : (M.C.S p).U ℓ} (B : KripkeFamily M.C A ℓ') :
    FamilyAlong M.C (K.refl p) B B :=
  fun _ _ _ r => B.resp_related _ _ r

/-- **Related functions have related abstractions.** -/
theorem related_lam {p : K.P} {ℓ ℓ' : Nat} {A : (M.C.S p).U ℓ} {B : KripkeFamily M.C A ℓ'}
    (f g : KripkeFunction M.C A B)
    (h : ∀ {s : K.P} (h' : K.le s p) (y : (M.C.S s).El (M.C.resU h' A)), Related (M.C.S s) (f.f h' y) (g.f h' y)) :
    Related (M.C.S p) (M.pi.lam (rfl : TypeTheory.imax ℓ ℓ' = TypeTheory.imax ℓ ℓ') f) (M.pi.lam rfl g) :=
  related_of_along_refl (FullPi.lam_along M.pi (K.refl p) rfl (codeAlong_refl ((M.C.S p).codeEq_refl A))
    (familyAlong_refl B) f g
    (fun h' _ y₁ r => Related.trans ⟨_, f.resp (K.trans h' (K.refl p)) (Related.eqv r)⟩ (h h' y₁)))

/-! ## The rules -/

variable {m : Nat} {Γ : Ctx m}

/-- `Der.sortDF`: a sort of a level below `n` is a type. -/
def sortDF (l : Nat) (hl : l < n) : Interp M Γ (.sort l) (.sort l) (.sort (l + 1)) :=
  Interp.mkTy (fun p _ _ => M.univ.univ p l hl) (fun p _ _ => M.univ.univ p l hl)
    (fun p ρ _ => denotesTy_sort_intro hl p ρ) (fun p ρ _ => denotesTy_sort_intro hl p ρ)
    (fun p _ _ => (M.C.S p).codeEq_refl _)

/-- The code of a `Π`-type from the interpretations of the domain and the codomain. -/
abbrev piCode {l₁ l₂ : Nat} {A₁ A₂ : Tm m} {B₁ B₂ : Tm (m + 1)} (sA : Interp M Γ A₁ A₂ (.sort l₁))
    (sB : Interp M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) :
    (M.C.S p).U (TypeTheory.imax l₁ l₂) :=
  M.pi.pi rfl (sA.code₁ p ρ h) (sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h))

/-- `Der.piDF`. -/
def piDF (l₁ l₂ : Nat) {A₁ A₂ : Tm m} {B₁ B₂ : Tm (m + 1)} (sA : Interp M Γ A₁ A₂ (.sort l₁))
    (sB : Interp M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) :
    Interp M Γ (.pi l₁ l₂ A₁ B₁) (.pi l₁ l₂ A₂ B₂) (.sort (TypeTheory.imax l₁ l₂)) :=
  Interp.mkTy (piCode sA sB) (piCode sA sB)
    (fun p ρ h => denotesTy_pi (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _))
    (fun p ρ h => denotesTy_pi (sA.den_code₁₂ p ρ h) (sB.den_fam₁₂ p ρ h _ _))
    (fun p _ _ => (M.C.S p).codeEq_refl _)

/-- `Der.lamDF`. -/
def lamDF (l₁ l₂ : Nat) {A₁ A₂ : Tm m} {B b₁ b₂ : Tm (m + 1)} (sA : Interp M Γ A₁ A₂ (.sort l₁))
    (sB : Interp M (Γ.snoc A₁) B B (.sort l₂)) (sb : Interp M (Γ.snoc A₁) b₁ b₂ B) :
    Interp M Γ (.lam l₁ l₂ A₁ B b₁) (.lam l₁ l₂ A₂ B b₂) (.pi l₁ l₂ A₁ B) :=
  Interp.mk (piCode sA sB)
    (fun p ρ h => M.pi.lam rfl (sb.fun₁ p ρ h _ (sA.den_code₁ p ρ h) _ (sB.den_fam₁ p ρ h _ _)))
    (fun p ρ h => M.pi.lam rfl (sb.fun₂ p ρ h _ (sA.den_code₁ p ρ h) _ (sB.den_fam₁ p ρ h _ _)))
    (fun p ρ h => denotesTy_pi (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _))
    (fun p ρ h => denotes_lam (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)
      (fun _ hq y => sb.den_el₁ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _))
    (fun p ρ h => denotes_lam (sA.den_code₁₂ p ρ h) (sB.den_fam₁ p ρ h _ _)
      (fun _ hq y => sb.den_el₂ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _))
    (fun p ρ h => related_lam _ _ (fun h' y => sb.el_rel _ _ (valid_extendAt h (sA.den_code₁ p ρ h) h' y) _ _))

/-- `Der.appDF`. -/
def appDF (l₁ l₂ : Nat) {A f₁ f₂ a₁ a₂ : Tm m} {B : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sf : Interp M Γ f₁ f₂ (.pi l₁ l₂ A B)) (sa : Interp M Γ a₁ a₂ A) :
    Interp M Γ (.app l₁ l₂ A B f₁ a₁) (.app l₁ l₂ A B f₂ a₂) (B.inst a₁) :=
  .el
    { val₁ := fun p ρ h => ⟨l₂, _, (M.pi.app rfl (sf.el₁ p ρ h (piCode sA sB p ρ h)
        (denotesTy_pi (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)))).f (K.refl p)
        (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h)))⟩
      val₂ := fun p ρ h => ⟨l₂, _, (M.pi.app rfl (sf.el₂ p ρ h (piCode sA sB p ρ h)
        (denotesTy_pi (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)))).f (K.refl p)
        (atR M.C (sa.el₂ p ρ h _ (sA.den_code₁ p ρ h)))⟩
      den₁ := fun p ρ h => denotes_app (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sf.den_el₁ p ρ h _ _)
        (sa.den_el₁ p ρ h _ _)
      den₂ := fun p ρ h => denotes_app (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _) (sf.den_el₂ p ρ h _ _)
        (sa.den_el₂ p ρ h _ _)
      rel := fun p ρ h => valueRel_iff.mpr (M.pi.app_related rfl _ _ ((M.C.S p).codeEq_refl _)
        (sf.el_rel p ρ h _ _) (K.refl p) _ _ (atR_congr (sa.el_rel p ρ h _ _)))
      ty := fun p ρ h => denotesTy_inst_fam (B₀ := sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h))
        (sB.den_fam₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _) }

/-- `Der.beta`. -/
def beta (l₁ l₂ : Nat) {A a : Tm m} {B b : Tm (m + 1)} (sA : Interp M Γ A A (.sort l₁))
    (sB : Interp M (Γ.snoc A) B B (.sort l₂)) (sb : Interp M (Γ.snoc A) b b B) (sa : Interp M Γ a a A) :
    Interp M Γ (.app l₁ l₂ A B (.lam l₁ l₂ A B b) a) (b.inst a) (B.inst a) :=
  Interp.mk
    (fun p ρ h => (sB.fam₁ p ρ h _ (sA.den_code₁ p ρ h)).fam (K.refl p)
      (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))))
    (fun p ρ h => (M.pi.app rfl (M.pi.lam rfl
      (sb.fun₁ p ρ h _ (sA.den_code₁ p ρ h) _ (sB.den_fam₁ p ρ h _ _)))).f (K.refl p)
      (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))))
    (fun p ρ h => (sb.fun₁ p ρ h _ (sA.den_code₁ p ρ h) _ (sB.den_fam₁ p ρ h _ _)).f (K.refl p)
      (atR M.C (sa.el₁ p ρ h _ (sA.den_code₁ p ρ h))))
    (fun p ρ h => denotesTy_inst_fam (sB.den_fam₁ p ρ h _ _) (sa.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_app (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)
      (denotes_lam (sA.den_code₁ p ρ h) (sB.den_fam₁ p ρ h _ _)
        (fun _ hq y => sb.den_el₁ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _))
      (sa.den_el₁ p ρ h _ _))
    (fun p ρ h => denotes_inst_fun (f := sb.fun₁ p ρ h _ (sA.den_code₁ p ρ h) _ (sB.den_fam₁ p ρ h _ _))
      (fun _ hq y => sb.den_el₁ _ _ (valid_extendAt h (sA.den_code₁ p ρ h) hq y) _ _) (sa.den_el₁ p ρ h _ _))
    (fun p _ _ => Related.of_eqv (M.pi.beta rfl _ (K.refl p) _))

end Full

end SheafModel
