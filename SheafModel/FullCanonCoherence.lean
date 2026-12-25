/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullDenotationBasic

/-!
# Coherence of the canonical values in a full model

Two terms with the same skeleton (`Tm.skelQ`: equal up to the annotations that Lean's terms do not have) have related
canonical values at related valuations (`canon_coh`). The proof is by induction on the first term. In every case the
values of the subterms are related by the induction hypotheses, and the clause `…_along` of the operation of the model
at the identity arrow is its congruence. The case of an application uses the clause `FullPi.app_related`, because the
codomain written on an application is not part of the skeleton.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## The clauses along the identity arrow -/

section Identity

variable {C : KripkeCore.{v, w} K}

/-- Equal codes are codes along the identity. -/
theorem codeAlong_refl {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} (c : (C.S p).CodeEq A A') :
    CodeAlong C (K.refl p) A A' :=
  ((C.S p).codeEq_equiv _).trans (C.resU_refl A) c

/-- Codes along the identity are equal. -/
theorem codeEq_of_along_refl {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} (c : CodeAlong C (K.refl p) A A') :
    (C.S p).CodeEq A A' :=
  ((C.S p).codeEq_equiv _).trans (((C.S p).codeEq_equiv _).symm (C.resU_refl A)) c

/-- Related elements are elements along the identity. -/
theorem elAlong_refl {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} {x : (C.S p).El A} {x' : (C.S p).El A'}
    (r : Related (C.S p) x x') : ElAlong C (K.refl p) x x' :=
  Related.trans (C.resEl_refl_related x) r

/-- Elements along the identity are related. -/
theorem related_of_along_refl {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} {x : (C.S p).El A} {x' : (C.S p).El A'}
    (r : ElAlong C (K.refl p) x x') : Related (C.S p) x x' :=
  Related.trans (Related.symm (C.resEl_refl_related x)) r

/-- Related elements are related as elements of the restrictions along the identity. -/
theorem atR_congr {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} {x : (C.S p).El A} {x' : (C.S p).El A'}
    (r : Related (C.S p) x x') : Related (C.S p) (atR C x) (atR C x') :=
  Related.trans (Related.symm (Related.cast _ x)) (Related.trans r (Related.cast _ x'))

end Identity

/-! ## Equal codes and related elements from related canonical values -/

theorem codeEq_of_canon {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c c', P c → P' c' → SemRel M.C c c')
    {ℓ : Nat} {T T' : (M.C.S p).U ℓ} (h : tyW M P ℓ T) (h' : tyW M P' ℓ T') : (M.C.S p).CodeEq T T' :=
  tyRel_iff.mp (tyW_functional f h h')

theorem related_of_canon {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c c', P c → P' c' → SemRel M.C c c')
    {ℓ : Nat} {T T' : (M.C.S p).U ℓ} {x : (M.C.S p).El T} {x' : (M.C.S p).El T'} (h : elW M P ℓ T x)
    (h' : elW M P' ℓ T' x') : Related (M.C.S p) x x' :=
  valueRel_iff.mp (elW_functional f h h')

/-! ## Coherence -/

/-- **Coherence**: terms with the same skeleton have related canonical values at related valuations. -/
theorem canon_coh {m : Nat} (x : Tm m) : ∀ (y : Tm m), x.skelQ = y.skelQ → ∀ {p : K.P}
    {ρ ρ' : Valuation M.C p m}, ValuationRel ρ ρ' → ∀ {c c' : SemVal M.C p}, Canon M x p ρ c →
    Canon M y p ρ' c' → SemRel M.C c c' := by
  induction x with
  | var i =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i j
    injection hs with _ e
    subst e
    subst h
    subst h'
    exact hρ i
  | sort l =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l'
    injection hs with _ e
    subst e
    obtain ⟨_, rfl⟩ := h
    obtain ⟨_, rfl⟩ := h'
    exact tyRel_refl _
  | pi l₁ l₂ A B ihA ihB =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B'
    injection hs with _ e₁ e₂ sA sB
    subst e₁ e₂
    obtain ⟨A₀, B₀, hA, hB, rfl⟩ := h
    obtain ⟨A₀', B₀', hA', hB', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    exact tyRel_iff.mpr (M.pi.pi_congr rfl cA (fun hq y y₁ r =>
      codeEq_of_canon (fun _ _ hc hc' => ihB B' sB (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hB _ hq y) (hB' _ hq y₁)))
  | lam l₁ l₂ A B b ihA ihB ihb =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B' b'
    injection hs with _ e₁ e₂ sA _ sb
    subst e₁ e₂
    obtain ⟨A₀, B₀, f, hA, hB, hb, rfl⟩ := h
    obtain ⟨A₀', B₀', f', hA', hB', hb', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have rf : FunctionAlong M.C (K.refl p) f f' := fun hq y y₁ r =>
      related_of_canon (fun _ _ hc hc' => ihb b' sb (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hb _ hq y) (hb' _ hq y₁)
    have cB : FamilyAlong M.C (K.refl p) B₀ B₀' := fun hq y y₁ r => (rf hq y y₁ r).codeEq
    exact valueRel_iff.mpr (related_of_along_refl
      (M.pi.lam_along (K.refl p) rfl (codeAlong_refl cA) cB f f' rf))
  | app l₁ l₂ A B f a ihA ihB ihf iha =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B' f' a'
    injection hs with _ e₁ e₂ _ _ sf sa
    subst e₁ e₂
    obtain ⟨A₀, B₀, F, x₀, hA, hB, hF, ha, rfl⟩ := h
    obtain ⟨A₀', B₀', F', x₀', hA', hB', hF', ha', rfl⟩ := h'
    have ra : Related (M.C.S p) x₀ x₀' := related_of_canon (fun _ _ hc hc' => iha a' sa hρ hc hc') ha ha'
    have rF : Related (M.C.S p) F F' := related_of_canon (fun _ _ hc hc' => ihf f' sf hρ hc hc') hF hF'
    exact valueRel_iff.mpr (M.pi.app_related rfl F F' ra.codeEq rF (K.refl p) (atR M.C x₀) (atR M.C x₀')
      (atR_congr ra))
  | nat =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    subst h
    subst h'
    exact tyRel_refl _
  | zero =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    subst h
    subst h'
    exact valueRel_refl _
  | succ e ihe =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i e'
    injection hs with _ se
    obtain ⟨x₀, he, rfl⟩ := h
    obtain ⟨x₀', he', rfl⟩ := h'
    have re : Related (M.C.S p) x₀ x₀' := related_of_canon (fun _ _ hc hc' => ihe e' se hρ hc hc') he he'
    exact valueRel_iff.mpr (M.nat.succ_along (K.refl p) (K.refl p) (atR M.C x₀) (atR M.C x₀') (atR_congr re))
  | natRec l C z s e ihC ihz ihs ihe =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' C' z' s' e'
    injection hs with _ e₁ sC sz ss se
    subst e₁
    obtain ⟨C₀, z₀, s₀, x₀, hC, hz, hst, he, rfl⟩ := h
    obtain ⟨C₀', z₀', s₀', x₀', hC', hz', hst', he', rfl⟩ := h'
    have re : Related (M.C.S p) x₀ x₀' := related_of_canon (fun _ _ hc hc' => ihe e' se hρ hc hc') he he'
    have rz : Related (M.C.S p) z₀ z₀' := related_of_canon (fun _ _ hc hc' => ihz z' sz hρ hc hc') hz hz'
    have cC : FamilyAlong M.C (K.refl p) C₀ C₀' := fun hq y y₁ r =>
      codeEq_of_canon (fun _ _ hc hc' => ihC C' sC (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hC _ hq y) (hC' _ hq y₁)
    have rs : StepAlong M.C (K.refl p) s₀ s₀' := fun hq k t k₁ t₁ rk rt =>
      related_of_canon (fun _ _ hc hc' => ihs s' ss (valuationRel_extendValuation
        (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr rk))
        (valueRel_iff.mpr rt)) hc hc') (hst _ hq k t) (hst' _ hq k₁ t₁)
    exact valueRel_iff.mpr (M.nat.natRec_along (K.refl p) cC (elAlong_refl rz) rs (K.refl p) (atR M.C x₀)
      (atR M.C x₀') (atR_congr re))
  | letE A v b ihA ihv ihb =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i A' v' b'
    injection hs with _ sA sv sb
    obtain ⟨w₀, ℓ, T, x₀, hv, hb, rfl⟩ := h
    obtain ⟨w₀', ℓ', T', x₀', hv', hb', rfl⟩ := h'
    have rv : ValueRel M.C w₀ w₀' := elW_functional (fun _ _ hc hc' => ihv v' sv hρ hc hc') hv hv'
    exact elW_functional (fun _ _ hc hc' => ihb b' sb (valuationRel_extendValuation hρ rv) hc hc') hb hb'
  | eq l A a b ihA iha ihb =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' a' b'
    injection hs with _ e₁ sA sa sb
    subst e₁
    obtain ⟨A₀, x₀, y₀, hA, ha, hb, rfl⟩ := h
    obtain ⟨A₀', x₀', y₀', hA', ha', hb', rfl⟩ := h'
    have ra : Related (M.C.S p) x₀ x₀' := related_of_canon (fun _ _ hc hc' => iha a' sa hρ hc hc') ha ha'
    have rb : Related (M.C.S p) y₀ y₀' := related_of_canon (fun _ _ hc hc' => ihb b' sb hρ hc hc') hb hb'
    exact tyRel_iff.mpr (codeEq_of_along_refl (M.eq.eq_along (K.refl p) (elAlong_refl ra) (elAlong_refl rb)))
  | refl l A a ihA iha =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' a'
    injection hs with _ e₁ sA sa
    subst e₁
    obtain ⟨A₀, x₀, hA, ha, rfl⟩ := h
    obtain ⟨A₀', x₀', hA', ha', rfl⟩ := h'
    have ra : Related (M.C.S p) x₀ x₀' := related_of_canon (fun _ _ hc hc' => iha a' sa hρ hc hc') ha ha'
    exact valueRel_iff.mpr (related_of_prop
      (codeEq_of_along_refl (M.eq.eq_along (K.refl p) (elAlong_refl ra) (elAlong_refl ra))) _ _)
  | eqRec l₁ l A a C r b q ihA iha ihC ihr ihb ihq =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l' A' a' C' r' b' q'
    injection hs with _ e₁ e₂ _ _ sC sr sb sq
    subst e₁ e₂
    obtain ⟨ℓ, T, x₀, hr, rfl⟩ := h
    obtain ⟨ℓ', T', x₀', hr', rfl⟩ := h'
    exact elW_functional (fun _ _ hc hc' => ihr r' sr hρ hc hc') hr hr'
  | sig l₁ l₂ A B ihA ihB =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B'
    injection hs with _ e₁ e₂ sA sB
    subst e₁ e₂
    obtain ⟨A₀, B₀, hA, hB, rfl⟩ := h
    obtain ⟨A₀', B₀', hA', hB', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    exact tyRel_iff.mpr (M.sig.sig_congr rfl cA (fun hq y y₁ r =>
      codeEq_of_canon (fun _ _ hc hc' => ihB B' sB (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hB _ hq y) (hB' _ hq y₁)))
  | pair l₁ l₂ A B a b ihA ihB iha ihb =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B' a' b'
    injection hs with _ e₁ e₂ sA sB sa sb
    subst e₁ e₂
    obtain ⟨A₀, B₀, a₀, b₀, hA, hB, ha, hb, rfl⟩ := h
    obtain ⟨A₀', B₀', a₀', b₀', hA', hB', ha', hb', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have cB : FamilyAlong M.C (K.refl p) B₀ B₀' := fun hq y y₁ r =>
      codeEq_of_canon (fun _ _ hc hc' => ihB B' sB (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hB _ hq y) (hB' _ hq y₁)
    have ra : Related (M.C.S p) a₀ a₀' := related_of_canon (fun _ _ hc hc' => iha a' sa hρ hc hc') ha ha'
    have rb : Related (M.C.S p) b₀ b₀' := related_of_canon (fun _ _ hc hc' => ihb b' sb hρ hc hc') hb hb'
    exact valueRel_iff.mpr (related_of_along_refl (M.sig.pair_along (K.refl p) rfl (codeAlong_refl cA) cB
      a₀ b₀ a₀' b₀' (elAlong_refl ra) (elAlong_refl rb)))
  | fst l₁ l₂ A B e ihA ihB ihe =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B' e'
    injection hs with _ e₁ e₂ sA sB se
    subst e₁ e₂
    obtain ⟨A₀, B₀, P, hA, hB, he, rfl⟩ := h
    obtain ⟨A₀', B₀', P', hA', hB', he', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have cB : FamilyAlong M.C (K.refl p) B₀ B₀' := fun hq y y₁ r =>
      codeEq_of_canon (fun _ _ hc hc' => ihB B' sB (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hB _ hq y) (hB' _ hq y₁)
    have re : Related (M.C.S p) P P' := related_of_canon (fun _ _ hc hc' => ihe e' se hρ hc hc') he he'
    exact valueRel_iff.mpr (related_of_along_refl (M.sig.fst_along (K.refl p) rfl (codeAlong_refl cA) cB
      P P' (elAlong_refl re)))
  | snd l₁ l₂ A B e ihA ihB ihe =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l₁' l₂' A' B' e'
    injection hs with _ e₁ e₂ sA sB se
    subst e₁ e₂
    obtain ⟨A₀, B₀, P, hA, hB, he, rfl⟩ := h
    obtain ⟨A₀', B₀', P', hA', hB', he', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have cB : FamilyAlong M.C (K.refl p) B₀ B₀' := fun hq y y₁ r =>
      codeEq_of_canon (fun _ _ hc hc' => ihB B' sB (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hB _ hq y) (hB' _ hq y₁)
    have re : Related (M.C.S p) P P' := related_of_canon (fun _ _ hc hc' => ihe e' se hρ hc hc') he he'
    exact valueRel_iff.mpr (related_of_along_refl (M.sig.snd_along (K.refl p) rfl (codeAlong_refl cA) cB
      P P' (elAlong_refl re)))
  | quot l A r ihA ihr =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' r'
    injection hs with _ e₁ sA sr
    subst e₁
    obtain ⟨h0, A₀, r₀, hA, hr, rfl⟩ := h
    obtain ⟨h0', A₀', r₀', hA', hr', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have rr : Related (M.C.S p) r₀ r₀' := related_of_canon (fun _ _ hc hc' => ihr r' sr hρ hc hc') hr hr'
    exact tyRel_iff.mpr (codeEq_of_along_refl (M.quot.quot_along (K.refl p) (codeAlong_refl cA)
      (M.relOf_along h0 (K.refl p) (codeAlong_refl cA) r₀ r₀' (elAlong_refl rr))))
  | quotMk l A r a ihA ihr iha =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' r' a'
    injection hs with _ e₁ sA sr sa
    subst e₁
    obtain ⟨h0, A₀, r₀, a₀, hA, hr, ha, rfl⟩ := h
    obtain ⟨h0', A₀', r₀', a₀', hA', hr', ha', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have rr : Related (M.C.S p) r₀ r₀' := related_of_canon (fun _ _ hc hc' => ihr r' sr hρ hc hc') hr hr'
    have ra : Related (M.C.S p) a₀ a₀' := related_of_canon (fun _ _ hc hc' => iha a' sa hρ hc hc') ha ha'
    exact valueRel_iff.mpr (M.quot.cls_along (K.refl p) (codeAlong_refl cA)
      (M.relOf_along h0 (K.refl p) (codeAlong_refl cA) r₀ r₀' (elAlong_refl rr)) (K.refl p)
      (atR M.C a₀) (atR M.C a₀') (atR_congr ra))
  | quotSound l A r a b q ihA ihr iha ihb ihq =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' r' a' b' q'
    injection hs with _ e₁ sA sr sa sb sq
    subst e₁
    obtain ⟨h0, A₀, r₀, a₀, b₀, w, hA, hr, ha, hb, rfl⟩ := h
    obtain ⟨h0', A₀', r₀', a₀', b₀', w', hA', hr', ha', hb', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have rr : Related (M.C.S p) r₀ r₀' := related_of_canon (fun _ _ hc hc' => ihr r' sr hρ hc hc') hr hr'
    have ra : Related (M.C.S p) a₀ a₀' := related_of_canon (fun _ _ hc hc' => iha a' sa hρ hc hc') ha ha'
    have rb : Related (M.C.S p) b₀ b₀' := related_of_canon (fun _ _ hc hc' => ihb b' sb hρ hc hc') hb hb'
    have rc : FunctionAlong M.C (K.refl p) (M.quot.cls A₀ (M.relOf h0 r₀)) (M.quot.cls A₀' (M.relOf h0 r₀')) :=
      M.quot.cls_along (K.refl p) (codeAlong_refl cA)
        (M.relOf_along h0 (K.refl p) (codeAlong_refl cA) r₀ r₀' (elAlong_refl rr))
    exact valueRel_iff.mpr (related_of_prop (codeEq_of_along_refl (M.eq.eq_along (K.refl p)
      (elAlong_refl (rc (K.refl p) (atR M.C a₀) (atR M.C a₀') (atR_congr ra)))
      (elAlong_refl (rc (K.refl p) (atR M.C b₀) (atR M.C b₀') (atR_congr rb))))) w w')
  | quotLift l l₂ A r B f g q ihA ihr ihB ihf ihg ihq =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' l₂' A' r' B' f' g' q'
    injection hs with _ e₁ e₂ sA sr sB sf sg sq
    subst e₁ e₂
    obtain ⟨h0, A₀, r₀, B₀, F, hf, x₀, hA, hr, hB, hF, he, rfl⟩ := h
    obtain ⟨h0', A₀', r₀', B₀', F', hf', x₀', hA', hr', hB', hF', he', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have rr : Related (M.C.S p) r₀ r₀' := related_of_canon (fun _ _ hc hc' => ihr r' sr hρ hc hc') hr hr'
    have cB : (M.C.S p).CodeEq B₀ B₀' := codeEq_of_canon (fun _ _ hc hc' => ihB B' sB hρ hc hc') hB hB'
    have rF : Related (M.C.S p) F F' := related_of_canon (fun _ _ hc hc' => ihf f' sf hρ hc hc') hF hF'
    have re : Related (M.C.S p) x₀ x₀' := related_of_canon (fun _ _ hc hc' => ihq q' sq hρ hc hc') he he'
    have cF : FamilyAlong M.C (K.refl p) (constFamily M.C A₀ B₀) (constFamily M.C A₀' B₀') :=
      fun h' _ _ _ => ((M.C.S _).codeEq_equiv _).symm (pullEq M.C (K.refl p) (codeAlong_refl cB) h')
    have rf : FunctionAlong M.C (K.refl p) (M.pi.app rfl F) (M.pi.app rfl F') :=
      M.pi.app_along (K.refl p) rfl (codeAlong_refl cA) cF F F' (elAlong_refl rF)
    exact valueRel_iff.mpr (M.quot.lift_along (K.refl p) @hf @hf' (codeAlong_refl cA)
      (M.relOf_along h0 (K.refl p) (codeAlong_refl cA) r₀ r₀' (elAlong_refl rr)) (codeAlong_refl cB) rf
      (K.refl p) (atR M.C x₀) (atR M.C x₀') (atR_congr re))
  | quotInd l A r β g q ihA ihr ihβ ihg ihq =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' r' β' g' q'
    injection hs with _ e₁ sA sr sβ sg sq
    subst e₁
    obtain ⟨h0, A₀, r₀, β₀, x₀, w, hA, hr, hβ, he, rfl⟩ := h
    obtain ⟨h0', A₀', r₀', β₀', x₀', w', hA', hr', hβ', he', rfl⟩ := h'
    have re : Related (M.C.S p) x₀ x₀' := related_of_canon (fun _ _ hc hc' => ihq q' sq hρ hc hc') he he'
    exact valueRel_iff.mpr (related_of_prop (codeEq_of_canon (fun _ _ hc hc' => ihβ β' sβ
      (valuationRel_extendValuation (valuationRel_restrictValuation (K.refl p) hρ)
        (valueRel_iff.mpr (atR_congr re))) hc hc') (hβ _ (K.refl p) (atR M.C x₀))
      (hβ' _ (K.refl p) (atR M.C x₀'))) w w')
  | sum l A B ihA ihB =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' B'
    injection hs with _ e₁ sA sB
    subst e₁
    obtain ⟨h₀, A₀, B₀, hA, hB, rfl⟩ := h
    obtain ⟨h₀', A₀', B₀', hA', hB', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have cB : (M.C.S p).CodeEq B₀ B₀' := codeEq_of_canon (fun _ _ hc hc' => ihB B' sB hρ hc hc') hB hB'
    exact tyRel_iff.mpr (codeEq_of_along_refl
      (M.sum.sum_along (K.refl p) h₀ (codeAlong_refl cA) (codeAlong_refl cB)))
  | inl l A B a ihA ihB iha =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' B' a'
    injection hs with _ e₁ sA sB sa
    subst e₁
    obtain ⟨h₀, A₀, B₀, a₀, hA, hB, ha, rfl⟩ := h
    obtain ⟨h₀', A₀', B₀', a₀', hA', hB', ha', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have cB : (M.C.S p).CodeEq B₀ B₀' := codeEq_of_canon (fun _ _ hc hc' => ihB B' sB hρ hc hc') hB hB'
    have ra : Related (M.C.S p) a₀ a₀' := related_of_canon (fun _ _ hc hc' => iha a' sa hρ hc hc') ha ha'
    exact valueRel_iff.mpr (M.sum.inl_along (K.refl p) h₀ (codeAlong_refl cA) (codeAlong_refl cB) (K.refl p)
      (atR M.C a₀) (atR M.C a₀') (atR_congr ra))
  | inr l A B b ihA ihB ihb =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l' A' B' b'
    injection hs with _ e₁ sA sB sb
    subst e₁
    obtain ⟨h₀, A₀, B₀, b₀, hA, hB, hb, rfl⟩ := h
    obtain ⟨h₀', A₀', B₀', b₀', hA', hB', hb', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have cB : (M.C.S p).CodeEq B₀ B₀' := codeEq_of_canon (fun _ _ hc hc' => ihB B' sB hρ hc hc') hB hB'
    have rb : Related (M.C.S p) b₀ b₀' := related_of_canon (fun _ _ hc hc' => ihb b' sb hρ hc hc') hb hb'
    exact valueRel_iff.mpr (M.sum.inr_along (K.refl p) h₀ (codeAlong_refl cA) (codeAlong_refl cB) (K.refl p)
      (atR M.C b₀) (atR M.C b₀') (atR_congr rb))
  | sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i k k' A' B' C' c₁' c₂' e'
    injection hs with _ e₁ e₂ sA sB sC sc₁ sc₂ se
    subst e₁ e₂
    obtain ⟨h₀, A₀, B₀, C₀, L, R, s₀, hA, hB, hC, hL, hR, he, rfl⟩ := h
    obtain ⟨h₀', A₀', B₀', C₀', L', R', s₀', hA', hB', hC', hL', hR', he', rfl⟩ := h'
    have cA : (M.C.S p).CodeEq A₀ A₀' := codeEq_of_canon (fun _ _ hc hc' => ihA A' sA hρ hc hc') hA hA'
    have cB : (M.C.S p).CodeEq B₀ B₀' := codeEq_of_canon (fun _ _ hc hc' => ihB B' sB hρ hc hc') hB hB'
    have re : Related (M.C.S p) s₀ s₀' := related_of_canon (fun _ _ hc hc' => ihe e' se hρ hc hc') he he'
    have cC : FamilyAlong M.C (K.refl p) C₀ C₀' := fun hq y y₁ r =>
      codeEq_of_canon (fun _ _ hc hc' => ihC C' sC (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hC _ hq y) (hC' _ hq y₁)
    have rL : SectionAlong M.C (K.refl p) L L' := fun hq y y₁ r =>
      related_of_canon (fun _ _ hc hc' => ihc₁ c₁' sc₁ (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hL _ hq y) (hL' _ hq y₁)
    have rR : SectionAlong M.C (K.refl p) R R' := fun hq y y₁ r =>
      related_of_canon (fun _ _ hc hc' => ihc₂ c₂' sc₂ (valuationRel_extendValuation
        (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) hc hc') (hR _ hq y) (hR' _ hq y₁)
    exact valueRel_iff.mpr (M.sum.sumRec_along (K.refl p) h₀ (codeAlong_refl cA) (codeAlong_refl cB) cC rL rR
      (K.refl p) (atR M.C s₀) (atR M.C s₀') (atR_congr re))
  | unit l =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l'
    injection hs with _ e
    subst e
    obtain ⟨_, rfl⟩ := h
    obtain ⟨_, rfl⟩ := h'
    exact tyRel_refl _
  | star l =>
    intro y hs p ρ ρ' hρ c c' h h'
    cases y
    all_goals try (injection hs; done)
    rename_i l'
    injection hs with _ e
    subst e
    obtain ⟨_, rfl⟩ := h
    obtain ⟨_, rfl⟩ := h'
    exact valueRel_refl _

end Full

end SheafModel
