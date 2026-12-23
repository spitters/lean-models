/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Denotation

/-!
# Properties of the interpretation

* `denotes_functional`: the value of a term is unique up to the relation.
* `denotes_res`: values are preserved by restriction to later stages.
* `denotes_ren`, `denotes_subst`: the interpretation commutes with renaming and with substitution.
* `denotes_numeral`: a numeral has the numeral of the model as value.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}}

/-- Closes a case of a former that the fragment excludes: `Denotes` is `False` there, so the goal is
an equivalence of two `False`s or follows from a `False` hypothesis. -/
macro "fragment_absurd" : tactic =>
  `(tactic| first | exact Iff.rfl | (intros; exact Iff.rfl) | (intros; exfalso; assumption))

section Den

variable {n : Nat} {M : FragmentModel.{v, w} Goal K n}

/-! ## Universe lemmas -/

theorem codeEq_of_univ {p : K.P} {l : Nat} {h h' : l < n} {a : (M.C.S p).El (M.univ p l h)}
    {a' : (M.C.S p).El (M.univ p l h')} {A₀ A₀' : (M.C.S p).U l}
    (r : ValueRel M ⟨l + 1, _, a⟩ ⟨l + 1, _, a'⟩) (c : (M.C.S p).CodeEq (M.univOut h a) A₀)
    (c' : (M.C.S p).CodeEq (M.univOut h' a') A₀') : (M.C.S p).CodeEq A₀ A₀' :=
  have E := (M.C.S p).codeEq_equiv l
  E.trans (E.symm c) (E.trans ((M.univ_eqv h a a').mp (Related.eqv (valueRel_iff.mp r))) c')

theorem valueRel_univIn {p : K.P} {l : Nat} (h h' : l < n) {P P' : (M.C.S p).U l}
    (c : (M.C.S p).CodeEq P P') :
    ValueRel M ⟨l + 1, M.univ p l h, M.univIn h P⟩ ⟨l + 1, M.univ p l h', M.univIn h' P'⟩ :=
  have E := (M.C.S p).codeEq_equiv l
  valueRel_iff.mpr (Related.of_eqv ((M.univ_eqv h _ _).mpr
    (E.trans (M.univOut_in h P) (E.trans c (E.symm (M.univOut_in h' P'))))))

/-- The restriction of an element of a universe is the element of the restricted code. -/
theorem valueRel_res_univ {p q : K.P} (hq : K.le q p) {l : Nat} (h : l < n)
    (a : (M.C.S p).El (M.univ p l h)) :
    ValueRel M (restrictValue M hq ⟨l + 1, M.univ p l h, a⟩)
      ⟨l + 1, M.univ q l h, M.univIn h (M.C.resU hq (M.univOut h a))⟩ :=
  have E := (M.C.S q).codeEq_equiv l
  valueRel_iff.mpr (Related.trans (Related.cast (M.res_univ hq h) _) (Related.of_eqv ((M.univ_eqv h _ _).mpr
    (E.trans (M.res_univOut hq h a) (E.symm (M.univOut_in h _))))))

theorem valueRel_res_univIn {p q : K.P} (hq : K.le q p) {l : Nat} (h : l < n) (X : (M.C.S p).U l) :
    ValueRel M (restrictValue M hq ⟨l + 1, M.univ p l h, M.univIn h X⟩)
      ⟨l + 1, M.univ q l h, M.univIn h (M.C.resU hq X)⟩ :=
  valueRel_trans (valueRel_res_univ hq h _) (valueRel_univIn h h (M.C.resU_congr hq (M.univOut_in h X)))

/-- From the denotation of a type at a stage, its denotation at a later stage. -/
theorem denotesType_of_res {m : Nat} {A : Tm m} {p q : K.P} (hq : K.le q p) {ρ : Valuation M p m} {l : Nat}
    {A₀ : (M.C.S p).U l} {h : l < n} {a : (M.C.S p).El (M.univ p l h)}
    (k : Denotes M A q (restrictValuation hq ρ) (l + 1) _ (M.C.resEl hq a))
    (c : (M.C.S p).CodeEq (M.univOut h a) A₀)
    (resp : ∀ {ℓ ℓ' : Nat} {T : (M.C.S q).U ℓ} {T' : (M.C.S q).U ℓ'} {x : (M.C.S q).El T}
      {x' : (M.C.S q).El T'}, Denotes M A q (restrictValuation hq ρ) ℓ T x → ValueRel M ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩ →
        Denotes M A q (restrictValuation hq ρ) ℓ' T' x') :
    DenotesType M A q (restrictValuation hq ρ) l (M.C.resU hq A₀) :=
  ⟨h, _, resp k (valueRel_iff.mpr (Related.cast (M.res_univ hq h) _)),
    (M.C.S q).codeEq_equiv l |>.trans (M.res_univOut hq h a) (M.C.resU_congr hq c)⟩

/-! ## Natural numbers -/

theorem related_resEl_natIn {p q : K.P} (hq : K.le q p) (k : Nat) :
    Related (M.C.S q) (M.C.resEl hq (M.nat.natIn (p := p) k)) (M.nat.natIn (p := q) k) :=
  M.nat.res_natIn hq k

theorem related_numIn {p : K.P} {A₀ : (M.C.S p).U 1} (cN : (M.C.S p).CodeEq A₀ (M.nat.natC p)) (k : Nat) :
    Related (M.C.S p) (numIn M cN k) (M.nat.natIn k) :=
  Related.symm (Related.cast _ _)

theorem related_numIn_numIn {p : K.P} {A₀ A₀' : (M.C.S p).U 1} (cN : (M.C.S p).CodeEq A₀ (M.nat.natC p))
    (cN' : (M.C.S p).CodeEq A₀' (M.nat.natC p)) (k : Nat) : Related (M.C.S p) (numIn M cN k) (numIn M cN' k) :=
  Related.trans (related_numIn cN k) (Related.symm (related_numIn cN' k))

/-- The restriction of a numeral is the numeral. -/
theorem related_resEl_numIn {p q : K.P} (hq : K.le q p) {A₀ : (M.C.S p).U 1}
    (cN : (M.C.S p).CodeEq A₀ (M.nat.natC p)) {A₁ : (M.C.S q).U 1}
    (cN' : (M.C.S q).CodeEq A₁ (M.nat.natC q)) (k : Nat) :
    Related (M.C.S q) (M.C.resEl hq (numIn M cN k)) (numIn M cN' k) :=
  Related.trans (M.C.resEl_related hq (related_numIn cN k))
    (Related.trans (related_resEl_natIn hq k) (Related.symm (related_numIn cN' k)))

/-! ## Sums -/

theorem inl_related {p : K.P} {l : Nat} {h₀ : 1 ≤ l} {hl : l ≤ n} {A A' B B' : (M.C.S p).U l}
    (_ : (M.C.S p).CodeEq A A')
    (cB : (M.C.S p).CodeEq B B') {y : (M.C.S p).El A} {y' : (M.C.S p).El A'}
    (r : Related (M.C.S p) y y') :
    Related (M.C.S p) (M.inlEl (h₁ := h₀) (h := hl) (B := B) y)
      (M.inlEl (h₁ := h₀) (h := hl) (B := B') y') :=
  M.inlEl_related h₀ hl cB y y' r

theorem inr_related {p : K.P} {l : Nat} {h₀ : 1 ≤ l} {hl : l ≤ n} {A A' B B' : (M.C.S p).U l}
    (cA : (M.C.S p).CodeEq A A')
    (_ : (M.C.S p).CodeEq B B') {y : (M.C.S p).El B} {y' : (M.C.S p).El B'}
    (r : Related (M.C.S p) y y') :
    Related (M.C.S p) (M.inrEl (h₁ := h₀) (h := hl) (A := A) y)
      (M.inrEl (h₁ := h₀) (h := hl) (A := A') y') :=
  M.inrEl_related h₀ hl cA y y' r

/-- The interpretation is closed under the relation of values. -/
theorem denotes_resp_val {m : Nat} (e : Tm m) {p : K.P} (ρ : Valuation M p m) {ℓ ℓ' : Nat}
    {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {x : (M.C.S p).El T} {x' : (M.C.S p).El T'}
    (h : Denotes M e p ρ ℓ T x) (r : ValueRel M ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩) : Denotes M e p ρ ℓ' T' x' := by
  induction e generalizing p ℓ ℓ' T T' x x'
  case var i => exact valueRel_trans h r
  case sort l =>
    obtain ⟨h₀, h₁, hv⟩ := h
    exact ⟨h₀, h₁, valueRel_trans hv r⟩
  case pi l₁ l₂ A B =>
    obtain ⟨hb₁, hb₂, A₀, B₀, hA, hB, h0, hv⟩ := h
    exact ⟨hb₁, hb₂, A₀, B₀, hA, hB, h0, valueRel_trans hv r⟩
  case lam l₁ l₂ A B b =>
    obtain ⟨hb₁, hb₂, A₀, B₀, f, hA, hB, hb, hv⟩ := h
    exact ⟨hb₁, hb₂, A₀, B₀, f, hA, hB, hb, valueRel_trans hv r⟩
  case app l₁ l₂ A B f a _ _ _ _ =>
    cases l₂
    case succ => fragment_absurd
    obtain ⟨hb₁, hb₂, A₀, B₀, F, y, hA, hB, hf, ha, hv⟩ := h
    exact ⟨hb₁, hb₂, A₀, B₀, F, y, hA, hB, hf, ha, valueRel_trans hv r⟩
  case eq l A a b =>
    obtain ⟨h0, A₀, x₀, y₀, hA, ha, hb, hv⟩ := h
    exact ⟨h0, A₀, x₀, y₀, hA, ha, hb, valueRel_trans hv r⟩
  case refl l A a =>
    obtain ⟨A₀, x₀, hA, ha, hv⟩ := h
    exact ⟨A₀, x₀, hA, ha, valueRel_trans hv r⟩
  case nat =>
    obtain ⟨h₁, hv⟩ := h
    exact ⟨h₁, valueRel_trans hv r⟩
  case zero => exact valueRel_trans h r
  case succ e =>
    obtain ⟨x₀, he, hv⟩ := h
    exact ⟨x₀, he, valueRel_trans hv r⟩
  case natRec l C z s e =>
    obtain ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, hv⟩ := h
    exact ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, valueRel_trans hv r⟩
  case letE A v b _ _ ihb =>
    obtain ⟨w, hv, hb⟩ := h
    exact ⟨w, hv, ihb (extendValuation ρ w) hb r⟩
  case sum l A B _ _ =>
    obtain ⟨e, hlv, h₁, A₀, B₀, hA, hB, hv⟩ := h
    exact ⟨e, hlv, h₁, A₀, B₀, hA, hB, valueRel_trans hv r⟩
  case inl l A B a _ _ _ =>
    obtain ⟨e, hlv, A₀, B₀, y, hA, hB, ha, hv⟩ := h
    exact ⟨e, hlv, A₀, B₀, y, hA, hB, ha, valueRel_trans hv r⟩
  case inr l A B b _ _ _ =>
    obtain ⟨e, hlv, A₀, B₀, y, hA, hB, ha, hv⟩ := h
    exact ⟨e, hlv, A₀, B₀, y, hA, hB, ha, valueRel_trans hv r⟩
  case sumRec l l' A B C c₁ c₂ e _ _ _ ihc₁ ihc₂ _ =>
    obtain ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, hA, hB, hC, he, v, k₁, k₂, hv⟩ := h
    exact ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, hA, hB, hC, he, v, k₁, k₂, valueRel_trans hv r⟩
  case unit l =>
    obtain ⟨e, hlv, h₁, hv⟩ := h
    exact ⟨e, hlv, h₁, valueRel_trans hv r⟩
  case star l =>
    obtain ⟨e, hlv, hv⟩ := h
    exact ⟨e, hlv, valueRel_trans hv r⟩
  case eqRec l₁ l A a C rr b pf =>
    obtain ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, hA, ha, hC, related, hb, hp, hv⟩ := h
    exact ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, hA, ha, hC, related, hb, hp, valueRel_trans hv r⟩
  case sig l₁ l₂ A B =>
    fragment_absurd
  case pair l₁ l₂ A B a b =>
    fragment_absurd
  case fst l₁ l₂ A B e =>
    fragment_absurd
  case snd l₁ l₂ A B e =>
    fragment_absurd
  case quot l A rr =>
    fragment_absurd
  case quotMk l A rr a =>
    fragment_absurd
  case quotSound l A rr a b pp =>
    fragment_absurd
  case quotLift l l₂ A rr B f hh q =>
    fragment_absurd
  case quotInd l A rr β hh q =>
    fragment_absurd

theorem denotesType_resp_code {m : Nat} {e : Tm m} {p : K.P} {ρ : Valuation M p m} {l : Nat}
    {A₀ A₀' : (M.C.S p).U l} (h : DenotesType M e p ρ l A₀) (c : (M.C.S p).CodeEq A₀ A₀') :
    DenotesType M e p ρ l A₀' :=
  h.elim fun hl ⟨a, k, c'⟩ => ⟨hl, a, k, (M.C.S p).codeEq_equiv l |>.trans c' c⟩

/-- The interpretation is closed under the relation of valuations. -/
theorem denotes_resp_env {m : Nat} (e : Tm m) : ∀ {p : K.P} {ρ ρ' : Valuation M p m} (_ : ValuationRel ρ ρ')
    {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}, Denotes M e p ρ ℓ T x →
      Denotes M e p ρ' ℓ T x := by
  induction e
  case var i => exact fun hρ _ _ _ h => valueRel_trans (valueRel_symm (hρ i)) h
  case sort l => exact fun _ _ _ _ h => h
  case pi l₁ l₂ A B ihA ihB =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, kA, cA⟩, hB, h0, hv⟩ := h
    refine ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, ihA hρ kA, cA⟩, fun q hq y => ?_, h0, hv⟩
    obtain ⟨hl', b, kb, cb⟩ := hB q hq y
    exact ⟨hl', b, ihB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) kb, cb⟩
  case lam l₁ l₂ A B b ihA ihB ihb =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, kA, cA⟩, hB, hb, hv⟩ := h
    refine ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, ihA hρ kA, cA⟩, fun q hq y => ?_,
      fun q hq y => ihb (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) (hb q hq y), hv⟩
    obtain ⟨hl', c, kc, cc⟩ := hB q hq y
    exact ⟨hl', c, ihB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) kc, cc⟩
  case app l₁ l₂ A B f a ihA ihB ihf iha =>
    cases l₂
    case succ => fragment_absurd
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, kA, cA⟩, hB, hf, ha, hv⟩ := h
    refine ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, ihA hρ kA, cA⟩, fun q hq z => ?_, ihf hρ hf, iha hρ ha, hv⟩
    obtain ⟨hl', d, kd, cd⟩ := hB q hq z
    exact ⟨hl', d, ihB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) kd, cd⟩
  case eq l A a b ihA iha ihb =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨h0, A₀, x₀, y₀, ⟨hl, c, kA, cA⟩, ha, hb, hv⟩ := h
    exact ⟨h0, A₀, x₀, y₀, ⟨hl, c, ihA hρ kA, cA⟩, iha hρ ha, ihb hρ hb, hv⟩
  case refl l A a ihA iha =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨A₀, x₀, ⟨hl, c, kA, cA⟩, ha, hv⟩ := h
    exact ⟨A₀, x₀, ⟨hl, c, ihA hρ kA, cA⟩, iha hρ ha, hv⟩
  case nat => exact fun _ _ _ _ h => h
  case zero => exact fun _ _ _ _ h => h
  case succ e ihe =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨x₀, he, hv⟩ := h
    exact ⟨x₀, ihe hρ he, hv⟩
  case natRec l C z s e ihC ihz ihs ihe =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, hv⟩ := h
    refine ⟨A₀, cN, C₀, z₀, s₀, x₀, v, fun q hq y => ?_, fun q hq => ihz (valuationRel_restrictValuation hq hρ) (hz q hq),
      fun q hq k y => ihs (valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) (valueRel_refl _))
        (hs q hq k y), ihe hρ he, hl, hv⟩
    obtain ⟨hl, a, ka, ca⟩ := hC q hq y
    exact ⟨hl, a, ihC (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) ka, ca⟩
  case letE A v b _ ihv ihb =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨w, hv, hb⟩ := h
    exact ⟨w, ihv hρ hv, ihb (valuationRel_extendValuation hρ (valueRel_refl w)) hb⟩
  case sum l A B ihA ihB =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hv⟩ := h
    exact ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, ihA hρ kA, cA⟩, ⟨hb, b, ihB hρ kB, cB⟩, hv⟩
  case inl l A B a ihA ihB iha =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩ := h
    exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, ihA hρ kA, cA⟩, ⟨hb, b, ihB hρ kB, cB⟩, iha hρ ky, hv⟩
  case inr l A B b ihA ihB iha =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩ := h
    exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, ihA hρ kA, cA⟩, ⟨hb, b, ihB hρ kB, cB⟩, iha hρ ky, hv⟩
  case sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hC, he, v, k₁, k₂,
      hv⟩ := h
    refine ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, ihA hρ kA, cA⟩, ⟨hb, b, ihB hρ kB, cB⟩,
      fun q hq y => ?_, ihe hρ he, v,
      fun q hq y hy => ihc₁ (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) (k₁ q hq y hy),
      fun q hq y hy => ihc₂ (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) (k₂ q hq y hy), hv⟩
    obtain ⟨hl, a', kc, cc⟩ := hC q hq y
    exact ⟨hl, a', ihC (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) kc, cc⟩
  case unit l => exact fun _ _ _ _ h => h
  case star l => exact fun _ _ _ _ h => h
  case eqRec l₁ l A a C rr b pf ihA iha ihC ihr ihb ihp =>
    intro p ρ ρ' hρ ℓ T x h
    obtain ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, kA, cA⟩, ha, hC, related, hb, hp, hv⟩ := h
    refine ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, ihA hρ kA, cA⟩, iha hρ ha, fun q hq y e => ?_,
      ihr hρ related, ihb hρ hb, ihp hρ hp, hv⟩
    obtain ⟨hl', d, kd, cd⟩ := hC q hq y e
    exact ⟨hl', d, ihC (valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_refl _)) (valueRel_refl _)) kd, cd⟩
  case sig l₁ l₂ A B ihA ihB =>
    fragment_absurd
  case pair l₁ l₂ A B a b ihA ihB iha ihb =>
    fragment_absurd
  case fst l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case snd l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case quot l A rr ihA ihr =>
    fragment_absurd
  case quotMk l A rr a ihA ihr iha =>
    fragment_absurd
  case quotSound l A rr a b pp ihA ihr iha ihb _ =>
    fragment_absurd
  case quotLift l l₂ A rr B f hh q ihA ihr ihB ihf _ ihq =>
    fragment_absurd
  case quotInd l A rr β hh q ihA ihr ihβ _ ihq =>
    fragment_absurd

theorem denotesType_resp_env {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M p m} (hρ : ValuationRel ρ ρ')
    {l : Nat} {A₀ : (M.C.S p).U l} (h : DenotesType M e p ρ l A₀) : DenotesType M e p ρ' l A₀ :=
  h.elim fun hl ⟨a, k, c⟩ => ⟨hl, a, denotes_resp_env e hρ k, c⟩

/-! ## Functionality (coherence) -/

/-- Two denotations of a type at related valuations are equal codes, given the functionality of
the type's interpretation. -/
theorem codeEq_of_denotesType {m : Nat} {A : Tm m} {p : K.P} {ρ ρ' : Valuation M p m}
    (ih : ∀ {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {x : (M.C.S p).El T}
      {x' : (M.C.S p).El T'}, Denotes M A p ρ ℓ T x → Denotes M A p ρ' ℓ' T' x' →
        ValueRel M ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩)
    {l : Nat} {A₀ A₀' : (M.C.S p).U l} (h : DenotesType M A p ρ l A₀) (h' : DenotesType M A p ρ' l A₀') :
    (M.C.S p).CodeEq A₀ A₀' :=
  h.elim fun _ ⟨_, k, c⟩ => h'.elim fun _ ⟨_, k', c'⟩ => codeEq_of_univ (ih k k') c c'

/-- **Functionality**: at related valuations, two denotations of a term are related. This is the
coherence of the interpretation of two derivations of one judgement. -/
theorem denotes_functional {m : Nat} (e : Tm m) : ∀ {p : K.P} {ρ ρ' : Valuation M p m} (_ : ValuationRel ρ ρ')
    {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {x : (M.C.S p).El T}
    {x' : (M.C.S p).El T'}, Denotes M e p ρ ℓ T x → Denotes M e p ρ' ℓ' T' x' →
      ValueRel M ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩ := by
  induction e
  case var i => exact fun hρ _ _ _ _ _ _ h h' => valueRel_trans (valueRel_symm h) (valueRel_trans (hρ i) h')
  case sort l =>
    exact fun _ _ _ _ _ _ _ ⟨_, _, hv⟩ ⟨_, _, hv'⟩ => valueRel_trans (valueRel_symm hv) hv'
  case pi l₁ l₂ A B ihA ihB =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨hb₁, hb₂, A₀, B₀, hA, hB, h0, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', hA', hB', h0', hv'⟩ := h'
    have cA := codeEq_of_denotesType (ihA hρ) hA hA'
    have cP : (M.C.S p).CodeEq (piFamily M l₂ hb₁ hb₂ A₀ B₀) (piFamily M l₂ hb₁ hb₂ A₀' B₀') :=
      piFamily_congr hb₁ hb₂ cA
      fun hq y y' r => codeEq_of_denotesType (ihB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)))
        (hB _ hq y) (hB' _ hq y')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' cP) hv')
  case lam l₁ l₂ A B b ihA ihB ihb =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨_, _, A₀, B₀, f, hA, hB, hb, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', f', hA', hB', hb', hv'⟩ := h'
    have cA := codeEq_of_denotesType (ihA hρ) hA hA'
    refine valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (lamFamily_related _ _ f f' cA
      (fun hq y y' r => codeEq_of_denotesType (ihB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)))
        (hB _ hq y) (hB' _ hq y'))
      (fun hq y y' r => valueRel_iff.mp (ihb (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r))
        (hb _ hq y) (hb' _ hq y'))))) hv')
  case app l₁ l₂ A B f a ihA ihB ihf iha =>
    cases l₂
    case succ => fragment_absurd
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨_, _, A₀, B₀, F, y, hA, hB, hf, ha, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', F', y', hA', hB', hf', ha', hv'⟩ := h'
    have ry : Related (M.C.S p) (atRefl M y) (atRefl M y') :=
      Related.trans (Related.symm (Related.cast _ _)) (Related.trans (valueRel_iff.mp (iha hρ ha ha')) (Related.cast _ _))
    have cB := codeEq_of_denotesType (ihB (valuationRel_extendValuation (valuationRel_restrictValuation (K.refl p) hρ) (valueRel_iff.mpr ry)))
      (hB _ (K.refl p) _) (hB' _ (K.refl p) _)
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (appFamily_hEqv _ _ F F'
      (valueRel_iff.mp (ihf hρ hf hf')) (K.refl p) _ _ ry cB)) hv')
  case eq l A a b _ iha ihb =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨h0, A₀, x₀, y₀, _, ha, hb, hv⟩ := h
    obtain ⟨h0', A₀', x₀', y₀', _, ha', hb', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha hρ ha ha')
    have ry := valueRel_iff.mp (ihb hρ hb hb')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' (M.eq_congr rx ry)) hv')
  case refl l A a _ iha =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨A₀, x₀, _, ha, hv⟩ := h
    obtain ⟨A₀', x₀', _, ha', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha hρ ha ha')
    exact valueRel_trans (valueRel_symm hv)
      (valueRel_trans (valueRel_iff.mpr ⟨M.eq_congr rx rx, M.C.prop_irrel _ _⟩) hv')
  case nat =>
    exact fun _ _ _ _ _ _ _ ⟨_, hv⟩ ⟨_, hv'⟩ => valueRel_trans (valueRel_symm hv) hv'
  case zero => exact fun _ _ _ _ _ _ _ h h' => valueRel_trans (valueRel_symm h) h'
  case succ e ihe =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨x₀, he, hv⟩ := h
    obtain ⟨x₀', he', hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.of_eqv
      (M.localSucc_resp (Related.eqv (valueRel_iff.mp (ihe hρ he he')))))) hv')
  case natRec l C z s e ihC ihz ihs ihe =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, hv⟩ := h
    obtain ⟨A₀', cN', C₀', z₀', s₀', x₀', v', hC', hz', hs', he', hl', hv'⟩ := h'
    have ex : Related (M.C.S p) x₀ x₀' := valueRel_iff.mp (ihe hρ he he')
    have rn : ∀ {q : K.P} (hq : K.le q p) (j : Nat),
        Related (M.C.S q) (numAt M cN hq j) (numAt M cN' hq j) := fun _ j => related_numIn_numIn _ _ j
    have hrec : ∀ {q : K.P} (hq : K.le q p) (j : Nat), Related (M.C.S q)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀.fam hq (numAt M cN hq k)))
          (z₀ hq) (s₀ hq) j)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀'.fam hq (numAt M cN' hq k)))
          (z₀' hq) (s₀' hq) j) := by
      intro q hq j
      induction j with
      | zero => exact valueRel_iff.mp (ihz (valuationRel_restrictValuation hq hρ) (hz q hq) (hz' q hq))
      | succ j ih =>
        exact valueRel_iff.mp (ihs (valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr (rn hq j)))
          (valueRel_iff.mpr ih)) (hs q hq j _) (hs' q hq j _))
    have cC : (M.C.S p).CodeEq (C₀.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
        (C₀'.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀')) := by
      obtain ⟨_, a, ka, ca⟩ := hC p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
      obtain ⟨_, a', ka', ca'⟩ := hC' p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀'))
      exact codeEq_of_univ (ihC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ) (valueRel_iff.mpr
        (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (Related.symm (Related.cast _ _)) (Related.trans ex
          (Related.trans (Related.cast _ _) (Related.cast _ _))))))) ka ka') ca ca'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _ (M.cov.dense (M.natCase x₀).cov) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have sk := (M.natCase x₀).num_spec q hq m
      have sk' : Related (M.C.S q) (M.C.resEl hq x₀') (M.nat.natIn ((M.natCase x₀).num q hq m)) :=
        Related.trans (M.C.resEl_related hq (Related.symm ex)) sk
      exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (Related.trans (hl q hq _ sk)
        (Related.trans (hrec hq _) (Related.symm (hl' q hq _ sk')))))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  case letE A v b _ ihv ihb =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨w, hv, hb⟩ := h
    obtain ⟨w', hv', hb'⟩ := h'
    exact ihb (valuationRel_extendValuation hρ (ihv hρ hv hv')) hb hb'
  case sum l A B ihA ihB =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨_, _, h₁, A₀, B₀, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hv⟩ := h
    obtain ⟨_, _, _, A₀', B₀', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h₁ _ (M.sumCode_congr _ _ c₁ c₂)) hv')
  case inl l A B a ihA ihB iha =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inl_related c₁ c₂ (valueRel_iff.mp (iha hρ ky ky')))) hv')
  case inr l A B b ihA ihB iha =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inr_related c₁ c₂ (valueRel_iff.mp (iha hρ ky ky')))) hv')
  case sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨h₀, hl, A₀, B₀, S₀, cS, C₀, s, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hC, ke, v, k₁, k₂, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', S₀', cS', C₀', s', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hC', ke', v', k₁',
      k₂', hv'⟩ := h'
    have cc₁ := codeEq_of_univ (ihA hρ kA kA') cA cA'
    have cc₂ := codeEq_of_univ (ihB hρ kB kB') cB cB'
    have es : Related (M.C.S p) s s' := valueRel_iff.mp (ihe hρ ke ke')
    have cC : (M.C.S p).CodeEq (C₀.at s) (C₀'.at s') := by
      obtain ⟨_, c, kc, cc⟩ := hC p (K.refl p) (SheafModel.atR M.C s)
      obtain ⟨_, c', kc', cc'⟩ := hC' p (K.refl p) (SheafModel.atR M.C s')
      exact codeEq_of_univ (ihC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ) (valueRel_iff.mpr
        (Related.trans (Related.symm (Related.cast _ _)) (Related.trans es (Related.cast _ _))))) kc kc') cc cc'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _
        (M.cov.dense (M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).1) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have r0 : Related (M.C.S q) (M.C.resEl hq s) (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        M.C.resEl_related hq (Related.cast cS s)
      have r0' : Related (M.C.S q) (M.C.resEl hq s') (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        Related.trans (M.C.resEl_related hq (Related.symm es)) r0
      rcases ((M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).2 q hq m) with ⟨y, ey⟩ | ⟨y, ey⟩
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₁) y) := Related.cast _ y
        have e' : Related (M.C.S q) (M.C.resEl hq s')
            (M.inlEl (h₁ := h₀) (h := hl) (B := M.C.resU hq B₀') ((M.C.S q).cast (M.C.resU_congr hq cc₁) y)) :=
          Related.trans r0' (Related.trans ey (M.inlEl_related h₀ hl (M.C.resU_congr hq cc₂) _ _ ry))
        have k := ihc₁ (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry))
          (k₁ q hq y (Related.trans r0 ey)) (k₁' q hq _ e')
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₂) y) := Related.cast _ y
        have e' : Related (M.C.S q) (M.C.resEl hq s')
            (M.inrEl (h₁ := h₀) (h := hl) (A := M.C.resU hq A₀') ((M.C.S q).cast (M.C.resU_congr hq cc₂) y)) :=
          Related.trans r0' (Related.trans ey (M.inrEl_related h₀ hl (M.C.resU_congr hq cc₁) _ _ ry))
        have k := ihc₂ (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry))
          (k₂ q hq y (Related.trans r0 ey)) (k₂' q hq _ e')
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  case unit l =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨_, _, _, hv⟩ := h
    obtain ⟨_, _, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  case star l =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨_, _, hv⟩ := h
    obtain ⟨_, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  case eqRec l₁ l A a C rr b pf _ _ _ ihr _ _ =>
    intro p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    obtain ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, _, _, _, related, _, _, hv⟩ := h
    obtain ⟨A₀', x₀', y₀', C₀', r₀', pv', cC', _, _, _, hr', _, _, hv'⟩ := h'
    have rr0 := valueRel_iff.mp (ihr hρ related hr')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans rr0 (Related.cast _ _)))) hv')
  case sig l₁ l₂ A B ihA ihB =>
    fragment_absurd
  case pair l₁ l₂ A B a b ihA ihB iha ihb =>
    fragment_absurd
  case fst l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case snd l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case quot l A rr ihA ihr =>
    fragment_absurd
  case quotMk l A rr a ihA ihr iha =>
    fragment_absurd
  case quotSound l A rr a b pp ihA ihr iha ihb _ =>
    fragment_absurd
  case quotLift l l₂ A rr B f hh q ihA ihr ihB ihf _ ihq =>
    fragment_absurd
  case quotInd l A rr β hh q ihA ihr ihβ _ ihq =>
    fragment_absurd

/-- **Coherence** in the Kripke interpretation: two pure terms with the same skeleton denote
related values at related valuations (the forgotten codomains are determined by the values of the
body of a `λ`, and for an application into `Prop` by the extensionality of propositions, both
being inhabited). -/
theorem denotes_coh {m : Nat} (x : Tm m) (hx : x.pure = true) : ∀ (y : Tm m), y.pure = true →
    x.skel = y.skel → ∀ {p : K.P} {ρ ρ' : Valuation M p m} (_ : ValuationRel ρ ρ') {ℓ ℓ' : Nat}
    {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {v : (M.C.S p).El T} {v' : (M.C.S p).El T'},
    Denotes M x p ρ ℓ T v → Denotes M y p ρ' ℓ' T' v' → ValueRel M ⟨ℓ, T, v⟩ ⟨ℓ', T', v'⟩ := by
  induction x with
  | var i =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i j
    injection hs with _ e
    subst e
    exact valueRel_trans (valueRel_symm h) (valueRel_trans (hρ i) h')
  | sort l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l'
    injection hs with _ e
    subst e
    obtain ⟨_, _, hv⟩ := h
    obtain ⟨_, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | pi l₁ l₂ A B ihA ihB =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₁' l₂' A' B'
    injection hs with _ e₁ e₂ sA sB
    subst e₁ e₂
    have hx' : (A.pure && B.pure) = true := hx
    have hy' : (A'.pure && B'.pure) = true := hy
    obtain ⟨hb₁, hb₂, A₀, B₀, hA, hB, h0, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', hA', hB', h0', hv'⟩ := h'
    obtain ⟨_, a, kA, cA⟩ := hA
    obtain ⟨_, a', kA', cA'⟩ := hA'
    have c₀ := codeEq_of_univ (ihA (band_left hx') A' (band_left hy') sA hρ kA kA') cA cA'
    have cP : (M.C.S p).CodeEq (piFamily M l₂ hb₁ hb₂ A₀ B₀) (piFamily M l₂ hb₁ hb₂ A₀' B₀') :=
      piFamily_congr hb₁ hb₂ c₀
      fun hq y y' r => by
        obtain ⟨_, b, kB, cB⟩ := hB _ hq y
        obtain ⟨_, b', kB', cB'⟩ := hB' _ hq y'
        exact codeEq_of_univ
          (ihB (band_right hx') B' (band_right hy') sB (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' cP) hv')
  | lam l₁ l₂ A B b ihA _ ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₁' l₂' A' B' b'
    injection hs with _ e₁ e₂ sA _ sb
    subst e₁ e₂
    have hx' : ((A.pure && B.pure) && b.pure) = true := hx
    have hy' : ((A'.pure && B'.pure) && b'.pure) = true := hy
    obtain ⟨_, _, A₀, B₀, f, hA, _, hb, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', f', hA', _, hb', hv'⟩ := h'
    obtain ⟨_, a, kA, cA⟩ := hA
    obtain ⟨_, a', kA', cA'⟩ := hA'
    have c₀ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA hρ kA kA') cA cA'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (lamFamily_related _ _ f f' c₀
      (fun hq y y' r => (valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb
        (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) (hb _ hq y) (hb' _ hq y'))).codeEq)
      (fun hq y y' r => valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb
        (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr r)) (hb _ hq y) (hb' _ hq y'))))) hv')
  | app l₁ l₂ A B f a _ _ ihf iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases l₂
    case succ => exact (h : False).elim
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₁' l₂' A' B' f' a'
    injection hs with _ e₁ e₂ _ _ sf sa
    subst e₁ e₂
    have hx' : ((((A.pure && B.pure) && f.pure) && a.pure)) = true := hx
    have hy' : ((((A'.pure && B'.pure) && f'.pure) && a'.pure)) = true := hy
    obtain ⟨_, _, A₀, B₀, F, y, _, _, fragment, ka, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', F', y', _, _, kf', ka', hv'⟩ := h'
    have rF := valueRel_iff.mp (ihf (band_right (band_left hx')) f' (band_right (band_left hy')) sf hρ
      fragment kf')
    have ry : Related (M.C.S p) (atRefl M y) (atRefl M y') :=
      Related.trans (Related.symm (Related.cast _ _)) (Related.trans (valueRel_iff.mp (iha (band_right hx') a'
        (band_right hy') sa hρ ka ka')) (Related.cast _ _))
    have cB : (M.C.S p).CodeEq (B₀.fam (K.refl p) (atRefl M y))
        (B₀'.fam (K.refl p) (atRefl M y')) :=
      M.prop_ext (fun hq _ => M.C.resEl hq (M.app F' (K.refl p) (atRefl M y')))
        (fun hq _ => M.C.resEl hq (M.app F (K.refl p) (atRefl M y)))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr ⟨cB, M.C.prop_irrel _ _⟩) hv')
  | letE A v b _ ihv ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i A' v' b'
    injection hs with _ _ sv sb
    have hx' : ((A.pure && v.pure) && b.pure) = true := hx
    have hy' : ((A'.pure && v'.pure) && b'.pure) = true := hy
    obtain ⟨w, hw, hb⟩ := h
    obtain ⟨w', hw', hb'⟩ := h'
    exact ihb (band_right hx') b' (band_right hy') sb
      (valuationRel_extendValuation hρ (ihv (band_right (band_left hx')) v' (band_right (band_left hy')) sv hρ hw hw'))
      hb hb'
  | nat =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    obtain ⟨_, hv⟩ := h
    obtain ⟨_, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | zero =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    exact valueRel_trans (valueRel_symm h) h'
  | succ e ih =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' v v' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i e'
    injection hs with _ se
    obtain ⟨x₀, he, hv⟩ := h
    obtain ⟨x₀', he', hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.of_eqv
      (M.localSucc_resp (Related.eqv (valueRel_iff.mp (ih hx e' hy se hρ he he')))))) hv')
  | natRec l C z s e ihC ihz ihs ihe =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l' C' z' s' e'
    injection hs with _ el sC sz ss se
    subst el
    have hx' : (((C.pure && z.pure) && s.pure) && e.pure) = true := hx
    have hy' : (((C'.pure && z'.pure) && s'.pure) && e'.pure) = true := hy
    obtain ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, hv⟩ := h
    obtain ⟨A₀', cN', C₀', z₀', s₀', x₀', v', hC', hz', hs', he', hl', hv'⟩ := h'
    have ex : Related (M.C.S p) x₀ x₀' :=
      valueRel_iff.mp (ihe (band_right hx') e' (band_right hy') se hρ he he')
    have rn : ∀ {q : K.P} (hq : K.le q p) (j : Nat),
        Related (M.C.S q) (numAt M cN hq j) (numAt M cN' hq j) := fun _ j => related_numIn_numIn _ _ j
    have hrec : ∀ {q : K.P} (hq : K.le q p) (j : Nat), Related (M.C.S q)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀.fam hq (numAt M cN hq k)))
          (z₀ hq) (s₀ hq) j)
        (Nat.rec (motive := fun k => (M.C.S q).El (C₀'.fam hq (numAt M cN' hq k)))
          (z₀' hq) (s₀' hq) j) := by
      intro q hq j
      induction j with
      | zero =>
        exact valueRel_iff.mp (ihz (band_right (band_left (band_left hx'))) z'
          (band_right (band_left (band_left hy'))) sz (valuationRel_restrictValuation hq hρ) (hz q hq) (hz' q hq))
      | succ j ih =>
        exact valueRel_iff.mp (ihs (band_right (band_left hx')) s' (band_right (band_left hy')) ss
          (valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr (rn hq j)))
          (valueRel_iff.mpr ih)) (hs q hq j _) (hs' q hq j _))
    have cC : (M.C.S p).CodeEq (C₀.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
        (C₀'.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀')) := by
      obtain ⟨_, a, ka, ca⟩ := hC p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀))
      obtain ⟨_, a', ka', ca'⟩ := hC' p (K.refl p) (SheafModel.atR M.C
        ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN') x₀'))
      exact codeEq_of_univ (ihC (band_left (band_left (band_left hx'))) C'
        (band_left (band_left (band_left hy'))) sC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ) (valueRel_iff.mpr
        (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (Related.symm (Related.cast _ _)) (Related.trans ex
          (Related.trans (Related.cast _ _) (Related.cast _ _))))))) ka ka') ca ca'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _ (M.cov.dense (M.natCase x₀).cov) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have sk := (M.natCase x₀).num_spec q hq m
      have sk' : Related (M.C.S q) (M.C.resEl hq x₀') (M.nat.natIn ((M.natCase x₀).num q hq m)) :=
        Related.trans (M.C.resEl_related hq (Related.symm ex)) sk
      exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (Related.trans (hl q hq _ sk)
        (Related.trans (hrec hq _) (Related.symm (hl' q hq _ sk')))))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  | eq l A a b _ iha ihb =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' a' b'
    injection hs with _ el _ sa sb
    subst el
    have hx' : ((A.pure && a.pure) && b.pure) = true := hx
    have hy' : ((A'.pure && a'.pure) && b'.pure) = true := hy
    obtain ⟨h0, A₀, x₀, y₀, _, ha, hb, hv⟩ := h
    obtain ⟨h0', A₀', x₀', y₀', _, ha', hb', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha (band_right (band_left hx')) a' (band_right (band_left hy')) sa
      hρ ha ha')
    have ry := valueRel_iff.mp (ihb (band_right hx') b' (band_right hy') sb hρ hb hb')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h0 h0' (M.eq_congr rx ry)) hv')
  | refl l A a _ iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' a'
    injection hs with _ el _ sa
    subst el
    have hx' : (A.pure && a.pure) = true := hx
    have hy' : (A'.pure && a'.pure) = true := hy
    obtain ⟨A₀, x₀, _, ha, hv⟩ := h
    obtain ⟨A₀', x₀', _, ha', hv'⟩ := h'
    have rx := valueRel_iff.mp (iha (band_right hx') a' (band_right hy') sa hρ ha ha')
    exact valueRel_trans (valueRel_symm hv)
      (valueRel_trans (valueRel_iff.mpr ⟨M.eq_congr rx rx, M.C.prop_irrel _ _⟩) hv')
  | eqRec l₁ l A a C rr b pf _ _ _ ihr _ _ =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ l₀' A' a' C' rr' b' pf'
    injection hs with _ el el' _ _ _ sr _ _
    subst el el'
    have hx' : (((C.pure && rr.pure) && b.pure) && pf.pure) = true := hx
    have hy' : (((C'.pure && rr'.pure) && b'.pure) && pf'.pure) = true := hy
    obtain ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, _, _, _, related, _, _, hv⟩ := h
    obtain ⟨A₀', x₀', y₀', C₀', r₀', pv', cC', _, _, _, hr', _, _, hv'⟩ := h'
    have rr0 := valueRel_iff.mp (ihr (band_right (band_left (band_left hx'))) rr'
      (band_right (band_left (band_left hy'))) sr hρ related hr')
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans rr0 (Related.cast _ _)))) hv')
  | sum l A B ihA ihB =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' B'
    injection hs with _ el sA sB
    subst el
    have hx' : (A.pure && B.pure) = true := hx
    have hy' : (A'.pure && B'.pure) = true := hy
    obtain ⟨_, _, h₁, A₀, B₀, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hv⟩ := h
    obtain ⟨_, _, _, A₀', B₀', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left hx') A' (band_left hy') sA hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right hx') B' (band_right hy') sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn h₁ _ (M.sumCode_congr _ _ c₁ c₂)) hv')
  | inl l A B a ihA ihB iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' B' a'
    injection hs with _ el sA sB sa
    subst el
    have hx' : ((A.pure && B.pure) && a.pure) = true := hx
    have hy' : ((A'.pure && B'.pure) && a'.pure) = true := hy
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA
      hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right (band_left hx')) B' (band_right (band_left hy'))
      sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inl_related c₁ c₂ (valueRel_iff.mp (iha (band_right hx') a' (band_right hy') sa hρ ky ky'))))
      hv')
  | inr l A B b ihA ihB iha =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ A' B' b'
    injection hs with _ el sA sB sb
    subst el
    have hx' : ((A.pure && B.pure) && b.pure) = true := hx
    have hy' : ((A'.pure && B'.pure) && b'.pure) = true := hy
    obtain ⟨_, _, A₀, B₀, y, ⟨_, a₁, kA, cA⟩, ⟨_, b₁, kB, cB⟩, ky, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', y', ⟨_, a₁', kA', cA'⟩, ⟨_, b₁', kB', cB'⟩, ky', hv'⟩ := h'
    have c₁ := codeEq_of_univ (ihA (band_left (band_left hx')) A' (band_left (band_left hy')) sA
      hρ kA kA') cA cA'
    have c₂ := codeEq_of_univ (ihB (band_right (band_left hx')) B' (band_right (band_left hy'))
      sB hρ kB kB') cB cB'
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr
      (inr_related c₁ c₂ (valueRel_iff.mp (iha (band_right hx') b' (band_right hy') sb hρ ky ky'))))
      hv')
  | sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    rename_i l₀ l₀' A' B' C' c₁' c₂' e'
    injection hs with _ el el' sA sB sC sc₁ sc₂ se
    subst el el'
    have hx' : (((((A.pure && B.pure) && C.pure) && c₁.pure) && c₂.pure) && e.pure) = true := hx
    have hy' : (((((A'.pure && B'.pure) && C'.pure) && c₁'.pure) && c₂'.pure) && e'.pure) = true :=
      hy
    obtain ⟨h₀, hl, A₀, B₀, S₀, cS, C₀, s, ⟨_, a, kA, cA⟩, ⟨_, b, kB, cB⟩, hC, ke, v, k₁, k₂, hv⟩ := h
    obtain ⟨_, _, A₀', B₀', S₀', cS', C₀', s', ⟨_, a', kA', cA'⟩, ⟨_, b', kB', cB'⟩, hC', ke', v', k₁',
      k₂', hv'⟩ := h'
    have cc₁ := codeEq_of_univ (ihA (band_left (band_left (band_left (band_left (band_left hx'))))) A'
      (band_left (band_left (band_left (band_left (band_left hy'))))) sA hρ kA kA') cA cA'
    have cc₂ := codeEq_of_univ (ihB (band_right (band_left (band_left (band_left (band_left hx')))))
      B' (band_right (band_left (band_left (band_left (band_left hy'))))) sB hρ kB kB') cB cB'
    have es : Related (M.C.S p) s s' :=
      valueRel_iff.mp (ihe (band_right hx') e' (band_right hy') se hρ ke ke')
    have cC : (M.C.S p).CodeEq (C₀.at s) (C₀'.at s') := by
      obtain ⟨_, c, kc, cc⟩ := hC p (K.refl p) (SheafModel.atR M.C s)
      obtain ⟨_, c', kc', cc'⟩ := hC' p (K.refl p) (SheafModel.atR M.C s')
      exact codeEq_of_univ (ihC (band_right (band_left (band_left (band_left hx')))) C'
        (band_right (band_left (band_left (band_left hy')))) sC (valuationRel_extendValuation (valuationRel_restrictValuation _ hρ)
        (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _)) (Related.trans es (Related.cast _ _))))) kc kc') cc cc'
    have hvv : Related (M.C.S p) v v' := by
      refine Related.trans (Related.cast cC v) (Related.of_eqv (M.separated _
        (M.cov.dense (M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).1) _ _ ?_))
      intro q hq hm
      refine hm.elim fun m => ?_
      have r0 : Related (M.C.S q) (M.C.resEl hq s) (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        M.C.resEl_related hq (Related.cast cS s)
      have r0' : Related (M.C.S q) (M.C.resEl hq s') (M.C.resEl hq ((M.C.S p).cast cS s)) :=
        Related.trans (M.C.resEl_related hq (Related.symm es)) r0
      rcases ((M.sumCase (h₁ := h₀) (h := hl) ((M.C.S p).cast cS s)).2 q hq m) with ⟨y, ey⟩ | ⟨y, ey⟩
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₁) y) := Related.cast _ y
        have e₁ : Related (M.C.S q) (M.C.resEl hq s')
            (M.inlEl (h₁ := h₀) (h := hl) (B := M.C.resU hq B₀') ((M.C.S q).cast (M.C.resU_congr hq cc₁) y)) :=
          Related.trans r0' (Related.trans ey (M.inlEl_related h₀ hl (M.C.resU_congr hq cc₂) _ _ ry))
        have k := ihc₁ (band_right (band_left (band_left hx'))) c₁'
          (band_right (band_left (band_left hy'))) sc₁ (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry))
          (k₁ q hq y (Related.trans r0 ey)) (k₁' q hq _ e₁)
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
      · have ry : Related (M.C.S q) y ((M.C.S q).cast (M.C.resU_congr hq cc₂) y) := Related.cast _ y
        have e₂ : Related (M.C.S q) (M.C.resEl hq s')
            (M.inrEl (h₁ := h₀) (h := hl) (A := M.C.resU hq A₀') ((M.C.S q).cast (M.C.resU_congr hq cc₂) y)) :=
          Related.trans r0' (Related.trans ey (M.inrEl_related h₀ hl (M.C.resU_congr hq cc₁) _ _ ry))
        have k := ihc₂ (band_right (band_left hx')) c₂' (band_right (band_left hy')) sc₂
          (valuationRel_extendValuation (valuationRel_restrictValuation hq hρ) (valueRel_iff.mpr ry)) (k₂ q hq y (Related.trans r0 ey)) (k₂' q hq _ e₂)
        exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast cC v))) (valueRel_iff.mp k))
    exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_iff.mpr hvv) hv')
  | unit l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    injection hs with _ el
    subst el
    obtain ⟨_, _, _, hv⟩ := h
    obtain ⟨_, _, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | star l =>
    intro y hy hs p ρ ρ' hρ ℓ ℓ' T T' x x' h h'
    cases y
    all_goals try first
      | exact absurd hy Bool.false_ne_true
      | (injection hs; done)
    injection hs with _ el
    subst el
    obtain ⟨_, _, hv⟩ := h
    obtain ⟨_, _, hv'⟩ := h'
    exact valueRel_trans (valueRel_symm hv) hv'
  | _ => intro y hy; exact absurd hx Bool.false_ne_true

theorem denotesType_functional {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M p m} (hρ : ValuationRel ρ ρ')
    {l : Nat} {A₀ A₀' : (M.C.S p).U l} (h : DenotesType M e p ρ l A₀) (h' : DenotesType M e p ρ' l A₀') :
    (M.C.S p).CodeEq A₀ A₀' :=
  codeEq_of_denotesType (denotes_functional e hρ) h h'

/-! ## Monotonicity along restriction (the Kripke property) -/

/-- The valuation under a binder after two restrictions, against the composite restriction. -/
theorem valuationRel_binder {m : Nat} {p q s : K.P} (hq : K.le q p) (h' : K.le s q) (ρ : Valuation M p m)
    {l : Nat} (A₀ : (M.C.S p).U l) (y : (M.C.S s).El (M.C.resU h' (M.C.resU hq A₀))) :
    ValuationRel (extendValuation (restrictValuation (K.trans h' hq) ρ) ⟨l, M.C.resU (K.trans h' hq) A₀,
        (M.C.S s).cast (M.C.resU_trans hq h' A₀) y⟩)
      (extendValuation (restrictValuation h' (restrictValuation hq ρ)) ⟨l, M.C.resU h' (M.C.resU hq A₀), y⟩) :=
  valuationRel_extendValuation (fun i => valueRel_symm (valueRel_restrictValue_trans hq h' (ρ i)))
    (valueRel_iff.mpr (Related.symm (Related.cast _ _)))

/-- **Monotonicity**: a denotation at a stage restricts to a denotation at every later stage. -/
theorem denotes_res {m : Nat} (e : Tm m) : ∀ {p : K.P} {ρ : Valuation M p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}, Denotes M e p ρ ℓ T x → ∀ {q : K.P} (hq : K.le q p),
      Denotes M e q (restrictValuation hq ρ) ℓ (M.C.resU hq T) (M.C.resEl hq x) := by
  induction e
  case var i => exact fun h _ hq => valueRel_restrictValue hq h
  case sort l =>
    intro p ρ ℓ T x h q hq
    obtain ⟨h₀, h₁, hv⟩ := h
    refine ⟨h₀, h₁, valueRel_trans ?_ (valueRel_restrictValue hq hv)⟩
    exact valueRel_symm (valueRel_trans (valueRel_res_univIn hq h₁ _)
      (valueRel_univIn h₁ h₁ (M.res_univ hq h₀)))
  case pi l₁ l₂ A B ihA _ =>
    intro p ρ ℓ T x h q hq
    obtain ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, kA, cA⟩, hB, h0, hv⟩ := h
    refine ⟨hb₁, hb₂, M.C.resU hq A₀, B₀.res hq,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r),
      fun s h' y => denotesType_resp_env (valuationRel_binder hq h' ρ A₀ y) (hB s (K.trans h' hq) _), h0, ?_⟩
    exact valueRel_trans (valueRel_univIn h0 h0 ((M.C.S q).codeEq_equiv _ |>.symm (res_piFamily hq hb₁ hb₂)))
      (valueRel_trans (valueRel_symm (valueRel_res_univIn hq h0 _)) (valueRel_restrictValue hq hv))
  case lam l₁ l₂ A B b ihA _ _ =>
    intro p ρ ℓ T x h q hq
    obtain ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, kA, cA⟩, hB, hb, hv⟩ := h
    refine ⟨hb₁, hb₂, M.C.resU hq A₀, B₀.res hq,
      f.res hq,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r),
      fun s h' y => denotesType_resp_env (valuationRel_binder hq h' ρ A₀ y) (hB s (K.trans h' hq) _),
      fun s h' y => denotes_resp_env b (valuationRel_binder hq h' ρ A₀ y) (hb s (K.trans h' hq) _), ?_⟩
    exact valueRel_trans (valueRel_iff.mpr (Related.symm ⟨res_piFamily hq hb₁ hb₂, res_lamFamily hq hb₁ hb₂ f⟩))
      (valueRel_restrictValue hq hv)
  case app l₁ l₂ A B f a ihA _ ihf iha =>
    cases l₂
    case succ => fragment_absurd
    intro p ρ ℓ T x h q hq
    obtain ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, kA, cA⟩, hB, hf, ha, hv⟩ := h
    refine ⟨hb₁, hb₂, M.C.resU hq A₀, B₀.res hq, (M.C.S q).cast (res_piFamily hq hb₁ hb₂) (M.C.resEl hq F),
      M.C.resEl hq y, denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r),
      fun s h' z => denotesType_resp_env (valuationRel_binder hq h' ρ A₀ z) (hB s (K.trans h' hq) _),
      denotes_resp_val f _ (ihf hf hq) (valueRel_iff.mpr (Related.cast _ _)), iha ha hq, ?_⟩
    have r : Related (M.C.S q) ((M.C.S q).cast (M.C.resU_trans (K.refl p) hq A₀)
        (M.C.resEl hq (atRefl M y)))
      ((M.C.S q).cast (M.C.resU_trans hq (K.refl q) A₀) (atRefl M (M.C.resEl hq y))) :=
      Related.trans (Related.symm (Related.cast _ _)) (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast _ _)))
        (Related.trans (Related.cast _ _) (Related.cast _ _)))
    refine valueRel_trans (valueRel_iff.mpr ?_) (valueRel_restrictValue hq hv)
    exact Related.trans (appFamily_res hq hb₁ hb₂ F (K.refl q) (atRefl M (M.C.resEl hq y)))
      (Related.trans ⟨_, (appProp M hb₁ hb₂ F).resp _ (Related.eqv (Related.symm r))⟩
        (Related.symm ⟨_, (appProp M hb₁ hb₂ F).nat (K.refl p) hq (atRefl M y)⟩))
  case eq l A a b ihA iha ihb =>
    intro p ρ ℓ T x h q hq
    obtain ⟨h0, A₀, x₀, y₀, ⟨hl, c, kA, cA⟩, ha, hb, hv⟩ := h
    refine ⟨h0, M.C.resU hq A₀, M.C.resEl hq x₀, M.C.resEl hq y₀,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r), iha ha hq, ihb hb hq, ?_⟩
    exact valueRel_trans (valueRel_univIn h0 h0 ((M.C.S q).codeEq_equiv 0 |>.symm (M.res_eq hq)))
      (valueRel_trans (valueRel_symm (valueRel_res_univIn hq h0 _)) (valueRel_restrictValue hq hv))
  case refl l A a ihA iha =>
    intro p ρ ℓ T x h q hq
    obtain ⟨A₀, x₀, ⟨hl, c, kA, cA⟩, ha, hv⟩ := h
    refine ⟨M.C.resU hq A₀, M.C.resEl hq x₀,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r), iha ha hq, ?_⟩
    exact valueRel_trans (valueRel_iff.mpr ⟨(M.C.S q).codeEq_equiv 0 |>.symm (M.res_eq hq),
      M.C.prop_irrel _ _⟩) (valueRel_restrictValue hq hv)
  case nat =>
    intro p ρ ℓ T x h q hq
    obtain ⟨h₁, hv⟩ := h
    exact ⟨h₁, valueRel_trans (valueRel_symm (valueRel_trans (valueRel_res_univIn hq h₁ _)
      (valueRel_univIn h₁ h₁ (M.nat.res_nat hq)))) (valueRel_restrictValue hq hv)⟩
  case zero =>
    intro p ρ ℓ T x h q hq
    exact valueRel_trans (valueRel_iff.mpr (Related.symm (related_resEl_natIn hq 0))) (valueRel_restrictValue hq h)
  case succ e ihe =>
    intro p ρ ℓ T x h q hq
    obtain ⟨x₀, he, hv⟩ := h
    refine ⟨_, denotes_resp_val e _ (ihe he hq) (valueRel_iff.mpr (Related.cast (M.nat.res_nat hq) _)), ?_⟩
    exact valueRel_trans (valueRel_iff.mpr (Related.symm (M.localSucc_res x₀ hq))) (valueRel_restrictValue hq hv)
  case natRec l C z s e ihC ihz ihs ihe =>
    intro p ρ ℓ T x h q hq
    obtain ⟨A₀, cN, C₀, z₀, s₀, x₀, v, hC, hz, hs, he, hl, hv⟩ := h
    have Eq1 := (M.C.S q).codeEq_equiv 1
    have cN' : (M.C.S q).CodeEq (M.C.resU hq A₀) (M.nat.natC q) :=
      Eq1.trans (M.C.resU_congr hq cN) (M.nat.res_nat hq)
    have cF : ∀ {r : K.P} (related : K.le r q) (j : Nat), (M.C.S r).CodeEq
        ((C₀.res hq).fam related (numAt M cN' related j)) (C₀.fam (K.trans related hq) (numAt M cN (K.trans related hq) j)) :=
      fun related j => C₀.resp_related _ _ (Related.trans (Related.symm (Related.cast _ _)) (related_numIn_numIn _ _ j))
    let z₀' : ∀ {r : K.P} (related : K.le r q), (M.C.S r).El ((C₀.res hq).fam related (numAt M cN' related 0)) :=
      fun related => (M.C.S _).cast ((M.C.S _).codeEq_equiv l |>.symm (cF related 0)) (z₀ (K.trans related hq))
    let s₀' : ∀ {r : K.P} (related : K.le r q) (j : Nat),
        (M.C.S r).El ((C₀.res hq).fam related (numAt M cN' related j)) →
        (M.C.S r).El ((C₀.res hq).fam related (numAt M cN' related (j + 1))) :=
      fun related j y => (M.C.S _).cast ((M.C.S _).codeEq_equiv l |>.symm (cF related (j + 1)))
        (s₀ (K.trans related hq) j ((M.C.S _).cast (cF related j) y))
    let x₀' := (M.C.S q).cast (M.nat.res_nat hq) (M.C.resEl hq x₀)
    have cv : (M.C.S q).CodeEq (M.C.resU hq (C₀.at ((M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm cN) x₀)))
        ((C₀.res hq).at ((M.C.S q).cast (Eq1.symm cN') x₀')) :=
      (M.C.S q).codeEq_equiv l |>.trans (C₀.nat (K.refl p) hq _) (C₀.resp_related _ _
        (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (M.C.resEl_related hq (Related.trans (Related.symm (Related.cast _ _))
          (Related.symm (Related.cast _ _)))) (Related.trans (Related.cast _ _) (Related.trans (Related.cast _ _)
            (Related.trans (Related.cast _ _) (Related.cast _ _)))))))
    refine ⟨M.C.resU hq A₀, cN', C₀.res hq, z₀', s₀', x₀', (M.C.S q).cast cv (M.C.resEl hq v),
      fun r related y => denotesType_resp_env (valuationRel_binder hq related ρ A₀ y) (hC r (K.trans related hq) _),
      fun r related => ?_, fun r related j y => ?_,
      denotes_resp_val e _ (ihe he hq) (valueRel_iff.mpr (Related.cast (M.nat.res_nat hq) _)), ?_,
      valueRel_trans (valueRel_iff.mpr (Related.symm (Related.cast cv _))) (valueRel_restrictValue hq hv)⟩
    · exact denotes_resp_val z _ (denotes_resp_env z (fun i => valueRel_symm (valueRel_restrictValue_trans hq related (ρ i)))
        (hz r (K.trans related hq))) (valueRel_iff.mpr (Related.cast _ _))
    · refine denotes_resp_val s _ (denotes_resp_env s ?_ (hs r (K.trans related hq) j _))
        (valueRel_iff.mpr (Related.cast _ _))
      refine valuationRel_extendValuation (valuationRel_extendValuation (fun i => valueRel_symm (valueRel_restrictValue_trans hq related (ρ i)))
        (valueRel_iff.mpr (Related.symm (related_numIn_numIn _ _ j)))) (valueRel_iff.mpr (Related.symm (Related.cast _ _)))
    · intro r related k ek
      have ek' : Related (M.C.S r) (M.C.resEl (K.trans related hq) x₀) (M.nat.natIn k) :=
        Related.trans (Related.symm (M.C.resEl_trans_related hq related x₀)) (Related.trans
          (M.C.resEl_related related (Related.cast _ _)) ek)
      have hrec : ∀ j, Related (M.C.S r)
          (Nat.rec (motive := fun k => (M.C.S r).El (C₀.fam (K.trans related hq) (numAt M cN (K.trans related hq) k)))
            (z₀ (K.trans related hq)) (s₀ (K.trans related hq)) j)
          (Nat.rec (motive := fun k => (M.C.S r).El ((C₀.res hq).fam related (numAt M cN' related k)))
            (z₀' related) (s₀' related) j) := by
        intro j
        induction j with
        | zero => exact Related.cast _ _
        | succ j ih =>
          exact Related.trans (valueRel_iff.mp (denotes_functional s (valuationRel_extendValuation (valuationRel_refl _)
            (valueRel_iff.mpr (Related.trans ih (Related.cast (cF related j) _))))
            (hs r (K.trans related hq) j _) (hs r (K.trans related hq) j _))) (Related.cast _ _)
      exact Related.trans (M.C.resEl_related related (Related.symm (Related.cast cv _))) (Related.trans
        (M.C.resEl_trans_related hq related v) (Related.trans (hl r (K.trans related hq) k ek') (hrec k)))
  case letE A v b _ ihv ihb =>
    intro p ρ ℓ T x h q hq
    obtain ⟨w, hv, hb⟩ := h
    exact ⟨restrictValue M hq w, ihv hv hq,
      denotes_resp_env b (ρ := restrictValuation hq (extendValuation ρ w)) (ρ' := extendValuation (restrictValuation hq ρ) (restrictValue M hq w))
        (fcases (valueRel_refl _) (fun _ => valueRel_refl _)) (ihb hb hq)⟩
  case sum l A B ihA ihB =>
    intro p ρ ℓ T x h q hq
    obtain ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hv⟩ := h
    refine ⟨e, hlv, h₁, M.C.resU hq A₀, M.C.resU hq B₀,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r),
      denotesType_of_res hq (ihB kB hq) cB (fun k r => denotes_resp_val B _ k r), ?_⟩
    exact valueRel_trans (valueRel_univIn h₁ h₁ ((M.C.S q).codeEq_equiv l |>.symm (M.res_sumCode hq _ _)))
      (valueRel_trans (valueRel_symm (valueRel_res_univIn hq h₁ _)) (valueRel_restrictValue hq hv))
  case inl l A B a ihA ihB iha =>
    intro p ρ ℓ T x h q hq
    obtain ⟨e, hlv, A₀, B₀, y, ⟨ha, a', kA, cA⟩, ⟨hb, b', kB, cB⟩, ky, hv⟩ := h
    refine ⟨e, hlv, M.C.resU hq A₀, M.C.resU hq B₀, M.C.resEl hq y,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r),
      denotesType_of_res hq (ihB kB hq) cB (fun k r => denotes_resp_val B _ k r), iha ky hq, ?_⟩
    exact valueRel_trans (valueRel_symm (valueRel_iff.mpr ⟨M.res_sumCode hq _ _,
      M.res_inlEl hq _ _ y⟩)) (valueRel_restrictValue hq hv)
  case inr l A B b ihA ihB iha =>
    intro p ρ ℓ T x h q hq
    obtain ⟨e, hlv, A₀, B₀, y, ⟨ha, a', kA, cA⟩, ⟨hb, b', kB, cB⟩, ky, hv⟩ := h
    refine ⟨e, hlv, M.C.resU hq A₀, M.C.resU hq B₀, M.C.resEl hq y,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r),
      denotesType_of_res hq (ihB kB hq) cB (fun k r => denotes_resp_val B _ k r), iha ky hq, ?_⟩
    exact valueRel_trans (valueRel_symm (valueRel_iff.mpr ⟨M.res_sumCode hq _ _,
      M.res_inrEl hq _ _ y⟩)) (valueRel_restrictValue hq hv)
  case sumRec l l' A B C c₁ c₂ e ihA ihB _ ihc₁ ihc₂ ihe =>
    intro p ρ ℓ T x h q hq
    obtain ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hC, he, v, k₁, k₂,
      hv⟩ := h
    have cv : (M.C.S q).CodeEq (M.C.resU hq (C₀.at s)) ((C₀.res hq).at (M.C.resEl hq s)) :=
      (M.C.S q).codeEq_equiv l' |>.trans (C₀.nat (K.refl p) hq _) (C₀.resp_related _ _
        (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast _ s)))
          (Related.trans (Related.cast _ _) (Related.cast _ _)))))
    have rv : ∀ {r : K.P} (related : K.le r q), Related (M.C.S r) (M.C.resEl (K.trans related hq) v)
        (M.C.resEl related ((M.C.S q).cast cv (M.C.resEl hq v))) := fun related =>
      Related.trans (Related.symm (M.C.resEl_trans_related hq related v)) (M.C.resEl_related related (Related.cast cv _))
    refine ⟨el, hlv, M.C.resU hq A₀, M.C.resU hq B₀, M.C.resU hq S₀,
      (M.C.S q).codeEq_equiv l |>.trans (M.C.resU_congr hq cS) (M.res_sumCode hq _ _), C₀.res hq,
      M.C.resEl hq s,
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r),
      denotesType_of_res hq (ihB kB hq) cB (fun k r => denotes_resp_val B _ k r),
      fun r related y => denotesType_resp_env (valuationRel_binder hq related ρ S₀ y) (hC r (K.trans related hq) _),
      ihe he hq, (M.C.S q).cast cv (M.C.resEl hq v), fun r related y hy => ?_, fun r related y hy => ?_,
      valueRel_trans (valueRel_iff.mpr (Related.symm (Related.cast cv _))) (valueRel_restrictValue hq hv)⟩
    · have e' : Related (M.C.S r) (M.C.resEl (K.trans related hq) s)
          (M.inlEl (h₁ := el) (h := hlv) (B := M.C.resU (K.trans related hq) B₀)
            ((M.C.S r).cast (M.C.resU_trans hq related A₀) y)) :=
        Related.trans (Related.symm (M.C.resEl_trans_related hq related s)) (Related.trans hy
          (M.inlEl_related el hlv (M.C.resU_trans hq related B₀) y _ (Related.cast _ y)))
      exact denotes_resp_val c₁ _ (denotes_resp_env c₁ (valuationRel_binder hq related ρ A₀ y)
        (k₁ r (K.trans related hq) _ e')) (valueRel_iff.mpr (rv related))
    · have e' : Related (M.C.S r) (M.C.resEl (K.trans related hq) s)
          (M.inrEl (h₁ := el) (h := hlv) (A := M.C.resU (K.trans related hq) A₀)
            ((M.C.S r).cast (M.C.resU_trans hq related B₀) y)) :=
        Related.trans (Related.symm (M.C.resEl_trans_related hq related s)) (Related.trans hy
          (M.inrEl_related el hlv (M.C.resU_trans hq related A₀) y _ (Related.cast _ y)))
      exact denotes_resp_val c₂ _ (denotes_resp_env c₂ (valuationRel_binder hq related ρ B₀ y)
        (k₂ r (K.trans related hq) _ e')) (valueRel_iff.mpr (rv related))
  case unit l =>
    intro p ρ ℓ T x h q hq
    obtain ⟨e, hlv, h₁, hv⟩ := h
    exact ⟨e, hlv, h₁, valueRel_trans (valueRel_symm (valueRel_trans (valueRel_res_univIn hq h₁ _)
      (valueRel_univIn h₁ h₁ (M.res_unitCode hq _ _)))) (valueRel_restrictValue hq hv)⟩
  case star l =>
    intro p ρ ℓ T x h q hq
    obtain ⟨e, hlv, hv⟩ := h
    exact ⟨e, hlv, valueRel_trans (valueRel_iff.mpr (Related.trans (Related.of_eqv (M.unitCode_eqv _ _ (M.starEl q _ _)
      ((M.C.S q).cast (M.res_unitCode hq _ _) (M.C.resEl hq (M.starEl p _ _))))) (Related.symm (Related.cast _ _))))
      (valueRel_restrictValue hq hv)⟩
  case eqRec l₁ l A a C rr b pf ihA iha ihC ihr ihb ihp =>
    intro p ρ ℓ T x h q hq
    obtain ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, kA, cA⟩, ha, hC, related, hb, hp, hv⟩ := h
    have Eq0 := (M.C.S q).codeEq_equiv 0
    have El' := (M.C.S q).codeEq_equiv l
    have cE : ∀ {s : K.P} (hs : K.le s q) (y : (M.C.S s).El (M.C.resU hs (M.C.resU hq A₀))),
        (M.C.S s).CodeEq (M.eqC (M.C.resU hs (M.C.resU hq A₀)) (M.C.resEl hs (M.C.resEl hq x₀)) y)
          (M.eqC (M.C.resU (K.trans hs hq) A₀) (M.C.resEl (K.trans hs hq) x₀)
            ((M.C.S s).cast (M.C.resU_trans hq hs A₀) y)) :=
      fun hs y => M.eq_congr (M.C.resEl_trans_related hq hs x₀) (Related.cast _ y)
    let C₀' : ∀ {s : K.P} (hs : K.le s q) (y : (M.C.S s).El (M.C.resU hs (M.C.resU hq A₀))),
        (M.C.S s).El (M.eqC (M.C.resU hs (M.C.resU hq A₀)) (M.C.resEl hs (M.C.resEl hq x₀)) y) →
          (M.C.S s).U l :=
      fun hs y e => C₀ (K.trans hs hq) ((M.C.S _).cast (M.C.resU_trans hq hs A₀) y)
        ((M.C.S _).cast (cE hs y) e)
    have hC' : ∀ (s : K.P) (hs : K.le s q) (y : (M.C.S s).El (M.C.resU hs (M.C.resU hq A₀)))
        (e : (M.C.S s).El (M.eqC (M.C.resU hs (M.C.resU hq A₀)) (M.C.resEl hs (M.C.resEl hq x₀)) y)),
        DenotesType M C s (extendValuation (extendValuation (restrictValuation hs (restrictValuation hq ρ)) ⟨l₁, M.C.resU hs (M.C.resU hq A₀), y⟩)
          ⟨0, M.eqC (M.C.resU hs (M.C.resU hq A₀)) (M.C.resEl hs (M.C.resEl hq x₀)) y, e⟩) l
          (C₀' hs y e) :=
      fun s hs y e => denotesType_resp_env (valuationRel_extendValuation (valuationRel_binder hq hs ρ A₀ y)
        (valueRel_iff.mpr (Related.symm (Related.cast _ e)))) (hC s (K.trans hs hq) _ _)
    have hxx : Related (M.C.S q) (M.C.resEl hq (M.C.resEl (K.refl p) x₀))
        (M.C.resEl (K.refl q) (M.C.resEl hq x₀)) :=
      Related.trans (M.C.resEl_trans_related _ _ _) (Related.symm (M.C.resEl_trans_related _ _ _))
    have codes : ∀ (y : (M.C.S p).El (M.C.resU (K.refl p) A₀))
        (e : (M.C.S p).El (M.eqC (M.C.resU (K.refl p) A₀) (M.C.resEl (K.refl p) x₀) y))
        (y' : (M.C.S q).El (M.C.resU (K.refl q) (M.C.resU hq A₀)))
        (e' : (M.C.S q).El (M.eqC (M.C.resU (K.refl q) (M.C.resU hq A₀))
          (M.C.resEl (K.refl q) (M.C.resEl hq x₀)) y')),
        Related (M.C.S q) (M.C.resEl hq y) y' →
        (M.C.S q).CodeEq (M.C.resU hq (C₀ (K.refl p) y e)) (C₀' (K.refl q) y' e') := by
      intro y e y' e' ry
      refine denotesType_functional ?_ ((hC p (K.refl p) y e).elim fun _ ⟨_, k, c⟩ =>
        denotesType_of_res hq (ihC k hq) c (fun k r => denotes_resp_val C _ k r)) (hC' q (K.refl q) y' e')
      refine fcases (valueRel_iff.mpr ⟨Eq0.trans (M.res_eq hq) (M.eq_congr hxx ry), M.C.prop_irrel _ _⟩)
        (fcases (valueRel_iff.mpr ry) (fun i => ?_))
      exact valueRel_trans (valueRel_restrictValue_trans (K.refl p) hq (ρ i))
        (valueRel_symm (valueRel_restrictValue_trans hq (K.refl q) (ρ i)))
    have hyy : Related (M.C.S q) (M.C.resEl hq (M.C.resEl (K.refl p) y₀))
        (M.C.resEl (K.refl q) (M.C.resEl hq y₀)) :=
      Related.trans (M.C.resEl_trans_related _ _ _) (Related.symm (M.C.resEl_trans_related _ _ _))
    have cX := codes _ (M.eq_intro ((M.C.S p).eqv_refl _ _)) _
      (M.eq_intro ((M.C.S q).eqv_refl _ _)) hxx
    let pvq : (M.C.S q).El (M.eqC (M.C.resU hq A₀) (M.C.resEl hq x₀) (M.C.resEl hq y₀)) :=
      (M.C.S q).cast (M.res_eq hq) (M.C.resEl hq pv)
    have cY := codes _ (eqAtRefl M pv) _ (eqAtRefl M pvq) hyy
    refine ⟨M.C.resU hq A₀, M.C.resEl hq x₀, M.C.resEl hq y₀, C₀',
      (M.C.S q).cast cX (M.C.resEl hq r₀), pvq,
      El'.trans (El'.symm cX) (El'.trans (M.C.resU_congr hq cC) cY),
      denotesType_of_res hq (ihA kA hq) cA (fun k r => denotes_resp_val A _ k r), iha ha hq, hC',
      denotes_resp_val rr _ (ihr related hq) (valueRel_iff.mpr (Related.cast _ _)), ihb hb hq,
      denotes_resp_val pf _ (ihp hp hq) (valueRel_iff.mpr (Related.cast _ _)), ?_⟩
    exact valueRel_trans (valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _)) (Related.trans
      (Related.symm (Related.cast _ _)) (M.C.resEl_related hq (Related.cast _ _))))) (valueRel_restrictValue hq hv)
  case sig l₁ l₂ A B ihA _ =>
    fragment_absurd
  case pair l₁ l₂ A B a b ihA _ iha ihb =>
    fragment_absurd
  case fst l₁ l₂ A B e ihA _ ihe =>
    fragment_absurd
  case snd l₁ l₂ A B e ihA _ ihe =>
    fragment_absurd
  case quot l A rr ihA ihr =>
    fragment_absurd
  case quotMk l A rr a ihA ihr iha =>
    fragment_absurd
  case quotSound l A rr a b pp ihA ihr iha ihb _ =>
    fragment_absurd
  case quotLift l l₂ A rr B f hh q ihA ihr ihB ihf _ ihq =>
    fragment_absurd
  case quotInd l A rr β hh q ihA ihr ihβ _ ihq =>
    fragment_absurd

theorem denotesType_res {m : Nat} {e : Tm m} {p q : K.P} (hq : K.le q p) {ρ : Valuation M p m} {l : Nat}
    {A₀ : (M.C.S p).U l} (h : DenotesType M e p ρ l A₀) : DenotesType M e q (restrictValuation hq ρ) l (M.C.resU hq A₀) :=
  h.elim fun _ ⟨_, k, c⟩ => denotesType_of_res hq (denotes_res e k hq) c (fun k r => denotes_resp_val e _ k r)

/-! ## Renaming and substitution -/

theorem valuationRel_liftR {m m' : Nat} (r : Fin m → Fin m') {p : K.P} {ρ : Valuation M p m'} {ρ' : Valuation M p m}
    (h : ∀ i, ValueRel M (ρ (r i)) (ρ' i)) {q : K.P} (hq : K.le q p) (v : Value M q) :
    ∀ i, ValueRel M (extendValuation (restrictValuation hq ρ) v (Tm.liftR r i)) (extendValuation (restrictValuation hq ρ') v i) :=
  fcases (valueRel_refl v) (fun i => valueRel_restrictValue hq (h i))

theorem valuationRel_liftR2 {m m' : Nat} (r : Fin m → Fin m') {p : K.P} {ρ : Valuation M p m'}
    {ρ' : Valuation M p m} (h : ∀ i, ValueRel M (ρ (r i)) (ρ' i)) {q : K.P} (hq : K.le q p) (a b : Value M q) :
    ∀ i, ValueRel M (extendValuation (extendValuation (restrictValuation hq ρ) a) b (Tm.liftR (Tm.liftR r) i))
      (extendValuation (extendValuation (restrictValuation hq ρ') a) b i) :=
  fcases (valueRel_refl b) (fcases (valueRel_refl a) (fun i => valueRel_restrictValue hq (h i)))

/-- **Renaming**. -/
theorem denotes_ren {m : Nat} (e : Tm m) : ∀ {m' : Nat} (r : Fin m → Fin m') {p : K.P}
    {ρ : Valuation M p m'} {ρ' : Valuation M p m} (_ : ∀ i, ValueRel M (ρ (r i)) (ρ' i)) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T},
    Denotes M (e.ren r) p ρ ℓ T x ↔ Denotes M e p ρ' ℓ T x := by
  induction e
  case var i =>
    intro _ r _ _ _ h _ _ _
    exact ⟨fun k => valueRel_trans (valueRel_symm (h i)) k, fun k => valueRel_trans (h i) k⟩
  case sort l =>
    intros
    exact Iff.rfl
  case pi l₁ l₂ A B ihA ihB =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, kA, cA⟩, kB, h0, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, (ihA r h).mp kA, cA⟩, fun q hq y => ?_, h0, hv⟩
      obtain ⟨hl', b, kb, cb⟩ := kB q hq y
      exact ⟨hl', b, (ihB _ (valuationRel_liftR r h hq _)).mp kb, cb⟩
    · rintro ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, kA, cA⟩, kB, h0, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, (ihA r h).mpr kA, cA⟩, fun q hq y => ?_, h0, hv⟩
      obtain ⟨hl', b, kb, cb⟩ := kB q hq y
      exact ⟨hl', b, (ihB _ (valuationRel_liftR r h hq _)).mpr kb, cb⟩
  case lam l₁ l₂ A B b ihA ihB ihb =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, kA, cA⟩, kB, kb, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, (ihA r h).mp kA, cA⟩, fun q hq y => ?_,
        fun q hq y => (ihb _ (valuationRel_liftR r h hq _)).mp (kb q hq y), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kB q hq y
      exact ⟨hl', c, (ihB _ (valuationRel_liftR r h hq _)).mp kc, cc⟩
    · rintro ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, kA, cA⟩, kB, kb, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, (ihA r h).mpr kA, cA⟩, fun q hq y => ?_,
        fun q hq y => (ihb _ (valuationRel_liftR r h hq _)).mpr (kb q hq y), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kB q hq y
      exact ⟨hl', c, (ihB _ (valuationRel_liftR r h hq _)).mpr kc, cc⟩
  case app l₁ l₂ A B f a ihA ihB ihf iha =>
    cases l₂
    case succ => fragment_absurd
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, kA, cA⟩, kB, fragment, ka, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, (ihA r h).mp kA, cA⟩, fun q hq z => ?_,
        (ihf r h).mp fragment, (iha r h).mp ka, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kB q hq z
      exact ⟨hl', d, (ihB _ (valuationRel_liftR r h hq _)).mp kd, cd⟩
    · rintro ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, kA, cA⟩, kB, fragment, ka, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, (ihA r h).mpr kA, cA⟩, fun q hq z => ?_,
        (ihf r h).mpr fragment, (iha r h).mpr ka, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kB q hq z
      exact ⟨hl', d, (ihB _ (valuationRel_liftR r h hq _)).mpr kd, cd⟩
  case eq l A a b ihA iha ihb =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨h0, A₀, x₀, y₀, ⟨hl, c, kA, cA⟩, ka, kb, hv⟩
      exact ⟨h0, A₀, x₀, y₀, ⟨hl, c, (ihA r h).mp kA, cA⟩, (iha r h).mp ka, (ihb r h).mp kb, hv⟩
    · rintro ⟨h0, A₀, x₀, y₀, ⟨hl, c, kA, cA⟩, ka, kb, hv⟩
      exact ⟨h0, A₀, x₀, y₀, ⟨hl, c, (ihA r h).mpr kA, cA⟩, (iha r h).mpr ka, (ihb r h).mpr kb,
        hv⟩
  case refl l A a ihA iha =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨A₀, x₀, ⟨hl, c, kA, cA⟩, ka, hv⟩
      exact ⟨A₀, x₀, ⟨hl, c, (ihA r h).mp kA, cA⟩, (iha r h).mp ka, hv⟩
    · rintro ⟨A₀, x₀, ⟨hl, c, kA, cA⟩, ka, hv⟩
      exact ⟨A₀, x₀, ⟨hl, c, (ihA r h).mpr kA, cA⟩, (iha r h).mpr ka, hv⟩
  case nat =>
    intros
    exact Iff.rfl
  case zero =>
    intros
    exact Iff.rfl
  case succ e ihe =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨x₀, ke, hv⟩
      exact ⟨x₀, (ihe r h).mp ke, hv⟩
    · rintro ⟨x₀, ke, hv⟩
      exact ⟨x₀, (ihe r h).mpr ke, hv⟩
  case natRec l C z s e ihC ihz ihs ihe =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨A₀, cN, C₀, z₀, s₀, x₀, v, kC, kz, ks, ke, kl, hv⟩
      refine ⟨A₀, cN, C₀, z₀, s₀, x₀, v, fun q hq y => ?_,
        fun q hq => (ihz r (fun i => valueRel_restrictValue hq (h i))).mp (kz q hq),
        fun q hq k y => (ihs _ (valuationRel_liftR2 r h hq _ _)).mp (ks q hq k y), (ihe r h).mp ke, kl, hv⟩
      obtain ⟨hl, a, ka, ca⟩ := kC q hq y
      exact ⟨hl, a, (ihC _ (valuationRel_liftR r h hq _)).mp ka, ca⟩
    · rintro ⟨A₀, cN, C₀, z₀, s₀, x₀, v, kC, kz, ks, ke, kl, hv⟩
      refine ⟨A₀, cN, C₀, z₀, s₀, x₀, v, fun q hq y => ?_,
        fun q hq => (ihz r (fun i => valueRel_restrictValue hq (h i))).mpr (kz q hq),
        fun q hq k y => (ihs _ (valuationRel_liftR2 r h hq _ _)).mpr (ks q hq k y), (ihe r h).mpr ke, kl, hv⟩
      obtain ⟨hl, a, ka, ca⟩ := kC q hq y
      exact ⟨hl, a, (ihC _ (valuationRel_liftR r h hq _)).mpr ka, ca⟩
  case letE A v b _ ihv ihb =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨w, hv, hb⟩
      exact ⟨w, (ihv r h).mp hv, (ihb (Tm.liftR r) (fcases (valueRel_refl w) h)).mp hb⟩
    · rintro ⟨w, hv, hb⟩
      exact ⟨w, (ihv r h).mpr hv, (ihb (Tm.liftR r) (fcases (valueRel_refl w) h)).mpr hb⟩
  case sum l A B ihA ihB =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hv⟩
      exact ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, (ihA r h).mp kA, cA⟩, ⟨hb, b, (ihB r h).mp kB, cB⟩, hv⟩
    · rintro ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hv⟩
      exact ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, (ihA r h).mpr kA, cA⟩, ⟨hb, b, (ihB r h).mpr kB, cB⟩, hv⟩
  case inl l A B a ihA ihB iha =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA r h).mp kA, cA⟩, ⟨hb, b, (ihB r h).mp kB, cB⟩,
        (iha r h).mp ky, hv⟩
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA r h).mpr kA, cA⟩, ⟨hb, b, (ihB r h).mpr kB, cB⟩,
        (iha r h).mpr ky, hv⟩
  case inr l A B b ihA ihB iha =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA r h).mp kA, cA⟩, ⟨hb, b, (ihB r h).mp kB, cB⟩,
        (iha r h).mp ky, hv⟩
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA r h).mpr kA, cA⟩, ⟨hb, b, (ihB r h).mpr kB, cB⟩,
        (iha r h).mpr ky, hv⟩
  case sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, kC, ke, v, k₁, k₂,
        hv⟩
      refine ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, (ihA r h).mp kA, cA⟩,
        ⟨hb, b, (ihB r h).mp kB, cB⟩, fun q hq y => ?_, (ihe r h).mp ke, v,
        fun q hq y hy => (ihc₁ _ (valuationRel_liftR r h hq _)).mp (k₁ q hq y hy),
        fun q hq y hy => (ihc₂ _ (valuationRel_liftR r h hq _)).mp (k₂ q hq y hy), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kC q hq y
      exact ⟨hl', c, (ihC _ (valuationRel_liftR r h hq _)).mp kc, cc⟩
    · rintro ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, kC, ke, v, k₁, k₂,
        hv⟩
      refine ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, (ihA r h).mpr kA, cA⟩,
        ⟨hb, b, (ihB r h).mpr kB, cB⟩, fun q hq y => ?_, (ihe r h).mpr ke, v,
        fun q hq y hy => (ihc₁ _ (valuationRel_liftR r h hq _)).mpr (k₁ q hq y hy),
        fun q hq y hy => (ihc₂ _ (valuationRel_liftR r h hq _)).mpr (k₂ q hq y hy), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kC q hq y
      exact ⟨hl', c, (ihC _ (valuationRel_liftR r h hq _)).mpr kc, cc⟩
  case unit l =>
    intros
    exact Iff.rfl
  case star l =>
    intros
    exact Iff.rfl
  case eqRec l₁ l A a C rr b pf ihA iha ihC ihr ihb ihp =>
    intro _ r p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, kA, cA⟩, ka, kC, kr, kb, kp, hv⟩
      refine ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, (ihA r h).mp kA, cA⟩, (iha r h).mp ka,
        fun q hq y e => ?_, (ihr r h).mp kr, (ihb r h).mp kb, (ihp r h).mp kp, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kC q hq y e
      exact ⟨hl', d, (ihC _ (valuationRel_liftR2 r h hq _ _)).mp kd, cd⟩
    · rintro ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, kA, cA⟩, ka, kC, kr, kb, kp, hv⟩
      refine ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, (ihA r h).mpr kA, cA⟩, (iha r h).mpr ka,
        fun q hq y e => ?_, (ihr r h).mpr kr, (ihb r h).mpr kb, (ihp r h).mpr kp, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kC q hq y e
      exact ⟨hl', d, (ihC _ (valuationRel_liftR2 r h hq _ _)).mpr kd, cd⟩
  case sig l₁ l₂ A B ihA ihB =>
    fragment_absurd
  case pair l₁ l₂ A B a b ihA ihB iha ihb =>
    fragment_absurd
  case fst l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case snd l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case quot l A rr ihA ihr =>
    fragment_absurd
  case quotMk l A rr a ihA ihr iha =>
    fragment_absurd
  case quotSound l A rr a b pp ihA ihr iha ihb _ =>
    fragment_absurd
  case quotLift l l₂ A rr B f hh q ihA ihr ihB ihf _ ihq =>
    fragment_absurd
  case quotInd l A rr β hh q ihA ihr ihβ _ ihq =>
    fragment_absurd

theorem denotes_wk {m : Nat} (e : Tm m) {p : K.P} (ρ : Valuation M p m) (v : Value M p) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} :
    Denotes M e.wk p (extendValuation ρ v) ℓ T x ↔ Denotes M e p ρ ℓ T x :=
  denotes_ren e Fin.succ (fun i => valueRel_refl (ρ i))

theorem denotesType_wk {m : Nat} (t : Tm m) {p : K.P} (ρ : Valuation M p m) (v : Value M p) {l : Nat}
    {T : (M.C.S p).U l} : DenotesType M t.wk p (extendValuation ρ v) l T ↔ DenotesType M t p ρ l T :=
  ⟨fun ⟨h, a, k, c⟩ => ⟨h, a, (denotes_wk t ρ v).mp k, c⟩,
   fun ⟨h, a, k, c⟩ => ⟨h, a, (denotes_wk t ρ v).mpr k, c⟩⟩

/-- A substitution denotes a valuation. -/
def SubstDenotes {m m' : Nat} (σ : Fin m → Tm m') {p : K.P} (ρ : Valuation M p m') (ρ' : Valuation M p m) :
    Prop :=
  ∀ i, Denotes M (σ i) p ρ (ρ' i).1 (ρ' i).2.1 (ρ' i).2.2

theorem substDenotes_liftS {m m' : Nat} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M p m'}
    {ρ' : Valuation M p m} (h : SubstDenotes σ ρ ρ') {q : K.P} (hq : K.le q p) (v : Value M q) :
    SubstDenotes (Tm.liftS σ) (extendValuation (restrictValuation hq ρ) v) (extendValuation (restrictValuation hq ρ') v) :=
  fcases (valueRel_refl v) (fun i => (denotes_wk (σ i) _ v).mpr (denotes_res (σ i) (h i) hq))

theorem substDenotes_liftS0 {m m' : Nat} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M p m'}
    {ρ' : Valuation M p m} (h : SubstDenotes σ ρ ρ') (v : Value M p) :
    SubstDenotes (Tm.liftS σ) (extendValuation ρ v) (extendValuation ρ' v) :=
  fcases (valueRel_refl v) (fun i => (denotes_wk (σ i) _ v).mpr (h i))

/-- **Substitution**. -/
theorem denotes_subst {m : Nat} (e : Tm m) : ∀ {m' : Nat} (σ : Fin m → Tm m') {p : K.P}
    {ρ : Valuation M p m'} {ρ' : Valuation M p m} (_ : SubstDenotes σ ρ ρ') {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T}, Denotes M (e.subst σ) p ρ ℓ T x ↔ Denotes M e p ρ' ℓ T x := by
  induction e
  case var i =>
    intro _ σ p ρ ρ' h ℓ T x
    exact ⟨fun k => denotes_functional (σ i) (valuationRel_refl ρ) (h i) k,
      fun k => denotes_resp_val (σ i) ρ (h i) k⟩
  case sort l =>
    intros
    exact Iff.rfl
  case pi l₁ l₂ A B ihA ihB =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, kA, cA⟩, kB, h0, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, (ihA σ h).mp kA, cA⟩, fun q hq y => ?_, h0, hv⟩
      obtain ⟨hl', b, kb, cb⟩ := kB q hq y
      exact ⟨hl', b, (ihB _ (substDenotes_liftS h hq _)).mp kb, cb⟩
    · rintro ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, kA, cA⟩, kB, h0, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, ⟨hl, a, (ihA σ h).mpr kA, cA⟩, fun q hq y => ?_, h0, hv⟩
      obtain ⟨hl', b, kb, cb⟩ := kB q hq y
      exact ⟨hl', b, (ihB _ (substDenotes_liftS h hq _)).mpr kb, cb⟩
  case lam l₁ l₂ A B b ihA ihB ihb =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, kA, cA⟩, kB, kb, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, (ihA σ h).mp kA, cA⟩, fun q hq y => ?_,
        fun q hq y => (ihb _ (substDenotes_liftS h hq _)).mp (kb q hq y), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kB q hq y
      exact ⟨hl', c, (ihB _ (substDenotes_liftS h hq _)).mp kc, cc⟩
    · rintro ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, kA, cA⟩, kB, kb, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, f, ⟨hl, a, (ihA σ h).mpr kA, cA⟩, fun q hq y => ?_,
        fun q hq y => (ihb _ (substDenotes_liftS h hq _)).mpr (kb q hq y), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kB q hq y
      exact ⟨hl', c, (ihB _ (substDenotes_liftS h hq _)).mpr kc, cc⟩
  case app l₁ l₂ A B f a ihA ihB ihf iha =>
    cases l₂
    case succ => fragment_absurd
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, kA, cA⟩, kB, fragment, ka, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, (ihA σ h).mp kA, cA⟩, fun q hq z => ?_,
        (ihf σ h).mp fragment, (iha σ h).mp ka, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kB q hq z
      exact ⟨hl', d, (ihB _ (substDenotes_liftS h hq _)).mp kd, cd⟩
    · rintro ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, kA, cA⟩, kB, fragment, ka, hv⟩
      refine ⟨hb₁, hb₂, A₀, B₀, F, y, ⟨hl, c, (ihA σ h).mpr kA, cA⟩, fun q hq z => ?_,
        (ihf σ h).mpr fragment, (iha σ h).mpr ka, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kB q hq z
      exact ⟨hl', d, (ihB _ (substDenotes_liftS h hq _)).mpr kd, cd⟩
  case eq l A a b ihA iha ihb =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨h0, A₀, x₀, y₀, ⟨hl, c, kA, cA⟩, ka, kb, hv⟩
      exact ⟨h0, A₀, x₀, y₀, ⟨hl, c, (ihA σ h).mp kA, cA⟩, (iha σ h).mp ka, (ihb σ h).mp kb, hv⟩
    · rintro ⟨h0, A₀, x₀, y₀, ⟨hl, c, kA, cA⟩, ka, kb, hv⟩
      exact ⟨h0, A₀, x₀, y₀, ⟨hl, c, (ihA σ h).mpr kA, cA⟩, (iha σ h).mpr ka, (ihb σ h).mpr kb,
        hv⟩
  case refl l A a ihA iha =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨A₀, x₀, ⟨hl, c, kA, cA⟩, ka, hv⟩
      exact ⟨A₀, x₀, ⟨hl, c, (ihA σ h).mp kA, cA⟩, (iha σ h).mp ka, hv⟩
    · rintro ⟨A₀, x₀, ⟨hl, c, kA, cA⟩, ka, hv⟩
      exact ⟨A₀, x₀, ⟨hl, c, (ihA σ h).mpr kA, cA⟩, (iha σ h).mpr ka, hv⟩
  case nat =>
    intros
    exact Iff.rfl
  case zero =>
    intros
    exact Iff.rfl
  case succ e ihe =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨x₀, ke, hv⟩
      exact ⟨x₀, (ihe σ h).mp ke, hv⟩
    · rintro ⟨x₀, ke, hv⟩
      exact ⟨x₀, (ihe σ h).mpr ke, hv⟩
  case natRec l C z s e ihC ihz ihs ihe =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨A₀, cN, C₀, z₀, s₀, x₀, v, kC, kz, ks, ke, kl, hv⟩
      refine ⟨A₀, cN, C₀, z₀, s₀, x₀, v, fun q hq y => ?_,
        fun q hq => (ihz σ (fun i => denotes_res (σ i) (h i) hq)).mp (kz q hq),
        fun q hq k y => (ihs _ (substDenotes_liftS0 (substDenotes_liftS h hq _) _)).mp (ks q hq k y),
        (ihe σ h).mp ke, kl, hv⟩
      obtain ⟨hl, a, ka, ca⟩ := kC q hq y
      exact ⟨hl, a, (ihC _ (substDenotes_liftS h hq _)).mp ka, ca⟩
    · rintro ⟨A₀, cN, C₀, z₀, s₀, x₀, v, kC, kz, ks, ke, kl, hv⟩
      refine ⟨A₀, cN, C₀, z₀, s₀, x₀, v, fun q hq y => ?_,
        fun q hq => (ihz σ (fun i => denotes_res (σ i) (h i) hq)).mpr (kz q hq),
        fun q hq k y => (ihs _ (substDenotes_liftS0 (substDenotes_liftS h hq _) _)).mpr (ks q hq k y),
        (ihe σ h).mpr ke, kl, hv⟩
      obtain ⟨hl, a, ka, ca⟩ := kC q hq y
      exact ⟨hl, a, (ihC _ (substDenotes_liftS h hq _)).mpr ka, ca⟩
  case letE A v b _ ihv ihb =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨w, hv, hb⟩
      exact ⟨w, (ihv σ h).mp hv, (ihb (Tm.liftS σ) (substDenotes_liftS0 h w)).mp hb⟩
    · rintro ⟨w, hv, hb⟩
      exact ⟨w, (ihv σ h).mpr hv, (ihb (Tm.liftS σ) (substDenotes_liftS0 h w)).mpr hb⟩
  case sum l A B ihA ihB =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hv⟩
      exact ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, (ihA σ h).mp kA, cA⟩, ⟨hb, b, (ihB σ h).mp kB, cB⟩, hv⟩
    · rintro ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, hv⟩
      exact ⟨e, hlv, h₁, A₀, B₀, ⟨ha, a, (ihA σ h).mpr kA, cA⟩, ⟨hb, b, (ihB σ h).mpr kB, cB⟩, hv⟩
  case inl l A B a ihA ihB iha =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA σ h).mp kA, cA⟩, ⟨hb, b, (ihB σ h).mp kB, cB⟩,
        (iha σ h).mp ky, hv⟩
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA σ h).mpr kA, cA⟩, ⟨hb, b, (ihB σ h).mpr kB, cB⟩,
        (iha σ h).mpr ky, hv⟩
  case inr l A B b ihA ihB iha =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA σ h).mp kA, cA⟩, ⟨hb, b, (ihB σ h).mp kB, cB⟩,
        (iha σ h).mp ky, hv⟩
    · rintro ⟨e, hlv, A₀, B₀, y, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, ky, hv⟩
      exact ⟨e, hlv, A₀, B₀, y, ⟨ha, a, (ihA σ h).mpr kA, cA⟩, ⟨hb, b, (ihB σ h).mpr kB, cB⟩,
        (iha σ h).mpr ky, hv⟩
  case sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, kC, ke, v, k₁, k₂,
        hv⟩
      refine ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, (ihA σ h).mp kA, cA⟩,
        ⟨hb, b, (ihB σ h).mp kB, cB⟩, fun q hq y => ?_, (ihe σ h).mp ke, v,
        fun q hq y hy => (ihc₁ _ (substDenotes_liftS h hq _)).mp (k₁ q hq y hy),
        fun q hq y hy => (ihc₂ _ (substDenotes_liftS h hq _)).mp (k₂ q hq y hy), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kC q hq y
      exact ⟨hl', c, (ihC _ (substDenotes_liftS h hq _)).mp kc, cc⟩
    · rintro ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, kA, cA⟩, ⟨hb, b, kB, cB⟩, kC, ke, v, k₁, k₂,
        hv⟩
      refine ⟨el, hlv, A₀, B₀, S₀, cS, C₀, s, ⟨ha, a, (ihA σ h).mpr kA, cA⟩,
        ⟨hb, b, (ihB σ h).mpr kB, cB⟩, fun q hq y => ?_, (ihe σ h).mpr ke, v,
        fun q hq y hy => (ihc₁ _ (substDenotes_liftS h hq _)).mpr (k₁ q hq y hy),
        fun q hq y hy => (ihc₂ _ (substDenotes_liftS h hq _)).mpr (k₂ q hq y hy), hv⟩
      obtain ⟨hl', c, kc, cc⟩ := kC q hq y
      exact ⟨hl', c, (ihC _ (substDenotes_liftS h hq _)).mpr kc, cc⟩
  case unit l =>
    intros
    exact Iff.rfl
  case star l =>
    intros
    exact Iff.rfl
  case eqRec l₁ l A a C rr b pf ihA iha ihC ihr ihb ihp =>
    intro _ σ p ρ ρ' h ℓ T x
    constructor
    · rintro ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, kA, cA⟩, ka, kC, kr, kb, kp, hv⟩
      refine ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, (ihA σ h).mp kA, cA⟩, (iha σ h).mp ka,
        fun q hq y e => ?_, (ihr σ h).mp kr, (ihb σ h).mp kb, (ihp σ h).mp kp, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kC q hq y e
      exact ⟨hl', d, (ihC _ (substDenotes_liftS0 (substDenotes_liftS h hq _) _)).mp kd, cd⟩
    · rintro ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, kA, cA⟩, ka, kC, kr, kb, kp, hv⟩
      refine ⟨A₀, x₀, y₀, C₀, r₀, pv, cC, ⟨hl, c, (ihA σ h).mpr kA, cA⟩, (iha σ h).mpr ka,
        fun q hq y e => ?_, (ihr σ h).mpr kr, (ihb σ h).mpr kb, (ihp σ h).mpr kp, hv⟩
      obtain ⟨hl', d, kd, cd⟩ := kC q hq y e
      exact ⟨hl', d, (ihC _ (substDenotes_liftS0 (substDenotes_liftS h hq _) _)).mpr kd, cd⟩
  case sig l₁ l₂ A B ihA ihB =>
    fragment_absurd
  case pair l₁ l₂ A B a b ihA ihB iha ihb =>
    fragment_absurd
  case fst l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case snd l₁ l₂ A B e ihA ihB ihe =>
    fragment_absurd
  case quot l A rr ihA ihr =>
    fragment_absurd
  case quotMk l A rr a ihA ihr iha =>
    fragment_absurd
  case quotSound l A rr a b pp ihA ihr iha ihb _ =>
    fragment_absurd
  case quotLift l l₂ A rr B f hh q ihA ihr ihB ihf _ ihq =>
    fragment_absurd
  case quotInd l A rr β hh q ihA ihr ihβ _ ihq =>
    fragment_absurd

/-- Instantiation of the innermost variable by a term. -/
theorem denotes_inst {m : Nat} (e : Tm (m + 1)) (a : Tm m) {p : K.P} (ρ : Valuation M p m) {v : Value M p}
    (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} :
    Denotes M (e.inst a) p ρ ℓ T x ↔ Denotes M e p (extendValuation ρ v) ℓ T x :=
  have hs : SubstDenotes (fcases a .var) ρ (extendValuation ρ v) := fcases hv (fun i => valueRel_refl (ρ i))
  denotes_subst e _ hs

theorem denotesType_inst {m : Nat} (e : Tm (m + 1)) (a : Tm m) {p : K.P} (ρ : Valuation M p m) {v : Value M p}
    (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) {l : Nat} {T : (M.C.S p).U l} :
    DenotesType M (e.inst a) p ρ l T ↔ DenotesType M e p (extendValuation ρ v) l T :=
  ⟨fun ⟨h, b, k, c⟩ => ⟨h, b, (denotes_inst e a ρ hv).mp k, c⟩,
   fun ⟨h, b, k, c⟩ => ⟨h, b, (denotes_inst e a ρ hv).mpr k, c⟩⟩

end Den

end SheafModel
