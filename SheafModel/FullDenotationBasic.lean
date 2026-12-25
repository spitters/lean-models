/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullDenotation

/-!
# The relations of values, and the passage between the two modes

General facts about `ValueRel`, `TyRel`, `SemRel` and the closure `cl`, and the lemmas that lift a property of the
canonical values of a term to its elements (`elW`) and its codes (`tyW`):

* `elW_mono`, `tyW_mono`: a map of canonical values gives a map of elements and of codes;
* `elW_res`, `tyW_res`: the same along a restriction;
* `elW_functional`, `tyW_functional`, `elW_tyW_functional`: related canonical values give related elements, equal
  codes, and an element that stands for the code;
* `tyW_of_elW`, `elW_of_tyW`: an element of a universe gives a code, and a code of a level below `n` gives an element.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat}

/-! ## Relations of values -/

section Values

variable {C : KripkeCore.{v, w} K}

theorem valueRel_iff {p : K.P} {ℓ : Nat} {T T' : (C.S p).U ℓ} {x : (C.S p).El T} {x' : (C.S p).El T'} :
    ValueRel C ⟨ℓ, T, x⟩ ⟨ℓ, T', x'⟩ ↔ Related (C.S p) x x' :=
  ⟨fun ⟨_, r⟩ => r, fun r => ⟨rfl, r⟩⟩

theorem ValueRel.level {p : K.P} {v w : Value C p} (h : ValueRel C v w) : v.1 = w.1 := h.elim fun e _ => e

theorem valueRel_refl {p : K.P} (v : Value C p) : ValueRel C v v := ⟨rfl, Related.refl _⟩

theorem valueRel_symm {p : K.P} {v w : Value C p} (h : ValueRel C v w) : ValueRel C w v := by
  obtain ⟨ℓ, T, x⟩ := v
  obtain ⟨ℓ', T', x'⟩ := w
  obtain ⟨h, related⟩ := h
  change ℓ = ℓ' at h
  subst h
  exact ⟨rfl, Related.symm related⟩

theorem valueRel_trans {p : K.P} {u v w : Value C p} (h : ValueRel C u v) (h' : ValueRel C v w) :
    ValueRel C u w := by
  obtain ⟨ℓ, T, x⟩ := u
  obtain ⟨ℓ', T', x'⟩ := v
  obtain ⟨ℓ'', T'', x''⟩ := w
  obtain ⟨h, related⟩ := h
  change ℓ = ℓ' at h
  subst h
  obtain ⟨h', hr'⟩ := h'
  change ℓ = ℓ'' at h'
  subst h'
  exact ⟨rfl, Related.trans related hr'⟩

theorem valueRel_restrictValue {p q : K.P} (h : K.le q p) {v w : Value C p} (r : ValueRel C v w) :
    ValueRel C (restrictValue C h v) (restrictValue C h w) := by
  obtain ⟨ℓ, T, x⟩ := v
  obtain ⟨ℓ', T', x'⟩ := w
  obtain ⟨e, related⟩ := r
  change ℓ = ℓ' at e
  subst e
  exact ⟨rfl, C.resEl_related h related⟩

theorem valueRel_restrictValue_refl {p : K.P} (v : Value C p) :
    ValueRel C (restrictValue C (K.refl p) v) v :=
  ⟨rfl, C.resEl_refl_related _⟩

theorem valueRel_restrictValue_trans {p q s : K.P} (h : K.le q p) (h' : K.le s q) (v : Value C p) :
    ValueRel C (restrictValue C h' (restrictValue C h v)) (restrictValue C (K.trans h' h) v) :=
  ⟨rfl, C.resEl_trans_related h h' _⟩

theorem tyRel_iff {p : K.P} {ℓ : Nat} {T T' : (C.S p).U ℓ} :
    TyRel C ⟨ℓ, T⟩ ⟨ℓ, T'⟩ ↔ (C.S p).CodeEq T T' :=
  ⟨fun ⟨_, r⟩ => r, fun r => ⟨rfl, r⟩⟩

theorem TyRel.level {p : K.P} {v w : TyVal C p} (h : TyRel C v w) : v.1 = w.1 := h.elim fun e _ => e

theorem tyRel_refl {p : K.P} (v : TyVal C p) : TyRel C v v := ⟨rfl, (C.S p).codeEq_refl _⟩

theorem tyRel_symm {p : K.P} {v w : TyVal C p} (h : TyRel C v w) : TyRel C w v := by
  obtain ⟨ℓ, T⟩ := v
  obtain ⟨ℓ', T'⟩ := w
  obtain ⟨h, c⟩ := h
  change ℓ = ℓ' at h
  subst h
  exact ⟨rfl, ((C.S p).codeEq_equiv _).symm c⟩

theorem tyRel_trans {p : K.P} {u v w : TyVal C p} (h : TyRel C u v) (h' : TyRel C v w) : TyRel C u w := by
  obtain ⟨ℓ, T⟩ := u
  obtain ⟨ℓ', T'⟩ := v
  obtain ⟨ℓ'', T''⟩ := w
  obtain ⟨h, c⟩ := h
  change ℓ = ℓ' at h
  subst h
  obtain ⟨h', c'⟩ := h'
  change ℓ = ℓ'' at h'
  subst h'
  exact ⟨rfl, ((C.S p).codeEq_equiv _).trans c c'⟩

/-- Related elements lie in equal codes. -/
theorem tyRel_of_valueRel {p : K.P} {ℓ ℓ' : Nat} {T : (C.S p).U ℓ} {T' : (C.S p).U ℓ'} {x : (C.S p).El T}
    {x' : (C.S p).El T'} (h : ValueRel C ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩) : TyRel C ⟨ℓ, T⟩ ⟨ℓ', T'⟩ := by
  obtain ⟨e, r⟩ := h
  change ℓ = ℓ' at e
  subst e
  exact ⟨rfl, r.codeEq⟩

/-- An element of a code is related to its cast along an equality of codes of equal level. -/
theorem valueRel_cast {p : K.P} {ℓ : Nat} {T T' : (C.S p).U ℓ} (c : (C.S p).CodeEq T T') (x : (C.S p).El T) :
    ValueRel C ⟨ℓ, T, x⟩ ⟨ℓ, T', (C.S p).cast c x⟩ :=
  valueRel_iff.mpr (Related.cast c x)

/-- Two elements of equal codes of level `0` are related. -/
theorem related_of_prop {p : K.P} {A B : (C.S p).U 0} (c : (C.S p).CodeEq A B) (x : (C.S p).El A)
    (y : (C.S p).El B) : Related (C.S p) x y :=
  ⟨c, C.prop_irrel _ _⟩

theorem semRel_refl {p : K.P} (s : SemVal C p) : SemRel C s s := by
  cases s with
  | el ℓ T x => exact valueRel_refl _
  | ty ℓ T => exact tyRel_refl _

theorem semRel_symm {p : K.P} {s t : SemVal C p} (h : SemRel C s t) : SemRel C t s := by
  cases s with
  | el ℓ T x =>
    cases t with
    | el ℓ' T' x' => exact valueRel_symm h
    | ty ℓ' T' => exact h
  | ty ℓ T =>
    cases t with
    | el ℓ' T' x' => exact h
    | ty ℓ' T' => exact tyRel_symm h

theorem semRel_trans {p : K.P} {s t u : SemVal C p} (h : SemRel C s t) (h' : SemRel C t u) : SemRel C s u := by
  cases s with
  | el ℓ T x =>
    cases t with
    | el ℓ' T' x' =>
      cases u with
      | el ℓ'' T'' x'' => exact valueRel_trans h h'
      | ty ℓ'' T'' => exact h'
    | ty ℓ' T' => exact h.elim
  | ty ℓ T =>
    cases t with
    | el ℓ' T' x' => exact h.elim
    | ty ℓ' T' =>
      cases u with
      | el ℓ'' T'' x'' => exact h'
      | ty ℓ'' T'' => exact tyRel_trans h h'

theorem semRel_res {p q : K.P} (h : K.le q p) {s t : SemVal C p} (r : SemRel C s t) :
    SemRel C (s.res C h) (t.res C h) := by
  cases s with
  | el ℓ T x =>
    cases t with
    | el ℓ' T' x' => exact valueRel_restrictValue h r
    | ty ℓ' T' => exact r
  | ty ℓ T =>
    cases t with
    | el ℓ' T' x' => exact r
    | ty ℓ' T' =>
      obtain ⟨e, c⟩ := r
      change ℓ = ℓ' at e
      subst e
      exact ⟨rfl, C.resU_congr h c⟩

theorem cl_of {p : K.P} {P : SemVal C p → Prop} {c : SemVal C p} (h : P c) : cl C P c :=
  ⟨c, h, semRel_refl c⟩

theorem cl_closed {p : K.P} {P : SemVal C p → Prop} {s t : SemVal C p} (h : cl C P s) (r : SemRel C s t) :
    cl C P t :=
  h.elim fun c hc => ⟨c, hc.1, semRel_trans hc.2 r⟩

theorem cl_mono {p : K.P} {P P' : SemVal C p → Prop} (f : ∀ c, P c → cl C P' c) {s : SemVal C p}
    (h : cl C P s) : cl C P' s :=
  h.elim fun c hc => cl_closed (f c hc.1) hc.2

theorem cl_res {p q : K.P} (h : K.le q p) {P : SemVal C p → Prop} {P' : SemVal C q → Prop}
    (f : ∀ c, P c → cl C P' (c.res C h)) {s : SemVal C p} (hs : cl C P s) : cl C P' (s.res C h) :=
  hs.elim fun c hc => cl_closed (f c hc.1) (semRel_res h hc.2)

theorem cl_functional {p : K.P} {P P' : SemVal C p → Prop} (f : ∀ c c', P c → P' c' → SemRel C c c')
    {s s' : SemVal C p} (h : cl C P s) (h' : cl C P' s') : SemRel C s s' :=
  h.elim fun c hc => h'.elim fun c' hc' =>
    semRel_trans (semRel_symm hc.2) (semRel_trans (f c c' hc.1 hc'.1) hc'.2)

/-! ## Valuations -/

theorem valuationRel_refl {p : K.P} {m : Nat} (ρ : Valuation C p m) : ValuationRel ρ ρ :=
  fun i => valueRel_refl (ρ i)

theorem valuationRel_symm {p : K.P} {m : Nat} {ρ ρ' : Valuation C p m} (h : ValuationRel ρ ρ') :
    ValuationRel ρ' ρ :=
  fun i => valueRel_symm (h i)

theorem valuationRel_trans {p : K.P} {m : Nat} {ρ ρ' ρ'' : Valuation C p m} (h : ValuationRel ρ ρ')
    (h' : ValuationRel ρ' ρ'') : ValuationRel ρ ρ'' :=
  fun i => valueRel_trans (h i) (h' i)

theorem valuationRel_extendValuation {p : K.P} {m : Nat} {ρ ρ' : Valuation C p m} (h : ValuationRel ρ ρ')
    {v v' : Value C p} (hv : ValueRel C v v') : ValuationRel (extendValuation ρ v) (extendValuation ρ' v') :=
  fcases hv h

theorem valuationRel_restrictValuation {p q : K.P} (hq : K.le q p) {m : Nat} {ρ ρ' : Valuation C p m}
    (h : ValuationRel ρ ρ') : ValuationRel (restrictValuation hq ρ) (restrictValuation hq ρ') :=
  fun i => valueRel_restrictValue hq (h i)

theorem valuationRel_restrictValuation_refl {p : K.P} {m : Nat} (ρ : Valuation C p m) :
    ValuationRel (restrictValuation (K.refl p) ρ) ρ :=
  fun i => valueRel_restrictValue_refl (ρ i)

theorem valuationRel_restrictValuation_trans {p q s : K.P} (h : K.le q p) (h' : K.le s q) {m : Nat}
    (ρ : Valuation C p m) :
    ValuationRel (restrictValuation h' (restrictValuation h ρ)) (restrictValuation (K.trans h' h) ρ) :=
  fun i => valueRel_restrictValue_trans h h' (ρ i)

/-- The valuation of a binder at a stage `s ≤ q ≤ p`: the restriction in two steps extended by `y` is related to
the restriction in one step extended by the cast of `y`. -/
theorem valuationRel_binder {m : Nat} {p q s : K.P} (hq : K.le q p) (h' : K.le s q) {ρ : Valuation C p m}
    {ρ₁ : Valuation C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) {ℓ : Nat} (A : (C.S p).U ℓ)
    (y : (C.S s).El (C.resU h' (C.resU hq A))) :
    ValuationRel (extendValuation (restrictValuation (K.trans h' hq) ρ)
        ⟨ℓ, C.resU (K.trans h' hq) A, (C.S s).cast (C.resU_trans hq h' A) y⟩)
      (extendValuation (restrictValuation h' ρ₁) ⟨ℓ, C.resU h' (C.resU hq A), y⟩) :=
  valuationRel_extendValuation
    (valuationRel_trans (valuationRel_symm (valuationRel_restrictValuation_trans hq h' ρ))
      (valuationRel_restrictValuation h' hρ))
    (valueRel_iff.mpr (Related.symm (Related.cast _ _)))

end Values

/-! ## Universes -/

section Univ

variable {M : FullModelCore.{v, w} Goal K n}

/-- Equal codes have related elements of the universe. -/
theorem valueRel_univIn {p : K.P} {l : Nat} (h h' : l < n) {P P' : (M.C.S p).U l}
    (c : (M.C.S p).CodeEq P P') :
    ValueRel M.C ⟨l + 1, M.univ.univ p l h, M.univ.univIn h P⟩ ⟨l + 1, M.univ.univ p l h', M.univ.univIn h' P'⟩ :=
  valueRel_iff.mpr (Related.of_eqv ((M.univ.univ_eqv h _ _).mpr
    (((M.C.S p).codeEq_equiv l).trans (M.univ.univOut_in h P)
      (((M.C.S p).codeEq_equiv l).trans c (((M.C.S p).codeEq_equiv l).symm (M.univ.univOut_in h P'))))))

/-- Related elements of a universe stand for equal codes. -/
theorem codeEq_univOut {p : K.P} {l : Nat} (h : l < n) {a a' : (M.C.S p).El (M.univ.univ p l h)}
    (r : Related (M.C.S p) a a') : (M.C.S p).CodeEq (M.univ.univOut h a) (M.univ.univOut h a') :=
  (M.univ.univ_eqv h _ _).mp r.eqv

/-- The restriction of the element of the universe for a code is the element for the restricted code. -/
theorem valueRel_res_univIn {p q : K.P} (hq : K.le q p) {l : Nat} (h : l < n) (X : (M.C.S p).U l) :
    ValueRel M.C ⟨l + 1, M.C.resU hq (M.univ.univ p l h), M.C.resEl hq (M.univ.univIn h X)⟩
      ⟨l + 1, M.univ.univ q l h, M.univ.univIn h (M.C.resU hq X)⟩ :=
  valueRel_iff.mpr (M.univ.univIn_along hq h ((M.C.S q).codeEq_refl _))

end Univ

/-! ## Lifting to elements and codes -/

section Lift

variable {M : FullModelCore.{v, w} Goal K n}

theorem elW_closed {p : K.P} {P : SemVal M.C p → Prop} {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'}
    {x : (M.C.S p).El T} {x' : (M.C.S p).El T'} (h : elW M P ℓ T x)
    (r : ValueRel M.C ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩) : elW M P ℓ' T' x' := by
  cases h with
  | inl h => exact Or.inl (cl_closed h r)
  | inr h =>
    obtain ⟨l₀, T₀, hl, hc, hv⟩ := h
    exact Or.inr ⟨l₀, T₀, hl, hc, valueRel_trans hv r⟩

theorem tyW_closed {p : K.P} {P : SemVal M.C p → Prop} {ℓ : Nat} {T T' : (M.C.S p).U ℓ}
    (h : tyW M P ℓ T) (c : (M.C.S p).CodeEq T T') : tyW M P ℓ T' := by
  cases h with
  | inl h => exact Or.inl (cl_closed h (tyRel_iff.mpr c))
  | inr h =>
    obtain ⟨hl, a, ha, ca⟩ := h
    exact Or.inr ⟨hl, a, ha, ((M.C.S p).codeEq_equiv _).trans ca c⟩

theorem elW_mono {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c, P c → cl M.C P' c) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} (h : elW M P ℓ T x) : elW M P' ℓ T x := by
  cases h with
  | inl h => exact Or.inl (cl_mono f h)
  | inr h =>
    obtain ⟨l₀, T₀, hl, hc, hv⟩ := h
    exact Or.inr ⟨l₀, T₀, hl, cl_mono f hc, hv⟩

theorem tyW_mono {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c, P c → cl M.C P' c) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : tyW M P ℓ T) : tyW M P' ℓ T := by
  cases h with
  | inl h => exact Or.inl (cl_mono f h)
  | inr h =>
    obtain ⟨hl, a, ha, ca⟩ := h
    exact Or.inr ⟨hl, a, cl_mono f ha, ca⟩

theorem elW_res {p q : K.P} (hq : K.le q p) {P : SemVal M.C p → Prop} {P' : SemVal M.C q → Prop}
    (f : ∀ c, P c → cl M.C P' (c.res M.C hq)) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    (h : elW M P ℓ T x) : elW M P' ℓ (M.C.resU hq T) (M.C.resEl hq x) := by
  cases h with
  | inl h => exact Or.inl (cl_res hq f h)
  | inr h =>
    obtain ⟨l₀, T₀, hl, hc, hv⟩ := h
    exact Or.inr ⟨l₀, M.C.resU hq T₀, hl, cl_res hq f hc,
      valueRel_trans (valueRel_symm (valueRel_res_univIn hq hl T₀)) (valueRel_restrictValue hq hv)⟩

theorem tyW_res {p q : K.P} (hq : K.le q p) {P : SemVal M.C p → Prop} {P' : SemVal M.C q → Prop}
    (f : ∀ c, P c → cl M.C P' (c.res M.C hq)) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (h : tyW M P ℓ T) : tyW M P' ℓ (M.C.resU hq T) := by
  cases h with
  | inl h => exact Or.inl (cl_res hq f h)
  | inr h =>
    obtain ⟨hl, a, ha, ca⟩ := h
    have cU := M.univ.univ_along hq hl
    refine Or.inr ⟨hl, (M.C.S q).cast cU (M.C.resEl hq a),
      cl_closed (cl_res hq f ha) (valueRel_cast cU _), ?_⟩
    exact ((M.C.S q).codeEq_equiv _).trans
      (((M.C.S q).codeEq_equiv _).symm (M.univ.univOut_along hq hl a _ (Related.cast cU _)))
      (M.C.resU_congr hq ca)

theorem elW_functional {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c c', P c → P' c' → SemRel M.C c c')
    {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {x : (M.C.S p).El T} {x' : (M.C.S p).El T'}
    (h : elW M P ℓ T x) (h' : elW M P' ℓ' T' x') : ValueRel M.C ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩ := by
  cases h with
  | inl h =>
    cases h' with
    | inl h' => exact cl_functional f h h'
    | inr h' =>
      obtain ⟨l₀, T₀, hl, hc, hv⟩ := h'
      exact (cl_functional f h hc).elim
  | inr h =>
    obtain ⟨l₀, T₀, hl, hc, hv⟩ := h
    cases h' with
    | inl h' => exact (cl_functional f hc h').elim
    | inr h' =>
      obtain ⟨l₀', T₀', hl', hc', hv'⟩ := h'
      obtain ⟨e, c⟩ := (cl_functional f hc hc' : TyRel M.C ⟨l₀, T₀⟩ ⟨l₀', T₀'⟩)
      change l₀ = l₀' at e
      subst e
      exact valueRel_trans (valueRel_symm hv) (valueRel_trans (valueRel_univIn hl hl' c) hv')

theorem tyW_functional {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c c', P c → P' c' → SemRel M.C c c')
    {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'}
    (h : tyW M P ℓ T) (h' : tyW M P' ℓ' T') : TyRel M.C ⟨ℓ, T⟩ ⟨ℓ', T'⟩ := by
  cases h with
  | inl h =>
    cases h' with
    | inl h' => exact cl_functional f h h'
    | inr h' =>
      obtain ⟨hl, a, ha, ca⟩ := h'
      exact (cl_functional f h ha).elim
  | inr h =>
    obtain ⟨hl, a, ha, ca⟩ := h
    cases h' with
    | inl h' => exact (cl_functional f ha h').elim
    | inr h' =>
      obtain ⟨hl', a', ha', ca'⟩ := h'
      obtain ⟨e, r⟩ := (cl_functional f ha ha' :
        ValueRel M.C ⟨ℓ + 1, M.univ.univ p ℓ hl, a⟩ ⟨ℓ' + 1, M.univ.univ p ℓ' hl', a'⟩)
      have e' : ℓ = ℓ' := Nat.succ.inj e
      subst e'
      exact tyRel_iff.mpr (((M.C.S p).codeEq_equiv _).trans (((M.C.S p).codeEq_equiv _).symm ca)
        (((M.C.S p).codeEq_equiv _).trans (codeEq_univOut hl r) ca'))

/-- **An element and a code of one term**: the element lies in the universe of the level of the code and stands for
that code. -/
theorem elW_tyW_functional {p : K.P} {P P' : SemVal M.C p → Prop}
    (f : ∀ c c', P c → P' c' → SemRel M.C c c') {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    {T' : (M.C.S p).U ℓ'} (h : elW M P ℓ T x) (h' : tyW M P' ℓ' T') :
    ∃ (hl : ℓ' < n) (a : (M.C.S p).El (M.univ.univ p ℓ' hl)),
      ValueRel M.C ⟨ℓ, T, x⟩ ⟨ℓ' + 1, M.univ.univ p ℓ' hl, a⟩ ∧ (M.C.S p).CodeEq (M.univ.univOut hl a) T' := by
  cases h with
  | inl h =>
    cases h' with
    | inl h' => exact (cl_functional f h h').elim
    | inr h' =>
      obtain ⟨hl, a, ha, ca⟩ := h'
      exact ⟨hl, a, cl_functional f h ha, ca⟩
  | inr h =>
    obtain ⟨l₀, T₀, hl, hc, hv⟩ := h
    cases h' with
    | inl h' =>
      obtain ⟨e, c⟩ := (cl_functional f hc h' : TyRel M.C ⟨l₀, T₀⟩ ⟨ℓ', T'⟩)
      change l₀ = ℓ' at e
      subst e
      exact ⟨hl, M.univ.univIn hl T₀, valueRel_symm hv,
        ((M.C.S p).codeEq_equiv _).trans (M.univ.univOut_in hl T₀) c⟩
    | inr h' =>
      obtain ⟨hl', a, ha, ca⟩ := h'
      exact (cl_functional f hc ha).elim

/-- An element of a universe denotes the code it stands for. -/
theorem tyW_of_elW {p : K.P} {P : SemVal M.C p → Prop} {ℓ : Nat} (hl : ℓ < n)
    {a : (M.C.S p).El (M.univ.univ p ℓ hl)} (h : elW M P (ℓ + 1) (M.univ.univ p ℓ hl) a) :
    tyW M P ℓ (M.univ.univOut hl a) := by
  cases h with
  | inl h => exact Or.inr ⟨hl, a, h, (M.C.S p).codeEq_refl _⟩
  | inr h =>
    obtain ⟨l₀, T₀, hl₀, hc, hv⟩ := h
    obtain ⟨e, r⟩ := hv
    have e' : l₀ = ℓ := Nat.succ.inj e
    subst e'
    refine Or.inl (cl_closed hc (tyRel_iff.mpr ?_))
    exact ((M.C.S p).codeEq_equiv _).trans (((M.C.S p).codeEq_equiv _).symm (M.univ.univOut_in hl₀ T₀))
      (codeEq_univOut hl₀ r)

/-- A code of a level below `n` denotes its element of the universe. -/
theorem elW_of_tyW {p : K.P} {P : SemVal M.C p → Prop} {ℓ : Nat} (hl : ℓ < n) {T : (M.C.S p).U ℓ}
    (h : tyW M P ℓ T) : elW M P (ℓ + 1) (M.univ.univ p ℓ hl) (M.univ.univIn hl T) := by
  cases h with
  | inl h => exact Or.inr ⟨ℓ, T, hl, h, valueRel_refl _⟩
  | inr h =>
    obtain ⟨hl', a, ha, ca⟩ := h
    refine Or.inl (cl_closed ha (valueRel_iff.mpr (Related.of_eqv ((M.univ.univ_eqv hl _ _).mpr ?_))))
    exact ((M.C.S p).codeEq_equiv _).trans ca (((M.C.S p).codeEq_equiv _).symm (M.univ.univOut_in hl T))

/-- The level of the universe of a canonical element that stands for a code. -/
theorem tyW_level_lt {p : K.P} {P : SemVal M.C p → Prop} {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (hP : ∀ ℓ' T', ¬ P (.ty ℓ' T')) (h : tyW M P ℓ T) : ℓ < n := by
  cases h with
  | inl h =>
    obtain ⟨c, hc, r⟩ := h
    cases c with
    | el ℓ' T' x' => exact r.elim
    | ty ℓ' T' => exact (hP _ _ hc).elim
  | inr h => exact h.elim fun hl _ => hl

end Lift

end Full

end SheafModel
