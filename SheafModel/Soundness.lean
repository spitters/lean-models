/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.AnnotationCoherence
import SheafModel.Fragment

/-!
# Soundness

A derivation of `Γ ⊢ e₁ ≡ e₂ : t` in the fragment is interpreted at every stage and every valid valuation of `Γ` by values of
`e₁` and `e₂` that are related in the code of `t`.

* `Interpretation`: these data for one judgement; the namespace has one construction for every rule.
* `Valid M Γ p ρ`: the values of `ρ` are elements of the codes of the types of `Γ`.
* `interp`: the interpretation of a derivation, by recursion.
* `soundness`: the two sides of a derivable equation have related values.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}}

section Interpretation

variable {N : Nat} {M : FragmentModel.{v, w} Goal K N}

/-! ## Type denotations -/

theorem denotesType_of_valueRel {m : Nat} {t : Tm m} {p : K.P} {ρ : Valuation M p m} {v w : Value M p}
    (h : DenotesType M t p ρ v.1 v.2.1) (r : ValueRel M v w) : DenotesType M t p ρ w.1 w.2.1 := by
  obtain ⟨ℓ, T, x⟩ := v
  obtain ⟨ℓ', T', x'⟩ := w
  obtain ⟨hl, related⟩ := r
  change ℓ = ℓ' at hl
  subst hl
  exact denotesType_resp_code h (Related.codeEq related)

/-- The code denoted by a type is unique up to code equality, at related valuations and any
levels. -/
theorem denotesType_functional' {m : Nat} {t : Tm m} {p : K.P} {ρ ρ' : Valuation M p m} (hρ : ValuationRel ρ ρ')
    {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} (h : DenotesType M t p ρ ℓ T)
    (h' : DenotesType M t p ρ' ℓ' T') : ∃ e : ℓ = ℓ', (M.C.S p).CodeEq (e ▸ T) T' := by
  obtain ⟨h₀, a, k, c⟩ := h
  obtain ⟨h₀', a', k', c'⟩ := h'
  have r := denotes_functional t hρ k k'
  have e' : ℓ = ℓ' := Nat.succ.inj (r.elim fun h _ => h)
  subst e'
  exact ⟨rfl, codeEq_of_univ r c c'⟩

theorem denotesType_sort {m : Nat} {l : Nat} {p : K.P} {ρ : Valuation M p m} {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (h : DenotesType M (.sort l) p ρ ℓ T) :
    ∃ (e : ℓ = l + 1) (hl : l < N), (M.C.S p).CodeEq (e ▸ T) (M.univ p l hl) := by
  obtain ⟨hℓ, a, ⟨h₀, h₁, r⟩, c⟩ := h
  have e' : ℓ = l + 1 := (Nat.succ.inj (r.elim fun h _ => h)).symm
  subst e'
  have E := (M.C.S p).codeEq_equiv (l + 1)
  refine ⟨rfl, h₀, E.trans (E.symm c) (E.symm (E.trans (E.symm (M.univOut_in h₁ _))
    ((M.univ_eqv h₁ _ _).mp (Related.eqv (valueRel_iff.mp r)))))⟩

theorem denotesType_sort_intro {m : Nat} (l : Nat) (p : K.P) (ρ : Valuation M p m) (h₀ : l < N)
    (h₁ : l + 1 < N) : DenotesType M (.sort l) p ρ (l + 1) (M.univ p l h₀) :=
  ⟨h₁, _, ⟨h₀, h₁, valueRel_refl _⟩, M.univOut_in h₁ _⟩

theorem denotesType_sort_val {m : Nat} {l : Nat} {p : K.P} {ρ : Valuation M p m} {v : Value M p}
    (h : DenotesType M (.sort l) p ρ v.1 v.2.1) :
    ∃ (e : v.1 = l + 1) (hl : l < N), (M.C.S p).CodeEq (e ▸ v.2).1 (M.univ p l hl) := by
  obtain ⟨ℓ, T, x⟩ := v
  obtain ⟨e, hl, c⟩ := denotesType_sort h
  change ℓ = l + 1 at e
  subst e
  exact ⟨rfl, hl, c⟩

theorem codeEq_of_valueRel {p : K.P} {v w : Value M p} (r : ValueRel M v w) {ℓ : Nat} (ev : v.1 = ℓ)
    (ew : w.1 = ℓ) {X : (M.C.S p).U ℓ} (c : (M.C.S p).CodeEq (ev ▸ v.2).1 X) :
    (M.C.S p).CodeEq (ew ▸ w.2).1 X := by
  obtain ⟨ℓ₁, T₁, x₁⟩ := v
  obtain ⟨ℓ₂, T₂, x₂⟩ := w
  change ℓ₁ = ℓ at ev
  change ℓ₂ = ℓ at ew
  subst ev
  subst ew
  obtain ⟨_, k⟩ := r
  exact (M.C.S p).codeEq_equiv _ |>.trans ((M.C.S p).codeEq_equiv _ |>.symm (Related.codeEq k)) c

/-- A value as an element of a code, along a level equation and a code equality. -/
def coerce {p : K.P} (v : Value M p) {ℓ : Nat} (T : (M.C.S p).U ℓ) (h : v.1 = ℓ)
    (c : (M.C.S p).CodeEq (h ▸ v.2).1 T) : (M.C.S p).El T :=
  (M.C.S p).cast c (h ▸ v.2).2

theorem valueRel_coerce {p : K.P} (v : Value M p) {ℓ : Nat} (T : (M.C.S p).U ℓ) (h : v.1 = ℓ)
    (c : (M.C.S p).CodeEq (h ▸ v.2).1 T) : ValueRel M v ⟨ℓ, T, coerce v T h c⟩ := by
  obtain ⟨ℓ', T', x'⟩ := v
  change ℓ' = ℓ at h
  subst h
  exact ⟨rfl, Related.cast c _⟩

/-- The code of level `l` named by a value that denotes a type of `Sort l`. -/
def codeOf {p : K.P} (v : Value M p) {l : Nat} (hl : l < N) (h : v.1 = l + 1)
    (c : (M.C.S p).CodeEq (h ▸ v.2).1 (M.univ p l hl)) : (M.C.S p).U l :=
  M.univOut hl (coerce v _ h c)

theorem denotesType_functional_val {m : Nat} {t : Tm m} {p : K.P} {ρ ρ' : Valuation M p m} (hρ : ValuationRel ρ ρ')
    {v : Value M p} {ℓ : Nat} {T : (M.C.S p).U ℓ} (h : DenotesType M t p ρ v.1 v.2.1)
    (h' : DenotesType M t p ρ' ℓ T) : ∃ e : v.1 = ℓ, (M.C.S p).CodeEq (e ▸ v.2).1 T := by
  obtain ⟨ℓ₀, T₀, x₀⟩ := v
  obtain ⟨e, c⟩ := denotesType_functional' hρ h h'
  change ℓ₀ = ℓ at e
  subst e
  exact ⟨rfl, c⟩

theorem denotesType_of_codeEq_val {m : Nat} {t : Tm m} {p : K.P} {ρ : Valuation M p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : DenotesType M t p ρ ℓ T) {v : Value M p} (e : v.1 = ℓ)
    (c : (M.C.S p).CodeEq (e ▸ v.2).1 T) : DenotesType M t p ρ v.1 v.2.1 := by
  obtain ⟨ℓ₀, T₀, x₀⟩ := v
  change ℓ₀ = ℓ at e
  subst e
  exact denotesType_resp_code h ((M.C.S p).codeEq_equiv _ |>.symm c)

/-! ## Valid valuations and the interpretation of derivations -/

variable (M)

/-- A valuation of a context at a stage: each value lies in the code its type denotes. -/
def Valid {m : Nat} (Γ : Ctx m) (p : K.P) (ρ : Valuation M p m) : Prop :=
  ∀ i, DenotesType M (Γ.get i) p ρ (ρ i).1 (ρ i).2.1

/-- **The interpretation of a derivation** of `Γ ⊢ e₁ ≡ e₂ : t`: at every stage and every valid
valuation, values of `e₁` and `e₂`, related, in the code that `t` denotes. -/
structure Interpretation {m : Nat} (Γ : Ctx m) (e₁ e₂ t : Tm m) : Type (max v w) where
  val₁ : (p : K.P) → (ρ : Valuation M p m) → Valid M Γ p ρ → Value M p
  val₂ : (p : K.P) → (ρ : Valuation M p m) → Valid M Γ p ρ → Value M p
  den₁ : ∀ p ρ h, Denotes M e₁ p ρ (val₁ p ρ h).1 (val₁ p ρ h).2.1 (val₁ p ρ h).2.2
  den₂ : ∀ p ρ h, Denotes M e₂ p ρ (val₂ p ρ h).1 (val₂ p ρ h).2.1 (val₂ p ρ h).2.2
  rel : ∀ p ρ h, ValueRel M (val₁ p ρ h) (val₂ p ρ h)
  ty : ∀ p ρ h, DenotesType M t p ρ (val₁ p ρ h).1 (val₁ p ρ h).2.1

variable {M}

theorem valid_ext {m : Nat} {Γ : Ctx m} {A : Tm m} {p : K.P} {ρ : Valuation M p m}
    (hρ : Valid M Γ p ρ) {v : Value M p} (hv : DenotesType M A p ρ v.1 v.2.1) :
    Valid M (Γ.snoc A) p (extendValuation ρ v) :=
  fcases ((denotesType_wk A ρ v).mpr hv) (fun j => (denotesType_wk (Γ.get j) ρ v).mpr (hρ j))

/-- **Valid valuations restrict to valid valuations.** -/
theorem valid_res {m : Nat} {Γ : Ctx m} {p q : K.P} (hq : K.le q p) {ρ : Valuation M p m}
    (hρ : Valid M Γ p ρ) : Valid M Γ q (restrictValuation hq ρ) :=
  fun i => denotesType_res hq (hρ i)

namespace Interpretation

variable {m : Nat} {Γ : Ctx m}

theorem lvl₁ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) : (s.val₁ p ρ h).1 = l + 1 :=
  (denotesType_sort_val (s.ty p ρ h)).elim fun e _ => e

theorem lt {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) : l < N :=
  (denotesType_sort_val (s.ty p ρ h)).elim fun _ ⟨hl, _⟩ => hl

theorem codeEq₁ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) (hl : l < N) :
    (M.C.S p).CodeEq (s.lvl₁ p ρ h ▸ (s.val₁ p ρ h).2).1 (M.univ p l hl) :=
  (denotesType_sort_val (s.ty p ρ h)).elim fun _ ⟨_, c⟩ => c

theorem lvl₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) : (s.val₂ p ρ h).1 = l + 1 :=
  (s.rel p ρ h).elim fun e _ => e.symm.trans (s.lvl₁ p ρ h)

theorem codeEq₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) (hl : l < N) :
    (M.C.S p).CodeEq (s.lvl₂ p ρ h ▸ (s.val₂ p ρ h).2).1 (M.univ p l hl) :=
  codeEq_of_valueRel (s.rel p ρ h) (s.lvl₁ p ρ h) (s.lvl₂ p ρ h) (s.codeEq₁ p ρ h hl)

/-- The code named by the first side of a derivation of a type. -/
def code₁ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  codeOf (s.val₁ p ρ h) (s.lt p ρ h) (s.lvl₁ p ρ h) (s.codeEq₁ p ρ h (s.lt p ρ h))

/-- The code named by the second side of a derivation of a type. -/
def code₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  codeOf (s.val₂ p ρ h) (s.lt p ρ h) (s.lvl₂ p ρ h) (s.codeEq₂ p ρ h (s.lt p ρ h))

theorem denotesType_code₁ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) : DenotesType M A₁ p ρ l (s.code₁ p ρ h) :=
  ⟨s.lt p ρ h, _, denotes_resp_val A₁ ρ (s.den₁ p ρ h) (valueRel_coerce _ _ _ _),
    (M.C.S p).codeEq_refl _⟩

theorem denotesType_code₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) : DenotesType M A₂ p ρ l (s.code₂ p ρ h) :=
  ⟨s.lt p ρ h, _, denotes_resp_val A₂ ρ (s.den₂ p ρ h) (valueRel_coerce _ _ _ _),
    (M.C.S p).codeEq_refl _⟩

theorem code₁_eq₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) : (M.C.S p).CodeEq (s.code₁ p ρ h) (s.code₂ p ρ h) :=
  codeEq_of_univ (valueRel_trans (valueRel_symm (valueRel_coerce _ _ _ _))
    (valueRel_trans (s.rel p ρ h) (valueRel_coerce _ _ _ _))) ((M.C.S p).codeEq_refl _)
    ((M.C.S p).codeEq_refl _)

theorem denotesType_code₁₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interpretation M Γ A₁ A₂ (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) : DenotesType M A₂ p ρ l (s.code₁ p ρ h) :=
  denotesType_resp_code (s.denotesType_code₂ p ρ h) ((M.C.S p).codeEq_equiv l |>.symm (s.code₁_eq₂ p ρ h))

/-- The first side of a derivation as an element of a code that its type denotes. -/
def el₁ {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesType M t p ρ ℓ T) : (M.C.S p).El T :=
  coerce (s.val₁ p ρ h) T
    ((denotesType_functional_val (valuationRel_refl ρ) (s.ty p ρ h) hT).elim fun e _ => e)
    ((denotesType_functional_val (valuationRel_refl ρ) (s.ty p ρ h) hT).elim fun _ c => c)

/-- The second side of a derivation as an element of a code that its type denotes. -/
def el₂ {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesType M t p ρ ℓ T) : (M.C.S p).El T :=
  coerce (s.val₂ p ρ h) T ((denotesType_functional_val (valuationRel_refl ρ)
      (denotesType_of_valueRel (s.ty p ρ h) (s.rel p ρ h)) hT).elim fun e _ => e)
    ((denotesType_functional_val (valuationRel_refl ρ) (denotesType_of_valueRel (s.ty p ρ h) (s.rel p ρ h)) hT).elim
      fun _ c => c)

theorem valueRel_el₁ {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesType M t p ρ ℓ T) :
    ValueRel M (s.val₁ p ρ h) ⟨ℓ, T, s.el₁ p ρ h T hT⟩ :=
  valueRel_coerce _ _ _ _

theorem valueRel_el₂ {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesType M t p ρ ℓ T) :
    ValueRel M (s.val₂ p ρ h) ⟨ℓ, T, s.el₂ p ρ h T hT⟩ :=
  valueRel_coerce _ _ _ _

theorem den_el₁ {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesType M t p ρ ℓ T) :
    Denotes M e₁ p ρ ℓ T (s.el₁ p ρ h T hT) :=
  denotes_resp_val e₁ ρ (s.den₁ p ρ h) (s.valueRel_el₁ p ρ h T hT)

theorem den_el₂ {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesType M t p ρ ℓ T) :
    Denotes M e₂ p ρ ℓ T (s.el₂ p ρ h T hT) :=
  denotes_resp_val e₂ ρ (s.den₂ p ρ h) (s.valueRel_el₂ p ρ h T hT)

theorem el₁_related_el₂ {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesType M t p ρ ℓ T) :
    Related (M.C.S p) (s.el₁ p ρ h T hT) (s.el₂ p ρ h T hT) :=
  valueRel_iff.mp (valueRel_trans (valueRel_symm (s.valueRel_el₁ p ρ h T hT))
    (valueRel_trans (s.rel p ρ h) (s.valueRel_el₂ p ρ h T hT)))

/-- The valuation under a binder at a later stage. -/
abbrev extendAt {l₁ : Nat} {p : K.P} (ρ : Valuation M p m) (A₀ : (M.C.S p).U l₁) {q : K.P}
    (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)) : Valuation M q (m + 1) :=
  extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩

theorem valid_extendAt {A : Tm m} {l₁ : Nat} {p : K.P} {ρ : Valuation M p m} (h : Valid M Γ p ρ)
    {A₀ : (M.C.S p).U l₁} (hA : DenotesType M A p ρ l₁ A₀) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) : Valid M (Γ.snoc A) q (extendAt ρ A₀ hq y) :=
  valid_ext (valid_res hq h) (denotesType_res hq hA)

/-- **The Kripke family of codes** named by the first side of a derivation of a proposition in an
extended context. -/
def fam₁ {A : Tm m} {B₁ B₂ : Tm (m + 1)} {l₁ l₂ : Nat} (s : Interpretation M (Γ.snoc A) B₁ B₂ (.sort l₂))
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁)
    (hA : DenotesType M A p ρ l₁ A₀) : KripkeFamily M.C A₀ l₂ where
  fam hq y := s.code₁ _ (extendAt ρ A₀ hq y) (valid_extendAt h hA hq y)
  resp := fun {_} hq {y y'} r => denotesType_functional
    (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr (Related.of_eqv r)))
    (s.denotesType_code₁ _ _ (valid_extendAt h hA hq y)) (s.denotesType_code₁ _ _ (valid_extendAt h hA hq y'))
  nat hq h' y := by
    have k := denotesType_res h' (s.denotesType_code₁ _ _ (valid_extendAt h hA hq y))
    refine denotesType_functional ?_ k (s.denotesType_code₁ _ _ (valid_extendAt h hA (K.trans h' hq) _))
    refine fcases ?_ (fun i => valueRel_restrictValue_trans hq h' (ρ i))
    exact valueRel_iff.mpr (Related.cast _ _)

theorem denotesType_fam₁ {A : Tm m} {B₁ B₂ : Tm (m + 1)} {l₁ l₂ : Nat}
    (s : Interpretation M (Γ.snoc A) B₁ B₂ (.sort l₂)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (A₀ : (M.C.S p).U l₁) (hA : DenotesType M A p ρ l₁ A₀) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) :
    DenotesType M B₁ q (extendAt ρ A₀ hq y) l₂ ((s.fam₁ p ρ h A₀ hA).fam hq y) :=
  s.denotesType_code₁ _ _ _

theorem denotesType_fam₁₂ {A : Tm m} {B₁ B₂ : Tm (m + 1)} {l₁ l₂ : Nat}
    (s : Interpretation M (Γ.snoc A) B₁ B₂ (.sort l₂)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (A₀ : (M.C.S p).U l₁) (hA : DenotesType M A p ρ l₁ A₀) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) :
    DenotesType M B₂ q (extendAt ρ A₀ hq y) l₂ ((s.fam₁ p ρ h A₀ hA).fam hq y) :=
  s.denotesType_code₁₂ _ _ _

end Interpretation

/-! ## The rules -/

theorem zero_lt_of_two {N : Nat} (h : 2 < N) : 0 < N := Nat.lt_trans (Nat.zero_lt_succ 1) h

theorem one_lt_of_two {N : Nat} (h : 2 < N) : 1 < N := Nat.lt_trans (Nat.lt_succ_self 1) h

theorem imax_le_of_add2 {N l₁ l₂ : Nat} (h₁ : l₁ + 2 < N) (h₂ : l₂ + 2 < N) :
    TypeTheory.imax l₁ l₂ + 2 < N + 1 := by
  cases l₂ with
  | zero => exact Nat.lt_succ_of_lt h₂
  | succ k =>
    show Nat.max l₁ (k + 1) + 2 < N + 1
    by_cases hc : l₁ ≤ k + 1
    · have e : Nat.max l₁ (k + 1) = k + 1 := ite_eq_left hc
      rw [e]; exact Nat.lt_succ_of_lt h₂
    · have e : Nat.max l₁ (k + 1) = l₁ := ite_eq_right hc
      rw [e]; exact Nat.lt_succ_of_lt h₁

theorem imax_lt_of_add2 {N l₁ l₂ : Nat} (h₁ : l₁ + 2 < N) (h₂ : l₂ + 2 < N) :
    TypeTheory.imax l₁ l₂ < N :=
  Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ (imax_le_of_add2 h₁ h₂))

theorem imax_succ_lt_of_add2 {N l₁ l₂ : Nat} (h₁ : l₁ + 2 < N) (h₂ : l₂ + 2 < N) :
    TypeTheory.imax l₁ l₂ + 1 < N :=
  Nat.lt_of_succ_lt_succ (imax_le_of_add2 h₁ h₂)

theorem le_of_add2 {N l : Nat} (h : l + 2 < N) : l ≤ N :=
  Nat.le_of_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))

theorem denotesType_pi_intro {m : Nat} {l₁ l₂ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M p m} (hb₁ : l₁ ≤ N) (hb₂ : l₂ ≤ N) (hi : TypeTheory.imax l₁ l₂ < N)
    {A₀ : (M.C.S p).U l₁} {B₀ : KripkeFamily M.C A₀ l₂} (hA : DenotesType M A p ρ l₁ A₀)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesType M B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) l₂ (B₀.fam hq y)) :
    DenotesType M (.pi l₁ l₂ A B) p ρ (TypeTheory.imax l₁ l₂) (piFamily M l₂ hb₁ hb₂ A₀ B₀) :=
  ⟨hi, _, ⟨hb₁, hb₂, A₀, B₀, hA, hB, hi, valueRel_refl _⟩, M.univOut_in hi _⟩

/-- A `Π`-type denotes a `Π`-code. -/
theorem denotesType_pi_inv {m : Nat} {l₁ l₂ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M p m} {T : (M.C.S p).U (TypeTheory.imax l₁ l₂)}
    (h : DenotesType M (.pi l₁ l₂ A B) p ρ (TypeTheory.imax l₁ l₂) T) :
    ∃ (hb₁ : l₁ ≤ N) (hb₂ : l₂ ≤ N) (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂),
      DenotesType M A p ρ l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        DenotesType M B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) l₂ (B₀.fam hq y)) ∧
      (M.C.S p).CodeEq (piFamily M l₂ hb₁ hb₂ A₀ B₀) T := by
  obtain ⟨_, a, ⟨hb₁, hb₂, A₀, B₀, hA, hB, h0, hv⟩, c⟩ := h
  exact ⟨hb₁, hb₂, A₀, B₀, hA, hB, codeEq_of_univ hv (M.univOut_in h0 _) c⟩

/-- A `Π`-type into `Prop` denotes a `Π`-code. -/
theorem denotesType_pi0_inv {m : Nat} {l₁ : Nat} {A : Tm m} {B : Tm (m + 1)} {p : K.P}
    {ρ : Valuation M p m} {T : (M.C.S p).U 0} (h : DenotesType M (.pi l₁ 0 A B) p ρ 0 T) :
    ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ 0), DenotesType M A p ρ l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        DenotesType M B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) 0 (B₀.fam hq y)) ∧
      (M.C.S p).CodeEq (M.pi A₀ B₀) T := by
  obtain ⟨_, _, A₀, B₀, hA, hB, c⟩ := denotesType_pi_inv (l₂ := 0) h
  exact ⟨A₀, B₀, hA, hB, c⟩

namespace Interpretation

variable {m : Nat} {Γ : Ctx m}

def var (i : Fin m) : Interpretation M Γ (.var i) (.var i) (Γ.get i) where
  val₁ _ ρ _ := ρ i
  val₂ _ ρ _ := ρ i
  den₁ _ ρ _ := valueRel_refl (ρ i)
  den₂ _ ρ _ := valueRel_refl (ρ i)
  rel _ ρ _ := valueRel_refl (ρ i)
  ty _ _ h := h i

def symm {e₁ e₂ t : Tm m} (s : Interpretation M Γ e₁ e₂ t) : Interpretation M Γ e₂ e₁ t where
  val₁ := s.val₂
  val₂ := s.val₁
  den₁ := s.den₂
  den₂ := s.den₁
  rel p ρ h := valueRel_symm (s.rel p ρ h)
  ty p ρ h := denotesType_of_valueRel (s.ty p ρ h) (s.rel p ρ h)

def trans {e₁ e₂ e₃ t : Tm m} (s₁ : Interpretation M Γ e₁ e₂ t) (s₂ : Interpretation M Γ e₂ e₃ t) :
    Interpretation M Γ e₁ e₃ t where
  val₁ := s₁.val₁
  val₂ := s₂.val₂
  den₁ := s₁.den₁
  den₂ := s₂.den₂
  rel p ρ h := valueRel_trans (s₁.rel p ρ h) (valueRel_trans
    (denotes_functional e₂ (valuationRel_refl ρ) (s₁.den₂ p ρ h) (s₂.den₁ p ρ h)) (s₂.rel p ρ h))
  ty := s₁.ty

def sortDF (l : Nat) (hb : l + 2 < N) : Interpretation M Γ (.sort l) (.sort l) (.sort (l + 1)) where
  val₁ p _ _ := ⟨l + 2, M.univ p (l + 1) (succ_lt_of_add2 hb),
    M.univIn (succ_lt_of_add2 hb) (M.univ p l (lt_of_add2 hb))⟩
  val₂ p _ _ := ⟨l + 2, M.univ p (l + 1) (succ_lt_of_add2 hb),
    M.univIn (succ_lt_of_add2 hb) (M.univ p l (lt_of_add2 hb))⟩
  den₁ _ _ _ := ⟨lt_of_add2 hb, succ_lt_of_add2 hb, valueRel_refl _⟩
  den₂ _ _ _ := ⟨lt_of_add2 hb, succ_lt_of_add2 hb, valueRel_refl _⟩
  rel _ _ _ := valueRel_refl _
  ty p ρ _ := denotesType_sort_intro (l + 1) p ρ (succ_lt_of_add2 hb) hb

/-- The `Π`-code named by derivations of a domain and of a type over it. -/
def piCode {A A' : Tm m} {B B' : Tm (m + 1)} {l₁ l₂ : Nat} (hb₁ : l₁ ≤ N) (hb₂ : l₂ ≤ N)
    (sA : Interpretation M Γ A A' (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) : (M.C.S p).U (TypeTheory.imax l₁ l₂) :=
  piFamily M l₂ hb₁ hb₂ (sA.code₁ p ρ h) (sB.fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h))

theorem denotesType_piCode {A A' : Tm m} {B B' : Tm (m + 1)} {l₁ l₂ : Nat} (hb₁ : l₁ ≤ N)
    (hb₂ : l₂ ≤ N) (sA : Interpretation M Γ A A' (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂))
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) (hi : TypeTheory.imax l₁ l₂ < N) :
    DenotesType M (.pi l₁ l₂ A B) p ρ (TypeTheory.imax l₁ l₂) (piCode hb₁ hb₂ sA sB p ρ h) :=
  denotesType_pi_intro hb₁ hb₂ hi (sA.denotesType_code₁ p ρ h) (fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y)

def piDF (l₁ l₂ : Nat) {A₁ A₂ : Tm m} {B₁ B₂ : Tm (m + 1)} (h₁ : l₁ + 2 < N) (h₂ : l₂ + 2 < N)
    (sA : Interpretation M Γ A₁ A₂ (.sort l₁)) (sB : Interpretation M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) :
    Interpretation M Γ (.pi l₁ l₂ A₁ B₁) (.pi l₁ l₂ A₂ B₂) (.sort (TypeTheory.imax l₁ l₂)) where
  val₁ p ρ h := ⟨TypeTheory.imax l₁ l₂ + 1, M.univ p _ (imax_lt_of_add2 h₁ h₂),
    M.univIn _ (piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h)⟩
  val₂ p ρ h := ⟨TypeTheory.imax l₁ l₂ + 1, M.univ p _ (imax_lt_of_add2 h₁ h₂),
    M.univIn _ (piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h)⟩
  den₁ p ρ h := ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, sA.denotesType_code₁ p ρ h,
    fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y, imax_lt_of_add2 h₁ h₂, valueRel_refl _⟩
  den₂ p ρ h := ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, sA.denotesType_code₁₂ p ρ h,
    fun _ hq y => sB.denotesType_fam₁₂ p ρ h _ _ hq y, imax_lt_of_add2 h₁ h₂, valueRel_refl _⟩
  rel _ _ _ := valueRel_refl _
  ty p ρ _ := denotesType_sort_intro _ p ρ (imax_lt_of_add2 h₁ h₂) (imax_succ_lt_of_add2 h₁ h₂)

/-- **The body of an abstraction as a Kripke dependent function**, from the first side of a
derivation: its value at a later stage is the value of the body there; it respects the relation
(`denotes_functional`) and is natural along restriction (`denotes_res`). -/
def bodyKD₁ {A : Tm m} {B B' b b' : Tm (m + 1)} {l₁ l₂ : Nat}
    (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂)) (sb : Interpretation M (Γ.snoc A) b b' B) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁) (hA : DenotesType M A p ρ l₁ A₀) :
    KripkeFunction M.C A₀ (sB.fam₁ p ρ h A₀ hA) where
  f hq y := sb.el₁ _ _ (valid_extendAt h hA hq y) _ (sB.denotesType_fam₁ p ρ h A₀ hA hq y)
  resp := fun {_} hq {y y'} r => Related.hEqv (valueRel_iff.mp (denotes_functional b
    (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr (Related.of_eqv r)))
    (sb.den_el₁ _ _ (valid_extendAt h hA hq y) _ _) (sb.den_el₁ _ _ (valid_extendAt h hA hq y') _ _))) _
  nat := fun {_ _} hq h' y => Related.hEqv (valueRel_iff.mp (denotes_functional b
    (show ValuationRel (restrictValuation h' (extendAt ρ A₀ hq y)) (extendAt ρ A₀ (K.trans h' hq) (SheafModel.resR M.C hq h' y))
      from fcases (valueRel_iff.mpr (Related.cast _ _)) (fun i => valueRel_restrictValue_trans hq h' (ρ i)))
    (denotes_res b (sb.den_el₁ _ _ (valid_extendAt h hA hq y) _ _) h')
    (sb.den_el₁ _ _ (valid_extendAt h hA (K.trans h' hq) _) _ _))) _

/-- The body of an abstraction as a Kripke dependent function, from the second side. -/
def bodyKD₂ {A : Tm m} {B B' b b' : Tm (m + 1)} {l₁ l₂ : Nat}
    (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂)) (sb : Interpretation M (Γ.snoc A) b b' B) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁) (hA : DenotesType M A p ρ l₁ A₀) :
    KripkeFunction M.C A₀ (sB.fam₁ p ρ h A₀ hA) where
  f hq y := sb.el₂ _ _ (valid_extendAt h hA hq y) _ (sB.denotesType_fam₁ p ρ h A₀ hA hq y)
  resp := fun {_} hq {y y'} r => Related.hEqv (valueRel_iff.mp (denotes_functional b'
    (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr (Related.of_eqv r)))
    (sb.den_el₂ _ _ (valid_extendAt h hA hq y) _ _) (sb.den_el₂ _ _ (valid_extendAt h hA hq y') _ _))) _
  nat := fun {_ _} hq h' y => Related.hEqv (valueRel_iff.mp (denotes_functional b'
    (show ValuationRel (restrictValuation h' (extendAt ρ A₀ hq y)) (extendAt ρ A₀ (K.trans h' hq) (SheafModel.resR M.C hq h' y))
      from fcases (valueRel_iff.mpr (Related.cast _ _)) (fun i => valueRel_restrictValue_trans hq h' (ρ i)))
    (denotes_res b' (sb.den_el₂ _ _ (valid_extendAt h hA hq y) _ _) h')
    (sb.den_el₂ _ _ (valid_extendAt h hA (K.trans h' hq) _) _ _))) _

def lamDF (l₁ l₂ : Nat) {A₁ A₂ : Tm m} {B b₁ b₂ : Tm (m + 1)} (h₁ : l₁ + 2 < N)
    (h₂ : l₂ + 2 < N) (sA : Interpretation M Γ A₁ A₂ (.sort l₁)) (sB : Interpretation M (Γ.snoc A₁) B B (.sort l₂))
    (sb : Interpretation M (Γ.snoc A₁) b₁ b₂ B) :
    Interpretation M Γ (.lam l₁ l₂ A₁ B b₁) (.lam l₁ l₂ A₂ B b₂) (.pi l₁ l₂ A₁ B) where
  val₁ p ρ h := ⟨TypeTheory.imax l₁ l₂, piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h,
    lamFamily M _ _ (bodyKD₁ sB sb p ρ h _ (sA.denotesType_code₁ p ρ h))⟩
  val₂ p ρ h := ⟨TypeTheory.imax l₁ l₂, piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h,
    lamFamily M _ _ (bodyKD₂ sB sb p ρ h _ (sA.denotesType_code₁ p ρ h))⟩
  den₁ p ρ h := ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, _, sA.denotesType_code₁ p ρ h,
    fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y,
    fun _ hq y => sb.den_el₁ _ _ (valid_extendAt h (sA.denotesType_code₁ p ρ h) hq y) _
      (sB.denotesType_fam₁ p ρ h _ _ hq y), valueRel_refl _⟩
  den₂ p ρ h := ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, _, sA.denotesType_code₁₂ p ρ h,
    fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y,
    fun _ hq y => sb.den_el₂ _ _ (valid_extendAt h (sA.denotesType_code₁ p ρ h) hq y) _
      (sB.denotesType_fam₁ p ρ h _ _ hq y), valueRel_refl _⟩
  rel p ρ h := valueRel_iff.mpr (lamFamily_related _ _ _ _ ((M.C.S p).codeEq_refl _)
    (fun _ _ _ r => (sB.fam₁ p ρ h _ _).resp_related _ _ r)
    (fun hq _ y' r => Related.trans ⟨_, (bodyKD₁ sB sb p ρ h _ (sA.denotesType_code₁ p ρ h)).resp hq
      (Related.eqv r)⟩ (sb.el₁_related_el₂ _ (extendAt ρ _ hq y') (valid_extendAt h (sA.denotesType_code₁ p ρ h) hq y') _
        (sB.denotesType_fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h) hq y'))))
  ty p ρ h := denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂)

/-- The valuation `ρ, Y` against the valuation under a binder at the stage itself. -/
theorem valuationRel_extendAt_refl {p : K.P} {ρ : Valuation M p m} {l₁ : Nat} {A₀ : (M.C.S p).U l₁}
    (Y : (M.C.S p).El A₀) :
    ValuationRel (extendAt ρ A₀ (K.refl p) (atRefl M Y)) (extendValuation ρ ⟨l₁, A₀, Y⟩) :=
  valuationRel_extendValuation (valuationRel_restrictValuation_refl ρ) (valueRel_iff.mpr (Related.symm (Related.cast _ _)))

def appDF (l₁ : Nat) {A : Tm m} {B : Tm (m + 1)} {f₁ f₂ a₁ a₂ : Tm m} (h₁ : l₁ + 2 < N)
    (h₂ : 0 + 2 < N) (sA : Interpretation M Γ A A (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B (.sort 0))
    (sf : Interpretation M Γ f₁ f₂ (.pi l₁ 0 A B)) (sa : Interpretation M Γ a₁ a₂ A) :
    Interpretation M Γ (.app l₁ 0 A B f₁ a₁) (.app l₁ 0 A B f₂ a₂) (B.inst a₁) where
  val₁ p ρ h := ⟨0, (sB.fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h)).fam (K.refl p)
      (atRefl M (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))),
    (appProp M (le_of_add2 h₁) (le_of_add2 h₂) (sf.el₁ p ρ h _
      (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂)))).f (K.refl p)
      (atRefl M (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))⟩
  val₂ p ρ h := ⟨0, (sB.fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h)).fam (K.refl p)
      (atRefl M (sa.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h))),
    (appProp M (le_of_add2 h₁) (le_of_add2 h₂) (sf.el₂ p ρ h _
      (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂)))).f (K.refl p)
      (atRefl M (sa.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h)))⟩
  den₁ p ρ h := ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, _, _, sA.denotesType_code₁ p ρ h,
    fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y,
    sf.den_el₁ p ρ h _ (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂)),
    sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h), valueRel_refl _⟩
  den₂ p ρ h := ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, _, _, sA.denotesType_code₁ p ρ h,
    fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y,
    sf.den_el₂ p ρ h _ (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂)),
    sa.den_el₂ p ρ h _ (sA.denotesType_code₁ p ρ h), valueRel_refl _⟩
  rel p ρ h :=
    have ry : Related (M.C.S p) (atRefl M (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))
        (atRefl M (sa.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h))) :=
      Related.trans (Related.symm (Related.cast _ _)) (Related.trans (sa.el₁_related_el₂ p ρ h _ _) (Related.cast _ _))
    valueRel_iff.mpr (appFamily_hEqv _ _ _ _ (sf.el₁_related_el₂ p ρ h _ _) (K.refl p) _ _ ry
      ((sB.fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h)).resp_related _ _ ry))
  ty p ρ h := (denotesType_inst B a₁ ρ (sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))).mpr
    (denotesType_resp_env (valuationRel_extendAt_refl _)
      (sB.denotesType_fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h) (K.refl p) _))

def defeqDF (l : Nat) {e₁ e₂ t₁ t₂ : Tm m} (stable : Interpretation M Γ t₁ t₂ (.sort l))
    (sd : Interpretation M Γ e₁ e₂ t₁) : Interpretation M Γ e₁ e₂ t₂ where
  val₁ := sd.val₁
  val₂ := sd.val₂
  den₁ := sd.den₁
  den₂ := sd.den₂
  rel := sd.rel
  ty p ρ h := by
    obtain ⟨e, c⟩ := denotesType_functional_val (valuationRel_refl ρ) (sd.ty p ρ h) (stable.denotesType_code₁ p ρ h)
    exact denotesType_of_codeEq_val (stable.denotesType_code₂ p ρ h) e
      ((M.C.S p).codeEq_equiv _ |>.trans c (stable.code₁_eq₂ p ρ h))

def beta (l₁ : Nat) {A a : Tm m} {B b : Tm (m + 1)} (h₁ : l₁ + 2 < N) (h₂ : 0 + 2 < N)
    (sA : Interpretation M Γ A A (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B (.sort 0))
    (sb : Interpretation M (Γ.snoc A) b b B) (sa : Interpretation M Γ a a A) :
    Interpretation M Γ (.app l₁ 0 A B (.lam l₁ 0 A B b) a) (b.inst a) (B.inst a) where
  val₁ p ρ h := ⟨0, (sB.fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h)).fam (K.refl p)
      (atRefl M (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))),
    (appProp M (le_of_add2 h₁) (le_of_add2 h₂)
      (lamFamily M _ _ (bodyKD₁ sB sb p ρ h _ (sA.denotesType_code₁ p ρ h)))).f (K.refl p)
      (atRefl M (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))⟩
  val₂ p ρ h := ⟨0, (sB.fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h)).fam (K.refl p)
      (atRefl M (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))),
    (bodyKD₁ sB sb p ρ h _ (sA.denotesType_code₁ p ρ h)).f (K.refl p)
      (atRefl M (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))⟩
  den₁ p ρ h := ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, _, _, sA.denotesType_code₁ p ρ h,
    fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y,
    ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, _, sA.denotesType_code₁ p ρ h,
      fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y,
      fun _ hq y => sb.den_el₁ _ _ (valid_extendAt h (sA.denotesType_code₁ p ρ h) hq y) _
      (sB.denotesType_fam₁ p ρ h _ _ hq y), valueRel_refl _⟩,
    sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h), valueRel_refl _⟩
  den₂ p ρ h := (denotes_inst b a ρ (sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))).mpr
    (denotes_resp_env b (valuationRel_extendAt_refl _)
      (sb.den_el₁ _ _ (valid_extendAt h (sA.denotesType_code₁ p ρ h) (K.refl p) _) _
        (sB.denotesType_fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h) (K.refl p) _)))
  rel _ _ _ := valueRel_iff.mpr (Related.of_eqv (appProp_lam _ _ _ _ _))
  ty p ρ h := (denotesType_inst B a ρ (sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))).mpr
    (denotesType_resp_env (valuationRel_extendAt_refl _)
      (sB.denotesType_fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h) (K.refl p) _))

def proofIrrel {P h₁ h₂ : Tm m} (sp : Interpretation M Γ P P (.sort 0)) (s₁ : Interpretation M Γ h₁ h₁ P)
    (s₂ : Interpretation M Γ h₂ h₂ P) : Interpretation M Γ h₁ h₂ P where
  val₁ := s₁.val₁
  val₂ := s₂.val₁
  den₁ := s₁.den₁
  den₂ := s₂.den₁
  rel p ρ h := valueRel_trans (s₁.valueRel_el₁ p ρ h _ (sp.denotesType_code₁ p ρ h))
    (valueRel_trans (valueRel_iff.mpr (Related.of_eqv (M.C.prop_irrel _ _)))
      (valueRel_symm (s₂.valueRel_el₁ p ρ h _ (sp.denotesType_code₁ p ρ h))))
  ty := s₁.ty

def eqDF (l : Nat) (_hb : l + 2 < N) (h2 : 2 < N) {A₁ A₂ a₁ a₂ b₁ b₂ : Tm m}
    (sA : Interpretation M Γ A₁ A₂ (.sort l)) (sa : Interpretation M Γ a₁ a₂ A₁) (sb : Interpretation M Γ b₁ b₂ A₁) :
    Interpretation M Γ (.eq l A₁ a₁ b₁) (.eq l A₂ a₂ b₂) (.sort 0) where
  val₁ p ρ h := ⟨1, M.univ p 0 (zero_lt_of_two h2), M.univIn _ (M.eqC (sA.code₁ p ρ h)
    (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)) (sb.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))⟩
  val₂ p ρ h := ⟨1, M.univ p 0 (zero_lt_of_two h2), M.univIn _ (M.eqC (sA.code₁ p ρ h)
    (sa.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h)) (sb.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h)))⟩
  den₁ p ρ h := ⟨zero_lt_of_two h2, _, _, _, sA.denotesType_code₁ p ρ h,
    sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h), sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h),
    valueRel_refl _⟩
  den₂ p ρ h := ⟨zero_lt_of_two h2, _, _, _, sA.denotesType_code₁₂ p ρ h,
    sa.den_el₂ p ρ h _ (sA.denotesType_code₁ p ρ h), sb.den_el₂ p ρ h _ (sA.denotesType_code₁ p ρ h),
    valueRel_refl _⟩
  rel p ρ h := valueRel_univIn _ _ (M.eq_congr (sa.el₁_related_el₂ p ρ h _ _) (sb.el₁_related_el₂ p ρ h _ _))
  ty p ρ _ := denotesType_sort_intro 0 p ρ (zero_lt_of_two h2) (one_lt_of_two h2)

theorem zero_lt_of_add2 {N l : Nat} (h : l + 2 < N) : 0 < N :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) h

def reflDF (l : Nat) (hb : l + 2 < N) {A₁ A₂ a₁ a₂ : Tm m} (sA : Interpretation M Γ A₁ A₂ (.sort l))
    (sa : Interpretation M Γ a₁ a₂ A₁) : Interpretation M Γ (.refl l A₁ a₁) (.refl l A₂ a₂) (.eq l A₁ a₁ a₁) where
  val₁ p ρ h := ⟨0, M.eqC (sA.code₁ p ρ h) (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))
    (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)), M.eq_intro ((M.C.S p).eqv_refl _ _)⟩
  val₂ p ρ h := ⟨0, M.eqC (sA.code₁ p ρ h) (sa.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h))
    (sa.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h)), M.eq_intro ((M.C.S p).eqv_refl _ _)⟩
  den₁ p ρ h := ⟨_, _, sA.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h),
    valueRel_refl _⟩
  den₂ p ρ h := ⟨_, _, sA.denotesType_code₁₂ p ρ h, sa.den_el₂ p ρ h _ (sA.denotesType_code₁ p ρ h),
    valueRel_refl _⟩
  rel p ρ h := valueRel_iff.mpr ⟨M.eq_congr (sa.el₁_related_el₂ p ρ h _ _) (sa.el₁_related_el₂ p ρ h _ _),
    M.C.prop_irrel _ _⟩
  ty p ρ h := ⟨zero_lt_of_add2 hb, _, ⟨zero_lt_of_add2 hb, _, _, _, sA.denotesType_code₁ p ρ h,
    sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h), sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h),
    valueRel_refl _⟩, M.univOut_in _ _⟩

/-! ### Natural numbers -/

theorem denotesType_nat (p : K.P) (ρ : Valuation M p m) (h1 : 1 < N) : DenotesType M .nat p ρ 1 (M.nat.natC p) :=
  ⟨h1, _, ⟨h1, valueRel_refl _⟩, M.univOut_in h1 _⟩

def natDF (hb : 1 + 2 < N) : Interpretation M Γ .nat .nat (.sort 1) where
  val₁ p _ _ := ⟨2, M.univ p 1 (lt_of_add2 hb), M.univIn _ (M.nat.natC p)⟩
  val₂ p _ _ := ⟨2, M.univ p 1 (lt_of_add2 hb), M.univIn _ (M.nat.natC p)⟩
  den₁ _ _ _ := ⟨lt_of_add2 hb, valueRel_refl _⟩
  den₂ _ _ _ := ⟨lt_of_add2 hb, valueRel_refl _⟩
  rel _ _ _ := valueRel_refl _
  ty p ρ _ := denotesType_sort_intro 1 p ρ (lt_of_add2 hb) (succ_lt_of_add2 hb)

def zeroDF (hb : 1 + 2 < N) : Interpretation M Γ .zero .zero .nat where
  val₁ p _ _ := ⟨1, M.nat.natC p, M.nat.natIn 0⟩
  val₂ p _ _ := ⟨1, M.nat.natC p, M.nat.natIn 0⟩
  den₁ _ _ _ := valueRel_refl _
  den₂ _ _ _ := valueRel_refl _
  rel _ _ _ := valueRel_refl _
  ty p ρ _ := denotesType_nat p ρ (lt_of_add2 hb)

def succDF (hb : 1 + 2 < N) {e₁ e₂ : Tm m} (sd : Interpretation M Γ e₁ e₂ .nat) :
    Interpretation M Γ (.succ e₁) (.succ e₂) .nat where
  val₁ p ρ h := ⟨1, M.nat.natC p, M.localSucc (sd.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))⟩
  val₂ p ρ h := ⟨1, M.nat.natC p, M.localSucc (sd.el₂ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))⟩
  den₁ p ρ h := ⟨_, sd.den_el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)), valueRel_refl _⟩
  den₂ p ρ h := ⟨_, sd.den_el₂ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)), valueRel_refl _⟩
  rel p ρ h := valueRel_iff.mpr (Related.of_eqv (M.localSucc_resp
    (Related.eqv (sd.el₁_related_el₂ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))))
  ty p ρ _ := denotesType_nat p ρ (lt_of_add2 hb)

/-- The code equality of the natural numbers with themselves. -/
abbrev cNat (p : K.P) : (M.C.S p).CodeEq (M.nat.natC p) (M.nat.natC p) := (M.C.S p).codeEq_refl _

/-- The motive of a recursor, as a Kripke family over the natural numbers. -/
abbrev natFam {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    KripkeFamily M.C (M.nat.natC p) l :=
  sC.fam₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))

/-- The valuation of the step of a recursor. -/
abbrev stepValuation {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {q : K.P} (hq : K.le q p) (k : Nat)
    (y : (M.C.S q).El ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq k))) : Valuation M q (m + 2) :=
  extendValuation (extendValuation (restrictValuation hq ρ) ⟨1, M.C.resU hq (M.nat.natC p), numAt M (cNat p) hq k⟩)
    ⟨l, (natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq k), y⟩

theorem valid_stepValuation {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {q : K.P} (hq : K.le q p) (k : Nat)
    (y : (M.C.S q).El ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq k))) :
    Valid M ((Γ.snoc .nat).snoc C₁) q (stepValuation hb sC p ρ h hq k y) :=
  valid_ext (valid_ext (valid_res hq h) (denotesType_res hq (denotesType_nat p ρ (lt_of_add2 hb))))
    (sC.denotesType_fam₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)) hq _)

theorem denotesType_stepValuation {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {q : K.P} (hq : K.le q p) (k : Nat)
    (y : (M.C.S q).El ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq k))) :
    DenotesType M C₁.instSucc q (stepValuation hb sC p ρ h hq k y) l
      ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq (k + 1))) := by
  have hx : Related (M.C.S q) ((M.C.S q).cast (M.nat.res_nat hq) (numAt M (cNat p) hq k)) (M.nat.natIn k) :=
    Related.trans (Related.symm (Related.cast _ _)) (related_numIn _ k)
  have hs : SubstDenotes (fcases (.succ (.var (Fin.succ fz))) (fun i => .var i.succ.succ))
      (stepValuation hb sC p ρ h hq k y)
      (extendValuation (restrictValuation hq ρ) ⟨1, M.C.resU hq (M.nat.natC p), numAt M (cNat p) hq (k + 1)⟩) := by
    have h0 : Denotes M (.succ (.var (Fin.succ fz))) q (stepValuation hb sC p ρ h hq k y) 1
        (M.C.resU hq (M.nat.natC p)) (numAt M (cNat p) hq (k + 1)) := by
      refine ⟨_, valueRel_iff.mpr (Related.cast (M.nat.res_nat hq) _), ?_⟩
      exact valueRel_iff.mpr (Related.trans (Related.of_eqv (M.localSucc_resp (Related.eqv hx)))
        (Related.trans (Related.of_eqv (M.localSucc_num k)) (Related.symm (related_numIn _ (k + 1)))))
    exact fcases h0 (fun j => valueRel_refl (restrictValue M hq (ρ j)))
  have k₀ := sC.denotesType_fam₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)) hq (numAt M (cNat p) hq (k + 1))
  exact k₀.elim fun hl ⟨a, kk, c⟩ => ⟨hl, a, (denotes_subst C₁ _ hs).mpr kk, c⟩

/-- The step of a recursor, from the first side of a derivation. -/
def stepFun₁ {C₁ C₂ : Tm (m + 1)} {s₁ s₂ : Tm (m + 2)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    ∀ {q : K.P} (hq : K.le q p) (k : Nat),
      (M.C.S q).El ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq k)) →
      (M.C.S q).El ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq (k + 1))) :=
  fun hq k y => ss.el₁ _ _ (valid_stepValuation hb sC p ρ h hq k y) _ (denotesType_stepValuation hb sC p ρ h hq k y)

/-- The step of a recursor, from the second side of a derivation. -/
def stepFun₂ {C₁ C₂ : Tm (m + 1)} {s₁ s₂ : Tm (m + 2)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    ∀ {q : K.P} (hq : K.le q p) (k : Nat),
      (M.C.S q).El ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq k)) →
      (M.C.S q).El ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq (k + 1))) :=
  fun hq k y => ss.el₂ _ _ (valid_stepValuation hb sC p ρ h hq k y) _ (denotesType_stepValuation hb sC p ρ h hq k y)

/-- The motive at a value of the natural numbers, through the substitution lemma. -/
theorem denotesType_motive {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {e : Tm m} {x : (M.C.S p).El (M.nat.natC p)} (he : Denotes M e p ρ 1 (M.nat.natC p) x) :
    DenotesType M (C₁.inst e) p ρ l ((natFam hb sC p ρ h).at x) :=
  (denotesType_inst C₁ e ρ (v := ⟨1, M.nat.natC p, x⟩) he).mpr (denotesType_resp_env
    (valuationRel_extendValuation (valuationRel_restrictValuation_refl ρ) (valueRel_iff.mpr (Related.symm (Related.cast _ x))))
    (sC.denotesType_fam₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)) (K.refl p) _))

/-- The motive at zero at a later stage. -/
theorem denotesType_motive_zero_at {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {q : K.P} (hq : K.le q p) :
    DenotesType M (C₁.inst .zero) q (restrictValuation hq ρ) l
      ((natFam hb sC p ρ h).fam hq (numAt M (cNat p) hq 0)) :=
  (denotesType_inst C₁ .zero (restrictValuation hq ρ) (v := ⟨1, M.nat.natC q, M.nat.natIn 0⟩) (valueRel_refl _)).mpr
    (denotesType_resp_env (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr (related_numIn _ 0)))
      (sC.denotesType_fam₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)) hq _))

theorem denotesType_motive_zero {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    DenotesType M (C₁.inst .zero) p ρ l
      ((natFam hb sC p ρ h).fam (K.refl p) (numAt M (cNat p) (K.refl p) 0)) :=
  denotesType_resp_env (valuationRel_restrictValuation_refl ρ) (denotesType_motive_zero_at hb sC p ρ h (K.refl p))

/-- **The recursor by gluing along two recursions with related iterates.** -/
theorem localNatRec_congr {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l}
    (d₁ d₂ : SheafModel.NatRecData M P)
    (hit : ∀ {q : K.P} (hq : K.le q p) (k : Nat), Related (M.C.S q) (d₁.iter hq k) (d₂.iter hq k))
    {x₁ x₂ : (M.C.S p).El (M.nat.natC p)} (e : (M.C.S p).Eqv _ x₁ x₂) :
    Related (M.C.S p) (M.localNatRec d₁ x₁) (M.localNatRec d₂ x₂) := by
  have c : (M.C.S p).CodeEq (P.at x₁) (P.at x₂) := P.resp _ ((M.C.S p).cast_eqv _ e)
  refine Related.trans (Related.cast c _) (Related.of_eqv (M.separated _ (M.cov.dense (M.natCase x₁).cov) _ _ ?_))
  intro q hq hm
  refine hm.elim fun m => ?_
  have sk := (M.natCase x₁).num_spec q hq m
  have sk' : Related (M.C.S q) (M.C.resEl hq x₂) (M.nat.natIn ((M.natCase x₁).num q hq m)) :=
    Related.trans (M.C.resEl_related hq (Related.of_eqv ((M.C.S p).eqv_symm e))) sk
  exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast c _))) (Related.trans
    (M.localNatRec_at d₁ x₁ hq _ sk) (Related.trans (hit hq _) (Related.symm (M.localNatRec_at d₂ x₂ hq _ sk')))))

/-- The data of the recursion of the first side. -/
def recData₁ {C₁ C₂ : Tm (m + 1)} {z₁ z₂ : Tm m} {s₁ s₂ : Tm (m + 2)} {l : Nat}
    (hb : 1 + 2 < N) (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l))
    (sz : Interpretation M Γ z₁ z₂ (C₁.inst .zero)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) : SheafModel.NatRecData M (natFam hb sC p ρ h) where
  z hq := sz.el₁ _ (restrictValuation hq ρ) (valid_res hq h) _ (denotesType_motive_zero_at hb sC p ρ h hq)
  s hq k y := stepFun₁ hb sC ss p ρ h hq k y
  z_nat {_ _} hq h' := valueRel_iff.mp (denotes_functional z₁ (ρ := restrictValuation h' (restrictValuation hq ρ))
    (ρ' := restrictValuation (K.trans h' hq) ρ) (fun i => valueRel_restrictValue_trans hq h' (ρ i))
    (denotes_res z₁ (sz.den_el₁ _ _ _ _ _) h') (sz.den_el₁ _ _ _ _ _))
  s_nat {q t} hq h' k y y' r := valueRel_iff.mp (denotes_functional s₁
    (ρ := restrictValuation h' (stepValuation hb sC p ρ h hq k y)) (ρ' := stepValuation hb sC p ρ h (K.trans h' hq) k y')
    (fcases (valueRel_iff.mpr r) (fcases (valueRel_iff.mpr (related_resEl_numIn h'
      (((M.C.S _).codeEq_equiv 1).trans (M.C.resU_congr hq (cNat p)) (M.nat.res_nat hq))
      (((M.C.S _).codeEq_equiv 1).trans (M.C.resU_congr (K.trans h' hq) (cNat p))
        (M.nat.res_nat (K.trans h' hq))) k))
      (fun i => valueRel_restrictValue_trans hq h' (ρ i))))
    (denotes_res s₁ (ss.den_el₁ q _ (valid_stepValuation hb sC p ρ h hq k y) _
      (denotesType_stepValuation hb sC p ρ h hq k y)) h')
    (ss.den_el₁ t _ (valid_stepValuation hb sC p ρ h (K.trans h' hq) k y') _
      (denotesType_stepValuation hb sC p ρ h (K.trans h' hq) k y')))

/-- The data of the recursion of the second side. -/
def recData₂ {C₁ C₂ : Tm (m + 1)} {z₁ z₂ : Tm m} {s₁ s₂ : Tm (m + 2)} {l : Nat}
    (hb : 1 + 2 < N) (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l))
    (sz : Interpretation M Γ z₁ z₂ (C₁.inst .zero)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) : SheafModel.NatRecData M (natFam hb sC p ρ h) where
  z hq := sz.el₂ _ (restrictValuation hq ρ) (valid_res hq h) _ (denotesType_motive_zero_at hb sC p ρ h hq)
  s hq k y := stepFun₂ hb sC ss p ρ h hq k y
  z_nat {_ _} hq h' := valueRel_iff.mp (denotes_functional z₂ (ρ := restrictValuation h' (restrictValuation hq ρ))
    (ρ' := restrictValuation (K.trans h' hq) ρ) (fun i => valueRel_restrictValue_trans hq h' (ρ i))
    (denotes_res z₂ (sz.den_el₂ _ _ _ _ _) h') (sz.den_el₂ _ _ _ _ _))
  s_nat {q t} hq h' k y y' r := valueRel_iff.mp (denotes_functional s₂
    (ρ := restrictValuation h' (stepValuation hb sC p ρ h hq k y)) (ρ' := stepValuation hb sC p ρ h (K.trans h' hq) k y')
    (fcases (valueRel_iff.mpr r) (fcases (valueRel_iff.mpr (related_resEl_numIn h'
      (((M.C.S _).codeEq_equiv 1).trans (M.C.resU_congr hq (cNat p)) (M.nat.res_nat hq))
      (((M.C.S _).codeEq_equiv 1).trans (M.C.resU_congr (K.trans h' hq) (cNat p))
        (M.nat.res_nat (K.trans h' hq))) k))
      (fun i => valueRel_restrictValue_trans hq h' (ρ i))))
    (denotes_res s₂ (ss.den_el₂ q _ (valid_stepValuation hb sC p ρ h hq k y) _
      (denotesType_stepValuation hb sC p ρ h hq k y)) h')
    (ss.den_el₂ t _ (valid_stepValuation hb sC p ρ h (K.trans h' hq) k y') _
      (denotesType_stepValuation hb sC p ρ h (K.trans h' hq) k y')))

theorem iter_related {p : K.P} {l : Nat} {P : KripkeFamily M.C (M.nat.natC p) l}
    (d₁ d₂ : SheafModel.NatRecData M P)
    (hz : ∀ {q : K.P} (hq : K.le q p), Related (M.C.S q) (d₁.z hq) (d₂.z hq))
    (hs : ∀ {q : K.P} (hq : K.le q p) (k : Nat) (y y' : (M.C.S q).El (P.fam hq (M.numR hq k))),
      Related (M.C.S q) y y' → Related (M.C.S q) (d₁.s hq k y) (d₂.s hq k y'))
    {q : K.P} (hq : K.le q p) (k : Nat) : Related (M.C.S q) (d₁.iter hq k) (d₂.iter hq k) := by
  induction k with
  | zero => exact hz hq
  | succ k ih => exact hs hq k _ _ ih

theorem related_iter {C₁ C₂ : Tm (m + 1)} {z₁ z₂ : Tm m} {s₁ s₂ : Tm (m + 2)} {l : Nat}
    (hb : 1 + 2 < N) (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l))
    (sz : Interpretation M Γ z₁ z₂ (C₁.inst .zero)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p) (k : Nat) :
    Related (M.C.S q) ((recData₁ hb sC sz ss p ρ h).iter hq k) ((recData₂ hb sC sz ss p ρ h).iter hq k) :=
  iter_related (recData₁ hb sC sz ss p ρ h) (recData₂ hb sC sz ss p ρ h) (fun hq => sz.el₁_related_el₂ _ (restrictValuation hq ρ) (valid_res hq h) _
    (denotesType_motive_zero_at hb sC p ρ h hq))
    (fun hq k y y' r => Related.trans (ss.el₁_related_el₂ _ _ (valid_stepValuation hb sC p ρ h hq k y) _
        (denotesType_stepValuation hb sC p ρ h hq k y))
      (valueRel_iff.mp (denotes_functional s₂ (ρ := stepValuation hb sC p ρ h hq k y)
        (ρ' := stepValuation hb sC p ρ h hq k y') (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr r))
        (ss.den_el₂ _ _ (valid_stepValuation hb sC p ρ h hq k y) _ (denotesType_stepValuation hb sC p ρ h hq k y))
        (ss.den_el₂ _ _ (valid_stepValuation hb sC p ρ h hq k y') _ (denotesType_stepValuation hb sC p ρ h hq k y')))))
    hq k

/-- The element of `Nat` of a side, in the code of the motive's domain. -/
abbrev natArg (p : K.P) (x : (M.C.S p).El (M.nat.natC p)) : (M.C.S p).El (M.nat.natC p) :=
  (M.C.S p).cast (((M.C.S p).codeEq_equiv 1).symm (cNat p)) x

theorem den_natRec {C₁ C₂ : Tm (m + 1)} {z₁ z₂ e : Tm m} {s₁ s₂ : Tm (m + 2)} {l : Nat}
    (hb : 1 + 2 < N) (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l))
    (sz : Interpretation M Γ z₁ z₂ (C₁.inst .zero)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {x : (M.C.S p).El (M.nat.natC p)}
    (he : Denotes M e p ρ 1 (M.nat.natC p) x) :
    Denotes M (.natRec l C₁ z₁ s₁ e) p ρ l _ (M.localNatRec (recData₁ hb sC sz ss p ρ h) (natArg p x)) :=
  ⟨M.nat.natC p, cNat p, natFam hb sC p ρ h, (recData₁ hb sC sz ss p ρ h).z,
    stepFun₁ hb sC ss p ρ h, x, M.localNatRec (recData₁ hb sC sz ss p ρ h) (natArg p x),
    fun _ hq y => sC.denotesType_fam₁ p ρ h _ _ hq y,
    fun q hq => sz.den_el₁ q (restrictValuation hq ρ) (valid_res hq h) _ (denotesType_motive_zero_at hb sC p ρ h hq),
    fun _ hq k y => ss.den_el₁ _ _ (valid_stepValuation hb sC p ρ h hq k y) _
      (denotesType_stepValuation hb sC p ρ h hq k y), he,
    fun _ hq k ek => M.localNatRec_at _ _ hq k (Related.trans (M.C.resEl_related hq
      (Related.symm (Related.cast _ _))) ek), valueRel_refl _⟩

theorem den_natRec₂ {C₁ C₂ : Tm (m + 1)} {z₁ z₂ e : Tm m} {s₁ s₂ : Tm (m + 2)} {l : Nat}
    (hb : 1 + 2 < N) (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l))
    (sz : Interpretation M Γ z₁ z₂ (C₁.inst .zero)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {x : (M.C.S p).El (M.nat.natC p)}
    (he : Denotes M e p ρ 1 (M.nat.natC p) x) :
    Denotes M (.natRec l C₂ z₂ s₂ e) p ρ l _ (M.localNatRec (recData₂ hb sC sz ss p ρ h) (natArg p x)) :=
  ⟨M.nat.natC p, cNat p, natFam hb sC p ρ h, (recData₂ hb sC sz ss p ρ h).z,
    stepFun₂ hb sC ss p ρ h, x, M.localNatRec (recData₂ hb sC sz ss p ρ h) (natArg p x),
    fun _ hq y => sC.denotesType_fam₁₂ p ρ h _ _ hq y,
    fun q hq => sz.den_el₂ q (restrictValuation hq ρ) (valid_res hq h) _ (denotesType_motive_zero_at hb sC p ρ h hq),
    fun _ hq k y => ss.den_el₂ _ _ (valid_stepValuation hb sC p ρ h hq k y) _
      (denotesType_stepValuation hb sC p ρ h hq k y), he,
    fun _ hq k ek => M.localNatRec_at _ _ hq k (Related.trans (M.C.resEl_related hq
      (Related.symm (Related.cast _ _))) ek), valueRel_refl _⟩

def recDF (l : Nat) (hb : 1 + 2 < N) (_hl : l + 2 < N) {C₁ C₂ : Tm (m + 1)} {z₁ z₂ e₁ e₂ : Tm m}
    {s₁ s₂ : Tm (m + 2)} (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l))
    (sz : Interpretation M Γ z₁ z₂ (C₁.inst .zero)) (ss : Interpretation M ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
    (se : Interpretation M Γ e₁ e₂ .nat) :
    Interpretation M Γ (.natRec l C₁ z₁ s₁ e₁) (.natRec l C₂ z₂ s₂ e₂) (C₁.inst e₁) where
  val₁ p ρ h := ⟨l, _, M.localNatRec (recData₁ hb sC sz ss p ρ h)
    (natArg p (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))⟩
  val₂ p ρ h := ⟨l, _, M.localNatRec (recData₂ hb sC sz ss p ρ h)
    (natArg p (se.el₂ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))⟩
  den₁ p ρ h := den_natRec hb sC sz ss p ρ h (se.den_el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))
  den₂ p ρ h := den_natRec₂ hb sC sz ss p ρ h (se.den_el₂ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))
  rel p ρ h := valueRel_iff.mpr (localNatRec_congr _ _ (fun hq k => related_iter hb sC sz ss p ρ h hq k)
    ((M.C.S p).cast_eqv _ (Related.eqv (se.el₁_related_el₂ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))))
  ty p ρ h := denotesType_motive hb sC p ρ h (denotes_resp_val e₁ ρ
    (se.den_el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))) (valueRel_iff.mpr (Related.cast _ _)))

def iotaZero (l : Nat) (hb : 1 + 2 < N) (_hl : l + 2 < N) {C : Tm (m + 1)} {z : Tm m}
    {s : Tm (m + 2)} (sC : Interpretation M (Γ.snoc .nat) C C (.sort l)) (sz : Interpretation M Γ z z (C.inst .zero))
    (ss : Interpretation M ((Γ.snoc .nat).snoc C) s s C.instSucc) :
    Interpretation M Γ (.natRec l C z s .zero) z (C.inst .zero) where
  val₁ p ρ h := ⟨l, _, M.localNatRec (recData₁ hb sC sz ss p ρ h) (natArg p (M.nat.natIn 0))⟩
  val₂ p ρ h := ⟨l, _, sz.el₁ p ρ h _ (denotesType_motive_zero hb sC p ρ h)⟩
  den₁ p ρ h := den_natRec hb sC sz ss p ρ h (valueRel_refl _)
  den₂ p ρ h := sz.den_el₁ p ρ h _ (denotesType_motive_zero hb sC p ρ h)
  rel p ρ h := valueRel_iff.mpr (Related.trans (M.localNatRec_resp _ (Related.eqv (Related.symm (Related.cast _ _))))
    (Related.trans (M.localNatRec_num _ 0) (valueRel_iff.mp (denotes_functional z (valuationRel_restrictValuation_refl ρ)
      (sz.den_el₁ p (restrictValuation (K.refl p) ρ) (valid_res (K.refl p) h) _
        (denotesType_motive_zero_at hb sC p ρ h (K.refl p)))
      (sz.den_el₁ p ρ h _ (denotesType_motive_zero hb sC p ρ h))))))
  ty p ρ h := denotesType_motive hb sC p ρ h (denotes_resp_val .zero ρ
    (valueRel_refl _ : Denotes M .zero p ρ 1 (M.nat.natC p) (M.nat.natIn 0)) (valueRel_iff.mpr (Related.cast _ _)))

/-- The valuation of the step at an element of `Nat` and a value of the motive there. -/
abbrev stepValuationAt {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (x : (M.C.S p).El (M.nat.natC p)) (y : (M.C.S p).El ((natFam hb sC p ρ h).at (natArg p x))) :
    Valuation M p (m + 2) :=
  extendValuation (extendValuation ρ ⟨1, M.nat.natC p, x⟩) ⟨l, (natFam hb sC p ρ h).at (natArg p x), y⟩

theorem denotesType_motive_arg {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (x : (M.C.S p).El (M.nat.natC p)) :
    DenotesType M C₁ p (extendValuation ρ ⟨1, M.nat.natC p, x⟩) l ((natFam hb sC p ρ h).at (natArg p x)) :=
  denotesType_resp_env (valuationRel_extendValuation (valuationRel_restrictValuation_refl ρ)
    (valueRel_iff.mpr (Related.symm (Related.trans (Related.cast _ x) (Related.cast _ _)))))
    (sC.denotesType_fam₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)) (K.refl p) _)

theorem valid_stepValuationAt {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (x : (M.C.S p).El (M.nat.natC p)) (y : (M.C.S p).El ((natFam hb sC p ρ h).at (natArg p x))) :
    Valid M ((Γ.snoc .nat).snoc C₁) p (stepValuationAt hb sC p ρ h x y) :=
  valid_ext (valid_ext h (denotesType_nat p ρ (lt_of_add2 hb))) (denotesType_motive_arg hb sC p ρ h x)

theorem denotesType_stepValuationAt {C₁ C₂ : Tm (m + 1)} {l : Nat} (hb : 1 + 2 < N)
    (sC : Interpretation M (Γ.snoc .nat) C₁ C₂ (.sort l)) (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (x : (M.C.S p).El (M.nat.natC p)) (y : (M.C.S p).El ((natFam hb sC p ρ h).at (natArg p x))) :
    DenotesType M C₁.instSucc p (stepValuationAt hb sC p ρ h x y) l
      ((natFam hb sC p ρ h).at (natArg p (M.localSucc x))) := by
  have hs : SubstDenotes (fcases (.succ (.var (Fin.succ fz))) (fun i => .var i.succ.succ))
      (stepValuationAt hb sC p ρ h x y) (extendValuation ρ ⟨1, M.nat.natC p, M.localSucc x⟩) :=
    fcases (show Denotes M (.succ (.var (Fin.succ fz))) p (stepValuationAt hb sC p ρ h x y) 1
      (M.nat.natC p) (M.localSucc x) from ⟨x, valueRel_refl _, valueRel_refl _⟩)
      (fun j => valueRel_refl (ρ j))
  exact (denotesType_motive_arg hb sC p ρ h (M.localSucc x)).elim fun hl ⟨a, kk, c⟩ =>
    ⟨hl, a, (denotes_subst C₁ _ hs).mpr kk, c⟩

def iotaSucc (l : Nat) (hb : 1 + 2 < N) (_hl : l + 2 < N) {C : Tm (m + 1)} {z e : Tm m}
    {s : Tm (m + 2)} (sC : Interpretation M (Γ.snoc .nat) C C (.sort l)) (sz : Interpretation M Γ z z (C.inst .zero))
    (ss : Interpretation M ((Γ.snoc .nat).snoc C) s s C.instSucc) (se : Interpretation M Γ e e .nat) :
    Interpretation M Γ (.natRec l C z s (.succ e)) (s.inst2 e (.natRec l C z s e)) (C.inst (.succ e)) where
  val₁ p ρ h := ⟨l, _, M.localNatRec (recData₁ hb sC sz ss p ρ h)
    (natArg p (M.localSucc (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))))⟩
  val₂ p ρ h := ⟨l, _, ss.el₁ p _ (valid_stepValuationAt hb sC p ρ h
    (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))
    (M.localNatRec (recData₁ hb sC sz ss p ρ h) (natArg p (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))))
    ((natFam hb sC p ρ h).at (natArg p (M.localSucc (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))))
    (denotesType_stepValuationAt hb sC p ρ h (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))
      (M.localNatRec (recData₁ hb sC sz ss p ρ h)
        (natArg p (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))))⟩
  den₁ p ρ h := den_natRec hb sC sz ss p ρ h (e := .succ e)
    ⟨_, se.den_el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)), valueRel_refl _⟩
  den₂ p ρ h := by
    have hσ : SubstDenotes (fcases (.natRec l C z s e) (fcases e .var)) ρ
        (stepValuationAt hb sC p ρ h (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))
          (M.localNatRec (recData₁ hb sC sz ss p ρ h)
            (natArg p (se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)))))) :=
      fcases (den_natRec hb sC sz ss p ρ h (se.den_el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))))
        (fcases (se.den_el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))) (fun i => valueRel_refl (ρ i)))
    exact (denotes_subst s _ hσ).mpr (ss.den_el₁ p _ (valid_stepValuationAt hb sC p ρ h _ _) _
      (denotesType_stepValuationAt hb sC p ρ h _ _))
  rel p ρ h := by
    let d := recData₁ hb sC sz ss p ρ h
    let x := se.el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb))
    refine valueRel_iff.mpr (Related.of_eqv (M.separated _ (M.cov.dense (M.natCase x).cov) _ _ ?_))
    intro q hq hm
    refine hm.elim fun m => ?_
    let k := (M.natCase x).num q hq m
    have sk : Related (M.C.S q) (M.C.resEl hq x) (M.nat.natIn k) := (M.natCase x).num_spec q hq m
    have ek : Related (M.C.S q) (M.C.resEl hq (natArg p (M.localSucc x))) (M.nat.natIn (k + 1)) :=
      Related.trans (M.C.resEl_related hq (Related.symm (Related.cast _ _))) (M.localSucc_at _ hq _ sk)
    have ek' : Related (M.C.S q) (M.C.resEl hq (natArg p x)) (M.nat.natIn k) :=
      Related.trans (M.C.resEl_related hq (Related.symm (Related.cast _ _))) sk
    have d₁ := ss.den_el₁ q (stepValuation hb sC p ρ h hq k (d.iter hq k))
      (valid_stepValuation hb sC p ρ h hq k _) _ (denotesType_stepValuation hb sC p ρ h hq k _)
    have d₂ := denotes_res s (ss.den_el₁ p (stepValuationAt hb sC p ρ h x (M.localNatRec d (natArg p x)))
      (valid_stepValuationAt hb sC p ρ h x _) _ (denotesType_stepValuationAt hb sC p ρ h x _)) hq
    exact Related.eqv (Related.trans (M.localNatRec_at d _ hq (k + 1) ek) (valueRel_iff.mp (denotes_functional s
      (ρ := stepValuation hb sC p ρ h hq k (d.iter hq k))
      (ρ' := restrictValuation hq (stepValuationAt hb sC p ρ h x (M.localNatRec d (natArg p x))))
      (fcases (valueRel_iff.mpr (Related.symm (M.localNatRec_at d _ hq k ek')))
        (fcases (valueRel_iff.mpr (Related.trans (related_numIn _ _) (Related.symm sk)))
          (fun i => valueRel_refl _))) d₁ d₂)))
  ty p ρ h := denotesType_motive hb sC p ρ h (denotes_resp_val (.succ e) ρ
    (⟨_, se.den_el₁ p ρ h _ (denotesType_nat p ρ (lt_of_add2 hb)), valueRel_refl _⟩ :
      Denotes M (.succ e) p ρ 1 (M.nat.natC p) _) (valueRel_iff.mpr (Related.cast _ _)))

/-! ### The eliminator of equality -/

theorem denotesType_eq_intro {l : Nat} {A a b : Tm m} {p : K.P} {ρ : Valuation M p m} (h0 : 0 < N)
    {A₀ : (M.C.S p).U l} {x₀ y₀ : (M.C.S p).El A₀} (hA : DenotesType M A p ρ l A₀)
    (ha : Denotes M a p ρ l A₀ x₀) (hb : Denotes M b p ρ l A₀ y₀) :
    DenotesType M (.eq l A a b) p ρ 0 (M.eqC A₀ x₀ y₀) :=
  ⟨h0, _, ⟨h0, A₀, x₀, y₀, hA, ha, hb, valueRel_refl _⟩, M.univOut_in h0 _⟩

/-- The valuation of the motive of `Eq.rec`. -/
abbrev pathValuation {l₁ : Nat} {p : K.P} (ρ : Valuation M p m) (A₀ : (M.C.S p).U l₁) (x₀ : (M.C.S p).El A₀)
    {q : K.P} (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀))
    (e : (M.C.S q).El (M.eqC (M.C.resU hq A₀) (M.C.resEl hq x₀) y)) : Valuation M q (m + 2) :=
  extendValuation (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)
    ⟨0, M.eqC (M.C.resU hq A₀) (M.C.resEl hq x₀) y, e⟩

theorem valid_pathValuation {l₁ : Nat} {A a : Tm m} {p : K.P} {ρ : Valuation M p m} (h0 : 0 < N)
    (h : Valid M Γ p ρ) {A₀ : (M.C.S p).U l₁} {x₀ : (M.C.S p).El A₀} (hA : DenotesType M A p ρ l₁ A₀)
    (ha : Denotes M a p ρ l₁ A₀ x₀) {q : K.P} (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀))
    (e : (M.C.S q).El (M.eqC (M.C.resU hq A₀) (M.C.resEl hq x₀) y)) :
    Valid M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) q (pathValuation ρ A₀ x₀ hq y e) :=
  valid_ext (valid_ext (valid_res hq h) (denotesType_res hq hA))
    (denotesType_eq_intro h0 ((denotesType_wk A _ _).mpr (denotesType_res hq hA))
      ((denotes_wk a _ _).mpr (denotes_res a ha hq)) (valueRel_refl _))

theorem valuationRel_pathValuation {l₁ : Nat} {p : K.P} (ρ : Valuation M p m) (A₀ : (M.C.S p).U l₁) (x₀ : (M.C.S p).El A₀)
    {y y' : (M.C.S p).El (M.C.resU (K.refl p) A₀)}
    (e : (M.C.S p).El (M.eqC (M.C.resU (K.refl p) A₀) (M.C.resEl (K.refl p) x₀) y))
    (e' : (M.C.S p).El (M.eqC (M.C.resU (K.refl p) A₀) (M.C.resEl (K.refl p) x₀) y'))
    (r : Related (M.C.S p) y y') : ValuationRel (pathValuation ρ A₀ x₀ (K.refl p) y e) (pathValuation ρ A₀ x₀ (K.refl p) y' e') :=
  valuationRel_extendValuation (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr r))
    (valueRel_iff.mpr ⟨M.eq_congr (Related.refl _) r, M.C.prop_irrel _ _⟩)

/-- The motive at `b` and a proof of `a = b`, through the substitution lemma. -/
theorem denotesType_inst2_eq {l₁ l : Nat} {b P : Tm m} {C : Tm (m + 2)} {p : K.P} {ρ : Valuation M p m}
    {A₀ : (M.C.S p).U l₁} {x₀ y₀ : (M.C.S p).El A₀} {pv : (M.C.S p).El (M.eqC A₀ x₀ y₀)}
    (hb : Denotes M b p ρ l₁ A₀ y₀) (hp : Denotes M P p ρ 0 _ pv) {T : (M.C.S p).U l}
    (hC : DenotesType M C p (pathValuation ρ A₀ x₀ (K.refl p) (M.C.resEl (K.refl p) y₀) (eqAtRefl M pv)) l T) :
    DenotesType M (C.inst2 b P) p ρ l T := by
  have hs : SubstDenotes (fcases P (fcases b .var)) ρ
      (pathValuation ρ A₀ x₀ (K.refl p) (M.C.resEl (K.refl p) y₀) (eqAtRefl M pv)) :=
    fcases (denotes_resp_val P ρ hp (valueRel_iff.mpr (Related.trans (Related.symm (M.C.resEl_refl_related pv))
        (Related.cast _ _))))
      (fcases (denotes_resp_val b ρ hb (valueRel_iff.mpr (Related.symm (M.C.resEl_refl_related y₀))))
        (fun i => valueRel_symm (valueRel_restrictValue_refl (ρ i))))
  exact hC.elim fun hl ⟨c, k, cc⟩ => ⟨hl, c, (denotes_subst C _ hs).mpr k, cc⟩

/-- The data of `Eq.rec` from derivations. -/
abbrev eqMot {l₁ l : Nat} {A a : Tm m} {C₁ C₂ : Tm (m + 2)} (h2 : 2 < N)
    (sA : Interpretation M Γ A A (.sort l₁)) (sa : Interpretation M Γ a a A)
    (sC : Interpretation M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h)))
    (e : (M.C.S q).El (M.eqC (M.C.resU hq (sA.code₁ p ρ h))
      (M.C.resEl hq (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))) y)) : (M.C.S q).U l :=
  sC.code₁ q (pathValuation ρ _ _ hq y e) (valid_pathValuation (zero_lt_of_two h2) h (sA.denotesType_code₁ p ρ h)
    (sa.den_el₁ p ρ h _ _) hq y e)

theorem denotesType_eqMot {l₁ l : Nat} {A a : Tm m} {C₁ C₂ : Tm (m + 2)} (h2 : 2 < N)
    (sA : Interpretation M Γ A A (.sort l₁)) (sa : Interpretation M Γ a a A)
    (sC : Interpretation M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h)))
    (e : (M.C.S q).El (M.eqC (M.C.resU hq (sA.code₁ p ρ h))
      (M.C.resEl hq (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))) y)) :
    DenotesType M C₁ q (pathValuation ρ _ _ hq y e) l (eqMot h2 sA sa sC p ρ h hq y e) :=
  sC.denotesType_code₁ _ _ _

theorem denotesType_eqMot₂ {l₁ l : Nat} {A a : Tm m} {C₁ C₂ : Tm (m + 2)} (h2 : 2 < N)
    (sA : Interpretation M Γ A A (.sort l₁)) (sa : Interpretation M Γ a a A)
    (sC : Interpretation M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h)))
    (e : (M.C.S q).El (M.eqC (M.C.resU hq (sA.code₁ p ρ h))
      (M.C.resEl hq (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))) y)) :
    DenotesType M C₂ q (pathValuation ρ _ _ hq y e) l (eqMot h2 sA sa sC p ρ h hq y e) :=
  sC.denotesType_code₁₂ _ _ _

/-- The motive at `a` and `rfl`: the type of the minor premise. -/
theorem denotesType_eqMot_refl {l₁ l : Nat} {A a : Tm m} {C₁ C₂ : Tm (m + 2)} (h2 : 2 < N)
    (sA : Interpretation M Γ A A (.sort l₁)) (sa : Interpretation M Γ a a A)
    (sC : Interpretation M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    DenotesType M (C₁.inst2 a (.refl l₁ A a)) p ρ l (eqMot h2 sA sa sC p ρ h (K.refl p)
      (M.C.resEl (K.refl p) (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))
      (M.eq_intro ((M.C.S p).eqv_refl _ _))) := by
  have hs : SubstDenotes (fcases (.refl l₁ A a) (fcases a .var)) ρ
      (pathValuation ρ _ _ (K.refl p) (M.C.resEl (K.refl p) (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))
        (M.eq_intro ((M.C.S p).eqv_refl _ _))) := by
    have r := Related.symm (M.C.resEl_refl_related (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))
    refine fcases ?_ (fcases (denotes_resp_val a ρ (sa.den_el₁ p ρ h _ _) (valueRel_iff.mpr r))
      (fun i => valueRel_symm (valueRel_restrictValue_refl (ρ i))))
    exact ⟨_, _, sA.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ _,
      valueRel_iff.mpr ⟨M.eq_congr r r, M.C.prop_irrel _ _⟩⟩
  exact (denotesType_eqMot h2 sA sa sC p ρ h (K.refl p) _ _).elim fun hl ⟨c, k, cc⟩ =>
    ⟨hl, c, (denotes_subst C₁ _ hs).mpr k, cc⟩

theorem eqMot_codeEq {l₁ l : Nat} {A a : Tm m} {C₁ C₂ : Tm (m + 2)} (h2 : 2 < N)
    (sA : Interpretation M Γ A A (.sort l₁)) (sa : Interpretation M Γ a a A)
    (sC : Interpretation M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {y₀ : (M.C.S p).El (sA.code₁ p ρ h)}
    (pv : (M.C.S p).El (M.eqC _ (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)) y₀)) :
    (M.C.S p).CodeEq (eqMot h2 sA sa sC p ρ h (K.refl p)
      (M.C.resEl (K.refl p) (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))
      (M.eq_intro ((M.C.S p).eqv_refl _ _)))
      (eqMot h2 sA sa sC p ρ h (K.refl p) (M.C.resEl (K.refl p) y₀) (eqAtRefl M pv)) :=
  denotesType_functional (valuationRel_pathValuation ρ _ _ _ _ (M.C.resEl_related _ (Related.of_eqv (M.eq_elim pv))))
    (denotesType_eqMot h2 sA sa sC p ρ h _ _ _) (denotesType_eqMot h2 sA sa sC p ρ h _ _ _)

def eqRecDF (l₁ l : Nat) (_hb₁ : l₁ + 2 < N) (_hb : l + 2 < N) (h2 : 2 < N) {A a : Tm m}
    {C₁ C₂ : Tm (m + 2)} {r₁ r₂ b₁ b₂ p₁ p₂ : Tm m} (sA : Interpretation M Γ A A (.sort l₁))
    (sa : Interpretation M Γ a a A)
    (sC : Interpretation M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
    (sr : Interpretation M Γ r₁ r₂ (C₁.inst2 a (.refl l₁ A a))) (sb : Interpretation M Γ b₁ b₂ A)
    (sp : Interpretation M Γ p₁ p₂ (.eq l₁ A a b₁)) :
    Interpretation M Γ (.eqRec l₁ l A a C₁ r₁ b₁ p₁) (.eqRec l₁ l A a C₂ r₂ b₂ p₂) (C₁.inst2 b₁ p₁) where
  val₁ p ρ h := ⟨l, _, (M.C.S p).cast (eqMot_codeEq h2 sA sa sC p ρ h
    (sp.el₁ p ρ h _ (denotesType_eq_intro (zero_lt_of_two h2) (sA.denotesType_code₁ p ρ h)
      (sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)) (sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))))
    (sr.el₁ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h))⟩
  val₂ p ρ h := ⟨l, _, (M.C.S p).cast (eqMot_codeEq h2 sA sa sC p ρ h
    ((M.C.S p).cast (M.eq_congr (Related.refl _) (sb.el₁_related_el₂ p ρ h _ (sA.denotesType_code₁ p ρ h)))
      (sp.el₂ p ρ h _ (denotesType_eq_intro (zero_lt_of_two h2) (sA.denotesType_code₁ p ρ h)
        (sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)) (sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))))))
    (sr.el₂ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h))⟩
  den₁ p ρ h := ⟨_, _, _, fun hq y e => eqMot h2 sA sa sC p ρ h hq y e, _, _, _,
    sA.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h),
    fun _ hq y e => denotesType_eqMot h2 sA sa sC p ρ h hq y e,
    sr.den_el₁ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h), sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h), sp.den_el₁ p ρ h _ (denotesType_eq_intro (zero_lt_of_two h2) (sA.denotesType_code₁ p ρ h)
      (sa.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))), valueRel_refl _⟩
  den₂ p ρ h := ⟨_, _, _, fun hq y e => eqMot h2 sA sa sC p ρ h hq y e, _, _, _,
    sA.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h),
    fun _ hq y e => denotesType_eqMot₂ h2 sA sa sC p ρ h hq y e,
    sr.den_el₂ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h), sb.den_el₂ p ρ h _ (sA.denotesType_code₁ p ρ h),
    denotes_resp_val _ ρ (sp.den_el₂ p ρ h _ (denotesType_eq_intro (zero_lt_of_two h2) (sA.denotesType_code₁ p ρ h)
      (sa.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))) (valueRel_iff.mpr (Related.cast _ _)), valueRel_refl _⟩
  rel p ρ h := valueRel_iff.mpr (Related.trans (Related.symm (Related.cast _ _))
    (Related.trans (sr.el₁_related_el₂ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h)) (Related.cast _ _)))
  ty p ρ h := denotesType_inst2_eq (sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)) (sp.den_el₁ p ρ h _ (denotesType_eq_intro (zero_lt_of_two h2) (sA.denotesType_code₁ p ρ h)
      (sa.den_el₁ p ρ h _ _) (sb.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))))
    (denotesType_eqMot h2 sA sa sC p ρ h _ _ _)

def eqIota (l₁ l : Nat) (_hb₁ : l₁ + 2 < N) (_hb : l + 2 < N) (h2 : 2 < N) {A a r : Tm m}
    {C : Tm (m + 2)} (sA : Interpretation M Γ A A (.sort l₁)) (sa : Interpretation M Γ a a A)
    (sC : Interpretation M ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C C (.sort l))
    (sr : Interpretation M Γ r r (C.inst2 a (.refl l₁ A a))) :
    Interpretation M Γ (.eqRec l₁ l A a C r a (.refl l₁ A a)) r (C.inst2 a (.refl l₁ A a)) where
  val₁ p ρ h := ⟨l, _, (M.C.S p).cast (eqMot_codeEq h2 sA sa sC p ρ h
    (M.eq_intro ((M.C.S p).eqv_refl _ _)))
    (sr.el₁ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h))⟩
  val₂ p ρ h := ⟨l, _, sr.el₁ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h)⟩
  den₁ p ρ h := ⟨_, _, _, fun hq y e => eqMot h2 sA sa sC p ρ h hq y e, _, _, _,
    sA.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h),
    fun _ hq y e => denotesType_eqMot h2 sA sa sC p ρ h hq y e,
    sr.den_el₁ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h), sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h),
    ⟨_, _, sA.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h), valueRel_refl _⟩, valueRel_refl _⟩
  den₂ p ρ h := sr.den_el₁ p ρ h _ (denotesType_eqMot_refl h2 sA sa sC p ρ h)
  rel _ _ _ := valueRel_iff.mpr (Related.symm (Related.cast _ _))
  ty p ρ h := denotesType_resp_code (denotesType_eqMot_refl h2 sA sa sC p ρ h) (eqMot_codeEq h2 sA sa sC p ρ h _)

/-- `let`: the value of `let x : A := v; b` is the value of `b` at the valuation extended by the
value of `v` (`ζ`). -/
def zeta (_l₁ _l₂ : Nat) {A v r : Tm m} {b : Tm (m + 1)} (sv : Interpretation M Γ v v A)
    (sb : Interpretation M Γ (b.inst v) (b.inst v) r) : Interpretation M Γ (.letE A v b) (b.inst v) r where
  val₁ p ρ h := sb.val₁ p ρ h
  val₂ p ρ h := sb.val₁ p ρ h
  den₁ p ρ h := ⟨sv.val₁ p ρ h, sv.den₁ p ρ h, (denotes_inst b v ρ (sv.den₁ p ρ h)).mp (sb.den₁ p ρ h)⟩
  den₂ p ρ h := sb.den₁ p ρ h
  rel _ _ _ := valueRel_refl _
  ty p ρ h := sb.ty p ρ h

/-- `η`: `λ x. f x ≡ f`. The abstraction denotes the abstraction of the application of the
value of `f` (a Kripke dependent function), which is related to that value by extensionality. -/
def eta (l₁ : Nat) (h₁ : l₁ + 2 < N) (h₂ : 0 + 2 < N) {A f : Tm m} {B : Tm (m + 1)}
    (sA : Interpretation M Γ A A (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B (.sort 0))
    (sf : Interpretation M Γ f f (.pi l₁ 0 A B)) :
    Interpretation M Γ (.lam l₁ 0 A B (.app l₁ 0 A.wk (B.ren (Tm.liftR Fin.succ)) f.wk (.var fz))) f
      (.pi l₁ 0 A B) where
  val₁ p ρ h := ⟨TypeTheory.imax l₁ 0, piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h,
    lamFamily M (le_of_add2 h₁) (le_of_add2 h₂) (appProp M (le_of_add2 h₁) (le_of_add2 h₂) (sf.el₁ p ρ h _ (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂))))⟩
  val₂ p ρ h := ⟨TypeTheory.imax l₁ 0, piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h,
    sf.el₁ p ρ h _ (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂))⟩
  den₁ p ρ h := by
    refine ⟨le_of_add2 h₁, le_of_add2 h₂, _, _, _, sA.denotesType_code₁ p ρ h,
      fun _ hq y => sB.denotesType_fam₁ p ρ h _ _ hq y, fun q hq y => ?_, valueRel_refl _⟩
    have hF := sf.den_el₁ p ρ h _
      (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂))
    refine ⟨le_of_add2 h₁, le_of_add2 h₂, M.C.resU hq (sA.code₁ p ρ h),
      (sB.fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h)).res hq,
      (M.C.S q).cast (res_piFamily hq _ _) (M.C.resEl hq
        (sf.el₁ p ρ h _ (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂)))), y,
      (denotesType_wk A (restrictValuation hq ρ) _).mpr (denotesType_res hq (sA.denotesType_code₁ p ρ h)),
      fun q' hq' y'' => ?_,
      (denotes_wk f (restrictValuation hq ρ) _).mpr (denotes_resp_val f _ (denotes_res f hF hq)
        (valueRel_iff.mpr (Related.cast _ _))),
      valueRel_refl _, ?_⟩
    · obtain ⟨hl, a, k, c⟩ := sB.denotesType_fam₁ p ρ h _ (sA.denotesType_code₁ p ρ h) (K.trans hq' hq)
        ((M.C.S q').cast (M.C.resU_trans hq hq' _) y'')
      refine ⟨hl, a, (denotes_ren B (Tm.liftR Fin.succ) ?_).mpr k, c⟩
      refine fcases ?_ (fun j => ?_)
      · exact valueRel_iff.mpr (Related.cast _ _)
      · exact valueRel_restrictValue_trans hq hq' (ρ j)
    · exact valueRel_iff.mpr (Related.trans (appFamily_res hq _ _ _ (K.refl q) (atRefl M y))
        ⟨_, (appProp M _ _ _).resp _ (Related.eqv (Related.symm (Related.trans (Related.cast _ _) (Related.cast _ _))))⟩)
  den₂ p ρ h := sf.den_el₁ p ρ h _ (denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂))
  rel _ _ _ := valueRel_iff.mpr (Related.of_eqv (piProp_eqv _ _ _ _))
  ty p ρ h := denotesType_piCode (le_of_add2 h₁) (le_of_add2 h₂) sA sB p ρ h (imax_lt_of_add2 h₁ h₂)

/-! ## Application, `β` and `η` at a codomain level equal to `0` -/

/-- `appDF` at a codomain level `l₂` equal to `0`. -/
def appDFK (l₁ l₂ : Nat) (e : l₂ = 0) {A : Tm m} {B : Tm (m + 1)} {f₁ f₂ a₁ a₂ : Tm m}
    (h₁ : l₁ + 2 < N) (h₂ : 0 + 2 < N) (sA : Interpretation M Γ A A (.sort l₁))
    (sB : Interpretation M (Γ.snoc A) B B (.sort l₂)) (sf : Interpretation M Γ f₁ f₂ (.pi l₁ l₂ A B))
    (sa : Interpretation M Γ a₁ a₂ A) :
    Interpretation M Γ (.app l₁ l₂ A B f₁ a₁) (.app l₁ l₂ A B f₂ a₂) (B.inst a₁) := by
  subst e
  exact appDF l₁ h₁ h₂ sA sB sf sa

/-- `beta` at a codomain level `l₂` equal to `0`. -/
def betaK (l₁ l₂ : Nat) (e : l₂ = 0) {A a : Tm m} {B b : Tm (m + 1)} (h₁ : l₁ + 2 < N)
    (h₂ : 0 + 2 < N) (sA : Interpretation M Γ A A (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B (.sort l₂))
    (sb : Interpretation M (Γ.snoc A) b b B) (sa : Interpretation M Γ a a A) :
    Interpretation M Γ (.app l₁ l₂ A B (.lam l₁ l₂ A B b) a) (b.inst a) (B.inst a) := by
  subst e
  exact beta l₁ h₁ h₂ sA sB sb sa

/-- `eta` at a codomain level `l₂` equal to `0`. -/
def etaK (l₁ l₂ : Nat) (e : l₂ = 0) (h₁ : l₁ + 2 < N) (h₂ : 0 + 2 < N) {A f : Tm m}
    {B : Tm (m + 1)} (sA : Interpretation M Γ A A (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B (.sort l₂))
    (sf : Interpretation M Γ f f (.pi l₁ l₂ A B)) :
    Interpretation M Γ (.lam l₁ l₂ A B (.app l₁ l₂ A.wk (B.ren (Tm.liftR Fin.succ)) f.wk (.var fz))) f
      (.pi l₁ l₂ A B) := by
  subst e
  exact eta l₁ h₁ h₂ sA sB sf

/-! ## Sums and the unit type -/

theorem denotesType_sum1 {A B : Tm m} {p : K.P} {ρ : Valuation M p m} {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N)
    {A₀ B₀ : (M.C.S p).U l}
    (hA : DenotesType M A p ρ l A₀) (hB : DenotesType M B p ρ l B₀) :
    DenotesType M (.sum l A B) p ρ l (M.sumCode h₀ (le_of_add2 hb) A₀ B₀) :=
  ⟨lt_of_add2 hb, _, ⟨h₀, le_of_add2 hb, lt_of_add2 hb, A₀, B₀, hA, hB, valueRel_refl _⟩, M.univOut_in (lt_of_add2 hb) _⟩

theorem denotesType_unit1 {p : K.P} {ρ : Valuation M p m} {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) :
    DenotesType M (.unit l) p ρ l (M.unitCode p h₀ (le_of_add2 hb)) :=
  ⟨lt_of_add2 hb, _, ⟨h₀, le_of_add2 hb, lt_of_add2 hb, valueRel_refl _⟩, M.univOut_in (lt_of_add2 hb) _⟩

def sumDF {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) {A₁ A₂ B₁ B₂ : Tm m} (sA : Interpretation M Γ A₁ A₂ (.sort l))
    (sB : Interpretation M Γ B₁ B₂ (.sort l)) : Interpretation M Γ (.sum l A₁ B₁) (.sum l A₂ B₂) (.sort l) where
  val₁ p ρ h := ⟨l + 1, M.univ p l (lt_of_add2 hb),
    M.univIn (lt_of_add2 hb) (M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h))⟩
  val₂ p ρ h := ⟨l + 1, M.univ p l (lt_of_add2 hb),
    M.univIn (lt_of_add2 hb) (M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h))⟩
  den₁ p ρ h := ⟨h₀, le_of_add2 hb, lt_of_add2 hb, _, _, sA.denotesType_code₁ p ρ h, sB.denotesType_code₁ p ρ h, valueRel_refl _⟩
  den₂ p ρ h := ⟨h₀, le_of_add2 hb, lt_of_add2 hb, _, _, sA.denotesType_code₁₂ p ρ h, sB.denotesType_code₁₂ p ρ h,
    valueRel_refl _⟩
  rel _ _ _ := valueRel_refl _
  ty p ρ _ := denotesType_sort_intro l p ρ (lt_of_add2 hb) (succ_lt_of_add2 hb)

def inlDF {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) {A₁ A₂ B₁ B₂ a₁ a₂ : Tm m} (sA : Interpretation M Γ A₁ A₂ (.sort l))
    (sB : Interpretation M Γ B₁ B₂ (.sort l)) (sa : Interpretation M Γ a₁ a₂ A₁) :
    Interpretation M Γ (.inl l A₁ B₁ a₁) (.inl l A₂ B₂ a₂) (.sum l A₁ B₁) where
  val₁ p ρ h := ⟨l, M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h),
    M.inlEl (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))⟩
  val₂ p ρ h := ⟨l, M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h),
    M.inlEl (sa.el₂ p ρ h _ (sA.denotesType_code₁ p ρ h))⟩
  den₁ p ρ h := ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁ p ρ h, sB.denotesType_code₁ p ρ h,
    sa.den_el₁ p ρ h _ _, valueRel_refl _⟩
  den₂ p ρ h := ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁₂ p ρ h, sB.denotesType_code₁₂ p ρ h,
    sa.den_el₂ p ρ h _ (sA.denotesType_code₁ p ρ h), valueRel_refl _⟩
  rel p ρ h := valueRel_iff.mpr (inl_related ((M.C.S p).codeEq_refl _) ((M.C.S p).codeEq_refl _)
    (sa.el₁_related_el₂ p ρ h _ _))
  ty p ρ h := denotesType_sum1 h₀ hb (sA.denotesType_code₁ p ρ h) (sB.denotesType_code₁ p ρ h)

def inrDF {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) {A₁ A₂ B₁ B₂ b₁ b₂ : Tm m} (sA : Interpretation M Γ A₁ A₂ (.sort l))
    (sB : Interpretation M Γ B₁ B₂ (.sort l)) (sb : Interpretation M Γ b₁ b₂ B₁) :
    Interpretation M Γ (.inr l A₁ B₁ b₁) (.inr l A₂ B₂ b₂) (.sum l A₁ B₁) where
  val₁ p ρ h := ⟨l, M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h),
    M.inrEl (sb.el₁ p ρ h _ (sB.denotesType_code₁ p ρ h))⟩
  val₂ p ρ h := ⟨l, M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h),
    M.inrEl (sb.el₂ p ρ h _ (sB.denotesType_code₁ p ρ h))⟩
  den₁ p ρ h := ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁ p ρ h, sB.denotesType_code₁ p ρ h,
    sb.den_el₁ p ρ h _ _, valueRel_refl _⟩
  den₂ p ρ h := ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁₂ p ρ h, sB.denotesType_code₁₂ p ρ h,
    sb.den_el₂ p ρ h _ (sB.denotesType_code₁ p ρ h), valueRel_refl _⟩
  rel p ρ h := valueRel_iff.mpr (inr_related ((M.C.S p).codeEq_refl _) ((M.C.S p).codeEq_refl _)
    (sb.el₁_related_el₂ p ρ h _ _))
  ty p ρ h := denotesType_sum1 h₀ hb (sA.denotesType_code₁ p ρ h) (sB.denotesType_code₁ p ρ h)

def unitDF {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) : Interpretation M Γ (.unit l) (.unit l) (.sort l) where
  val₁ p _ _ := ⟨l + 1, M.univ p l (lt_of_add2 hb), M.univIn (lt_of_add2 hb) (M.unitCode p h₀ (le_of_add2 hb))⟩
  val₂ p _ _ := ⟨l + 1, M.univ p l (lt_of_add2 hb), M.univIn (lt_of_add2 hb) (M.unitCode p h₀ (le_of_add2 hb))⟩
  den₁ _ _ _ := ⟨h₀, le_of_add2 hb, lt_of_add2 hb, valueRel_refl _⟩
  den₂ _ _ _ := ⟨h₀, le_of_add2 hb, lt_of_add2 hb, valueRel_refl _⟩
  rel _ _ _ := valueRel_refl _
  ty p ρ _ := denotesType_sort_intro l p ρ (lt_of_add2 hb) (succ_lt_of_add2 hb)

def starDF {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) : Interpretation M Γ (.star l) (.star l) (.unit l) where
  val₁ p _ _ := ⟨l, M.unitCode p h₀ (le_of_add2 hb), M.starEl p h₀ (le_of_add2 hb)⟩
  val₂ p _ _ := ⟨l, M.unitCode p h₀ (le_of_add2 hb), M.starEl p h₀ (le_of_add2 hb)⟩
  den₁ _ _ _ := ⟨h₀, le_of_add2 hb, valueRel_refl _⟩
  den₂ _ _ _ := ⟨h₀, le_of_add2 hb, valueRel_refl _⟩
  rel _ _ _ := valueRel_refl _
  ty _ _ _ := denotesType_unit1 h₀ hb

def unitEta {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) {e : Tm m} (se : Interpretation M Γ e e (.unit l)) :
    Interpretation M Γ e (.star l) (.unit l) where
  val₁ p ρ h := ⟨l, M.unitCode p h₀ (le_of_add2 hb), se.el₁ p ρ h _ (denotesType_unit1 h₀ hb)⟩
  val₂ p _ _ := ⟨l, M.unitCode p h₀ (le_of_add2 hb), M.starEl p h₀ (le_of_add2 hb)⟩
  den₁ p ρ h := se.den_el₁ p ρ h _ (denotesType_unit1 h₀ hb)
  den₂ _ _ _ := ⟨h₀, le_of_add2 hb, valueRel_refl _⟩
  rel _ _ _ := valueRel_iff.mpr (Related.of_eqv (M.unitCode_eqv _ _ _ _))
  ty _ _ _ := denotesType_unit1 h₀ hb

section KSumRec

variable {l' : Nat} {A B : Tm m} {C₁ C₂ c₁ c₁' c₂ c₂' : Tm (m + 1)} {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N)
  (sA : Interpretation M Γ A A (.sort l)) (sB : Interpretation M Γ B B (.sort l))
  (sC : Interpretation M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
  (sc₁ : Interpretation M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁))
  (sc₂ : Interpretation M (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁))

include h₀ hb in
theorem denotesType_sumS (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    DenotesType M (.sum l A B) p ρ l (M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h)) :=
  denotesType_sum1 h₀ hb (sA.denotesType_code₁ p ρ h) (sB.denotesType_code₁ p ρ h)

/-- The motive, as a Kripke family over the sum. -/
def sumFamK (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    KripkeFamily M.C (M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h)) l' :=
  sC.fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h)

theorem denotesType_brKq₁ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h))) :
    DenotesType M (Tm.instInl l A B C₁) q (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩) l'
      ((sumFamK h₀ hb sA sB sC p ρ h).fam hq (M.inlR (B := sB.code₁ p ρ h) hq y)) := by
  have hs : SubstDenotes (fcases (.inl l A.wk B.wk (.var fz)) (fun i => .var i.succ))
      (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩)
      (extendValuation (restrictValuation hq ρ) ⟨l, M.sumCode h₀ (le_of_add2 hb) (M.C.resU hq (sA.code₁ p ρ h))
        (M.C.resU hq (sB.code₁ p ρ h)), M.inlEl y⟩) :=
    fcases ⟨h₀, le_of_add2 hb, _, _, y, (denotesType_wk A _ _).mpr (denotesType_res hq (sA.denotesType_code₁ p ρ h)),
      (denotesType_wk B _ _).mpr (denotesType_res hq (sB.denotesType_code₁ p ρ h)), valueRel_refl _, valueRel_refl _⟩
      (fun j => valueRel_refl _)
  obtain ⟨hl, a, k, c⟩ := denotesType_resp_env (valuationRel_extendValuation (valuationRel_refl _)
    (valueRel_iff.mpr (Related.symm (Related.cast _ _))))
    (sC.denotesType_fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h) hq (M.inlR hq y))
  exact ⟨hl, a, (denotes_subst C₁ _ hs).mpr k, c⟩

theorem denotesType_brKq₂ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq (sB.code₁ p ρ h))) :
    DenotesType M (Tm.instInr l A B C₁) q (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩) l'
      ((sumFamK h₀ hb sA sB sC p ρ h).fam hq (M.inrR (A := sA.code₁ p ρ h) hq y)) := by
  have hs : SubstDenotes (fcases (.inr l A.wk B.wk (.var fz)) (fun i => .var i.succ))
      (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩)
      (extendValuation (restrictValuation hq ρ) ⟨l, M.sumCode h₀ (le_of_add2 hb) (M.C.resU hq (sA.code₁ p ρ h))
        (M.C.resU hq (sB.code₁ p ρ h)), M.inrEl y⟩) :=
    fcases ⟨h₀, le_of_add2 hb, _, _, y, (denotesType_wk A _ _).mpr (denotesType_res hq (sA.denotesType_code₁ p ρ h)),
      (denotesType_wk B _ _).mpr (denotesType_res hq (sB.denotesType_code₁ p ρ h)), valueRel_refl _, valueRel_refl _⟩
      (fun j => valueRel_refl _)
  obtain ⟨hl, a, k, c⟩ := denotesType_resp_env (valuationRel_extendValuation (valuationRel_refl _)
    (valueRel_iff.mpr (Related.symm (Related.cast _ _))))
    (sC.denotesType_fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h) hq (M.inrR hq y))
  exact ⟨hl, a, (denotes_subst C₁ _ hs).mpr k, c⟩

theorem valid_brKq₁ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq (sA.code₁ p ρ h))) :
    Valid M (Γ.snoc A) q (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩) :=
  valid_ext (valid_res hq h) (denotesType_res hq (sA.denotesType_code₁ p ρ h))

theorem valid_brKq₂ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq (sB.code₁ p ρ h))) :
    Valid M (Γ.snoc B) q (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩) :=
  valid_ext (valid_res hq h) (denotesType_res hq (sB.denotesType_code₁ p ρ h))

/-- The data of the case analysis of the first side. -/
def sumData₁ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    SheafModel.SumRecData M (sumFamK h₀ hb sA sB sC p ρ h) where
  f₁ hq y := sc₁.el₁ _ _ (valid_brKq₁ sA p ρ h hq y) _ (denotesType_brKq₁ h₀ hb sA sB sC p ρ h hq y)
  f₂ hq y := sc₂.el₁ _ _ (valid_brKq₂ sB p ρ h hq y) _ (denotesType_brKq₂ h₀ hb sA sB sC p ρ h hq y)
  f₁_nat {q t} hq h' y y' r := valueRel_iff.mp (denotes_functional c₁
    (ρ := restrictValuation h' (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩)) (ρ' := extendValuation (restrictValuation (K.trans h' hq) ρ) ⟨l, _, y'⟩)
    (fcases (valueRel_iff.mpr r) (fun i => valueRel_restrictValue_trans hq h' (ρ i)))
    (denotes_res c₁ (sc₁.den_el₁ q _ (valid_brKq₁ sA p ρ h hq y) _
      (denotesType_brKq₁ h₀ hb sA sB sC p ρ h hq y)) h')
    (sc₁.den_el₁ t _ (valid_brKq₁ sA p ρ h _ y') _ (denotesType_brKq₁ h₀ hb sA sB sC p ρ h _ y')))
  f₂_nat {q t} hq h' y y' r := valueRel_iff.mp (denotes_functional c₂
    (ρ := restrictValuation h' (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩)) (ρ' := extendValuation (restrictValuation (K.trans h' hq) ρ) ⟨l, _, y'⟩)
    (fcases (valueRel_iff.mpr r) (fun i => valueRel_restrictValue_trans hq h' (ρ i)))
    (denotes_res c₂ (sc₂.den_el₁ q _ (valid_brKq₂ sB p ρ h hq y) _
      (denotesType_brKq₂ h₀ hb sA sB sC p ρ h hq y)) h')
    (sc₂.den_el₁ t _ (valid_brKq₂ sB p ρ h _ y') _ (denotesType_brKq₂ h₀ hb sA sB sC p ρ h _ y')))

/-- The data of the case analysis of the second side. -/
def sumData₂ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) :
    SheafModel.SumRecData M (sumFamK h₀ hb sA sB sC p ρ h) where
  f₁ hq y := sc₁.el₂ _ _ (valid_brKq₁ sA p ρ h hq y) _ (denotesType_brKq₁ h₀ hb sA sB sC p ρ h hq y)
  f₂ hq y := sc₂.el₂ _ _ (valid_brKq₂ sB p ρ h hq y) _ (denotesType_brKq₂ h₀ hb sA sB sC p ρ h hq y)
  f₁_nat {q t} hq h' y y' r := valueRel_iff.mp (denotes_functional c₁'
    (ρ := restrictValuation h' (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩)) (ρ' := extendValuation (restrictValuation (K.trans h' hq) ρ) ⟨l, _, y'⟩)
    (fcases (valueRel_iff.mpr r) (fun i => valueRel_restrictValue_trans hq h' (ρ i)))
    (denotes_res c₁' (sc₁.den_el₂ q _ (valid_brKq₁ sA p ρ h hq y) _
      (denotesType_brKq₁ h₀ hb sA sB sC p ρ h hq y)) h')
    (sc₁.den_el₂ t _ (valid_brKq₁ sA p ρ h _ y') _ (denotesType_brKq₁ h₀ hb sA sB sC p ρ h _ y')))
  f₂_nat {q t} hq h' y y' r := valueRel_iff.mp (denotes_functional c₂'
    (ρ := restrictValuation h' (extendValuation (restrictValuation hq ρ) ⟨l, _, y⟩)) (ρ' := extendValuation (restrictValuation (K.trans h' hq) ρ) ⟨l, _, y'⟩)
    (fcases (valueRel_iff.mpr r) (fun i => valueRel_restrictValue_trans hq h' (ρ i)))
    (denotes_res c₂' (sc₂.den_el₂ q _ (valid_brKq₂ sB p ρ h hq y) _
      (denotesType_brKq₂ h₀ hb sA sB sC p ρ h hq y)) h')
    (sc₂.den_el₂ t _ (valid_brKq₂ sB p ρ h _ y') _ (denotesType_brKq₂ h₀ hb sA sB sC p ρ h _ y')))

theorem denotesType_brK₁ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) (y : (M.C.S p).El (sA.code₁ p ρ h)) :
    DenotesType M (Tm.instInl l A B C₁) p (extendValuation ρ ⟨l, _, y⟩) l'
      ((sumFamK h₀ hb sA sB sC p ρ h).fam (K.refl p) (atRefl M (M.inlEl (h₁ := h₀) (h := le_of_add2 hb) (B := sB.code₁ p ρ h) y))) := by
  have hs : SubstDenotes (fcases (.inl l A.wk B.wk (.var fz)) (fun i => .var i.succ)) (extendValuation ρ ⟨l, _, y⟩)
      (extendValuation ρ ⟨l, M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h), M.inlEl y⟩) :=
    fcases ⟨h₀, le_of_add2 hb, _, _, y, (denotesType_wk A ρ _).mpr (sA.denotesType_code₁ p ρ h),
      (denotesType_wk B ρ _).mpr (sB.denotesType_code₁ p ρ h), valueRel_refl _, valueRel_refl _⟩
      (fun j => valueRel_refl (ρ j))
  obtain ⟨hl, a, k, c⟩ := denotesType_resp_env (valuationRel_extendAt_refl _)
    (sC.denotesType_fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h) (K.refl p) (atRefl M (M.inlEl y)))
  exact ⟨hl, a, (denotes_subst C₁ _ hs).mpr k, c⟩

theorem denotesType_brK₂ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) (y : (M.C.S p).El (sB.code₁ p ρ h)) :
    DenotesType M (Tm.instInr l A B C₁) p (extendValuation ρ ⟨l, _, y⟩) l'
      ((sumFamK h₀ hb sA sB sC p ρ h).fam (K.refl p) (atRefl M (M.inrEl (h₁ := h₀) (h := le_of_add2 hb) (A := sA.code₁ p ρ h) y))) := by
  have hs : SubstDenotes (fcases (.inr l A.wk B.wk (.var fz)) (fun i => .var i.succ)) (extendValuation ρ ⟨l, _, y⟩)
      (extendValuation ρ ⟨l, M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h), M.inrEl y⟩) :=
    fcases ⟨h₀, le_of_add2 hb, _, _, y, (denotesType_wk A ρ _).mpr (sA.denotesType_code₁ p ρ h),
      (denotesType_wk B ρ _).mpr (sB.denotesType_code₁ p ρ h), valueRel_refl _, valueRel_refl _⟩
      (fun j => valueRel_refl (ρ j))
  obtain ⟨hl, a, k, c⟩ := denotesType_resp_env (valuationRel_extendAt_refl _)
    (sC.denotesType_fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h) (K.refl p) (atRefl M (M.inrEl y)))
  exact ⟨hl, a, (denotes_subst C₁ _ hs).mpr k, c⟩

def brK₁ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) (y : (M.C.S p).El (sA.code₁ p ρ h)) :=
  sc₁.el₁ p (extendValuation ρ ⟨l, _, y⟩) (valid_ext h (sA.denotesType_code₁ p ρ h)) _ (denotesType_brK₁ h₀ hb sA sB sC p ρ h y)

def brK₂ (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ) (y : (M.C.S p).El (sB.code₁ p ρ h)) :=
  sc₂.el₁ p (extendValuation ρ ⟨l, _, y⟩) (valid_ext h (sB.denotesType_code₁ p ρ h)) _ (denotesType_brK₂ h₀ hb sA sB sC p ρ h y)

/-- The first side of a case analysis at the element `s` of the sum. -/
theorem den_sumRecK₁ {e : Tm m} (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (s : (M.C.S p).El (M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h))) (he : Denotes M e p ρ l _ s) :
    Denotes M (.sumRec l l' A B C₁ c₁ c₂ e) p ρ l' _
      (M.localSumRec (sumData₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h) s) :=
  ⟨h₀, le_of_add2 hb, _, _, _, (M.C.S p).codeEq_refl _, sumFamK h₀ hb sA sB sC p ρ h, s, sA.denotesType_code₁ p ρ h,
    sB.denotesType_code₁ p ρ h, fun _ hq y => sC.denotesType_fam₁ p ρ h _ _ hq y, he, _,
    fun q hq y hy => denotes_resp_val c₁ _ (sc₁.den_el₁ q _ (valid_brKq₁ sA p ρ h hq y) _
      (denotesType_brKq₁ h₀ hb sA sB sC p ρ h hq y)) (valueRel_iff.mpr (Related.symm (M.localSumRec_at_inl _ s hq y hy))),
    fun q hq y hy => denotes_resp_val c₂ _ (sc₂.den_el₁ q _ (valid_brKq₂ sB p ρ h hq y) _
      (denotesType_brKq₂ h₀ hb sA sB sC p ρ h hq y)) (valueRel_iff.mpr (Related.symm (M.localSumRec_at_inr _ s hq y hy))),
    valueRel_refl _⟩

theorem den_sumRecK₂ {e : Tm m} (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    (s : (M.C.S p).El (M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h))) (he : Denotes M e p ρ l _ s) :
    Denotes M (.sumRec l l' A B C₂ c₁' c₂' e) p ρ l' _
      (M.localSumRec (sumData₂ h₀ hb sA sB sC sc₁ sc₂ p ρ h) s) :=
  ⟨h₀, le_of_add2 hb, _, _, _, (M.C.S p).codeEq_refl _, sumFamK h₀ hb sA sB sC p ρ h, s, sA.denotesType_code₁ p ρ h,
    sB.denotesType_code₁ p ρ h, fun _ hq y => sC.denotesType_fam₁₂ p ρ h _ _ hq y, he, _,
    fun q hq y hy => denotes_resp_val c₁' _ (sc₁.den_el₂ q _ (valid_brKq₁ sA p ρ h hq y) _
      (denotesType_brKq₁ h₀ hb sA sB sC p ρ h hq y)) (valueRel_iff.mpr (Related.symm (M.localSumRec_at_inl _ s hq y hy))),
    fun q hq y hy => denotes_resp_val c₂' _ (sc₂.den_el₂ q _ (valid_brKq₂ sB p ρ h hq y) _
      (denotesType_brKq₂ h₀ hb sA sB sC p ρ h hq y)) (valueRel_iff.mpr (Related.symm (M.localSumRec_at_inr _ s hq y hy))),
    valueRel_refl _⟩

/-- The two sides at related elements of the sum. -/
theorem valueRel_sumRecK (p : K.P) (ρ : Valuation M p m) (h : Valid M Γ p ρ)
    {s s' : (M.C.S p).El (M.sumCode h₀ (le_of_add2 hb) (sA.code₁ p ρ h) (sB.code₁ p ρ h))}
    (rs : Related (M.C.S p) s s') :
    ValueRel M ⟨l', _, M.localSumRec (sumData₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h) s⟩
      ⟨l', _, M.localSumRec (sumData₂ h₀ hb sA sB sC sc₁ sc₂ p ρ h) s'⟩ := by
  have c : (M.C.S p).CodeEq ((sumFamK h₀ hb sA sB sC p ρ h).at s)
      ((sumFamK h₀ hb sA sB sC p ρ h).at s') :=
    (sumFamK h₀ hb sA sB sC p ρ h).resp _ ((M.C.S p).cast_eqv _ (Related.eqv rs))
  refine valueRel_iff.mpr (Related.trans (Related.cast c _) (Related.of_eqv (M.separated _ (M.cov.dense (M.sumCase s).1)
    _ _ ?_)))
  intro q hq hm
  refine hm.elim fun mq => ?_
  have r0 : Related (M.C.S q) (M.C.resEl hq s') (M.C.resEl hq s) := M.C.resEl_related hq (Related.symm rs)
  rcases (M.sumCase s).2 q hq mq with ⟨y, ey⟩ | ⟨y, ey⟩
  · exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast c _))) (Related.trans
      (M.localSumRec_at_inl _ s hq y ey) (Related.trans (sc₁.el₁_related_el₂ q _ (valid_brKq₁ sA p ρ h hq y) _
        (denotesType_brKq₁ h₀ hb sA sB sC p ρ h hq y))
        (Related.symm (M.localSumRec_at_inl _ s' hq y (Related.trans r0 ey))))))
  · exact Related.eqv (Related.trans (M.C.resEl_related hq (Related.symm (Related.cast c _))) (Related.trans
      (M.localSumRec_at_inr _ s hq y ey) (Related.trans (sc₂.el₁_related_el₂ q _ (valid_brKq₂ sB p ρ h hq y) _
        (denotesType_brKq₂ h₀ hb sA sB sC p ρ h hq y))
        (Related.symm (M.localSumRec_at_inr _ s' hq y (Related.trans r0 ey))))))

end KSumRec

def sumRecDF (l' : Nat) {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) {A B e₁ e₂ : Tm m} {C₁ C₂ c₁ c₁' c₂ c₂' : Tm (m + 1)}
    (sA : Interpretation M Γ A A (.sort l)) (sB : Interpretation M Γ B B (.sort l))
    (sC : Interpretation M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
    (sc₁ : Interpretation M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁))
    (sc₂ : Interpretation M (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁)) (se : Interpretation M Γ e₁ e₂ (.sum l A B)) :
    Interpretation M Γ (.sumRec l l' A B C₁ c₁ c₂ e₁) (.sumRec l l' A B C₂ c₁' c₂' e₂) (C₁.inst e₁) where
  val₁ p ρ h := ⟨l', _, M.localSumRec (sumData₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h)
    (se.el₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h))⟩
  val₂ p ρ h := ⟨l', _, M.localSumRec (sumData₂ h₀ hb sA sB sC sc₁ sc₂ p ρ h)
    (se.el₂ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h))⟩
  den₁ p ρ h := den_sumRecK₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h _ (se.den_el₁ p ρ h _ _)
  den₂ p ρ h := den_sumRecK₂ h₀ hb sA sB sC sc₁ sc₂ p ρ h _ (se.den_el₂ p ρ h _ _)
  rel p ρ h := valueRel_sumRecK h₀ hb sA sB sC sc₁ sc₂ p ρ h (se.el₁_related_el₂ p ρ h _ _)
  ty p ρ h := (denotesType_inst C₁ e₁ ρ (v := ⟨l, _, se.el₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h)⟩)
    (se.den_el₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h))).mpr (denotesType_resp_env (valuationRel_extendAt_refl _)
      (sC.denotesType_fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h) (K.refl p) _))

def iotaInl (l' : Nat) {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) {A B a : Tm m} {C c₁ c₂ : Tm (m + 1)}
    (sA : Interpretation M Γ A A (.sort l)) (sB : Interpretation M Γ B B (.sort l))
    (sC : Interpretation M (Γ.snoc (.sum l A B)) C C (.sort l'))
    (sc₁ : Interpretation M (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
    (sc₂ : Interpretation M (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (sa : Interpretation M Γ a a A) :
    Interpretation M Γ (.sumRec l l' A B C c₁ c₂ (.inl l A B a)) (c₁.inst a) (C.inst (.inl l A B a)) where
  val₁ p ρ h := ⟨l', _, M.localSumRec (sumData₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h)
    (M.inlEl (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)))⟩
  val₂ p ρ h := ⟨l', _, brK₁ h₀ hb sA sB sC sc₁ p ρ h (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))⟩
  den₁ p ρ h := den_sumRecK₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h _
    ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁ p ρ h, sB.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ _, valueRel_refl _⟩
  den₂ p ρ h := (denotes_inst c₁ a ρ (v := ⟨l, _, sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h)⟩)
    (sa.den_el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))).mpr (sc₁.den_el₁ _ _
      (valid_ext h (sA.denotesType_code₁ p ρ h)) _ (denotesType_brK₁ h₀ hb sA sB sC p ρ h _))
  rel p ρ h := by
    exact valueRel_iff.mpr (Related.trans (M.localSumRec_inl _ _) (valueRel_iff.mp (denotes_functional c₁
      (valuationRel_extendAt_refl _) (sc₁.den_el₁ p _ (valid_brKq₁ sA p ρ h (K.refl p) _) _
        (denotesType_brKq₁ h₀ hb sA sB sC p ρ h (K.refl p) _))
      (sc₁.den_el₁ p _ (valid_ext h (sA.denotesType_code₁ p ρ h)) _ (denotesType_brK₁ h₀ hb sA sB sC p ρ h _)))))
  ty p ρ h := (denotesType_inst C (.inl l A B a) ρ
    (v := ⟨l, _, M.inlEl (h₁ := h₀) (h := le_of_add2 hb) (B := sB.code₁ p ρ h) (sa.el₁ p ρ h _ (sA.denotesType_code₁ p ρ h))⟩)
    ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁ p ρ h, sB.denotesType_code₁ p ρ h, sa.den_el₁ p ρ h _ _,
      valueRel_refl _⟩).mpr (denotesType_resp_env (valuationRel_extendAt_refl _)
      (sC.denotesType_fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h) (K.refl p) _))

def iotaInr (l' : Nat) {l : Nat} (h₀ : 1 ≤ l) (hb : l + 2 < N) {A B b : Tm m} {C c₁ c₂ : Tm (m + 1)}
    (sA : Interpretation M Γ A A (.sort l)) (sB : Interpretation M Γ B B (.sort l))
    (sC : Interpretation M (Γ.snoc (.sum l A B)) C C (.sort l'))
    (sc₁ : Interpretation M (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
    (sc₂ : Interpretation M (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (sb : Interpretation M Γ b b B) :
    Interpretation M Γ (.sumRec l l' A B C c₁ c₂ (.inr l A B b)) (c₂.inst b) (C.inst (.inr l A B b)) where
  val₁ p ρ h := ⟨l', _, M.localSumRec (sumData₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h)
    (M.inrEl (sb.el₁ p ρ h _ (sB.denotesType_code₁ p ρ h)))⟩
  val₂ p ρ h := ⟨l', _, brK₂ h₀ hb sA sB sC sc₂ p ρ h (sb.el₁ p ρ h _ (sB.denotesType_code₁ p ρ h))⟩
  den₁ p ρ h := den_sumRecK₁ h₀ hb sA sB sC sc₁ sc₂ p ρ h _
    ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁ p ρ h, sB.denotesType_code₁ p ρ h, sb.den_el₁ p ρ h _ _, valueRel_refl _⟩
  den₂ p ρ h := (denotes_inst c₂ b ρ (v := ⟨l, _, sb.el₁ p ρ h _ (sB.denotesType_code₁ p ρ h)⟩)
    (sb.den_el₁ p ρ h _ (sB.denotesType_code₁ p ρ h))).mpr (sc₂.den_el₁ _ _
      (valid_ext h (sB.denotesType_code₁ p ρ h)) _ (denotesType_brK₂ h₀ hb sA sB sC p ρ h _))
  rel p ρ h := by
    exact valueRel_iff.mpr (Related.trans (M.localSumRec_inr _ _) (valueRel_iff.mp (denotes_functional c₂
      (valuationRel_extendAt_refl _) (sc₂.den_el₁ p _ (valid_brKq₂ sB p ρ h (K.refl p) _) _
        (denotesType_brKq₂ h₀ hb sA sB sC p ρ h (K.refl p) _))
      (sc₂.den_el₁ p _ (valid_ext h (sB.denotesType_code₁ p ρ h)) _ (denotesType_brK₂ h₀ hb sA sB sC p ρ h _)))))
  ty p ρ h := (denotesType_inst C (.inr l A B b) ρ
    (v := ⟨l, _, M.inrEl (h₁ := h₀) (h := le_of_add2 hb) (A := sA.code₁ p ρ h) (sb.el₁ p ρ h _ (sB.denotesType_code₁ p ρ h))⟩)
    ⟨h₀, le_of_add2 hb, _, _, _, sA.denotesType_code₁ p ρ h, sB.denotesType_code₁ p ρ h, sb.den_el₁ p ρ h _ _,
      valueRel_refl _⟩).mpr (denotesType_resp_env (valuationRel_extendAt_refl _)
      (sC.denotesType_fam₁ p ρ h _ (denotesType_sumS h₀ hb sA sB p ρ h) (K.refl p) _))

/-! The rules with the level `l` explicit, for `interp`. -/

def sumDF' (l : Nat) (e : 1 ≤ l) (hb : l + 2 < N) {A₁ A₂ B₁ B₂ : Tm m}
    (sA : Interpretation M Γ A₁ A₂ (.sort l)) (sB : Interpretation M Γ B₁ B₂ (.sort l)) :
    Interpretation M Γ (.sum l A₁ B₁) (.sum l A₂ B₂) (.sort l) := by
  exact sumDF e hb sA sB

def inlDF' (l : Nat) (e : 1 ≤ l) (hb : l + 2 < N) {A₁ A₂ B₁ B₂ a₁ a₂ : Tm m}
    (sA : Interpretation M Γ A₁ A₂ (.sort l)) (sB : Interpretation M Γ B₁ B₂ (.sort l)) (sa : Interpretation M Γ a₁ a₂ A₁) :
    Interpretation M Γ (.inl l A₁ B₁ a₁) (.inl l A₂ B₂ a₂) (.sum l A₁ B₁) := by
  exact inlDF e hb sA sB sa

def inrDF' (l : Nat) (e : 1 ≤ l) (hb : l + 2 < N) {A₁ A₂ B₁ B₂ b₁ b₂ : Tm m}
    (sA : Interpretation M Γ A₁ A₂ (.sort l)) (sB : Interpretation M Γ B₁ B₂ (.sort l)) (sb : Interpretation M Γ b₁ b₂ B₁) :
    Interpretation M Γ (.inr l A₁ B₁ b₁) (.inr l A₂ B₂ b₂) (.sum l A₁ B₁) := by
  exact inrDF e hb sA sB sb

def sumRecDF' (l l' : Nat) (e : 1 ≤ l) (hb : l + 2 < N) (_hl : l' + 2 < N) {A B e₁ e₂ : Tm m}
    {C₁ C₂ c₁ c₁' c₂ c₂' : Tm (m + 1)} (sA : Interpretation M Γ A A (.sort l)) (sB : Interpretation M Γ B B (.sort l))
    (sC : Interpretation M (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
    (sc₁ : Interpretation M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁))
    (sc₂ : Interpretation M (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁)) (se : Interpretation M Γ e₁ e₂ (.sum l A B)) :
    Interpretation M Γ (.sumRec l l' A B C₁ c₁ c₂ e₁) (.sumRec l l' A B C₂ c₁' c₂' e₂) (C₁.inst e₁) := by
  exact sumRecDF l' e hb sA sB sC sc₁ sc₂ se

def iotaInl' (l l' : Nat) (e : 1 ≤ l) (hb : l + 2 < N) (_hl : l' + 2 < N) {A B a : Tm m}
    {C c₁ c₂ : Tm (m + 1)} (sA : Interpretation M Γ A A (.sort l)) (sB : Interpretation M Γ B B (.sort l))
    (sC : Interpretation M (Γ.snoc (.sum l A B)) C C (.sort l'))
    (sc₁ : Interpretation M (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
    (sc₂ : Interpretation M (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (sa : Interpretation M Γ a a A) :
    Interpretation M Γ (.sumRec l l' A B C c₁ c₂ (.inl l A B a)) (c₁.inst a) (C.inst (.inl l A B a)) := by
  exact iotaInl l' e hb sA sB sC sc₁ sc₂ sa

def iotaInr' (l l' : Nat) (e : 1 ≤ l) (hb : l + 2 < N) (_hl : l' + 2 < N) {A B b : Tm m}
    {C c₁ c₂ : Tm (m + 1)} (sA : Interpretation M Γ A A (.sort l)) (sB : Interpretation M Γ B B (.sort l))
    (sC : Interpretation M (Γ.snoc (.sum l A B)) C C (.sort l'))
    (sc₁ : Interpretation M (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
    (sc₂ : Interpretation M (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (sb : Interpretation M Γ b b B) :
    Interpretation M Γ (.sumRec l l' A B C c₁ c₂ (.inr l A B b)) (c₂.inst b) (C.inst (.inr l A B b)) := by
  exact iotaInr l' e hb sA sB sC sc₁ sc₂ sb

def unitDF' (l : Nat) (e : 1 ≤ l) (hb : l + 2 < N) : Interpretation M Γ (.unit l) (.unit l) (.sort l) := by
  exact unitDF e hb

def starDF' (l : Nat) (e : 1 ≤ l) (hb : l + 2 < N) : Interpretation M Γ (.star l) (.star l) (.unit l) := by
  exact starDF e hb

def unitEta' (l : Nat) (e : 1 ≤ l) (hb : l + 2 < N) {t : Tm m} (se : Interpretation M Γ t t (.unit l)) :
    Interpretation M Γ t (.star l) (.unit l) := by
  exact unitEta e hb se

/-! ## Annotation congruence -/

/-- A type that is `Der`-equal to another denotes every code the other one denotes. -/
theorem denotesType_snd {A A' : Tm m} {l : Nat} (s : Interpretation M Γ A A' (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) {A₀ : (M.C.S p).U l} (hA : DenotesType M A p ρ l A₀) :
    DenotesType M A' p ρ l A₀ :=
  denotesType_resp_code (s.denotesType_code₂ p ρ h) (((M.C.S p).codeEq_equiv l).symm
    (((M.C.S p).codeEq_equiv l).trans (denotesType_functional (valuationRel_refl ρ) hA (s.denotesType_code₁ p ρ h))
      (s.code₁_eq₂ p ρ h)))

/-- An application denotes what it denotes with `Der`-equal annotations. -/
theorem denotes_app_ann {l₁ l₂ : Nat} {A A' : Tm m} {B B' : Tm (m + 1)} {f a : Tm m}
    (sA : Interpretation M Γ A A' (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    (d : Denotes M (.app l₁ l₂ A B f a) p ρ ℓ T x) : Denotes M (.app l₁ l₂ A' B' f a) p ρ ℓ T x := by
  cases l₂ with
  | succ k => exact (d : False).elim
  | zero =>
    obtain ⟨hb₁, hb₂, A₀, B₀, F, y, hA, hB, hf, ha, r⟩ := d
    exact ⟨hb₁, hb₂, A₀, B₀, F, y, sA.denotesType_snd p ρ h hA,
      fun q hq y => sB.denotesType_snd q _ (valid_extendAt h hA hq y) (hB q hq y), hf, ha, r⟩

/-- An abstraction denotes what it denotes with `Der`-equal annotations. -/
theorem denotes_lam_ann {l₁ l₂ : Nat} {A A' : Tm m} {B B' b : Tm (m + 1)}
    (sA : Interpretation M Γ A A' (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    (d : Denotes M (.lam l₁ l₂ A B b) p ρ ℓ T x) : Denotes M (.lam l₁ l₂ A' B' b) p ρ ℓ T x := by
  obtain ⟨hb₁, hb₂, A₀, B₀, g, hA, hB, hb, r⟩ := d
  exact ⟨hb₁, hb₂, A₀, B₀, g, sA.denotesType_snd p ρ h hA,
    fun q hq y => sB.denotesType_snd q _ (valid_extendAt h hA hq y) (hB q hq y), hb, r⟩

def appAnn {l₁ l₂ : Nat} {A A' : Tm m} {B B' : Tm (m + 1)} {f a e t : Tm m}
    (sA : Interpretation M Γ A A' (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂))
    (sd : Interpretation M Γ e (.app l₁ l₂ A B f a) t) : Interpretation M Γ e (.app l₁ l₂ A' B' f a) t where
  val₁ := sd.val₁
  val₂ := sd.val₂
  den₁ := sd.den₁
  den₂ p ρ h := denotes_app_ann sA sB p ρ h (sd.den₂ p ρ h)
  rel := sd.rel
  ty := sd.ty

/-- A case analysis of a sum denotes what it denotes with `Der`-equal summands. -/
theorem denotes_sumRec_ann {l l' : Nat} {A A' B B' : Tm m} {C c₁ c₂ : Tm (m + 1)} {e : Tm m}
    (sA : Interpretation M Γ A A' (.sort l)) (sB : Interpretation M Γ B B' (.sort l)) (p : K.P)
    (ρ : Valuation M p m) (h : Valid M Γ p ρ) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    (d : Denotes M (.sumRec l l' A B C c₁ c₂ e) p ρ ℓ T x) :
    Denotes M (.sumRec l l' A' B' C c₁ c₂ e) p ρ ℓ T x := by
  obtain ⟨e1, hl, A₀, B₀, S₀, cS, C₀, s, hA, hB, hC, he, k₁, k₂⟩ := d
  exact ⟨e1, hl, A₀, B₀, S₀, cS, C₀, s, sA.denotesType_snd p ρ h hA, sB.denotesType_snd p ρ h hB, hC, he, k₁,
    k₂⟩

def sumRecAnn {l l' : Nat} {A A' B B' : Tm m} {C c₁ c₂ : Tm (m + 1)} {x e t : Tm m}
    (sA : Interpretation M Γ A A' (.sort l)) (sB : Interpretation M Γ B B' (.sort l))
    (sd : Interpretation M Γ x (.sumRec l l' A B C c₁ c₂ e) t) : Interpretation M Γ x (.sumRec l l' A' B' C c₁ c₂ e) t where
  val₁ := sd.val₁
  val₂ := sd.val₂
  den₁ := sd.den₁
  den₂ p ρ h := denotes_sumRec_ann sA sB p ρ h (sd.den₂ p ρ h)
  rel := sd.rel
  ty := sd.ty

def lamAnn {l₁ l₂ : Nat} {A A' : Tm m} {B B' b : Tm (m + 1)} {e t : Tm m}
    (sA : Interpretation M Γ A A' (.sort l₁)) (sB : Interpretation M (Γ.snoc A) B B' (.sort l₂))
    (sd : Interpretation M Γ e (.lam l₁ l₂ A B b) t) : Interpretation M Γ e (.lam l₁ l₂ A' B' b) t where
  val₁ := sd.val₁
  val₂ := sd.val₂
  den₁ := sd.den₁
  den₂ p ρ h := denotes_lam_ann sA sB p ρ h (sd.den₂ p ρ h)
  rel := sd.rel
  ty := sd.ty

def annCoh {x y t : Tm m} (hx : x.pure = true) (hy : y.pure = true) (hs : x.skel = y.skel)
    (sx : Interpretation M Γ x x t) (sy : Interpretation M Γ y y t) : Interpretation M Γ x y t where
  val₁ := sx.val₁
  val₂ := sy.val₁
  den₁ := sx.den₁
  den₂ := sy.den₁
  rel p ρ h := denotes_coh x hx y hy hs (valuationRel_refl ρ) (sx.den₁ p ρ h) (sy.den₁ p ρ h)
  ty := sx.ty

/-- The coherence rule for terms with `Σ`. -/
def annCohSig {x y t : Tm m} (hx : x.pureSig = true) (hy : y.pureSig = true)
    (hs : x.skelSig = y.skelSig) (sx : Interpretation M Γ x x t) (sy : Interpretation M Γ y y t) : Interpretation M Γ x y t where
  val₁ := sx.val₁
  val₂ := sy.val₁
  den₁ := sx.den₁
  den₂ := sy.den₁
  rel p ρ h := denotes_cohSig x hx y hy hs (valuationRel_refl ρ) (sx.den₁ p ρ h) (sy.den₁ p ρ h)
  ty := sx.ty

/-- The coherence rule for terms with `Σ` and quotients (`Der.annCohQ`). -/
def annCohQ {x y t : Tm m} (hx : x.pureQ = true) (hy : y.pureQ = true)
    (hs : x.skelQ = y.skelQ) (sx : Interpretation M Γ x x t) (sy : Interpretation M Γ y y t) : Interpretation M Γ x y t where
  val₁ := sx.val₁
  val₂ := sy.val₁
  den₁ := sx.den₁
  den₂ := sy.den₁
  rel p ρ h := denotes_cohQ x hx y hy hs (valuationRel_refl ρ) (sx.den₁ p ρ h) (sy.den₁ p ρ h)
  ty := sx.ty

/-- The valuation of the variables before the innermost one. -/
def tl {p : K.P} (ρ : Valuation M p (m + 1)) : Valuation M p m := fun i => ρ i.succ

theorem denotes_wk_tl (e : Tm m) {p : K.P} (ρ : Valuation M p (m + 1)) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T} : Denotes M e.wk p ρ ℓ T x ↔ Denotes M e p (tl ρ) ℓ T x :=
  denotes_ren e Fin.succ (fun _ => valueRel_refl _)

theorem denotesType_wk_tl (e : Tm m) {p : K.P} (ρ : Valuation M p (m + 1)) {ℓ : Nat} {T : (M.C.S p).U ℓ} :
    DenotesType M e.wk p ρ ℓ T ↔ DenotesType M e p (tl ρ) ℓ T :=
  ⟨fun ⟨h, a, k, c⟩ => ⟨h, a, (denotes_wk_tl e ρ).mp k, c⟩,
   fun ⟨h, a, k, c⟩ => ⟨h, a, (denotes_wk_tl e ρ).mpr k, c⟩⟩

theorem valid_tl {A : Tm m} {p : K.P} {ρ : Valuation M p (m + 1)} (h : Valid M (Γ.snoc A) p ρ) :
    Valid M Γ p (tl ρ) :=
  fun j => (denotesType_wk_tl (Γ.get j) ρ).mp (h j.succ)

def wkDF {l : Nat} {A x y t : Tm m} (_ : Interpretation M Γ A A (.sort l)) (sd : Interpretation M Γ x y t) :
    Interpretation M (Γ.snoc A) x.wk y.wk t.wk where
  val₁ p ρ h := sd.val₁ p (tl ρ) (valid_tl h)
  val₂ p ρ h := sd.val₂ p (tl ρ) (valid_tl h)
  den₁ _ ρ _ := (denotes_wk_tl x ρ).mpr (sd.den₁ _ _ _)
  den₂ _ ρ _ := (denotes_wk_tl y ρ).mpr (sd.den₂ _ _ _)
  rel _ _ _ := sd.rel _ _ _
  ty _ ρ _ := (denotesType_wk_tl t ρ).mpr (sd.ty _ _ _)

def instDF {A a : Tm m} {x y t : Tm (m + 1)} (sa : Interpretation M Γ a a A) (sd : Interpretation M (Γ.snoc A) x y t) :
    Interpretation M Γ (x.inst a) (y.inst a) (t.inst a) where
  val₁ p ρ h := sd.val₁ p (extendValuation ρ (sa.val₁ p ρ h)) (valid_ext h (sa.ty p ρ h))
  val₂ p ρ h := sd.val₂ p (extendValuation ρ (sa.val₁ p ρ h)) (valid_ext h (sa.ty p ρ h))
  den₁ p ρ h := (denotes_inst x a ρ (sa.den₁ p ρ h)).mpr (sd.den₁ _ _ _)
  den₂ p ρ h := (denotes_inst y a ρ (sa.den₁ p ρ h)).mpr (sd.den₂ _ _ _)
  rel _ _ _ := sd.rel _ _ _
  ty p ρ h := (denotesType_inst t a ρ (sa.den₁ p ρ h)).mpr (sd.ty _ _ _)

theorem valid_conv {l : Nat} {A₁ A₂ : Tm m} (sA : Interpretation M Γ A₁ A₂ (.sort l)) {p : K.P}
    {ρ : Valuation M p (m + 1)} (h : Valid M (Γ.snoc A₂) p ρ) : Valid M (Γ.snoc A₁) p ρ := by
  have h0 : DenotesType M A₁ p (tl ρ) (ρ fz).1 (ρ fz).2.1 := by
    have h2 := (denotesType_wk_tl A₂ ρ).mp (h fz)
    generalize ρ fz = v at h2 ⊢
    obtain ⟨ℓ, T, x⟩ := v
    have e : l = ℓ := (denotesType_functional' (valuationRel_refl _) (sA.denotesType_code₂ p (tl ρ) (valid_tl h))
      h2).elim fun e _ => e
    subst e
    exact sA.symm.denotesType_snd p (tl ρ) (valid_tl h) h2
  exact fcases ((denotesType_wk_tl A₁ ρ).mpr h0) (fun j => h j.succ)

def ctxConv {l : Nat} {A₁ A₂ : Tm m} {x y t : Tm (m + 1)} (sA : Interpretation M Γ A₁ A₂ (.sort l))
    (sd : Interpretation M (Γ.snoc A₁) x y t) : Interpretation M (Γ.snoc A₂) x y t where
  val₁ p ρ h := sd.val₁ p ρ (valid_conv sA h)
  val₂ p ρ h := sd.val₂ p ρ (valid_conv sA h)
  den₁ p ρ _ := sd.den₁ p ρ _
  den₂ p ρ _ := sd.den₂ p ρ _
  rel p ρ _ := sd.rel p ρ _
  ty p ρ _ := sd.ty p ρ _

theorem denotesType_subst' {m' : Nat} (t : Tm m) (σ : Fin m → Tm m') {p : K.P} {ρ : Valuation M p m'}
    {ρ' : Valuation M p m} (hs : SubstDenotes σ ρ ρ') {ℓ : Nat} {T : (M.C.S p).U ℓ} :
    DenotesType M (t.subst σ) p ρ ℓ T ↔ DenotesType M t p ρ' ℓ T :=
  ⟨fun ⟨h, a, k, c⟩ => ⟨h, a, (denotes_subst t σ hs).mp k, c⟩,
   fun ⟨h, a, k, c⟩ => ⟨h, a, (denotes_subst t σ hs).mpr k, c⟩⟩

def substDF {m' : Nat} {Δ : Ctx m'} (σ : Fin m → Tm m') {x y t : Tm m}
    (sσ : ∀ i, Interpretation M Δ (σ i) (σ i) ((Γ.get i).subst σ)) (sd : Interpretation M Γ x y t) :
    Interpretation M Δ (x.subst σ) (y.subst σ) (t.subst σ) where
  val₁ p ρ h := sd.val₁ p (fun i => (sσ i).val₁ p ρ h)
    (fun i => (denotesType_subst' (Γ.get i) σ (fun j => (sσ j).den₁ p ρ h)).mp ((sσ i).ty p ρ h))
  val₂ p ρ h := sd.val₂ p (fun i => (sσ i).val₁ p ρ h)
    (fun i => (denotesType_subst' (Γ.get i) σ (fun j => (sσ j).den₁ p ρ h)).mp ((sσ i).ty p ρ h))
  den₁ p ρ h := (denotes_subst x σ (fun j => (sσ j).den₁ p ρ h)).mpr (sd.den₁ _ _ _)
  den₂ p ρ h := (denotes_subst y σ (fun j => (sσ j).den₁ p ρ h)).mpr (sd.den₂ _ _ _)
  rel _ _ _ := sd.rel _ _ _
  ty p ρ h := (denotesType_subst' t σ (fun j => (sσ j).den₁ p ρ h)).mpr (sd.ty _ _ _)

end Interpretation

variable (M)

/-- **The interpretation of the derivations of the fragment** in a Kripke model. -/
theorem fragment_add2_zero {N l : Nat} (e : l = 0) (h : 2 < N) : l + 2 < N := e ▸ h

theorem fragment_one_le {l : Nat} (e : l = 1) : 1 ≤ l := e ▸ Nat.le_refl 1

theorem fragment_add2_one {N l : Nat} (e : l = 1) (h : 1 + 2 < N) : l + 2 < N := e ▸ h

def interp : {m : Nat} → {Γ : Ctx m} → {e₁ e₂ t : Tm m} → (d : Der Γ e₁ e₂ t) →
    SheafModel.Der.InFragment N d → Interpretation M Γ e₁ e₂ t
  | _, _, _, _, _, .var i _ _, _ => Interpretation.var i
  | _, _, _, _, _, .symm d, hd => (interp d hd).symm
  | _, _, _, _, _, .trans d₁ d₂, hd => (interp d₁ hd.1).trans (interp d₂ hd.2)
  | _, _, _, _, _, .sortDF l, hd => Interpretation.sortDF l hd
  | _, _, _, _, _, .piDF l₁ l₂ dA dB₁ _, hd =>
    Interpretation.piDF l₁ l₂ hd.2.1 (fragment_add2_zero hd.1 hd.2.2.1) (interp dA hd.2.2.2.1) (interp dB₁ hd.2.2.2.2.1)
  | _, _, _, _, _, .lamDF l₁ l₂ dA dB₁ _ db₁ _, hd =>
    Interpretation.lamDF l₁ l₂ hd.2.1 (fragment_add2_zero hd.1 hd.2.2.1) (interp dA hd.2.2.2.1) (interp dB₁ hd.2.2.2.2.1)
      (interp db₁ hd.2.2.2.2.2.2.1)
  | _, _, _, _, _, .appDF l₁ l₂ dA dB df da, hd =>
    Interpretation.appDFK l₁ l₂ hd.1 hd.2.1 hd.2.2.1 (interp dA hd.2.2.2.1) (interp dB hd.2.2.2.2.1)
      (interp df hd.2.2.2.2.2.1) (interp da hd.2.2.2.2.2.2)
  | _, _, _, _, _, .defeqDF l dt d, hd => Interpretation.defeqDF l (interp dt hd.2.1) (interp d hd.2.2)
  | _, _, _, _, _, .beta l₁ l₂ dA dB db da, hd =>
    Interpretation.betaK l₁ l₂ hd.1 hd.2.1 hd.2.2.1 (interp dA hd.2.2.2.1) (interp dB hd.2.2.2.2.1)
      (interp db hd.2.2.2.2.2.1) (interp da hd.2.2.2.2.2.2)
  | _, _, _, _, _, .proofIrrel dp d₁ d₂, hd =>
    Interpretation.proofIrrel (interp dp hd.2.1) (interp d₁ hd.2.2.1) (interp d₂ hd.2.2.2)
  | _, _, _, _, _, .eta l₁ l₂ dA dB df, hd =>
    Interpretation.etaK l₁ l₂ hd.1 hd.2.1 hd.2.2.1 (interp dA hd.2.2.2.1) (interp dB hd.2.2.2.2.1)
      (interp df hd.2.2.2.2.2)
  | _, _, _, _, _, .zeta l₁ l₂ _ dv _ db, hd =>
    Interpretation.zeta l₁ l₂ (interp dv hd.2.2.2.1) (interp db hd.2.2.2.2.2)
  | _, _, _, _, _, .eqDF l dA da db, hd =>
    Interpretation.eqDF l hd.1 hd.2.1 (interp dA hd.2.2.1) (interp da hd.2.2.2.1) (interp db hd.2.2.2.2)
  | _, _, _, _, _, .reflDF l dA da, hd => Interpretation.reflDF l hd.1 (interp dA hd.2.1) (interp da hd.2.2)
  | _, _, _, _, _, .eqRecDF l₁ l dA da dC dr db dp, hd =>
    Interpretation.eqRecDF l₁ l hd.1 hd.2.1 hd.2.2.1 (interp dA hd.2.2.2.1) (interp da hd.2.2.2.2.1)
      (interp dC hd.2.2.2.2.2.1) (interp dr hd.2.2.2.2.2.2.1) (interp db hd.2.2.2.2.2.2.2.1)
      (interp dp hd.2.2.2.2.2.2.2.2)
  | _, _, _, _, _, .eqIota l₁ l dA da dC dr, hd =>
    Interpretation.eqIota l₁ l hd.1 hd.2.1 hd.2.2.1 (interp dA hd.2.2.2.1) (interp da hd.2.2.2.2.1)
      (interp dC hd.2.2.2.2.2.1) (interp dr hd.2.2.2.2.2.2)
  | _, _, _, _, _, .sigDF _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .pairDF _ _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .fstDF _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .sndDF _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .fstBeta _ _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .sndBeta _ _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .sigEta _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .quotDF _ _ _, hd => hd.elim
  | _, _, _, _, _, .quotMkDF _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .quotSoundDF _ _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .quotLiftDF _ _ _ _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .quotIndDF _ _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .sumDF l dA dB, hd =>
    Interpretation.sumDF' l (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2.1) (interp dA hd.2.2.1) (interp dB hd.2.2.2)
  | _, _, _, _, _, .inlDF l dA dB da, hd =>
    Interpretation.inlDF' l (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2.1) (interp dA hd.2.2.1) (interp dB hd.2.2.2.1)
      (interp da hd.2.2.2.2)
  | _, _, _, _, _, .inrDF l dA dB db, hd =>
    Interpretation.inrDF' l (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2.1) (interp dA hd.2.2.1) (interp dB hd.2.2.2.1)
      (interp db hd.2.2.2.2)
  | _, _, _, _, _, .sumRecDF l l' dA dB dC dc₁ dc₂ de, hd =>
    Interpretation.sumRecDF' l l' (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2.1) hd.2.2.1 (interp dA hd.2.2.2.1)
      (interp dB hd.2.2.2.2.1) (interp dC hd.2.2.2.2.2.1) (interp dc₁ hd.2.2.2.2.2.2.1)
      (interp dc₂ hd.2.2.2.2.2.2.2.1) (interp de hd.2.2.2.2.2.2.2.2)
  | _, _, _, _, _, .iotaInl l l' dA dB dC dc₁ dc₂ da, hd =>
    Interpretation.iotaInl' l l' (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2.1) hd.2.2.1 (interp dA hd.2.2.2.1)
      (interp dB hd.2.2.2.2.1) (interp dC hd.2.2.2.2.2.1) (interp dc₁ hd.2.2.2.2.2.2.1)
      (interp dc₂ hd.2.2.2.2.2.2.2.1) (interp da hd.2.2.2.2.2.2.2.2)
  | _, _, _, _, _, .iotaInr l l' dA dB dC dc₁ dc₂ db, hd =>
    Interpretation.iotaInr' l l' (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2.1) hd.2.2.1 (interp dA hd.2.2.2.1)
      (interp dB hd.2.2.2.2.1) (interp dC hd.2.2.2.2.2.1) (interp dc₁ hd.2.2.2.2.2.2.1)
      (interp dc₂ hd.2.2.2.2.2.2.2.1) (interp db hd.2.2.2.2.2.2.2.2)
  | _, _, _, _, _, .unitDF l, hd =>
    Interpretation.unitDF' l (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2)
  | _, _, _, _, _, .starDF l, hd =>
    Interpretation.starDF' l (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2)
  | _, _, _, _, _, .unitEta l d, hd =>
    Interpretation.unitEta' l (fragment_one_le hd.1) (fragment_add2_one hd.1 hd.2.1) (interp d hd.2.2)
  | _, _, _, _, _, .appAnn l₁ l₂ dA dB d, hd =>
    Interpretation.appAnn (interp dA hd.2.2.1) (interp dB hd.2.2.2.1) (interp d hd.2.2.2.2)
  | _, _, _, _, _, .sumRecAnn _ _ dA dB d, hd =>
    Interpretation.sumRecAnn (interp dA hd.2.2.1) (interp dB hd.2.2.2.1) (interp d hd.2.2.2.2)
  | _, _, _, _, _, .lamAnn l₁ l₂ dA dB d, hd =>
    Interpretation.lamAnn (interp dA hd.2.2.1) (interp dB hd.2.2.2.1) (interp d hd.2.2.2.2)
  | _, _, _, _, _, .annCoh hx hy hs dx dy, hd =>
    Interpretation.annCoh hx hy hs (interp dx hd.1) (interp dy hd.2)
  | _, _, _, _, _, .annCohSig hx hy hs dx dy, hd =>
    Interpretation.annCohSig hx hy hs (interp dx hd.1) (interp dy hd.2)
  | _, _, _, _, _, .annCohQ hx hy hs dx dy, hd =>
    Interpretation.annCohQ hx hy hs (interp dx hd.1) (interp dy hd.2)
  | _, _, _, _, _, .wkDF _ dA d, hd => Interpretation.wkDF (interp dA hd.2.1) (interp d hd.2.2)
  | _, _, _, _, _, .instDF da d, hd => Interpretation.instDF (interp da hd.1) (interp d hd.2)
  | _, _, _, _, _, .ctxConv _ dA d, hd => Interpretation.ctxConv (interp dA hd.2.1) (interp d hd.2.2)
  | _, _, _, _, _, .substDF σ dσ d, hd =>
    Interpretation.substDF σ (fun i => interp (dσ i) (hd.1 i)) (interp d hd.2)
  | _, _, _, _, _, .quotLiftIota _ _ _ _ _ _ _ _, hd => hd.elim
  | _, _, _, _, _, .natDF, hd => Interpretation.natDF hd
  | _, _, _, _, _, .zeroDF, hd => Interpretation.zeroDF hd
  | _, _, _, _, _, .succDF d, hd => Interpretation.succDF hd.1 (interp d hd.2)
  | _, _, _, _, _, .recDF l dC dz ds de, hd => Interpretation.recDF l hd.1 hd.2.1 (interp dC hd.2.2.1)
      (interp dz hd.2.2.2.1) (interp ds hd.2.2.2.2.1) (interp de hd.2.2.2.2.2)
  | _, _, _, _, _, .iotaZero l dC dz ds, hd => Interpretation.iotaZero l hd.1 hd.2.1 (interp dC hd.2.2.1)
      (interp dz hd.2.2.2.1) (interp ds hd.2.2.2.2)
  | _, _, _, _, _, .iotaSucc l dC dz ds de, hd => Interpretation.iotaSucc l hd.1 hd.2.1
      (interp dC hd.2.2.1) (interp dz hd.2.2.2.1) (interp ds hd.2.2.2.2.1) (interp de hd.2.2.2.2.2)

/-! ## Soundness -/

/-- **Soundness of the fragment in every Kripke model with `N` levels.** For every
derivation of `Γ ⊢ e₁ ≡ e₂ : t` in the fragment with levels below `N`, every stage `p` and every
valid valuation `ρ` of `Γ` at `p`: `t` denotes a code `T` at `p`, and `e₁` and `e₂` denote
related elements of `T`; and at related valuations any denotations of `e₁` and `e₂` are related
(coherence). -/
theorem soundness {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t)
    (hd : SheafModel.Der.InFragment N d) (p : K.P) (ρ : Valuation M p m) (hρ : Valid M Γ p ρ) :
    (∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x₁ x₂ : (M.C.S p).El T), DenotesType M t p ρ ℓ T ∧
      Denotes M e₁ p ρ ℓ T x₁ ∧ Denotes M e₂ p ρ ℓ T x₂ ∧ (M.C.S p).Eqv T x₁ x₂) ∧
    ∀ (ρ' : Valuation M p m), ValuationRel ρ ρ' → ∀ {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'}
      {x₁ : (M.C.S p).El T} {x₂ : (M.C.S p).El T'}, Denotes M e₁ p ρ ℓ T x₁ →
        Denotes M e₂ p ρ' ℓ' T' x₂ → ValueRel M ⟨ℓ, T, x₁⟩ ⟨ℓ', T', x₂⟩ := by
  have s := interp M d hd
  refine ⟨⟨_, _, (s.val₁ p ρ hρ).2.2, s.el₂ p ρ hρ _ (s.ty p ρ hρ), s.ty p ρ hρ, s.den₁ p ρ hρ,
    s.den_el₂ p ρ hρ _ _, ?_⟩, fun ρ' hρ' _ _ _ _ _ _ k₁ k₂ => ?_⟩
  · exact Related.eqv (valueRel_iff.mp (valueRel_trans (s.rel p ρ hρ) (s.valueRel_el₂ p ρ hρ _ (s.ty p ρ hρ))))
  · exact valueRel_trans (denotes_functional e₁ (valuationRel_refl ρ) k₁ (s.den₁ p ρ hρ))
      (valueRel_trans (s.rel p ρ hρ) (denotes_functional e₂ hρ' (s.den₂ p ρ hρ) k₂))

/-- The valuation of the empty context at a stage. -/
def Valuation.nil (p : K.P) : Valuation M p 0 := Fin.elim0

/-- **Extension by axioms**: a context of axioms with a valid valuation at a stage gives soundness
of every derivation of the fragment in that context, at that stage. -/
theorem soundness_ext {m : Nat} {Γ : Ctx m} (p : K.P) (ρ : Valuation M p m) (hρ : Valid M Γ p ρ)
    {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (hd : SheafModel.Der.InFragment N d) :
    ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x₁ x₂ : (M.C.S p).El T), DenotesType M t p ρ ℓ T ∧
      Denotes M e₁ p ρ ℓ T x₁ ∧ Denotes M e₂ p ρ ℓ T x₂ ∧ (M.C.S p).Eqv T x₁ x₂ :=
  (soundness M d hd p ρ hρ).1

variable {M}

/-- **A numeral denotes the number**, at every stage of every Kripke model. -/
theorem denotes_numeral {m : Nat} {p : K.P} (ρ : Valuation M p m) (k : Nat) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T} (h : Denotes M (numeral k) p ρ ℓ T x) :
    ValueRel M ⟨1, M.nat.natC p, M.nat.natIn k⟩ ⟨ℓ, T, x⟩ := by
  induction k generalizing ℓ T x with
  | zero => exact h
  | succ k ih =>
    obtain ⟨x₀, hx, hv⟩ := h
    exact valueRel_trans (valueRel_iff.mpr (Related.trans (Related.of_eqv ((M.C.S p).eqv_symm (M.localSucc_num k)))
      (Related.of_eqv (M.localSucc_resp (Related.eqv (valueRel_iff.mp (ih hx))))))) hv

/-- **The code of `False` is empty** at a stage that has an empty proposition. -/
theorem false_of_denotesType {m : Nat} {p : K.P} {ρ : Valuation M p m} {C : (M.C.S p).U 0}
    (h : DenotesType M falseN p ρ 0 C) (x : (M.C.S p).El C) (bot : (M.C.S p).U 0) {Q : Prop}
    (hbot : (M.C.S p).El bot → Q) : Q := by
  obtain ⟨A₀, B₀, hA, hB, cP⟩ := denotesType_pi0_inv h
  obtain ⟨_, hl, cA⟩ := denotesType_sort hA
  have E0 := (M.C.S p).codeEq_equiv 0
  let y : (M.C.S p).El A₀ := (M.C.S p).cast ((M.C.S p).codeEq_equiv 1 |>.symm cA)
    (M.univIn hl bot)
  obtain ⟨_, a, ka, cB⟩ := hB p (K.refl p) (atRefl M y)
  have r : Related (M.C.S p) (M.univIn hl bot) a :=
    Related.trans (Related.cast _ _) (Related.trans (Related.cast _ _) (valueRel_iff.mp ka))
  have cF : (M.C.S p).CodeEq bot (B₀.fam (K.refl p) (atRefl M y)) :=
    E0.trans (E0.symm (M.univOut_in hl bot)) (E0.trans ((M.univ_eqv hl _ _).mp (Related.eqv r)) cB)
  exact hbot ((M.C.S p).cast (E0.symm cF)
    (M.app ((M.C.S p).cast (E0.symm cP) x) (K.refl p) (atRefl M y)))

/-- **Consistency over a context of axioms with a valid valuation**, at a stage with an empty
proposition: no term of `∀ P : Prop, P` with a derivation of the fragment. -/
theorem consistency_ext {m : Nat} {Γ : Ctx m} (p : K.P) (ρ : Valuation M p m) (hρ : Valid M Γ p ρ)
    (bot : (M.C.S p).U 0) {Q : Prop} (hbot : (M.C.S p).El bot → Q) {e : Tm m}
    (d : Der Γ e e falseN) (hd : SheafModel.Der.InFragment N d) : Q := by
  obtain ⟨ℓ, T, x, _, hT, _⟩ := soundness_ext M p ρ hρ d hd
  have hT₀ : DenotesType M falseN p ρ ℓ T := hT
  obtain ⟨_, a, ⟨_, _, A₀, B₀, _, _, h0, hv⟩, _⟩ := hT₀
  have e : ℓ = 0 := Nat.succ.inj (hv.elim fun h _ => h).symm
  subst e
  exact false_of_denotesType hT x bot hbot

end Interpretation

end SheafModel
