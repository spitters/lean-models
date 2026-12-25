/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullSubstitution

/-!
# Interpretations of judgements in a full model

`Interp M Γ e₁ e₂ t` is what a derivation of `Γ ⊢ e₁ ≡ e₂ : t` gives in a `FullModelCore`: at every stage and every valid
valuation of `Γ`, either

* (`Interp.el`, a judgement of elements) elements of `e₁` and `e₂`, related, in a code that `t` denotes, or
* (`Interp.ty`, a judgement of types; only for `t = Sort l`) codes of level `l` of `e₁` and `e₂`, equal.

The second form does not ask that `Sort l` is a code: a model with `n` universes interprets `Γ ⊢ A ≡ A' : Sort l` as an
equality of types for every `l`. Where a rule needs a premise in the other form, the passage is `Interp.code₁`,
`Interp.code₂` (an element of a universe stands for a code) and `Interp.el₁`, `Interp.el₂` (a code of a level `l` is an
element of the universe, when the type `Sort l` of the judgement denotes a code, which gives `l < n`).

The interpretations are data, not propositions: the family of codes of a binder (`Interp.fam₁`) and the function of a
body (`Interp.fun₁`, `Interp.fun₂`) are built from the values of the premise at all later stages, without choice.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat}

section Den

variable {M : FullModelCore.{v, w} Goal K n}

/-! ## Sorts, coercions -/

theorem denotesTy_sort_intro {m : Nat} {l : Nat} (hl : l < n) (p : K.P) (ρ : Valuation M.C p m) :
    DenotesTy M (.sort l) p ρ (l + 1) (M.univ.univ p l hl) :=
  Or.inl (cl_of ⟨hl, rfl⟩)

/-- A code that `Sort l` denotes is the universe of level `l`, and `l < n`. -/
theorem denotesTy_sort_inv {m : Nat} {l : Nat} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : DenotesTy M (.sort l) p ρ ℓ T) :
    ∃ hl : l < n, TyRel M.C ⟨l + 1, M.univ.univ p l hl⟩ ⟨ℓ, T⟩ := by
  cases h with
  | inl h =>
    obtain ⟨c, ⟨hl, rfl⟩, r⟩ := h
    exact ⟨hl, r⟩
  | inr h =>
    obtain ⟨_, a, ⟨c, ⟨hl, rfl⟩, r⟩, _⟩ := h
    exact r.elim

theorem denotesTy_sort_lt {m : Nat} {l : Nat} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : DenotesTy M (.sort l) p ρ ℓ T) : l < n :=
  (denotesTy_sort_inv h).elim fun hl _ => hl

theorem denotes_of_valueRel {m : Nat} {e : Tm m} {p : K.P} {ρ : Valuation M.C p m} {v w : Value M.C p}
    (h : Denotes M e p ρ v.1 v.2.1 v.2.2) (r : ValueRel M.C v w) : Denotes M e p ρ w.1 w.2.1 w.2.2 :=
  elW_closed h r

theorem denotesTy_of_codeEq {m : Nat} {e : Tm m} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T T' : (M.C.S p).U ℓ} (h : DenotesTy M e p ρ ℓ T) (c : (M.C.S p).CodeEq T T') : DenotesTy M e p ρ ℓ T' :=
  tyW_closed h c

/-- The type of related values denotes the code of either. -/
theorem denotesTy_of_valueRel {m : Nat} {t : Tm m} {p : K.P} {ρ : Valuation M.C p m} {v w : Value M.C p}
    (h : DenotesTy M t p ρ v.1 v.2.1) (r : ValueRel M.C v w) : DenotesTy M t p ρ w.1 w.2.1 := by
  obtain ⟨ℓ, T, x⟩ := v
  obtain ⟨ℓ', T', x'⟩ := w
  obtain ⟨e, r⟩ := r
  change ℓ = ℓ' at e
  subst e
  exact tyW_closed h r.codeEq

/-- A value as an element of a code, along a level equation and a code equality. -/
def coerce {p : K.P} (v : Value M.C p) {ℓ : Nat} (T : (M.C.S p).U ℓ) (h : v.1 = ℓ)
    (c : (M.C.S p).CodeEq (h ▸ v.2).1 T) : (M.C.S p).El T :=
  (M.C.S p).cast c (h ▸ v.2).2

theorem valueRel_coerce {p : K.P} (v : Value M.C p) {ℓ : Nat} (T : (M.C.S p).U ℓ) (h : v.1 = ℓ)
    (c : (M.C.S p).CodeEq (h ▸ v.2).1 T) : ValueRel M.C v ⟨ℓ, T, coerce v T h c⟩ := by
  obtain ⟨ℓ', T', x'⟩ := v
  change ℓ' = ℓ at h
  subst h
  exact ⟨rfl, Related.cast c _⟩

/-- The code of a value is equal to a code of its level that is related as a type value. -/
theorem coerce_of_tyRel {p : K.P} {v : Value M.C p} {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (r : TyRel M.C ⟨v.1, v.2.1⟩ ⟨ℓ, T⟩) : ∃ e : v.1 = ℓ, (M.C.S p).CodeEq (e ▸ v.2).1 T := by
  obtain ⟨ℓ₀, T₀, x₀⟩ := v
  obtain ⟨e, c⟩ := r
  change ℓ₀ = ℓ at e
  subst e
  exact ⟨rfl, c⟩

theorem denotesTy_functional_val {m : Nat} {t : Tm m} {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {v : Value M.C p} {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (h : DenotesTy M t p ρ v.1 v.2.1) (h' : DenotesTy M t p ρ' ℓ T) :
    ∃ e : v.1 = ℓ, (M.C.S p).CodeEq (e ▸ v.2).1 T :=
  coerce_of_tyRel (denotesTy_coh rfl hρ h h')

/-! ## Valid valuations -/

variable (M)

/-- A valuation of a context at a stage: each value lies in a code that its type denotes. -/
def Valid {m : Nat} (Γ : Ctx m) (p : K.P) (ρ : Valuation M.C p m) : Prop :=
  ∀ i, DenotesTy M (Γ.get i) p ρ (ρ i).1 (ρ i).2.1

/-- **A judgement of elements**: at every stage and valid valuation, related elements of the two sides in a code that
the type denotes. -/
structure InterpEl {m : Nat} (Γ : Ctx m) (e₁ e₂ t : Tm m) : Type (max v w) where
  val₁ : (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ → Value M.C p
  val₂ : (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ → Value M.C p
  den₁ : ∀ p ρ h, Denotes M e₁ p ρ (val₁ p ρ h).1 (val₁ p ρ h).2.1 (val₁ p ρ h).2.2
  den₂ : ∀ p ρ h, Denotes M e₂ p ρ (val₂ p ρ h).1 (val₂ p ρ h).2.1 (val₂ p ρ h).2.2
  rel : ∀ p ρ h, ValueRel M.C (val₁ p ρ h) (val₂ p ρ h)
  ty : ∀ p ρ h, DenotesTy M t p ρ (val₁ p ρ h).1 (val₁ p ρ h).2.1

/-- **A judgement of types** of level `l`: at every stage and valid valuation, equal codes of the two sides. -/
structure InterpTy {m : Nat} (Γ : Ctx m) (e₁ e₂ : Tm m) (l : Nat) : Type (max v w) where
  code₁ : (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ → (M.C.S p).U l
  code₂ : (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ → (M.C.S p).U l
  den₁ : ∀ p ρ h, DenotesTy M e₁ p ρ l (code₁ p ρ h)
  den₂ : ∀ p ρ h, DenotesTy M e₂ p ρ l (code₂ p ρ h)
  rel : ∀ p ρ h, (M.C.S p).CodeEq (code₁ p ρ h) (code₂ p ρ h)

/-- **The interpretation of a judgement** `Γ ⊢ e₁ ≡ e₂ : t`: a judgement of elements, or, when `t` is a sort, a
judgement of types. -/
inductive Interp {m : Nat} (Γ : Ctx m) (e₁ e₂ : Tm m) : Tm m → Type (max v w)
  | el {t : Tm m} (s : InterpEl M Γ e₁ e₂ t) : Interp Γ e₁ e₂ t
  | ty {l : Nat} (s : InterpTy M Γ e₁ e₂ l) : Interp Γ e₁ e₂ (.sort l)

variable {M}

theorem valid_ext {m : Nat} {Γ : Ctx m} {A : Tm m} {p : K.P} {ρ : Valuation M.C p m}
    (hρ : Valid M Γ p ρ) {v : Value M.C p} (hv : DenotesTy M A p ρ v.1 v.2.1) :
    Valid M (Γ.snoc A) p (extendValuation ρ v) :=
  fcases ((denotesTy_wk A ρ v).mpr hv) (fun j => (denotesTy_wk (Γ.get j) ρ v).mpr (hρ j))

/-- **Valid valuations restrict to valid valuations.** -/
theorem valid_res {m : Nat} {Γ : Ctx m} {p q : K.P} (hq : K.le q p) {ρ : Valuation M.C p m}
    (hρ : Valid M Γ p ρ) : Valid M Γ q (restrictValuation hq ρ) :=
  fun i => denotesTy_res hq (valuationRel_refl _) (hρ i)

/-- The valuation under a binder at a later stage. -/
abbrev extendAt {m : Nat} {l₁ : Nat} {p : K.P} (ρ : Valuation M.C p m) (A₀ : (M.C.S p).U l₁) {q : K.P}
    (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)) : Valuation M.C q (m + 1) :=
  extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩

theorem valid_extendAt {m : Nat} {Γ : Ctx m} {A : Tm m} {l₁ : Nat} {p : K.P} {ρ : Valuation M.C p m}
    (h : Valid M Γ p ρ) {A₀ : (M.C.S p).U l₁} (hA : DenotesTy M A p ρ l₁ A₀) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) : Valid M (Γ.snoc A) q (extendAt ρ A₀ hq y) :=
  valid_ext (valid_res hq h) (denotesTy_res hq (valuationRel_refl _) hA)

/-- The valuation under a binder at the stage itself against the extended valuation. -/
theorem valuationRel_extendAt_refl {m : Nat} {p : K.P} {ρ : Valuation M.C p m} {l₁ : Nat}
    {A₀ : (M.C.S p).U l₁} (Y : (M.C.S p).El A₀) :
    ValuationRel (extendAt ρ A₀ (K.refl p) (atR M.C Y)) (extendValuation ρ ⟨l₁, A₀, Y⟩) :=
  valuationRel_extendValuation (valuationRel_restrictValuation_refl ρ)
    (valueRel_iff.mpr (Related.symm (Related.cast _ _)))

/-- The restriction of the valuation under a binder is the valuation under the binder at the later stage, at the
restricted element. -/
theorem valuationRel_extendAt_res {m : Nat} {p q s : K.P} {ρ : Valuation M.C p m} {l₁ : Nat}
    (A₀ : (M.C.S p).U l₁) (hq : K.le q p) (h' : K.le s q) (y : (M.C.S q).El (M.C.resU hq A₀)) :
    ValuationRel (restrictValuation h' (extendAt ρ A₀ hq y)) (extendAt ρ A₀ (K.trans h' hq) (resR M.C hq h' y)) :=
  fcases (valueRel_iff.mpr (Related.cast _ _)) (fun i => valueRel_restrictValue_trans hq h' (ρ i))

/-! ## Judgements of elements -/

namespace InterpEl

variable {m : Nat} {Γ : Ctx m}

theorem ty₂ {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : DenotesTy M t p ρ (s.val₂ p ρ h).1 (s.val₂ p ρ h).2.1 :=
  denotesTy_of_valueRel (s.ty p ρ h) (s.rel p ρ h)

/-- The first side as an element of a code that the type denotes. -/
def el₁ {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ)
    {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) : (M.C.S p).El T :=
  coerce (s.val₁ p ρ h) T
    ((denotesTy_functional_val (valuationRel_refl ρ) (s.ty p ρ h) hT).elim fun e _ => e)
    ((denotesTy_functional_val (valuationRel_refl ρ) (s.ty p ρ h) hT).elim fun _ c => c)

/-- The second side as an element of a code that the type denotes. -/
def el₂ {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ)
    {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) : (M.C.S p).El T :=
  coerce (s.val₂ p ρ h) T
    ((denotesTy_functional_val (valuationRel_refl ρ) (s.ty₂ p ρ h) hT).elim fun e _ => e)
    ((denotesTy_functional_val (valuationRel_refl ρ) (s.ty₂ p ρ h) hT).elim fun _ c => c)

theorem valueRel_el₁ {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    ValueRel M.C (s.val₁ p ρ h) ⟨ℓ, T, s.el₁ p ρ h T hT⟩ :=
  valueRel_coerce _ _ _ _

theorem valueRel_el₂ {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    ValueRel M.C (s.val₂ p ρ h) ⟨ℓ, T, s.el₂ p ρ h T hT⟩ :=
  valueRel_coerce _ _ _ _

theorem den_el₁ {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    Denotes M e₁ p ρ ℓ T (s.el₁ p ρ h T hT) :=
  denotes_of_valueRel (s.den₁ p ρ h) (s.valueRel_el₁ p ρ h T hT)

theorem den_el₂ {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    Denotes M e₂ p ρ ℓ T (s.el₂ p ρ h T hT) :=
  denotes_of_valueRel (s.den₂ p ρ h) (s.valueRel_el₂ p ρ h T hT)

theorem el_rel {e₁ e₂ t : Tm m} (s : InterpEl M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    Related (M.C.S p) (s.el₁ p ρ h T hT) (s.el₂ p ρ h T hT) :=
  valueRel_iff.mp (valueRel_trans (valueRel_symm (s.valueRel_el₁ p ρ h T hT))
    (valueRel_trans (s.rel p ρ h) (s.valueRel_el₂ p ρ h T hT)))

theorem lt {A₁ A₂ : Tm m} {l : Nat} (s : InterpEl M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : l < n :=
  denotesTy_sort_lt (s.ty p ρ h)

/-- The code that the first side of a judgement of elements of a sort stands for. -/
def code₁ {A₁ A₂ : Tm m} {l : Nat} (s : InterpEl M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  M.univ.univOut (s.lt p ρ h) (s.el₁ p ρ h _ (denotesTy_sort_intro (s.lt p ρ h) p ρ))

/-- The code that the second side stands for. -/
def code₂ {A₁ A₂ : Tm m} {l : Nat} (s : InterpEl M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  M.univ.univOut (s.lt p ρ h) (s.el₂ p ρ h _ (denotesTy_sort_intro (s.lt p ρ h) p ρ))

/-- A judgement of elements of a sort as a judgement of types. -/
def toTy {A₁ A₂ : Tm m} {l : Nat} (s : InterpEl M Γ A₁ A₂ (.sort l)) : InterpTy M Γ A₁ A₂ l where
  code₁ := s.code₁
  code₂ := s.code₂
  den₁ p ρ h := tyW_of_elW (s.lt p ρ h) (s.den_el₁ p ρ h _ _)
  den₂ p ρ h := tyW_of_elW (s.lt p ρ h) (s.den_el₂ p ρ h _ _)
  rel p ρ h := codeEq_univOut (s.lt p ρ h) (s.el_rel p ρ h _ _)

end InterpEl

/-! ## Judgements of types -/

namespace InterpTy

variable {m : Nat} {Γ : Ctx m}

/-- The second side denotes the code of the first. -/
theorem den₁₂ {A₁ A₂ : Tm m} {l : Nat} (s : InterpTy M Γ A₁ A₂ l) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : DenotesTy M A₂ p ρ l (s.code₁ p ρ h) :=
  tyW_closed (s.den₂ p ρ h) (((M.C.S p).codeEq_equiv l).symm (s.rel p ρ h))

/-- A code of the level of a sort that denotes a code, as an element of that code. -/
def univEl {p : K.P} {l ℓ : Nat} {T : (M.C.S p).U ℓ}
    (hT : ∃ hl : l < n, TyRel M.C ⟨l + 1, M.univ.univ p l hl⟩ ⟨ℓ, T⟩) (X : (M.C.S p).U l) : (M.C.S p).El T :=
  coerce (M := M) ⟨l + 1, M.univ.univ p l (hT.elim fun hl _ => hl), M.univ.univIn (hT.elim fun hl _ => hl) X⟩ T
    ((coerce_of_tyRel (v := ⟨l + 1, M.univ.univ p l (hT.elim fun hl _ => hl),
      M.univ.univIn (hT.elim fun hl _ => hl) X⟩) (hT.elim fun _ r => r)).elim fun e _ => e)
    ((coerce_of_tyRel (v := ⟨l + 1, M.univ.univ p l (hT.elim fun hl _ => hl),
      M.univ.univIn (hT.elim fun hl _ => hl) X⟩) (hT.elim fun _ r => r)).elim fun _ c => c)

theorem valueRel_univEl {p : K.P} {l ℓ : Nat} {T : (M.C.S p).U ℓ}
    (hT : ∃ hl : l < n, TyRel M.C ⟨l + 1, M.univ.univ p l hl⟩ ⟨ℓ, T⟩) (X : (M.C.S p).U l) (hl : l < n) :
    ValueRel M.C ⟨l + 1, M.univ.univ p l hl, M.univ.univIn hl X⟩ ⟨ℓ, T, univEl hT X⟩ :=
  valueRel_coerce _ _ _ _

/-- The first side of a judgement of types as an element of a code that the sort denotes. -/
def el₁ {A₁ A₂ : Tm m} {l : Nat} (s : InterpTy M Γ A₁ A₂ l) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M (.sort l) p ρ ℓ T) : (M.C.S p).El T :=
  univEl (denotesTy_sort_inv hT) (s.code₁ p ρ h)

def el₂ {A₁ A₂ : Tm m} {l : Nat} (s : InterpTy M Γ A₁ A₂ l) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M (.sort l) p ρ ℓ T) : (M.C.S p).El T :=
  univEl (denotesTy_sort_inv hT) (s.code₂ p ρ h)

theorem den_el₁ {A₁ A₂ : Tm m} {l : Nat} (s : InterpTy M Γ A₁ A₂ l) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M (.sort l) p ρ ℓ T) :
    Denotes M A₁ p ρ ℓ T (s.el₁ p ρ h T hT) :=
  elW_closed (elW_of_tyW (denotesTy_sort_lt hT) (s.den₁ p ρ h)) (valueRel_univEl _ _ _)

theorem den_el₂ {A₁ A₂ : Tm m} {l : Nat} (s : InterpTy M Γ A₁ A₂ l) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M (.sort l) p ρ ℓ T) :
    Denotes M A₂ p ρ ℓ T (s.el₂ p ρ h T hT) :=
  elW_closed (elW_of_tyW (denotesTy_sort_lt hT) (s.den₂ p ρ h)) (valueRel_univEl _ _ _)

theorem el_rel {A₁ A₂ : Tm m} {l : Nat} (s : InterpTy M Γ A₁ A₂ l) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M (.sort l) p ρ ℓ T) :
    Related (M.C.S p) (s.el₁ p ρ h T hT) (s.el₂ p ρ h T hT) :=
  valueRel_iff.mp (valueRel_trans (valueRel_symm (valueRel_univEl _ _ (denotesTy_sort_lt hT)))
    (valueRel_trans (valueRel_univIn _ _ (s.rel p ρ h)) (valueRel_univEl _ _ (denotesTy_sort_lt hT))))

end InterpTy

/-! ## Interpretations: the passage between the two forms -/

namespace Interp

variable {m : Nat} {Γ : Ctx m}

/-- **An interpretation of a judgement of a sort as a judgement of types.** -/
def toTy {A₁ A₂ : Tm m} {l : Nat} : Interp M Γ A₁ A₂ (.sort l) → InterpTy M Γ A₁ A₂ l
  | .el s => s.toTy
  | .ty s => s

/-- The code of the first side of a judgement of a sort. -/
def code₁ {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  s.toTy.code₁ p ρ h

/-- The code of the second side of a judgement of a sort. -/
def code₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : (M.C.S p).U l :=
  s.toTy.code₂ p ρ h

theorem den_code₁ {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : DenotesTy M A₁ p ρ l (s.code₁ p ρ h) :=
  s.toTy.den₁ p ρ h

theorem den_code₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : DenotesTy M A₂ p ρ l (s.code₂ p ρ h) :=
  s.toTy.den₂ p ρ h

theorem code_rel {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : (M.C.S p).CodeEq (s.code₁ p ρ h) (s.code₂ p ρ h) :=
  s.toTy.rel p ρ h

/-- The second side denotes the code of the first. -/
theorem den_code₁₂ {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) : DenotesTy M A₂ p ρ l (s.code₁ p ρ h) :=
  s.toTy.den₁₂ p ρ h

/-- **The first side as an element of a code that the type denotes.** -/
def el₁ {e₁ e₂ t : Tm m} : Interp M Γ e₁ e₂ t → (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ →
    {ℓ : Nat} → (T : (M.C.S p).U ℓ) → DenotesTy M t p ρ ℓ T → (M.C.S p).El T
  | .el s, p, ρ, h, _, T, hT => s.el₁ p ρ h T hT
  | .ty s, p, ρ, h, _, T, hT => s.el₁ p ρ h T hT

/-- **The second side as an element of a code that the type denotes.** -/
def el₂ {e₁ e₂ t : Tm m} : Interp M Γ e₁ e₂ t → (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ →
    {ℓ : Nat} → (T : (M.C.S p).U ℓ) → DenotesTy M t p ρ ℓ T → (M.C.S p).El T
  | .el s, p, ρ, h, _, T, hT => s.el₂ p ρ h T hT
  | .ty s, p, ρ, h, _, T, hT => s.el₂ p ρ h T hT

theorem den_el₁ {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    Denotes M e₁ p ρ ℓ T (s.el₁ p ρ h T hT) := by
  cases s with
  | el s => exact s.den_el₁ p ρ h T hT
  | ty s => exact s.den_el₁ p ρ h T hT

theorem den_el₂ {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    Denotes M e₂ p ρ ℓ T (s.el₂ p ρ h T hT) := by
  cases s with
  | el s => exact s.den_el₂ p ρ h T hT
  | ty s => exact s.den_el₂ p ρ h T hT

theorem el_rel {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    Related (M.C.S p) (s.el₁ p ρ h T hT) (s.el₂ p ρ h T hT) := by
  cases s with
  | el s => exact s.el_rel p ρ h T hT
  | ty s => exact s.el_rel p ρ h T hT

theorem el_eqv {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) (p : K.P) (ρ : Valuation M.C p m)
    (h : Valid M Γ p ρ) {ℓ : Nat} (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    (M.C.S p).Eqv T (s.el₁ p ρ h T hT) (s.el₂ p ρ h T hT) :=
  (s.el_rel p ρ h T hT).eqv

/-- **A judgement of elements from elements in a given code**: the way to give the conclusion of a rule. -/
def mk {e₁ e₂ t : Tm m} {ℓ : Nat} (T : (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ → (M.C.S p).U ℓ)
    (x₁ x₂ : (p : K.P) → (ρ : Valuation M.C p m) → (h : Valid M Γ p ρ) → (M.C.S p).El (T p ρ h))
    (hT : ∀ p ρ h, DenotesTy M t p ρ ℓ (T p ρ h))
    (h₁ : ∀ p ρ h, Denotes M e₁ p ρ ℓ (T p ρ h) (x₁ p ρ h))
    (h₂ : ∀ p ρ h, Denotes M e₂ p ρ ℓ (T p ρ h) (x₂ p ρ h))
    (r : ∀ p ρ h, Related (M.C.S p) (x₁ p ρ h) (x₂ p ρ h)) : Interp M Γ e₁ e₂ t :=
  .el { val₁ := fun p ρ h => ⟨ℓ, T p ρ h, x₁ p ρ h⟩, val₂ := fun p ρ h => ⟨ℓ, T p ρ h, x₂ p ρ h⟩,
        den₁ := h₁, den₂ := h₂, rel := fun p ρ h => valueRel_iff.mpr (r p ρ h), ty := hT }

/-- **A judgement of types from codes**: the way to give the conclusion of a rule for a type former. -/
def mkTy {A₁ A₂ : Tm m} {l : Nat}
    (T₁ T₂ : (p : K.P) → (ρ : Valuation M.C p m) → Valid M Γ p ρ → (M.C.S p).U l)
    (h₁ : ∀ p ρ h, DenotesTy M A₁ p ρ l (T₁ p ρ h)) (h₂ : ∀ p ρ h, DenotesTy M A₂ p ρ l (T₂ p ρ h))
    (r : ∀ p ρ h, (M.C.S p).CodeEq (T₁ p ρ h) (T₂ p ρ h)) : Interp M Γ A₁ A₂ (.sort l) :=
  .ty { code₁ := T₁, code₂ := T₂, den₁ := h₁, den₂ := h₂, rel := r }

/-! ## Families and functions of a binder -/

/-- The codes of a judgement of a sort at related valuations are equal. -/
theorem code₁_congr {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) {p : K.P}
    {ρ ρ' : Valuation M.C p m} (h : Valid M Γ p ρ) (h' : Valid M Γ p ρ') (hρ : ValuationRel ρ ρ') :
    (M.C.S p).CodeEq (s.code₁ p ρ h) (s.code₁ p ρ' h') :=
  denotesTy_functional hρ (s.den_code₁ p ρ h) (s.den_code₁ p ρ' h')

/-- The restriction of the code of a judgement of a sort is its code at a valuation related to the restricted one. -/
theorem code₁_res {A₁ A₂ : Tm m} {l : Nat} (s : Interp M Γ A₁ A₂ (.sort l)) {p q : K.P} (hq : K.le q p)
    {ρ : Valuation M.C p m} {ρ₁ : Valuation M.C q m} (h : Valid M Γ p ρ) (h₁ : Valid M Γ q ρ₁)
    (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) :
    (M.C.S q).CodeEq (M.C.resU hq (s.code₁ p ρ h)) (s.code₁ q ρ₁ h₁) :=
  denotesTy_functional (valuationRel_refl _) (denotesTy_res hq hρ (s.den_code₁ p ρ h)) (s.den_code₁ q ρ₁ h₁)

/-- The elements of a judgement at related valuations are related. -/
theorem el₁_congr {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) {p : K.P} {ρ ρ' : Valuation M.C p m}
    (h : Valid M Γ p ρ) (h' : Valid M Γ p ρ') (hρ : ValuationRel ρ ρ') {ℓ ℓ' : Nat} (T : (M.C.S p).U ℓ)
    (T' : (M.C.S p).U ℓ') (hT : DenotesTy M t p ρ ℓ T) (hT' : DenotesTy M t p ρ' ℓ' T') :
    ValueRel M.C ⟨ℓ, T, s.el₁ p ρ h T hT⟩ ⟨ℓ', T', s.el₁ p ρ' h' T' hT'⟩ :=
  denotes_functional hρ (s.den_el₁ p ρ h T hT) (s.den_el₁ p ρ' h' T' hT')

theorem el₂_congr {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) {p : K.P} {ρ ρ' : Valuation M.C p m}
    (h : Valid M Γ p ρ) (h' : Valid M Γ p ρ') (hρ : ValuationRel ρ ρ') {ℓ ℓ' : Nat} (T : (M.C.S p).U ℓ)
    (T' : (M.C.S p).U ℓ') (hT : DenotesTy M t p ρ ℓ T) (hT' : DenotesTy M t p ρ' ℓ' T') :
    ValueRel M.C ⟨ℓ, T, s.el₂ p ρ h T hT⟩ ⟨ℓ', T', s.el₂ p ρ' h' T' hT'⟩ :=
  denotes_functional hρ (s.den_el₂ p ρ h T hT) (s.den_el₂ p ρ' h' T' hT')

/-- The restriction of the element of a judgement is its element at a valuation related to the restricted one. -/
theorem el₁_res {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) {p q : K.P} (hq : K.le q p)
    {ρ : Valuation M.C p m} {ρ₁ : Valuation M.C q m} (h : Valid M Γ p ρ) (h₁ : Valid M Γ q ρ₁)
    (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) {ℓ ℓ' : Nat} (T : (M.C.S p).U ℓ) (T' : (M.C.S q).U ℓ')
    (hT : DenotesTy M t p ρ ℓ T) (hT' : DenotesTy M t q ρ₁ ℓ' T') :
    ValueRel M.C ⟨ℓ, M.C.resU hq T, M.C.resEl hq (s.el₁ p ρ h T hT)⟩ ⟨ℓ', T', s.el₁ q ρ₁ h₁ T' hT'⟩ :=
  denotes_functional (valuationRel_refl _) (denotes_res hq hρ (s.den_el₁ p ρ h T hT)) (s.den_el₁ q ρ₁ h₁ T' hT')

theorem el₂_res {e₁ e₂ t : Tm m} (s : Interp M Γ e₁ e₂ t) {p q : K.P} (hq : K.le q p)
    {ρ : Valuation M.C p m} {ρ₁ : Valuation M.C q m} (h : Valid M Γ p ρ) (h₁ : Valid M Γ q ρ₁)
    (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) {ℓ ℓ' : Nat} (T : (M.C.S p).U ℓ) (T' : (M.C.S q).U ℓ')
    (hT : DenotesTy M t p ρ ℓ T) (hT' : DenotesTy M t q ρ₁ ℓ' T') :
    ValueRel M.C ⟨ℓ, M.C.resU hq T, M.C.resEl hq (s.el₂ p ρ h T hT)⟩ ⟨ℓ', T', s.el₂ q ρ₁ h₁ T' hT'⟩ :=
  denotes_functional (valuationRel_refl _) (denotes_res hq hρ (s.den_el₂ p ρ h T hT)) (s.den_el₂ q ρ₁ h₁ T' hT')

/-- **The Kripke family of codes** of the first side of a judgement of a sort in an extended context. -/
def fam₁ {A : Tm m} {B₁ B₂ : Tm (m + 1)} {l₁ l₂ : Nat} (s : Interp M (Γ.snoc A) B₁ B₂ (.sort l₂))
    (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁)
    (hA : DenotesTy M A p ρ l₁ A₀) : KripkeFamily M.C A₀ l₂ where
  fam hq y := s.code₁ _ (extendAt ρ A₀ hq y) (valid_extendAt h hA hq y)
  resp := fun {_} _ {_ _} r => s.code₁_congr _ _
    (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr (Related.of_eqv r)))
  nat hq h' y := s.code₁_res h' _ _ (valuationRel_extendAt_res A₀ hq h' y)

theorem den_fam₁ {A : Tm m} {B₁ B₂ : Tm (m + 1)} {l₁ l₂ : Nat}
    (s : Interp M (Γ.snoc A) B₁ B₂ (.sort l₂)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ)
    (A₀ : (M.C.S p).U l₁) (hA : DenotesTy M A p ρ l₁ A₀) (q : K.P) (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) :
    DenotesTy M B₁ q (extendAt ρ A₀ hq y) l₂ ((s.fam₁ p ρ h A₀ hA).fam hq y) :=
  s.den_code₁ _ _ _

theorem den_fam₁₂ {A : Tm m} {B₁ B₂ : Tm (m + 1)} {l₁ l₂ : Nat}
    (s : Interp M (Γ.snoc A) B₁ B₂ (.sort l₂)) (p : K.P) (ρ : Valuation M.C p m) (h : Valid M Γ p ρ)
    (A₀ : (M.C.S p).U l₁) (hA : DenotesTy M A p ρ l₁ A₀) (q : K.P) (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) :
    DenotesTy M B₂ q (extendAt ρ A₀ hq y) l₂ ((s.fam₁ p ρ h A₀ hA).fam hq y) :=
  s.den_code₁₂ _ _ _

/-- **The body of a binder as a Kripke dependent function**, from the first side of a judgement in an extended
context, into a family whose values the type of the judgement denotes. -/
def fun₁ {A : Tm m} {B b b' : Tm (m + 1)} {l₁ l₂ : Nat} (sb : Interp M (Γ.snoc A) b b' B) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁) (hA : DenotesTy M A p ρ l₁ A₀)
    (B₀ : KripkeFamily M.C A₀ l₂)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y)) : KripkeFunction M.C A₀ B₀ where
  f hq y := sb.el₁ _ _ (valid_extendAt h hA hq y) _ (hB _ hq y)
  resp := fun {_} _ {_ _} r => Related.hEqv (valueRel_iff.mp (sb.el₁_congr _ _
    (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr (Related.of_eqv r))) _ _ _ _)) _
  nat := fun {_ _} hq h' y => Related.hEqv (valueRel_iff.mp (sb.el₁_res h' _ _
    (valuationRel_extendAt_res A₀ hq h' y) _ _ _ _)) _

/-- The body of a binder as a Kripke dependent function, from the second side. -/
def fun₂ {A : Tm m} {B b b' : Tm (m + 1)} {l₁ l₂ : Nat} (sb : Interp M (Γ.snoc A) b b' B) (p : K.P)
    (ρ : Valuation M.C p m) (h : Valid M Γ p ρ) (A₀ : (M.C.S p).U l₁) (hA : DenotesTy M A p ρ l₁ A₀)
    (B₀ : KripkeFamily M.C A₀ l₂)
    (hB : ∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
      DenotesTy M B q (extendAt ρ A₀ hq y) l₂ (B₀.fam hq y)) : KripkeFunction M.C A₀ B₀ where
  f hq y := sb.el₂ _ _ (valid_extendAt h hA hq y) _ (hB _ hq y)
  resp := fun {_} _ {_ _} r => Related.hEqv (valueRel_iff.mp (sb.el₂_congr _ _
    (valuationRel_extendValuation (valuationRel_refl _) (valueRel_iff.mpr (Related.of_eqv r))) _ _ _ _)) _
  nat := fun {_ _} hq h' y => Related.hEqv (valueRel_iff.mp (sb.el₂_res h' _ _
    (valuationRel_extendAt_res A₀ hq h' y) _ _ _ _)) _

end Interp

end Den

end Full

end SheafModel
