/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.ImpredicativePi

/-!
# The interpretation of the terms

`Denotes M e p ρ ℓ T v`: at the stage `p` and the valuation `ρ` the term `e` has the value `v` in the code `T` of level `ℓ`. It is a
relation, defined by recursion on `e` (T. Streicher, *Semantics of Type Theory*, 1991, for partial interpretations).
`DenotesType M A p ρ ℓ T`: the type `A` has the code `T`. The formers outside the fragment have no value.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}}

section Den

variable {n : Nat} (M : FragmentModel.{v, w} Goal K n)

/-- A value at a stage: a level, a code of that level and an element of it. -/
abbrev Value (p : K.P) : Type w := (ℓ : Nat) × (T : (M.C.S p).U ℓ) × (M.C.S p).El T

/-- Related values: equal levels, equal codes and related elements. -/
def ValueRel {p : K.P} (v w : Value M p) : Prop := ∃ h : v.1 = w.1, Related (M.C.S p) (h ▸ v.2).2 w.2.2

/-- The restriction of a value. -/
def restrictValue {p q : K.P} (h : K.le q p) (v : Value M p) : Value M q :=
  ⟨v.1, M.C.resU h v.2.1, M.C.resEl h v.2.2⟩

variable {M}

theorem valueRel_iff {p : K.P} {ℓ : Nat} {T T' : (M.C.S p).U ℓ} {x : (M.C.S p).El T}
    {x' : (M.C.S p).El T'} : ValueRel M ⟨ℓ, T, x⟩ ⟨ℓ, T', x'⟩ ↔ Related (M.C.S p) x x' :=
  ⟨fun ⟨_, r⟩ => r, fun r => ⟨rfl, r⟩⟩

theorem valueRel_refl {p : K.P} (v : Value M p) : ValueRel M v v := ⟨rfl, Related.refl _⟩

theorem valueRel_symm {p : K.P} {v w : Value M p} (h : ValueRel M v w) : ValueRel M w v := by
  obtain ⟨ℓ, T, x⟩ := v
  obtain ⟨ℓ', T', x'⟩ := w
  obtain ⟨h, related⟩ := h
  change ℓ = ℓ' at h
  subst h
  exact ⟨rfl, Related.symm related⟩

theorem valueRel_trans {p : K.P} {u v w : Value M p} (h : ValueRel M u v) (h' : ValueRel M v w) :
    ValueRel M u w := by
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

theorem valueRel_restrictValue {p q : K.P} (h : K.le q p) {v w : Value M p} (r : ValueRel M v w) :
    ValueRel M (restrictValue M h v) (restrictValue M h w) := by
  obtain ⟨ℓ, T, x⟩ := v
  obtain ⟨ℓ', T', x'⟩ := w
  obtain ⟨e, related⟩ := r
  change ℓ = ℓ' at e
  subst e
  exact ⟨rfl, M.C.resEl_related h related⟩

theorem valueRel_restrictValue_refl {p : K.P} (v : Value M p) : ValueRel M (restrictValue M (K.refl p) v) v :=
  ⟨rfl, M.C.resEl_refl_related _⟩

theorem valueRel_restrictValue_trans {p q s : K.P} (h : K.le q p) (h' : K.le s q) (v : Value M p) :
    ValueRel M (restrictValue M h' (restrictValue M h v)) (restrictValue M (K.trans h' h) v) :=
  ⟨rfl, M.C.resEl_trans_related h h' _⟩

/-- An element as an element of its restriction along the identity. -/
def atRefl (M : FragmentModel.{v, w} Goal K n) {p : K.P} {ℓ : Nat} {A : (M.C.S p).U ℓ} (y : (M.C.S p).El A) :
    (M.C.S p).El (M.C.resU (K.refl p) A) :=
  (M.C.S p).cast ((M.C.S p).codeEq_equiv ℓ |>.symm (M.C.resU_refl A)) y

/-- A numeral as an element of a code equal to the natural numbers. -/
def numIn (M : FragmentModel.{v, w} Goal K n) {p : K.P} {A₀ : (M.C.S p).U 1}
    (cN : (M.C.S p).CodeEq A₀ (M.nat.natC p)) (k : Nat) : (M.C.S p).El A₀ :=
  (M.C.S p).cast ((M.C.S p).codeEq_equiv 1 |>.symm cN) (M.nat.natIn k)

/-- The numeral `k` at a later stage, in the restriction of a code equal to the natural
numbers. -/
abbrev numAt (M : FragmentModel.{v, w} Goal K n) {p q : K.P} {A₀ : (M.C.S p).U 1}
    (cN : (M.C.S p).CodeEq A₀ (M.nat.natC p)) (hq : K.le q p) (k : Nat) :
    (M.C.S q).El (M.C.resU hq A₀) :=
  numIn M ((M.C.S q).codeEq_equiv 1 |>.trans (M.C.resU_congr hq cN) (M.nat.res_nat hq)) k

/-- The proof of `x = y` along the identity restriction. -/
def eqAtRefl (M : FragmentModel.{v, w} Goal K n) {p : K.P} {ℓ : Nat} {A : (M.C.S p).U ℓ} {x y : (M.C.S p).El A}
    (pv : (M.C.S p).El (M.eqC A x y)) :
    (M.C.S p).El (M.eqC (M.C.resU (K.refl p) A) (M.C.resEl (K.refl p) x) (M.C.resEl (K.refl p) y)) :=
  (M.C.S p).cast (M.res_eq (K.refl p)) (M.C.resEl (K.refl p) pv)

/-- Valuations of `m` variables at a stage. -/
abbrev Valuation (M : FragmentModel.{v, w} Goal K n) (p : K.P) (m : Nat) : Type w := Fin m → Value M p

/-- The extension of a valuation by a value for the innermost variable. -/
def extendValuation {p : K.P} {m : Nat} (ρ : Valuation M p m) (v : Value M p) : Valuation M p (m + 1) := fcases v ρ

/-- The restriction of a valuation. -/
def restrictValuation {p q : K.P} (h : K.le q p) {m : Nat} (ρ : Valuation M p m) : Valuation M q m :=
  fun i => restrictValue M h (ρ i)

/-- Related valuations. -/
def ValuationRel {p : K.P} {m : Nat} (ρ ρ' : Valuation M p m) : Prop := ∀ i, ValueRel M (ρ i) (ρ' i)

theorem valuationRel_refl {p : K.P} {m : Nat} (ρ : Valuation M p m) : ValuationRel ρ ρ := fun i => valueRel_refl (ρ i)

theorem valuationRel_extendValuation {p : K.P} {m : Nat} {ρ ρ' : Valuation M p m} (h : ValuationRel ρ ρ') {v v' : Value M p}
    (hv : ValueRel M v v') : ValuationRel (extendValuation ρ v) (extendValuation ρ' v') :=
  fcases hv h

theorem valuationRel_restrictValuation {p q : K.P} (hq : K.le q p) {m : Nat} {ρ ρ' : Valuation M p m} (h : ValuationRel ρ ρ') :
    ValuationRel (restrictValuation hq ρ) (restrictValuation hq ρ') := fun i => valueRel_restrictValue hq (h i)

theorem valuationRel_restrictValuation_refl {p : K.P} {m : Nat} (ρ : Valuation M p m) : ValuationRel (restrictValuation (K.refl p) ρ) ρ :=
  fun i => valueRel_restrictValue_refl (ρ i)

variable (M)

/-- **The Kripke interpretation of terms**, as a relation: `Denotes M e p ρ ℓ T x` says that `e`
denotes at stage `p` and valuation `ρ` the element `x` of the code `T` of level `ℓ`. The codomain
and the body of a binder are interpreted at every later stage `q`, over the restriction of `ρ`
extended by an element of the restriction of the domain (Kripke). Variables, sorts, `Π`, `λ` and
application into `Prop`, `Eq`, `Eq.refl`, `Eq.rec`, `Nat`, `0`, the successor and `Nat.rec` have
denotations; the other formers have none. -/
def Denotes : {m : Nat} → Tm m → (p : K.P) → Valuation M p m → (ℓ : Nat) → (T : (M.C.S p).U ℓ) →
    (M.C.S p).El T → Prop
  | _, .var i, _, ρ, ℓ, T, x => ValueRel M (ρ i) ⟨ℓ, T, x⟩
  | _, .sort l, p, _, ℓ, T, x => ∃ (h₀ : l < n) (h₁ : l + 1 < n),
      ValueRel M ⟨l + 2, M.univ p (l + 1) h₁, M.univIn h₁ (M.univ p l h₀)⟩ ⟨ℓ, T, x⟩
  | _, .pi l₁ l₂ A B, p, ρ, ℓ, T, x => ∃ (hb₁ : l₁ ≤ n) (hb₂ : l₂ ≤ n)
      (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂),
      (∃ (h : l₁ < n) (a : (M.C.S p).El (M.univ p l₁ h)), Denotes A p ρ (l₁ + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) A₀) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        ∃ (h : l₂ < n) (a : (M.C.S q).El (M.univ q l₂ h)),
          Denotes B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) (l₂ + 1) _ a ∧
          (M.C.S q).CodeEq (M.univOut h a) (B₀.fam hq y)) ∧
      ∃ h : TypeTheory.imax l₁ l₂ < n, ValueRel M ⟨TypeTheory.imax l₁ l₂ + 1, M.univ p (TypeTheory.imax l₁ l₂) h,
        M.univIn h (piFamily M l₂ hb₁ hb₂ A₀ B₀)⟩ ⟨ℓ, T, x⟩
  | _, .lam l₁ l₂ A B b, p, ρ, ℓ, T, x => ∃ (hb₁ : l₁ ≤ n) (hb₂ : l₂ ≤ n)
      (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂) (f : KripkeFunction M.C A₀ B₀),
      (∃ (h : l₁ < n) (a : (M.C.S p).El (M.univ p l₁ h)), Denotes A p ρ (l₁ + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) A₀) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        ∃ (h : l₂ < n) (a : (M.C.S q).El (M.univ q l₂ h)),
          Denotes B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) (l₂ + 1) _ a ∧
          (M.C.S q).CodeEq (M.univOut h a) (B₀.fam hq y)) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        Denotes b q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) l₂ (B₀.fam hq y) (f.f hq y)) ∧
      ValueRel M ⟨TypeTheory.imax l₁ l₂, piFamily M l₂ hb₁ hb₂ A₀ B₀, lamFamily M hb₁ hb₂ f⟩ ⟨ℓ, T, x⟩
  | _, .app _ (_ + 1) _ _ _ _, _, _, _, _, _ => False
  | _, .app l₁ 0 A B f a, p, ρ, ℓ, T, x => ∃ (hb₁ : l₁ ≤ n) (hb₂ : 0 ≤ n)
      (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ 0) (F : (M.C.S p).El (piFamily M 0 hb₁ hb₂ A₀ B₀))
      (y : (M.C.S p).El A₀),
      (∃ (h : l₁ < n) (a : (M.C.S p).El (M.univ p l₁ h)), Denotes A p ρ (l₁ + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) A₀) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        ∃ (h : 0 < n) (a : (M.C.S q).El (M.univ q 0 h)),
          Denotes B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩) (0 + 1) _ a ∧
          (M.C.S q).CodeEq (M.univOut h a) (B₀.fam hq y)) ∧
      Denotes f p ρ 0 _ F ∧ Denotes a p ρ l₁ A₀ y ∧
      ValueRel M ⟨0, B₀.fam (K.refl p) (atRefl M y), (appProp M hb₁ hb₂ F).f (K.refl p) (atRefl M y)⟩
        ⟨ℓ, T, x⟩
  | _, .nat, p, _, ℓ, T, x => ∃ h₁ : 1 < n,
      ValueRel M ⟨2, M.univ p 1 h₁, M.univIn h₁ (M.nat.natC p)⟩ ⟨ℓ, T, x⟩
  | _, .zero, p, _, ℓ, T, x => ValueRel M ⟨1, M.nat.natC p, M.nat.natIn 0⟩ ⟨ℓ, T, x⟩
  | _, .succ e, p, ρ, ℓ, T, x => ∃ x₀ : (M.C.S p).El (M.nat.natC p),
      Denotes e p ρ 1 (M.nat.natC p) x₀ ∧ ValueRel M ⟨1, M.nat.natC p, M.localSucc x₀⟩ ⟨ℓ, T, x⟩
  | _, .natRec l C z s e, p, ρ, ℓ, T, x => ∃ (A₀ : (M.C.S p).U 1)
      (cN : (M.C.S p).CodeEq A₀ (M.nat.natC p)) (C₀ : KripkeFamily M.C A₀ l)
      (z₀ : ∀ {q : K.P} (hq : K.le q p), (M.C.S q).El (C₀.fam hq (numAt M cN hq 0)))
      (s₀ : ∀ {q : K.P} (hq : K.le q p) (k : Nat), (M.C.S q).El (C₀.fam hq (numAt M cN hq k)) →
        (M.C.S q).El (C₀.fam hq (numAt M cN hq (k + 1))))
      (x₀ : (M.C.S p).El (M.nat.natC p)) (v : (M.C.S p).El (C₀.at ((M.C.S p).cast
        (((M.C.S p).codeEq_equiv 1).symm cN) x₀))),
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        ∃ (h : l < n) (a : (M.C.S q).El (M.univ q l h)),
          Denotes C q (extendValuation (restrictValuation hq ρ) ⟨1, M.C.resU hq A₀, y⟩) (l + 1) _ a ∧
          (M.C.S q).CodeEq (M.univOut h a) (C₀.fam hq y)) ∧
      (∀ (q : K.P) (hq : K.le q p), Denotes z q (restrictValuation hq ρ) l _ (z₀ hq)) ∧
      (∀ (q : K.P) (hq : K.le q p) (k : Nat) (y : (M.C.S q).El (C₀.fam hq (numAt M cN hq k))),
        Denotes s q (extendValuation (extendValuation (restrictValuation hq ρ) ⟨1, M.C.resU hq A₀, numAt M cN hq k⟩)
          ⟨l, C₀.fam hq (numAt M cN hq k), y⟩) l _ (s₀ hq k y)) ∧
      Denotes e p ρ 1 (M.nat.natC p) x₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (k : Nat), Related (M.C.S q) (M.C.resEl hq x₀) (M.nat.natIn k) →
        Related (M.C.S q) (M.C.resEl hq v)
          (Nat.rec (motive := fun k => (M.C.S q).El (C₀.fam hq (numAt M cN hq k)))
            (z₀ hq) (s₀ hq) k)) ∧
      ValueRel M ⟨l, _, v⟩ ⟨ℓ, T, x⟩
  | _, .letE _ v b, p, ρ, ℓ, T, x => ∃ w : Value M p, Denotes v p ρ w.1 w.2.1 w.2.2 ∧
      Denotes b p (extendValuation ρ w) ℓ T x
  | _, .eq l A a b, p, ρ, ℓ, T, x => ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l) (x₀ y₀ : (M.C.S p).El A₀),
      (∃ (h : l < n) (c : (M.C.S p).El (M.univ p l h)), Denotes A p ρ (l + 1) _ c ∧
        (M.C.S p).CodeEq (M.univOut h c) A₀) ∧
      Denotes a p ρ l A₀ x₀ ∧ Denotes b p ρ l A₀ y₀ ∧
      ValueRel M ⟨1, M.univ p 0 h0, M.univIn h0 (M.eqC A₀ x₀ y₀)⟩ ⟨ℓ, T, x⟩
  | _, .refl l A a, p, ρ, ℓ, T, x => ∃ (A₀ : (M.C.S p).U l) (x₀ : (M.C.S p).El A₀),
      (∃ (h : l < n) (c : (M.C.S p).El (M.univ p l h)), Denotes A p ρ (l + 1) _ c ∧
        (M.C.S p).CodeEq (M.univOut h c) A₀) ∧
      Denotes a p ρ l A₀ x₀ ∧
      ValueRel M ⟨0, M.eqC A₀ x₀ x₀, M.eq_intro ((M.C.S p).eqv_refl A₀ x₀)⟩ ⟨ℓ, T, x⟩
  | _, .eqRec l₁ l A a C r b pf, p, ρ, ℓ, T, x => ∃ (A₀ : (M.C.S p).U l₁)
      (x₀ y₀ : (M.C.S p).El A₀)
      (C₀ : ∀ {q : K.P} (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        (M.C.S q).El (M.eqC (M.C.resU hq A₀) (M.C.resEl hq x₀) y) → (M.C.S q).U l)
      (r₀ : (M.C.S p).El (C₀ (K.refl p) (M.C.resEl (K.refl p) x₀)
        (M.eq_intro ((M.C.S p).eqv_refl _ _))))
      (pv : (M.C.S p).El (M.eqC A₀ x₀ y₀))
      (cC : (M.C.S p).CodeEq (C₀ (K.refl p) (M.C.resEl (K.refl p) x₀)
        (M.eq_intro ((M.C.S p).eqv_refl _ _))) (C₀ (K.refl p) (M.C.resEl (K.refl p) y₀) (eqAtRefl M pv))),
      (∃ (h : l₁ < n) (c : (M.C.S p).El (M.univ p l₁ h)), Denotes A p ρ (l₁ + 1) _ c ∧
        (M.C.S p).CodeEq (M.univOut h c) A₀) ∧
      Denotes a p ρ l₁ A₀ x₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀))
        (e : (M.C.S q).El (M.eqC (M.C.resU hq A₀) (M.C.resEl hq x₀) y)),
        ∃ (h : l < n) (c : (M.C.S q).El (M.univ q l h)),
          Denotes C q (extendValuation (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)
            ⟨0, M.eqC (M.C.resU hq A₀) (M.C.resEl hq x₀) y, e⟩) (l + 1) _ c ∧
          (M.C.S q).CodeEq (M.univOut h c) (C₀ hq y e)) ∧
      Denotes r p ρ l _ r₀ ∧ Denotes b p ρ l₁ A₀ y₀ ∧ Denotes pf p ρ 0 _ pv ∧
      ValueRel M ⟨l, C₀ (K.refl p) (M.C.resEl (K.refl p) y₀) (eqAtRefl M pv), (M.C.S p).cast cC r₀⟩
        ⟨ℓ, T, x⟩
  | _, .sig _ _ _ _, _, _, _, _, _ => False
  | _, .pair _ _ _ _ _ _, _, _, _, _, _ => False
  | _, .fst _ _ _ _ _, _, _, _, _, _ => False
  | _, .snd _ _ _ _ _, _, _, _, _, _ => False
  | _, .quot _ _ _, _, _, _, _, _ => False
  | _, .quotMk _ _ _ _, _, _, _, _, _ => False
  | _, .quotSound _ _ _ _ _ _, _, _, _, _, _ => False
  | _, .quotLift _ _ _ _ _ _ _ _, _, _, _, _, _ => False
  | _, .quotInd _ _ _ _ _ _, _, _, _, _, _ => False
  | _, .sum l A B, p, ρ, ℓ, T, x => ∃ (h₀ : 1 ≤ l) (hl : l ≤ n) (h₁ : l < n)
      (A₀ B₀ : (M.C.S p).U l),
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes A p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) A₀) ∧
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes B p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) B₀) ∧
      ValueRel M ⟨l + 1, M.univ p l h₁, M.univIn h₁ (M.sumCode h₀ hl A₀ B₀)⟩ ⟨ℓ, T, x⟩
  | _, .inl l A B a, p, ρ, ℓ, T, x => ∃ (h₀ : 1 ≤ l) (hl : l ≤ n) (A₀ B₀ : (M.C.S p).U l)
      (y : (M.C.S p).El A₀),
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes A p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) A₀) ∧
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes B p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) B₀) ∧
      Denotes a p ρ l A₀ y ∧
      ValueRel M ⟨l, M.sumCode h₀ hl A₀ B₀, M.inlEl (h₁ := h₀) (h := hl) (B := B₀) y⟩ ⟨ℓ, T, x⟩
  | _, .inr l A B b, p, ρ, ℓ, T, x => ∃ (h₀ : 1 ≤ l) (hl : l ≤ n) (A₀ B₀ : (M.C.S p).U l)
      (y : (M.C.S p).El B₀),
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes A p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) A₀) ∧
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes B p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) B₀) ∧
      Denotes b p ρ l B₀ y ∧
      ValueRel M ⟨l, M.sumCode h₀ hl A₀ B₀, M.inrEl (h₁ := h₀) (h := hl) (A := A₀) y⟩ ⟨ℓ, T, x⟩
  | _, .sumRec l l' A B C c₁ c₂ e, p, ρ, ℓ, T, x => ∃ (h₀ : 1 ≤ l) (hl : l ≤ n)
      (A₀ B₀ S₀ : (M.C.S p).U l)
      (_cS : (M.C.S p).CodeEq S₀ (M.sumCode h₀ hl A₀ B₀)) (C₀ : KripkeFamily M.C S₀ l') (s : (M.C.S p).El S₀),
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes A p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) A₀) ∧
      (∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes B p ρ (l + 1) _ a ∧
        (M.C.S p).CodeEq (M.univOut h a) B₀) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq S₀)),
        ∃ (h : l' < n) (a : (M.C.S q).El (M.univ q l' h)),
          Denotes C q (extendValuation (restrictValuation hq ρ) ⟨l, M.C.resU hq S₀, y⟩) (l' + 1) _ a ∧
          (M.C.S q).CodeEq (M.univOut h a) (C₀.fam hq y)) ∧
      Denotes e p ρ l S₀ s ∧
      ∃ v : (M.C.S p).El (C₀.at s),
        (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
          Related (M.C.S q) (M.C.resEl hq s) (M.inlEl (h₁ := h₀) (h := hl) (B := M.C.resU hq B₀) y) →
          Denotes c₁ q (extendValuation (restrictValuation hq ρ) ⟨l, M.C.resU hq A₀, y⟩) l' (M.C.resU hq (C₀.at s))
            (M.C.resEl hq v)) ∧
        (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq B₀)),
          Related (M.C.S q) (M.C.resEl hq s) (M.inrEl (h₁ := h₀) (h := hl) (A := M.C.resU hq A₀) y) →
          Denotes c₂ q (extendValuation (restrictValuation hq ρ) ⟨l, M.C.resU hq B₀, y⟩) l' (M.C.resU hq (C₀.at s))
            (M.C.resEl hq v)) ∧
        ValueRel M ⟨l', C₀.at s, v⟩ ⟨ℓ, T, x⟩
  | _, .unit l, p, _, ℓ, T, x => ∃ (h₀ : 1 ≤ l) (hl : l ≤ n) (h₁ : l < n),
      ValueRel M ⟨l + 1, M.univ p l h₁, M.univIn h₁ (M.unitCode p h₀ hl)⟩ ⟨ℓ, T, x⟩
  | _, .star l, p, _, ℓ, T, x => ∃ (h₀ : 1 ≤ l) (hl : l ≤ n),
      ValueRel M ⟨l, M.unitCode p h₀ hl, M.starEl p h₀ hl⟩ ⟨ℓ, T, x⟩

/-- `e` denotes the code `A₀` of level `l` at stage `p` (as an element of the universe code). -/
def DenotesType {m : Nat} (e : Tm m) (p : K.P) (ρ : Valuation M p m) (l : Nat) (A₀ : (M.C.S p).U l) : Prop :=
  ∃ (h : l < n) (a : (M.C.S p).El (M.univ p l h)), Denotes M e p ρ (l + 1) _ a ∧
    (M.C.S p).CodeEq (M.univOut h a) A₀

variable {M}

end Den

end SheafModel
