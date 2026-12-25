/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRel

/-!
# The interpretation of the terms in a full model

The terms of `TypeTheory.Tm` are interpreted in a `FullModelCore Goal K n` by a relation, defined by recursion on the term
(T. Streicher, *Semantics of Type Theory*, 1991, for partial interpretations). A relation and not a function: the value of
a binder is a family over all later stages that exists only when the body has values, and the codes of a model are
compared by a relation, not by equality. Recursion on the term and not on a derivation: the rules of substitution and of
the coherence of annotations speak about terms.

A term has a value in one of two modes (`SemVal`): an element of a code (`SemVal.el`) or a code (`SemVal.ty`).

* `Canon M e p ρ c`: the canonical value of `e` at the stage `p` and the valuation `ρ`. A type former (`Sort`, `Π`, `Σ`,
  `Nat`, `Eq`, quotients, sums, the unit type) has a code as canonical value; every other term has an element.
* `Denotes M e p ρ ℓ T x`: `e` denotes the element `x` of the code `T` of level `ℓ`. Either `x` is related to a canonical
  element, or `e` has a canonical code `T₀` of a level `l₀ < n` and `x` is related to the element `univIn T₀` of the
  universe of level `l₀`.
* `DenotesTy M e p ρ ℓ T`: `e` denotes the code `T` of level `ℓ`. Either `T` is equal to a canonical code, or `ℓ < n` and
  `e` has a canonical element `a` of the universe of level `ℓ` with `univOut a` equal to `T`.

So `Sort l` denotes a code when `l < n`, and it denotes an element only when `l + 1 < n`: with `n` universes the sort
`Sort (n - 1)` is a type and not a term. A `Π`-type over a type of any level denotes a code.

The quotient formers have values when the model has the universe of propositions (`0 < n`): the relation of a
quotient is the Kripke relation of the value of the term `r : A → A → Sort 0` (`FullModelCore.relOf`). The proofs
`Quot.sound` and `Quot.ind` denote every element of their proposition, and the proof that the function of `Quot.lift`
respects the relation enters as a property of the value of the function.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat}

/-! ## Values -/

section Values

variable (C : KripkeCore.{v, w} K)

/-- An element at a stage: a level, a code of that level and an element of it. -/
abbrev Value (p : K.P) : Type w := (ℓ : Nat) × (T : (C.S p).U ℓ) × (C.S p).El T

/-- A code at a stage with its level. -/
abbrev TyVal (p : K.P) : Type w := (ℓ : Nat) × (C.S p).U ℓ

/-- Related elements: equal levels, equal codes and related elements. -/
def ValueRel {p : K.P} (v w : Value C p) : Prop := ∃ h : v.1 = w.1, Related (C.S p) (h ▸ v.2).2 w.2.2

/-- Equal codes of equal levels. -/
def TyRel {p : K.P} (v w : TyVal C p) : Prop := ∃ h : v.1 = w.1, (C.S p).CodeEq (h ▸ v.2) w.2

/-- **A semantic value** at a stage: an element of a code, or a code. -/
inductive SemVal (p : K.P) : Type w
  | el (ℓ : Nat) (T : (C.S p).U ℓ) (x : (C.S p).El T) : SemVal p
  | ty (ℓ : Nat) (T : (C.S p).U ℓ) : SemVal p

/-- Related semantic values: related elements, or equal codes. An element and a code are not related. -/
def SemRel {p : K.P} : SemVal C p → SemVal C p → Prop
  | .el ℓ T x, .el ℓ' T' x' => ValueRel C ⟨ℓ, T, x⟩ ⟨ℓ', T', x'⟩
  | .ty ℓ T, .ty ℓ' T' => TyRel C ⟨ℓ, T⟩ ⟨ℓ', T'⟩
  | .el _ _ _, .ty _ _ => False
  | .ty _ _, .el _ _ _ => False

/-- The restriction of a semantic value. -/
def SemVal.res {p q : K.P} (h : K.le q p) : SemVal C p → SemVal C q
  | .el ℓ T x => .el ℓ (C.resU h T) (C.resEl h x)
  | .ty ℓ T => .ty ℓ (C.resU h T)

/-- The closure of a set of semantic values under the relation. -/
def cl {p : K.P} (P : SemVal C p → Prop) (s : SemVal C p) : Prop := ∃ c, P c ∧ SemRel C c s

/-- The restriction of an element. -/
def restrictValue {p q : K.P} (h : K.le q p) (v : Value C p) : Value C q :=
  ⟨v.1, C.resU h v.2.1, C.resEl h v.2.2⟩

/-- Valuations of `m` variables at a stage. -/
abbrev Valuation (p : K.P) (m : Nat) : Type w := Fin m → Value C p

variable {C}

/-- The extension of a valuation by a value for the innermost variable. -/
def extendValuation {p : K.P} {m : Nat} (ρ : Valuation C p m) (v : Value C p) : Valuation C p (m + 1) :=
  fcases v ρ

/-- The restriction of a valuation. -/
def restrictValuation {p q : K.P} (h : K.le q p) {m : Nat} (ρ : Valuation C p m) : Valuation C q m :=
  fun i => restrictValue C h (ρ i)

/-- Related valuations. -/
def ValuationRel {p : K.P} {m : Nat} (ρ ρ' : Valuation C p m) : Prop := ∀ i, ValueRel C (ρ i) (ρ' i)

end Values

/-! ## The two modes -/

section Den

variable (M : FullModelCore.{v, w} Goal K n)

/-- **An element from a set of canonical values**: a canonical element up to the relation, or the element
`univIn T₀` of a universe for a canonical code `T₀` of a level below `n`. -/
def elW {p : K.P} (P : SemVal M.C p → Prop) (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T) : Prop :=
  cl M.C P (.el ℓ T x) ∨
    ∃ (l₀ : Nat) (T₀ : (M.C.S p).U l₀) (h : l₀ < n), cl M.C P (.ty l₀ T₀) ∧
      ValueRel M.C ⟨l₀ + 1, M.univ.univ p l₀ h, M.univ.univIn h T₀⟩ ⟨ℓ, T, x⟩

/-- **A code from a set of canonical values**: a canonical code up to the equality of codes, or `univOut a` for a
canonical element `a` of a universe. -/
def tyW {p : K.P} (P : SemVal M.C p → Prop) (ℓ : Nat) (T : (M.C.S p).U ℓ) : Prop :=
  cl M.C P (.ty ℓ T) ∨
    ∃ (h : ℓ < n) (a : (M.C.S p).El (M.univ.univ p ℓ h)), cl M.C P (.el (ℓ + 1) (M.univ.univ p ℓ h) a) ∧
      (M.C.S p).CodeEq (M.univ.univOut h a) T

/-- **The canonical value of a term** at a stage and a valuation, by recursion on the term. The codomain and the body
of a binder have values at every later stage `q`, over the restriction of the valuation extended by an element of the
restriction of the domain. -/
def Canon : {m : Nat} → Tm m → (p : K.P) → Valuation M.C p m → SemVal M.C p → Prop
  | _, .var i, _, ρ, c => c = .el (ρ i).1 (ρ i).2.1 (ρ i).2.2
  | _, .sort l, p, _, c => ∃ h : l < n, c = .ty (l + 1) (M.univ.univ p l h)
  | _, .pi l₁ l₂ A B, p, ρ, c => ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂),
      tyW M (Canon A p ρ) l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        tyW M (Canon B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)) ∧
      c = .ty (TypeTheory.imax l₁ l₂) (M.pi.pi rfl A₀ B₀)
  | _, .lam l₁ l₂ A B b, p, ρ, c => ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂)
      (f : KripkeFunction M.C A₀ B₀),
      tyW M (Canon A p ρ) l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        tyW M (Canon B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        elW M (Canon b q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)
          (f.f hq y)) ∧
      c = .el (TypeTheory.imax l₁ l₂) (M.pi.pi rfl A₀ B₀) (M.pi.lam rfl f)
  | _, .app l₁ l₂ A B f a, p, ρ, c => ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂)
      (F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l₁ l₂ = TypeTheory.imax l₁ l₂) A₀ B₀))
      (y : (M.C.S p).El A₀),
      tyW M (Canon A p ρ) l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        tyW M (Canon B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)) ∧
      elW M (Canon f p ρ) (TypeTheory.imax l₁ l₂) (M.pi.pi rfl A₀ B₀) F ∧
      elW M (Canon a p ρ) l₁ A₀ y ∧
      c = .el l₂ (B₀.fam (K.refl p) (atR M.C y)) ((M.pi.app rfl F).f (K.refl p) (atR M.C y))
  | _, .nat, p, _, c => c = .ty 1 (M.nat.natC p)
  | _, .zero, p, _, c => c = .el 1 (M.nat.natC p) (M.nat.zero p)
  | _, .succ e, p, ρ, c => ∃ x₀ : (M.C.S p).El (M.nat.natC p),
      elW M (Canon e p ρ) 1 (M.nat.natC p) x₀ ∧
      c = .el 1 (M.C.resU (K.refl p) (M.nat.natC p)) ((M.nat.succ p).f (K.refl p) (atR M.C x₀))
  | _, .natRec l C z s e, p, ρ, c => ∃ (C₀ : KripkeFamily M.C (M.nat.natC p) l)
      (z₀ : (M.C.S p).El (C₀.at (M.nat.zero p))) (s₀ : StepSection M.C C₀ (M.nat.succ p))
      (x₀ : (M.C.S p).El (M.nat.natC p)),
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.nat.natC p))),
        tyW M (Canon C q (extendValuation (restrictValuation hq ρ) ⟨1, M.C.resU hq (M.nat.natC p), y⟩)) l
          (C₀.fam hq y)) ∧
      elW M (Canon z p ρ) l (C₀.at (M.nat.zero p)) z₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (k : (M.C.S q).El (M.C.resU hq (M.nat.natC p)))
        (y : (M.C.S q).El (C₀.fam hq k)),
        elW M (Canon s q (extendValuation (extendValuation (restrictValuation hq ρ)
          ⟨1, M.C.resU hq (M.nat.natC p), k⟩) ⟨l, C₀.fam hq k, y⟩)) l
          (C₀.fam hq ((M.nat.succ p).f hq k)) (s₀.f hq k y)) ∧
      elW M (Canon e p ρ) 1 (M.nat.natC p) x₀ ∧
      c = .el l (C₀.fam (K.refl p) (atR M.C x₀)) ((M.nat.natRec C₀ z₀ s₀).f (K.refl p) (atR M.C x₀))
  | _, .letE _ v b, p, ρ, c => ∃ (w : Value M.C p) (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T),
      elW M (Canon v p ρ) w.1 w.2.1 w.2.2 ∧ elW M (Canon b p (extendValuation ρ w)) ℓ T x ∧ c = .el ℓ T x
  | _, .eq l A a b, p, ρ, c => ∃ (A₀ : (M.C.S p).U l) (x₀ y₀ : (M.C.S p).El A₀),
      tyW M (Canon A p ρ) l A₀ ∧ elW M (Canon a p ρ) l A₀ x₀ ∧ elW M (Canon b p ρ) l A₀ y₀ ∧
      c = .ty 0 (M.eq.eq A₀ x₀ y₀)
  | _, .refl l A a, p, ρ, c => ∃ (A₀ : (M.C.S p).U l) (x₀ : (M.C.S p).El A₀),
      tyW M (Canon A p ρ) l A₀ ∧ elW M (Canon a p ρ) l A₀ x₀ ∧
      c = .el 0 (M.eq.eq A₀ x₀ x₀) (M.eq.eq_intro ((M.C.S p).eqv_refl A₀ x₀))
  | _, .eqRec _ _ _ _ _ r _ _, p, ρ, c => ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T),
      elW M (Canon r p ρ) ℓ T x ∧ c = .el ℓ T x
  | _, .sig l₁ l₂ A B, p, ρ, c => ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂),
      tyW M (Canon A p ρ) l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        tyW M (Canon B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)) ∧
      c = .ty (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀)
  | _, .pair l₁ l₂ A B a b, p, ρ, c => ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂)
      (a₀ : (M.C.S p).El A₀) (b₀ : (M.C.S p).El (B₀.at a₀)),
      tyW M (Canon A p ρ) l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        tyW M (Canon B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)) ∧
      elW M (Canon a p ρ) l₁ A₀ a₀ ∧ elW M (Canon b p ρ) l₂ (B₀.at a₀) b₀ ∧
      c = .el (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀) (M.sig.pair rfl a₀ b₀)
  | _, .fst l₁ l₂ A B e, p, ρ, c => ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂)
      (P : (M.C.S p).El (M.sig.sig (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂)) A₀ B₀)),
      tyW M (Canon A p ρ) l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        tyW M (Canon B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)) ∧
      elW M (Canon e p ρ) (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀) P ∧
      c = .el l₁ A₀ (M.sig.fst rfl P)
  | _, .snd l₁ l₂ A B e, p, ρ, c => ∃ (A₀ : (M.C.S p).U l₁) (B₀ : KripkeFamily M.C A₀ l₂)
      (P : (M.C.S p).El (M.sig.sig (rfl : max 1 (max l₁ l₂) = max 1 (max l₁ l₂)) A₀ B₀)),
      tyW M (Canon A p ρ) l₁ A₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        tyW M (Canon B q (extendValuation (restrictValuation hq ρ) ⟨l₁, M.C.resU hq A₀, y⟩)) l₂ (B₀.fam hq y)) ∧
      elW M (Canon e p ρ) (max 1 (max l₁ l₂)) (M.sig.sig rfl A₀ B₀) P ∧
      c = .el l₂ (B₀.at (M.sig.fst rfl P)) (M.sig.snd rfl P)
  | _, .quot l A r, p, ρ, c => ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l) (r₀ : (M.C.S p).El (M.relCode h0 A₀)),
      tyW M (Canon A p ρ) l A₀ ∧ elW M (Canon r p ρ) _ (M.relCode h0 A₀) r₀ ∧
      c = .ty l (M.quot.quot A₀ (M.relOf h0 r₀))
  | _, .quotMk l A r a, p, ρ, c => ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l) (r₀ : (M.C.S p).El (M.relCode h0 A₀))
      (a₀ : (M.C.S p).El A₀),
      tyW M (Canon A p ρ) l A₀ ∧ elW M (Canon r p ρ) _ (M.relCode h0 A₀) r₀ ∧ elW M (Canon a p ρ) l A₀ a₀ ∧
      c = .el l (M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)))
        ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀))
  | _, .quotSound l A r a b _, p, ρ, c => ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l)
      (r₀ : (M.C.S p).El (M.relCode h0 A₀)) (a₀ b₀ : (M.C.S p).El A₀)
      (w : (M.C.S p).El (M.eq.eq (M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)))
        ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀))
        ((M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C b₀)))),
      tyW M (Canon A p ρ) l A₀ ∧ elW M (Canon r p ρ) _ (M.relCode h0 A₀) r₀ ∧ elW M (Canon a p ρ) l A₀ a₀ ∧
      elW M (Canon b p ρ) l A₀ b₀ ∧ c = .el 0 _ w
  | _, .quotLift l l₂ A r B f _ e, p, ρ, c => ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l)
      (r₀ : (M.C.S p).El (M.relCode h0 A₀)) (B₀ : (M.C.S p).U l₂)
      (F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) A₀ (constFamily M.C A₀ B₀)))
      (hf : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)),
        (M.C.S q).El ((M.relOf h0 r₀).rel h a b) → (M.C.S q).Eqv _ ((M.pi.app rfl F).f h a) ((M.pi.app rfl F).f h b))
      (x₀ : (M.C.S p).El (M.quot.quot A₀ (M.relOf h0 r₀))),
      tyW M (Canon A p ρ) l A₀ ∧ elW M (Canon r p ρ) _ (M.relCode h0 A₀) r₀ ∧ tyW M (Canon B p ρ) l₂ B₀ ∧
      elW M (Canon f p ρ) _ (M.pi.pi rfl A₀ (constFamily M.C A₀ B₀)) F ∧
      elW M (Canon e p ρ) l (M.quot.quot A₀ (M.relOf h0 r₀)) x₀ ∧
      c = .el l₂ (M.C.resU (K.refl p) B₀)
        ((M.quot.lift (M.relOf h0 r₀) B₀ (M.pi.app rfl F) hf).f (K.refl p) (atR M.C x₀))
  | _, .quotInd l A r β _ e, p, ρ, c => ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l)
      (r₀ : (M.C.S p).El (M.relCode h0 A₀)) (β₀ : KripkeFamily M.C (M.quot.quot A₀ (M.relOf h0 r₀)) 0)
      (x₀ : (M.C.S p).El (M.quot.quot A₀ (M.relOf h0 r₀)))
      (w : (M.C.S p).El (β₀.fam (K.refl p) (atR M.C x₀))),
      tyW M (Canon A p ρ) l A₀ ∧ elW M (Canon r p ρ) _ (M.relCode h0 A₀) r₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.quot.quot A₀ (M.relOf h0 r₀)))),
        tyW M (Canon β q (extendValuation (restrictValuation hq ρ)
          ⟨l, M.C.resU hq (M.quot.quot A₀ (M.relOf h0 r₀)), y⟩)) 0 (β₀.fam hq y)) ∧
      elW M (Canon e p ρ) l (M.quot.quot A₀ (M.relOf h0 r₀)) x₀ ∧ c = .el 0 _ w
  | _, .sum l A B, p, ρ, c => ∃ (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l),
      tyW M (Canon A p ρ) l A₀ ∧ tyW M (Canon B p ρ) l B₀ ∧ c = .ty l (M.sum.sum h₀ A₀ B₀)
  | _, .inl l A B a, p, ρ, c => ∃ (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l) (a₀ : (M.C.S p).El A₀),
      tyW M (Canon A p ρ) l A₀ ∧ tyW M (Canon B p ρ) l B₀ ∧ elW M (Canon a p ρ) l A₀ a₀ ∧
      c = .el l (M.C.resU (K.refl p) (M.sum.sum h₀ A₀ B₀)) ((M.sum.inl h₀ A₀ B₀).f (K.refl p) (atR M.C a₀))
  | _, .inr l A B b, p, ρ, c => ∃ (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l) (b₀ : (M.C.S p).El B₀),
      tyW M (Canon A p ρ) l A₀ ∧ tyW M (Canon B p ρ) l B₀ ∧ elW M (Canon b p ρ) l B₀ b₀ ∧
      c = .el l (M.C.resU (K.refl p) (M.sum.sum h₀ A₀ B₀)) ((M.sum.inr h₀ A₀ B₀).f (K.refl p) (atR M.C b₀))
  | _, .sumRec l l' A B C c₁ c₂ e, p, ρ, c => ∃ (h₀ : 1 ≤ l) (A₀ B₀ : (M.C.S p).U l)
      (C₀ : KripkeFamily M.C (M.sum.sum h₀ A₀ B₀) l')
      (L : KripkeSection M.C A₀ (fun h a => C₀.fam h ((M.sum.inl h₀ A₀ B₀).f h a)))
      (R : KripkeSection M.C B₀ (fun h b => C₀.fam h ((M.sum.inr h₀ A₀ B₀).f h b)))
      (s₀ : (M.C.S p).El (M.sum.sum h₀ A₀ B₀)),
      tyW M (Canon A p ρ) l A₀ ∧ tyW M (Canon B p ρ) l B₀ ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq (M.sum.sum h₀ A₀ B₀))),
        tyW M (Canon C q (extendValuation (restrictValuation hq ρ)
          ⟨l, M.C.resU hq (M.sum.sum h₀ A₀ B₀), y⟩)) l' (C₀.fam hq y)) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)),
        elW M (Canon c₁ q (extendValuation (restrictValuation hq ρ) ⟨l, M.C.resU hq A₀, y⟩)) l'
          (C₀.fam hq ((M.sum.inl h₀ A₀ B₀).f hq y)) (L.f hq y)) ∧
      (∀ (q : K.P) (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq B₀)),
        elW M (Canon c₂ q (extendValuation (restrictValuation hq ρ) ⟨l, M.C.resU hq B₀, y⟩)) l'
          (C₀.fam hq ((M.sum.inr h₀ A₀ B₀).f hq y)) (R.f hq y)) ∧
      elW M (Canon e p ρ) l (M.sum.sum h₀ A₀ B₀) s₀ ∧
      c = .el l' (C₀.fam (K.refl p) (atR M.C s₀)) ((M.sum.sumRec h₀ C₀ L R).f (K.refl p) (atR M.C s₀))
  | _, .unit l, p, _, c => ∃ h₀ : 1 ≤ l, c = .ty l (M.unit.unit p h₀)
  | _, .star l, p, _, c => ∃ h₀ : 1 ≤ l, c = .el l (M.unit.unit p h₀) (M.unit.star p h₀)

/-- **`e` denotes the element `x` of the code `T` of level `ℓ`** at the stage `p` and the valuation `ρ`. -/
def Denotes {m : Nat} (e : Tm m) (p : K.P) (ρ : Valuation M.C p m) (ℓ : Nat) (T : (M.C.S p).U ℓ)
    (x : (M.C.S p).El T) : Prop :=
  elW M (Canon M e p ρ) ℓ T x

/-- **`e` denotes the code `T` of level `ℓ`** at the stage `p` and the valuation `ρ`. -/
def DenotesTy {m : Nat} (e : Tm m) (p : K.P) (ρ : Valuation M.C p m) (ℓ : Nat) (T : (M.C.S p).U ℓ) : Prop :=
  tyW M (Canon M e p ρ) ℓ T

end Den

end Full

end SheafModel
