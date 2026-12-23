/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.KripkeTopology
import SheafModel.SetoidCore
import SheafModel.LocalUnit
import SheafModel.FriedmanTopology

/-!
# Double-negation elimination and numerals, relative to a proposition

In a sheaf model for `Topology.friedman A` the false proposition is the closure of the empty sieve, whose elements give `A`.
The structures here are relative to such a proposition `A`; for `A = False` they are the usual ones.

* `BooleanCore A C`: a code whose elements give `A`, and propositions `P` with `((P → A) → A) → P`; ex falso
  (`BooleanCore.exfalso`).
* `LocalNat`, `LocalBool`: natural numbers and Booleans such that every element is locally a numeral, and the numerals are
  injective up to `A`.
* `LocalCore`: a Kripke core with local propositions, natural numbers and Booleans, in which `A` identifies all elements of
  a code. Values of a family at related numerals are related (`LocalCore.related_of_numeral`).
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open Sheaf

/-! ## Booleanness relative to a proposition -/

/-- **A Kripke setoid core Boolean relative to `A`**: a falsity whose elements give `A`, and
propositions closed for the A-translation. -/
structure BooleanCore (A : Prop) {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) : Type (max v w) where
  /-- The falsity at every stage. -/
  bot : ∀ p, (C.S p).U 0
  /-- An element of the falsity gives `A`. -/
  bot_empty : ∀ p, (C.S p).El (bot p) → A
  /-- A proposition that is inhabited up to the A-translation below `p` is inhabited at `p`. -/
  closed : ∀ {p : K.P} (X : (C.S p).U 0), (∀ (q : K.P) (hq : K.le q p),
    ((∃ (s : K.P) (hs : K.le s q), Nonempty ((C.S s).El (C.resU (K.trans hs hq) X))) → A) → A) →
    (C.S p).El X

namespace BooleanCore

variable {A : Prop} {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-- **Ex falso**: from `A`, every proposition has an element. -/
def exfalso (B : BooleanCore A C) (a : A) {p : K.P} (X : (C.S p).U 0) : (C.S p).El X :=
  B.closed X fun _ _ _ => a

/-- An inhabited proposition has an element. -/
def unsquash (B : BooleanCore A C) {p : K.P} {X : (C.S p).U 0}
    (ne : Nonempty ((C.S p).El X)) : (C.S p).El X :=
  B.closed X fun q hq H => ne.elim fun x => H ⟨q, K.refl q, ⟨C.resEl hq x⟩⟩

end BooleanCore

/-! ## Local natural numbers with injectivity relative to `A` -/

/-- **Local natural numbers relative to `A`**: every element is a numeral at the stages of a dense sieve,
and the numerals are injective up to `A`. -/
structure LocalNat (A : Prop) {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) (top : Topology K) :
    Type (max v w) where
  /-- The code of the natural numbers at a stage. -/
  natC : (p : K.P) → (C.S p).U 1
  /-- The numerals. -/
  natIn : ∀ {p : K.P}, Nat → (C.S p).El (natC p)
  /-- The code is natural along restriction. -/
  res_nat : ∀ {p q : K.P} (h : K.le q p), (C.S q).CodeEq (C.resU h (natC p)) (natC q)
  /-- The numerals are natural along restriction. -/
  res_natIn : ∀ {p q : K.P} (h : K.le q p) (k : Nat), Related (C.S q) (C.resEl h (natIn k)) (natIn k)
  /-- Related numerals are equal up to the A-translation. -/
  natIn_inj : ∀ {p : K.P} {k k' : Nat}, (C.S p).Eqv _ (natIn (p := p) k) (natIn k') →
    (k = k' → A) → A
  /-- **Every element is locally a numeral.** -/
  natLoc : ∀ {p : K.P} (x : (C.S p).El (natC p)),
    (top.j ⟨fun q h => ∃ k : Nat, Related (C.S q) (C.resEl h x) (natIn k),
      fun _ _ h h' ⟨k, e⟩ => ⟨k, Related.trans (Related.symm (C.resEl_trans_related h h' x))
        (Related.trans (C.resEl_related h' e) (res_natIn h' k))⟩⟩).1 p (K.refl p)

/-- With decidable equality of `ℕ`: related numerals are equal or `A` holds. -/
theorem LocalNat.natIn_inj_or {A : Prop} {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} {top : Topology K}
    (L : LocalNat A C top) {p : K.P} {k k' : Nat}
    (e : (C.S p).Eqv _ (L.natIn (p := p) k) (L.natIn k')) : k = k' ∨ A :=
  match Nat.decEq k k' with
  | .isTrue h => Or.inl h
  | .isFalse h => Or.inr (L.natIn_inj e fun e' => (h e').elim)

/-! ## Local Booleans relative to `A` -/

/-- **Local Booleans relative to `A`**: every element is `true` or `false` at the stages of a dense
sieve, and the two are distinct up to `A`. -/
structure LocalBool (A : Prop) {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) (top : Topology K) :
    Type (max v w) where
  /-- The code of the Booleans at a stage. -/
  boolC : (p : K.P) → (C.S p).U 1
  /-- The two elements. -/
  boolIn : ∀ {p : K.P}, Bool → (C.S p).El (boolC p)
  /-- The code is natural along restriction. -/
  res_bool : ∀ {p q : K.P} (h : K.le q p), (C.S q).CodeEq (C.resU h (boolC p)) (boolC q)
  /-- The elements are natural along restriction. -/
  res_boolIn : ∀ {p q : K.P} (h : K.le q p) (b : Bool),
    Related (C.S q) (C.resEl h (boolIn b)) (boolIn b)
  /-- Related elements are equal up to the A-translation. -/
  boolIn_inj : ∀ {p : K.P} {b b' : Bool}, (C.S p).Eqv _ (boolIn (p := p) b) (boolIn b') →
    (b = b' → A) → A
  /-- **Every element is locally one of the two.** -/
  boolLoc : ∀ {p : K.P} (x : (C.S p).El (boolC p)),
    (top.j ⟨fun q h => ∃ b : Bool, Related (C.S q) (C.resEl h x) (boolIn b),
      fun _ _ h h' ⟨b, e⟩ => ⟨b, Related.trans (Related.symm (C.resEl_trans_related h h' x))
        (Related.trans (C.resEl_related h' e) (res_boolIn h' b))⟩⟩).1 p (K.refl p)

/-! ## The first-order fields relative to `A` -/

/-- **The first-order part of a model relative to `A`**: a Kripke core over a preorder with a topology, with local
propositions, natural numbers and Booleans, in which `A` identifies all elements of a code. -/
structure LocalCore (A : Prop) (K : BasePreorder.{v}) : Type (max (v + 1) (w + 1)) where
  /-- The Kripke setoid core. -/
  C : KripkeCore.{v, w} K
  /-- The topology. -/
  top : Topology K
  /-- Locality of the propositions. -/
  prf_local : ∀ {p : K.P} (X : (C.S p).U 0) (T : Sieve K p), (top.j T).1 p (K.refl p) →
    (∀ (q : K.P) (h : K.le q p), T.1 q h → (C.S q).El (C.resU h X)) → (C.S p).El X
  /-- When `A` holds, any two elements of a code are related. -/
  collapse : ∀ {p : K.P} {ℓ : Nat} {X : (C.S p).U ℓ} (x y : (C.S p).El X), A → (C.S p).Eqv X x y
  /-- Local natural numbers relative to `A`. -/
  nat : LocalNat A C top
  /-- Local Booleans relative to `A`. -/
  bool : LocalBool A C top

/-! ## The recursor's compatibility relative to `A` -/

/-- **Values of a Kripke family at related numerals are related, relative to `A`**: for a family
`P` over the restricted code of `ℕ` and values `f k` at the numerals, if the numerals `k` and `k'`
are related then `f k` and `f k'` are related, using `natIn_inj_or` (equal numbers, or `A`) and
the collapse under `A`. -/
theorem LocalCore.related_of_numeral {A : Prop} {K : BasePreorder.{v}} (L : LocalCore.{v, w} A K) {p q : K.P}
    {l : Nat} (P : KripkeFamily L.C (L.nat.natC p) l) (h : K.le q p)
    (u : Nat → (L.C.S q).El (L.C.resU h (L.nat.natC p)))
    (hu : ∀ k, Related (L.C.S q) (u k) (L.nat.natIn (p := q) k))
    (f : ∀ k, (L.C.S q).El (P.fam h (u k))) {k k' : Nat}
    (e : (L.C.S q).Eqv _ (L.nat.natIn (p := q) k) (L.nat.natIn k')) :
    Related (L.C.S q) (f k) (f k') := by
  rcases L.nat.natIn_inj_or e with ek | a
  · subst ek
    exact Related.refl _
  · have c : (L.C.S q).CodeEq (P.fam h (u k)) (P.fam h (u k')) :=
      P.resp_related h h (Related.trans (hu k) (Related.trans (Related.of_eqv e) (Related.symm (hu k'))))
    exact Related.trans (Related.cast c (f k)) (Related.of_eqv (L.collapse _ _ a))

end SheafModel
