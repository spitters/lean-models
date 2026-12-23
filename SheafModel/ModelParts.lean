/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.NatCase

/-!
# The structure of a model

* `LogicalPart Goal K n`: a local core with covers, separation, gluing and the local case analysis of the natural numbers,
  universes of the levels below `n`, products into `Prop`, equality, extensionality of propositions and unit types.
* `SumPart`: sums in every positive level up to `n`. Every element is locally an injection, the injections are injective, and an
  element of both kinds gives `Goal`.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}}

/-- **The logical part of a model**, relative to `Goal`: a local core with covers, universes, `Π` into `Prop`,
equality, extensionality of propositions and unit types. -/
structure LogicalPart (Goal : Prop) (K : BasePreorder.{v}) (n : Nat) : Type (max (v + 1) (w + 1))
    extends LocalCore.{v, w} Goal K where
  /-- The covering system. -/
  cov : CoverSystem K top
  /-- Separation at every level. -/
  separated : LocallySeparated C top
  /-- Gluing at every level. -/
  glue : CoverGluing C cov
  /-- **Every element of `Nat` is a numeral at the members of a cover**, with the numerals as
  data. -/
  natCase : ∀ {p : K.P} (x : (C.S p).El (nat.natC p)), NatCase cov nat x
  univ : (p : K.P) → (ℓ : Nat) → ℓ < n → (C.S p).U (ℓ + 1)
  univIn : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n), (C.S p).U ℓ → (C.S p).El (univ p ℓ h)
  univOut : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n), (C.S p).El (univ p ℓ h) → (C.S p).U ℓ
  univOut_in : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n) (A : (C.S p).U ℓ),
    (C.S p).CodeEq (univOut h (univIn h A)) A
  univ_eqv : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n) (x y : (C.S p).El (univ p ℓ h)),
    (C.S p).Eqv (univ p ℓ h) x y ↔ (C.S p).CodeEq (univOut h x) (univOut h y)
  /-- The universe is natural along restriction. -/
  res_univ : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ < n),
    (C.S q).CodeEq (C.resU hq (univ p ℓ h)) (univ q ℓ h)
  res_univOut : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ < n) (a : (C.S p).El (univ p ℓ h)),
    (C.S q).CodeEq (univOut h ((C.S q).cast (res_univ hq h) (C.resEl hq a)))
      (C.resU hq (univOut h a))
  /-- The impredicative `Π`: a family into level `0`. -/
  pi : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), KripkeFamily C A 0 → (C.S p).U 0
  /-- Kripke abstraction: a value at every later stage. -/
  lam : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {B : KripkeFamily C A 0},
    (∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)), (C.S q).El (B.fam h y)) →
      (C.S p).El (pi A B)
  /-- Application at every later stage. -/
  app : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {B : KripkeFamily C A 0}, (C.S p).El (pi A B) →
    ∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)), (C.S q).El (B.fam h y)
  pi_congr : ∀ {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} {B : KripkeFamily C A 0} {B' : KripkeFamily C A' 0}
    (_ : (C.S p).CodeEq A A'),
    (∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)) (y' : (C.S q).El (C.resU h A')),
      Related (C.S q) y y' → (C.S q).CodeEq (B.fam h y) (B'.fam h y')) →
    (C.S p).CodeEq (pi A B) (pi A' B')
  /-- `Π` is natural along restriction. -/
  res_pi : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {B : KripkeFamily C A 0},
    (C.S q).CodeEq (C.resU h (pi A B)) (pi (C.resU h A) (B.res h))
  /-- The equality proposition of two elements of a code. -/
  eqC : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), (C.S p).El A → (C.S p).El A → (C.S p).U 0
  eq_intro : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {x y : (C.S p).El A},
    (C.S p).Eqv A x y → (C.S p).El (eqC A x y)
  eq_elim : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {x y : (C.S p).El A},
    (C.S p).El (eqC A x y) → (C.S p).Eqv A x y
  eq_congr : ∀ {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} {x y : (C.S p).El A}
    {x' y' : (C.S p).El A'}, Related (C.S p) x x' → Related (C.S p) y y' →
      (C.S p).CodeEq (eqC A x y) (eqC A' x' y')
  /-- Equality is natural along restriction. -/
  res_eq : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {x y : (C.S p).El A},
    (C.S q).CodeEq (C.resU h (eqC A x y)) (eqC (C.resU h A) (C.resEl h x) (C.resEl h y))
  /-- Extensionality of propositions: two propositions that imply each other at every later stage
  are equal codes. -/
  prop_ext : ∀ {p : K.P} {A B : (C.S p).U 0},
    (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h B)) →
    (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h B) → (C.S q).El (C.resU h A)) →
      (C.S p).CodeEq A B
  /-- **The unit type** at every positive level `≤ n` (Lean's `PUnit`). -/
  unitCode : ∀ (p : K.P) {ℓ : Nat}, 1 ≤ ℓ → ℓ ≤ n → (C.S p).U ℓ
  starEl : ∀ (p : K.P) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n), (C.S p).El (unitCode p h₁ h)
  unitCode_eqv : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) (x y : (C.S p).El (unitCode p h₁ h)),
    (C.S p).Eqv _ x y
  res_unitCode : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n),
    (C.S q).CodeEq (C.resU hq (unitCode p h₁ h)) (unitCode q h₁ h)

/-- **The sum part of a model**: sums in every positive level up to `n`. -/
structure SumPart {n : Nat} (P : LogicalPart.{v, w} Goal K n) : Type (max (v + 1) (w + 1)) where
  /-- **Sums** of two codes of one positive level `≤ n` (Lean's `Sum`). -/
  sumCode : ∀ {p : K.P} {ℓ : Nat}, 1 ≤ ℓ → ℓ ≤ n → (P.C.S p).U ℓ → (P.C.S p).U ℓ → (P.C.S p).U ℓ
  inlEl : ∀ {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (P.C.S p).U ℓ},
    (P.C.S p).El A → (P.C.S p).El (sumCode h₁ h A B)
  inrEl : ∀ {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (P.C.S p).U ℓ},
    (P.C.S p).El B → (P.C.S p).El (sumCode h₁ h A B)
  /-- **Every element of a sum is an injection at the members of a cover**, with the injected
  elements as data. -/
  sumCase : ∀ {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (P.C.S p).U ℓ}
    (s : (P.C.S p).El (sumCode h₁ h A B)), (c : P.cov.Cov p) ×'
      ∀ (q : K.P) (hq : K.le q p), P.cov.mem c q hq →
        PSum {a : (P.C.S q).El (P.C.resU hq A) // Related (P.C.S q) (P.C.resEl hq s)
            (inlEl (h₁ := h₁) (h := h) (B := P.C.resU hq B) a)}
          {b : (P.C.S q).El (P.C.resU hq B) // Related (P.C.S q) (P.C.resEl hq s)
            (inrEl (h₁ := h₁) (h := h) (A := P.C.resU hq A) b)}
  /-- The left injection is injective (along equal codes of the summands). -/
  inlEl_inj : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (P.C.S p).U ℓ}
    (_ : (P.C.S p).CodeEq A A') (_ : (P.C.S p).CodeEq B B') (a : (P.C.S p).El A) (a' : (P.C.S p).El
        A'),
    Related (P.C.S p) (inlEl (h₁ := h₁) (h := h) (B := B) a) (inlEl (h₁ := h₁) (h := h) (B := B') a') →
    Related (P.C.S p) a a'
  /-- The right injection is injective (along equal codes of the summands). -/
  inrEl_inj : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (P.C.S p).U ℓ}
    (_ : (P.C.S p).CodeEq A A') (_ : (P.C.S p).CodeEq B B') (b : (P.C.S p).El B) (b' : (P.C.S p).El
        B'),
    Related (P.C.S p) (inrEl (h₁ := h₁) (h := h) (A := A) b) (inrEl (h₁ := h₁) (h := h) (A := A') b') →
    Related (P.C.S p) b b'
  /-- The two injections are disjoint (along equal codes of the summands). -/
  inlEl_inrEl : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (P.C.S p).U ℓ}
    (_ : (P.C.S p).CodeEq A A') (_ : (P.C.S p).CodeEq B B') (a : (P.C.S p).El A) (b : (P.C.S p).El
        B'),
    Related (P.C.S p) (inlEl (h₁ := h₁) (h := h) (B := B) a) (inrEl (h₁ := h₁) (h := h) (A := A') b) →
      Goal
  sumCode_congr : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (P.C.S p).U ℓ},
    (P.C.S p).CodeEq A A' → (P.C.S p).CodeEq B B' → (P.C.S p).CodeEq (sumCode h₁ h A B) (sumCode h₁ h A'
        B')
  /-- The injections respect the relations along equal codes. -/
  inlEl_related : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (P.C.S p).U ℓ},
    (P.C.S p).CodeEq B B' → ∀ (a : (P.C.S p).El A) (a' : (P.C.S p).El A'), Related (P.C.S p) a a' →
    Related (P.C.S p) (inlEl (h₁ := h₁) (h := h) (B := B) a) (inlEl (h₁ := h₁) (h := h) (B := B') a')
  inrEl_related : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (P.C.S p).U ℓ},
    (P.C.S p).CodeEq A A' → ∀ (b : (P.C.S p).El B) (b' : (P.C.S p).El B'), Related (P.C.S p) b b' →
    Related (P.C.S p) (inrEl (h₁ := h₁) (h := h) (A := A) b) (inrEl (h₁ := h₁) (h := h) (A := A') b')
  /-- Sums are natural along restriction. -/
  res_sumCode : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A B : (P.C.S p).U ℓ},
    (P.C.S q).CodeEq (P.C.resU hq (sumCode h₁ h A B)) (sumCode h₁ h (P.C.resU hq A) (P.C.resU hq B))
  res_inlEl : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A B : (P.C.S p).U ℓ}
    (x : (P.C.S p).El A),
    (P.C.S q).Eqv _ ((P.C.S q).cast (res_sumCode hq h₁ h) (P.C.resEl hq (inlEl (B := B) x)))
      (inlEl (P.C.resEl hq x))
  res_inrEl : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A B : (P.C.S p).U ℓ}
    (y : (P.C.S p).El B),
    (P.C.S q).Eqv _ ((P.C.S q).cast (res_sumCode hq h₁ h) (P.C.resEl hq (inrEl (A := A) y)))
      (inrEl (P.C.resEl hq y))

end SheafModel
