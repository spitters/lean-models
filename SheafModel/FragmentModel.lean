/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.ModelParts

/-!
# Models of the fragment

`FragmentModel` is a logical part with a sum part, the structure in which the fragment `Der.InFragment` is interpreted.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}}

/-- **A model of the fragment**: a logical part with a sum part. -/
structure FragmentModel (Goal : Prop) (K : BasePreorder.{v}) (n : Nat) : Type (max (v + 1) (w + 1))
    extends LogicalPart.{v, w} Goal K n where
  /-- **Sums** of two codes of one positive level `≤ n` (Lean's `Sum`). -/
  sumCode : ∀ {p : K.P} {ℓ : Nat}, 1 ≤ ℓ → ℓ ≤ n → (C.S p).U ℓ → (C.S p).U ℓ → (C.S p).U ℓ
  inlEl : ∀ {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (C.S p).U ℓ},
    (C.S p).El A → (C.S p).El (sumCode h₁ h A B)
  inrEl : ∀ {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (C.S p).U ℓ},
    (C.S p).El B → (C.S p).El (sumCode h₁ h A B)
  /-- **Every element of a sum is an injection at the members of a cover**, with the injected
  elements as data. -/
  sumCase : ∀ {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (C.S p).U ℓ}
    (s : (C.S p).El (sumCode h₁ h A B)), (c : cov.Cov p) ×'
      ∀ (q : K.P) (hq : K.le q p), cov.mem c q hq →
        PSum {a : (C.S q).El (C.resU hq A) // Related (C.S q) (C.resEl hq s)
            (inlEl (h₁ := h₁) (h := h) (B := C.resU hq B) a)}
          {b : (C.S q).El (C.resU hq B) // Related (C.S q) (C.resEl hq s)
            (inrEl (h₁ := h₁) (h := h) (A := C.resU hq A) b)}
  /-- The left injection is injective (along equal codes of the summands). -/
  inlEl_inj : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (C.S p).U ℓ}
    (_ : (C.S p).CodeEq A A') (_ : (C.S p).CodeEq B B') (a : (C.S p).El A) (a' : (C.S p).El
        A'),
    Related (C.S p) (inlEl (h₁ := h₁) (h := h) (B := B) a) (inlEl (h₁ := h₁) (h := h) (B := B') a') →
    Related (C.S p) a a'
  /-- The right injection is injective (along equal codes of the summands). -/
  inrEl_inj : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (C.S p).U ℓ}
    (_ : (C.S p).CodeEq A A') (_ : (C.S p).CodeEq B B') (b : (C.S p).El B) (b' : (C.S p).El
        B'),
    Related (C.S p) (inrEl (h₁ := h₁) (h := h) (A := A) b) (inrEl (h₁ := h₁) (h := h) (A := A') b') →
    Related (C.S p) b b'
  /-- The two injections are disjoint (along equal codes of the summands). -/
  inlEl_inrEl : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (C.S p).U ℓ}
    (_ : (C.S p).CodeEq A A') (_ : (C.S p).CodeEq B B') (a : (C.S p).El A) (b : (C.S p).El
        B'),
    Related (C.S p) (inlEl (h₁ := h₁) (h := h) (B := B) a) (inrEl (h₁ := h₁) (h := h) (A := A') b) →
      Goal
  sumCode_congr : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (C.S p).U ℓ},
    (C.S p).CodeEq A A' → (C.S p).CodeEq B B' → (C.S p).CodeEq (sumCode h₁ h A B) (sumCode h₁ h A'
        B')
  /-- The injections respect the relations along equal codes. -/
  inlEl_related : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (C.S p).U ℓ},
    (C.S p).CodeEq B B' → ∀ (a : (C.S p).El A) (a' : (C.S p).El A'), Related (C.S p) a a' →
    Related (C.S p) (inlEl (h₁ := h₁) (h := h) (B := B) a) (inlEl (h₁ := h₁) (h := h) (B := B') a')
  inrEl_related : ∀ {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (C.S p).U ℓ},
    (C.S p).CodeEq A A' → ∀ (b : (C.S p).El B) (b' : (C.S p).El B'), Related (C.S p) b b' →
    Related (C.S p) (inrEl (h₁ := h₁) (h := h) (A := A) b) (inrEl (h₁ := h₁) (h := h) (A := A') b')
  /-- Sums are natural along restriction. -/
  res_sumCode : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A B : (C.S p).U ℓ},
    (C.S q).CodeEq (C.resU hq (sumCode h₁ h A B)) (sumCode h₁ h (C.resU hq A) (C.resU hq B))
  res_inlEl : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A B : (C.S p).U ℓ}
    (x : (C.S p).El A),
    (C.S q).Eqv _ ((C.S q).cast (res_sumCode hq h₁ h) (C.resEl hq (inlEl (B := B) x)))
      (inlEl (C.resEl hq x))
  res_inrEl : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A B : (C.S p).U ℓ}
    (y : (C.S p).El B),
    (C.S q).Eqv _ ((C.S q).cast (res_sumCode hq h₁ h) (C.resEl hq (inrEl (A := A) y)))
      (inrEl (C.resEl hq y))

/-- **The model of the fragment of a logical part and a sum part.** -/
def FragmentModel.ofParts {n : Nat} (P : LogicalPart.{v, w} Goal K n) (Sm : SumPart P) :
    FragmentModel.{v, w} Goal K n :=
  { P, Sm with }

end SheafModel
