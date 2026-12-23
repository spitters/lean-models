/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Axioms

/-!
# Types as setoids

`SetoidCore` is the equality part of a model of type theory in setoids: codes `U ℓ` at every level `ℓ` (level `0` is `Prop`),
the carrier `El A` of a code with an equivalence relation `Eqv A`, an equivalence relation `CodeEq` of codes, and a cast
along it that respects the relations and is functorial up to them. The relation `HEqv` compares elements of two equal codes.
This is the form of a model of extensional equality in setoids (T. Altenkirch, *Extensional equality in intensional type
theory*, 1999; L. Pujet and N. Tabareau, *Observational equality: now for good*, 2022).
-/

namespace SheafModel

universe w v u'

/-- **The equality judgements of a setoid model**: codes, carriers, the relation of each type,
code equality and the observational cast along it. -/
structure SetoidCore : Type (w + 1) where
  /-- Codes of level `ℓ` (`ℓ = 0` is `Prop`, `ℓ + 1` is `Type ℓ`). -/
  U : Nat → Type w
  /-- The carrier of a code. -/
  El : {ℓ : Nat} → U ℓ → Type w
  /-- The equality judgement of a type. -/
  Eqv : {ℓ : Nat} → (A : U ℓ) → El A → El A → Prop
  eqv_equiv : ∀ {ℓ : Nat} (A : U ℓ), Equivalence (Eqv A)
  /-- The equality judgement of codes. -/
  CodeEq : {ℓ : Nat} → U ℓ → U ℓ → Prop
  codeEq_equiv : ∀ ℓ : Nat, Equivalence (@CodeEq ℓ)
  /-- The observational cast along an equality of codes. -/
  cast : {ℓ : Nat} → {A B : U ℓ} → CodeEq A B → El A → El B
  /-- The cast respects the relations. -/
  cast_eqv : ∀ {ℓ : Nat} {A B : U ℓ} (h : CodeEq A B) {x y : El A}, Eqv A x y →
    Eqv B (cast h x) (cast h y)
  /-- The cast along a reflexivity is the identity, up to the relation. -/
  cast_refl : ∀ {ℓ : Nat} {A : U ℓ} (h : CodeEq A A) (x : El A), Eqv A (cast h x) x
  /-- Casts compose, up to the relation. -/
  cast_trans : ∀ {ℓ : Nat} {A B C : U ℓ} (h₁ : CodeEq A B) (h₂ : CodeEq B C) (h₃ : CodeEq A C)
    (x : El A), Eqv C (cast h₂ (cast h₁ x)) (cast h₃ x)

namespace SetoidCore

variable (S : SetoidCore.{w})

/-- The heterogeneous equality judgement along a code equality. -/
def HEqv {ℓ : Nat} {A B : S.U ℓ} (h : S.CodeEq A B) (x : S.El A) (y : S.El B) : Prop :=
  S.Eqv B (S.cast h x) y

theorem eqv_refl {ℓ : Nat} (A : S.U ℓ) (x : S.El A) : S.Eqv A x x := (S.eqv_equiv A).refl x

theorem eqv_symm {ℓ : Nat} {A : S.U ℓ} {x y : S.El A} (h : S.Eqv A x y) : S.Eqv A y x :=
  (S.eqv_equiv A).symm h

theorem eqv_trans {ℓ : Nat} {A : S.U ℓ} {x y z : S.El A} (h₁ : S.Eqv A x y)
    (h₂ : S.Eqv A y z) : S.Eqv A x z :=
  (S.eqv_equiv A).trans h₁ h₂

theorem codeEq_refl {ℓ : Nat} (A : S.U ℓ) : S.CodeEq A A := (S.codeEq_equiv ℓ).refl A

/-- Along a reflexivity, the heterogeneous relation is the relation. -/
theorem hEqv_refl_iff {ℓ : Nat} {A : S.U ℓ} (h : S.CodeEq A A) (x y : S.El A) :
    S.HEqv h x y ↔ S.Eqv A x y :=
  ⟨fun hx => S.eqv_trans (S.eqv_symm (S.cast_refl h x)) hx,
    fun hx => S.eqv_trans (S.cast_refl h x) hx⟩

/-- The heterogeneous relation is symmetric. -/
theorem hEqv_symm {ℓ : Nat} {A B : S.U ℓ} (h : S.CodeEq A B) (h' : S.CodeEq B A) {x : S.El A}
    {y : S.El B} (hxy : S.HEqv h x y) : S.HEqv h' y x := by
  have h1 := S.cast_eqv h' hxy
  have h2 := S.cast_trans h h' (S.codeEq_refl A) x
  have h3 := S.cast_refl (S.codeEq_refl A) x
  exact S.eqv_trans (S.eqv_symm h1) (S.eqv_trans h2 h3)

/-- The heterogeneous relation is transitive. -/
theorem hEqv_trans {ℓ : Nat} {A B C : S.U ℓ} (h₁ : S.CodeEq A B) (h₂ : S.CodeEq B C)
    (h₃ : S.CodeEq A C) {x : S.El A} {y : S.El B} {z : S.El C} (hxy : S.HEqv h₁ x y)
    (hyz : S.HEqv h₂ y z) : S.HEqv h₃ x z := by
  have h1 := S.cast_trans h₁ h₂ h₃ x
  have h2 := S.cast_eqv h₂ hxy
  exact S.eqv_trans (S.eqv_symm h1) (S.eqv_trans h2 hyz)

end SetoidCore

end SheafModel
