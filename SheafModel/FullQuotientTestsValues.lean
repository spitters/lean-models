/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullSoundnessTests

/-!
# Tests of the values of quotient terms in a full model

Tests of the clauses for quotients of the values of terms (`Canon`): what a value of `Quot`, `Quot.mk` and `Quot.lift`
must be (inversions); the value of the class of `0` in `ℕ / (=)` exists and is the class of the model; no quotient
term has a value in a model without universes; `Quot.sound` with an ill-typed proof argument still has a value,
because the clause ignores the proof term.
-/

set_option autoImplicit false

namespace SheafModel
namespace Full
namespace QuotTests

universe v w
open TypeTheory Sheaf SheafModel.Full.Tests

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-! ## Inversion: what a value of a quotient term must be (by the definition of `Canon` alone) -/

theorem denotesTy_quot_inv {m l : Nat} {A r : Tm m} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : DenotesTy M (.quot l A r) p ρ ℓ T) :
    ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l) (r₀ : (M.C.S p).El (M.relCode h0 A₀)),
      DenotesTy M A p ρ l A₀ ∧ Denotes M r p ρ _ (M.relCode h0 A₀) r₀ ∧
      TyRel M.C ⟨l, M.quot.quot A₀ (M.relOf h0 r₀)⟩ ⟨ℓ, T⟩ := by
  cases h with
  | inl h =>
    obtain ⟨c, ⟨h0, A₀, r₀, hA, hr, rfl⟩, rel⟩ := h
    exact ⟨h0, A₀, r₀, hA, hr, rel⟩
  | inr h =>
    obtain ⟨hl, a, ⟨c, ⟨h0, A₀, r₀, hA, hr, rfl⟩, rel⟩, _⟩ := h
    exact False.elim rel

theorem denotes_quotMk_inv {m l : Nat} {A r a : Tm m} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} (h : Denotes M (.quotMk l A r a) p ρ ℓ T x) :
    ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l) (r₀ : (M.C.S p).El (M.relCode h0 A₀)) (a₀ : (M.C.S p).El A₀),
      DenotesTy M A p ρ l A₀ ∧ Denotes M r p ρ _ (M.relCode h0 A₀) r₀ ∧ Denotes M a p ρ l A₀ a₀ ∧
      ValueRel M.C ⟨l, M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)),
        (M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀)⟩ ⟨ℓ, T, x⟩ := by
  cases h with
  | inl h =>
    obtain ⟨c, ⟨h0, A₀, r₀, a₀, hA, hr, ha, rfl⟩, rel⟩ := h
    exact ⟨h0, A₀, r₀, a₀, hA, hr, ha, rel⟩
  | inr h =>
    obtain ⟨l₀, T₀, hl, ⟨c, ⟨h0, A₀, r₀, a₀, hA, hr, ha, rfl⟩, rel⟩, _⟩ := h
    exact False.elim rel

/-- A value of `quotLift` is the model's `lift` at a function that DOES respect the relation of `r`:
the property is forced by the arm, whatever the term `g` is. -/
theorem denotes_quotLift_inv {m l l₂ : Nat} {A r B f g e : Tm m} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} (h : Denotes M (.quotLift l l₂ A r B f g e) p ρ ℓ T x) :
    ∃ (h0 : 0 < n) (A₀ : (M.C.S p).U l) (r₀ : (M.C.S p).El (M.relCode h0 A₀)) (B₀ : (M.C.S p).U l₂)
      (F : (M.C.S p).El (M.pi.pi (rfl : TypeTheory.imax l l₂ = TypeTheory.imax l l₂) A₀ (constFamily M.C A₀ B₀)))
      (hf : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)),
        (M.C.S q).El ((M.relOf h0 r₀).rel h a b) →
          (M.C.S q).Eqv _ ((M.pi.app rfl F).f h a) ((M.pi.app rfl F).f h b))
      (x₀ : (M.C.S p).El (M.quot.quot A₀ (M.relOf h0 r₀))),
      Denotes M r p ρ _ (M.relCode h0 A₀) r₀ ∧ Denotes M f p ρ _ (M.pi.pi rfl A₀ (constFamily M.C A₀ B₀)) F ∧
      Denotes M e p ρ l (M.quot.quot A₀ (M.relOf h0 r₀)) x₀ ∧
      ValueRel M.C ⟨l₂, M.C.resU (K.refl p) B₀,
        (M.quot.lift (M.relOf h0 r₀) B₀ (M.pi.app rfl F) hf).f (K.refl p) (atR M.C x₀)⟩ ⟨ℓ, T, x⟩ := by
  cases h with
  | inl h =>
    obtain ⟨c, ⟨h0, A₀, r₀, B₀, F, hf, x₀, hA, hr, hB, hF, he, rfl⟩, rel⟩ := h
    exact ⟨h0, A₀, r₀, B₀, F, hf, x₀, hr, hF, he, rel⟩
  | inr h =>
    obtain ⟨l₀, T₀, hl, ⟨c, ⟨h0, A₀, r₀, B₀, F, hf, x₀, hA, hr, hB, hF, he, rfl⟩, rel⟩, _⟩ := h
    exact False.elim rel

/-- The witness of the property is a proof (a `Prop`): the value does not depend on it. -/
example {p : K.P} {l l₂ : Nat} {A₀ : (M.C.S p).U l} (R : KripkeRelation M.C A₀) (B₀ : (M.C.S p).U l₂)
    (f : KripkeFunction M.C A₀ (constFamily M.C A₀ B₀))
    (hf hf' : ∀ {q : K.P} (h : K.le q p) (a b : (M.C.S q).El (M.C.resU h A₀)),
      (M.C.S q).El (R.rel h a b) → (M.C.S q).Eqv _ (f.f h a) (f.f h b)) :
    M.quot.lift R B₀ f hf = M.quot.lift R B₀ f hf' := rfl

/-! ## With no universe, no quotient term denotes anything -/

example (M : FullModelCore.{v, w} Goal K 0) {m l : Nat} {A r : Tm m} {p : K.P} {ρ : Valuation M.C p m} {ℓ : Nat}
    {T : (M.C.S p).U ℓ} (h : DenotesTy M (.quot l A r) p ρ ℓ T) : False :=
  (denotesTy_quot_inv h).elim fun h0 _ => Nat.lt_irrefl 0 h0

/-! ## Existence: `ℕ / (=)` and the class of `0` in every model with one universe -/

theorem h01 : 0 < 1 := Nat.lt_succ_self 0

theorem dQuotMk_within : dQuotMk.Within 1 := ⟨Nat.lt_succ_self 0, trivial, dEqRel_within, trivial⟩

/-- Soundness at `dQuotMk` gives a value, and the value is the class of the model at a value of `0`, in the
quotient of a code of `ℕ` by the relation of a value of the term `eqRel`. -/
theorem quotMk_value (M : FullModelCore.{v, w} Goal K 1) (p : K.P) :
    ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T),
      Denotes M (.quotMk 1 .nat eqRel .zero) p (emptyValuation p) ℓ T x ∧
      ∃ (h0 : 0 < 1) (A₀ : (M.C.S p).U 1) (r₀ : (M.C.S p).El (M.relCode h0 A₀)) (a₀ : (M.C.S p).El A₀),
        DenotesTy M .nat p (emptyValuation p) 1 A₀ ∧
        Denotes M eqRel p (emptyValuation p) _ (M.relCode h0 A₀) r₀ ∧
        Denotes M .zero p (emptyValuation p) 1 A₀ a₀ ∧
        ValueRel M.C ⟨1, M.C.resU (K.refl p) (M.quot.quot A₀ (M.relOf h0 r₀)),
          (M.quot.cls A₀ (M.relOf h0 r₀)).f (K.refl p) (atR M.C a₀)⟩ ⟨ℓ, T, x⟩ := by
  cases soundness M dQuotMk dQuotMk_within p (emptyValuation p) (valid_nil p _) with
  | inl h =>
    obtain ⟨ℓ, T, x₁, x₂, hT, h₁, h₂, e⟩ := h
    exact ⟨ℓ, T, x₁, h₁, denotes_quotMk_inv h₁⟩
  | inr h =>
    obtain ⟨l, T₁, T₂, e, _⟩ := h
    exact nomatch e

/-! ## Permissive arms: a raw term whose proof component has no value still denotes -/

/-- `Sort 5` has no value in a model with one universe. -/
theorem garbage_no_value (M : FullModelCore.{v, w} Goal K 1) (p : K.P) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (h : DenotesTy M (.sort 5 : Tm 0) p (emptyValuation p) ℓ T) : False :=
  absurd (denotesTy_sort_lt h) (by decide)

/-- `Quot.sound … 0 0 (Sort 5)` is not typable, its last argument has no value, and it has a value. -/
theorem quotSound_garbage (M : FullModelCore.{v, w} Goal K 1) (p : K.P) :
    ∃ (T : (M.C.S p).U 0) (x : (M.C.S p).El T),
      Denotes M (.quotSound 1 .nat eqRel .zero .zero (.sort 5)) p (emptyValuation p) 0 T x := by
  obtain ⟨_, _, _, _, h0, A₀, r₀, a₀, hA, hr, ha, _⟩ := quotMk_value M p
  exact ⟨_, M.eq.eq_intro ((M.C.S p).eqv_refl _ _), denotes_quotSound (.sort 5) h0 hA hr ha ha _⟩

end QuotTests
end Full
end SheafModel

/-- info: 'SheafModel.Full.denotes_functional' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.denotes_functional

/-- info: 'SheafModel.Full.QuotTests.quotMk_value' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.QuotTests.quotMk_value

/-- info: 'SheafModel.Full.QuotTests.quotSound_garbage' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.QuotTests.quotSound_garbage
