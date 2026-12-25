/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullSoundnessTests

/-!
# Tests of `Quot.sound` and `Quot.ind` in a full model

Tests of the clauses for quotients of the values of terms (`Canon`): derivations with the rules `quotSoundDF` and
`quotIndDF` on `ℕ / (=)` that are within one universe, and the values that soundness gives them.
-/

set_option autoImplicit false

namespace SheafModel
namespace Full
namespace QuotTestsSound

universe v w
open TypeTheory Sheaf SheafModel.Full.Tests

/-- `(λ x y, x = y) 0 ≡ λ y, 0 = y`. -/
def dInner : Der Ctx.nil (.app 1 (TypeTheory.imax 1 1) .nat (.pi 1 1 .nat (.sort 0)) eqRel .zero)
    (.lam 1 1 .nat (.sort 0) (.eq 1 .nat .zero (.var fz))) (.pi 1 1 .nat (.sort 0)) :=
  .beta 1 (TypeTheory.imax 1 1) .natDF dPred (.lamDF 1 1 .natDF (.sortDF 0) (.sortDF 0) dEqVars dEqVars) .zeroDF

def dEqVar0 : Der (Ctx.nil.snoc .nat) (.eq 1 .nat .zero (.var fz)) (.eq 1 .nat .zero (.var fz)) (.sort 0) :=
  .eqDF 1 .natDF .zeroDF (.var fz 1 .natDF)

/-- `eqRel 0 0 ≡ (0 = 0) : Sort 0`. -/
def dConv : Der Ctx.nil (Tm.relApp 1 .nat eqRel .zero .zero) (.eq 1 .nat .zero .zero) (.sort 0) :=
  .trans (.appDF 1 1 .natDF (.sortDF 0) dInner .zeroDF) (.beta 1 1 .natDF (.sortDF 0) dEqVar0 .zeroDF)

def dP : Der Ctx.nil (.refl 1 .nat .zero) (.refl 1 .nat .zero) (Tm.relApp 1 .nat eqRel .zero .zero) :=
  .defeqDF 0 (.symm dConv) (.reflDF 1 .natDF .zeroDF)

/-- `Quot.sound (refl 0) : Quot.mk 0 = Quot.mk 0`. -/
def dSound : Der Ctx.nil (.quotSound 1 .nat eqRel .zero .zero (.refl 1 .nat .zero))
    (.quotSound 1 .nat eqRel .zero .zero (.refl 1 .nat .zero))
    (.eq 1 (.quot 1 .nat eqRel) (.quotMk 1 .nat eqRel .zero) (.quotMk 1 .nat eqRel .zero)) :=
  .quotSoundDF 1 .natDF dEqRel .zeroDF .zeroDF dP

theorem dSound_within : dSound.Within 1 := by decide

example : ¬ dSound.Within 0 := by decide

/-- The motive `λ _ : ℕ/(=), 0 = 0`, the proof `λ a, refl 0`, at the class of `0`. -/
def dBeta : Der (Ctx.nil.snoc (.quot 1 .nat eqRel)) (.eq 1 .nat .zero .zero) (.eq 1 .nat .zero .zero) (.sort 0) :=
  .eqDF 1 .natDF .zeroDF .zeroDF

def dH : Der Ctx.nil (.lam 1 0 .nat (.eq 1 .nat .zero .zero) (.refl 1 .nat .zero))
    (.lam 1 0 .nat (.eq 1 .nat .zero .zero) (.refl 1 .nat .zero))
    (.pi 1 0 .nat (Tm.instMk 1 .nat eqRel (.eq 1 .nat .zero .zero))) :=
  .lamDF 1 0 .natDF (.eqDF 1 .natDF .zeroDF .zeroDF) (.eqDF 1 .natDF .zeroDF .zeroDF)
    (.reflDF 1 .natDF .zeroDF) (.reflDF 1 .natDF .zeroDF)

def dInd : Der Ctx.nil
    (.quotInd 1 .nat eqRel (.eq 1 .nat .zero .zero) (.lam 1 0 .nat (.eq 1 .nat .zero .zero) (.refl 1 .nat .zero))
      (.quotMk 1 .nat eqRel .zero))
    (.quotInd 1 .nat eqRel (.eq 1 .nat .zero .zero) (.lam 1 0 .nat (.eq 1 .nat .zero .zero) (.refl 1 .nat .zero))
      (.quotMk 1 .nat eqRel .zero))
    (Tm.inst (.eq 1 .nat .zero .zero) (.quotMk 1 .nat eqRel .zero)) :=
  .quotIndDF 1 .natDF dEqRel dBeta dH dQuotMk

theorem dInd_within : dInd.Within 1 := by decide

variable {Goal : Prop} {K : BasePreorder.{v}}

/-- Soundness gives `Quot.sound …` a value in every model with one universe. -/
theorem sound_value (M : FullModelCore.{v, w} Goal K 1) (p : K.P) :
    ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T),
      DenotesTy M (.eq 1 (.quot 1 .nat eqRel) (.quotMk 1 .nat eqRel .zero) (.quotMk 1 .nat eqRel .zero)) p
        (emptyValuation p) ℓ T ∧
      Denotes M (.quotSound 1 .nat eqRel .zero .zero (.refl 1 .nat .zero)) p (emptyValuation p) ℓ T x := by
  cases soundness M dSound dSound_within p (emptyValuation p) (valid_nil p _) with
  | inl h =>
    obtain ⟨ℓ, T, x₁, x₂, hT, h₁, h₂, e⟩ := h
    exact ⟨ℓ, T, x₁, hT, h₁⟩
  | inr h =>
    obtain ⟨l, T₁, T₂, e, _⟩ := h
    exact nomatch e

theorem ind_value (M : FullModelCore.{v, w} Goal K 1) (p : K.P) :
    ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T),
      Denotes M (.quotInd 1 .nat eqRel (.eq 1 .nat .zero .zero)
        (.lam 1 0 .nat (.eq 1 .nat .zero .zero) (.refl 1 .nat .zero)) (.quotMk 1 .nat eqRel .zero)) p
        (emptyValuation p) ℓ T x := by
  cases soundness M dInd dInd_within p (emptyValuation p) (valid_nil p _) with
  | inl h =>
    obtain ⟨ℓ, T, x₁, x₂, hT, h₁, h₂, e⟩ := h
    exact ⟨ℓ, T, x₁, h₁⟩
  | inr h =>
    obtain ⟨l, T₁, T₂, e, _⟩ := h
    exact nomatch e

end QuotTestsSound
end Full
end SheafModel

/-- info: 'SheafModel.Full.QuotTestsSound.sound_value' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.QuotTestsSound.sound_value

/-- info: 'SheafModel.Full.QuotTestsSound.ind_value' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.QuotTestsSound.ind_value
