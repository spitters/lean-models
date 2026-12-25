/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullBounded
import SheafModel.FullWithinLemmas
import SheafModel.FullConsistency

/-!
# Soundness for bounded derivations

A derivation whose levels are bounded by `N` (`Der.Bounded N`: every level `l` that a rule writes has `l + 2 < N`)
has an interpretation in every full model with at least `N - 1` universes: `interpBounded`, from
`Der.Bounded.within` and `interp`. The corollaries are soundness, consistency and the numerals for such derivations.

For a model with one universe the hypothesis is `N ≤ 2`, which no derivation with a level satisfies: the statements
of this file speak about models with at least two universes. For one universe the hypothesis to use is `Der.Within 1`.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat}

/-- `N ≤ n + 1` gives `N - 1 ≤ n`. -/
theorem pred_le_of_le_succ : {N : Nat} → N ≤ n + 1 → N - 1 ≤ n
  | 0, _ => Nat.zero_le n
  | _ + 1, h => Nat.le_of_succ_le_succ h

/-- A derivation bounded by `N ≤ n + 1` is within `n` universes. -/
theorem within_of_bounded {N : Nat} (hN : N ≤ n + 1) {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t)
    (hd : d.Bounded N) : d.Within n :=
  Der.Within.mono (pred_le_of_le_succ hN) d (Der.Bounded.within d hd)

/-- **The interpretation of a bounded derivation** in a full model with `n` universes, for a bound `N ≤ n + 1`. -/
def interpBounded (M : FullModelCore.{v, w} Goal K n) {N : Nat} (hN : N ≤ n + 1) {m : Nat} {Γ : Ctx m}
    {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (hd : d.Bounded N) : Interp M Γ e₁ e₂ t :=
  interp M d (within_of_bounded hN d hd)

/-- **Soundness for bounded derivations.** The type of a bounded derivation is never a sort above the universes of
the model, so the conclusion is the one of elements: related elements of the two sides in a code that the type
denotes. -/
theorem soundness_bounded (M : FullModelCore.{v, w} Goal K n) {N : Nat} (hN : N ≤ n + 1) {m : Nat} {Γ : Ctx m}
    {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (hd : d.Bounded N) (p : K.P) (ρ : Valuation M.C p m)
    (hρ : Valid M Γ p ρ) :
    ∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x₁ x₂ : (M.C.S p).El T), DenotesTy M t p ρ ℓ T ∧
      Denotes M e₁ p ρ ℓ T x₁ ∧ Denotes M e₂ p ρ ℓ T x₂ ∧ (M.C.S p).Eqv T x₁ x₂ := by
  have hw := within_of_bounded hN d hd
  cases h : interp M d hw with
  | el s =>
    exact ⟨_, _, s.el₁ p ρ hρ _ (s.ty p ρ hρ), s.el₂ p ρ hρ _ (s.ty p ρ hρ), s.ty p ρ hρ,
      s.den_el₁ p ρ hρ _ _, s.den_el₂ p ρ hρ _ _, (s.el_rel p ρ hρ _ _).eqv⟩
  | ty s =>
    have hl : _ < n := Nat.lt_of_lt_of_le
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le (Der.Bounded.type_sort d hd rfl) hN)) (Nat.le_refl n)
    have hT := denotesTy_sort_intro (M := M) hl p ρ
    exact ⟨_, _, (interp M d hw).el₁ p ρ hρ _ hT, (interp M d hw).el₂ p ρ hρ _ hT, hT,
      (interp M d hw).den_el₁ p ρ hρ _ hT, (interp M d hw).den_el₂ p ρ hρ _ hT,
      (interp M d hw).el_eqv p ρ hρ _ hT⟩

/-- **Consistency for bounded derivations**: in a full model with `n` universes and a stage, no closed term of
`0 = 1` with levels bounded by `N ≤ n + 1`, up to `Goal`. -/
theorem consistency_bounded (M : FullModelCore.{v, w} Goal K n) {N : Nat} (hN : N ≤ n + 1) (p : K.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Bounded N) : Goal :=
  consistency M p d (within_of_bounded hN d hd)

/-- **The numerals for bounded derivations**: definitionally equal numerals are equal, up to `Goal`. -/
theorem numerals_bounded (M : FullModelCore.{v, w} Goal K n) {N : Nat} (hN : N ≤ n + 1) (p : K.P) {k k' : Nat}
    (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Bounded N) (hk : k = k' → Goal) : Goal :=
  numerals_sound M d (within_of_bounded hN d hd) p (emptyValuation p) (valid_nil p _) hk

end Full

end SheafModel

/-- info: 'SheafModel.Full.interpBounded' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.interpBounded

/-- info: 'SheafModel.Full.soundness_bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.soundness_bounded

/-- info: 'SheafModel.Full.consistency_bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.consistency_bounded

/-- info: 'SheafModel.Full.numerals_bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.numerals_bounded
