/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullConsistency
import SheafModel.PresheafFull

/-!
# The presheaf models and the setoid model validate the theory with one universe

The instances of `interp`, `soundness`, `consistency` and `numerals_sound` at the presheaf model over a preorder
(`presheafFull K₀`, one universe, `Goal := False`) and at the setoid model (`setoidFull`, the preorder with one stage).
A derivation is within one universe (`Der.Within 1`) when the only sort that occurs as a term is `Sort 0` (and the
conditions on sums, the unit type and substituted sort variables hold).
-/

set_option autoImplicit false

universe u

namespace SheafModel

namespace Full

open TypeTheory Sheaf

/-- **The presheaf model over a preorder validates the theory with one universe.** -/
noncomputable def presheafInterp (K₀ : BasePreorder.{u}) {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m}
    (d : Der Γ e₁ e₂ t) (hd : d.Within 1) : Interp (presheafFull K₀).toFullModelCore Γ e₁ e₂ t :=
  interp (presheafFull K₀).toFullModelCore d hd

/-- **Soundness in the presheaf model over a preorder**, at every stage and valid valuation. -/
theorem presheaf_soundness (K₀ : BasePreorder.{u}) {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t)
    (hd : d.Within 1) (p : (BasePreorder.lift K₀).P) (ρ : Valuation (presheafFull K₀).C p m)
    (hρ : Valid (presheafFull K₀).toFullModelCore Γ p ρ) :
    (∃ (ℓ : Nat) (T : ((presheafFull K₀).C.S p).U ℓ) (x₁ x₂ : ((presheafFull K₀).C.S p).El T),
      DenotesTy (presheafFull K₀).toFullModelCore t p ρ ℓ T ∧
      Denotes (presheafFull K₀).toFullModelCore e₁ p ρ ℓ T x₁ ∧
      Denotes (presheafFull K₀).toFullModelCore e₂ p ρ ℓ T x₂ ∧ ((presheafFull K₀).C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : ((presheafFull K₀).C.S p).U l), t = .sort l ∧
      DenotesTy (presheafFull K₀).toFullModelCore e₁ p ρ l T₁ ∧
      DenotesTy (presheafFull K₀).toFullModelCore e₂ p ρ l T₂ ∧ ((presheafFull K₀).C.S p).CodeEq T₁ T₂) :=
  soundness (presheafFull K₀).toFullModelCore d hd p ρ hρ

/-- **Consistency from the presheaf model over a preorder with a stage**: no closed term of `0 = 1` within one
universe. -/
theorem presheaf_consistency (K₀ : BasePreorder.{u}) (p : K₀.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within 1) : False :=
  consistency (presheafFull K₀).toFullModelCore ⟨p⟩ d hd

/-- No closed term of `∀ P : Sort 0, P` within one universe. -/
theorem presheaf_consistency_false (K₀ : BasePreorder.{u}) (p : K₀.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) (hd : d.Within 1) : False :=
  consistency_false (presheafFull K₀).toFullModelCore ⟨p⟩ d hd

/-- **The natural numbers of the theory with one universe**: closed numerals that are definitionally equal are
equal. The proposition is stable under double negation, and the model gives it up to `Goal := False`. -/
theorem presheaf_numerals (K₀ : BasePreorder.{u}) (p : K₀.P) {k k' : Nat}
    (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Within 1) : ¬¬ k = k' :=
  fun hk => numerals_sound (presheafFull K₀).toFullModelCore d hd ⟨p⟩ (emptyValuation _) (valid_nil _ _) hk

/-- **The setoid model validates the theory with one universe.** -/
noncomputable def setoidInterp {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (hd : d.Within 1) :
    Interp setoidFull.{u}.toFullModelCore Γ e₁ e₂ t :=
  interp setoidFull.toFullModelCore d hd

/-- **Consistency of the theory with one universe**, from the setoid model. -/
theorem consistency_one {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within 1) :
    False :=
  presheaf_consistency point.{0} PUnit.unit d hd

/-- No closed term of `∀ P : Sort 0, P` in the theory with one universe. -/
theorem consistency_false_one {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (hd : d.Within 1) : False :=
  presheaf_consistency_false point.{0} PUnit.unit d hd

/-- **Definitionally equal numerals of the theory with one universe are equal.** Equality of natural numbers is
decidable, so the double negation is removed. -/
theorem numerals_one {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Within 1) : k = k' :=
  match Nat.decEq k k' with
  | isTrue h => h
  | isFalse h => (presheaf_numerals point.{0} PUnit.unit d hd h).elim

end Full

end SheafModel
