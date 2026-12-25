/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullConsistency
import SheafModel.FullWithinSome

/-!
# Soundness for the whole theory, by the number of universes of a derivation

Every derivation `d` of `Der` is within a least number of universes, `d.universes` (`Der.within_iff`). So a full model
with at least `d.universes` universes interprets `d`, with no other condition on `d`:

* `interpOf`, `soundness_of_le`: the interpretation and soundness;
* `consistency_of_le`, `consistency_false_of_le`, `numerals_of_le`: the corollaries for a model with a stage, up to
  `Goal`;
* `lt_universes_of_false`, `lt_universes_of_forall`, `lt_universes_of_numerals`: a closed derivation of `0 = 1`, of
  `∀ P : Sort 0, P` or of an equality of two different numerals needs more universes than any model for `Goal := False`
  with a stage has.

**What is left for the consistency of the whole theory**: `consistency_of_models`, `consistency_false_of_models`,
`numerals_of_models` have the hypothesis that for every `N` there is a full model for `Goal := False` with at least `N`
universes and a stage, all in one universe of Lean. It is not proved in this development, which has models with up
to four universes; the construction of each further universe raises the universe of Lean. For one derivation `d` a single model with at least `d.universes`
universes suffices, in any universe of Lean.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

section Model

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (M : FullModelCore.{v, w} Goal K n)

include M

/-- **The interpretation of a derivation in a model with enough universes.** -/
def interpOf {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (h : d.universes ≤ n) :
    Interp M Γ e₁ e₂ t :=
  interp M d ((d.within_iff n).mpr h)

/-- **Soundness for every derivation**, in a model with enough universes. -/
theorem soundness_of_le {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (h : d.universes ≤ n) (p : K.P)
    (ρ : Valuation M.C p m) (hρ : Valid M Γ p ρ) :
    (∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x₁ x₂ : (M.C.S p).El T), DenotesTy M t p ρ ℓ T ∧ Denotes M e₁ p ρ ℓ T x₁ ∧
      Denotes M e₂ p ρ ℓ T x₂ ∧ (M.C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : (M.C.S p).U l), t = .sort l ∧ DenotesTy M e₁ p ρ l T₁ ∧ DenotesTy M e₂ p ρ l T₂ ∧
      (M.C.S p).CodeEq T₁ T₂) :=
  soundness M d ((d.within_iff n).mpr h) p ρ hρ

/-- **A closed term of `0 = 1` gives `Goal`**, from a model with a stage and enough universes for its derivation. -/
theorem consistency_of_le (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (h : d.universes ≤ n) : Goal :=
  consistency M p d ((d.within_iff n).mpr h)

/-- A closed term of `∀ P : Sort 0, P` gives `Goal`. -/
theorem consistency_false_of_le (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (h : d.universes ≤ n) : Goal :=
  consistency_false M p d ((d.within_iff n).mpr h)

/-- **Derivably equal closed numerals are equal, up to `Goal`.** -/
theorem numerals_of_le (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (h : d.universes ≤ n) (hk : k = k' → Goal) : Goal :=
  numerals_sound M d ((d.within_iff n).mpr h) p (emptyValuation p) (valid_nil p _) hk

end Model

/-! ## Models for `Goal := False`

In this section and the next a model is one for `Goal := False`. -/

section False

variable {K : BasePreorder.{v}} {n : Nat} (M : FullModelCore.{v, w} False K n)

include M

/-- **A closed derivation of `0 = 1` needs more universes than any model with a stage has.** -/
theorem lt_universes_of_false (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) :
    n < d.universes :=
  (Nat.lt_or_ge n d.universes).elim id fun h => (consistency_of_le M p d h).elim

/-- A closed derivation of `∀ P : Sort 0, P` needs more universes than any model with a stage has. -/
theorem lt_universes_of_forall (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) :
    n < d.universes :=
  (Nat.lt_or_ge n d.universes).elim id fun h => (consistency_false_of_le M p d h).elim

/-- A derivation of an equality of two different numerals needs more universes than any model with a stage has. -/
theorem lt_universes_of_numerals (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hk : k ≠ k') : n < d.universes :=
  (Nat.lt_or_ge n d.universes).elim id fun h => (numerals_of_le M p d h hk).elim

end False

/-! ## All universes at once -/

/-- **Consistency of the whole theory from models with every number of universes.** If for every `N` some full model
for `Goal := False` with at least `N` universes has a stage, then `Der` has no closed term of `0 = 1`. The models are in one universe of
Lean; this hypothesis is not proved in this development. -/
theorem consistency_of_models
    (H : ∀ N : Nat, ∃ (n : Nat) (K : BasePreorder.{v}) (_ : FullModelCore.{v, w} False K n), N ≤ n ∧ Nonempty K.P)
    {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) : False :=
  (H d.universes).elim fun _ h => h.elim fun _ h => h.elim fun M h =>
    h.2.elim fun p => consistency_of_le M p d h.1

/-- No closed term of `∀ P : Sort 0, P` in the whole theory, from models with every number of universes. -/
theorem consistency_false_of_models
    (H : ∀ N : Nat, ∃ (n : Nat) (K : BasePreorder.{v}) (_ : FullModelCore.{v, w} False K n), N ≤ n ∧ Nonempty K.P)
    {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) : False :=
  (H d.universes).elim fun _ h => h.elim fun _ h => h.elim fun M h =>
    h.2.elim fun p => consistency_false_of_le M p d h.1

/-- **The numerals of the whole theory from models with every number of universes.** -/
theorem numerals_of_models
    (H : ∀ N : Nat, ∃ (n : Nat) (K : BasePreorder.{v}) (_ : FullModelCore.{v, w} False K n), N ≤ n ∧ Nonempty K.P)
    {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) : k = k' :=
  match Nat.decEq k k' with
  | isTrue h => h
  | isFalse hk =>
    ((H d.universes).elim fun _ h => h.elim fun _ h => h.elim fun M h =>
      h.2.elim fun p => numerals_of_le M p d h.1 hk).elim

/-- info: 'SheafModel.Full.interpOf' does not depend on any axioms -/
#guard_msgs in
#print axioms interpOf

/-- info: 'SheafModel.Full.soundness_of_le' does not depend on any axioms -/
#guard_msgs in
#print axioms soundness_of_le

/-- info: 'SheafModel.Full.lt_universes_of_false' does not depend on any axioms -/
#guard_msgs in
#print axioms lt_universes_of_false

/-- info: 'SheafModel.Full.lt_universes_of_forall' does not depend on any axioms -/
#guard_msgs in
#print axioms lt_universes_of_forall

/-- info: 'SheafModel.Full.lt_universes_of_numerals' does not depend on any axioms -/
#guard_msgs in
#print axioms lt_universes_of_numerals

/-- info: 'SheafModel.Full.consistency_of_models' does not depend on any axioms -/
#guard_msgs in
#print axioms consistency_of_models

/-- info: 'SheafModel.Full.consistency_false_of_models' does not depend on any axioms -/
#guard_msgs in
#print axioms consistency_false_of_models

/-- info: 'SheafModel.Full.numerals_of_models' does not depend on any axioms -/
#guard_msgs in
#print axioms numerals_of_models

end Full

end SheafModel
