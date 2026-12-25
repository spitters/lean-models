/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueSoundness
import SheafModel.GlueWElim
import SheafModel.GlueAccLoc

/-!
# The sheaf model over a preorder with a topology is a full model

* `sheafFullCore K Goal hG : FullModelCore Goal K 1`: the sheaf model over a preorder `K` with any topology, with
  one universe, for every proposition `Goal` that holds wherever the empty sieve covers.
* `sheafFull K Goal hG hS : FullModel Goal K 1`: with the recursor of accessibility into every level, under the
  shift `hS : Shift (modelLevel K)` (the introduction rule of the closure of accessibility at the stages). Without
  the shift the model has the family with inversion and the recursor (`glueAccFamily`, `glueAccRec`) and, as
  another family, accessibility with introduction and induction into propositions (`glueAccProp`).
* `sheafFullTriv`: for the trivial topology the shift holds.
* The corollaries: `sheafFull_soundness`, `sheafFull_consistency`, `sheafFull_numerals` for every topology; for the
  double-negation topology `nnFull`, `nnFull_consistency`, `nnFull_numerals`, `nnFull_em`; for Friedman's topology of
  a proposition `A`, `friedmanFull`, `friedmanFull_consistency`, `friedmanFull_numerals`, `friedmanFull_em`.

Soundness is for derivations within one universe (`Der.Within 1`): the only sort that occurs as a term is `Sort 0`.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue TypeTheory Full

section General

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

/-- **The sheaf model over a preorder with a topology is a full model without the elimination of accessibility
into types**, with one universe. -/
def sheafFullCore : FullModelCore.{v, max v u + 1} Goal K 1 :=
  sheafFullCoreOf.{v, u} K Goal hG (glueFullW (modelLevel.{v, u} K))

/-- **The sheaf model is a full model under the shift.** -/
noncomputable def sheafFull (hS : Shift (modelLevel.{v, u} K)) : FullModel.{v, max v u + 1} Goal K 1 where
  toFullModelCore := sheafFullCore.{v, u} K Goal hG
  acc := glueFullAcc (modelLevel.{v, u} K) hS

/-- **Soundness in the sheaf model**, at every stage and valid valuation. -/
theorem sheafFull_soundness {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m} (d : Der Γ e₁ e₂ t) (hd : d.Within 1)
    (p : K.P) (ρ : Valuation (sheafFullCore.{v, u} K Goal hG).C p m)
    (hρ : Valid (sheafFullCore.{v, u} K Goal hG) Γ p ρ) :
    (∃ (ℓ : Nat) (T : ((sheafFullCore.{v, u} K Goal hG).C.S p).U ℓ)
      (x₁ x₂ : ((sheafFullCore.{v, u} K Goal hG).C.S p).El T),
      DenotesTy (sheafFullCore.{v, u} K Goal hG) t p ρ ℓ T ∧
      Denotes (sheafFullCore.{v, u} K Goal hG) e₁ p ρ ℓ T x₁ ∧
      Denotes (sheafFullCore.{v, u} K Goal hG) e₂ p ρ ℓ T x₂ ∧
      ((sheafFullCore.{v, u} K Goal hG).C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : ((sheafFullCore.{v, u} K Goal hG).C.S p).U l), t = .sort l ∧
      DenotesTy (sheafFullCore.{v, u} K Goal hG) e₁ p ρ l T₁ ∧
      DenotesTy (sheafFullCore.{v, u} K Goal hG) e₂ p ρ l T₂ ∧
      ((sheafFullCore.{v, u} K Goal hG).C.S p).CodeEq T₁ T₂) :=
  soundness (sheafFullCore.{v, u} K Goal hG) d hd p ρ hρ

include hG

/-- **Consistency up to `Goal`**: a closed term of `0 = 1` within one universe gives `Goal`, over a preorder with a
stage. -/
theorem sheafFull_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 1) : Goal :=
  consistency (sheafFullCore.{v, v} K Goal hG) p d hd

/-- **Numerals up to `Goal`**: definitionally equal closed numerals are equal, up to `Goal`. -/
theorem sheafFull_numerals (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hd : d.Within 1) (hk : k = k' → Goal) : Goal :=
  numerals_sound (sheafFullCore.{v, v} K Goal hG) d hd p (emptyValuation p) (valid_nil p _) hk

end General

/-- **The sheaf model for the trivial topology is a full model.** -/
noncomputable def sheafFullTriv (K : BasePreorder.{v}) (Goal : Prop)
    (hG : ∀ p : K.P, @Bot K (Checks.triv K) p → Goal) : FullModel.{v, max v u + 1} Goal K 1 :=
  @sheafFull.{v, u} K (Checks.triv K) Goal hG (@shift_triv K (@modelLevel.{v, u} K (Checks.triv K)))

section Instances

variable (K : BasePreorder.{v})

/-- **The sheaf model for the double-negation topology**, with `Goal := False`. -/
def nnFull : FullModelCore.{v, max v u + 1} False K 1 :=
  sheafNN.{v, u} K (@glueFullW K Topology.nn (@modelLevel.{v, u} K Topology.nn))

/-- Consistency from the sheaves for the double-negation topology. -/
theorem nnFull_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 1) : False :=
  consistency (nnFull.{v, v} K) p d hd

/-- Definitionally equal closed numerals are equal. -/
theorem nnFull_numerals (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hd : d.Within 1) : k = k' :=
  match Nat.decEq k k' with
  | isTrue h => h
  | isFalse h => (numerals_sound (nnFull.{v, v} K) d hd p (emptyValuation p) (valid_nil p _) h).elim

/-- **Excluded middle holds in the sheaf model for the double-negation topology**: the closed type `EM` denotes a
proposition with an element, at every stage. -/
theorem nnFull_em (p : K.P) :
    ∃ T : ((nnFull.{v, u} K).C.S p).U 0, DenotesTy (nnFull.{v, u} K) EM p (emptyValuation p) 0 T ∧
      Nonempty (((nnFull.{v, u} K).C.S p).El T) :=
  nn_em_sound.{v, u} K _ p

/-- **The sheaf model for Friedman's topology of a proposition `A`**, with `Goal := A`. -/
def friedmanFull (A : Prop) : FullModelCore.{v, max v u + 1} A K 1 :=
  sheafFriedman.{v, u} K A (@glueFullW K (Topology.friedman A) (@modelLevel.{v, u} K (Topology.friedman A)))

/-- A closed term of `0 = 1` within one universe gives `A`. -/
theorem friedmanFull_consistency (A : Prop) (p : K.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within 1) : A :=
  consistency (friedmanFull.{v, v} K A) p d hd

/-- Definitionally equal closed numerals are equal, up to `A`. -/
theorem friedmanFull_numerals (A : Prop) (p : K.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hd : d.Within 1) (hk : k = k' → A) : A :=
  numerals_sound (friedmanFull.{v, v} K A) d hd p (emptyValuation p) (valid_nil p _) hk

/-- **Excluded middle holds in the sheaf model for Friedman's topology**, with the negation into the false
proposition of the model. -/
theorem friedmanFull_em (A : Prop) (p : K.P) :
    ∃ T : ((friedmanFull.{v, u} K A).C.S p).U 0,
      DenotesTy (friedmanFull.{v, u} K A) EM p (emptyValuation p) 0 T ∧
      Nonempty (((friedmanFull.{v, u} K A).C.S p).El T) :=
  friedman_em_sound.{v, u} K A _ p

end Instances

end SheafModel
