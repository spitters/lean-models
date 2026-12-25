/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTowerSound
import SheafModel.GlueLiftShift

/-!
# Towers of the sheaf model for the named topologies

For every tower `tw` with `m + 1` universes over a preorder `K`:

* for the **double-negation topology**, with `Goal := False`: consistency (`SheafTower.nn_consistent`), no closed
  term of `∀ P : Sort 0, P` (`SheafTower.nn_consistent_false`), derivably equal closed numerals are equal
  (`SheafTower.nn_numerals`); excluded middle is `SheafTower.nn_em_sound` of `GlueTowerEM`;
* for **Friedman's topology** of a proposition `A`, with `Goal := A`: a closed term of `0 = 1` gives `A`
  (`SheafTower.friedman_consistent`), derivably equal closed numerals are equal or `A` holds
  (`SheafTower.friedman_numerals`, `SheafTower.friedman_numerals_or`); excluded middle is
  `SheafTower.friedman_em_sound`;
* for the **trivial topology** the shift holds at every level, so the model of every tower is a `FullModel`, with
  the introduction rule of accessibility (`SheafTower.trivFullModel`). This is the model in presheaves over `K`
  with `m + 1` universes, over `K` itself.

The shift passes down the levels (`shift_of_next`): a tower over a level whose level above has the shift is a full
model (`SheafTower.fullModel_of_next`).
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue TypeTheory Full

/-! ## Double negation -/

section NN

variable {K : BasePreorder.{v}} {m : Nat} [XE : @ExtraBase.{v, u} K Topology.nn]

/-- The proof that the empty sieve covers no stage, in the form the towers take. -/
abbrev nnGoal (K : BasePreorder.{v}) : ∀ p : K.P, @Bot K Topology.nn p → False := fun p b => bot_nn_false p b

variable (tw : @SheafTower.{v, u} K Topology.nn XE False (nnGoal K) m)

include tw

/-- **Consistency of the theory with `m + 1` universes**, from a tower of sheaves for the double-negation topology
over a preorder with a stage. -/
theorem SheafTower.nn_consistent (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within (m + 1)) : False :=
  @SheafTower.consistent.{v, u} K Topology.nn XE False (nnGoal K) m tw p e d hd

/-- No closed term of `∀ P : Sort 0, P` within `m + 1` universes. -/
theorem SheafTower.nn_consistent_false (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (hd : d.Within (m + 1)) : False :=
  @SheafTower.consistent_false.{v, u} K Topology.nn XE False (nnGoal K) m tw p e d hd

/-- **Derivably equal closed numerals are equal**, within `m + 1` universes. -/
theorem SheafTower.nn_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within (m + 1)) : a = b :=
  match Nat.decEq a b with
  | isTrue h => h
  | isFalse h => (@SheafTower.numerals_closed.{v, u} K Topology.nn XE False (nnGoal K) m tw p a b d hd h).elim

end NN

/-! ## Friedman's topology -/

section Friedman

variable {K : BasePreorder.{v}} {m : Nat} (A : Prop) [XE : @ExtraBase.{v, u} K (Topology.friedman A)]

/-- The empty sieve covers a stage only if `A` holds, in the form the towers take. -/
abbrev friedmanGoal (K : BasePreorder.{v}) (A : Prop) : ∀ p : K.P, @Bot K (Topology.friedman A) p → A :=
  fun p b => (bot_friedman_iff A p).1 b

variable (tw : @SheafTower.{v, u} K (Topology.friedman A) XE A (friedmanGoal K A) m)

include tw

/-- **A closed term of `0 = 1` within `m + 1` universes gives `A`.** -/
theorem SheafTower.friedman_consistent (p : K.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within (m + 1)) : A :=
  @SheafTower.consistent.{v, u} K (Topology.friedman A) XE A (friedmanGoal K A) m tw p e d hd

/-- A closed term of `∀ P : Sort 0, P` within `m + 1` universes gives `A`. -/
theorem SheafTower.friedman_consistent_false (p : K.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) (hd : d.Within (m + 1)) : A :=
  @SheafTower.consistent_false.{v, u} K (Topology.friedman A) XE A (friedmanGoal K A) m tw p e d hd

/-- **Derivably equal closed numerals are equal, up to `A`**, within `m + 1` universes. -/
theorem SheafTower.friedman_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within (m + 1)) (hk : a = b → A) : A :=
  @SheafTower.numerals_closed.{v, u} K (Topology.friedman A) XE A (friedmanGoal K A) m tw p a b d hd hk

/-- Derivably equal closed numerals are equal, or `A` holds. -/
theorem SheafTower.friedman_numerals_or (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within (m + 1)) : a = b ∨ A :=
  match Nat.decEq a b with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr (SheafTower.friedman_numerals A tw p d hd fun e => (h e).elim)

end Friedman

/-! ## The trivial topology: presheaves over the preorder itself -/

section Triv

variable {K : BasePreorder.{v}} {m : Nat} [XE : @ExtraBase.{v, u} K (Checks.triv K)] {Goal : Prop}
  {hG : ∀ p : K.P, @Bot K (Checks.triv K) p → Goal}

/-- **The model of a tower for the trivial topology is a full model**: accessibility has its introduction rule. -/
noncomputable def SheafTower.trivFullModel (tw : @SheafTower.{v, u} K (Checks.triv K) XE Goal hG m) :
    FullModel.{v, max v u + 1} Goal K (m + 1) :=
  @SheafTower.fullModel.{v, u} K (Checks.triv K) XE Goal hG m tw
    (@shift_triv K (@modelLevelE.{v, u} K (Checks.triv K) XE))

/-- Its model without accessibility is the model of the tower. -/
theorem SheafTower.trivFullModel_core (tw : @SheafTower.{v, u} K (Checks.triv K) XE Goal hG m) :
    (SheafTower.trivFullModel tw).toFullModelCore =
      @SheafTower.model.{v, u} K (Checks.triv K) XE Goal hG m tw :=
  rfl

end Triv

/-! ## The shift passes down the levels -/

section Down

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {Goal : Prop}
  {hG : ∀ p : K.P, Bot p → Goal} {m : Nat}

/-- **A tower over a level whose level above has the shift is a full model.** -/
noncomputable def SheafTower.fullModel_of_next (tw : SheafTower.{v, u} K Goal hG m)
    (hS : Shift (nextLevel.{v, u} K)) : FullModel.{v, max v u + 1} Goal K (m + 1) :=
  tw.fullModel (shift_of_next hS)

end Down

end SheafModel
