/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Instance
import Constructive.Interpretation.Arithmetic

/-!
# `Π⁰₂` statements from a hierarchy with power sets and a choice function

`pi02_of_choice_tower`: `pi02_of_choice_friedman` (`Constructive.Interpretation.Arithmetic`) with the hypothesis "the
interface `GFrame` has an instance at every modality `J P := (P → A) → A`" replaced by: at every such
modality there are unique choice, a well-order `o` of stages, data `B`, and `c : TowerCore o B` with

* `PowS o`: a power set at every stage, and
* `c.ChS`: a choice function, as a set, for the inhabited sets of the stage `top`.

Universes: `u` (the stages `W`, the sets `U o`, unique choice `HasUC.{u}`) and `w` (the data `B`); the bounds
of the instance are in `Type (max u w)`. Unique choice is a hypothesis of the statement only in form: the
completion `Truth.completionUC` is an instance at every modality and every level, and `GFrame` does not mention
`HasUC` (`pi02_of_choice_tower_comp`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe u w

/-- **`Π⁰₂` statements from the stages.** If at each modality `J P := (P → A) → A` there are unique choice and a
well-order of stages with `TowerCore`, `PowS` and `ChS`, then every `Π⁰₂` statement that the core derives from
`choice` at `Type`, by a derivation with the sorts `Sort 0`, `Sort 1`, `Sort 2`, is true. -/
theorem pi02_of_choice_tower
    (H : ∀ A : Prop, ∃ (uc : @HasUC.{u} (Truth.friedman A)) (W : Type u) (o : @WO (Truth.friedman A) W)
      (B : Type w) (c : @TowerCore (Truth.friedman A) uc W o B),
      @PowS (Truth.friedman A) uc W o ∧ @TowerCore.ChS (Truth.friedman A) uc W o B c)
    {e : Tm 1} {a b : Tm 3}
    (d : TypeTheory.Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, ∃ j, f k j = g k j :=
  pi02_of_choice_friedman.{u, max u w} (fun A => by
    obtain ⟨uc, W, o, B, c, hP, hC⟩ := H A
    exact ⟨_, _, ⟨@TowerCore.frame (Truth.friedman A) uc W o B c hP hC⟩⟩) d hd f g da db

/-- The same with unique choice by the completion, which is an instance at every modality. -/
theorem pi02_of_choice_tower_comp
    (H : ∀ A : Prop, ∃ (W : Type u) (o : @WO (Truth.friedman A) W) (B : Type w)
      (c : @TowerCore (Truth.friedman A) (@completionUC (Truth.friedman A)) W o B),
      @PowS (Truth.friedman A) (@completionUC (Truth.friedman A)) W o ∧
        @TowerCore.ChS (Truth.friedman A) (@completionUC (Truth.friedman A)) W o B c)
    {e : Tm 1} {a b : Tm 3}
    (d : TypeTheory.Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, ∃ j, f k j = g k j :=
  pi02_of_choice_tower.{u, w} (fun A => by
    obtain ⟨W, o, B, c, h⟩ := H A
    exact ⟨@completionUC (Truth.friedman A), W, o, B, c, h⟩) d hd f g da db

end Constructive
