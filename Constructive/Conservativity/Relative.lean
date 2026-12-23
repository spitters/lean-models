/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Bound.Core
import Constructive.Model.Arithmetic

/-!
# `Π⁰₂` statements from `choice`, relative to a choice function in the hierarchy

This file applies `pi02_of_choice_tower` (`Constructive.Model.Arithmetic`) to `layCore`, with unique choice by the
completion `completionUC` at both levels. One hypothesis remains at each modality `J P := (P → A) → A`: the stage `top`
of the order in two layers has a choice function that is a set (`ChSAt A`).

Universes: one, the level `i` of the stages; the data `Dat` are in `Type`. `pi02_of_choice_chS_zero` is the case
`i := 0`, with no universe parameter.
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe i

/-- Unique choice at the level `i + 1`, by the completion, at the modality `J P := (P → A) → A`. -/
def highUC (A : Prop) : @LowUC.{i + 1} (Truth.friedman A) :=
  @LowUC.mk (Truth.friedman A) (@completionUC.{i + 1} (Truth.friedman A))

/-- **The remaining hypothesis**: `ChS` for `layCore` at the modality `J P := (P → A) → A`. -/
def ChSAt (A : Prop) : Prop :=
  @TowerCore.ChS (Truth.friedman A) (@completionUC.{i} (Truth.friedman A)) _ _ _
    (@layCore (Truth.friedman A) (@completionUC.{i} (Truth.friedman A)) (highUC.{i} A))

/-- **True `Π⁰₂` statements from `ChS`.** If `ChSAt A` holds for every proposition `A`, then every `Π⁰₂` statement that the
type theory derives from `choice` at `Type`, by a derivation with the sorts `Sort 0`, `Sort 1`, `Sort 2`, is true. -/
theorem pi02_of_choice_chS (H : ∀ A : Prop, ChSAt.{i} A)
    {e : Tm 1} {a b : Tm 3}
    (d : TypeTheory.Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, ∃ j, f k j = g k j :=
  pi02_of_choice_tower.{i, 0} (fun A => ⟨@completionUC (Truth.friedman A), _, _, Dat,
    @layCore (Truth.friedman A) (@completionUC.{i} (Truth.friedman A)) (highUC.{i} A),
    @powS_lay (Truth.friedman A) (@completionUC.{i} (Truth.friedman A)) (highUC.{i} A), H A⟩)
    d hd f g da db

/-- The same with the stages in `Type`: no universe parameter. -/
theorem pi02_of_choice_chS_zero (H : ∀ A : Prop, ChSAt.{0} A)
    {e : Tm 1} {a b : Tm 3}
    (d : TypeTheory.Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, ∃ j, f k j = g k j :=
  pi02_of_choice_chS.{0} H d hd f g da db

end Constructive
