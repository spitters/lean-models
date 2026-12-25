/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Choice.Instance
import Constructive.Conservativity.Relative

/-!
# `Π⁰₂` statements from `choice`

`pi02_of_choice`: `pi02_of_choice_chS` with its hypothesis `ChS` discharged by `TowerCore.chS`, which holds for
every `TowerCore`.
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe i

/-- `ChS` for `layCore` at every Friedman modality. -/
theorem chSAt (A : Prop) : ChSAt.{i} A :=
  @TowerCore.chS (Truth.friedman A) (@completionUC.{i} (Truth.friedman A)) _ _ _
    (@layCore (Truth.friedman A) (@completionUC.{i} (Truth.friedman A)) (highUC.{i} A))

/-- **Every `Π⁰₂` statement that the type theory derives from `choice` at `Type` is true.** Let the term `e` have the
type `∀ x : ℕ, ∃ y : ℕ, a x y = b x y` in the context `choice`, and let `a` and `b` compute `f` and `g` on numerals:
for all `k` and `j` the judgements `a k j ≡ f k j : ℕ` and `b k j ≡ g k j : ℕ` are derivable in the same context. All
these derivations have the sorts `Sort 0`, `Sort 1`, `Sort 2` only (`Der.Bounded 5`). Then for every `k` there is a `j`
with `f k j = g k j`. The proof uses neither excluded middle nor choice.

The statement is also a corollary of `three_without_collection` (`Constructive.Conservativity.Usable`), which allows
every context of `propext` and `choice` at `Sort 0`, `Sort 1`, `Sort 2`. -/
theorem pi02_of_choice
    {e : Tm 1} {a b : Tm 3}
    (d : TypeTheory.Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, ∃ j, f k j = g k j :=
  pi02_of_choice_chS_zero chSAt d hd f g da db

end Constructive
