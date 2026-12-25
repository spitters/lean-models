/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.ClosedStage.OrderType
import Constructible.Function

/-!
# Closed stages

`Θ` is a well-order without last element in any universe, and `OmegaIn o` embeds `Ω_i`, the
well-order of the well-orders in `Type i`, as the initial segment of `Θ` below `t`.

`L.ClosedAt o r` says that the stage `L_r` is closed under the operations of type theory:

* `r` is a nonzero limit of limits;
* **collection** (`rep`): for `f : L Θ` and `α < r`, the values in `L_r` of the relation `f` on
  `L_α` can be taken in one `L_δ`, `δ < r`;
* **power sets** (`pow`): for `α < r`, all constructible subsets of `L_α` lie in one `L_δ`, `δ < r`.

This is inaccessibility of `r` inside the constructible hierarchy, stated for the sets of `L Θ`.
`L.ChainTo o t N` says that there are `N` closed stages up to `t`, and `L.Stages N` that there are
`N` closed stages below every embedded `Ω_i`.

Counterpart: Kunen, *Set Theory*, I.13 (inaccessible cardinals).
-/

namespace Constructible.Hierarchy

universe i v

/-- `Ω_i` as the initial segment of `Θ` below `t`, for `Θ` in any universe. -/
structure OmegaIn {Θ : Type v} (o : WO Θ) where
  /-- The embedding. -/
  e : Omega.{i} → Θ
  /-- The strict upper bound of the range. -/
  t : Θ
  /-- The embedding preserves and reflects the order. -/
  lt_iff : ∀ x y, o.lt (e x) (e y) ↔ Omega.lt x y
  /-- The range is the initial segment below `t`. -/
  range : ∀ θ, o.lt θ t ↔ ∃ x, e x = θ

namespace L

variable {Θ : Type v} {o : WO Θ}

/-- **The closure of `L_r`**: `r` is a nonzero limit of limits, the values in `L_r` of a relation of
`L Θ` on a smaller stage are collected in a smaller stage, and all constructible subsets of a
smaller stage lie in a smaller stage. -/
structure ClosedAt (o : WO Θ) (r : Θ) : Prop where
  /-- `r` is not the least stage. -/
  pos : ∃ v, o.lt v r
  /-- `r` is a limit. -/
  lim : o.IsLimit r
  /-- `r` is a limit of limits. -/
  lims : ∀ α, o.lt α r → ∃ l, o.lt α l ∧ o.lt l r ∧ o.IsLimit l
  /-- Collection below `r`, for the relations of `L Θ`. -/
  rep : ∀ α, o.lt α r → ∀ f : L o, ∃ δ, o.lt δ r ∧ ∀ a, stageLt o α a →
    (∃ y, stageLt o r y ∧ Rel o f a y) → ∃ y, stageLt o δ y ∧ Rel o f a y
  /-- Power sets below `r`. -/
  pow : ∀ α, o.lt α r → ∃ δ, o.lt δ r ∧ ∀ s : L o, (∀ z, mem o z s → stageLt o α z) → stageLt o δ s

/-- `N` closed stages up to `t`. -/
def ChainTo (o : WO Θ) (t : Θ) (N : Nat) : Prop :=
  ∃ c : Nat → Θ, (∀ n, n < N → ClosedAt o (c n) ∧ o.le (c n) t) ∧ ∀ n, n + 1 < N →
    o.lt (c n) (c (n + 1))

/-- **`N` closed stages below every embedded `Ω_i`**, for the well-orders without a last element in
`Type v`. -/
def Stages (N : Nat) : Prop :=
  ∀ (_ : ∀ α : Type v, Subsingleton α → Nonempty α → α) {Θ : Type v} {o : WO Θ}
    (_ : ∀ v : Θ, ∃ w, o.lt v w)
    (E : OmegaIn.{i} o), ChainTo o E.t N

end L

end Constructible.Hierarchy
