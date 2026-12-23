/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.HornClauses.Tables
import Constructive.Majorant.OperationSets

/-!
# The cut over `U o` from the stages alone

`cut_set_core`: over `U o`, the cut of a set of the stage `lev 0` by `P r` is a set, at every shape `r`. The
only hypothesis is `TowerCore`: the stages of the bounds with `pow` and the suprema, the stages of the tower,
and an order without a greatest stage. The tables of the syntax (`Constructive.HornClauses.Tables`) and the
operations of `Base` with their formulas (`Constructive.Majorant.OperationSets`) are constructed.
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

/-- **Over `U o`, the cut of a set of the stage `lev 0` by `P r` is a set of the tower, at every shape `r`**, from
`TowerCore` alone. -/
theorem cut_set_core (r : RSh) {a : U o} (ha : U.stageLt o (c.lev 0) a) :
    ∃ k s, U.stageLt o (c.lev k) s ∧ ∀ x, U.mem o x s ↔ U.mem o x a ∧ P (leafGroundOf c.data).toBase r x :=
  cut_set_U' c.data c.tower r ha

/-- **The cut by `P` over `U o` as a bounded statement**, from `TowerCore` alone. -/
theorem P_iff_internal_core (r : RSh) (x : U o) :
    P (leafGroundOf c.data).toBase r x ↔
      J (∃ n, U.mem o n ((cnamesU c.data).CODE r.m) ∧
        J (∃ V, U1 (leafGroundOf c.data).toBase V ∧
          BdI (leafGroundOf c.data) (tablesU c.data) (cnamesU c.data) (ctablesU c.data) r n V x)) :=
  P_iff_internal_U' c.data r x

end Constructive
