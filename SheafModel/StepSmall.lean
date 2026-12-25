/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepBase
import SheafModel.TowerSmall

/-!
# The small formers of the general step from `n` universes to `n + 1`

For the core `S.core` of the data `S : StepBase Goal K n` of a step (`SheafModel/StepBase.lean`), with the model
below `S.T` and the model above `S.B`:

* `step_prop_ext`: extensionality of propositions, that of the model above;
* `stepEq`: equality, a proposition, formed in the model above;
* `stepUnit`: the unit types, those of the model below at the levels `1` to `n` and those of the model above at the
  levels above `n`.

These are the parts `tower_prop_ext`, `towerEq`, `towerUnit` of `SheafModel/TowerSmall.lean`, for the general step.
The structure `Tower.UnitAt` of the unit type of one level and the case distinction `Tower.lvl` of the levels are
those of the presheaf step.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## Extensionality of propositions and equality: formed in the model above -/

/-- **Extensionality of propositions** of the step: the propositions of the step are those of the model above. -/
theorem step_prop_ext {p : K.P} {A B : (S.core.S p).U 0}
    (f : ∀ {q : K.P} (h : K.le q p), (S.core.S q).El (S.core.resU h A) → (S.core.S q).El (S.core.resU h B))
    (g : ∀ {q : K.P} (h : K.le q p), (S.core.S q).El (S.core.resU h B) → (S.core.S q).El (S.core.resU h A)) :
    (S.core.S p).CodeEq A B :=
  S.B.prop_ext (A := A.1) (B := B.1) f g

/-- **Equality** of the step: the equality of the model above, a proposition. -/
def stepEq : FullEq S.core where
  eq := fun {_ _} A x y => ⟨S.B.eq.eq A.1 x y, PUnit.unit⟩
  eq_intro := fun {_ _ A _ _} r => S.B.eq.eq_intro (A := A.1) r
  eq_elim := fun {_ _ A _ _} t => S.B.eq.eq_elim (A := A.1) t
  eq_along := fun {_ _} h {_ A A₁ _ _ _ _} rx ry => S.B.eq.eq_along h (A := A.1) (A₁ := A₁.1) rx ry

/-! ## The unit types -/

namespace StepSmall

/-- The unit type of a level, by the kind of the level: that of the model above at a level formed directly, the code
of the step of that of the model below at a level from `1` to `n`. -/
def unitAt {ℓ : Nat} : Tower.Lvl n ℓ → Tower.UnitAt S.core ℓ
  | .direct h =>
    { unit := fun p hℓ => StepBase.hiCode (S.B.unit.unit p hℓ) h
      star := fun p hℓ => S.B.unit.star p hℓ
      unit_eqv := fun {_} hℓ x y => S.B.unit.unit_eqv hℓ x y
      unit_along := fun {_ _} hq hℓ => S.B.unit.unit_along hq hℓ }
  | .low _ h₂ =>
    { unit := fun p hℓ => S.ofCodeT (S.T.unit.unit p hℓ) h₂
      star := fun p hℓ => S.ofElT h₂ (S.T.unit.star p hℓ)
      unit_eqv := fun {_} hℓ x y => Related.eqv ((S.elT_related_iff h₂ x y).mpr
        (Related.trans (Related.symm (S.toElT_related h₂ x))
          (Related.trans (Related.of_eqv (S.T.unit.unit_eqv hℓ (S.toElT h₂ x) (S.toElT h₂ y)))
            (S.toElT_related h₂ y))))
      unit_along := fun {p q} hq hℓ => ((S.core.S q).codeEq_equiv _).trans
        (S.ofCodeT_res hq (S.T.unit.unit p hℓ) h₂) (S.ofCodeT_congr h₂ (S.T.unit.unit_along hq hℓ)) }

end StepSmall

/-- **The unit types** of the step. -/
def stepUnit : FullUnit S.core where
  unit := fun p {ℓ} hℓ => (StepSmall.unitAt S (Tower.lvl n ℓ)).unit p hℓ
  star := fun p {ℓ} hℓ => (StepSmall.unitAt S (Tower.lvl n ℓ)).star p hℓ
  unit_eqv := fun {_ ℓ} hℓ x y => (StepSmall.unitAt S (Tower.lvl n ℓ)).unit_eqv hℓ x y
  unit_along := fun {_ _} h {ℓ} hℓ => (StepSmall.unitAt S (Tower.lvl n ℓ)).unit_along h hℓ

end SheafModel
