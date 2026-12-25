/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafPi
import SheafModel.PresheafSigma
import SheafModel.PresheafBasic
import SheafModel.PresheafNat
import SheafModel.PresheafQuot
import SheafModel.PresheafWElim
import SheafModel.PresheafAccessible
import SheafModel.PresheafEmpty
import SheafModel.FullModelLemmas

/-!
# The presheaf model is a full model

For a preorder `K₀` in `Type u`, the presheaves of setoids over `K₀` form a full model with one universe (the
propositions are an element of the level of types), over the preorder `BasePreorder.lift K₀`, which has the stages of
`K₀` in `Type (u + 1)`:

* `presheafFullCore K₀ : FullModelCore False (BasePreorder.lift K₀) 1`;
* `presheafFull K₀ : FullModel False (BasePreorder.lift K₀) 1`, with the recursor of accessibility into every level;
* `presheafAccProp`, `presheafEmptyType`: accessibility with induction into the propositions, and the empty type.

The proposition `Goal` is `False`: related numerals have equal values (`presheafFull_num_inj`).

The setoid model is the case of the preorder with one stage: `setoidFull : FullModel False (BasePreorder.lift point) 1`.

No definition or theorem of this file depends on an axiom.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf

/-- **The presheaf model over a preorder, without the recursor of accessibility.** -/
noncomputable def presheafFullCore (K₀ : BasePreorder.{u}) : FullModelCore False (BasePreorder.lift K₀) 1 where
  C := presheafCore (BasePreorder.lift K₀)
  univ := presheafUniv K₀
  prop_ext := fun f g => presheaf_prop_ext (BasePreorder.lift K₀) f g
  pi := presheafPi K₀
  sig := presheafSig K₀
  sum := presheafSum (BasePreorder.lift K₀)
  unit := presheafUnit (BasePreorder.lift K₀)
  eq := presheafEq (BasePreorder.lift K₀)
  nat := presheafNat False (BasePreorder.lift K₀)
  quot := presheafQuot (BasePreorder.lift K₀)
  w := presheafW K₀

/-- **The presheaf model over a preorder is a full model.** -/
noncomputable def presheafFull (K₀ : BasePreorder.{u}) : FullModel False (BasePreorder.lift K₀) 1 where
  toFullModelCore := presheafFullCore K₀
  acc := presheafAcc (BasePreorder.lift K₀)

/-- Accessibility of the presheaf model with the induction principle into the propositions. -/
noncomputable def presheafAccProp (K₀ : BasePreorder.{u}) : AccProp (presheafFull K₀).C :=
  (presheafAcc (BasePreorder.lift K₀)).toAccProp

/-- The empty type of the presheaf model. -/
noncomputable def presheafEmptyType (K₀ : BasePreorder.{u}) : FullEmpty (presheafFull K₀).C :=
  presheafEmpty (BasePreorder.lift K₀)

/-- **Non-degeneracy.** Related numerals of the presheaf model have equal values. -/
theorem presheafFull_num_inj (K₀ : BasePreorder.{u}) (p : (BasePreorder.lift K₀).P) (k k' : Nat)
    (r : ((presheafFull K₀).C.S p).Eqv _ ((presheafFull K₀).nat.num p k) ((presheafFull K₀).nat.num p k')) :
    k = k' :=
  Decidable.byContradiction fun ne => (presheafFull K₀).nat.num_inj p k k' r fun e => ne e

/-! ## Setoids: the preorder with one stage -/

/-- The preorder with one stage. -/
def point : BasePreorder.{u} where
  P := PUnit
  le := fun _ _ => True
  refl := fun _ => trivial
  trans := fun _ _ => trivial

/-- **The setoid model is a full model**: the presheaf model over the preorder with one stage. -/
noncomputable def setoidFull : FullModel False (BasePreorder.lift point.{u}) 1 := presheafFull point

/-- The stage of the setoid model. -/
def here : (BasePreorder.lift point.{u}).P := ⟨PUnit.unit⟩

/-- In the setoid model the numerals `0` and `1` are not related. -/
theorem setoidFull_zero_ne_one :
    ¬ (setoidFull.{u}.C.S here).Eqv _ (setoidFull.{u}.nat.num here 0) (setoidFull.{u}.nat.num here 1) :=
  fun r => setoidFull.{u}.nat.num_inj here 0 1 r fun e => Nat.noConfusion e

end SheafModel
