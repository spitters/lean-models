/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Mathlib.Logic.Equiv.Defs

/-!
# Small setoids

* `SmallSetoid`: a type with an equivalence relation.
* `Proof P`: a proposition as a type in any universe.
-/

set_option autoImplicit false

universe u v

namespace Sheaf.Setoid

section Base



/-- A small setoid: a type with an equivalence relation. -/
structure SmallSetoid : Type (u + 1) where
  /-- The carrier. -/
  carrier : Type u
  /-- The equivalence relation. -/
  eqv : carrier → carrier → Prop
  /-- Reflexivity. -/
  eqv_refl : ∀ x, eqv x x
  /-- Symmetry. -/
  eqv_symm : ∀ {x y}, eqv x y → eqv y x
  /-- Transitivity. -/
  eqv_trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z

/-- The setoid of a type with equality as its relation. -/
def SmallSetoid.ofEq (X : Type u) : SmallSetoid.{u} where
  carrier := X
  eqv := fun a b => a = b
  eqv_refl := fun _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h h' => h.trans h'

/-- A proposition as a type of the universe level `u`. -/
abbrev Proof (p : Prop) : Type u := ULift.{u} (PLift p)

end Base

end Sheaf.Setoid
