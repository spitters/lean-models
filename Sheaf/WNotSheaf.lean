/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Basic
import Sheaf.WInstances

/-!
# The W-type of presheaves is not a sheaf

Over the one-point preorder `K1`, with the topology `allDense` in which every sieve is dense, take one index, one shape
and one position: `I`, `A` and `B` are the constant unit type, which is a sheaf (`unitIsSheaf`). The W-type `Ty.W` of
these data has no element (`noTree`). A sheaf has an element at a stage that the empty sieve covers. So `Ty.W` is not a
sheaf (`W_not_sheaf`): the W-types of sheaves need nodes that glue (`Sheaf.Glue.W`).
-/

set_option autoImplicit false

namespace Sheaf.WInstances

open Sheaf.Setoid (SmallSetoid)

/-- The topology in which every sieve is dense. -/
@[reducible] def allDense : Topology K1 where
  j := fun _ => Sieve.top _
  j_res := fun _ _ _ => Iff.rfl
  mono := fun _ _ _ _ _ _ => trivial
  unit := fun _ _ _ _ => trivial
  idem := fun _ _ _ _ => trivial
  meet := fun _ _ _ _ _ _ => trivial

attribute [local instance] allDense

/-- The one shape at the one index. -/
abbrev unitShape : Ty (Idx PUnit) := Ty.const _ (SmallSetoid.ofEq PUnit)

/-- The one position of the shape. -/
abbrev unitPos : Ty (ext (Idx PUnit) unitShape) := Ty.const _ (SmallSetoid.ofEq PUnit)

/-- The index of the child. -/
def unitSrc : Tm (ext (ext (Idx PUnit) unitShape) unitPos)
    ((idxTy PUnit).sub ((wk (idxTy PUnit)).comp ((wk unitShape).comp (wk unitPos)))) where
  V := fun _ _ => PUnit.unit
  R := fun _ => rfl

/-- The constant unit type is a sheaf, in every context; so the indices, shapes and positions above are sheaves. -/
def unitIsSheaf {Δ : Ctx K1} : (Ty.const Δ (SmallSetoid.ofEq PUnit)).IsSheaf where
  separated := fun _ _ _ _ _ _ _ => rfl
  glue := fun _ _ _ _ _ => PUnit.unit
  glue_amalg := fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- With one shape and one position there is no tree. -/
theorem noTree {p : K1.P} {x : (Idx PUnit).V p} (t : WV (idxTy PUnit) unitShape unitPos unitSrc p x) : False := by
  induction t with
  | sup a f ih =>
    exact ih _ (K1.refl _) _ ((Idx PUnit).R_refl _ _) a (unitShape.R_refl _ _ a) PUnit.unit

/-- The empty sieve is a cover. -/
def emptyCover : Cover K1 () :=
  Sieve.toCover ⟨fun _ _ => False, fun _ _ _ _ x => x⟩ trivial

/-- **The W-type of presheaves on data that are sheaves is not a sheaf.** -/
theorem W_not_sheaf (hS : (Ty.W (idxTy PUnit) unitShape unitPos unitSrc).IsSheaf) : False :=
  noTree (hS.glue () (pt PUnit.unit) emptyCover (fun _ _ m _ _ => m.2.elim) (fun _ _ _ _ m => m.2.elim)).1

end Sheaf.WInstances
