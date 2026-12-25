/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueBasic
import SheafModel.GluePi
import SheafModel.GlueSig
import SheafModel.GlueSum
import SheafModel.GlueNat
import SheafModel.GlueQuot
import SheafModel.FullConsistency

/-!
# The sheaf model over a preorder with a topology: assembly

The formers of the sheaf model over the universe of sheaves with gluing, put together.

* `sheafFullCoreOf K Goal hG W`: the Kripke core `modelCore K` with the universe of propositions, extensionality of
  propositions, `Π`, `Σ`, sums, the unit type, equality, the natural numbers and quotients is a `FullModelCore`
  with one universe, for every former `W` of indexed W-types over that core. The hypothesis `hG` says that `Goal`
  holds wherever the empty sieve covers; it is needed for the injectivity of the numerals.

The number of universes is the last argument of `FullModelCore`; here it is `1`. The statement of soundness
(`Full.soundness`) is for every `FullModelCore` and every number of universes, so an instance with more universes
gives its corollaries without a change.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-- **The sheaf model from a former of indexed W-types**: every field of `FullModelCore` except `w` is the former of
the sheaf model. -/
def sheafFullCoreOfE (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (W : FullW (modelCoreE.{v, u} K)) :
    FullModelCore.{v, max v u + 1} Goal K 1 where
  C := modelCoreE.{v, u} K
  univ := glueFullUniv.{v, u} K
  prop_ext := glue_prop_ext (modelLevelE.{v, u} K)
  pi := glueFullPi (modelLevelE.{v, u} K)
  sig := glueFullSig (modelLevelE.{v, u} K)
  sum := glueFullSum.{v, u} K
  unit := glueFullUnit (modelLevelE.{v, u} K)
  eq := glueFullEq (modelLevelE.{v, u} K)
  nat := glueFullNatE.{v, u} K Goal hG
  quot := glueFullQuot (modelLevelE.{v, u} K)
  w := W

omit XE in
/-- **The sheaf model with one universe from a former of indexed W-types**: `sheafFullCoreOfE` with the family with
one code as the further base codes. -/
def sheafFullCoreOf (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (W : FullW (modelCore.{v, u} K)) :
    FullModelCore.{v, max v u + 1} Goal K 1 :=
  sheafFullCoreOfE.{v, u} (XE := ExtraBase.single.{v, u} K) K Goal hG W

end SheafModel
