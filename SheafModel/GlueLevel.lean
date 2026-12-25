/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFamily
import Sheaf.Glue.Formers

/-!
# The level of the sheaf model

The base family of the sheaf model has the constant sheaf of the booleans (the index of the derived sums,
`Sheaf.Glue.Cd.sumc`), the constant sheaf of the natural numbers, the type of propositions (`Sheaf.Glue.Base.omega`)
and one more code. `modelLevel K` is the level; `modelCore K` the Kripke core of the sheaf model over it.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

/-- **The further base codes of the level of the sheaf model**: a base family with its elements, amalgamation and
cast. The model with one universe takes the family with one code (`ExtraBase.single`, the instance that is found
when no other is given); the model with one more universe takes the universe of sheaves of the level below and
the codes of that universe (`Sheaf.Glue.Base.next`). -/
class ExtraBase (K : BasePreorder.{v}) [Topology K] where
  /-- The base family. -/
  E : Base.{v, u} K
  [st : Base.Strict E]
  /-- The amalgamation and the cast. -/
  am : Base.Amalg E

attribute [instance_reducible, instance] ExtraBase.st

/-- The family with one code: the further base codes of the model with one universe. -/
instance (priority := low) ExtraBase.single (K : BasePreorder.{v}) [Topology K] : ExtraBase.{v, u} K where
  E := Base.single.{v, u}
  am := Base.Amalg.single

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-- The family of types of the sheaf of natural numbers. -/
abbrev XN.{w} : PUnit.{w + 1} → Type w :=
  fun _ => ULift.{w} Nat

/-- The base family of the sheaf model without the booleans: the natural numbers, the propositions, and the
further base codes. -/
abbrev modelBase₀ : Base.{v, u} K :=
  Base.sum (Base.const.{v, u} XN.{max v u}) (Base.sum Base.omega.{v, u} XE.E)

/-- The base family of the sheaf model. -/
abbrev modelBase : Base.{v, u} K :=
  CBase.{v, u} Cd.XB.{max v u} (modelBase₀.{v, u} K)

/-- The amalgamation and the cast of the base family of the sheaf model. -/
def modelAmalg : Base.Amalg (modelBase.{v, u} K) :=
  Base.Amalg.sum (Base.Amalg.const.{v, u} Cd.XB.{max v u})
    (Base.Amalg.sum (Base.Amalg.const.{v, u} XN.{max v u}) (Base.Amalg.sum Base.Amalg.omega XE.am))

/-- **The level of the sheaf model with given further base codes.** -/
def modelLevelE : Glue.Level.{v, u} K where
  Bs := modelBase.{v, u} K
  am := modelAmalg.{v, u} K

/-- **The Kripke core of the sheaf model with given further base codes.** -/
abbrev modelCoreE : KripkeCore.{v, max v u + 1} K :=
  glueCore (modelLevelE.{v, u} K)

omit XE in
/-- **The level of the sheaf model** with one universe: the further base codes are the family with one code. -/
abbrev modelLevel : Glue.Level.{v, u} K :=
  modelLevelE.{v, u} (XE := ExtraBase.single.{v, u} K) K

omit XE in
/-- **The Kripke core of the sheaf model.** -/
abbrev modelCore : KripkeCore.{v, max v u + 1} K :=
  glueCore (modelLevel.{v, u} K)

/-- The base code of the natural numbers. -/
abbrev natT (p : K.P) : (modelBase.{v, u} K).T p := Sum.inr (Sum.inl PUnit.unit)

/-- The base code of the type of propositions. -/
abbrev omegaT (p : K.P) : (modelBase.{v, u} K).T p := Sum.inr (Sum.inr (Sum.inl PUnit.unit))

/-- The base code of the booleans. -/
abbrev boolT (p : K.P) : (modelBase.{v, u} K).T p := Sum.inl PUnit.unit

end SheafModel
