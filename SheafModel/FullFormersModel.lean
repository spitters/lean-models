/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullOfInvNat
import SheafModel.FullOfInvSum
import SheafModel.FullOfInvQuot
import SheafModel.FullOfInvW
import SheafModel.PresheafAccessible

/-!
# A full model from formers and inversions

`FullFormers.toModel F I`: the formers of a full model with the inversions of its inductive formers are a full model.
The recursors of the natural numbers, sums, quotients, indexed W-types and accessibility are those of `fullNatOf`,
`fullSumOf`, `fullQuotOf`, `fullWOf` and `fullAccOf`. The proposition `Goal` is `False`: the recursor of the natural
numbers needs that related numerals have equal numbers.

`toModel_toFormers`: the formers of the model are the given ones.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

variable {K : BasePreorder.{v}}

/-- **The full model of formers with inversions.** -/
noncomputable def FullFormers.toModel {n : Nat} (F : FullFormers.{v, w} False K n) (I : FullInv F) :
    FullModel.{v, w} False K n where
  C := F.C
  univ := F.univ
  prop_ext := F.prop_ext
  pi := F.pi
  sig := F.sig
  sum := fullSumOf F.sum I.sum
  unit := F.unit
  eq := F.eq
  nat := fullNatOf F.nat I.nat
  quot := fullQuotOf F.quot I.quot
  w := fullWOf F.w I.w
  acc := fullAccOf F.acc (fun {_ _ _} R {_} h x e => I.acc R h x e)

/-- The formers of the model of formers with inversions are the formers. -/
theorem FullFormers.toModel_toFormers {n : Nat} (F : FullFormers.{v, w} False K n) (I : FullInv F) :
    (F.toModel I).toFormers = F :=
  rfl

end SheafModel
