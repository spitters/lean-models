/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.CoverSystem
import SheafModel.BooleanCore
import SheafModel.KripkeFunction

/-!
# The local case analysis of a natural number

`NatCase Z N x`: a cover, and a numeral at every member of the cover to which `x` is related there.
-/

set_option autoImplicit false

namespace SheafModel


universe v w

open Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}}

variable {C : KripkeCore.{v, w} K} {top : Topology K}

/-- **A numeral at every member of a cover**: the local case analysis of an element of `Nat`,
with the numerals as data. -/
structure NatCase {top : Topology K} (Z : CoverSystem K top) (N : LocalNat Goal C top) {p : K.P}
    (x : (C.S p).El (N.natC p)) : Type (max v w) where
  /-- The cover. -/
  cov : Z.Cov p
  /-- The numeral at a member. -/
  num : ∀ (q : K.P) (h : K.le q p), Z.mem cov q h → Nat
  /-- The element is that numeral there. -/
  num_spec : ∀ (q : K.P) (h : K.le q p) (m : Z.mem cov q h),
    Related (C.S q) (C.resEl h x) (N.natIn (num q h m))

end SheafModel
