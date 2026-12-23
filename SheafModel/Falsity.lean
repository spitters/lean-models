/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LocallyConstant
import SheafModel.Fragment
import SheafModel.CompositeCover

/-!
# The false proposition

`sheafBot K p` is the closure of the empty sieve.
-/

set_option autoImplicit false

namespace SheafModel

open Sheaf TypeTheory

variable (K : BasePreorder.{0}) [Topology K]

/-- The empty proposition at a stage: the closure of the empty sieve. -/
def sheafBot (p : K.P) : ((sheafKripkeCore K).S p).U 0 :=
  ⟨⟨Topology.j ⟨fun _ _ => False, fun _ _ _ _ x => x⟩,
    fun q h x => Topology.idem _ q h x⟩⟩


end SheafModel
