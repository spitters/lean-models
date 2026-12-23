/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.IdJ
import Cwf.Instances.Set
import Cwf.Instances.Cont

/-!
# Instances of the identity type without reflection

* `SetCwF.intId`: the set model, from its identity type with reflection. It uses no choice.
* The model of containers has `ContF.intId` (`Cwf/Instances/Cont.lean`) and no identity type with
  reflection.
* `intId_not_from_reflection`: so `IntId` does not imply `ExtId`.
-/

namespace Cwf

universe u

/-- **The identity type of the set model, with `J`.** -/
def SetCwF.intId : SetCwF.cwf.{u}.IntId := SetCwF.id.toExtId.toIntId SetCwF.omega

/-- **A model can have an identity type with `J` and none with reflection**, both of level `0`: the
containers. -/
theorem intId_not_from_reflection :
    Nonempty ContF.cwf.{u}.IntId ∧ ¬ Nonempty ContF.cwf.{u}.ExtId :=
  ⟨⟨ContF.intId⟩, fun ⟨I⟩ => ContF.no_extId I⟩

end Cwf
