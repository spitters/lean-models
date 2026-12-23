/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GluedSum
import SheafModel.SheafBoolean

/-!
# The sum part of the sheaf model

Sums on the levels `1` to `5` (`sheafSums`), and the sum part they give (`sheafSumPart`, `friedmanSumPart`).
-/

set_option autoImplicit false

namespace SheafModel

open Sheaf TypeTheory

section Sheaf

variable (K : BasePreorder.{0}) [Topology K] {Goal : Prop} (hJ : Topology.PointedCollapsing K Goal)

/-- Sums on level `1`. -/
noncomputable def sheafSum₁ : SumStructure Goal (sheafTowerLift.{0} K).M1.tp :=
  SumStructure.unlift (levelSum (K₀ := K) hJ)

/-- Sums on level `2`. -/
noncomputable def sheafSum₂ : SumStructure Goal (sheafTowerLift.{0} K).M2.tp :=
  SumStructure.unlift (SumStructure.unlift (levelSum (K₀ := BasePreorder.lift K) (hJ.lift)))

/-- Sums on level `3`. -/
noncomputable def sheafSum₃ : SumStructure Goal (sheafTowerLift.{0} K).M3.tp :=
  SumStructure.unlift (SumStructure.unlift (SumStructure.unlift
    (levelSum (K₀ := BasePreorder.lift (BasePreorder.lift K)) (hJ.lift.lift))))

/-- Sums on level `4`. -/
noncomputable def sheafSum₄ : SumStructure Goal (sheafTowerLift.{0} K).M4.tp :=
  SumStructure.unlift (SumStructure.unlift (SumStructure.unlift (SumStructure.unlift
    (levelSum (K₀ := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K)))
      (hJ.lift.lift.lift)))))

/-- Sums on level `5`. -/
noncomputable def sheafSum₅ : SumStructure Goal (sheafTowerLift.{0} K).M5.tp :=
  SumStructure.unlift (SumStructure.unlift (SumStructure.unlift (SumStructure.unlift (SumStructure.unlift
    (levelSum (K₀ := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))
      (hJ.lift.lift.lift.lift))))))

/-- **Sums on the levels `1, …, 5` of the sheaf model.** -/
noncomputable def sheafSums : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 5 → SumStructure Goal ((sheafLevels K).tp ℓ) :=
  fun ℓ => Nat.casesOn (motive := fun ℓ => 1 ≤ ℓ → ℓ ≤ 5 → SumStructure Goal ((sheafLevels K).tp ℓ)) ℓ
    (fun h _ => (not_one_le_zero h).elim)
    fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 → n + 1 ≤ 5 →
        SumStructure Goal ((sheafLevels K).tp (n + 1))) n
      (fun _ _ => (sheafSum₁ K hJ).ulift)
      fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 → n + 1 + 1 ≤ 5 →
          SumStructure Goal ((sheafLevels K).tp (n + 1 + 1))) n
        (fun _ _ => (sheafSum₂ K hJ).ulift)
        fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 + 1 → n + 1 + 1 + 1 ≤ 5 →
            SumStructure Goal ((sheafLevels K).tp (n + 1 + 1 + 1))) n
          (fun _ _ => (sheafSum₃ K hJ).ulift)
          fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 + 1 + 1 →
              n + 1 + 1 + 1 + 1 ≤ 5 → SumStructure Goal ((sheafLevels K).tp (n + 1 + 1 + 1 + 1))) n
            (fun _ _ => (sheafSum₄ K hJ).ulift)
            fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 + 1 + 1 + 1 →
                n + 1 + 1 + 1 + 1 + 1 ≤ 5 →
                SumStructure Goal ((sheafLevels K).tp (n + 1 + 1 + 1 + 1 + 1))) n
              (fun _ _ => (sheafSum₅ K hJ).ulift)
              fun n _ h => (not_six_le_five n h).elim

variable {K} in
/-- **The sum part of the sheaf model.** -/
noncomputable def sheafSumPart (hJ : Topology.PointedCollapsing K Goal) :
    SumPart (sheafLogicalPart K hJ.pointed hJ.collapse) :=
  TowerData.sumOf (sheafTowerData K hJ.pointed hJ.collapse) (sheafSums K hJ)

end Sheaf

/-- **The sum part of the sheaf model for `Topology.friedman A`.** -/
noncomputable def friedmanSumPart (K : BasePreorder.{0}) (A : Prop) : SumPart (friedmanLogicalPart K A) :=
  @sheafSumPart K (Topology.friedman A) A (Topology.PointedCollapsing.friedman A)

end SheafModel
