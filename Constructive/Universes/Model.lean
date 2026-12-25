/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Choice.Instance
import Constructive.Conservativity.Propext
import Constructive.Universes.Instance
import Constructive.Universes.Layers
import Constructive.Universes.Limit

/-!
# A frame with `N` universes from `N` closed stages

The order is `thetaOn (thetaOn Ω_i)`: two layers of data over `Ω_i`. The core over it (`coreOn`) has the first layer as
its data. `Ω_i` is an initial segment, so `N` closed stages below every embedded `Ω_i` are `N` closed stages below
the top of the core.

* `segmentOf`: a smaller well-order of the same universe as an initial segment.
* `frame_of_stages`: **`N` closed stages give a frame with the levels `0, …, N`** and extensionality for truth
  values, for every modality, with unique choice at the levels `i + 1` and `i + 2`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe i

/-! ## A smaller well-order as an initial segment -/

section Seg

variable [Truth] [HasUC.{i + 1}] (Θ A : WellOrderType.{i}) (h : Omega.lt (Omega.mk A) (Omega.mk Θ))

include h in
theorem seg_lt_of (a : A.carrier) : Omega.lt (Omega.mk (A.seg a)) (Omega.mk Θ) :=
  Omega.lt_trans (Omega.seg_lt A a) h

/-- **A smaller well-order of the same universe as an initial segment.** -/
def segmentOf : SegmentIn A Θ where
  e a := posIn Θ (A.seg a) (seg_lt_of Θ A h a)
  t := posIn Θ A h
  lt_iff a b := by
    constructor
    · intro h'
      jcases A.wo.tri a b with h1 | h1 | h1
      · exact h1
      · subst h1
        exact absurd' (Θ.wo.irrefl _ h')
      · exact absurd' (Θ.wo.irrefl _ (Θ.wo.trans h' (posIn_lt _ _ _ (Omega.seg_mono A h1))))
    · intro h'
      exact posIn_lt _ _ _ (Omega.seg_mono A h')
  range θ := by
    constructor
    · intro h'
      have h1 : Omega.lt (Omega.mk (Θ.seg θ)) (Omega.mk A) := by
        rw [posIn_spec Θ A h]
        exact Omega.seg_mono _ h'
      jobtain ⟨a, ha⟩ := (Omega.lt_mk_iff _ _).1 h1
      exact ret ⟨a, Omega.seg_inj Θ ((posIn_spec Θ (A.seg a) (seg_lt_of Θ A h a)).symm.trans ha.symm)⟩
    · intro h'
      jobtain ⟨a, rfl⟩ := h'
      exact posIn_lt _ _ _ (Omega.seg_lt A a)

end Seg

/-! ## Two layers over a well-order -/

section Ord

variable [Truth] [HasUC.{i + 1}] (uc0 : LowUC.{i}) (A : WellOrderType.{i})

theorem leOn_layer : LeOn uc0 A (thetaOn uc0 A) := ret (Or.inr rfl)

theorem lt_secondLayer : Omega.lt (Omega.mk A) (Omega.mk (thetaOn uc0 (thetaOn uc0 A))) :=
  Omega.lt_trans (lt_thetaOn uc0 A) (lt_thetaOn uc0 (thetaOn uc0 A))

/-- `A` as an initial segment of the second layer over it. -/
def segInLayers : SegmentIn A (thetaOn uc0 (thetaOn uc0 A)) := segmentOf _ A (lt_secondLayer uc0 A)

/-- The position of `A` is below the top of the first layer. -/
theorem segInLayers_lt_top : (thetaOn uc0 (thetaOn uc0 A)).wo.lt (segInLayers uc0 A).t
    (topOver uc0 A (thetaOn uc0 A) (leOn_layer uc0 A)) :=
  posIn_lt (thetaOn uc0 (thetaOn uc0 A)) (lt_secondLayer uc0 A)
    (thetaOn_lt_thetaOn uc0 A (thetaOn uc0 A) (leOn_layer uc0 A)) (lt_thetaOn uc0 A)

end Ord

/-! ## The frame -/

section Model

variable [Truth] [uc : HasUC.{i}] (uc1 : LowUC.{i + 1}) (A : WellOrderType.{i})

/-- The first layer over `A`. -/
abbrev firstLayer : WellOrderType.{i} := @thetaOn _ uc1.uc ⟨uc⟩ A

/-- **The core of `Constructive.TowerCore` over the second layer**, with the first layer as its data. -/
def stageCore : Constructive.TowerCore (Constructive.onO uc1 (firstLayer uc1 A)) Dat :=
  Constructive.coreOn uc1 A (firstLayer uc1 A) (@leOn_layer _ uc1.uc ⟨uc⟩ A)

/-- Closed stages up to the position of `A` are closed stages below the top of the core. -/
theorem tower_of_chain {N : Nat} (hN : 0 < N)
    (h : ClosedChain (@thetaOn _ uc1.uc ⟨uc⟩ (firstLayer uc1 A)) (@segInLayers _ uc1.uc ⟨uc⟩ A).t N) :
    Nonempty (ClosedTower (stageCore uc1 A) N) := by
  obtain ⟨cc, h1, h2⟩ := h
  exact ⟨{
    r := cc
    closed := fun n hn => (h1 n hn).1
    mono := h2
    below := fun n hn => ((Constructive.onO uc1 (firstLayer uc1 A)).val_le _ _).2
      (Name.le_trans' _ (h1 n hn).2 ((Constructive.onO uc1 (firstLayer uc1 A)).le_of_lt (@segInLayers_lt_top _ uc1.uc ⟨uc⟩ A)))
    pos := hN }⟩

/-- **A frame with the levels `0, …, N`** from `N` closed stages up to the position of `A`. -/
theorem frame_of_chain {N : Nat} (hN : 0 < N)
    (h : ClosedChain (@thetaOn _ uc1.uc ⟨uc⟩ (firstLayer uc1 A)) (@segInLayers _ uc1.uc ⟨uc⟩ A).t N) :
    ∃ M : Constructive.Universes.UniverseFrame (U (Constructive.onO uc1 (firstLayer uc1 A))) (Constructive.LB (Constructive.groundOf (stageCore uc1 A).data)), M.Lv N := by
  obtain ⟨un⟩ := tower_of_chain uc1 A hN h
  exact ⟨un.frame (Constructive.powS_on uc1 _) (Constructive.TowerCore.chS _), un.frame_lv _ _⟩

end Model

section Stages

variable [Truth] [uc : HasUC.{i + 1}] (uc2 : LowUC.{i + 2})

/-- **`N` closed stages below every embedded `Ω_i` give a frame with the levels `0, …, N`** and extensionality for
truth values, over the sets of the hierarchy along the second layer over `Ω_i`. -/
theorem frame_of_stages {N : Nat} (hN : 0 < N) (hs : ClosedStages.{i, i + 1} N) :
    ∃ M : Constructive.Universes.UniverseFrame (U (Constructive.onO uc2 (firstLayer uc2 omegaOrder.{i})))
      (Constructive.LB (Constructive.groundOf (stageCore uc2 omegaOrder.{i}).data)),
      M.Lv N ∧ M.toGFrame.ExtTwo := by
  obtain ⟨un⟩ := tower_of_chain uc2 omegaOrder.{i} hN
    (hs ⟨uc⟩ (@thetaOn_hub _ uc2.uc ⟨uc⟩ _) (@segInLayers _ uc2.uc ⟨uc⟩ omegaOrder.{i}))
  exact ⟨un.frame (Constructive.powS_on uc2 _) (Constructive.TowerCore.chS _), un.frame_lv _ _,
    Constructive.TowerCore.frame_extTwo _ (Constructive.powS_on uc2 _) (Constructive.TowerCore.chS _)⟩

end Stages

end Constructible.Modal
