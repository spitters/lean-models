/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Universes.Chain
import Constructive.Bound.Layers

/-!
# An order that contains `Ω_i`, and its closed stages

* `embIn A`, `topIn A`: a well-order `A` as the initial segment of `limitOrder A` below `topIn A`; `limitOrder A` is
  the limit of the successors of `A`.
* `omegaLimit`, `omegaIn`, `omegaLimit_hub`: the case `A := Ω_i`; the order has no last element. Unique choice is used at
  the level `i + 1`, for `Ω_i` and the sets, and at the level `i + 2`, for the order types of `Type (i + 1)`, in
  which the limit is formed; the second is passed wrapped (`LowUC`).
* `closedStage_omega_of_typeCollection`: from Collection at the universe `i`, the stage of `Ω_i` in the hierarchy along
  `omegaLimit` is closed.
* `chain_omega`, `chain_two`, `chain_three`: **from Collection at two (three) universes, two (three) closed stages.**
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe i

section Emb

variable [Truth] [HasUC.{i + 1}] (A : WellOrderType.{i})

theorem lt_limitOrder : Omega.lt (Omega.mk A) (Omega.mk (limitOrder A)) := succIter_lt_limitOrder A 0

theorem seg_lt_limitOrder (a : A.carrier) : Omega.lt (Omega.mk (A.seg a)) (Omega.mk (limitOrder A)) :=
  Omega.lt_trans (Omega.seg_lt A a) (lt_limitOrder A)

/-- The position of `A` in the limit of its successors. -/
def topIn : (limitOrder A).carrier := posIn (limitOrder A) A (lt_limitOrder A)

/-- The position of an element of `A`. -/
def embIn (a : A.carrier) : (limitOrder A).carrier := posIn (limitOrder A) (A.seg a) (seg_lt_limitOrder A a)

theorem embIn_lt_top (a : A.carrier) : (limitOrder A).wo.lt (embIn A a) (topIn A) :=
  posIn_lt _ _ _ (Omega.seg_lt A a)

theorem embIn_lt_iff (a b : A.carrier) : (limitOrder A).wo.lt (embIn A a) (embIn A b) ↔ A.wo.lt a b := by
  constructor
  · intro h
    jcases A.wo.tri a b with h1 | h1 | h1
    · exact h1
    · subst h1
      exact absurd' ((limitOrder A).wo.irrefl _ h)
    · exact absurd' ((limitOrder A).wo.irrefl _ ((limitOrder A).wo.trans h (posIn_lt _ _ _ (Omega.seg_mono A h1))))
  · intro h
    exact posIn_lt _ _ _ (Omega.seg_mono A h)

theorem embIn_range (θ : (limitOrder A).carrier) : (limitOrder A).wo.lt θ (topIn A) ↔ J (∃ a, embIn A a = θ) := by
  constructor
  · intro h
    have h1 : Omega.lt (Omega.mk ((limitOrder A).seg θ)) (Omega.mk A) := by
      rw [posIn_spec (limitOrder A) A (lt_limitOrder A)]
      exact Omega.seg_mono _ h
    jobtain ⟨a, ha⟩ := (Omega.lt_mk_iff _ _).1 h1
    exact ret ⟨a, Omega.seg_inj (limitOrder A)
      ((posIn_spec (limitOrder A) (A.seg a) (seg_lt_limitOrder A a)).symm.trans ha.symm)⟩
  · intro h
    jobtain ⟨a, rfl⟩ := h
    exact embIn_lt_top A a

/-- The limit of the successors has no last element. -/
theorem limitOrder_hub (c : (limitOrder A).carrier) : J (∃ d, (limitOrder A).wo.lt c d) := by
  jobtain ⟨⟨n⟩, hn⟩ := (Omega.lt_ssup _ _).1 (Omega.seg_lt (limitOrder A) c)
  refine ret ⟨posIn (limitOrder A) (succIter A (n + 1)) (succIter_lt_limitOrder A (n + 1)), lt_of_seg_lt _ ?_⟩
  rw [← posIn_spec]
  exact Omega.lt_of_le_of_lt hn (succIter_lt A n)

end Emb

section Top

variable [Truth] [uc : HasUC.{i + 1}] (uc2 : LowUC.{i + 2})

/-- **An order that contains `Ω_i`**: the limit of its successors. -/
def omegaLimit : WellOrderType.{i + 1} := @limitOrder.{i + 1} _ uc2.uc omegaOrder.{i}

/-- `Ω_i` is an initial segment of it. -/
def omegaIn : OmegaIn.{i, i + 1} (omegaLimit uc2) where
  e := @embIn.{i + 1} _ uc2.uc omegaOrder.{i}
  t := @topIn.{i + 1} _ uc2.uc omegaOrder.{i}
  lt_iff := @embIn_lt_iff.{i + 1} _ uc2.uc omegaOrder.{i}
  range := @embIn_range.{i + 1} _ uc2.uc omegaOrder.{i}

theorem omegaLimit_hub (c : (omegaLimit uc2).carrier) : J (∃ d, (omegaLimit uc2).wo.lt c d) :=
  @limitOrder_hub.{i + 1} _ uc2.uc omegaOrder.{i} c

/-- **From regularity, the stage of `Ω_i` in `L omegaLimit` is closed.** -/
theorem closedStage_omega (hR : Omega.Regular.{i}) : ClosedStage (omegaLimit uc2).wo (omegaIn uc2).t :=
  closedStage_of_regular hR (omegaLimit_hub uc2) (omegaIn uc2)

/-- **From Collection for types at the level `i`, the stage of `Ω_i` in `L omegaLimit` is closed.** -/
theorem closedStage_omega_of_typeCollection (h : TypeCollection.{i}) : ClosedStage (omegaLimit uc2).wo (omegaIn uc2).t :=
  closedStage_omega uc2 (regular_of_typeCollection h)

/-- **From Collection for trees at the level `i`, the stage of `Ω_i` in `L omegaLimit` is closed.** -/
theorem closedStage_omega_of_treeCollection (h : TreeCollection.{i}) : ClosedStage (omegaLimit uc2).wo (omegaIn uc2).t :=
  closedStage_omega uc2 (regular_of_treeCollection h)

/-- `N` closed stages below every embedded `Ω_i` are `N` closed stages of `L omegaLimit`. -/
theorem chain_omega {N : Nat} (hs : ClosedStages.{i, i + 1} N) : ClosedChain (omegaLimit uc2) (omegaIn uc2).t N :=
  hs ⟨uc⟩ (omegaLimit_hub uc2) (omegaIn uc2)

end Top

/-! ## Two and three closed stages

The pattern for `k` stages: Collection at the `k` levels `i, …, i + k - 1`; unique choice at `i + 1, …, i + k + 1`,
as an instance at `i + k` (the sets and the last `Ω`) and wrapped at the other levels. A statement for all `k` cannot
be written with these hypotheses, since a universe level is not a term. -/

section Two

variable [Truth] [HasUC.{i + 2}] (uc1 : LowUC.{i + 1}) (uc3 : LowUC.{i + 3})

include uc1

/-- **From Collection at the levels `i` and `i + 1`: two closed stages** of `L omegaLimit`, the order above
`Ω_{i+1}`, for every modality. -/
theorem chain_two (h0 : TypeCollection.{i}) (h1 : TypeCollection.{i + 1}) :
    ClosedChain (omegaLimit.{i + 1} uc3) (omegaIn.{i + 1} uc3).t 2 :=
  chain_omega uc3 (closedStages_succ h1 uc1 (closedStages_one h0))

/-- The same from Collection for trees. -/
theorem chain_two_tree (h0 : TreeCollection.{i}) (h1 : TreeCollection.{i + 1}) :
    ClosedChain (omegaLimit.{i + 1} uc3) (omegaIn.{i + 1} uc3).t 2 :=
  chain_two uc1 uc3 (typeCollection_of_treeCollection h0) (typeCollection_of_treeCollection h1)

end Two

section Three

variable [Truth] [HasUC.{i + 3}] (uc1 : LowUC.{i + 1}) (uc2 : LowUC.{i + 2}) (uc4 : LowUC.{i + 4})

include uc1 uc2

/-- **From Collection at the levels `i`, `i + 1` and `i + 2`: three closed stages**, for every modality. -/
theorem chain_three (h0 : TypeCollection.{i}) (h1 : TypeCollection.{i + 1}) (h2 : TypeCollection.{i + 2}) :
    ClosedChain (omegaLimit.{i + 2} uc4) (omegaIn.{i + 2} uc4).t 3 :=
  chain_omega uc4 (closedStages_succ h2 uc2 (closedStages_succ h1 uc1 (closedStages_one h0)))

/-- The same from Collection for trees. -/
theorem chain_three_tree (h0 : TreeCollection.{i}) (h1 : TreeCollection.{i + 1}) (h2 : TreeCollection.{i + 2}) :
    ClosedChain (omegaLimit.{i + 2} uc4) (omegaIn.{i + 2} uc4).t 3 :=
  chain_three uc1 uc2 uc4 (typeCollection_of_treeCollection h0) (typeCollection_of_treeCollection h1) (typeCollection_of_treeCollection h2)

end Three

end Constructible.Modal
