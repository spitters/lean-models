/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Universes.ClosedStage

/-!
# The position of `Ω_i` is regular if `Ω_i` is

* `SegmentIn A Θ`: the well-order `A` as the initial segment of `Θ` below a position `t`.
* `omegaOrder`: `Ω_i` as a well-order of `Type (i + 1)`; `OmegaIn Θ := SegmentIn omegaOrder Θ`, for `Θ` in any universe.
* `OmegaIn.down`: **an order that contains `Ω_u` contains every well-order `A` of `Type u`** as the initial segment
  below the position of `[A]`. With `A := Ω_i` and `u = i + 1` this is the step from one universe to the next.
* `OmegaIn.regAt`: **if `Ω_i` is regular, its position in `Θ` is a regular position for the universe `i`**.
* `closedStage_of_regular`, `closedStage_of_typeCollection`, `closedStage_of_treeCollection`: the closed stage, for
  `Θ` of `Type (i + 1)`; the case of any universe is in `Constructive.Universes.Chain`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe i u v

/-- `A` as the initial segment of `Θ` below `t`. -/
structure SegmentIn [Truth] (A : WellOrderType.{u}) (Θ : WellOrderType.{v}) where
  /-- The embedding. -/
  e : A.carrier → Θ.carrier
  /-- The strict upper bound of the range. -/
  t : Θ.carrier
  /-- The embedding preserves and reflects the order. -/
  lt_iff : ∀ x y, Θ.wo.lt (e x) (e y) ↔ A.wo.lt x y
  /-- The range is the initial segment below `t`. -/
  range : ∀ θ, Θ.wo.lt θ t ↔ J (∃ x, e x = θ)

namespace SegmentIn

variable [Truth] {A : WellOrderType.{u}} {Θ : WellOrderType.{v}} (E : SegmentIn A Θ)

theorem e_lt_t (x : A.carrier) : Θ.wo.lt (E.e x) E.t := (E.range _).2 (ret ⟨x, rfl⟩)

theorem e_inj {x y : A.carrier} (h : E.e x = E.e y) : x = y := by
  jcases A.wo.tri x y with h1 | h1 | h1
  · have h2 := (E.lt_iff _ _).2 h1
    rw [h] at h2
    exact absurd' (Θ.wo.irrefl _ h2)
  · exact h1
  · have h2 := (E.lt_iff _ _).2 h1
    rw [h] at h2
    exact absurd' (Θ.wo.irrefl _ h2)

end SegmentIn

variable [Truth] [HasUC.{i + 1}]

/-- `Ω_i` as a well-order of `Type (i + 1)`. -/
@[reducible] def omegaOrder : WellOrderType.{i + 1} := ⟨Omega.{i}, inferInstance, Omega.wo⟩

/-- `Ω_i` as the initial segment of `Θ` below `t`. -/
abbrev OmegaIn (Θ : WellOrderType.{v}) := SegmentIn omegaOrder.{i} Θ

/-- The successors of a well-order, as data. -/
def succIter (A : WellOrderType.{i}) : Nat → WellOrderType.{i}
  | 0 => A
  | n + 1 => Omega.ssup fun _ : PUnit.{i + 1} => succIter A n

theorem succIter_lt (A : WellOrderType.{i}) (n : Nat) :
    Omega.lt (Omega.mk (succIter A n)) (Omega.mk (succIter A (n + 1))) :=
  (Omega.lt_ssup _ _).2 (ret ⟨⟨⟩, ret (Or.inr rfl)⟩)

/-- The limit of the successors of a well-order, as a datum. -/
def limitOrder (A : WellOrderType.{i}) : WellOrderType.{i} := Omega.ssup fun n : ULift.{i} Nat => succIter A n.down

theorem succIter_lt_limitOrder (A : WellOrderType.{i}) (n : Nat) : Omega.lt (Omega.mk (succIter A n)) (Omega.mk (limitOrder A)) :=
  (Omega.lt_ssup _ _).2 (ret ⟨⟨n⟩, ret (Or.inr rfl)⟩)

namespace OmegaIn

variable {Θ : WellOrderType.{v}} (E : OmegaIn.{i, v} Θ)

theorem lt_iff' (x y : Omega.{i}) : Θ.wo.lt (E.e x) (E.e y) ↔ Omega.lt x y := E.lt_iff x y

theorem range' (θ : Θ.carrier) : Θ.wo.lt θ E.t ↔ J (∃ x : Omega.{i}, E.e x = θ) := E.range θ

theorem e_lt_t' (x : Omega.{i}) : Θ.wo.lt (E.e x) E.t := E.e_lt_t x

/-- The positions below the position of `[A]` are the positions of the initial segments of `A`. -/
theorem below_mk (A : WellOrderType.{i}) {w : Θ.carrier} (hw : Θ.wo.lt w (E.e (Omega.mk A))) :
    J (∃ a, E.e (Omega.mk (A.seg a)) = w) := by
  jobtain ⟨x, rfl⟩ := (E.range' w).1 (Θ.wo.trans hw (E.e_lt_t' _))
  jobtain ⟨a, rfl⟩ := (Omega.lt_mk_iff _ _).1 ((E.lt_iff' _ _).1 hw)
  exact ret ⟨a, rfl⟩

/-- **An order that contains `Ω_i` contains every well-order of `Type i`.** -/
def down (A : WellOrderType.{i}) : SegmentIn A Θ where
  e a := E.e (Omega.mk (A.seg a))
  t := E.e (Omega.mk A)
  lt_iff a b := by
    refine (E.lt_iff' _ _).trans ⟨fun h => ?_, fun h => Omega.seg_mono A h⟩
    jcases A.wo.tri a b with h1 | h1 | h1
    · exact h1
    · subst h1
      exact absurd' (Omega.irrefl _ h)
    · exact absurd' (Omega.irrefl _ (Omega.lt_trans h (Omega.seg_mono A h1)))
  range θ := by
    refine ⟨fun h => E.below_mk A h, fun h => ?_⟩
    jobtain ⟨a, rfl⟩ := h
    exact (E.lt_iff' _ _).2 (Omega.seg_lt A a)

theorem down_t_lt (A : WellOrderType.{i}) : Θ.wo.lt (E.down A).t E.t := E.e_lt_t' _

theorem lim_t : Θ.wo.IsLimit E.t := by
  intro v hv
  jobtain ⟨x, rfl⟩ := (E.range' v).1 hv
  jobtain ⟨y, hy⟩ := Omega.exists_gt x
  exact ret ⟨E.e y, (E.lt_iff' _ _).2 hy, E.e_lt_t' y⟩

theorem lims_t {α : Θ.carrier} (hα : Θ.wo.lt α E.t) :
    J (∃ l, Θ.wo.lt α l ∧ Θ.wo.lt l E.t ∧ Θ.wo.IsLimit l) := by
  jobtain ⟨x, rfl⟩ := (E.range' α).1 hα
  jobtain ⟨A, rfl⟩ := Omega.mk_surj x
  refine ret ⟨E.e (Omega.mk (limitOrder A)), (E.lt_iff' _ _).2 (succIter_lt_limitOrder A 0), E.e_lt_t' _, fun v hv => ?_⟩
  jobtain ⟨z, rfl⟩ := (E.range' v).1 (Θ.wo.trans hv (E.e_lt_t' _))
  jobtain ⟨⟨n⟩, hz⟩ := (Omega.lt_ssup _ _).1 ((E.lt_iff' _ _).1 hv)
  exact ret ⟨E.e (Omega.mk (succIter A (n + 1))),
    (E.lt_iff' _ _).2 (Omega.lt_of_le_of_lt hz (succIter_lt A n)), (E.lt_iff' _ _).2 (succIter_lt_limitOrder A (n + 1))⟩

/-- **If `Ω_i` is regular, its position in `Θ` is a regular position for the universe `i`.** -/
theorem regAt (hR : Omega.Regular.{i}) : RegularPosition.{i, v} Θ E.t where
  pos := ret ⟨E.e (Omega.mk (Tree.leaf.{i}).wot), E.e_lt_t' _⟩
  lim := E.lim_t
  lims _ hα := E.lims_t hα
  small α hα := by
    jobtain ⟨x, rfl⟩ := (E.range' α).1 hα
    jobtain ⟨A, rfl⟩ := Omega.mk_surj x
    refine ret ⟨A.carrier, fun a => E.e (Omega.mk (A.seg a)), fun w => ⟨fun hw => E.below_mk A hw, fun h => ?_⟩⟩
    jobtain ⟨a, rfl⟩ := h
    exact (E.lt_iff' _ _).2 (Omega.seg_lt A a)
  reg X f hf := by
    have hu : ∀ x (y y' : Omega.{i}), E.e y = f x → E.e y' = f x → y = y' :=
      fun x y y' h h' => E.e_inj (h.trans h'.symm)
    jobtain ⟨β, hβ⟩ := hR X fun x => Complete.the (fun y : Omega.{i} => E.e y = f x) (fun _ => inferInstance)
      ((E.range' _).1 (hf x)) (hu x)
    refine ret ⟨E.e β, E.e_lt_t' β, fun x => ?_⟩
    have h := Complete.the_spec (fun y : Omega.{i} => E.e y = f x) (fun _ => inferInstance)
      ((E.range' _).1 (hf x)) (hu x)
    have h2 := (E.lt_iff' _ _).2 (hβ x)
    rwa [h] at h2

end OmegaIn

/-- **Regularity of `Ω_i` gives a closed stage at `Ω_i`**, in every `L Θ` that contains `Ω_i`, for every modality. -/
theorem closedStage_of_regular (hR : Omega.Regular.{i}) {Θ : WellOrderType.{i + 1}} (hub : ∀ c, J (∃ d, Θ.wo.lt c d))
    (E : OmegaIn.{i, i + 1} Θ) : ClosedStage Θ.wo E.t := (E.regAt hR).closedStage hub

/-- **Collection for types gives a closed stage at `Ω_i`**, for every modality. -/
theorem closedStage_of_typeCollection (h : TypeCollection.{i}) {Θ : WellOrderType.{i + 1}} (hub : ∀ c, J (∃ d, Θ.wo.lt c d))
    (E : OmegaIn.{i, i + 1} Θ) : ClosedStage Θ.wo E.t := closedStage_of_regular (regular_of_typeCollection h) hub E

/-- **Collection for trees gives a closed stage at `Ω_i`**, for every modality. -/
theorem closedStage_of_treeCollection (h : TreeCollection.{i}) {Θ : WellOrderType.{i + 1}} (hub : ∀ c, J (∃ d, Θ.wo.lt c d))
    (E : OmegaIn.{i, i + 1} Θ) : ClosedStage Θ.wo E.t := closedStage_of_regular (regular_of_treeCollection h) hub E

end Constructible.Modal
