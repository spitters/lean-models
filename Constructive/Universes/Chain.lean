/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Universes.Omega

/-!
# `N` closed stages from Collection at `N` universes

* `ClosedChain Θ t N`: `N` closed stages of the hierarchy along `Θ` up to `t`, increasing.
* `ClosedStages.{i, v} N`: below every embedded `Ω_i` there are `N` closed stages, for the orders of `Type v`.
* `closedStages_one`: **Collection at the universe `i` gives one closed stage**; `closedStages_succ`: **Collection at the
  universe `i + 1` gives one more**: an order that contains `Ω_{i+1}` contains `Ω_i`, and the position of `Ω_{i+1}`
  is regular. The forms `_reg` start from regularity, `_set` from Collection for sets, `_tree` from Collection for trees.

Unique choice is an instance at the level `v` of the sets. At the levels of the `Ω`s it is a wrapped hypothesis
(`LowUC`), since instance resolution does not tell two instances of `HasUC` at different levels apart.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe i v

variable [Truth] [HasUC.{v}]

/-- `N` closed stages up to `t`. -/
def ClosedChain (Θ : WellOrderType.{v}) (t : Θ.carrier) (N : Nat) : Prop :=
  ∃ c : Nat → Θ.carrier, (∀ n, n < N → ClosedStage Θ.wo (c n) ∧ Θ.wo.le (c n) t) ∧
    ∀ n, n + 1 < N → Θ.wo.lt (c n) (c (n + 1))

/-- A chain with one more member on top. -/
theorem closedChain_snoc {Θ : WellOrderType.{v}} {t : Θ.carrier} {N : Nat} (h : ClosedChain Θ t N) {r : Θ.carrier}
    (hr : Θ.wo.lt t r) (hc : ClosedStage Θ.wo r) : ClosedChain Θ r (N + 1) := by
  obtain ⟨c, h1, h2⟩ := h
  have e1 : ∀ n, n < N → (if n < N then c n else r) = c n := fun n hn => ite_eq_left hn
  have e2 : (if N < N then c N else r) = r := ite_eq_right (Nat.lt_irrefl N)
  refine ⟨fun n => if n < N then c n else r, fun n hn => ?_, fun n hn => ?_⟩
  · show ClosedStage Θ.wo (if n < N then c n else r) ∧ Θ.wo.le (if n < N then c n else r) r
    rcases Nat.lt_or_ge n N with h | h
    · rw [e1 n h]
      exact ⟨(h1 n h).1, Θ.wo.le_of_lt (Θ.wo.lt_of_le_of_lt (h1 n h).2 hr)⟩
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hn) h
      rw [e2]
      exact ⟨hc, Θ.wo.le_refl _⟩
  · show Θ.wo.lt (if n < N then c n else r) (if n + 1 < N then c (n + 1) else r)
    have hnN : n < N := Nat.lt_of_succ_lt_succ hn
    rw [e1 n hnN]
    rcases Nat.lt_or_ge (n + 1) N with h | h
    · rw [e1 _ h]
      exact h2 n h
    · have h : n + 1 = N := Nat.le_antisymm hnN h
      rw [h, e2]
      exact Θ.wo.lt_of_le_of_lt (h1 n hnN).2 hr

/-- **Regularity of `Ω_i` gives a closed stage at `Ω_i`, in an order of any universe.** -/
theorem closedStage_of_regular' (lu : LowUC.{i + 1}) (hR : @Omega.Regular.{i} _ lu.uc) {Θ : WellOrderType.{v}}
    (hub : ∀ c, J (∃ d, Θ.wo.lt c d)) (E : @OmegaIn.{i, v} _ lu.uc Θ) : ClosedStage Θ.wo E.t :=
  (@OmegaIn.regAt.{i, v} _ lu.uc _ E hR).closedStage hub

/-- **Collection for types gives a closed stage at `Ω_i`, in an order of any universe.** -/
theorem closedStage_of_typeCollection' (lu : LowUC.{i + 1}) (h : TypeCollection.{i}) {Θ : WellOrderType.{v}}
    (hub : ∀ c, J (∃ d, Θ.wo.lt c d)) (E : @OmegaIn.{i, v} _ lu.uc Θ) : ClosedStage Θ.wo E.t :=
  closedStage_of_regular' lu (@regular_of_typeCollection.{i} _ lu.uc h) hub E

/-- **`N` closed stages below every embedded `Ω_i`**, for the well-orders without a last element in `Type v` and
for every unique choice at the level of `Ω_i`. -/
def ClosedStages (N : Nat) : Prop :=
  ∀ (lu : LowUC.{i + 1}) {Θ : WellOrderType.{v}} (_ : ∀ c, J (∃ d, Θ.wo.lt c d)) (E : @OmegaIn.{i, v} _ lu.uc Θ),
    ClosedChain Θ E.t N

/-- **Collection at one universe gives one closed stage.** -/
theorem closedStages_one (h : TypeCollection.{i}) : ClosedStages.{i, v} 1 := fun lu Θ hub E =>
  ⟨fun _ => E.t, fun _ _ => ⟨closedStage_of_typeCollection' lu h hub E, Θ.wo.le_refl _⟩,
    fun n hn => absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero n)⟩

/-- **Collection at one more universe gives one more closed stage.** -/
theorem closedStages_succ (h : TypeCollection.{i + 1}) (lu : LowUC.{i + 1}) {N : Nat} (hs : ClosedStages.{i, v} N) :
    ClosedStages.{i + 1, v} (N + 1) := fun lu2 _ hub E =>
  closedChain_snoc (hs lu hub (@OmegaIn.down.{i + 1, v} _ lu2.uc _ E (@omegaOrder.{i} _ lu.uc)))
    (@OmegaIn.down_t_lt.{i + 1, v} _ lu2.uc _ E _) (closedStage_of_typeCollection' lu2 h hub E)

/-- The same from Collection for trees. -/
theorem closedStages_one_tree (h : TreeCollection.{i}) : ClosedStages.{i, v} 1 := closedStages_one (typeCollection_of_treeCollection h)

/-- The same from Collection for trees. -/
theorem closedStages_succ_tree (h : TreeCollection.{i + 1}) (lu : LowUC.{i + 1}) {N : Nat} (hs : ClosedStages.{i, v} N) :
    ClosedStages.{i + 1, v} (N + 1) := closedStages_succ (typeCollection_of_treeCollection h) lu hs

/-- **Regularity of `Ω_i` gives one closed stage.** `Regular` is the weakest of the hypotheses: it is equivalent
to Collection for invariant relations under the modality (`invariantCollection_iff_regular`). -/
theorem closedStages_one_reg (h : ∀ lu : LowUC.{i + 1}, @Omega.Regular.{i} _ lu.uc) : ClosedStages.{i, v} 1 :=
  fun lu Θ hub E =>
    ⟨fun _ => E.t, fun _ _ => ⟨closedStage_of_regular' lu (h lu) hub E, Θ.wo.le_refl _⟩,
      fun n hn => absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero n)⟩

/-- **Regularity of `Ω_{i+1}` gives one more closed stage.** -/
theorem closedStages_succ_reg (h : ∀ lu : LowUC.{i + 2}, @Omega.Regular.{i + 1} _ lu.uc) (lu : LowUC.{i + 1})
    {N : Nat} (hs : ClosedStages.{i, v} N) : ClosedStages.{i + 1, v} (N + 1) := fun lu2 _ hub E =>
  closedChain_snoc (hs lu hub (@OmegaIn.down.{i + 1, v} _ lu2.uc _ E (@omegaOrder.{i} _ lu.uc)))
    (@OmegaIn.down_t_lt.{i + 1, v} _ lu2.uc _ E _) (closedStage_of_regular' lu2 (h lu2) hub E)

/-- **Collection for sets** (trees up to bisimulation; the form of the literature) **gives one closed stage.** -/
theorem closedStages_one_set (h : SetCollection.{i}) : ClosedStages.{i, v} 1 :=
  closedStages_one_reg fun lu => @regular_of_setCollection.{i} _ lu.uc h

/-- **Collection for sets at one more universe gives one more closed stage.** -/
theorem closedStages_succ_set (h : SetCollection.{i + 1}) (lu : LowUC.{i + 1}) {N : Nat} (hs : ClosedStages.{i, v} N) :
    ClosedStages.{i + 1, v} (N + 1) :=
  closedStages_succ_reg (fun lu2 => @regular_of_setCollection.{i + 1} _ lu2.uc h) lu hs

end Constructible.Modal
