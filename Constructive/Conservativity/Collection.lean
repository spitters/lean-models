/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Universes.Model
import Constructive.Universes.Validity

/-!
# `Π⁰₂` conservativity with `k` universes, from Collection

* `stages_two`, `stages_three`, `stages_four`: Collection for sets at `k` consecutive universes gives `k` closed stages
  below every embedded `Ω_i`, for every modality.
* `pi02Conservative_of_stages`: **`k` closed stages at every modality `J P := (P → A) → A` give conservativity for
  the axioms that hold at `k`**; unique choice is the completion.
* `IsAxiom k`: the types of `propext` and of `choice` at the levels below `k`.
* `pi02_of_collection_four`: **from Collection for sets at four universes, every `Π⁰₂` statement that the type theory
  with four universes derives from `propext` and `choice` is true.** Neither excluded middle nor unique choice is a
  premise. For two and three universes the statement needs no Collection (`Constructive.Conservativity.Usable`).

The type of `choice` at `Sort u` is a product over `Sort u`, whose level is `u + 1`. A derivation with
`Der.Bounded (k + 2)` has only levels below `k` at its products, so it can use `choice` at `Sort u` only if `u + 1 < k`
(`choice_top_not_derivable`, `Constructive.Conservativity.Levels`): for `k = 3` at `Prop` and `Type`, for `k = 4` also
at `Type 1`.

A statement for all `k` with these hypotheses cannot be written, since a universe level is not a term. The step
from `k` to `k + 1` is `closedStages_succ_set`.
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory Constructive.Universes

universe i

section Stages

variable [T : Truth]

/-- Two closed stages from Collection for sets at two universes. -/
theorem stages_two (h0 : SetCollection.{i}) (h1 : SetCollection.{i + 1}) :
    @ClosedStages.{i + 1, i + 2} T completionUC 2 :=
  @closedStages_succ_set.{i, i + 2} T completionUC h1 ⟨completionUC⟩ 1
    (@closedStages_one_set.{i, i + 2} T completionUC h0)

/-- Three closed stages from Collection for sets at three universes. -/
theorem stages_three (h0 : SetCollection.{i}) (h1 : SetCollection.{i + 1}) (h2 : SetCollection.{i + 2}) :
    @ClosedStages.{i + 2, i + 3} T completionUC 3 :=
  @closedStages_succ_set.{i + 1, i + 3} T completionUC h2 ⟨completionUC⟩ 2
    (@closedStages_succ_set.{i, i + 3} T completionUC h1 ⟨completionUC⟩ 1
      (@closedStages_one_set.{i, i + 3} T completionUC h0))

/-- Four closed stages from Collection for sets at four universes. -/
theorem stages_four (h0 : SetCollection.{i}) (h1 : SetCollection.{i + 1}) (h2 : SetCollection.{i + 2})
    (h3 : SetCollection.{i + 3}) : @ClosedStages.{i + 3, i + 4} T completionUC 4 :=
  @closedStages_succ_set.{i + 2, i + 4} T completionUC h3 ⟨completionUC⟩ 3
    (@closedStages_succ_set.{i + 1, i + 4} T completionUC h2 ⟨completionUC⟩ 2
      (@closedStages_succ_set.{i, i + 4} T completionUC h1 ⟨completionUC⟩ 1
        (@closedStages_one_set.{i, i + 4} T completionUC h0)))

end Stages

/-- **`k` closed stages at every modality `J P := (P → A) → A`**, for the orders of `Type (i + 1)`, with the completion as
unique choice. -/
def StagesAtFriedman (k : Nat) : Prop :=
  ∀ A : Prop, @ClosedStages.{i, i + 1} (Truth.friedman A) (@completionUC.{i + 1} (Truth.friedman A)) k

/-- **A frame with `k` universes at the modality `J P := (P → A) → A`**, from `k` closed stages. -/
theorem frame_of_stagesAtFriedman {k : Nat} (hk : 0 < k) (H : StagesAtFriedman.{i} k) (A : Prop) :
    ∃ (S : Type (i + 1)) (B : Type (i + 1)) (M : @UniverseFrame (Truth.friedman A) S B),
      @UniverseFrame.Lv (Truth.friedman A) S B M k ∧
        @GFrame.ExtTwo (Truth.friedman A) S B (@UniverseFrame.toGFrame (Truth.friedman A) S B M) :=
  let ⟨M, hM, hE⟩ := @frame_of_stages.{i} (Truth.friedman A) (@completionUC.{i + 1} (Truth.friedman A))
    (@LowUC.mk.{i + 2} (Truth.friedman A) (@completionUC.{i + 2} (Truth.friedman A))) k hk (H A)
  ⟨_, _, M, hM, hE⟩

/-- **The end theorem for the type theory with `k` universes and the axioms that hold at `k`**, from `k` closed stages. -/
theorem pi02Conservative_of_stages {k : Nat} (hk : 0 < k) (H : StagesAtFriedman.{i} k) :
    Pi02Conservative k (HoldsAt.{i + 1, i + 1} k) :=
  pi02Conservative_of_frame (frame_of_stagesAtFriedman hk H)

/-- **The axioms**: the type of `propext`, and the type of `choice` at a level `u` below `k`. A derivation with
`Der.Bounded (k + 2)` can use `choice` at `u` only if `u + 1 < k`. -/
def IsAxiom (k : Nat) (τ : Tm 0) : Prop := τ = propextTy ∨ ∃ u, u < k ∧ τ = choiceTy u

theorem IsAxiom.holdsAt {k : Nat} {τ : Tm 0} (h : IsAxiom k τ) : HoldsAt.{i + 1, i + 1} k τ := by
  rcases h with rfl | ⟨u, hu, rfl⟩
  · exact holdsAt_propext k
  · exact holdsAt_choice hu

/-- `Π⁰₂` conservativity for `propext` and `choice` at every level below `k`, from `k` closed stages. -/
theorem pi02_of_stages {k : Nat} (hk : 0 < k) (H : StagesAtFriedman.{i} k) : Pi02Conservative k (IsAxiom k) :=
  fun hΓ => pi02Conservative_of_stages hk H (hΓ.mono fun _ h => h.holdsAt)

/-- **Four universes, from Collection for sets at four universes.** The derivations can use `choice` at `Prop`, `Type`
and `Type 1`. For two and three universes no Collection is needed: `two_without_collection`,
`three_without_collection` (`Constructive.Conservativity.Usable`). -/
theorem pi02_of_collection_four (h0 : SetCollection.{i}) (h1 : SetCollection.{i + 1})
    (h2 : SetCollection.{i + 2}) (h3 : SetCollection.{i + 3}) : Pi02Conservative 4 (IsAxiom 4) :=
  pi02_of_stages (Nat.succ_pos 3) fun A => @stages_four.{i} (Truth.friedman A) h0 h1 h2 h3

end Constructive
