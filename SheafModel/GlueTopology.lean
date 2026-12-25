/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueCore
import SheafModel.FriedmanTopology

/-!
# The double-negation topology and Friedman's topology in the sheaf model

Facts about truth on a cover (`Sheaf.Glue.Loc`) for the two named topologies, and their consequences for the
propositions of the sheaf model (the closed sieves `GProp`).

* `bot_nn_false`: for the double-negation topology the empty sieve covers no stage.
* `bot_friedman_iff`: for Friedman's topology of a proposition `A` the empty sieve covers a stage exactly when `A`
  holds.
* `loc_em_nn`, `loc_em_friedman`: for a monotone family `P`, the family `P ∨ ¬P` holds on a cover, where `¬P` is the
  Kripke implication into the false proposition of the model (`False`, respectively `A`).
* `gprop_em_nn`, `gprop_em_friedman`: **excluded middle** for the propositions of the model, in the form of the
  elimination rule of the disjunction `P ∨ ¬P`: a proposition `Q` that follows from `P` and from `¬P` at every later
  stage holds. The model has no code for the disjunction of two propositions; this is the truth condition of its
  impredicative encoding `∀ Q, (P → Q) → (¬P → Q) → Q`.
* `gprop_stable_nn`: under double negation a proposition of the model that is not refuted at any later stage holds.

The disjunction `P q ∨ ¬ P q` at the stage itself is a stronger statement, and is not claimed: over the preorder with
one stage it is weak excluded middle.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}}

/-- For the double-negation topology the empty sieve covers no stage. -/
theorem bot_nn_false (p : K.P) : ¬ @Bot K Topology.nn p :=
  fun H => H p (K.refl p) fun t _ m => m t (K.refl t)

/-- For Friedman's topology of `A` the empty sieve covers a stage exactly when `A` holds. -/
theorem bot_friedman_iff (A : Prop) (p : K.P) : @Bot K (Topology.friedman A) p ↔ A :=
  ⟨fun H => H p (K.refl p) fun s _ m => (m s (K.refl s)).elim, fun a _ _ _ => a⟩

/-- Double negation: `P ∨ ¬P` holds on a cover, for a monotone `P`. -/
theorem loc_em_nn {q : K.P} (P : ∀ s, K.le s q → Prop)
    (mono : ∀ s (k : K.le s q), P s k → ∀ t (kt : K.le t s), P t (K.trans kt k)) :
    @Loc K Topology.nn q (fun s k => P s k ∨ ∀ t (kt : K.le t s), ¬ P t (K.trans kt k)) := by
  intro s h' n
  have negP : ∀ u (ku : K.le u s), ¬ P u (K.trans ku (K.trans h' (K.refl q))) :=
    fun u ku pu => n u ku fun w kw => Or.inl (mono u _ pu w kw)
  exact n s (K.refl s) fun u ku => Or.inr fun t kt pt => negP t (K.trans kt ku) pt

/-- Friedman's topology: `P ∨ (P ⇒ A)` holds on a cover, for a monotone `P`. -/
theorem loc_em_friedman (A : Prop) {q : K.P} (P : ∀ s, K.le s q → Prop)
    (mono : ∀ s (k : K.le s q), P s k → ∀ t (kt : K.le t s), P t (K.trans kt k)) :
    @Loc K (Topology.friedman A) q (fun s k => P s k ∨ ∀ t (kt : K.le t s), P t (K.trans kt k) → A) := by
  intro s h' n
  have negP : ∀ u (ku : K.le u s), P u (K.trans ku (K.trans h' (K.refl q))) → A :=
    fun u ku pu => n u ku fun w kw => Or.inl (mono u _ pu w kw)
  exact n s (K.refl s) fun u ku => Or.inr fun t kt pt => negP t (K.trans kt ku) pt

/-- A proposition `Q` of the model holds when it follows, at every later stage, from each of two families one of
which holds on a cover. -/
theorem GProp.of_loc_or [Topology K] {p : K.P} (Q : GProp.{v, u} p) (P N : ∀ s, K.le s p → Prop)
    (L : Loc p (fun s k => P s k ∨ N s k)) (hP : ∀ q (h : K.le q p), P q h → Q.P q h)
    (hN : ∀ q (h : K.le q p), N q h → Q.P q h) : Q.P p (K.refl p) :=
  Q.closed p (K.refl p) (Loc.mono (fun s k H => H.elim (hP s k) (hN s k)) L)

/-- **Excluded middle in the sheaf model for the double-negation topology**: a proposition `Q` of the model that
follows from `P` and from the negation of `P`, at every later stage, holds. -/
theorem gprop_em_nn {p : K.P} (P Q : @GProp.{v, u} K Topology.nn p)
    (hP : ∀ q (h : K.le q p), @GProp.P K Topology.nn p P q h → @GProp.P K Topology.nn p Q q h)
    (hN : ∀ q (h : K.le q p), (∀ s (k : K.le s q), ¬ @GProp.P K Topology.nn p P s (K.trans k h)) →
      @GProp.P K Topology.nn p Q q h) : @GProp.P K Topology.nn p Q p (K.refl p) :=
  @GProp.of_loc_or K Topology.nn p Q (@GProp.P K Topology.nn p P)
    (fun q h => ∀ s (k : K.le s q), ¬ @GProp.P K Topology.nn p P s (K.trans k h))
    (loc_em_nn _ (fun s k H t kt => @GProp.mono K Topology.nn p P s k H t kt)) hP hN

/-- **Excluded middle in the sheaf model for Friedman's topology**, with the negation `P ⇒ A`. -/
theorem gprop_em_friedman (A : Prop) {p : K.P} (P Q : @GProp.{v, u} K (Topology.friedman A) p)
    (hP : ∀ q (h : K.le q p), @GProp.P K (Topology.friedman A) p P q h → @GProp.P K (Topology.friedman A) p Q q h)
    (hN : ∀ q (h : K.le q p), (∀ s (k : K.le s q), @GProp.P K (Topology.friedman A) p P s (K.trans k h) → A) →
      @GProp.P K (Topology.friedman A) p Q q h) : @GProp.P K (Topology.friedman A) p Q p (K.refl p) :=
  @GProp.of_loc_or K (Topology.friedman A) p Q (@GProp.P K (Topology.friedman A) p P)
    (fun q h => ∀ s (k : K.le s q), @GProp.P K (Topology.friedman A) p P s (K.trans k h) → A)
    (loc_em_friedman A _ (fun s k H t kt => @GProp.mono K (Topology.friedman A) p P s k H t kt)) hP hN

/-- Under double negation a proposition of the model that is refuted at no later stage holds. -/
theorem gprop_stable_nn {p : K.P} (P : @GProp.{v, u} K Topology.nn p)
    (H : ∀ q (h : K.le q p), ¬ ∀ s (k : K.le s q), ¬ @GProp.P K Topology.nn p P s (K.trans k h)) :
    @GProp.P K Topology.nn p P p (K.refl p) :=
  gprop_em_nn P P (fun _ _ x => x) (fun q h n => (H q h n).elim)

end SheafModel
