/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LogicalPart

/-!
# The sheaf model satisfies double-negation elimination

`sheafBooleanCore`: for a topology that is pointed for `A` and in which every sieve that is inhabited up to `(· ⇒ A) ⇒ A` is dense,
the propositions of the sheaf model satisfy `((P → A) → A) → P`. `Topology.friedman A` is such a topology.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf TypeTheory

/-! ## Booleanness relative to `A` -/

/-- **A topology is `A`-closed** when a sieve that is inhabited up to the A-translation below
every stage is dense. -/
def _root_.Sheaf.Topology.DenseOfInhabited (K : BasePreorder.{u}) [Topology K] (A : Prop) : Prop :=
  ∀ {p : K.P} (S : Sieve K p),
    (∀ (q : K.P) (h : K.le q p), ((∃ (s : K.P) (hs : K.le s q), S.1 s (K.trans hs h)) → A) → A) →
      S.Dense

/-- The A-translation topology is `A`-closed. -/
theorem _root_.Sheaf.Topology.friedman_denseOfInhabited {K : BasePreorder.{u}} (A : Prop) : @Topology.DenseOfInhabited K (Topology.friedman A) A :=
  fun _ H r k n => H r k fun ⟨s, hs, m⟩ => n s hs m

section Bool

variable (K : BasePreorder.{0}) [Topology K] {A : Prop}

/-- **The falsity of the sheaf model gives `A`**, for an `A`-pointed topology. -/
theorem sheafBot_empty (hA : Topology.Pointed K A) (p : K.P) :
    ((sheafKripkeCore K).S p).El (sheafBot K p) → A :=
  fun x => hA p _ ((x.2 p (K.refl p)).1 x.1.down.2) fun _ _ f => f.elim

/-- **The core of the sheaf model is Boolean relative to `A`**, for an `A`-pointed and
`A`-closed topology. -/
noncomputable def sheafBooleanCore (hA : Topology.Pointed K A) (hAC : Topology.DenseOfInhabited K A) :
    BooleanCore A (sheafKripkeCore K) where
  bot := sheafBot K
  bot_empty := sheafBot_empty K hA
  closed {p} X H := (sheafLevels K).prf_local (sheafProp K) X ((sheafProp K).toΩ.map p X).1
    (hAC _ fun q h n => H q h fun ⟨s, hs, ne⟩ => n ⟨s, hs, ne.elim fun x =>
      ((sheafLevels K).holds_res (sheafProp K) (K.trans hs h) X).2
        ((sheafLevels K).holds_of (sheafProp K) x)⟩)
    (fun _ h m => (sheafProp K).inhab _ (((sheafLevels K).holds_res (sheafProp K) h X).1 m))

end Bool

end SheafModel
