/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Collection.Forms
import Constructible.Modal.OrderSupremum

/-!
# Collection and regularity of `Ω_i`, for every modality

`Omega.Regular` says that every map from a type of `Type i` to the order types `Ω_i` is bounded.

* `Tree.wot`, `Tree.ord`: the well-order and the order type of a tree, by Lean's recursion;
  `Tree.ord_bisim`: bisimilar trees have the same order type.
* `regular_of_setCollection`: **Collection for sets gives regularity of `Ω_i`**, for every modality.
  `regular_of_treeCollection`, `regular_of_typeCollection`: the same from Collection for trees and for types.
* `invariantCollection_iff_regular`: **for the relations between a type of `Type i` and well-orders that are invariant
  under isomorphism, Collection under the modality is the same as regularity.** From regularity: the least
  order type of a witness is a map into `Ω_i`; it is bounded; a bounded map lifts to well-orders.
  Excluded middle under the modality and unique choice give the least order type; they do not give the bound.

The implications, with `J` any modality:

    choice ⟹ TreeCollection ⟹ TypeCollection ⟹ WellOrderCollection (all J) ⟹ InvariantCollection (J) ⟺ Regular (J)
              TreeCollection ⟹ SetCollection ⟺ RankBound,     SetCollection ⟹ Regular (all J)

Not proved: that regularity gives `SetCollection`, and that `TypeCollection` gives `TreeCollection`.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

universe i v

namespace Omega

variable [Truth] [HasUC.{i + 1}]

/-- **A map whose values are taken from a family of well-orders is bounded.** The domain is in any universe, and
which member of the family is taken is a proposition under the modality. -/
theorem bounded_of_candidates {K : Type i} (g : K → WellOrderType.{i}) {A : Type v} (f : A → Omega.{i})
    (h : ∀ a, J (∃ k, le (f a) (mk (g k)))) (a : A) : lt (f a) (mk (ssup g)) :=
  (lt_ssup g (f a)).2 (h a)

end Omega

namespace Tree

variable [Truth] [HasUC.{i + 1}]

/-- The well-order of a tree: a node is the strict supremum of its children. -/
def wot : Tree.{i} → WellOrderType.{i}
  | sup _ f => Omega.ssup fun x => (f x).wot

/-- The order type of a tree. -/
def ord (t : Tree.{i}) : Omega.{i} := Omega.mk t.wot

/-- A node is the strict supremum of its children. -/
theorem lt_ord_sup (X : Type i) (f : X → Tree.{i}) (z : Omega.{i}) :
    Omega.lt z (sup X f).ord ↔ J (∃ x, Omega.le z (f x).ord) :=
  Omega.lt_ssup (fun x => (f x).wot) z

end Tree

/-- Collection for relations between a small type and well-orders. -/
def WellOrderCollection [Truth] : Prop := ∀ (A : Type i) (R : A → WellOrderType.{i} → Prop),
  ∃ (Y : Type i) (g : Y → WellOrderType.{i}), ∀ a, (∃ w, R a w) → ∃ y, R a (g y)

/-- **Collection for types gives Collection for the well-orders of every modality.** -/
theorem wellOrderCollection_of_typeCollection [Truth] (h : TypeCollection.{i}) : WellOrderCollection.{i} :=
  Collection.of_surj (Collection.sigma h fun X => Complete X × WO X) (fun p => (⟨p.1, p.2.1, p.2.2⟩ : WellOrderType.{i}))
    fun w => ⟨⟨w.carrier, w.complete, w.wo⟩, rfl⟩

/-- The same collection for any codomain, relative to a modality: it is preserved by the translation. -/
theorem collection_modal [Truth] {B : Type (i + 1)}
    (h : ∀ (A : Type i) (R : A → B → Prop), ∃ (Y : Type i) (g : Y → B), ∀ a, (∃ b, R a b) → ∃ y, R a (g y))
    (A : Type i) (R : A → B → Prop) (hR : ∀ a, J (∃ b, R a b)) :
    J (∃ (Y : Type i) (g : Y → B), ∀ a, J (∃ y, R a (g y))) := by
  obtain ⟨Y, g, hg⟩ := h A R
  exact ret ⟨Y, g, fun a => map (hg a) (hR a)⟩

variable [Truth] [HasUC.{i + 1}]

/-- Collection gives regularity of `Ω_i`, for every modality. -/
theorem regular_of_wellOrderCollection (h : WellOrderCollection.{i}) : Omega.Regular.{i} := by
  intro A f
  obtain ⟨Y, g, hg⟩ := h A (fun a w => Omega.mk w = f a)
  exact ret ⟨Omega.mk (Omega.ssup g), fun a => Omega.bounded_of_candidates g f
    (fun a => map (fun hw => let ⟨y, hy⟩ := hg a hw; ⟨y, ret (Or.inr hy.symm)⟩) (Omega.mk_surj (f a))) a⟩

/-- **Collection for types gives regularity of `Ω_i`, for every modality.** -/
theorem regular_of_typeCollection (h : TypeCollection.{i}) : Omega.Regular.{i} := regular_of_wellOrderCollection (wellOrderCollection_of_typeCollection h)

open Omega

/-- Bisimilar trees have the same order type. -/
theorem Tree.ord_bisim : ∀ (t t' : Tree.{i}), Tree.Bisim t t' → t.ord = t'.ord
  | .sup X f, .sup Y g, h => by
    apply ext_lt
    intro z
    rw [Tree.lt_ord_sup, Tree.lt_ord_sup]
    constructor
    · intro hz
      jobtain ⟨x, hx⟩ := hz
      obtain ⟨y, hy⟩ := h.1 x
      exact ret ⟨y, Tree.ord_bisim _ _ hy ▸ hx⟩
    · intro hz
      jobtain ⟨y, hy⟩ := hz
      obtain ⟨x, hx⟩ := h.2 y
      exact ret ⟨x, (Tree.ord_bisim _ _ hx).symm ▸ hy⟩

/-- From Collection for sets: every ordinal lies below a tree. -/
theorem below_set (h : SetCollection.{i}) (x : Omega.{i}) : J (∃ t : Tree.{i}, le x t.ord) := by
  jcases em (J (∃ t : Tree.{i}, le x t.ord)) with hx | hx
  · exact hx
  · jobtain ⟨ρ, hρ, hmin⟩ := exists_min lt lt_wf (fun y => J (∃ t : Tree.{i}, le y t.ord) → J False) (ret ⟨x, hx⟩)
    have hlow : ∀ y, lt y ρ → J (∃ t : Tree.{i}, le y t.ord) := fun y hy => by
      jcases em (J (∃ t : Tree.{i}, le y t.ord)) with h1 | h1
      · exact h1
      · exact absurd' (hmin y h1 hy)
    jobtain ⟨B, rfl⟩ := mk_surj ρ
    obtain ⟨Y, g, hg⟩ := h B.carrier (fun b t => le (mk (B.seg b)) t.ord)
      (fun b t t' ht hb => Tree.ord_bisim t t' hb ▸ ht)
    refine absurd' (hρ (ret ⟨Tree.sup Y g, le_of_not_lt fun hlt => ?_⟩))
    jobtain ⟨b, hb⟩ := (lt_mk_iff _ B).1 hlt
    jobtain ⟨t, ht⟩ := hlow (mk (B.seg b)) ((lt_mk_iff _ B).2 (ret ⟨b, rfl⟩))
    obtain ⟨y, hy⟩ := hg b ⟨t, ht⟩
    exact irrefl _ ((Tree.lt_ord_sup Y g _).2 (ret ⟨y, hb ▸ hy⟩))

/-- **Collection for sets gives regularity of `Ω_i`, for every modality.** -/
theorem regular_of_setCollection (h : SetCollection.{i}) : Regular.{i} := by
  intro A f
  obtain ⟨Y, g, hg⟩ := h A (fun a t => le (f a) t.ord) (fun a t t' ht hb => Tree.ord_bisim t t' hb ▸ ht)
  exact ret ⟨(Tree.sup Y g).ord, fun a => (Tree.lt_ord_sup Y g _).2
    (map (fun ht => hg a ht) (below_set h (f a)))⟩

/-- From Collection for trees: every ordinal lies below a tree. -/
theorem below_tree (h : TreeCollection.{i}) (x : Omega.{i}) : J (∃ t : Tree.{i}, le x t.ord) :=
  below_set (setCollection_of_treeCollection h) x

/-- Collection for trees gives regularity of `Ω_i`, for every modality. -/
theorem regular_of_treeCollection (h : TreeCollection.{i}) : Regular.{i} := regular_of_setCollection (setCollection_of_treeCollection h)

/-! ## Invariant relations: Collection is regularity -/

/-- Well-orders of the same order type are isomorphic, under the modality. -/
theorem Omega.iso_of_mk_eq {A B : WellOrderType.{i}} (h : mk A = mk B) : J (Nonempty (WellOrderType.Iso A B)) := by
  jcases WellOrderType.compare A B with h1 | h1 | h1
  · have h2 : lt (mk A) (mk B) := (lt_mk A B).2 (ret h1)
    rw [h] at h2
    exact absurd' (irrefl _ h2)
  · exact ret h1
  · have h2 : lt (mk B) (mk A) := (lt_mk B A).2 (ret h1)
    rw [h] at h2
    exact absurd' (irrefl _ h2)

/-- **Collection under the modality for the relations that are invariant under isomorphism of well-orders.** -/
def InvariantCollection : Prop := ∀ (A : Type i) (R : A → WellOrderType.{i} → Prop),
  (∀ a w w', R a w → WellOrderType.Iso w w' → J (R a w')) →
  J (∃ (Y : Type i) (g : Y → WellOrderType.{i}), ∀ a, J (∃ w, R a w) → J (∃ y, R a (g y)))

omit [HasUC.{i + 1}] in
theorem invariantCollection_of_wellOrderCollection (h : WellOrderCollection.{i}) : InvariantCollection.{i} := fun A R _ => by
  obtain ⟨Y, g, hg⟩ := h A R
  exact ret ⟨Y, g, fun a ha => map (hg a) ha⟩

/-- Invariant Collection gives regularity. -/
theorem regular_of_invariantCollection (h : InvariantCollection.{i}) : Regular.{i} := by
  intro A f
  refine bind (h A (fun a w => Omega.mk w = f a) (fun a w w' hw e => ret ((sound e).symm.trans hw))) ?_
  rintro ⟨Y, g, hg⟩
  exact ret ⟨Omega.mk (ssup g), fun a => bounded_of_candidates g f
    (fun a => bind (hg a (mk_surj (f a))) fun ⟨y, hy⟩ => ret ⟨y, ret (Or.inr hy.symm)⟩) a⟩

/-- **Regularity gives invariant Collection, by least order types**: the least order type of a witness is a
bounded map into `Ω_i`, and a bounded map lifts to a family of well-orders. -/
theorem invariantCollection_of_regular (hR : Regular.{i}) : InvariantCollection.{i} := by
  intro A R inv
  have hP : ∀ a : {a : A // J (∃ w, R a w)}, J (∃ x : Omega.{i}, J (∃ w, Omega.mk w = x ∧ R a.1 w)) := fun a =>
    map (fun ⟨w, hw⟩ => ⟨Omega.mk w, ret ⟨w, rfl, hw⟩⟩) a.2
  refine bind (lifts_of_bounded (hR {a : A // J (∃ w, R a w)}
    fun a => (Omega.wo.pick (fun x => J (∃ w, Omega.mk w = x ∧ R a.1 w)) (hP a)).1)) ?_
  rintro ⟨g, hg⟩
  refine ret ⟨{a : A // J (∃ w, R a w)}, g, fun a ha => ?_⟩
  jobtain ⟨w, hw, hr⟩ := (Omega.wo.pick (fun x => J (∃ w, Omega.mk w = x ∧ R a w)) (hP ⟨a, ha⟩)).2.1
  jobtain ⟨e⟩ := Omega.iso_of_mk_eq (hw.trans (hg ⟨a, ha⟩).symm)
  exact map (fun h => ⟨⟨a, ha⟩, h⟩) (inv a w _ hr e)

/-- **For invariant relations, Collection under the modality is regularity of `Ω_i`.** -/
theorem invariantCollection_iff_regular : InvariantCollection.{i} ↔ Regular.{i} := ⟨regular_of_invariantCollection, invariantCollection_of_regular⟩

end Constructible.Modal
