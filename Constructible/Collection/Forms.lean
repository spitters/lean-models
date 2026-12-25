/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
/-!
# The forms of Collection

`Collection B`: for every relation between a type `A` of `Type i` and `B` there is a family in `B`, indexed by a
type of `Type i`, that contains a witness for every element of `A` that has one. The statements do not mention
a modality, an order or a quotient, and no proof eliminates `Acc`.

* `collection_of_choice`: Collection follows from the axiom of choice, for every codomain, without excluded middle.
* `TypeCollection`: the codomain is `Type i`. `Collection.sigma`: this gives Collection for every codomain of small
  structures, `Σ X : Type i, S X` with `S X : Type i`.
* `Tree`: well-founded trees with branching in `Type i`. `TreeCollection`: the codomain is the type of trees.
* `Tree.Bisim`, `SetCollection`: **Collection for sets**. A set is a tree up to bisimulation, and the relation is
  invariant under bisimulation. `setCollection_of_treeCollection`.
* `Tree.le`, `Tree.V`, `Tree.dec`, `Tree.cover`: the sets of rank at most the rank of `t` are a small family, by
  recursion on `t`, without excluded middle and choice.
* `setCollection_iff_rankBound`: for sets, Collection is a bound for the ranks: it holds iff for every invariant
  relation one tree is above a witness for each argument that has one.

Counterpart: Aczel, *The type theoretic interpretation of constructive set theory* (1978), for sets as trees;
Barras, *Sets in Coq, Coq in sets* (2010), for Collection in type theory; van den Berg and Moerdijk, arXiv
0710.3077, Theorem 7.4, for Collection with trees as the codomain.
-/


namespace Constructible.Modal

universe i v w

/-- **Ordinals and sets as trees**: a node has a family of children indexed by a type of `Type i`. -/
inductive Tree : Type (i + 1)
  | sup (X : Type i) (f : X → Tree) : Tree

/-- **Collection for the codomain `B`**: a relation between a type of `Type i` and `B` has a family, indexed by a
type of `Type i`, that contains a witness for every argument that has one. -/
def Collection (B : Type v) : Prop := ∀ (A : Type i) (R : A → B → Prop),
  ∃ (Y : Type i) (g : Y → B), ∀ a, (∃ b, R a b) → ∃ y, R a (g y)

/-- The axiom of choice for families over a type of `Type i`. -/
def FamilyChoice : Prop := ∀ (A : Type i) (B : A → Type v), (∀ a, Nonempty (B a)) → Nonempty (∀ a, B a)

/-- **Collection from choice**, for every codomain; no excluded middle. -/
theorem collection_of_choice (h : FamilyChoice.{i, v}) (B : Type v) : Collection.{i, v} B := by
  intro A R
  obtain ⟨c⟩ := h {a : A // ∃ b, R a b} (fun y => {b : B // R y.1 b}) (fun y => let ⟨b, hb⟩ := y.2; ⟨⟨b, hb⟩⟩)
  exact ⟨_, fun y => (c y).1, fun a ha => ⟨⟨a, ha⟩, (c ⟨a, ha⟩).2⟩⟩

/-- Collection from a choice operator on the types of `Type v` (the type of `Classical.choice`). -/
theorem collection_of_choiceOperator (ch : ∀ α : Type v, Nonempty α → α) (B : Type v) : Collection.{i, v} B :=
  collection_of_choice (fun _ _ h => ⟨fun a => ch _ (h a)⟩) B

/-- Collection passes to an image. -/
theorem Collection.of_surj {B : Type v} {B' : Type w} (h : Collection.{i, v} B) (e : B → B') (he : ∀ b', ∃ b, e b = b') :
    Collection.{i, w} B' := by
  intro A R
  obtain ⟨Y, g, hg⟩ := h A (fun a b => R a (e b))
  refine ⟨Y, fun y => e (g y), fun a ha => ?_⟩
  obtain ⟨b', hb'⟩ := ha
  obtain ⟨b, rfl⟩ := he b'
  exact hg a ⟨b, hb'⟩

/-- Collection for relations between a small type and the small types. -/
def TypeCollection : Prop := Collection.{i, i + 1} (Type i)

/-- **Collection for types gives Collection for small structures**: a type of `Type i` with a structure in
`Type i`. -/
theorem Collection.sigma (h : TypeCollection.{i}) (S : Type i → Type i) : Collection.{i, i + 1} (Σ X : Type i, S X) := by
  intro A R
  obtain ⟨Y, G, hG⟩ := h A (fun a X => ∃ s : S X, R a ⟨X, s⟩)
  refine ⟨Σ y : Y, S (G y), fun p => ⟨G p.1, p.2⟩, fun a ha => ?_⟩
  obtain ⟨⟨X, s⟩, hs⟩ := ha
  obtain ⟨y, s', hs'⟩ := hG a ⟨X, s, hs⟩
  exact ⟨⟨y, s'⟩, hs'⟩

/-- Collection for small structures gives Collection for types (the structure `PUnit`). -/
theorem typeCollection_of_sigma (h : ∀ S : Type i → Type i, Collection.{i, i + 1} (Σ X : Type i, S X)) : TypeCollection.{i} :=
  (h fun _ => PUnit).of_surj (fun p => p.1) fun X => ⟨⟨X, ⟨⟩⟩, rfl⟩

/-- **Collection for relations between a small type and the trees with small branching.** No modality occurs. -/
def TreeCollection : Prop := ∀ (A : Type i) (R : A → Tree.{i} → Prop),
  ∃ (Y : Type i) (g : Y → Tree.{i}), ∀ a, (∃ t, R a t) → ∃ y, R a (g y)

theorem treeCollection_iff : TreeCollection.{i} ↔ Collection.{i, i + 1} Tree.{i} := Iff.rfl

/-- `TreeCollection` from choice. -/
theorem treeCollection_of_choice (h : FamilyChoice.{i, i + 1}) : TreeCollection.{i} := collection_of_choice h _

/-- `TreeCollection` from a choice operator on the types of `Type (i + 1)`. -/
theorem treeCollection_of_choiceOperator (ch : ∀ α : Type (i + 1), Nonempty α → α) : TreeCollection.{i} := collection_of_choiceOperator ch _

namespace Tree

/-- The type of the children of the root. -/
def root : Tree.{i} → Type i
  | sup X _ => X

/-- The children of the root. -/
def child : (t : Tree.{i}) → t.root → Tree.{i}
  | sup _ f => f

/-- The tree with no children. -/
def leaf : Tree.{i} := sup PEmpty fun x => x.elim

/-- **Bisimulation**: equality of the sets that two trees denote (Aczel). -/
def Bisim : Tree.{i} → Tree.{i} → Prop
  | sup _ f, sup _ g => (∀ x, ∃ y, Bisim (f x) (g y)) ∧ ∀ y, ∃ x, Bisim (f x) (g y)

/-- **The order of the ranks**: every child of `s` is at most a child of `t`. -/
def le : Tree.{i} → Tree.{i} → Prop
  | sup _ f, sup _ g => ∀ x, ∃ y, le (f x) (g y)

theorem bisim_sup {X Y : Type i} {f : X → Tree.{i}} {g : Y → Tree.{i}} :
    Bisim (sup X f) (sup Y g) ↔ (∀ x, ∃ y, Bisim (f x) (g y)) ∧ ∀ y, ∃ x, Bisim (f x) (g y) := Iff.rfl

theorem le_sup_iff {X Y : Type i} {f : X → Tree.{i}} {g : Y → Tree.{i}} :
    le (sup X f) (sup Y g) ↔ ∀ x, ∃ y, le (f x) (g y) := Iff.rfl

theorem le_refl : ∀ t : Tree.{i}, le t t
  | sup _ f => fun x => ⟨x, le_refl (f x)⟩

/-- A child is at most its parent. -/
theorem child_le : ∀ (t : Tree.{i}) (x : t.root), le (t.child x) t
  | sup X f, x => by
    have ih := child_le (f x)
    show le (f x) (sup X f)
    cases hfx : f x with
    | sup X' f' =>
      rw [hfx] at ih
      exact fun x' => ⟨x, hfx ▸ ih x'⟩

theorem le_sup (X : Type i) (f : X → Tree.{i}) (x : X) : le (f x) (sup X f) := child_le (sup X f) x

/-- **The sets of rank at most the rank of `t`**, as a type of `Type i`: the subsets of the union of the families
of the children. -/
def V : Tree.{i} → Type i
  | sup Y g => (Σ y : Y, V (g y)) → Prop

/-- The tree of an element of `V t`. -/
def dec : (t : Tree.{i}) → V t → Tree.{i}
  | sup _ g, S => sup {p : Σ y, V (g y) // S p} fun p => dec (g p.1.1) p.1.2

/-- **Every tree of rank at most the rank of `t` is bisimilar to a member of the small family `dec t`.** No
excluded middle and no choice. -/
theorem cover : ∀ (t s : Tree.{i}), le s t → ∃ v, Bisim s (dec t v)
  | sup _ g, sup _ f, h =>
    ⟨fun p => ∃ x, Bisim (f x) (dec (g p.1) p.2),
      fun x => let ⟨y, hy⟩ := h x; let ⟨v, hv⟩ := cover (g y) (f x) hy; ⟨⟨⟨y, v⟩, x, hv⟩, hv⟩,
      fun p => p.2⟩

end Tree

/-- **Collection for sets**: for the relations between a small type and the trees that are invariant under
bisimulation. -/
def SetCollection : Prop := ∀ (A : Type i) (R : A → Tree.{i} → Prop), (∀ a t t', R a t → Tree.Bisim t t' → R a t') →
  ∃ (Y : Type i) (g : Y → Tree.{i}), ∀ a, (∃ t, R a t) → ∃ y, R a (g y)

/-- **A bound for the ranks**: for an invariant relation, one tree is above a witness for every argument. -/
def RankBound : Prop := ∀ (A : Type i) (R : A → Tree.{i} → Prop), (∀ a t t', R a t → Tree.Bisim t t' → R a t') →
  ∃ t₀ : Tree.{i}, ∀ a, (∃ t, R a t) → ∃ t, R a t ∧ Tree.le t t₀

theorem setCollection_of_treeCollection (h : TreeCollection.{i}) : SetCollection.{i} := fun A R _ => h A R

theorem typeCollection_of_treeCollection (h : TreeCollection.{i}) : TypeCollection.{i} :=
  Collection.of_surj h Tree.root fun X => ⟨Tree.sup X fun _ => Tree.leaf, rfl⟩

/-- **For sets, Collection is a bound for the ranks.** -/
theorem setCollection_iff_rankBound : SetCollection.{i} ↔ RankBound.{i} := by
  constructor
  · intro h A R hR
    obtain ⟨Y, g, hg⟩ := h A R hR
    exact ⟨Tree.sup Y g, fun a ha => let ⟨y, hy⟩ := hg a ha; ⟨g y, hy, Tree.le_sup Y g y⟩⟩
  · intro h A R hR
    obtain ⟨t₀, ht₀⟩ := h A R hR
    refine ⟨Tree.V t₀, Tree.dec t₀, fun a ha => ?_⟩
    obtain ⟨t, ht, hle⟩ := ht₀ a ha
    obtain ⟨v, hv⟩ := Tree.cover t₀ t hle
    exact ⟨v, hR a t _ ht hv⟩

end Constructible.Modal
