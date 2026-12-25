/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Setoid

/-!
# Indexed trees and their relations

The carrier of the code of an indexed W-type (`Code.iw`). The indices form a type `S`; a node at the index `s` has a shape
`x : A s` in a domain `D`, and for each position `y : B s x d` in a domain `E` a child at the index `nxt s x d y`. So the
index of a child is part of the type of a tree: a tree with a child at a wrong index cannot be written.

* `WT A D B E nxt s`: the trees at the index `s`.
* `IWRel rs ra rb`: the relation of two trees of two such families, from relations of the indices, the shapes and the
  positions: related indices and shapes, and related children at related positions. With relations between a family and
  itself that are not symmetric (a shape and its restriction to a later stage) the same inductive relation states that a
  tree is natural.
* `IWRel.symm`, `IWRel.trans`: symmetry and transitivity, from the same properties of the three relations; transitivity
  asks for a position in the middle.
* `WT.map`: the map of trees along maps of the shapes (forward) and of the positions (backward), and `IWRel.map`.
-/

set_option autoImplicit false

universe u

namespace Sheaf

/-- Trees indexed by `S`: a node at `s` has a shape `x` in the domain `D`, and a child at the index `nxt s x d y` for
each position `y` in the domain `E`. -/
inductive WT {S : Type u} (A : S → Type u) (D : ∀ s, A s → Prop) (B : ∀ s (x : A s), D s x → Type u)
    (E : ∀ s (x : A s) (d : D s x), B s x d → Prop) (nxt : ∀ s (x : A s) (d : D s x), B s x d → S) :
    S → Type u where
  | sup {s : S} (x : A s) (d : D s x) (f : (y : B s x d) → E s x d y → WT A D B E nxt (nxt s x d y)) :
      WT A D B E nxt s

section Rel

variable {S S' : Type u} {A : S → Type u} {D : ∀ s, A s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {E : ∀ s (x : A s) (d : D s x), B s x d → Prop} {nxt : ∀ s (x : A s) (d : D s x), B s x d → S}
  {A' : S' → Type u} {D' : ∀ s, A' s → Prop} {B' : ∀ s (x : A' s), D' s x → Type u}
  {E' : ∀ s (x : A' s) (d : D' s x), B' s x d → Prop} {nxt' : ∀ s (x : A' s) (d : D' s x), B' s x d → S'}

/-- The relation of two trees, from relations of the indices, the shapes and the positions. -/
inductive IWRel (rs : S → S' → Prop) (ra : ∀ s s', A s → A' s' → Prop)
    (rb : ∀ s (x : A s) (d : D s x) s' (x' : A' s') (d' : D' s' x'), B s x d → B' s' x' d' → Prop) :
    ∀ {s : S} {s' : S'}, WT A D B E nxt s → WT A' D' B' E' nxt' s' → Prop where
  | mk {s : S} {s' : S'} {x : A s} {d : D s x} {f} {x' : A' s'} {d' : D' s' x'} {f'} :
      rs s s' → ra s s' x x' →
      (∀ y y' (e : E s x d y) (e' : E' s' x' d' y'), rb s x d s' x' d' y y' →
        IWRel rs ra rb (f y e) (f' y' e')) →
      IWRel rs ra rb (WT.sup x d f) (WT.sup x' d' f')

variable {rs : S → S' → Prop} {ra : ∀ s s', A s → A' s' → Prop}
  {rb : ∀ s (x : A s) (d : D s x) s' (x' : A' s') (d' : D' s' x'), B s x d → B' s' x' d' → Prop}

theorem IWRel.inv {s : S} {s' : S'} {x : A s} {d : D s x} {f} {x' : A' s'} {d' : D' s' x'} {f'}
    (h : IWRel (E := E) (nxt := nxt) (E' := E') (nxt' := nxt') rs ra rb (WT.sup x d f) (WT.sup x' d' f')) :
    rs s s' ∧ ra s s' x x' ∧ ∀ y y' (e : E s x d y) (e' : E' s' x' d' y'), rb s x d s' x' d' y y' →
      IWRel rs ra rb (f y e) (f' y' e') := by
  cases h with
  | mk h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩

/-- The indices of related trees are related. -/
theorem IWRel.index {s : S} {s' : S'} {T : WT A D B E nxt s} {T' : WT A' D' B' E' nxt' s'}
    (h : IWRel rs ra rb T T') : rs s s' := by
  cases h with
  | mk h₁ _ _ => exact h₁

/-- Symmetry, from symmetry of the three relations. -/
theorem IWRel.symm {rs' : S' → S → Prop} {ra' : ∀ s' s, A' s' → A s → Prop}
    {rb' : ∀ s' (x' : A' s') (d' : D' s' x') s (x : A s) (d : D s x), B' s' x' d' → B s x d → Prop}
    (hs : ∀ s s', rs s s' → rs' s' s) (ha : ∀ s s' x x', rs s s' → ra s s' x x' → ra' s' s x' x)
    (hb : ∀ s x d s' x' d' y y', rs s s' → ra s s' x x' → rb' s' x' d' s x d y' y → rb s x d s' x' d' y y')
    {s : S} {s' : S'} {T : WT A D B E nxt s} {T' : WT A' D' B' E' nxt' s'} (h : IWRel rs ra rb T T') :
    IWRel rs' ra' rb' T' T := by
  induction h with
  | mk h₁ h₂ _ ih =>
    exact IWRel.mk (hs _ _ h₁) (ha _ _ _ _ h₁ h₂)
      (fun y' y e' e hy => ih y y' e e' (hb _ _ _ _ _ _ _ _ h₁ h₂ hy))

end Rel

section Trans

variable {S S' S'' : Type u} {A : S → Type u} {D : ∀ s, A s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {E : ∀ s (x : A s) (d : D s x), B s x d → Prop} {nxt : ∀ s (x : A s) (d : D s x), B s x d → S}
  {A' : S' → Type u} {D' : ∀ s, A' s → Prop} {B' : ∀ s (x : A' s), D' s x → Type u}
  {E' : ∀ s (x : A' s) (d : D' s x), B' s x d → Prop} {nxt' : ∀ s (x : A' s) (d : D' s x), B' s x d → S'}
  {A'' : S'' → Type u} {D'' : ∀ s, A'' s → Prop} {B'' : ∀ s (x : A'' s), D'' s x → Type u}
  {E'' : ∀ s (x : A'' s) (d : D'' s x), B'' s x d → Prop}
  {nxt'' : ∀ s (x : A'' s) (d : D'' s x), B'' s x d → S''}
  {rs₁ : S → S' → Prop} {ra₁ : ∀ s s', A s → A' s' → Prop}
  {rb₁ : ∀ s (x : A s) (d : D s x) s' (x' : A' s') (d' : D' s' x'), B s x d → B' s' x' d' → Prop}
  {rs₂ : S' → S'' → Prop} {ra₂ : ∀ s s', A' s → A'' s' → Prop}
  {rb₂ : ∀ s (x : A' s) (d : D' s x) s' (x' : A'' s') (d' : D'' s' x'), B' s x d → B'' s' x' d' → Prop}
  {rs₃ : S → S'' → Prop} {ra₃ : ∀ s s', A s → A'' s' → Prop}
  {rb₃ : ∀ s (x : A s) (d : D s x) s' (x' : A'' s') (d' : D'' s' x'), B s x d → B'' s' x' d' → Prop}

/-- Transitivity, from transitivity of the relations of the indices and the shapes, and a position in the middle
for every pair of related positions. -/
theorem IWRel.trans
    (hs : ∀ s s' s'', rs₁ s s' → rs₂ s' s'' → rs₃ s s'')
    (ha : ∀ s s' s'' x x' x'', rs₁ s s' → rs₂ s' s'' → ra₁ s s' x x' → ra₂ s' s'' x' x'' → ra₃ s s'' x x'')
    (hb : ∀ s x d s' x' d' s'' x'' d'' y y'', rs₁ s s' → rs₂ s' s'' → ra₁ s s' x x' → ra₂ s' s'' x' x'' →
      E s x d y → E'' s'' x'' d'' y'' → rb₃ s x d s'' x'' d'' y y'' →
      ∃ y', E' s' x' d' y' ∧ rb₁ s x d s' x' d' y y' ∧ rb₂ s' x' d' s'' x'' d'' y' y'')
    {s : S} {s' : S'} {T : WT A D B E nxt s} {T' : WT A' D' B' E' nxt' s'} (h : IWRel rs₁ ra₁ rb₁ T T') :
    ∀ {s'' : S''} {T'' : WT A'' D'' B'' E'' nxt'' s''}, IWRel rs₂ ra₂ rb₂ T' T'' → IWRel rs₃ ra₃ rb₃ T T'' := by
  induction h with
  | mk h₁ h₂ _ ih =>
    intro s'' T'' h'
    cases T'' with
    | sup x'' d'' f'' =>
      obtain ⟨k₁, k₂, k₃⟩ := h'.inv
      refine IWRel.mk (hs _ _ _ h₁ k₁) (ha _ _ _ _ _ _ h₁ k₁ h₂ k₂) (fun y y'' e e'' hy => ?_)
      obtain ⟨y', e', r₁, r₂⟩ := hb _ _ _ _ _ _ _ _ _ y y'' h₁ k₁ h₂ k₂ e e'' hy
      exact ih y y' e e' r₁ (k₃ y' y'' e' e'' r₂)

end Trans

section Map

variable {S S' : Type u} {A : S → Type u} {D : ∀ s, A s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {E : ∀ s (x : A s) (d : D s x), B s x d → Prop} {nxt : ∀ s (x : A s) (d : D s x), B s x d → S}
  {A' : S' → Type u} {D' : ∀ s, A' s → Prop} {B' : ∀ s (x : A' s), D' s x → Type u}
  {E' : ∀ s (x : A' s) (d : D' s x), B' s x d → Prop} {nxt' : ∀ s (x : A' s) (d : D' s x), B' s x d → S'}

/-- The map of trees along a relation `rs` of the indices: the shapes are mapped forward, the positions backward. -/
def WT.map (rs : S → S' → Prop) (cA : ∀ s s', rs s s' → A s → A' s')
    (cD : ∀ s s' (h : rs s s') x, D s x → D' s' (cA s s' h x))
    (cB : ∀ s s' (h : rs s s') x (d : D s x), B' s' (cA s s' h x) (cD s s' h x d) → B s x d)
    (cE : ∀ s s' (h : rs s s') x (d : D s x) y', E' s' _ (cD s s' h x d) y' → E s x d (cB s s' h x d y'))
    (cN : ∀ s s' (h : rs s s') x (d : D s x) y', E' s' _ (cD s s' h x d) y' →
      rs (nxt s x d (cB s s' h x d y')) (nxt' s' _ (cD s s' h x d) y')) :
    ∀ {s : S} {s' : S'}, rs s s' → WT A D B E nxt s → WT A' D' B' E' nxt' s'
  | s, s', h, .sup x d f => .sup (cA s s' h x) (cD s s' h x d)
      (fun y' e' => WT.map rs cA cD cB cE cN (cN s s' h x d y' e') (f (cB s s' h x d y') (cE s s' h x d y' e')))

variable {rs : S → S' → Prop} {cA : ∀ s s', rs s s' → A s → A' s'}
  {cD : ∀ s s' (h : rs s s') x, D s x → D' s' (cA s s' h x)}
  {cB : ∀ s s' (h : rs s s') x (d : D s x), B' s' (cA s s' h x) (cD s s' h x d) → B s x d}
  {cE : ∀ s s' (h : rs s s') x (d : D s x) y', E' s' _ (cD s s' h x d) y' → E s x d (cB s s' h x d y')}
  {cN : ∀ s s' (h : rs s s') x (d : D s x) y', E' s' _ (cD s s' h x d) y' →
    rs (nxt s x d (cB s s' h x d y')) (nxt' s' _ (cD s s' h x d) y')}

/-- A tree related to a tree is related to the map of that tree, when the maps of the shapes and of the positions
respect the relations. -/
theorem IWRel.map_right {rs₀ : S → S → Prop} {ra₀ : ∀ s s', A s → A s' → Prop}
    {rb₀ : ∀ s (x : A s) (d : D s x) s' (x' : A s') (d' : D s' x'), B s x d → B s' x' d' → Prop}
    {rs₁ : S → S' → Prop} {ra : ∀ s s', A s → A' s' → Prop}
    {rb : ∀ s (x : A s) (d : D s x) s' (x' : A' s') (d' : D' s' x'), B s x d → B' s' x' d' → Prop}
    (hs : ∀ s₁ s s', rs₀ s₁ s → rs s s' → rs₁ s₁ s')
    (ha : ∀ s₁ s s' (r : rs s s') x₀ x, D s x → rs₀ s₁ s → ra₀ s₁ s x₀ x → ra s₁ s' x₀ (cA s s' r x))
    (hb : ∀ s₁ s s' (r : rs s s') x₀ (d₀ : D s₁ x₀) x (d : D s x) y₀ y', rs₀ s₁ s → ra₀ s₁ s x₀ x →
      E s₁ x₀ d₀ y₀ → E' s' _ (cD s s' r x d) y' → rb s₁ x₀ d₀ s' _ (cD s s' r x d) y₀ y' →
      rb₀ s₁ x₀ d₀ s x d y₀ (cB s s' r x d y'))
    {s : S} (T : WT A D B E nxt s) :
    ∀ {s₁ : S} (T₀ : WT A D B E nxt s₁) {s' : S'} (r : rs s s'), IWRel rs₀ ra₀ rb₀ T₀ T →
      IWRel rs₁ ra rb T₀ (WT.map (E' := E') (nxt' := nxt') rs cA cD cB cE cN r T) := by
  induction T with
  | sup x d f ih =>
    intro s₁ T₀ s' r h
    cases T₀ with
    | sup x₀ d₀ f₀ =>
      obtain ⟨k₁, k₂, k₃⟩ := h.inv
      exact IWRel.mk (hs _ _ _ k₁ r) (ha _ _ _ r _ _ d k₁ k₂) (fun y₀ y' e₀ e' hy =>
        ih _ _ (f₀ y₀ e₀) _ (k₃ y₀ _ e₀ _ (hb _ _ _ r _ d₀ _ d _ _ k₁ k₂ e₀ e' hy)))

/-- The map of trees preserves a relation between trees of one family, when the maps of the shapes preserve it and
the maps of the positions reflect it. -/
theorem IWRel.map_map {ρA : ∀ s₁ s₂, A s₁ → A s₂ → Prop}
    {ρB : ∀ s₁ (x₁ : A s₁) (d₁ : D s₁ x₁) s₂ (x₂ : A s₂) (d₂ : D s₂ x₂), B s₁ x₁ d₁ → B s₂ x₂ d₂ → Prop}
    {ρA' : ∀ s₁ s₂, A' s₁ → A' s₂ → Prop}
    {ρB' : ∀ s₁ (x₁ : A' s₁) (d₁ : D' s₁ x₁) s₂ (x₂ : A' s₂) (d₂ : D' s₂ x₂),
      B' s₁ x₁ d₁ → B' s₂ x₂ d₂ → Prop}
    (ha : ∀ s₁ s₂ s₁' s₂' (r₁ : rs s₁ s₁') (r₂ : rs s₂ s₂') x₁ x₂, D s₁ x₁ → D s₂ x₂ → ρA s₁ s₂ x₁ x₂ →
      ρA' s₁' s₂' (cA s₁ s₁' r₁ x₁) (cA s₂ s₂' r₂ x₂))
    (hb : ∀ s₁ s₂ s₁' s₂' (r₁ : rs s₁ s₁') (r₂ : rs s₂ s₂') x₁ x₂ (d₁ : D s₁ x₁) (d₂ : D s₂ x₂) y₁' y₂',
      E' s₁' _ (cD s₁ s₁' r₁ x₁ d₁) y₁' → E' s₂' _ (cD s₂ s₂' r₂ x₂ d₂) y₂' →
      ρB' s₁' _ (cD s₁ s₁' r₁ x₁ d₁) s₂' _ (cD s₂ s₂' r₂ x₂ d₂) y₁' y₂' →
      ρB s₁ x₁ d₁ s₂ x₂ d₂ (cB s₁ s₁' r₁ x₁ d₁ y₁') (cB s₂ s₂' r₂ x₂ d₂ y₂'))
    {s₁ : S} (T₁ : WT A D B E nxt s₁) :
    ∀ {s₂ : S} (T₂ : WT A D B E nxt s₂) {s₁' s₂' : S'} (r₁ : rs s₁ s₁') (r₂ : rs s₂ s₂'),
      IWRel (fun _ _ => True) ρA ρB T₁ T₂ →
      IWRel (fun _ _ => True) ρA' ρB' (WT.map (E' := E') (nxt' := nxt') rs cA cD cB cE cN r₁ T₁)
        (WT.map rs cA cD cB cE cN r₂ T₂) := by
  induction T₁ with
  | sup x₁ d₁ f₁ ih =>
    intro s₂ T₂ s₁' s₂' r₁ r₂ h
    cases T₂ with
    | sup x₂ d₂ f₂ =>
      obtain ⟨_, k₂, k₃⟩ := h.inv
      exact IWRel.mk trivial (ha _ _ _ _ r₁ r₂ _ _ d₁ d₂ k₂) (fun y₁' y₂' e₁' e₂' hy =>
        ih _ _ (f₂ _ _) _ _ (k₃ _ _ _ _ (hb _ _ _ _ r₁ r₂ _ _ d₁ d₂ _ _ e₁' e₂' hy)))

end Map

section MapBoth

variable {S₁ S₂ S₁' S₂' : Type u}
  {A₁ : S₁ → Type u} {D₁ : ∀ s, A₁ s → Prop} {B₁ : ∀ s (x : A₁ s), D₁ s x → Type u}
  {E₁ : ∀ s (x : A₁ s) (d : D₁ s x), B₁ s x d → Prop} {nxt₁ : ∀ s (x : A₁ s) (d : D₁ s x), B₁ s x d → S₁}
  {A₂ : S₂ → Type u} {D₂ : ∀ s, A₂ s → Prop} {B₂ : ∀ s (x : A₂ s), D₂ s x → Type u}
  {E₂ : ∀ s (x : A₂ s) (d : D₂ s x), B₂ s x d → Prop} {nxt₂ : ∀ s (x : A₂ s) (d : D₂ s x), B₂ s x d → S₂}
  {A₁' : S₁' → Type u} {D₁' : ∀ s, A₁' s → Prop} {B₁' : ∀ s (x : A₁' s), D₁' s x → Type u}
  {E₁' : ∀ s (x : A₁' s) (d : D₁' s x), B₁' s x d → Prop}
  {nxt₁' : ∀ s (x : A₁' s) (d : D₁' s x), B₁' s x d → S₁'}
  {A₂' : S₂' → Type u} {D₂' : ∀ s, A₂' s → Prop} {B₂' : ∀ s (x : A₂' s), D₂' s x → Type u}
  {E₂' : ∀ s (x : A₂' s) (d : D₂' s x), B₂' s x d → Prop}
  {nxt₂' : ∀ s (x : A₂' s) (d : D₂' s x), B₂' s x d → S₂'}
  {rs₁ : S₁ → S₁' → Prop} {cA₁ : ∀ s s', rs₁ s s' → A₁ s → A₁' s'}
  {cD₁ : ∀ s s' (h : rs₁ s s') x, D₁ s x → D₁' s' (cA₁ s s' h x)}
  {cB₁ : ∀ s s' (h : rs₁ s s') x (d : D₁ s x), B₁' s' (cA₁ s s' h x) (cD₁ s s' h x d) → B₁ s x d}
  {cE₁ : ∀ s s' (h : rs₁ s s') x (d : D₁ s x) y', E₁' s' _ (cD₁ s s' h x d) y' → E₁ s x d (cB₁ s s' h x d y')}
  {cN₁ : ∀ s s' (h : rs₁ s s') x (d : D₁ s x) y', E₁' s' _ (cD₁ s s' h x d) y' →
    rs₁ (nxt₁ s x d (cB₁ s s' h x d y')) (nxt₁' s' _ (cD₁ s s' h x d) y')}
  {rs₂ : S₂ → S₂' → Prop} {cA₂ : ∀ s s', rs₂ s s' → A₂ s → A₂' s'}
  {cD₂ : ∀ s s' (h : rs₂ s s') x, D₂ s x → D₂' s' (cA₂ s s' h x)}
  {cB₂ : ∀ s s' (h : rs₂ s s') x (d : D₂ s x), B₂' s' (cA₂ s s' h x) (cD₂ s s' h x d) → B₂ s x d}
  {cE₂ : ∀ s s' (h : rs₂ s s') x (d : D₂ s x) y', E₂' s' _ (cD₂ s s' h x d) y' → E₂ s x d (cB₂ s s' h x d y')}
  {cN₂ : ∀ s s' (h : rs₂ s s') x (d : D₂ s x) y', E₂' s' _ (cD₂ s s' h x d) y' →
    rs₂ (nxt₂ s x d (cB₂ s s' h x d y')) (nxt₂' s' _ (cD₂ s s' h x d) y')}

/-- The maps of two related trees of two families are related, when the maps of the shapes preserve the relations and
the maps of the positions reflect them. -/
theorem IWRel.map_both {r : S₁ → S₂ → Prop} {ra : ∀ s s', A₁ s → A₂ s' → Prop}
    {rb : ∀ s (x : A₁ s) (d : D₁ s x) s' (x' : A₂ s') (d' : D₂ s' x'), B₁ s x d → B₂ s' x' d' → Prop}
    {r' : S₁' → S₂' → Prop} {ra' : ∀ s s', A₁' s → A₂' s' → Prop}
    {rb' : ∀ s (x : A₁' s) (d : D₁' s x) s' (x' : A₂' s') (d' : D₂' s' x'), B₁' s x d → B₂' s' x' d' → Prop}
    (hs : ∀ s₁ s₂ s₁' s₂', r s₁ s₂ → rs₁ s₁ s₁' → rs₂ s₂ s₂' → r' s₁' s₂')
    (ha : ∀ s₁ s₂ s₁' s₂' (k₁ : rs₁ s₁ s₁') (k₂ : rs₂ s₂ s₂') x₁ x₂, D₁ s₁ x₁ → D₂ s₂ x₂ → r s₁ s₂ →
      ra s₁ s₂ x₁ x₂ → ra' s₁' s₂' (cA₁ s₁ s₁' k₁ x₁) (cA₂ s₂ s₂' k₂ x₂))
    (hb : ∀ s₁ s₂ s₁' s₂' (k₁ : rs₁ s₁ s₁') (k₂ : rs₂ s₂ s₂') x₁ x₂ (d₁ : D₁ s₁ x₁) (d₂ : D₂ s₂ x₂) y₁' y₂',
      r s₁ s₂ → ra s₁ s₂ x₁ x₂ →
      E₁' s₁' _ (cD₁ s₁ s₁' k₁ x₁ d₁) y₁' → E₂' s₂' _ (cD₂ s₂ s₂' k₂ x₂ d₂) y₂' →
      rb' s₁' _ (cD₁ s₁ s₁' k₁ x₁ d₁) s₂' _ (cD₂ s₂ s₂' k₂ x₂ d₂) y₁' y₂' →
      rb s₁ x₁ d₁ s₂ x₂ d₂ (cB₁ s₁ s₁' k₁ x₁ d₁ y₁') (cB₂ s₂ s₂' k₂ x₂ d₂ y₂'))
    {s₁ : S₁} (T₁ : WT A₁ D₁ B₁ E₁ nxt₁ s₁) :
    ∀ {s₂ : S₂} (T₂ : WT A₂ D₂ B₂ E₂ nxt₂ s₂) {s₁' : S₁'} {s₂' : S₂'} (k₁ : rs₁ s₁ s₁') (k₂ : rs₂ s₂ s₂'),
      IWRel r ra rb T₁ T₂ →
      IWRel r' ra' rb' (WT.map (E' := E₁') (nxt' := nxt₁') rs₁ cA₁ cD₁ cB₁ cE₁ cN₁ k₁ T₁)
        (WT.map (E' := E₂') (nxt' := nxt₂') rs₂ cA₂ cD₂ cB₂ cE₂ cN₂ k₂ T₂) := by
  induction T₁ with
  | sup x₁ d₁ f₁ ih =>
    intro s₂ T₂ s₁' s₂' k₁ k₂ h
    cases T₂ with
    | sup x₂ d₂ f₂ =>
      obtain ⟨j₁, j₂, j₃⟩ := h.inv
      exact IWRel.mk (hs _ _ _ _ j₁ k₁ k₂) (ha _ _ _ _ k₁ k₂ _ _ d₁ d₂ j₁ j₂) (fun y₁' y₂' e₁' e₂' hy =>
        ih _ _ (f₂ _ _) _ _ (j₃ _ _ _ _ (hb _ _ _ _ k₁ k₂ _ _ d₁ d₂ _ _ j₁ j₂ e₁' e₂' hy)))

end MapBoth

section Mono

variable {S S' : Type u} {A : S → Type u} {D : ∀ s, A s → Prop} {B : ∀ s (x : A s), D s x → Type u}
  {E : ∀ s (x : A s) (d : D s x), B s x d → Prop} {nxt : ∀ s (x : A s) (d : D s x), B s x d → S}
  {A' : S' → Type u} {D' : ∀ s, A' s → Prop} {B' : ∀ s (x : A' s), D' s x → Type u}
  {E' : ∀ s (x : A' s) (d : D' s x), B' s x d → Prop} {nxt' : ∀ s (x : A' s) (d : D' s x), B' s x d → S'}
  {rs rs₂ : S → S' → Prop} {ra ra₂ : ∀ s s', A s → A' s' → Prop}
  {rb rb₂ : ∀ s (x : A s) (d : D s x) s' (x' : A' s') (d' : D' s' x'), B s x d → B' s' x' d' → Prop}

/-- The relation of trees is monotone in the relations of the indices and the shapes and antitone in the relation of the
positions. -/
theorem IWRel.mono (hs : ∀ s s' x x', D s x → D' s' x' → rs s s' → ra s s' x x' → rs₂ s s')
    (ha : ∀ s s' x x', D s x → D' s' x' → rs s s' → ra s s' x x' → ra₂ s s' x x')
    (hb : ∀ s x d s' x' d' y y', rs s s' → ra s s' x x' → E s x d y → E' s' x' d' y' →
      rb₂ s x d s' x' d' y y' → rb s x d s' x' d' y y')
    {s : S} {s' : S'} {T : WT A D B E nxt s} {T' : WT A' D' B' E' nxt' s'} (h : IWRel rs ra rb T T') :
    IWRel rs₂ ra₂ rb₂ T T' := by
  induction h with
  | @mk _ _ _ d _ _ d' _ h₁ h₂ _ ih =>
    exact IWRel.mk (hs _ _ _ _ d d' h₁ h₂) (ha _ _ _ _ d d' h₁ h₂)
      (fun y y' e e' hy => ih y y' e e' (hb _ _ _ _ _ _ _ _ h₁ h₂ e e' hy))

end Mono

end Sheaf
