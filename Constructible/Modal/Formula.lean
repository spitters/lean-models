/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Truth

/-!
# First-order formulas over `∈` and their satisfaction, relative to a modality

`Form` is the inductive type of first-order formulas in the language `{∈, =}` with de Bruijn
variables. `SatR D m e φ v` is satisfaction, relative to `[Truth]`, in a structure given by a carrier `α`, a domain
predicate `D` (the range of the quantifiers), a membership relation `m` and an equality relation
`e`, under the valuation `v : List α` (variable `i` is `v[i]?`; an atom with a variable outside the
valuation is equivalent to `J False`). `Sat X mem` is the case of an `∈`-structure `(X, mem)` with the whole type as
domain and Lean's equality. The classical form is `Constructible.Formula`.

The recursion is on `Form` only; no choice is used. Counterpart: the satisfaction relation of
Gödel's definable power set (K. Devlin, *Constructibility*, I.9 and II.2; L. C. Paulson, the
constructible universe in Isabelle/ZF, `Formula.thy`, which uses the same de Bruijn
representation).
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

variable [Truth]

universe u v

/-- First-order formulas over `∈` and `=`, with de Bruijn variables. -/
inductive Form : Type where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | neg (φ : Form)
  | and (φ ψ : Form)
  | ex (φ : Form)

/-- Satisfaction in the structure `(α, D, m, e)`: quantifiers range over `D`. -/
def SatR {α : Type u} (D : α → Prop) (m e : α → α → Prop) : Form → List α → Prop
  | .mem i j, v => J (∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ m x y)
  | .eq i j, v => J (∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ e x y)
  | .neg φ, v => SatR D m e φ v → J False
  | .and φ ψ, v => SatR D m e φ v ∧ SatR D m e ψ v
  | .ex φ, v => J (∃ x, D x ∧ SatR D m e φ (x :: v))

instance SatR.closed {α : Type u} (D : α → Prop) (m e : α → α → Prop) (φ : Form) (v : List α) :
    Closed (SatR D m e φ v) := by
  induction φ generalizing v with
  | mem i j => exact inferInstanceAs (Closed (J _))
  | eq i j => exact inferInstanceAs (Closed (J _))
  | neg φ ih => exact inferInstanceAs (Closed (SatR D m e φ v → J False))
  | and φ ψ ih1 ih2 => exact inferInstanceAs (Closed (SatR D m e φ v ∧ SatR D m e ψ v))
  | ex φ ih => exact inferInstanceAs (Closed (J _))

/-- Satisfaction in an `∈`-structure `(X, mem)`. -/
def Sat (X : Type u) (mem : X → X → Prop) : Form → List X → Prop :=
  SatR (fun _ => True) mem Eq

instance Sat.closed (X : Type u) (mem : X → X → Prop) (φ : Form) (v : List X) : Closed (Sat X mem φ v) :=
  SatR.closed _ _ _ φ v

/-- **Transfer of satisfaction along a map.** If `f : α → β` sends the domain `D` onto the domain
`D'`, and `m, e` correspond to `m', e'` on the elements satisfying `Q ⊇ D`, then a valuation in
`Q` satisfies a formula iff its image does. -/
theorem SatR_map {α : Type u} {β : Type v} {D Q : α → Prop} {m e : α → α → Prop}
    {D' : β → Prop} {m' e' : β → β → Prop} (f : α → β)
    (hDQ : ∀ x, D x → Q x)
    (hD : ∀ x, D x → D' (f x)) (hD' : ∀ y, D' y → J (∃ x, D x ∧ f x = y))
    (hm : ∀ x y, Q x → Q y → (m x y ↔ m' (f x) (f y)))
    (he : ∀ x y, Q x → Q y → (e x y ↔ e' (f x) (f y))) :
    ∀ (φ : Form) (v : List α), (∀ x ∈ v, Q x) →
      (SatR D m e φ v ↔ SatR D' m' e' φ (v.map f)) := by
  intro φ
  induction φ with
  | mem i j =>
    intro v hv
    simp only [SatR, List.getElem?_map]
    refine J_congr ?_
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      exact ⟨f x, f y, by simp [hx], by simp [hy],
        (hm x y (hv x (List.mem_of_getElem? hx)) (hv y (List.mem_of_getElem? hy))).1 h⟩
    · rintro ⟨x', y', hx, hy, h⟩
      cases hxi : v[i]? with
      | none => simp [hxi] at hx
      | some x =>
        cases hyj : v[j]? with
        | none => simp [hyj] at hy
        | some y =>
          simp only [hxi, hyj, Option.map_some, Option.some.injEq] at hx hy
          subst hx hy
          exact ⟨x, y, rfl, rfl,
            (hm x y (hv x (List.mem_of_getElem? hxi)) (hv y (List.mem_of_getElem? hyj))).2 h⟩
  | eq i j =>
    intro v hv
    simp only [SatR, List.getElem?_map]
    refine J_congr ?_
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      exact ⟨f x, f y, by simp [hx], by simp [hy],
        (he x y (hv x (List.mem_of_getElem? hx)) (hv y (List.mem_of_getElem? hy))).1 h⟩
    · rintro ⟨x', y', hx, hy, h⟩
      cases hxi : v[i]? with
      | none => simp [hxi] at hx
      | some x =>
        cases hyj : v[j]? with
        | none => simp [hyj] at hy
        | some y =>
          simp only [hxi, hyj, Option.map_some, Option.some.injEq] at hx hy
          subst hx hy
          exact ⟨x, y, rfl, rfl,
            (he x y (hv x (List.mem_of_getElem? hxi)) (hv y (List.mem_of_getElem? hyj))).2 h⟩
  | neg φ ih =>
    intro v hv
    simp only [SatR]
    exact imp_congr (ih v hv) Iff.rfl
  | and φ ψ ihφ ihψ =>
    intro v hv
    simp only [SatR]
    exact and_congr (ihφ v hv) (ihψ v hv)
  | ex φ ih =>
    intro v hv
    simp only [SatR]
    constructor
    · intro h
      jobtain ⟨x, hx, h⟩ := h
      refine ret ⟨f x, hD x hx, ?_⟩
      have := (ih (x :: v) (by
        intro z hz
        cases hz with
        | head => exact hDQ x hx
        | tail _ hz => exact hv z hz)).1 h
      simpa using this
    · intro h
      jobtain ⟨y, hy, h⟩ := h
      jobtain ⟨x, hx, rfl⟩ := hD' y hy
      refine ret ⟨x, hx, ?_⟩
      have := (ih (x :: v) (by
        intro z hz
        cases hz with
        | head => exact hDQ x hx
        | tail _ hz => exact hv z hz))
      exact this.2 (by simpa using h)

/-- **Congruence of satisfaction** in the relations, on a predicate `Q` containing the domain and
the valuation. -/
theorem SatR_congr {α : Type u} {D Q : α → Prop} {m e m' e' : α → α → Prop}
    (hDQ : ∀ x, D x → Q x)
    (hm : ∀ x y, Q x → Q y → (m x y ↔ m' x y))
    (he : ∀ x y, Q x → Q y → (e x y ↔ e' x y)) (φ : Form) (v : List α) (hv : ∀ x ∈ v, Q x) :
    SatR D m e φ v ↔ SatR D m' e' φ v := by
  have := SatR_map (D := D) (Q := Q) (m := m) (e := e) (D' := D) (m' := m') (e' := e') id hDQ
    (fun _ h => h) (fun y h => ret ⟨y, h, rfl⟩) hm he φ v hv
  simpa using this

end Constructible.Modal
