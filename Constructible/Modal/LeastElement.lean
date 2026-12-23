/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Names

/-!
# Least elements and definition by cases, relative to a modality

The classical development uses excluded middle for case splits and for the least element of a class,
and unique choice to name that element and to define by cases. Relative to `[Truth]`:

* `WO.exists_min`: a nonempty class has a least element, by `em`;
* `WO.eps`: the least element, as an element of the completion, with `WO.eps_mem`, `WO.eps_least`;
* `Completion.ite`: definition by cases with values in a completion; `Decidable p` itself has no counterpart.
-/

set_option linter.concreteInstances false

universe u

open Truth

variable [Truth]

namespace Constructible.Modal.WO

variable {W : Type u} (o : WO W)

/-- `x` is a least element of `S`. -/
def Least (S : W → Prop) (x : W) : Prop := S x ∧ ∀ y, S y → o.lt y x → J False

instance (S : W → Prop) [∀ x, Closed (S x)] (x : W) : Closed (o.Least S x) :=
  inferInstanceAs (Closed (S x ∧ ∀ y, S y → o.lt y x → J False))

theorem exists_min (S : W → Prop) (h : J (∃ x, S x)) : J (∃ x, o.Least S x) := by
  have key : ∀ x, S x → J (∃ x, o.Least S x) := by
    intro x
    refine o.wf.induction x ?_
    intro x ih hx
    jcases em (∃ y, S y ∧ o.lt y x) with ⟨y, hy, hyx⟩ | hn
    · exact ih y hyx hy
    · exact ret ⟨x, hx, fun y hy hyx => hn ⟨y, hy, hyx⟩⟩
  jobtain ⟨x, hx⟩ := h
  exact key x hx

theorem least_unique (S : W → Prop) {x y : W} (hx : o.Least S x) (hy : o.Least S y) : J (x = y) := by
  jcases o.tri x y with h | h | h
  · exact elim (hy.2 x hx.1 h) False.elim
  · exact ret h
  · exact elim (hx.2 y hy.1 h) False.elim

/-- **The least element of a class**, as an element of the completion. -/
def eps (S : W → Prop) [hS : ∀ x, Closed (S x)] (h : J (∃ x, S x)) : Completion W :=
  ⟨o.Least S, fun _ => inferInstance, o.exists_min S h, fun _ _ => o.least_unique S⟩

theorem eps_mem (S : W → Prop) [∀ x, Closed (S x)] (h : J (∃ x, S x)) (x : W) (hx : (o.eps S h).1 x) : S x := hx.1

theorem eps_least (S : W → Prop) [∀ x, Closed (S x)] (h : J (∃ x, S x)) (x : W) (hx : (o.eps S h).1 x) (y : W)
    (hy : S y) : o.lt y x → J False := hx.2 y hy

end Constructible.Modal.WO

namespace Truth

variable {α : Type u}

/-- **Definition by cases on a proposition**, with values in a completion. -/
def Completion.ite (p : Prop) (s t : Completion α) : Completion α :=
  ⟨fun x => (p → s.1 x) ∧ ((p → J False) → t.1 x),
    fun x => by
      have := s.2.1 x
      have := t.2.1 x
      infer_instance, by
    jcases em p with h | h
    · jobtain ⟨x, hx⟩ := s.2.2.1
      have := t.2.1 x
      exact ret ⟨x, fun _ => hx, fun k => elim (k h) False.elim⟩
    · jobtain ⟨x, hx⟩ := t.2.2.1
      have := s.2.1 x
      exact ret ⟨x, fun k => elim (h k) False.elim, fun _ => hx⟩, by
    intro x y hx hy
    jcases em p with h | h
    · exact s.2.2.2 x y (hx.1 h) (hy.1 h)
    · exact t.2.2.2 x y (hx.2 h) (hy.2 h)⟩

theorem Completion.ite_pos {p : Prop} (h : p) (s t : Completion α) : Completion.ite p s t = s := by
  apply Subtype.ext
  funext x
  apply propext
  have := t.2.1 x
  exact ⟨fun k => k.1 h, fun k => ⟨fun _ => k, fun k' => elim (k' h) False.elim⟩⟩

theorem Completion.ite_neg {p : Prop} (h : p → J False) (s t : Completion α) : Completion.ite p s t = t := by
  apply Subtype.ext
  funext x
  apply propext
  have := s.2.1 x
  exact ⟨fun k => k.2 h, fun k => ⟨fun k' => elim (h k') False.elim, fun _ => k⟩⟩

end Truth
