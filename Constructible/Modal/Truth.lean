/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Basic

/-!
# Truth relative to a modality

`Truth` is a modality `J` on `Prop` with excluded middle relative to it. `Truth.HasUC` is unique choice relative to
it: a type former `Val` whose elements are the closed predicates with exactly one element, in the sense of `J`.

* `Truth.Closed P`: `P` is closed, `J P → P`; found by instances for `J`, `→`, `∀`, `∧`, `↔`;
* `jcases h with pat`, `jobtain pat := h`: elimination of `h : J P` into a closed goal;
* `Truth.Acc`, `Truth.WF`: accessibility and well-foundedness with induction for closed predicates only;
* `Truth.fix`, `Truth.fix_eq`: recursion with values in `Prop` along such a relation, as the intersection of the
  partial solutions; `WellFounded.fix` is not available.

The instances are in `Constructible.Modal.Instances`. Counterpart: Lawvere–Tierney topologies; the
sheafification of a type by closed singletons; `J P := (P → A) → A` is Friedman's `A`-translation.
-/

-- `Truth` is a parameter of the whole development, so it has no free variables.
set_option linter.concreteInstances false

open Lean.Parser.Tactic

universe u v

/-- A modality on `Prop` with excluded middle relative to it. -/
class Truth where
  /-- The modality. -/
  J : Prop → Prop
  /-- The unit. -/
  ret : ∀ {P : Prop}, P → J P
  /-- The multiplication. -/
  bind : ∀ {P Q : Prop}, J P → (P → J Q) → J Q
  /-- Excluded middle, relative to the modality. -/
  em : ∀ P : Prop, J (P ∨ (P → J False))

namespace Truth

variable [Truth]

/-- `P` is closed. -/
class Closed (P : Prop) : Prop where
  /-- The elimination. -/
  out : J P → P

theorem map {P Q : Prop} (f : P → Q) (h : J P) : J Q := bind h fun p => ret (f p)

theorem J_congr {P Q : Prop} (h : P ↔ Q) : J P ↔ J Q := ⟨map h.1, map h.2⟩

/-- Elimination of the modality into a closed goal. -/
theorem elim {P Q : Prop} [Closed Q] (h : J P) (f : P → Q) : Q := Closed.out (map f h)

instance (P : Prop) : Closed (J P) := ⟨fun h => bind h id⟩
instance : Closed True := ⟨fun _ => trivial⟩
instance {α : Sort u} (P : α → Prop) [h : ∀ a, Closed (P a)] : Closed (∀ a, P a) :=
  ⟨fun k a => (h a).out (map (fun f => f a) k)⟩
instance (P Q : Prop) [hP : Closed P] [hQ : Closed Q] : Closed (P ∧ Q) :=
  ⟨fun h => ⟨hP.out (map And.left h), hQ.out (map And.right h)⟩⟩
instance (P Q : Prop) [hP : Closed P] [hQ : Closed Q] : Closed (P ↔ Q) :=
  ⟨fun h => ⟨fun p => hQ.out (map (fun k => k.1 p) h), fun q => hP.out (map (fun k => k.2 q) h)⟩⟩

theorem Closed.of_iff {P Q : Prop} (h : P ↔ Q) [hQ : Closed Q] : Closed P := ⟨fun k => h.2 (hQ.out (map h.1 k))⟩

/-- `rcases` for a hypothesis under the modality, into a closed goal. -/
macro "jcases " h:term " with " p:rcasesPatLo : tactic =>
  `(tactic| (refine Truth.elim $h ?_; rintro ($p:rcasesPatLo)))

/-- `obtain` for a hypothesis under the modality, into a closed goal. -/
macro "jobtain " p:rcasesPatMed " := " h:term : tactic =>
  `(tactic| (refine Truth.elim $h ?_; rintro ($p:rcasesPatMed)))

/-! ## Well-foundedness for closed predicates -/

variable {α : Type u}

/-- Accessibility: every closed predicate that is inductive along `r` holds. -/
def Acc (r : α → α → Prop) (x : α) : Prop :=
  ∀ C : α → Prop, (∀ x, Closed (C x)) → (∀ x, (∀ y, r y x → C y) → C x) → C x

theorem Acc.intro {r : α → α → Prop} (x : α) (h : ∀ y, r y x → Acc r y) : Acc r x :=
  fun C hC hs => hs x fun y hy => h y hy C hC hs

instance (r : α → α → Prop) (x : α) : Closed (Acc r x) :=
  ⟨fun k C hC hs => (hC x).out (map (fun f => f C hC hs) k)⟩

/-- Well-foundedness: every element is accessible. -/
structure WF (r : α → α → Prop) : Prop where
  /-- Every element is accessible. -/
  apply : ∀ x, Acc r x

/-- Induction for closed predicates. -/
@[elab_as_elim]
theorem WF.induction{r : α → α → Prop} (h : WF r) {C : α → Prop} [hC : ∀ x, Closed (C x)] (x : α)
    (hs : ∀ x, (∀ y, r y x → C y) → C x) : C x := h.apply x C hC hs

/-! ## Recursion with values in `Prop` -/

section Fix

variable (r : α → α → Prop) (F : ∀ t, (∀ s, r s t → Prop) → Prop)

/-- A partial solution of the recursion: a domain closed downwards, and a predicate that satisfies the equation
on it. -/
structure Sol (D R : α → Prop) : Prop where
  down : ∀ s, D s → ∀ t, r t s → D t
  eq : ∀ s, D s → (R s ↔ F s fun t _ => R t)

/-- The recursion: the intersection of the partial solutions. -/
def fix (t : α) : Prop := ∀ D R : α → Prop, Sol r F D R → D t → R t

variable {r F}

omit [Truth] in
theorem F_congr{t : α} {R R' : α → Prop} (h : ∀ s, r s t → (R s ↔ R' s)) :
    (F t fun s _ => R s) ↔ F t fun s _ => R' s := by
  rw [show (fun s (_ : r s t) => R s) = fun s _ => R' s from
    funext fun s => funext fun hs => propext (h s hs)]

variable [hF : ∀ t R, Closed (F t R)]

theorem Sol.uniq (hr : WF r) {D R D' R' : α → Prop} (h : Sol r F D R) (h' : Sol r F D' R') (t : α) :
    D t → D' t → (R t ↔ R' t) := by
  have key : D t → D' t → ((F t fun s _ => R s) ↔ F t fun s _ => R' s) := by
    refine hr.induction (C := fun t => D t → D' t → ((F t fun s _ => R s) ↔ F t fun s _ => R' s)) t ?_
    intro t ih ht ht'
    exact F_congr fun s hs => (h.eq s (h.down t ht s hs)).trans
      ((ih s hs (h.down t ht s hs) (h'.down t ht' s hs)).trans (h'.eq s (h'.down t ht' s hs)).symm)
  exact fun ht ht' => (h.eq t ht).trans ((key ht ht').trans (h'.eq t ht').symm)

/-- On the domain of a partial solution, `fix` is that solution. -/
theorem Sol.fix_iff (hr : WF r) {D R : α → Prop} (h : Sol r F D R) {t : α} (ht : D t) : fix r F t ↔ R t :=
  ⟨fun k => k D R h ht, fun k _ _ h' ht' => (h.uniq hr h' t ht ht').1 k⟩

/-- On the domain of a partial solution, `fix` satisfies the equation. -/
theorem Sol.fix_eq (hr : WF r) {D R : α → Prop} (h : Sol r F D R) {t : α} (ht : D t) :
    fix r F t ↔ F t fun s _ => fix r F s :=
  (h.fix_iff hr ht).trans ((h.eq t ht).trans (F_congr fun s hs => (h.fix_iff hr (h.down t ht s hs)).symm))

/-- **The equation of the recursion.** -/
theorem fix_eq (hr : WF r) (t : α) : fix r F t = F t fun s _ => fix r F s := by
  apply propext
  have ex : J (∃ D R, Sol r F D R ∧ D t) := by
    refine hr.induction (C := fun t => J (∃ D R, Sol r F D R ∧ D t)) t ?_
    intro t ih
    -- the elements with a partial solution, and `t`
    refine ret ⟨fun s => s = t ∨ J (∃ D R, Sol r F D R ∧ D s), fun s => F s fun q _ => fix r F q, ⟨?_, ?_⟩,
      Or.inl rfl⟩
    · rintro s (rfl | hs) q hq
      · exact Or.inr (ih q hq)
      · exact Or.inr (map (fun ⟨D, R, h, hD⟩ => ⟨D, R, h, h.down s hD q hq⟩) hs)
    · intro s hs
      refine F_congr fun q hq => ?_
      have h1 : J (∃ D R, Sol r F D R ∧ D q) := by
        rcases hs with rfl | hs
        · exact ih q hq
        · exact map (fun ⟨D, R, h, hD⟩ => ⟨D, R, h, h.down s hD q hq⟩) hs
      -- the goal is not closed on the left, so the solution is used in each direction
      constructor
      · intro k
        jobtain ⟨D, R, h, hD⟩ := h1
        exact (h.fix_eq hr hD).1 k
      · intro k D R h hD
        exact ((h.fix_iff hr hD).1 ((h.fix_eq hr hD).2 k))
  constructor
  · intro k
    jobtain ⟨D, R, h, hD⟩ := ex
    exact (h.fix_eq hr hD).1 k
  · intro k D R h hD
    exact (h.fix_iff hr hD).1 ((h.fix_eq hr hD).2 k)

theorem fix_closed (hr : WF r) (t : α) : Closed (fix r F t) := by
  rw [fix_eq hr]; infer_instance

end Fix

/-! ## Unique choice -/

/-- The completion of `α`: the closed predicates with exactly one element, relative to the modality. -/
def Completion (α : Type u) : Type u :=
  {S : α → Prop // (∀ x, Closed (S x)) ∧ J (∃ x, S x) ∧ ∀ x y, S x → S y → J (x = y)}

/-- Equality in the completion is closed. -/
instance (s t : Completion α) : Closed (s = t) :=
  ⟨fun h => Subtype.ext (funext fun x => propext (
    have := s.2.1 x
    have := t.2.1 x
    Closed.out (map (fun e => by rw [e]) h)))⟩

/-- **The completion has unique choice, without a hypothesis**: a closed predicate on `Completion α` with exactly one
element gives an element of `Completion α`. -/
def Completion.the (S : Completion α → Prop) (ex : J (∃ s, S s)) (un : ∀ s t, S s → S t → J (s = t)) : Completion α :=
  ⟨fun x => ∀ s, S s → s.1 x, fun x => ⟨fun h s hs => (s.2.1 x).out (map (fun k => k s hs) h)⟩, by
    jobtain ⟨s, hs⟩ := ex
    jobtain ⟨x, hx⟩ := s.2.2.1
    refine ret ⟨x, fun t ht => ?_⟩
    have := t.2.1 x
    jobtain rfl := un s t hs ht
    exact hx, by
    intro x y hx hy
    jobtain ⟨s, hs⟩ := ex
    exact s.2.2.2 x y (hx s hs) (hy s hs)⟩

theorem Completion.the_spec (S : Completion α → Prop) [hS : ∀ s, Closed (S s)] (ex : J (∃ s, S s))
    (un : ∀ s t, S s → S t → J (s = t)) : S (Completion.the S ex un) := by
  have := hS (Completion.the S ex un)
  jobtain ⟨s, hs⟩ := ex
  have e : Completion.the S ex un = s := by
    apply Subtype.ext
    funext x
    apply propext
    constructor
    · exact fun h => h s hs
    · intro hx t ht
      have := t.2.1 x
      jobtain rfl := un s t hs ht
      exact hx
  rw [e]
  exact hs

/-- Unique choice relative to the modality: a type `Val α` of values, equivalent to the completion of `α`. -/
class HasUC where
  /-- The values. -/
  Val : Type u → Type u
  /-- A value is given by a closed predicate with exactly one element. -/
  cut : ∀ α : Type u, Val α ≃ Completion α

end Truth
