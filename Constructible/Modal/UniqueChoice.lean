/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Definable

/-!
# Complete types, and the values of `HasUC`

* `Truth.Complete α`: `α` is complete: its equality is closed, and a closed predicate with exactly one element gives an
  element. Subtypes by closed predicates, function types, `Completion α` and `HasUC.Val α` are complete.
* `Truth.Val.of : α → Val α`, with `Truth.Val.exists_of` (every value is `Val.of x`, in the sense of `J`),
  `Truth.Val.of_eq` and the induction `Truth.Val.ind` for closed predicates.
* `Truth.lift₂`: the extension of a closed relation to the values.
* `Truth.fixD`, `Truth.fixD_eq`: recursion with values in complete types, along a relation that is well founded for
  closed predicates. This replaces `WellFounded.fix` where the values are data.

Counterpart: sheaves for a Lawvere–Tierney topology; `Complete` is the sheaf condition for the dense subobjects of a
point.
-/

set_option linter.concreteInstances false

universe u v

namespace Truth

variable [Truth]

/-- **`α` is complete**: closed equality, and unique choice for closed predicates. -/
class Complete (α : Sort u) where
  /-- Equality is closed. -/
  eq_closed : ∀ x y : α, Closed (x = y)
  /-- The element of a predicate with exactly one element. -/
  the : ∀ S : α → Prop, (∀ x, Closed (S x)) → J (∃ x, S x) → (∀ x y, S x → S y → x = y) → α
  /-- It is an element. -/
  the_spec : ∀ (S : α → Prop) (h1 : ∀ x, Closed (S x)) (h2 : J (∃ x, S x)) (h3 : ∀ x y, S x → S y → x = y),
    S (the S h1 h2 h3)

instance (priority := low) {α : Sort u} [Complete α] (x y : α) : Closed (x = y) := Complete.eq_closed x y

instance : Closed (J False) := inferInstance

/-- From a contradiction under the modality, every closed proposition. -/
theorem absurd' {P : Prop} [Closed P] (h : J False) : P := elim h False.elim

theorem of_J {P : Prop} [h : Closed P] (k : J P) : P := h.out k

namespace Complete

variable {α : Type u}

/-- A subtype of a complete type by a closed predicate is complete. -/
instance sub [Complete α] (P : α → Prop) [hP : ∀ x, Closed (P x)] : Complete {x // P x} where
  eq_closed _ _ := Closed.of_iff Subtype.ext_iff
  the S h1 h2 h3 :=
    have hS : ∀ x, Closed (∃ h : P x, S ⟨x, h⟩) := fun x =>
      ⟨fun k => ⟨(hP x).out (map (fun ⟨h, _⟩ => h) k), (h1 _).out (map (fun ⟨_, h⟩ => h) k)⟩⟩
    ⟨Complete.the (fun x => ∃ h : P x, S ⟨x, h⟩) hS (map (fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩) h2)
      (fun _ _ ⟨hx, sx⟩ ⟨hy, sy⟩ => congrArg Subtype.val (h3 ⟨_, hx⟩ ⟨_, hy⟩ sx sy)),
      (Complete.the_spec (fun x => ∃ h : P x, S ⟨x, h⟩) hS _ _).1⟩
  the_spec S _ _ _ := (Complete.the_spec (fun x => ∃ h : P x, S ⟨x, h⟩) _ _ _).2

/-- A product of complete types is complete. -/
instance pi {ι : Sort v} (F : ι → Sort u) [∀ i, Complete (F i)] : Complete (∀ i, F i) where
  eq_closed f g := Closed.of_iff funext_iff
  the S _ h2 h3 := fun i => Complete.the (fun y => J (∃ f, S f ∧ f i = y)) (fun _ => inferInstance)
    (map (fun ⟨f, hf⟩ => ⟨f i, ret ⟨f, hf, rfl⟩⟩) h2) (fun x y hx hy => by
      jobtain ⟨f, hf, rfl⟩ := hx
      jobtain ⟨g, hg, rfl⟩ := hy
      rw [h3 f g hf hg])
  the_spec S h1 h2 h3 := by
    refine (h1 _).out (map (fun ⟨f, hf⟩ => ?_) h2)
    have e : (fun i => Complete.the (fun y => J (∃ f, S f ∧ f i = y)) (fun _ => inferInstance)
        (map (fun ⟨f, hf⟩ => ⟨f i, ret ⟨f, hf, rfl⟩⟩) h2) (fun x y hx hy => by
          jobtain ⟨f, hf, rfl⟩ := hx
          jobtain ⟨g, hg, rfl⟩ := hy
          rw [h3 f g hf hg])) = f := by
      funext i
      have := Complete.the_spec (fun y => J (∃ f, S f ∧ f i = y)) (fun _ => inferInstance)
        (map (fun ⟨f, hf⟩ => ⟨f i, ret ⟨f, hf, rfl⟩⟩) h2) (fun x y hx hy => by
          jobtain ⟨f, hf, rfl⟩ := hx
          jobtain ⟨g, hg, rfl⟩ := hy
          rw [h3 f g hf hg])
      jobtain ⟨g, hg, e⟩ := this
      rw [← e, h3 g f hg hf]
    rw [e]
    exact hf

/-- Completeness along a bijection. -/
@[instance_reducible] def ofEquiv {β : Type v} (e : α ≃ β) [Complete β] : Complete α where
  eq_closed x y := Closed.of_iff e.injective.eq_iff.symm
  the S h1 h2 h3 := e.symm (Complete.the (fun b => S (e.symm b)) (fun _ => h1 _)
    (map (fun ⟨x, h⟩ => ⟨e x, by rw [e.symm_apply_apply]; exact h⟩) h2)
    (fun _ _ hx hy => e.symm.injective (h3 _ _ hx hy)))
  the_spec S h1 h2 h3 := Complete.the_spec (fun b => S (e.symm b)) _ _ _

/-- **The completion is complete**, without a hypothesis. -/
instance comp : Complete (Completion α) where
  eq_closed _ _ := inferInstance
  the S _ h2 h3 := Completion.the S h2 fun s t hs ht => ret (h3 s t hs ht)
  the_spec S h1 h2 h3 := have := h1; Completion.the_spec S h2 fun s t hs ht => ret (h3 s t hs ht)

/-- **The values of `HasUC` are complete.** -/
instance val [HasUC.{u}] : Complete (HasUC.Val α) := ofEquiv (HasUC.cut α)

end Complete

/-! ## The values of `HasUC` -/

section Val

variable {α : Type u}

/-- The element of the completion given by `x`. -/
def Completion.unit (x : α) : Completion α :=
  ⟨fun y => J (x = y), fun _ => inferInstance, ret ⟨x, ret rfl⟩, fun a b ha hb => by
    jobtain rfl := ha
    exact hb⟩

theorem Completion.eq_unit (s : Completion α) (x : α) : s.1 x ↔ s = Completion.unit x := by
  have := s.2.1 x
  constructor
  · intro h
    apply Subtype.ext
    funext y
    have := s.2.1 y
    apply propext
    constructor
    · exact fun hy => s.2.2.2 x y h hy
    · intro hy
      have hy : J (x = y) := hy
      jobtain rfl := hy
      exact h
  · rintro rfl
    exact ret rfl

variable [HasUC.{u}]

/-- The value given by an element. -/
def Val.of (x : α) : HasUC.Val α := (HasUC.cut α).symm (Completion.unit x)

/-- **Every value is an element**, in the sense of the modality. -/
theorem Val.exists_of (v : HasUC.Val α) : J (∃ x, v = Val.of x) := by
  jobtain ⟨x, hx⟩ := (HasUC.cut α v).2.2.1
  -- this proof avoids `Equiv.eq_symm_apply`, which depends on `Classical.choice`
  exact ret ⟨x, ((HasUC.cut α).symm_apply_apply v).symm.trans
    (congrArg (HasUC.cut α).symm ((Completion.eq_unit _ x).1 hx))⟩

theorem Val.of_eq {x y : α} : Val.of x = Val.of y ↔ J (x = y) := by
  rw [Val.of, Val.of, (HasUC.cut α).symm.injective.eq_iff, ← Completion.eq_unit]
  exact Iff.rfl

/-- **Induction on values**, for closed predicates. -/
theorem Val.ind {C : HasUC.Val α → Prop} [hC : ∀ v, Closed (C v)] (h : ∀ x, C (Val.of x)) (v : HasUC.Val α) : C v := by
  jobtain ⟨x, rfl⟩ := Val.exists_of v
  exact h x

/-- The value of a predicate with exactly one element, in the sense of the modality. -/
theorem Val.exists_unique (S : α → Prop) [hS : ∀ x, Closed (S x)] (ex : J (∃ x, S x))
    (un : ∀ x y, S x → S y → J (x = y)) : ∃ v : HasUC.Val α, ∀ x, S x ↔ v = Val.of x :=
  let s : Completion α := ⟨S, hS, ex, un⟩
  ⟨(HasUC.cut α).symm s, fun x => (Completion.eq_unit s x).trans (HasUC.cut α).symm.injective.eq_iff.symm⟩

/-- **The extension of a map into a complete type** to the values. -/
def Val.ext {γ : Type v} [Complete γ] (f : α → γ) (v : HasUC.Val α) : γ :=
  Complete.the (fun c => J (∃ x, v = Val.of x ∧ f x = c)) (fun _ => inferInstance)
    (map (fun ⟨x, h⟩ => ⟨f x, ret ⟨x, h, rfl⟩⟩) (Val.exists_of v)) (fun c c' h h' => by
      jobtain ⟨x, rfl, rfl⟩ := h
      jobtain ⟨y, hy, rfl⟩ := h'
      jobtain rfl := Val.of_eq.1 hy
      rfl)

@[simp] theorem Val.ext_of {γ : Type v} [Complete γ] (f : α → γ) (x : α) : Val.ext f (Val.of x) = f x := by
  jobtain ⟨y, hy, h⟩ := Complete.the_spec (fun c => J (∃ y, (Val.of x : HasUC.Val α) = Val.of y ∧ f y = c))
    (fun _ => inferInstance) (map (fun ⟨y, h⟩ => ⟨f y, ret ⟨y, h, rfl⟩⟩) (Val.exists_of (Val.of x)))
    (fun c c' h h' => by
      jobtain ⟨x, hx, rfl⟩ := h
      jobtain ⟨y, hy, rfl⟩ := h'
      jobtain rfl := Val.of_eq.1 (hx.symm.trans hy)
      rfl)
  jobtain rfl := Val.of_eq.1 hy
  exact h.symm

/-- The extension of a relation to the values. -/
def lift₂ {β : Type u} (R : α → β → Prop) (v : HasUC.Val α) (w : HasUC.Val β) : Prop :=
  ∀ x y, v = Val.of x → w = Val.of y → R x y

variable {β : Type u} {R : α → β → Prop} [hR : ∀ x y, Closed (R x y)]

instance (v : HasUC.Val α) (w : HasUC.Val β) : Closed (lift₂ R v w) :=
  inferInstanceAs (Closed (∀ x y, v = Val.of x → w = Val.of y → R x y))

@[simp] theorem lift₂_valOf (x : α) (y : β) : lift₂ R (Val.of x) (Val.of y) ↔ R x y := by
  constructor
  · exact fun h => h x y rfl rfl
  · intro h x' y' hx hy
    jobtain rfl := Val.of_eq.1 hx
    jobtain rfl := Val.of_eq.1 hy
    exact h

end Val

/-! ## The same for the completion itself, without `HasUC`

`HasUC` has a universe level and no other parameter, and instance search takes that level as an output; so two levels
of `HasUC` do not live together in one context. Where a second level is needed, `Completion` is used directly. -/

section CompVal

variable {α : Type u}

/-- Unique choice by the completion. -/
@[reducible] def completionUC : HasUC.{u} := ⟨Completion, fun _ => Equiv.refl _⟩

theorem Completion.exists_unit (v : Completion α) : J (∃ x, v = Completion.unit x) := @Val.exists_of _ α completionUC v

/-- The extension of a map into a complete type to the completion. -/
def Completion.ext {γ : Type v} [Complete γ] (f : α → γ) (v : Completion α) : γ := @Val.ext _ α completionUC γ _ f v

theorem Completion.ext_unit {γ : Type v} [Complete γ] (f : α → γ) (x : α) :
    Completion.ext f (Completion.unit x) = f x :=
  @Val.ext_of _ α completionUC γ _ f x

end CompVal

/-! ## Accessibility: transfer -/

section AccLemmas

variable {α : Type u} {β : Type v}

theorem Acc.of_acc {r : α → α → Prop} {x : α} (h : _root_.Acc r x) : Truth.Acc r x := by
  induction h with
  | intro x _ ih => exact Truth.Acc.intro x ih

theorem Acc.sub {r r' : α → α → Prop} (h : ∀ {y x}, r' y x → r y x) {x : α} (hx : Truth.Acc r x) : Truth.Acc r' x :=
  hx (Truth.Acc r') (fun _ => inferInstance) fun x ih => Truth.Acc.intro x fun y hy => ih y (h hy)

theorem Acc.inv {r : β → β → Prop} (f : α → β) {x : α} (hx : Truth.Acc r (f x)) :
    Truth.Acc (fun a b => r (f a) (f b)) x :=
  hx (fun b => ∀ a, f a = b → Truth.Acc (fun a b => r (f a) (f b)) a) (fun _ => inferInstance)
    (fun _ ih a ha => Truth.Acc.intro a fun a' h => ih (f a') (ha ▸ h) a' rfl) x rfl

theorem WF.inv {r : β → β → Prop} (h : Truth.WF r) (f : α → β) : Truth.WF fun a b => r (f a) (f b) :=
  ⟨fun x => (h.apply (f x)).inv f⟩

theorem WF.sub {r r' : α → α → Prop} (hr : Truth.WF r) (h : ∀ {y x}, r' y x → r y x) : Truth.WF r' :=
  ⟨fun x => (hr.apply x).sub h⟩

/-- The extension of a well-founded relation to the values is well founded. -/
theorem WF.lift [HasUC.{u}] {r : α → α → Prop} [∀ x y, Closed (r x y)] (h : Truth.WF r) : Truth.WF (lift₂ r) := by
  constructor
  refine Val.ind fun x => ?_
  refine h.induction (C := fun x => Truth.Acc (lift₂ r) (Val.of x)) x ?_
  intro x ih
  refine Truth.Acc.intro _ fun v hv => ?_
  jobtain ⟨y, rfl⟩ := Val.exists_of v
  exact ih y ((lift₂_valOf y x).1 hv)

end AccLemmas

/-! ## Recursion with values in complete types -/

section FixD

variable {α : Type u} {r : α → α → Prop} {F : α → Type v} [∀ x, Complete (F x)]
  (G : ∀ x, (∀ y, r y x → F y) → F x)

/-- The graph of the recursion: `v` is the value at `x`. It is the least family of closed predicates `R x` on `F x`
such that `R x (G x g)` holds whenever `R y (g y h)` holds for all `y` below `x`. -/
def Graph (x : α) (v : F x) : Prop :=
  ∀ R : ∀ x, F x → Prop, (∀ x v, Closed (R x v)) → (∀ x g, (∀ y h, R y (g y h)) → R x (G x g)) → R x v

instance (x : α) (v : F x) : Closed (Graph G x v) :=
  ⟨fun k R hR hG => (hR x v).out (map (fun f => f R hR hG) k)⟩

omit [∀ x, Complete (F x)] in
theorem Graph.intro (x : α) (g : ∀ y, r y x → F y) (hg : ∀ y h, Graph G y (g y h)) : Graph G x (G x g) :=
  fun R hR hG => hG x g fun y h => hg y h R hR hG

omit [∀ x, Complete (F x)] in
/-- Inversion of the graph. -/
theorem Graph.inv {x : α} {v : F x} (h : Graph G x v) :
    J (∃ g : ∀ y, r y x → F y, (∀ y h, Graph G y (g y h)) ∧ v = G x g) := by
  refine (h (fun x v => Graph G x v ∧ J (∃ g : ∀ y, r y x → F y, (∀ y h, Graph G y (g y h)) ∧ v = G x g))
    (fun _ _ => inferInstance) ?_).2
  exact fun x g hg => ⟨Graph.intro G x g fun y h => (hg y h).1, ret ⟨g, fun y h => (hg y h).1, rfl⟩⟩

theorem Graph.unique (hr : Truth.WF r) (x : α) : ∀ v w : F x, Graph G x v → Graph G x w → v = w := by
  refine hr.induction (C := fun x => ∀ v w : F x, Graph G x v → Graph G x w → v = w) x ?_
  intro x ih v w hv hw
  jobtain ⟨g, hg, rfl⟩ := hv.inv
  jobtain ⟨g', hg', rfl⟩ := hw.inv
  have e : g = g' := funext fun y => funext fun h => ih y h _ _ (hg y h) (hg' y h)
  rw [e]

theorem Graph.exists (hr : Truth.WF r) (x : α) : J (∃ v, Graph G x v) := by
  refine hr.induction (C := fun x => J (∃ v, Graph G x v)) x ?_
  intro x ih
  exact ret ⟨_, Graph.intro G x (fun y h => Complete.the (Graph G y) (fun _ => inferInstance) (ih y h)
    (Graph.unique G hr y)) fun y h => Complete.the_spec (Graph G y) _ _ _⟩

/-- **Recursion with values in complete types.** -/
def fixD (hr : Truth.WF r) (x : α) : F x :=
  Complete.the (Graph G x) (fun _ => inferInstance) (Graph.exists G hr x) (Graph.unique G hr x)

/-- **The equation of the recursion.** -/
theorem fixD_eq (hr : Truth.WF r) (x : α) : fixD G hr x = G x fun y _ => fixD G hr y :=
  Graph.unique G hr x _ _ (Complete.the_spec (Graph G x) _ _ _)
    (Graph.intro G x _ fun y _ => Complete.the_spec (Graph G y) _ _ _)

end FixD

end Truth
