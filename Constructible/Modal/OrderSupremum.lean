/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.BuraliForti

/-!
# Boundedness of maps into `Ω_i` is liftability to well-orders

`Omega.{i}` is the type of order types of well-orders in `Type i`, relative to `[Truth]`. The statement
`Omega.Regular` says that every map from a type in `Type i` to `Omega.{i}` is bounded. Results:

* `Omega.ofSmall`: a small family of ordinals with downward closed range is the set of predecessors
  of an ordinal, given as a well-order (data, no choice);
* `Omega.ssup`: the strict supremum of a family of well-orders, as a well-order;
* `Omega.bounded_iff_lifts`: **`f : A → Ω_i` with `A : Type i` is bounded iff it lifts along
  `Omega.mk : WellOrderType → Ω_i`**; `Omega.regular_iff_lifts`: `Omega.Regular` says that every such map lifts;
* `Omega.exists_gt`: `Ω_i` has no last element.

Counterpart: the supremum of a set of ordinals (Kunen, *Set Theory*, I.7); in homotopy type theory
the type of ordinals of a universe has suprema of small families without choice (HoTT book, 10.3),
because isomorphic well-orders are equal there. Here the quotient `Omega` forgets the well-orders,
and the lift is the missing datum.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

variable [Truth]

universe i v

/-- The pullback of a well-order along an injective map. -/
def WO.pull {α : Type v} {β : Type i} (o : WO β) (e : α → β) (he : ∀ a b, e a = e b → a = b) :
    WO α where
  lt a b := o.lt (e a) (e b)
  lt_closed _ _ := inferInstance
  wf := o.wf.inv e
  trans h1 h2 := o.trans h1 h2
  tri a b := by
    jcases o.tri (e a) (e b) with h | h | h
    · exact ret (Or.inl h)
    · exact ret (Or.inr (Or.inl (he _ _ h)))
    · exact ret (Or.inr (Or.inr h))

/-- The least element of a nonempty predicate on a well-order, by unique choice. -/
def WO.pick {α : Type v} [Complete α] (o : WO α) (P : α → Prop) [∀ x, Closed (P x)] (h : J (∃ x, P x)) :
    {x // P x ∧ ∀ y, P y → o.lt y x → J False} :=
  have hS : ∀ x, Closed (P x ∧ ∀ y, P y → o.lt y x → J False) := fun _ => inferInstance
  ⟨Complete.the _ hS (exists_min o.lt o.wf P h) (fun a b ha hb => by
    jcases o.tri a b with h1 | h1 | h1
    · exact absurd' (hb.2 _ ha.1 h1)
    · exact h1
    · exact absurd' (ha.2 _ hb.1 h1)), Complete.the_spec _ hS _ _⟩

namespace Omega

variable [HasUC.{i + 1}]

/-- The non-strict order of `Ω_i`. -/
def le (x y : Omega.{i}) : Prop := J (lt x y ∨ x = y)

instance (x y : Omega.{i}) : Closed (le x y) := inferInstanceAs (Closed (J _))

/-- `f` is bounded in `Ω_i`. -/
def Bounded {A : Type v} (f : A → Omega.{i}) : Prop := J (∃ β, ∀ a, lt (f a) β)

/-- `f` lifts to a family of well-orders. -/
def Lifts {A : Type v} (f : A → Omega.{i}) : Prop := J (∃ g : A → WellOrderType.{i}, ∀ a, mk (g a) = f a)

/-- **Regularity of `Ω_i`**: every map from a type in `Type i` to `Ω_i` is bounded. -/
def Regular : Prop := ∀ (A : Type i) (f : A → Omega.{i}), Bounded f

theorem irrefl (x : Omega.{i}) : lt x x → J False := fun h =>
  not_lt_self_of_strictMono lt lt_wf id (fun _ _ h => h) x h

theorem lt_mk_iff (z : Omega.{i}) (A : WellOrderType.{i}) : lt z (mk A) ↔ J (∃ a, z = mk (A.seg a)) := by
  constructor
  · intro h
    jobtain ⟨C, rfl⟩ := mk_surj z
    jobtain ⟨a, ⟨f⟩⟩ := (lt_mk _ _).1 h
    exact ret ⟨a, sound f⟩
  · intro h
    jobtain ⟨a, rfl⟩ := h
    exact seg_lt A a

theorem seg_mono (A : WellOrderType.{i}) {a b : A.carrier} (h : A.wo.lt a b) :
    lt (mk (A.seg a)) (mk (A.seg b)) := (lt_mk _ _).2 (ret ⟨⟨a, h⟩, ⟨(WellOrderType.segSeg A b ⟨a, h⟩).symm⟩⟩)

theorem seg_inj (A : WellOrderType.{i}) {a b : A.carrier} (h : mk (A.seg a) = mk (A.seg b)) : a = b := by
  jcases A.wo.tri a b with h1 | h1 | h1
  · have h2 := seg_mono A h1
    rw [h] at h2
    exact absurd' (irrefl _ h2)
  · exact h1
  · have h2 := seg_mono A h1
    rw [h] at h2
    exact absurd' (irrefl _ h2)

/-- Ordinals with the same predecessors are equal. -/
theorem ext_lt {x y : Omega.{i}} (h : ∀ z, lt z x ↔ lt z y) : x = y := by
  jcases lt_tri x y with h1 | h1 | h1
  · exact absurd' (irrefl x ((h x).2 h1))
  · exact h1
  · exact absurd' (irrefl y ((h y).1 h1))

theorem le_of_not_lt {x y : Omega.{i}} (h : lt x y → J False) : le y x := by
  jcases lt_tri x y with h1 | h1 | h1
  · exact absurd' (h h1)
  · exact ret (Or.inr h1.symm)
  · exact ret (Or.inl h1)

theorem lt_of_le_of_lt {x y z : Omega.{i}} (h : le x y) (h' : lt y z) : lt x z := by
  jcases h with h | rfl
  · exact lt_trans h h'
  · exact h'

/-- The value of `e` on the completed quotient of `X` by equality of values. -/
def qval {X : Type i} (e : X → Omega.{i}) : Completion (Quot (fun x y : X => e x = e y)) → Omega.{i} :=
  Completion.ext (Quot.lift e fun _ _ h => h)

theorem qval_unit {X : Type i} (e : X → Omega.{i}) (x : X) : qval e (Completion.unit (Quot.mk _ x)) = e x :=
  Completion.ext_unit _ _

/-- **A small family of ordinals, as a well-order**: `X` modulo equality of values, completed. -/
def ofSmall {X : Type i} (e : X → Omega.{i}) : WellOrderType.{i} :=
  ⟨Completion (Quot (fun x y : X => e x = e y)), inferInstance, wo.pull (qval e) (by
    intro a b
    jobtain ⟨a, rfl⟩ := Completion.exists_unit a
    jobtain ⟨b, rfl⟩ := Completion.exists_unit b
    induction a using Quot.ind with
    | mk a =>
      induction b using Quot.ind with
      | mk b =>
        rw [qval_unit, qval_unit]
        exact fun h => congrArg Completion.unit (Quot.sound h))⟩

theorem ofSmall_surj {X : Type i} (e : X → Omega.{i}) (q : (ofSmall e).carrier) :
    J (∃ x, q = Completion.unit (Quot.mk _ x)) := by
  jobtain ⟨a, rfl⟩ := Completion.exists_unit q
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  exact ret ⟨x, rfl⟩

/-- **When the range is downward closed, `ofSmall e` has the values of `e` as predecessors.** -/
theorem lt_ofSmall {X : Type i} (e : X → Omega.{i})
    (hd : ∀ x z, lt z (e x) → J (∃ y, e y = z)) (z : Omega.{i}) :
    lt z (mk (ofSmall e)) ↔ J (∃ x, e x = z) := by
  have key : ∀ y, ∀ q : (ofSmall e).carrier, qval e q = y →
      mk ((ofSmall e).seg q) = y := by
    intro y
    refine lt_wf.induction (C := fun y => ∀ q : (ofSmall e).carrier, qval e q = y →
      mk ((ofSmall e).seg q) = y) y ?_
    · intro y ih
      intro q hq
      apply ext_lt
      intro z
      constructor
      · intro h
        jobtain ⟨p, rfl⟩ := (lt_mk_iff _ _).1 h
        have hp : lt (qval e p.1) y := by
          rw [← hq]
          exact p.2
        rw [sound (WellOrderType.segSeg _ q p), ih _ hp p.1 rfl]
        exact hp
      · intro h
        have hz : J (∃ p : (ofSmall e).carrier, qval e p = z) := by
          jobtain ⟨x, rfl⟩ := ofSmall_surj e q
          jobtain ⟨w, hw⟩ := hd x z (by
            rw [← hq, qval_unit] at h
            exact h)
          exact ret ⟨Completion.unit (Quot.mk _ w), (qval_unit e w).trans hw⟩
        jobtain ⟨p, hp⟩ := hz
        have hpq : (ofSmall e).wo.lt p q := by
          change lt (qval e p) (qval e q)
          rw [hp, hq]
          exact h
        rw [← ih z h p hp]
        exact (lt_mk_iff _ _).2 (ret ⟨⟨p, hpq⟩, (sound (WellOrderType.segSeg _ q ⟨p, hpq⟩)).symm⟩)
  rw [lt_mk_iff]
  constructor
  · intro h
    jobtain ⟨q, rfl⟩ := h
    rw [key _ q rfl]
    jobtain ⟨x, rfl⟩ := ofSmall_surj e q
    exact ret ⟨x, (qval_unit e x).symm⟩
  · intro h
    jobtain ⟨x, rfl⟩ := h
    exact ret ⟨Completion.unit (Quot.mk _ x), (key _ (Completion.unit (Quot.mk _ x)) (qval_unit e x)).symm⟩

/-- The ordinals at most some `g a`, indexed by a type in `Type i`. -/
def ssupVal {A : Type i} (g : A → WellOrderType.{i}) : (Σ a, Option (g a).carrier) → Omega.{i}
  | ⟨a, none⟩ => mk (g a)
  | ⟨a, some x⟩ => mk ((g a).seg x)

/-- **The strict supremum of a family of well-orders**, a well-order in the same universe. -/
def ssup {A : Type i} (g : A → WellOrderType.{i}) : WellOrderType.{i} := ofSmall (ssupVal g)

theorem lt_ssup {A : Type i} (g : A → WellOrderType.{i}) (z : Omega.{i}) :
    lt z (mk (ssup g)) ↔ J (∃ a, le z (mk (g a))) := by
  have hv : ∀ z, J (∃ x, ssupVal g x = z) ↔ J (∃ a, le z (mk (g a))) := by
    intro z
    constructor
    · intro h
      jobtain ⟨⟨a, x⟩, rfl⟩ := h
      cases x with
      | none => exact ret ⟨a, ret (Or.inr rfl)⟩
      | some x => exact ret ⟨a, ret (Or.inl (seg_lt _ _))⟩
    · intro h
      jobtain ⟨a, h⟩ := h
      jcases h with h | rfl
      · jobtain ⟨x, rfl⟩ := (lt_mk_iff _ _).1 h
        exact ret ⟨⟨a, some x⟩, rfl⟩
      · exact ret ⟨⟨a, none⟩, rfl⟩
  refine (lt_ofSmall (ssupVal g) ?_ z).trans (hv z)
  intro x z hz
  jobtain ⟨a, ha⟩ := (hv _).1 (ret ⟨x, rfl⟩)
  refine (hv z).2 (ret ⟨a, ?_⟩)
  jcases ha with ha | ha
  · exact ret (Or.inl (lt_trans hz ha))
  · rw [ha] at hz
    exact ret (Or.inl hz)

/-- **`Ω_i` has no last element.** -/
theorem exists_gt (x : Omega.{i}) : J (∃ y, lt x y) := by
  jobtain ⟨A, rfl⟩ := mk_surj x
  exact ret ⟨mk (ssup fun _ : PUnit.{i + 1} => A), (lt_ssup _ _).2 (ret ⟨⟨⟩, ret (Or.inr rfl)⟩)⟩

/-- A map that lifts is bounded. -/
theorem bounded_of_lifts {A : Type i} {f : A → Omega.{i}} (h : Lifts f) : Bounded f := by
  refine map ?_ h
  rintro ⟨g, hg⟩
  exact ⟨mk (ssup g), fun a => (lt_ssup _ _).2 (ret ⟨a, ret (Or.inr (hg a).symm)⟩)⟩

/-- For `z < [B]`, the element of `B` whose initial segment has the order type `z`, by unique choice. -/
def segOf (B : WellOrderType.{i}) (z : Omega.{i}) (h : lt z (mk B)) : {b : B.carrier // z = mk (B.seg b)} :=
  ⟨Complete.the (fun b => z = mk (B.seg b)) (fun _ => inferInstance) ((lt_mk_iff z B).1 h)
    (fun _ _ ha hb => seg_inj B (ha.symm.trans hb)), Complete.the_spec (fun b => z = mk (B.seg b)) _ _ _⟩

/-- A bounded map lifts, for a domain in any universe. -/
theorem lifts_of_bounded {A : Type v} {f : A → Omega.{i}} (h : Bounded f) : Lifts f := by
  refine bind h ?_
  rintro ⟨β, hβ⟩
  refine map ?_ (mk_surj β)
  rintro ⟨B, rfl⟩
  exact ⟨fun a => B.seg (segOf B (f a) (hβ a)).1, fun a => (segOf B (f a) (hβ a)).2.symm⟩

/-- **Boundedness is liftability.** -/
theorem bounded_iff_lifts {A : Type i} (f : A → Omega.{i}) : Bounded f ↔ Lifts f :=
  ⟨lifts_of_bounded, bounded_of_lifts⟩

/-- **Regularity of `Ω_i` says that every map from a type in `Type i` to `Ω_i` lifts along `Omega.mk`.** -/
theorem regular_iff_lifts :
    Regular.{i} ↔ ∀ (A : Type i) (f : A → Omega.{i}), Lifts f :=
  ⟨fun h A f => (bounded_iff_lifts f).1 (h A f),
    fun h A f => (bounded_iff_lifts f).2 (h A f)⟩

/-- A section of `Omega.mk` gives the regularity of `Ω_i`. -/
theorem regular_of_section (s : ∀ x : Omega.{i}, {A : WellOrderType.{i} // mk A = x}) : Regular.{i} :=
  fun _ f => bounded_of_lifts (ret ⟨fun a => (s (f a)).1, fun a => (s (f a)).2⟩)

end Omega

end Constructible.Modal
