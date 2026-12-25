/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.ClosedStage.OrderType

/-!
# Suprema of families of well-orders

`Omega.{i}` is the type of order types of well-orders in `Type i`. The statement `Omega.Regular` says
that every map from a type in `Type i` to `Omega.{i}` is bounded.

* `Omega.ofSmall`: a small family of ordinals with downward closed range is the set of predecessors
  of an ordinal, given as a well-order (data, no choice);
* `Omega.ssup`: the strict supremum of a family of well-orders, as a well-order;
* `Omega.bounded_of_lifts`: a map that lifts along `Omega.mk : WellOrderType → Ω_i` is bounded;
* `Omega.regular_of_section`: a section of `Omega.mk` gives `Omega.Regular`;
* `Omega.exists_gt`: `Ω_i` has no last element.

`Constructible.Modal.OrderSupremum` has the same notions relative to a modality, for complete types.

Counterpart: the supremum of a set of ordinals (Kunen, *Set Theory*, I.7); in homotopy type theory
the type of ordinals of a universe has suprema of small families without choice (HoTT book, 10.3),
because isomorphic well-orders are equal there. Here the quotient `Omega` forgets the well-orders,
and the lift is the missing datum.
-/

namespace Constructible.Hierarchy

universe i v

/-- The pullback of a well-order along an injective map. -/
def WO.pull {α : Type v} {β : Type i} (o : WO β) (e : α → β) (he : ∀ a b, e a = e b → a = b) :
    WO α where
  lt a b := o.lt (e a) (e b)
  wf := InvImage.wf e o.wf
  trans h1 h2 := o.trans h1 h2
  tri a b := by
    rcases o.tri (e a) (e b) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (he _ _ h))
    · exact Or.inr (Or.inr h)

/-- The least element of a nonempty predicate on a well-order, by unique choice. -/
def WO.pick {α : Type v} (o : WO α) (em : ∀ p : Prop, p ∨ ¬ p)
    (uc : ∀ α : Type v, Subsingleton α → Nonempty α → α) (P : α → Prop) (h : ∃ x, P x) :
    {x // P x ∧ ∀ y, P y → ¬ o.lt y x} :=
  uc _ ⟨fun a b => Subtype.ext (by
    rcases o.tri a.1 b.1 with h1 | h1 | h1
    · exact absurd h1 (b.2.2 _ a.2.1)
    · exact h1
    · exact absurd h1 (a.2.2 _ b.2.1))⟩
    (let ⟨x, hx, hm⟩ := exists_min em o.lt o.wf P h; ⟨⟨x, hx, hm⟩⟩)

namespace Omega

/-- The non-strict order of `Ω_i`. -/
def le (x y : Omega.{i}) : Prop := lt x y ∨ x = y

/-- `f` is bounded in `Ω_i`. -/
def Bounded {A : Type v} (f : A → Omega.{i}) : Prop := ∃ β, ∀ a, lt (f a) β

/-- `f` lifts to a family of well-orders. -/
def Lifts {A : Type v} (f : A → Omega.{i}) : Prop := ∃ g : A → WellOrderType.{i}, ∀ a, mk (g a) = f a

/-- **Regularity of `Ω_i`**: every map from a type in `Type i` to `Ω_i` is bounded. -/
def Regular : Prop := ∀ (A : Type i) (f : A → Omega.{i}), Bounded f

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type i, Subsingleton α → Nonempty α → α)

theorem irrefl (x : Omega.{i}) : ¬ lt x x := fun h =>
  not_lt_self_of_strictMono lt lt_wf id (fun _ _ h => h) x h

theorem lt_mk_iff (z : Omega.{i}) (A : WellOrderType.{i}) : lt z (mk A) ↔ ∃ a, z = mk (A.seg a) := by
  constructor
  · intro h
    obtain ⟨C, rfl⟩ := mk_surj z
    obtain ⟨a, ⟨f⟩⟩ := h
    exact ⟨a, sound f⟩
  · rintro ⟨a, rfl⟩
    exact seg_lt A a

theorem seg_mono (A : WellOrderType.{i}) {a b : A.carrier} (h : A.wo.lt a b) :
    lt (mk (A.seg a)) (mk (A.seg b)) := ⟨⟨a, h⟩, ⟨(WellOrderType.segSeg A b ⟨a, h⟩).symm⟩⟩

theorem seg_inj (A : WellOrderType.{i}) {a b : A.carrier} (h : mk (A.seg a) = mk (A.seg b)) : a = b := by
  rcases A.wo.tri a b with h1 | h1 | h1
  · have h2 := seg_mono A h1
    rw [h] at h2
    exact absurd h2 (irrefl _)
  · exact h1
  · have h2 := seg_mono A h1
    rw [h] at h2
    exact absurd h2 (irrefl _)

include em uc in
/-- Ordinals with the same predecessors are equal. -/
theorem ext_lt {x y : Omega.{i}} (h : ∀ z, lt z x ↔ lt z y) : x = y := by
  rcases lt_tri em uc x y with h1 | h1 | h1
  · exact absurd ((h x).2 h1) (irrefl x)
  · exact h1
  · exact absurd ((h y).1 h1) (irrefl y)

include em uc in
theorem le_of_not_lt {x y : Omega.{i}} (h : ¬ lt x y) : le y x := by
  rcases lt_tri em uc x y with h1 | h1 | h1
  · exact absurd h1 h
  · exact Or.inr h1.symm
  · exact Or.inl h1

theorem lt_of_le_of_lt {x y z : Omega.{i}} (h : le x y) (h' : lt y z) : lt x z := by
  rcases h with h | rfl
  · exact lt_trans h h'
  · exact h'

/-- The value of `e` on the quotient of `X` by equality of values. -/
def qval {X : Type i} (e : X → Omega.{i}) : Quot (fun x y : X => e x = e y) → Omega.{i} :=
  Quot.lift e fun _ _ h => h

/-- **A small family of ordinals, as a well-order**: `X` modulo equality of values. -/
def ofSmall {X : Type i} (e : X → Omega.{i}) : WellOrderType.{i} :=
  ⟨Quot (fun x y : X => e x = e y), (wo em uc).pull (qval e) (by
    intro a b
    induction a using Quot.ind with
    | mk a =>
      induction b using Quot.ind with
      | mk b => exact fun h => Quot.sound h)⟩

/-- **When the range is downward closed, `ofSmall e` has the values of `e` as predecessors.** -/
theorem lt_ofSmall {X : Type i} (e : X → Omega.{i})
    (hd : ∀ x z, lt z (e x) → ∃ y, e y = z) (z : Omega.{i}) :
    lt z (mk (ofSmall em uc e)) ↔ ∃ x, e x = z := by
  have key : ∀ y, ∀ q : (ofSmall em uc e).carrier, qval e q = y →
      mk ((ofSmall em uc e).seg q) = y := by
    intro y
    induction y using wfInduction lt_wf with
    | _ y ih =>
      intro q hq
      apply ext_lt em uc
      intro z
      constructor
      · intro h
        obtain ⟨p, rfl⟩ := (lt_mk_iff _ _).1 h
        have hp : lt (qval e p.1) y := by
          rw [← hq]
          exact p.2
        rw [sound (WellOrderType.segSeg _ q p), ih _ hp p.1 rfl]
        exact hp
      · intro h
        have hz : ∃ p : (ofSmall em uc e).carrier, qval e p = z := by
          obtain ⟨x, rfl⟩ := Quot.exists_rep q
          obtain ⟨w, hw⟩ := hd x z (by
            rw [← hq] at h
            exact h)
          exact ⟨Quot.mk _ w, hw⟩
        obtain ⟨p, hp⟩ := hz
        have hpq : (ofSmall em uc e).wo.lt p q := by
          change lt (qval e p) (qval e q)
          rw [hp, hq]
          exact h
        rw [← ih z h p hp]
        exact (lt_mk_iff _ _).2 ⟨⟨p, hpq⟩, (sound (WellOrderType.segSeg _ q ⟨p, hpq⟩)).symm⟩
  rw [lt_mk_iff]
  constructor
  · rintro ⟨q, rfl⟩
    rw [key _ q rfl]
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Quot.mk _ x, (key _ (Quot.mk _ x) rfl).symm⟩

/-- The ordinals at most some `g a`, indexed by a type in `Type i`. -/
def ssupVal {A : Type i} (g : A → WellOrderType.{i}) : (Σ a, Option (g a).carrier) → Omega.{i}
  | ⟨a, none⟩ => mk (g a)
  | ⟨a, some x⟩ => mk ((g a).seg x)

/-- **The strict supremum of a family of well-orders**, a well-order in the same universe. -/
def ssup {A : Type i} (g : A → WellOrderType.{i}) : WellOrderType.{i} := ofSmall em uc (ssupVal g)

theorem lt_ssup {A : Type i} (g : A → WellOrderType.{i}) (z : Omega.{i}) :
    lt z (mk (ssup em uc g)) ↔ ∃ a, le z (mk (g a)) := by
  have hv : ∀ z, (∃ x, ssupVal g x = z) ↔ ∃ a, le z (mk (g a)) := by
    intro z
    constructor
    · rintro ⟨⟨a, x⟩, rfl⟩
      cases x with
      | none => exact ⟨a, Or.inr rfl⟩
      | some x => exact ⟨a, Or.inl (seg_lt _ _)⟩
    · rintro ⟨a, h | rfl⟩
      · obtain ⟨x, rfl⟩ := (lt_mk_iff _ _).1 h
        exact ⟨⟨a, some x⟩, rfl⟩
      · exact ⟨⟨a, none⟩, rfl⟩
  refine (lt_ofSmall em uc (ssupVal g) ?_ z).trans (hv z)
  intro x z hz
  obtain ⟨a, ha⟩ := (hv _).1 ⟨x, rfl⟩
  refine (hv z).2 ⟨a, ?_⟩
  rcases ha with ha | ha
  · exact Or.inl (lt_trans hz ha)
  · rw [ha] at hz
    exact Or.inl hz

include em uc in
/-- **`Ω_i` has no last element.** -/
theorem exists_gt (x : Omega.{i}) : ∃ y, lt x y := by
  obtain ⟨A, rfl⟩ := mk_surj x
  exact ⟨mk (ssup em uc fun _ : PUnit.{i + 1} => A), (lt_ssup em uc _ _).2 ⟨⟨⟩, Or.inr rfl⟩⟩

include em uc in
/-- A map that lifts is bounded. -/
theorem bounded_of_lifts {A : Type i} {f : A → Omega.{i}} (h : Lifts f) : Bounded f := by
  obtain ⟨g, hg⟩ := h
  exact ⟨mk (ssup em uc g), fun a => (lt_ssup em uc _ _).2 ⟨a, Or.inr (hg a).symm⟩⟩

/-- The initial segment of `B` of the order type `z < [B]`, by unique choice. -/
def segOf (B : WellOrderType.{i}) (z : Omega.{i}) (h : lt z (mk B)) : {b : B.carrier // z = mk (B.seg b)} :=
  uc _ ⟨fun a b => Subtype.ext (seg_inj B (a.2.symm.trans b.2))⟩
    (let ⟨b, hb⟩ := (lt_mk_iff z B).1 h; ⟨⟨b, hb⟩⟩)

include em uc in
/-- A section of `Omega.mk` gives the regularity of `Ω_i`. -/
theorem regular_of_section (s : ∀ x : Omega.{i}, {A : WellOrderType.{i} // mk A = x}) : Regular.{i} :=
  fun _ f => bounded_of_lifts em uc ⟨fun a => (s (f a)).1, fun a => (s (f a)).2⟩

end Omega

end Constructible.Hierarchy
