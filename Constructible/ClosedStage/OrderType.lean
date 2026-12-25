/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Imports
import Constructible.Order

/-!
# The well-order of the well-orders of a universe

`WellOrderType` is a type in `Type i` with a well-order (`WO`), `WellOrderType.Iso` an order
isomorphism, and `Omega.{i}` the type of well-orders in `Type i` modulo isomorphism (in
`Type (i+1)`), ordered by `Omega.lt`: `[A] < [B]` iff `A` is isomorphic to a proper initial segment
of `B`.

* `Omega.lt_wf`, `Omega.lt_trans` (no hypotheses), `Omega.lt_tri` (comparability of
  well-orders, by excluded middle `em`, with the comparison map given by unique choice `uc` at the
  level `i`);
* `Omega.wo`: so `Omega.{i}` is a well-order; it plays the role of the least ordinal that is not
  the order type of a well-order in `Type i`.

`Constructible.Modal.BuraliForti` has the same notions relative to a modality, for complete types.

Counterpart: Burali-Forti (1897); the comparability of well-orders and the rigidity lemma in the
form of Kunen, *Set Theory*, I.6–I.7; Devlin, *Constructibility*, I.6. Mathlib's `Ordinal` uses
`Classical.choice`; here `em` and `uc` are hypotheses.
-/

namespace Constructible.Hierarchy

universe i v

/-- A strictly monotone self-map of a well-founded relation never goes strictly down. -/
theorem not_lt_self_of_strictMono {α : Sort v} (r : α → α → Prop) (hwf : WellFounded r)
    (f : α → α) (hf : ∀ x y, r x y → r (f x) (f y)) : ∀ x, ¬ r (f x) x := by
  intro x
  induction x using wfInduction hwf with
  | _ x ih =>
    intro h
    exact ih (f x) h (hf _ _ h)

namespace WO

variable {α : Type i}

/-- The restriction of a well-order to a subtype. -/
def restrict (o : WO α) (P : α → Prop) : WO {x // P x} where
  lt a b := o.lt a.1 b.1
  wf := InvImage.wf Subtype.val o.wf
  trans h1 h2 := o.trans h1 h2
  tri a b := by
    rcases o.tri a.1 b.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)

end WO

/-- A well-order in `Type i`. -/
structure WellOrderType : Type (i + 1) where
  /-- The carrier. -/
  carrier : Type i
  /-- The well-order. -/
  wo : WO carrier

namespace WellOrderType

/-- An order isomorphism. -/
structure Iso (A B : WellOrderType.{i}) : Type i where
  /-- The bijection. -/
  toEquiv : A.carrier ≃ B.carrier
  /-- It preserves and reflects the order. -/
  map_lt : ∀ a b, A.wo.lt a b ↔ B.wo.lt (toEquiv a) (toEquiv b)

variable {A B C : WellOrderType.{i}}

def Iso.refl (A : WellOrderType.{i}) : Iso A A := ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

def Iso.symm (f : Iso A B) : Iso B A :=
  ⟨f.toEquiv.symm, fun a b => by
    rw [f.map_lt, f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply]⟩

def Iso.trans (f : Iso A B) (g : Iso B C) : Iso A C :=
  ⟨f.toEquiv.trans g.toEquiv, fun a b => (f.map_lt a b).trans (g.map_lt _ _)⟩

/-- The sub-order on a predicate. -/
def sub (A : WellOrderType.{i}) (P : A.carrier → Prop) : WellOrderType.{i} :=
  ⟨{x // P x}, A.wo.restrict P⟩

/-- The initial segment below `a`. -/
def seg (A : WellOrderType.{i}) (a : A.carrier) : WellOrderType.{i} := A.sub (fun x => A.wo.lt x a)

/-- `A` is isomorphic to its sub-order on `True`. -/
def isoSubTrue (A : WellOrderType.{i}) : Iso A (A.sub fun _ => True) where
  toEquiv := ⟨fun a => ⟨a, trivial⟩, fun a => a.1, fun _ => rfl, fun _ => rfl⟩
  map_lt _ _ := Iff.rfl

/-- An isomorphism restricts to the initial segments. -/
def Iso.seg (f : Iso A B) (a : A.carrier) : Iso (A.seg a) (B.seg (f.toEquiv a)) where
  toEquiv :=
    { toFun := fun x => ⟨f.toEquiv x.1, (f.map_lt x.1 a).1 x.2⟩
      invFun := fun y => ⟨f.toEquiv.symm y.1, by
        have h := y.2
        rw [← f.toEquiv.right_inv y.1] at h
        exact (f.map_lt _ a).2 h⟩
      left_inv := fun x => Subtype.ext (f.toEquiv.left_inv x.1)
      right_inv := fun y => Subtype.ext (f.toEquiv.right_inv y.1) }
  map_lt x y := f.map_lt x.1 y.1

/-- The segment of a segment. -/
def segSeg (A : WellOrderType.{i}) (a : A.carrier) (x : (A.seg a).carrier) :
    Iso ((A.seg a).seg x) (A.seg x.1) where
  toEquiv :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun z => ⟨⟨z.1, A.wo.trans z.2 x.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_lt _ _ := Iff.rfl

/-- **Rigidity**: a well-order is not isomorphic to one of its initial segments. -/
theorem not_iso_seg (A : WellOrderType.{i}) (a : A.carrier) : ¬ Nonempty (Iso A (A.seg a)) := by
  rintro ⟨f⟩
  have := not_lt_self_of_strictMono A.wo.lt A.wo.wf (fun x => (f.toEquiv x).1)
    (fun x y h => (f.map_lt x y).1 h) a
  exact this (f.toEquiv a).2

/-- Isomorphic initial segments are equal. -/
theorem eq_of_iso_seg (A : WellOrderType.{i}) {a a' : A.carrier} (f : Iso (A.seg a) (A.seg a')) :
    a = a' := by
  rcases A.wo.tri a a' with h | h | h
  · exact absurd ⟨f.symm.trans ((segSeg A a' ⟨a, h⟩).symm)⟩ (not_iso_seg (A.seg a') ⟨a, h⟩)
  · exact h
  · exact absurd ⟨f.trans ((segSeg A a ⟨a', h⟩).symm)⟩ (not_iso_seg (A.seg a) ⟨a', h⟩)

end WellOrderType

/-! ## `Ω_i` -/

/-- **`Ω_i`**: well-orders in `Type i` modulo isomorphism. -/
def Omega : Type (i + 1) := Quot (fun A B : WellOrderType.{i} => Nonempty (WellOrderType.Iso A B))

namespace Omega

/-- The class of a well-order. -/
def mk (A : WellOrderType.{i}) : Omega.{i} := Quot.mk _ A

theorem sound {A B : WellOrderType.{i}} (f : WellOrderType.Iso A B) : mk A = mk B := Quot.sound ⟨f⟩

/-- `A` is isomorphic to a proper initial segment of `B`. -/
def LtW (A B : WellOrderType.{i}) : Prop := ∃ b, Nonempty (WellOrderType.Iso A (B.seg b))

theorem ltW_congr {A A' B B' : WellOrderType.{i}} (f : WellOrderType.Iso A A')
    (g : WellOrderType.Iso B B') : LtW A B → LtW A' B' := by
  rintro ⟨b, ⟨h⟩⟩
  exact ⟨g.toEquiv b, ⟨f.symm.trans (h.trans (g.seg b))⟩⟩

/-- The order of `Ω_i`. -/
def lt : Omega.{i} → Omega.{i} → Prop :=
  Quot.lift (fun A => Quot.lift (fun B => LtW A B) (by
    intro B B' ⟨g⟩
    exact propext ⟨ltW_congr (WellOrderType.Iso.refl A) g,
      ltW_congr (WellOrderType.Iso.refl A) g.symm⟩)) (by
    intro A A' ⟨f⟩
    funext y
    induction y using Quot.ind with
    | mk B =>
      exact propext ⟨ltW_congr f (WellOrderType.Iso.refl B),
        ltW_congr f.symm (WellOrderType.Iso.refl B)⟩)

theorem mk_surj (x : Omega.{i}) : ∃ A, mk A = x := Quot.exists_rep x

/-- An initial segment is smaller. -/
theorem seg_lt (A : WellOrderType.{i}) (a : A.carrier) : lt (mk (A.seg a)) (mk A) :=
  ⟨a, ⟨WellOrderType.Iso.refl _⟩⟩

/-- **`Ω_i` is well founded.** -/
theorem lt_wf : WellFounded (lt.{i}) := by
  have segAcc : ∀ (A : WellOrderType.{i}) (a : A.carrier), Acc lt (mk (A.seg a)) := by
    intro A a
    induction a using wfInduction A.wo.wf with
    | _ a ih =>
      constructor
      intro y hy
      obtain ⟨C, rfl⟩ := mk_surj y
      obtain ⟨b, ⟨h⟩⟩ := hy
      rw [sound (h.trans (WellOrderType.segSeg A a b))]
      exact ih b.1 b.2
  constructor
  intro x
  obtain ⟨A, rfl⟩ := mk_surj x
  constructor
  intro y hy
  obtain ⟨C, rfl⟩ := mk_surj y
  obtain ⟨b, ⟨h⟩⟩ := hy
  rw [sound h]
  exact segAcc A b

/-- **`Ω_i` is transitive.** -/
theorem lt_trans {x y z : Omega.{i}} (h1 : lt x y) (h2 : lt y z) : lt x z := by
  obtain ⟨A, rfl⟩ := mk_surj x
  obtain ⟨B, rfl⟩ := mk_surj y
  obtain ⟨C, rfl⟩ := mk_surj z
  obtain ⟨b, ⟨f⟩⟩ := h1
  obtain ⟨c, ⟨g⟩⟩ := h2
  exact ⟨(g.toEquiv b).1, ⟨f.trans ((g.seg b).trans (WellOrderType.segSeg C c _))⟩⟩

end Omega

/-! ## Comparability of well-orders -/

namespace WellOrderType

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type i, Subsingleton α → Nonempty α → α)

/-- The comparison relation: isomorphic initial segments. -/
def R (A B : WellOrderType.{i}) (a : A.carrier) (b : B.carrier) : Prop :=
  Nonempty (Iso (A.seg a) (B.seg b))

variable {A B : WellOrderType.{i}}

theorem R_symm {a : A.carrier} {b : B.carrier} (h : R A B a b) : R B A b a :=
  let ⟨f⟩ := h; ⟨f.symm⟩

theorem R_func {a : A.carrier} {b b' : B.carrier} (h : R A B a b) (h' : R A B a b') : b = b' :=
  let ⟨f⟩ := h; let ⟨g⟩ := h'; B.eq_of_iso_seg (f.symm.trans g)

theorem R_inj {a a' : A.carrier} {b : B.carrier} (h : R A B a b) (h' : R A B a' b) : a = a' :=
  let ⟨f⟩ := h; let ⟨g⟩ := h'; A.eq_of_iso_seg (f.trans g.symm)

theorem R_down {a a' : A.carrier} {b : B.carrier} (h : R A B a b) (ha : A.wo.lt a' a) :
    ∃ b', B.wo.lt b' b ∧ R A B a' b' := by
  obtain ⟨f⟩ := h
  refine ⟨(f.toEquiv ⟨a', ha⟩).1, (f.toEquiv ⟨a', ha⟩).2, ⟨?_⟩⟩
  exact ((segSeg A a ⟨a', ha⟩).symm.trans (f.seg ⟨a', ha⟩)).trans (segSeg B b _)

theorem R_mono {a a' : A.carrier} {b b' : B.carrier} (h : R A B a b) (h' : R A B a' b')
    (ha : A.wo.lt a' a) : B.wo.lt b' b := by
  obtain ⟨b'', hb'', h''⟩ := R_down h ha
  rw [R_func h' h'']
  exact hb''

section IsoOfR

variable (P : A.carrier → Prop) (Q : B.carrier → Prop)
  (hP : ∀ a, P a ↔ ∃ b, R A B a b) (hQ : ∀ b, Q b ↔ ∃ a, R A B a b)

/-- The `R`-image of an element of the domain (by unique choice). -/
def image (a : {x // P x}) : B.carrier :=
  (uc {b : B.carrier // R A B a.1 b} ⟨fun x y => Subtype.ext (R_func x.2 y.2)⟩
    (let ⟨b, hb⟩ := (hP a.1).1 a.2; ⟨⟨b, hb⟩⟩)).1

theorem image_spec (a : {x // P x}) : R A B a.1 (image uc P hP a) :=
  (uc {b : B.carrier // R A B a.1 b} ⟨fun x y => Subtype.ext (R_func x.2 y.2)⟩
    (let ⟨b, hb⟩ := (hP a.1).1 a.2; ⟨⟨b, hb⟩⟩)).2

/-- The `R`-preimage of an element of the range (by unique choice). -/
def preimage (b : {y // Q y}) : A.carrier :=
  (uc {a : A.carrier // R A B a b.1} ⟨fun x y => Subtype.ext (R_inj x.2 y.2)⟩
    (let ⟨a, ha⟩ := (hQ b.1).1 b.2; ⟨⟨a, ha⟩⟩)).1

theorem preimage_spec (b : {y // Q y}) : R A B (preimage uc Q hQ b) b.1 :=
  (uc {a : A.carrier // R A B a b.1} ⟨fun x y => Subtype.ext (R_inj x.2 y.2)⟩
    (let ⟨a, ha⟩ := (hQ b.1).1 b.2; ⟨⟨a, ha⟩⟩)).2

/-- A bijection between sub-orders given by `R`. -/
def isoOfR : Iso (A.sub P) (B.sub Q) where
  toEquiv :=
    { toFun := fun a => ⟨image uc P hP a, (hQ _).2 ⟨a.1, image_spec uc P hP a⟩⟩
      invFun := fun b => ⟨preimage uc Q hQ b, (hP _).2 ⟨b.1, preimage_spec uc Q hQ b⟩⟩
      left_inv := fun a => Subtype.ext (R_inj (preimage_spec uc Q hQ _) (image_spec uc P hP a))
      right_inv := fun b => Subtype.ext (R_func (image_spec uc P hP _) (preimage_spec uc Q hQ b)) }
  map_lt a a' := by
    change A.wo.lt a.1 a'.1 ↔ B.wo.lt (image uc P hP a) (image uc P hP a')
    constructor
    · intro h
      exact R_mono (A := A) (B := B) (image_spec uc P hP a') (image_spec uc P hP a) h
    · intro h
      exact R_mono (A := B) (B := A) (R_symm (image_spec uc P hP a'))
        (R_symm (image_spec uc P hP a)) h

end IsoOfR

include em in
/-- The domain of `R` is all of `A` or the initial segment below its least missing element. -/
theorem dom_cases (A B : WellOrderType.{i}) :
    (∀ a, ∃ b, R A B a b) ∨ ∃ a0, ∀ a, (∃ b, R A B a b) ↔ A.wo.lt a a0 := by
  rcases em (∀ a, ∃ b, R A B a b) with h | h
  · exact Or.inl h
  · right
    have hne : ∃ a, ¬ ∃ b, R A B a b := by
      rcases em (∃ a, ¬ ∃ b, R A B a b) with h' | h'
      · exact h'
      · exact absurd (fun a => by
          rcases em (∃ b, R A B a b) with h'' | h''
          · exact h''
          · exact absurd ⟨a, h''⟩ h') h
    obtain ⟨a0, ha0, hmin⟩ := exists_min em A.wo.lt A.wo.wf _ hne
    refine ⟨a0, fun a => ⟨?_, ?_⟩⟩
    · rintro ⟨b, hb⟩
      rcases A.wo.tri a a0 with h1 | rfl | h1
      · exact h1
      · exact absurd ⟨b, hb⟩ ha0
      · obtain ⟨b', _, hb'⟩ := R_down hb h1
        exact absurd ⟨b', hb'⟩ ha0
    · intro h1
      rcases em (∃ b, R A B a b) with h2 | h2
      · exact h2
      · exact absurd h1 (hmin a h2)

theorem ran_iff (A B : WellOrderType.{i}) (b : B.carrier) : (∃ a, R A B a b) ↔ ∃ a, R B A b a :=
  ⟨fun ⟨a, h⟩ => ⟨a, R_symm h⟩, fun ⟨a, h⟩ => ⟨a, R_symm h⟩⟩

include em uc in
/-- **Comparability of well-orders.** -/
theorem compare (A B : WellOrderType.{i}) :
    (∃ b, Nonempty (Iso A (B.seg b))) ∨ Nonempty (Iso A B) ∨
      (∃ a, Nonempty (Iso B (A.seg a))) := by
  rcases dom_cases em A B with hA | ⟨a0, ha0⟩ <;> rcases dom_cases em B A with hB | ⟨b0, hb0⟩
  · -- both full
    refine Or.inr (Or.inl ⟨(isoSubTrue A).trans ((isoOfR uc (fun _ => True) (fun _ => True)
      (fun a => ⟨fun _ => hA a, fun _ => trivial⟩)
      (fun b => ⟨fun _ => (ran_iff A B b).2 (hB b), fun _ => trivial⟩)).trans
        (isoSubTrue B).symm)⟩)
  · -- `A` full, the range is the segment below `b0`
    refine Or.inl ⟨b0, ⟨(isoSubTrue A).trans (isoOfR uc (fun _ => True) (fun b => B.wo.lt b b0)
      (fun a => ⟨fun _ => hA a, fun _ => trivial⟩)
      (fun b => ((ran_iff A B b).trans (hb0 b)).symm))⟩⟩
  · -- `B` full, the domain is the segment below `a0`
    refine Or.inr (Or.inr ⟨a0, ⟨(isoSubTrue B).trans ((isoOfR uc (fun a => A.wo.lt a a0)
      (fun _ => True) (fun a => (ha0 a).symm)
      (fun b => ⟨fun _ => (ran_iff A B b).2 (hB b), fun _ => trivial⟩)).symm)⟩⟩)
  · -- neither full: the segments below `a0` and `b0` are isomorphic, so `a0` is in the domain
    exfalso
    have f := isoOfR uc (fun a => A.wo.lt a a0) (fun b => B.wo.lt b b0) (fun a => (ha0 a).symm)
      (fun b => ((ran_iff A B b).trans (hb0 b)).symm)
    exact A.wo.irrefl a0 ((ha0 a0).1 ⟨b0, ⟨f⟩⟩)

end WellOrderType

namespace Omega

/-- **`Ω_i` is trichotomous** (by `em` and `uc`). -/
theorem lt_tri (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type i, Subsingleton α → Nonempty α → α)
    (x y : Omega.{i}) : lt x y ∨ x = y ∨ lt y x := by
  obtain ⟨A, rfl⟩ := mk_surj x
  obtain ⟨B, rfl⟩ := mk_surj y
  rcases WellOrderType.compare em uc A B with h | h' | h
  · exact Or.inl h
  · obtain ⟨f⟩ := h'
    exact Or.inr (Or.inl (sound f))
  · exact Or.inr (Or.inr h)

/-- `Ω_i` as a well-order (in `Type (i+1)`). -/
def wo (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type i, Subsingleton α → Nonempty α → α) :
    WO Omega.{i} :=
  ⟨lt, lt_wf, lt_trans, lt_tri em uc⟩

end Omega

end Constructible.Hierarchy
