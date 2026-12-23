/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Order

/-!
# The Burali-Forti argument, relative to a modality

`WellOrderType` is a complete type in `Type i` with a well-order (`WO`), `WellOrderType.Iso` an order isomorphism, and
`Omega.{i}` the values of the type of well-orders in `Type i` modulo isomorphism in the sense of the
modality (in `Type (i+1)`), ordered by `Omega.lt`: `[A] < [B]` iff `A` is isomorphic to a proper initial
segment of `B`.

* `Omega.lt_wf`, `Omega.lt_trans`, `Omega.lt_tri` (comparability of
  well-orders, with the comparison map given by unique choice in the carriers);
* `burali_forti`: no type in `Type i` carries an order isomorphic to `Omega.{i}`.

Counterpart: Burali-Forti (1897); the comparability of well-orders and the rigidity lemma in the
form of Kunen, *Set Theory*, I.6–I.7; Devlin, *Constructibility*, I.6.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

variable [Truth]

universe i v

/-- A strictly monotone self-map of a well-founded relation never goes strictly down. -/
theorem not_lt_self_of_strictMono {α : Type v} (r : α → α → Prop) (hwf : Truth.WF r)
    (f : α → α) (hf : ∀ x y, r x y → r (f x) (f y)) : ∀ x, r (f x) x → J False := by
  intro x
  refine hwf.induction (C := fun x => r (f x) x → J False) x ?_
  · intro x ih
    intro h
    exact ih (f x) h (hf _ _ h)

namespace WO

variable {α : Type i}

/-- The restriction of a well-order to a subtype. -/
def restrict (o : WO α) (P : α → Prop) : WO {x // P x} where
  lt a b := o.lt a.1 b.1
  lt_closed _ _ := inferInstance
  wf := o.wf.inv Subtype.val
  trans h1 h2 := o.trans h1 h2
  tri a b := by
    jcases o.tri a.1 b.1 with h | h | h
    · exact ret (Or.inl h)
    · exact ret (Or.inr (Or.inl (Subtype.ext h)))
    · exact ret (Or.inr (Or.inr h))

end WO

/-- A well-order on a complete type in `Type i`. -/
structure WellOrderType : Type (i + 1) where
  /-- The carrier. -/
  carrier : Type i
  /-- The carrier is complete. -/
  complete : Complete carrier
  /-- The well-order. -/
  wo : WO carrier

namespace WellOrderType

instance (A : WellOrderType.{i}) : Complete A.carrier := A.complete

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

/-- The sub-order on a closed predicate. -/
def sub (A : WellOrderType.{i}) (P : A.carrier → Prop) [∀ x, Closed (P x)] : WellOrderType.{i} :=
  ⟨{x // P x}, inferInstance, A.wo.restrict P⟩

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
theorem not_iso_seg (A : WellOrderType.{i}) (a : A.carrier) : J (Nonempty (Iso A (A.seg a))) → J False := by
  intro h
  jobtain ⟨f⟩ := h
  have := not_lt_self_of_strictMono A.wo.lt A.wo.wf (fun x => (f.toEquiv x).1)
    (fun x y h => (f.map_lt x y).1 h) a
  exact this (f.toEquiv a).2

/-- Isomorphic initial segments are equal. -/
theorem eq_of_iso_seg (A : WellOrderType.{i}) {a a' : A.carrier} (f : Iso (A.seg a) (A.seg a')) :
    a = a' := by
  jcases A.wo.tri a a' with h | h | h
  · exact absurd' (not_iso_seg (A.seg a') ⟨a, h⟩ (ret ⟨f.symm.trans ((segSeg A a' ⟨a, h⟩).symm)⟩))
  · exact h
  · exact absurd' (not_iso_seg (A.seg a) ⟨a', h⟩ (ret ⟨f.trans ((segSeg A a ⟨a', h⟩).symm)⟩))

end WellOrderType

/-! ## `Ω_i` -/

variable [HasUC.{i + 1}]

/-- **`Ω_i`**: the values of the well-orders in `Type i` modulo isomorphism. -/
def Omega : Type (i + 1) := HasUC.Val (Quot (fun A B : WellOrderType.{i} => J (Nonempty (WellOrderType.Iso A B))))

namespace Omega

instance : Complete Omega.{i} := inferInstanceAs (Complete (HasUC.Val _))

/-- The class of a well-order. -/
def mk (A : WellOrderType.{i}) : Omega.{i} := Val.of (Quot.mk _ A)

theorem sound {A B : WellOrderType.{i}} (f : WellOrderType.Iso A B) : mk A = mk B :=
  congrArg Val.of (Quot.sound (ret ⟨f⟩))

omit [HasUC.{i + 1}] in
/-- `A` is isomorphic to a proper initial segment of `B`. -/
def LtW (A B : WellOrderType.{i}) : Prop := J (∃ b, Nonempty (WellOrderType.Iso A (B.seg b)))

omit [HasUC.{i + 1}] in
theorem ltW_congr {A A' B B' : WellOrderType.{i}} (f : WellOrderType.Iso A A') (g : WellOrderType.Iso B B') :
    LtW A B → LtW A' B' := map (by
  rintro ⟨b, ⟨h⟩⟩
  exact ⟨g.toEquiv b, ⟨f.symm.trans (h.trans (g.seg b))⟩⟩)

/-- The order on the isomorphism classes. -/
def ltQ : Quot (fun A B : WellOrderType.{i} => J (Nonempty (WellOrderType.Iso A B))) →
    Quot (fun A B : WellOrderType.{i} => J (Nonempty (WellOrderType.Iso A B))) → Prop :=
  Quot.lift (fun A => Quot.lift (fun B => LtW A B) (by
    intro B B' h
    exact propext
      ⟨fun k => bind h fun ⟨g⟩ => ltW_congr (WellOrderType.Iso.refl A) g k,
        fun k => bind h fun ⟨g⟩ => ltW_congr (WellOrderType.Iso.refl A) g.symm k⟩)) (by
    intro A A' h
    funext y
    induction y using Quot.ind with
    | mk B =>
      exact propext ⟨fun k => bind h fun ⟨f⟩ => ltW_congr f (WellOrderType.Iso.refl B) k,
        fun k => bind h fun ⟨f⟩ => ltW_congr f.symm (WellOrderType.Iso.refl B) k⟩)

instance (x y : Quot (fun A B : WellOrderType.{i} => J (Nonempty (WellOrderType.Iso A B)))) : Closed (ltQ x y) := by
  induction x using Quot.ind with
  | mk A =>
    induction y using Quot.ind with
    | mk B => exact inferInstanceAs (Closed (J _))

/-- The order of `Ω_i`. -/
def lt : Omega.{i} → Omega.{i} → Prop := lift₂ ltQ

instance (x y : Omega.{i}) : Closed (lt x y) :=
  ⟨fun h a b hx hy => of_J (map (fun k => k a b hx hy) h)⟩

theorem lt_mk (A B : WellOrderType.{i}) : lt (mk A) (mk B) ↔ LtW A B := lift₂_valOf _ _

theorem mk_surj (x : Omega.{i}) : J (∃ A, mk A = x) := by
  jobtain ⟨y, rfl⟩ := Val.exists_of x
  obtain ⟨A, rfl⟩ := Quot.exists_rep y
  exact ret ⟨A, rfl⟩

/-- The class of an initial segment lies below the class of the whole. -/
theorem seg_lt (A : WellOrderType.{i}) (a : A.carrier) : lt (mk (A.seg a)) (mk A) :=
  (lt_mk _ _).2 (ret ⟨a, ⟨WellOrderType.Iso.refl _⟩⟩)

/-- **`Ω_i` is well founded.** -/
theorem lt_wf : Truth.WF (lt.{i}) := by
  have segAcc : ∀ (A : WellOrderType.{i}) (a : A.carrier), Truth.Acc lt (mk (A.seg a)) := by
    intro A a
    refine A.wo.wf.induction (C := fun a => Truth.Acc lt (mk (A.seg a))) a ?_
    · intro a ih
      refine Truth.Acc.intro _ ?_
      intro y hy
      jobtain ⟨C, rfl⟩ := mk_surj y
      jobtain ⟨b, ⟨h⟩⟩ := (lt_mk _ _).1 hy
      rw [sound (h.trans (WellOrderType.segSeg A a b))]
      exact ih b.1 b.2
  constructor
  intro x
  jobtain ⟨A, rfl⟩ := mk_surj x
  refine Truth.Acc.intro _ ?_
  intro y hy
  jobtain ⟨C, rfl⟩ := mk_surj y
  jobtain ⟨b, ⟨h⟩⟩ := (lt_mk _ _).1 hy
  rw [sound h]
  exact segAcc A b

/-- **`Ω_i` is transitive.** -/
theorem lt_trans {x y z : Omega.{i}} (h1 : lt x y) (h2 : lt y z) : lt x z := by
  jobtain ⟨A, rfl⟩ := mk_surj x
  jobtain ⟨B, rfl⟩ := mk_surj y
  jobtain ⟨C, rfl⟩ := mk_surj z
  jobtain ⟨b, ⟨f⟩⟩ := (lt_mk _ _).1 h1
  jobtain ⟨c, ⟨g⟩⟩ := (lt_mk _ _).1 h2
  exact (lt_mk _ _).2 (ret ⟨(g.toEquiv b).1, ⟨f.trans ((g.seg b).trans (WellOrderType.segSeg C c _))⟩⟩)

end Omega

/-! ## Comparability of well-orders -/

namespace WellOrderType

omit [HasUC.{i + 1}]

/-- The comparison relation: isomorphic initial segments. -/
def R (A B : WellOrderType.{i}) (a : A.carrier) (b : B.carrier) : Prop := J (Nonempty (Iso (A.seg a) (B.seg b)))

variable {A B : WellOrderType.{i}}

instance (a : A.carrier) (b : B.carrier) : Closed (R A B a b) := inferInstanceAs (Closed (J _))

theorem R_symm {a : A.carrier} {b : B.carrier} (h : R A B a b) : R B A b a :=
  map (fun ⟨f⟩ => ⟨f.symm⟩) h

theorem R_func {a : A.carrier} {b b' : B.carrier} (h : R A B a b) (h' : R A B a b') : b = b' := by
  jobtain ⟨f⟩ := h
  jobtain ⟨g⟩ := h'
  exact B.eq_of_iso_seg (f.symm.trans g)

theorem R_inj {a a' : A.carrier} {b : B.carrier} (h : R A B a b) (h' : R A B a' b) : a = a' := by
  jobtain ⟨f⟩ := h
  jobtain ⟨g⟩ := h'
  exact A.eq_of_iso_seg (f.trans g.symm)

theorem R_down {a a' : A.carrier} {b : B.carrier} (h : R A B a b) (ha : A.wo.lt a' a) :
    J (∃ b', B.wo.lt b' b ∧ R A B a' b') := by
  jobtain ⟨f⟩ := h
  refine ret ⟨(f.toEquiv ⟨a', ha⟩).1, (f.toEquiv ⟨a', ha⟩).2, ret ⟨?_⟩⟩
  exact ((segSeg A a ⟨a', ha⟩).symm.trans (f.seg ⟨a', ha⟩)).trans (segSeg B b _)

theorem R_mono {a a' : A.carrier} {b b' : B.carrier} (h : R A B a b) (h' : R A B a' b')
    (ha : A.wo.lt a' a) : B.wo.lt b' b := by
  jobtain ⟨b'', hb'', h''⟩ := R_down h ha
  rw [R_func h' h'']
  exact hb''

section IsoOfR

variable (P : A.carrier → Prop) (Q : B.carrier → Prop) [∀ a, Closed (P a)] [∀ b, Closed (Q b)]
  (hP : ∀ a, P a ↔ J (∃ b, R A B a b)) (hQ : ∀ b, Q b ↔ J (∃ a, R A B a b))

/-- The `R`-image of an element of the domain (by unique choice). -/
def image (a : {x // P x}) : B.carrier :=
  Complete.the (fun b => R A B a.1 b) (fun _ => inferInstance) ((hP a.1).1 a.2) (fun _ _ => R_func)

omit [∀ a, Closed (P a)] in
theorem image_spec (a : {x // P x}) : R A B a.1 (image P hP a) :=
  Complete.the_spec (fun b => R A B a.1 b) (fun _ => inferInstance) ((hP a.1).1 a.2) (fun _ _ => R_func)

/-- The `R`-preimage of an element of the range (by unique choice). -/
def preimage (b : {y // Q y}) : A.carrier :=
  Complete.the (fun a => R A B a b.1) (fun _ => inferInstance) ((hQ b.1).1 b.2) (fun _ _ => R_inj)

omit [∀ b, Closed (Q b)] in
theorem preimage_spec (b : {y // Q y}) : R A B (preimage Q hQ b) b.1 :=
  Complete.the_spec (fun a => R A B a b.1) (fun _ => inferInstance) ((hQ b.1).1 b.2) (fun _ _ => R_inj)

/-- The order isomorphism, given by `R`, between the domain `P` and the range `Q` of `R`. -/
def isoOfR : Iso (A.sub P) (B.sub Q) where
  toEquiv :=
    { toFun := fun a => ⟨image P hP a, (hQ _).2 (ret ⟨a.1, image_spec P hP a⟩)⟩
      invFun := fun b => ⟨preimage Q hQ b, (hP _).2 (ret ⟨b.1, preimage_spec Q hQ b⟩)⟩
      left_inv := fun a => Subtype.ext (R_inj (preimage_spec Q hQ _) (image_spec P hP a))
      right_inv := fun b => Subtype.ext (R_func (image_spec P hP _) (preimage_spec Q hQ b)) }
  map_lt a a' := by
    change A.wo.lt a.1 a'.1 ↔ B.wo.lt (image P hP a) (image P hP a')
    constructor
    · intro h
      exact R_mono (A := A) (B := B) (image_spec P hP a') (image_spec P hP a) h
    · intro h
      exact R_mono (A := B) (B := A) (R_symm (image_spec P hP a'))
        (R_symm (image_spec P hP a)) h

end IsoOfR

/-- The domain of `R` is all of `A` or the initial segment below its least missing element. -/
theorem dom_cases (A B : WellOrderType.{i}) :
    J ((∀ a, J (∃ b, R A B a b)) ∨ ∃ a0, ∀ a, J (∃ b, R A B a b) ↔ A.wo.lt a a0) := by
  jcases em (∀ a, J (∃ b, R A B a b)) with h | h
  · exact ret (Or.inl h)
  · have hne : J (∃ a, J (∃ b, R A B a b) → J False) := by
      jcases em (∃ a, J (∃ b, R A B a b) → J False) with h' | h'
      · exact ret h'
      · exact absurd' (h fun a => by
          jcases em (∃ b, R A B a b) with h'' | h''
          · exact ret h''
          · exact absurd' (h' ⟨a, fun k => bind k h''⟩))
    jobtain ⟨a0, ha0, hmin⟩ := exists_min A.wo.lt A.wo.wf _ hne
    refine ret (Or.inr ⟨a0, fun a => ⟨?_, ?_⟩⟩)
    · intro hb
      jobtain ⟨b, hb⟩ := hb
      jcases A.wo.tri a a0 with h1 | rfl | h1
      · exact h1
      · exact absurd' (ha0 (ret ⟨b, hb⟩))
      · jobtain ⟨b', _, hb'⟩ := R_down hb h1
        exact absurd' (ha0 (ret ⟨b', hb'⟩))
    · intro h1
      jcases em (∃ b, R A B a b) with h2 | h2
      · exact ret h2
      · exact absurd' (hmin a (fun k => bind k h2) h1)

theorem ran_iff (A B : WellOrderType.{i}) (b : B.carrier) : J (∃ a, R A B a b) ↔ J (∃ a, R B A b a) :=
  ⟨map fun ⟨a, h⟩ => ⟨a, R_symm h⟩, map fun ⟨a, h⟩ => ⟨a, R_symm h⟩⟩

/-- **Comparability of well-orders.** -/
theorem compare (A B : WellOrderType.{i}) :
    J ((∃ b, Nonempty (Iso A (B.seg b))) ∨ Nonempty (Iso A B) ∨
      (∃ a, Nonempty (Iso B (A.seg a)))) := by
  jcases dom_cases A B with hA | ⟨a0, ha0⟩ <;> jcases dom_cases B A with hB | ⟨b0, hb0⟩
  · -- both full
    refine ret (Or.inr (Or.inl ⟨(isoSubTrue A).trans ((isoOfR (fun _ => True) (fun _ => True)
      (fun a => ⟨fun _ => hA a, fun _ => trivial⟩)
      (fun b => ⟨fun _ => (ran_iff A B b).2 (hB b), fun _ => trivial⟩)).trans
        (isoSubTrue B).symm)⟩))
  · -- `A` full, the range is the segment below `b0`
    refine ret (Or.inl ⟨b0, ⟨(isoSubTrue A).trans (isoOfR (fun _ => True) (fun b => B.wo.lt b b0)
      (fun a => ⟨fun _ => hA a, fun _ => trivial⟩)
      (fun b => ((ran_iff A B b).trans (hb0 b)).symm))⟩⟩)
  · -- `B` full, the domain is the segment below `a0`
    refine ret (Or.inr (Or.inr ⟨a0, ⟨(isoSubTrue B).trans ((isoOfR (fun a => A.wo.lt a a0)
      (fun _ => True) (fun a => (ha0 a).symm)
      (fun b => ⟨fun _ => (ran_iff A B b).2 (hB b), fun _ => trivial⟩)).symm)⟩⟩))
  · -- neither full: the segments below `a0` and `b0` are isomorphic, so `a0` is in the domain
    apply absurd'
    have f := isoOfR (fun a => A.wo.lt a a0) (fun b => B.wo.lt b b0) (fun a => (ha0 a).symm)
      (fun b => ((ran_iff A B b).trans (hb0 b)).symm)
    exact A.wo.irrefl a0 ((ha0 a0).1 (ret ⟨b0, ret ⟨f⟩⟩))

end WellOrderType

namespace Omega

/-- **`Ω_i` is trichotomous.** -/
theorem lt_tri (x y : Omega.{i}) : J (lt x y ∨ x = y ∨ lt y x) := by
  jobtain ⟨A, rfl⟩ := mk_surj x
  jobtain ⟨B, rfl⟩ := mk_surj y
  jcases WellOrderType.compare A B with h | h' | h
  · exact ret (Or.inl ((lt_mk _ _).2 (ret h)))
  · obtain ⟨f⟩ := h'
    exact ret (Or.inr (Or.inl (sound f)))
  · exact ret (Or.inr (Or.inr ((lt_mk _ _).2 (ret h))))

/-- `Ω_i` as a well-order (in `Type (i+1)`). -/
def wo : WO Omega.{i} :=
  ⟨lt, fun _ _ => inferInstance, lt_wf, lt_trans, lt_tri⟩

end Omega

/-- **Burali-Forti**: no type in `Type i` carries an order isomorphic to `Ω_i`, in the sense of the modality:
such an order gives `J False`. -/
theorem burali_forti :
    (∃ (X : Type i) (r : X → X → Prop) (e : X ≃ Omega.{i}),
      ∀ a b, r a b ↔ Omega.lt (e a) (e b)) → J False := by
  rintro ⟨X, r, e, he⟩
  -- `X` is a well-order
  let oX : WO X :=
    { lt := r
      lt_closed := fun a b => Closed.of_iff (he a b)
      wf := (Omega.lt_wf.inv e).sub (fun h => (he _ _).1 h)
      trans := fun h1 h2 => (he _ _).2 (Omega.lt_trans ((he _ _).1 h1) ((he _ _).1 h2))
      tri := fun a b => by
        jcases Omega.lt_tri (e a) (e b) with h | h | h
        · exact ret (Or.inl ((he _ _).2 h))
        · exact ret (Or.inr (Or.inl (e.injective h)))
        · exact ret (Or.inr (Or.inr ((he _ _).2 h))) }
  let A : WellOrderType.{i} := ⟨X, Complete.ofEquiv e, oX⟩
  -- the initial segments of `A`
  let g : X → Omega.{i} := fun x => Omega.mk (A.seg x)
  have hg : ∀ x y, r x y → Omega.lt (g x) (g y) := fun x y h =>
    (Omega.lt_mk _ _).2 (ret ⟨⟨x, h⟩, ⟨(WellOrderType.segSeg A y ⟨x, h⟩).symm⟩⟩)
  let f : Omega.{i} → Omega.{i} := fun α => g (e.symm α)
  have hf : ∀ α β, Omega.lt α β → Omega.lt (f α) (f β) := by
    intro α β h
    apply hg
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
    exact h
  have := not_lt_self_of_strictMono Omega.lt Omega.lt_wf f hf (Omega.mk A)
  exact this (Omega.seg_lt A _)

end Constructible.Modal
