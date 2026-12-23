/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Code

/-!
# The cast along an equality of codes

`Code.castSpec a b h` gives the casts between the carriers of two equal codes in both directions, by recursion on the codes,
together with their coherence: an element of `a` is related to its cast (`Code.coe_rel`), and an element of `b` to its
backward cast (`Code.coeBack_rel`). On a product the cast conjugates by the casts of the domain and of the codomains; on a
sum of pairs it casts the components; on a binary sum it goes by cases.

* `Code.coe_refl`: the cast along an equality of a code with itself is related to the identity.
* `Code.coe_trans`: casts compose, up to the relation.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid

namespace Code

/-- A cast between the carriers of two codes in both directions, coherent with the
heterogeneous relation. -/
abbrev CastSpec {A B : Type u} (a : Code A) (b : Code B) : Type u :=
  {p : (A → B) × (B → A) // (∀ x, a.rel a x x → a.rel b x (p.1 x)) ∧
    ∀ y, b.rel b y y → a.rel b (p.2 y) y}

/-- The cast on `unit`. -/
def castUnit : CastSpec Code.unit Code.unit :=
  ⟨(fun x => x, fun x => x), fun _ h => h, fun _ h => h⟩

/-- The cast on `prop`. -/
def castProp : CastSpec Code.prop Code.prop :=
  ⟨(fun x => x, fun x => x), fun _ h => h, fun _ h => h⟩

/-- The cast on embedded setoids: the cast along their equality. -/
def castEmbed {X Y : SmallSetoid.{u}} (h : X = Y) : CastSpec (Code.embed X) (Code.embed Y) :=
  ⟨(_root_.cast (congrArg SmallSetoid.carrier h), _root_.cast (congrArg SmallSetoid.carrier h.symm)),
    fun _ _ => ⟨h, Y.eqv_refl _⟩,
    fun y _ => by subst h; exact ⟨rfl, X.eqv_refl y⟩⟩

section Dep

variable {A A' : Type u} {D : A → Prop} {B : (x : A) → D x → Type u} {S : Code A}
  {T : (x : A) → (d : D x) → Code (B x d)} {D' : A' → Prop} {B' : (x : A') → D' x → Type u}
  {S' : Code A'} {T' : (x : A') → (d : D' x) → Code (B' x d)}

/-- The cast on products: conjugation by the casts of the domain and of the codomains. -/
noncomputable def castPi (cS : S.eq S' → CastSpec S S')
    (cT : ∀ x d x' d', (T x d).eq (T' x' d') → CastSpec (T x d) (T' x' d'))
    (h : (Code.pi D S T).eq (Code.pi D' S' T')) : CastSpec (Code.pi D S T) (Code.pi D' S' T') :=
  have e : S.eq S' := h.1
  have hD : ∀ x, D x ↔ S.rel S x x := h.2.1
  have hD' : ∀ x', D' x' ↔ S'.rel S' x' x' := h.2.2.1
  have hf : ∀ x x' d d', S.rel S' x x' → (T x d).eq (T' x' d') := h.2.2.2.1
  have gx : ∀ x', D' x' → S.rel S' ((cS e).1.2 x') x' :=
    fun x' d' => (cS e).2.2 x' ((hD' x').mp d')
  have dg : ∀ x', D' x' → D ((cS e).1.2 x') := fun x' d' => (hD _).mpr (rel_left e (gx x' d'))
  have fx : ∀ x, D x → S.rel S' x ((cS e).1.1 x) := fun x d => (cS e).2.1 x ((hD x).mp d)
  have df : ∀ x, D x → D' ((cS e).1.1 x) := fun x d => (hD' _).mpr (rel_right e (fx x d))
  ⟨(fun f x' d' => (cT _ (dg x' d') x' d' (hf _ _ _ _ (gx x' d'))).1.1 (f _ (dg x' d')),
    fun g x d => (cT x d _ (df x d) (hf _ _ _ _ (fx x d))).1.2 (g _ (df x d))),
   fun _f hfg x x' d d' r =>
    have ry := gx x' d'
    have rxy : S.rel S _ _ := rel_trans e (eq_symm e) r (rel_symm e ry)
    have e₁ := hf x x' d d' r
    have e₂ := hf _ x' (dg x' d') d' ry
    rel_trans (eq_trans e₁ (eq_symm e₂)) e₂ (hfg x _ d (dg x' d') rxy)
      ((cT _ (dg x' d') x' d' e₂).2.1 _ (hfg _ _ (dg x' d') (dg x' d') (rel_left e ry))),
   fun _g hg x x' d d' r =>
    have rz := fx x d
    have e₁ := hf x _ d (df x d) rz
    have e₂ := hf x x' d d' r
    rel_trans e₁ (eq_trans (eq_symm e₁) e₂)
      ((cT x d _ (df x d) e₁).2.2 _ (hg _ _ (df x d) (df x d) (rel_right e rz)))
      (hg _ x' (df x d) d' (rel_trans (eq_symm e) e (rel_symm e rz) r))⟩

/-- The cast on sums of pairs: componentwise. -/
noncomputable def castSigma (cS : S.eq S' → CastSpec S S')
    (cT : ∀ x d x' d', (T x d).eq (T' x' d') → CastSpec (T x d) (T' x' d'))
    (h : (Code.sigma D S T).eq (Code.sigma D' S' T')) :
    CastSpec (Code.sigma D S T) (Code.sigma D' S' T') :=
  have e : S.eq S' := h.1
  have hD : ∀ x, D x ↔ S.rel S x x := h.2.1
  have hD' : ∀ x', D' x' ↔ S'.rel S' x' x' := h.2.2.1
  have hf : ∀ x x' d d', S.rel S' x x' → (T x d).eq (T' x' d') := h.2.2.2.1
  have gx : ∀ x', D' x' → S.rel S' ((cS e).1.2 x') x' :=
    fun x' d' => (cS e).2.2 x' ((hD' x').mp d')
  have dg : ∀ x', D' x' → D ((cS e).1.2 x') := fun x' d' => (hD _).mpr (rel_left e (gx x' d'))
  have fx : ∀ x, D x → S.rel S' x ((cS e).1.1 x) := fun x d => (cS e).2.1 x ((hD x).mp d)
  have df : ∀ x, D x → D' ((cS e).1.1 x) := fun x d => (hD' _).mpr (rel_right e (fx x d))
  ⟨(fun p => ⟨_, ⟨df p.1 p.2.1.down⟩,
      (cT p.1 p.2.1.down _ (df p.1 p.2.1.down) (hf _ _ _ _ (fx p.1 p.2.1.down))).1.1 p.2.2⟩,
    fun q => ⟨_, ⟨dg q.1 q.2.1.down⟩,
      (cT _ (dg q.1 q.2.1.down) q.1 q.2.1.down (hf _ _ _ _ (gx q.1 q.2.1.down))).1.2 q.2.2⟩),
   fun p hp => ⟨fx p.1 p.2.1.down, (cT _ _ _ _ _).2.1 _ hp.2⟩,
   fun q hq => ⟨gx q.1 q.2.1.down, (cT _ _ _ _ _).2.2 _ hq.2⟩⟩

end Dep

/-- The cast on binary sums: by cases. -/
def castSum {A B A' B' : Type u} {S : Code A} {R : Code B} {S' : Code A'} {R' : Code B'}
    (cS : S.eq S' → CastSpec S S') (cR : R.eq R' → CastSpec R R')
    (h : (Code.sum S R).eq (Code.sum S' R')) : CastSpec (Code.sum S R) (Code.sum S' R') :=
  ⟨(Sum.map (cS h.1).1.1 (cR h.2).1.1, Sum.map (cS h.1).1.2 (cR h.2).1.2),
   fun s hs => by
    cases s with
    | inl x => exact (cS h.1).2.1 x hs
    | inr y => exact (cR h.2).2.1 y hs,
   fun s hs => by
    cases s with
    | inl x => exact (cS h.1).2.2 x hs
    | inr y => exact (cR h.2).2.2 y hs⟩

/-- The cast on identity types: the identity of `PUnit`. -/
def castId {A A' : Type u} {S : Code A} {x y : A} {S' : Code A'} {x' y' : A'}
    (h : (Code.id S x y).eq (Code.id S' x' y')) : CastSpec (Code.id S x y) (Code.id S' x' y') :=
  ⟨(fun u => u, fun u => u), fun _ hu => hu, fun _ hv =>
    rel_trans h.1 (eq_symm h.1) (rel_trans h.1 (eq_right h.1) h.2.1 hv) (rel_symm h.1 h.2.2)⟩

/-- The cast on quotients: the cast of the underlying codes. -/
def castQuot {A A' : Type u} {S : Code A} {R : A → A → Prop} {S' : Code A'} {R' : A' → A' → Prop}
    (cS : S.eq S' → CastSpec S S') (h : (Code.quot S R).eq (Code.quot S' R')) :
    CastSpec (Code.quot S R) (Code.quot S' R') :=
  ⟨((cS h.1).1.1, (cS h.1).1.2),
    fun x hx => ⟨hx.1, x, .refl x, (cS h.1).2.1 x hx.1⟩,
    fun y hy => ⟨rel_left h.1 ((cS h.1).2.2 y hy.1), _, .refl _, (cS h.1).2.2 y hy.1⟩⟩

/-- The cast between two equal codes, by recursion on the first and cases on the second. -/
noncomputable def castSpec {A : Type u} (a : Code A) : {B : Type u} → (b : Code B) → a.eq b →
    CastSpec a b :=
  Code.rec (motive := fun _ a => {B : Type u} → (b : Code B) → a.eq b → CastSpec a b)
    (fun {_} b =>
      Code.casesOn (motive := fun _ b => (Code.unit).eq b → CastSpec (Code.unit) b) b
        (fun _ => castUnit)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h))
    (fun {_} b =>
      Code.casesOn (motive := fun _ b => (Code.prop).eq b → CastSpec (Code.prop) b) b
        (fun h => False.elim h)
        (fun _ => castProp)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h))
    (fun X {_} b =>
      Code.casesOn (motive := fun _ b => (Code.embed X).eq b → CastSpec (Code.embed X) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => castEmbed h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h))
    (fun {_} D {_} S T cS cT {_} b =>
      Code.casesOn (motive := fun _ b => (Code.pi D S T).eq b → CastSpec (Code.pi D S T) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} S' T' h => castPi (cS S') (fun x d x' d' => cT x d (T' x' d')) h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h))
    (fun {_} D {_} S T cS cT {_} b =>
      Code.casesOn (motive := fun _ b => (Code.sigma D S T).eq b → CastSpec (Code.sigma D S T) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} S' T' h => castSigma (cS S') (fun x d x' d' => cT x d (T' x' d')) h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h))
    (fun {_} {_} S R cS cR {_} b =>
      Code.casesOn (motive := fun _ b => (Code.sum S R).eq b → CastSpec (Code.sum S R) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} S' R' h => castSum (cS S') (cR R') h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} _ _ h => False.elim h))
    (fun {_} S x y _ {_} b =>
      Code.casesOn (motive := fun _ b => (Code.id S x y).eq b → CastSpec (Code.id S x y) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => castId h)
        (fun {_} _ _ h => False.elim h))
    (fun {_} S R cS {_} b =>
      Code.casesOn (motive := fun _ b => (Code.quot S R).eq b → CastSpec (Code.quot S R) b) b
        (fun h => False.elim h)
        (fun h => False.elim h)
        (fun _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} _ {_} _ _ h => False.elim h)
        (fun {_} {_} _ _ h => False.elim h)
        (fun {_} _ _ _ h => False.elim h)
        (fun {_} S' _ h => castQuot (cS S') h))
    a

/-- The cast along a code equality. -/
noncomputable def coe {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) : A → B :=
  (castSpec a b h).1.1

/-- The backward cast along a code equality. -/
noncomputable def coeBack {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) : B → A :=
  (castSpec a b h).1.2

/-- Coherence: an element is related to its cast. -/
theorem coe_rel {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) {x : A}
    (hx : a.rel a x x) : a.rel b x (coe a b h x) :=
  (castSpec a b h).2.1 x hx

/-- Coherence of the backward cast. -/
theorem coeBack_rel {A B : Type u} (a : Code A) (b : Code B) (h : a.eq b) {y : B}
    (hy : b.rel b y y) : a.rel b (coeBack a b h y) y :=
  (castSpec a b h).2.2 y hy

section Laws

variable {A B C : Type u} {a : Code A} {b : Code B} {c : Code C}

/-- The cast along a code equality of a code with itself is the identity up to the relation. -/
theorem coe_refl (h : a.eq a) {x : A} (hx : a.rel a x x) : a.rel a (coe a a h x) x :=
  rel_symm h (coe_rel a a h hx)

/-- Casts compose up to the relation. -/
theorem coe_trans (h₁ : a.eq b) (h₂ : b.eq c) (h₃ : a.eq c) {x : A} (hx : a.rel a x x) :
    c.rel c (coe b c h₂ (coe a b h₁ x)) (coe a c h₃ x) :=
  have r₁ := coe_rel a b h₁ hx
  have r₂ := coe_rel b c h₂ (rel_right h₁ r₁)
  rel_trans (eq_symm h₃) h₃ (rel_symm h₃ (rel_trans h₁ h₂ r₁ r₂)) (coe_rel a c h₃ hx)

end Laws

end Code

end Sheaf
