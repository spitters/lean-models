/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Setoid
import Sheaf.IndexedTree

/-!
# Codes of setoids, with observational equality

A code `a : Code A` names a setoid whose elements are among those of the type `A`. The equality of this setoid is the
relation `Code.rel a a`, a partial equivalence relation on `A`; the elements of the setoid are the `x` with `rel a a x x`.
The equality of two codes, `Code.eq a b`, is a proposition defined by recursion on the codes, and so is `Code.rel a b x y`,
the equality of an element of `a` with an element of `b`. Neither refers to a cast. This is the equality of observational
type theory (T. Altenkirch, C. McBride and W. Swierstra, *Observational equality, now!*, 2007; L. Pujet and N. Tabareau,
*Observational equality: now for good*, 2022).

Lean has no induction-recursion, so the codes are an inductive family indexed by their carriers. A dependent product or sum
takes the predicate `D` of the elements of its domain as an argument, because its families are defined on the elements only;
`Code.eq` asks `D` to be the domain of `rel a a`. The codes are `unit`, `prop` (propositions, related by bi-implication),
`embed X` for a small setoid `X`, `pi`, `sigma`, `sum`, `id a x y`, `quot`, and `iw`, the indexed W-type: trees indexed
over the carrier of a code of indices (`Sheaf.WT`), whose elements are the trees that are natural for two relations of
restriction given with the code. The clauses of `Code.eq` for two such codes are the structure `Code.IWEq`.

* `Code.laws`: symmetry and transitivity of `Code.eq` and of `Code.rel`, the latter along equal codes.
* `Code.rel_left`, `Code.rel_right`: related elements are elements of their setoids.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid

/-- Codes, indexed by their carriers. -/
inductive Code : Type u → Type (u + 1) where
  /-- The unit type. -/
  | unit : Code PUnit
  /-- The type of propositions. -/
  | prop : Code (ULift.{u} Prop)
  /-- A code for every small setoid. -/
  | embed (X : SmallSetoid.{u}) : Code X.carrier
  /-- The dependent product over the elements `D` of a domain. -/
  | pi {A : Type u} (D : A → Prop) {B : (x : A) → D x → Type u} (a : Code A)
      (b : (x : A) → (d : D x) → Code (B x d)) : Code ((x : A) → (d : D x) → B x d)
  /-- The dependent sum over the elements `D` of a domain. -/
  | sigma {A : Type u} (D : A → Prop) {B : (x : A) → D x → Type u} (a : Code A)
      (b : (x : A) → (d : D x) → Code (B x d)) : Code ((x : A) × (d : PLift (D x)) × B x d.down)
  /-- The binary sum. -/
  | sum {A B : Type u} (a : Code A) (b : Code B) : Code (A ⊕ B)
  /-- The identity type of two elements; its carrier is `PUnit`, its elements are those of the
  relation. -/
  | id {A : Type u} (a : Code A) (x y : A) : Code PUnit
  /-- The quotient of a type by a relation; its carrier is that of the type. -/
  | quot {A : Type u} (a : Code A) (R : A → A → Prop) : Code A
  /-- The indexed W-type: the trees at the index `s₀`, over a code of the indices, codes of the shapes at an index
  and codes of the positions of a shape. `D` and `E` are the predicates of the elements of the shapes and the
  positions, `nxt` is the index of the child at a position. `ρA` and `ρB` are relations of restriction on the
  shapes and on the positions; the elements are the trees that are natural for them. -/
  | iw {S : Type u} (sc : Code S) {A : S → Type u} (D : ∀ s, A s → Prop)
      {B : ∀ s (x : A s), D s x → Type u} (a : ∀ s, Code (A s)) (b : ∀ s x (d : D s x), Code (B s x d))
      (E : ∀ s x (d : D s x), B s x d → Prop) (nxt : ∀ s x (d : D s x), B s x d → S)
      (ρA : ∀ s₁ s₂, A s₁ → A s₂ → Prop)
      (ρB : ∀ s₁ (x₁ : A s₁) (d₁ : D s₁ x₁) s₂ (x₂ : A s₂) (d₂ : D s₂ x₂), B s₁ x₁ d₁ → B s₂ x₂ d₂ → Prop)
      (s₀ : S) : Code (WT A D B E nxt s₀)

namespace Code

/-- The equivalence closure of a relation. -/
inductive Closure {A : Type u} (r : A → A → Prop) : A → A → Prop where
  | base {x y : A} : r x y → Closure r x y
  | refl (x : A) : Closure r x x
  | symm {x y : A} : Closure r x y → Closure r y x
  | trans {x y z : A} : Closure r x y → Closure r y z → Closure r x z

/-- The generating steps of the relation of a quotient: two elements related by the relation of
the type or by the quotienting relation. -/
def qstep {A : Type u} (r : A → A → Prop) (R : A → A → Prop) (x y : A) : Prop :=
  r x x ∧ r y y ∧ (r x y ∨ R x y)

/-- The relation of a sum, from relations of its components. -/
def sumRel {A B A' B' : Type u} (r : A → A' → Prop) (s : B → B' → Prop) (x : A ⊕ B)
    (y : A' ⊕ B') : Prop :=
  Sum.casesOn (motive := fun _ => Prop) x
    (fun a => Sum.casesOn (motive := fun _ => Prop) y (r a) (fun _ => False))
    (fun b => Sum.casesOn (motive := fun _ => Prop) y (fun _ => False) (s b))

/-- The heterogeneous equality of an element of `a` and an element of `b`, by the structure of
the codes (a recursion on `a` and a case analysis of `b`). -/
noncomputable def rel {A : Type u} (a : Code A) : {B : Type u} → Code B → A → B → Prop :=
  Code.rec (motive := fun A _ => {B : Type u} → Code B → A → B → Prop)
    (fun {_} c =>
      Code.casesOn (motive := fun B _ => PUnit → B → Prop) c
      (fun _ _ => True)
      (fun _ _ => False)
      (fun _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => False)
      (fun {_} _ _ _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun {_} c =>
      Code.casesOn (motive := fun B _ => ULift.{u} Prop → B → Prop) c
      (fun _ _ => False)
      (fun P Q => (P.down ↔ Q.down))
      (fun _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => False)
      (fun {_} _ _ _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun X {_} c =>
      Code.casesOn (motive := fun B _ => X.carrier → B → Prop) c
      (fun _ _ => False)
      (fun _ _ => False)
      (fun Y x y => ∃ h : X = Y, Y.eqv (_root_.cast (congrArg SmallSetoid.carrier h) x) y)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => False)
      (fun {_} _ _ _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun {_} D {B₀} _ _ ra rb {_} c =>
      Code.casesOn (motive := fun B _ => ((x : _) → (d : D x) → B₀ x d) → B → Prop) c
      (fun _ _ => False)
      (fun _ _ => False)
      (fun _ _ _ => False)
      (fun {_} _ {_} a' b' f g => ∀ x x' d d', ra a' x x' → rb x d (b' x' d') (f x d) (g x' d'))
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => False)
      (fun {_} _ _ _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun {_} D {B₀} _ _ ra rb {_} c =>
      Code.casesOn (motive := fun B _ => ((x : _) × (d : PLift (D x)) × B₀ x d.down) → B → Prop) c
      (fun _ _ => False)
      (fun _ _ => False)
      (fun _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} a' b' p q => ra a' p.1 q.1 ∧ rb p.1 p.2.1.down (b' q.1 q.2.1.down) p.2.2 q.2.2)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => False)
      (fun {_} _ _ _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun {_} {_} _ _ ra rb {_} c =>
      Code.casesOn (motive := fun B _ => (_ ⊕ _) → B → Prop) c
      (fun _ _ => False)
      (fun _ _ => False)
      (fun _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} a' b' => sumRel (ra a') (rb b'))
      (fun {_} _ _ _ _ _ => False)
      (fun {_} _ _ _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun {_} a x y ra {_} c =>
      Code.casesOn (motive := fun B _ => PUnit → B → Prop) c
      (fun _ _ => False)
      (fun _ _ => False)
      (fun _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => ra a x y)
      (fun {_} _ _ _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun {_} a R ra {_} c =>
      Code.casesOn (motive := fun B _ => _ → B → Prop) c
      (fun _ _ => False)
      (fun _ _ => False)
      (fun _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => False)
      (fun {_} a' _ x x' => ra a x x ∧ ∃ y, Closure (qstep (ra a) R) x y ∧ ra a' y x')
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ _ _ => False))
    (fun {_} _ {A} D {B₀} _ _ E nxt ρA ρB s₀ rsc ra rb {_} c =>
      Code.casesOn (motive := fun B _ => WT A D B₀ E nxt s₀ → B → Prop) c
      (fun _ _ => False)
      (fun _ _ => False)
      (fun _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} _ {_} _ _ _ _ => False)
      (fun {_} {_} _ _ _ _ => False)
      (fun {_} _ _ _ _ _ => False)
      (fun {_} _ _ _ _ => False)
      (fun {_} sc' {_} _ {_} a' b' _ _ ρA' ρB' _ T T' =>
        IWRel (rsc sc') (fun s s' => ra s (a' s')) (fun s x d s' x' d' => rb s x d (b' s' x' d')) T T' ∧
        IWRel (fun _ _ => True) ρA ρB T T ∧ IWRel (fun _ _ => True) ρA' ρB' T' T'))
    a

/-- The clauses of the equality of two codes of indexed W-types. `eS`, `eA` and `eB` are the equalities of the codes
of the indices, the shapes and the positions. -/
structure IWEq {S S' : Type u} (sc : Code S) (sc' : Code S') {A : S → Type u} {A' : S' → Type u}
    (D : ∀ s, A s → Prop) (D' : ∀ s, A' s → Prop) {B : ∀ s (x : A s), D s x → Type u}
    {B' : ∀ s (x : A' s), D' s x → Type u} (a : ∀ s, Code (A s)) (a' : ∀ s, Code (A' s))
    (b : ∀ s x (d : D s x), Code (B s x d)) (b' : ∀ s x (d : D' s x), Code (B' s x d))
    (E : ∀ s x (d : D s x), B s x d → Prop) (E' : ∀ s x (d : D' s x), B' s x d → Prop)
    (nxt : ∀ s x (d : D s x), B s x d → S) (nxt' : ∀ s x (d : D' s x), B' s x d → S')
    (ρA : ∀ s₁ s₂, A s₁ → A s₂ → Prop) (ρA' : ∀ s₁ s₂, A' s₁ → A' s₂ → Prop)
    (ρB : ∀ s₁ (x₁ : A s₁) (d₁ : D s₁ x₁) s₂ (x₂ : A s₂) (d₂ : D s₂ x₂), B s₁ x₁ d₁ → B s₂ x₂ d₂ → Prop)
    (ρB' : ∀ s₁ (x₁ : A' s₁) (d₁ : D' s₁ x₁) s₂ (x₂ : A' s₂) (d₂ : D' s₂ x₂),
      B' s₁ x₁ d₁ → B' s₂ x₂ d₂ → Prop)
    (s₀ : S) (s₀' : S') (eS : Prop) (eA : S → S' → Prop)
    (eB : ∀ s (x : A s) (_ : D s x) s' (x' : A' s') (_ : D' s' x'), Prop) : Prop where
  /-- Equal codes of indices. -/
  eS : eS
  /-- The predicates are the domains of the relations. -/
  dA : ∀ s x, D s x ↔ (a s).rel (a s) x x
  dB : ∀ s x d y, E s x d y ↔ (b s x d).rel (b s x d) y y
  dA' : ∀ s x, D' s x ↔ (a' s).rel (a' s) x x
  dB' : ∀ s x d y, E' s x d y ↔ (b' s x d).rel (b' s x d) y y
  /-- Related indices have equal codes of shapes. -/
  eA : ∀ s s', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' → eA s s'
  /-- Related shapes have equal codes of positions. -/
  eB : ∀ s s' x x' d d', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' → (a s).rel (a' s') x x' →
    eB s x d s' x' d'
  /-- Every index, shape and position is related to one of the other code. -/
  tS : ∀ s, sc.rel sc s s → ∃ s', sc'.rel sc' s' s' ∧ sc.rel sc' s s'
  tS' : ∀ s', sc'.rel sc' s' s' → ∃ s, sc.rel sc s s ∧ sc.rel sc' s s'
  tA : ∀ s s' x, sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' → D s x →
    ∃ x', D' s' x' ∧ (a s).rel (a' s') x x'
  tA' : ∀ s s' x', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' → D' s' x' →
    ∃ x, D s x ∧ (a s).rel (a' s') x x'
  tB : ∀ s s' x x' d d' y, sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' → (a s).rel (a' s') x x' →
    E s x d y → ∃ y', E' s' x' d' y' ∧ (b s x d).rel (b' s' x' d') y y'
  tB' : ∀ s s' x x' d d' y', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' →
    (a s).rel (a' s') x x' → E' s' x' d' y' → ∃ y, E s x d y ∧ (b s x d).rel (b' s' x' d') y y'
  /-- The children at related positions have related indices. -/
  nx : ∀ s s' x x' d d' y y', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' →
    (a s).rel (a' s') x x' → E s x d y → E' s' x' d' y' → (b s x d).rel (b' s' x' d') y y' →
    sc.rel sc' (nxt s x d y) (nxt' s' x' d' y')
  /-- The relations of restriction agree on related shapes and positions. -/
  rA : ∀ s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂', sc.rel sc s₁ s₁ → sc.rel sc s₂ s₂ → sc'.rel sc' s₁' s₁' →
    sc'.rel sc' s₂' s₂' → sc.rel sc' s₁ s₁' → sc.rel sc' s₂ s₂' → D s₁ x₁ → D s₂ x₂ → D' s₁' x₁' →
    D' s₂' x₂' → (a s₁).rel (a' s₁') x₁ x₁' → (a s₂).rel (a' s₂') x₂ x₂' →
    (ρA s₁ s₂ x₁ x₂ ↔ ρA' s₁' s₂' x₁' x₂')
  rB : ∀ s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' d₁ d₂ d₁' d₂' y₁ y₂ y₁' y₂', sc.rel sc s₁ s₁ → sc.rel sc s₂ s₂ →
    sc'.rel sc' s₁' s₁' → sc'.rel sc' s₂' s₂' → sc.rel sc' s₁ s₁' → sc.rel sc' s₂ s₂' →
    (a s₁).rel (a' s₁') x₁ x₁' → (a s₂).rel (a' s₂') x₂ x₂' → E s₁ x₁ d₁ y₁ → E s₂ x₂ d₂ y₂ →
    E' s₁' x₁' d₁' y₁' → E' s₂' x₂' d₂' y₂' → (b s₁ x₁ d₁).rel (b' s₁' x₁' d₁') y₁ y₁' →
    (b s₂ x₂ d₂).rel (b' s₂' x₂' d₂') y₂ y₂' →
    (ρB s₁ x₁ d₁ s₂ x₂ d₂ y₁ y₂ ↔ ρB' s₁' x₁' d₁' s₂' x₂' d₂' y₁' y₂')
  /-- Related indices of the roots. -/
  ix : sc.rel sc' s₀ s₀'

/-- Code equality, by the structure of the codes. For products and sums: equal domains whose
predicates are the domains of their relations, related arguments give equal codes, and every
element of each domain is related to an element of the other. -/
noncomputable def eq {A : Type u} (a : Code A) : {B : Type u} → Code B → Prop :=
  Code.rec (motive := fun _ _ => {B : Type u} → Code B → Prop)
    (fun {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      (True)
      False
      (fun _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} _ _ => False)
      (fun {_} _ _ _ => False)
      (fun {_} _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      (True)
      (fun _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} _ _ => False)
      (fun {_} _ _ _ => False)
      (fun {_} _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun X {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      False
      (fun Y => X = Y)
      (fun {_} _ {_} _ _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} _ _ => False)
      (fun {_} _ _ _ => False)
      (fun {_} _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun {_} D {_} a _ ea eb {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      False
      (fun _ => False)
      (fun {_} D' {_} a' b' => ea a' ∧ (∀ x, D x ↔ a.rel a x x) ∧ (∀ x', D' x' ↔ a'.rel a' x' x') ∧
        (∀ x x' d d', a.rel a' x x' → eb x d (b' x' d')) ∧
        (∀ x, D x → ∃ x', D' x' ∧ a.rel a' x x') ∧ (∀ x', D' x' → ∃ x, D x ∧ a.rel a' x x'))
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} _ _ => False)
      (fun {_} _ _ _ => False)
      (fun {_} _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun {_} D {_} a _ ea eb {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      False
      (fun _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} D' {_} a' b' => ea a' ∧ (∀ x, D x ↔ a.rel a x x) ∧ (∀ x', D' x' ↔ a'.rel a' x' x') ∧
        (∀ x x' d d', a.rel a' x x' → eb x d (b' x' d')) ∧
        (∀ x, D x → ∃ x', D' x' ∧ a.rel a' x x') ∧ (∀ x', D' x' → ∃ x, D x ∧ a.rel a' x x'))
      (fun {_} {_} _ _ => False)
      (fun {_} _ _ _ => False)
      (fun {_} _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun {_} {_} _ _ ea eb {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      False
      (fun _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} a' b' => ea a' ∧ eb b')
      (fun {_} _ _ _ => False)
      (fun {_} _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun {_} a x y ea {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      False
      (fun _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} _ _ => False)
      (fun {_} a' x' y' => ea a' ∧ a.rel a' x x' ∧ a.rel a' y y')
      (fun {_} _ _ => False)
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun {_} a R ea {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      False
      (fun _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} _ _ => False)
      (fun {_} _ _ _ => False)
      (fun {_} a' R' => ea a' ∧
        (∀ x x' y y', a.rel a x x → a.rel a y y → a.rel a' x x' → a.rel a' y y' →
          (R x y ↔ R' x' y')) ∧
        (∀ x, a.rel a x x → ∃ x', a'.rel a' x' x' ∧ a.rel a' x x') ∧
        (∀ x', a'.rel a' x' x' → ∃ x, a.rel a x x ∧ a.rel a' x x'))
      (fun {_} _ {_} _ {_} _ _ _ _ _ _ _ => False))
    (fun {_} sc {_} D {_} a b E nxt ρA ρB s₀ esc ea eb {_} c =>
      Code.casesOn (motive := fun _ _ => Prop) c
      False
      False
      (fun _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} _ {_} _ _ => False)
      (fun {_} {_} _ _ => False)
      (fun {_} _ _ _ => False)
      (fun {_} _ _ => False)
      (fun {_} sc' {_} D' {_} a' b' E' nxt' ρA' ρB' s₀' =>
        IWEq sc sc' D D' a a' b b' E E' nxt nxt' ρA ρA' ρB ρB' s₀ s₀' (esc sc')
          (fun s s' => ea s (a' s')) (fun s x d s' x' d' => eb s x d (b' s' x' d'))))
    a

/-- The laws of a code: symmetry and transitivity of code equality and of the heterogeneous
relation (along equal codes), with the code in each position. -/
structure Laws {A : Type u} (a : Code A) : Prop where
  eq_symm₁ : ∀ {B : Type u} (b : Code B), a.eq b → b.eq a
  eq_symm₂ : ∀ {B : Type u} (b : Code B), b.eq a → a.eq b
  eq_trans₁ : ∀ {B C : Type u} (b : Code B) (c : Code C), a.eq b → b.eq c → a.eq c
  eq_trans₂ : ∀ {B C : Type u} (b : Code B) (c : Code C), b.eq a → a.eq c → b.eq c
  eq_trans₃ : ∀ {B C : Type u} (b : Code B) (c : Code C), b.eq c → c.eq a → b.eq a
  rel_symm₁ : ∀ {B : Type u} (b : Code B), a.eq b → ∀ {x y}, a.rel b x y → b.rel a y x
  rel_symm₂ : ∀ {B : Type u} (b : Code B), b.eq a → ∀ {x y}, b.rel a y x → a.rel b x y
  rel_trans₁ : ∀ {B C : Type u} (b : Code B) (c : Code C), a.eq b → b.eq c →
    ∀ {x y z}, a.rel b x y → b.rel c y z → a.rel c x z
  rel_trans₂ : ∀ {B C : Type u} (b : Code B) (c : Code C), b.eq a → a.eq c →
    ∀ {x y z}, b.rel a x y → a.rel c y z → b.rel c x z
  rel_trans₃ : ∀ {B C : Type u} (b : Code B) (c : Code C), b.eq c → c.eq a →
    ∀ {x y z}, b.rel c x y → c.rel a y z → b.rel a x z

theorem laws_unit : Laws Code.unit where
  eq_symm₁ b h := by cases b with | unit => exact trivial | _ => exact False.elim h
  eq_symm₂ b h := by cases b with | unit => exact trivial | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | unit => cases c with | unit => exact trivial | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | unit => cases c with | unit => exact trivial | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | unit => cases b with | unit => exact trivial | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h _ _ _ := by cases b with | unit => exact trivial | _ => exact False.elim h
  rel_symm₂ b h _ _ _ := by cases b with | unit => exact trivial | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ _ _ _ _ _ := by
    cases b with
    | unit => cases c with | unit => exact trivial | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ _ _ _ _ _ := by
    cases b with
    | unit => cases c with | unit => exact trivial | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ _ _ _ _ _ := by
    cases c with
    | unit => cases b with | unit => exact trivial | _ => exact False.elim h₁
    | _ => exact False.elim h₂

theorem laws_prop : Laws Code.prop where
  eq_symm₁ b h := by cases b with | prop => exact trivial | _ => exact False.elim h
  eq_symm₂ b h := by cases b with | prop => exact trivial | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | prop => cases c with | prop => exact trivial | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | prop => cases c with | prop => exact trivial | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | prop => cases b with | prop => exact trivial | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h _ _ r := by cases b with | prop => exact Iff.symm r | _ => exact False.elim h
  rel_symm₂ b h _ _ r := by cases b with | prop => exact Iff.symm r | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ _ _ _ r₁ r₂ := by
    cases b with
    | prop => cases c with | prop => exact Iff.trans r₁ r₂ | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ _ _ _ r₁ r₂ := by
    cases b with
    | prop => cases c with | prop => exact Iff.trans r₁ r₂ | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ _ _ _ r₁ r₂ := by
    cases c with
    | prop => cases b with | prop => exact Iff.trans r₁ r₂ | _ => exact False.elim h₁
    | _ => exact False.elim h₂

theorem laws_embed (X : SmallSetoid.{u}) : Laws (Code.embed X) where
  eq_symm₁ b h := by cases b with | embed Y => exact Eq.symm h | _ => exact False.elim h
  eq_symm₂ b h := by cases b with | embed Y => exact Eq.symm h | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | embed Y => cases c with | embed Z => exact Eq.trans h₁ h₂ | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | embed Y => cases c with | embed Z => exact Eq.trans h₁ h₂ | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | embed Z => cases b with | embed Y => exact Eq.trans h₁ h₂ | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h _ _ r := by
    cases b with
    | embed Y =>
      obtain ⟨e, r⟩ := r
      subst e
      exact ⟨rfl, X.eqv_symm r⟩
    | _ => exact False.elim h
  rel_symm₂ b h _ _ r := by
    cases b with
    | embed Y =>
      obtain ⟨e, r⟩ := r
      subst e
      exact ⟨rfl, Y.eqv_symm r⟩
    | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ _ _ _ r₁ r₂ := by
    cases b with
    | embed Y => cases c with
      | embed Z =>
        obtain ⟨e₁, r₁⟩ := r₁
        obtain ⟨e₂, r₂⟩ := r₂
        subst e₁ e₂
        exact ⟨rfl, X.eqv_trans r₁ r₂⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ _ _ _ r₁ r₂ := by
    cases b with
    | embed Y => cases c with
      | embed Z =>
        obtain ⟨e₁, r₁⟩ := r₁
        obtain ⟨e₂, r₂⟩ := r₂
        subst e₁ e₂
        exact ⟨rfl, Y.eqv_trans r₁ r₂⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ _ _ _ r₁ r₂ := by
    cases c with
    | embed Z => cases b with
      | embed Y =>
        obtain ⟨e₁, r₁⟩ := r₁
        obtain ⟨e₂, r₂⟩ := r₂
        subst e₁ e₂
        exact ⟨rfl, Y.eqv_trans r₁ r₂⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂

theorem laws_pi {A : Type u} (D : A → Prop) {B : (x : A) → D x → Type u} (S : Code A)
    (T : (x : A) → (d : D x) → Code (B x d)) (hS : Laws S) (hT : ∀ x d, Laws (T x d)) :
    Laws (Code.pi D S T) where
  eq_symm₁ b h := by
    cases b with
    | pi D' S' T' =>
      obtain ⟨e, hD, hD', hf, t₁, t₂⟩ := h
      exact ⟨hS.eq_symm₁ S' e, hD', hD,
        fun x' x d' d r =>
          (hT x d).eq_symm₁ (T' x' d') (hf x x' d d' (hS.rel_symm₂ S' (hS.eq_symm₁ S' e) r)),
        fun x' d' => (t₂ x' d').elim fun x ⟨dx, r⟩ => ⟨x, dx, hS.rel_symm₁ S' e r⟩,
        fun x d => (t₁ x d).elim fun x' ⟨dx', r⟩ => ⟨x', dx', hS.rel_symm₁ S' e r⟩⟩
    | _ => exact False.elim h
  eq_symm₂ b h := by
    cases b with
    | pi D' S' T' =>
      obtain ⟨e, hD', hD, hf, t₁, t₂⟩ := h
      exact ⟨hS.eq_symm₂ S' e, hD, hD',
        fun x x' d d' r =>
          (hT x d).eq_symm₂ (T' x' d') (hf x' x d' d (hS.rel_symm₁ S' (hS.eq_symm₂ S' e) r)),
        fun x d => (t₂ x d).elim fun x' ⟨dx', r⟩ => ⟨x', dx', hS.rel_symm₂ S' e r⟩,
        fun x' d' => (t₁ x' d').elim fun x ⟨dx, r⟩ => ⟨x, dx, hS.rel_symm₂ S' e r⟩⟩
    | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | pi D' S' T' => cases c with
      | pi D'' S'' T'' =>
        obtain ⟨e₁, hD, _, f₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, _, hD'', f₂, s₂, u₂⟩ := h₂
        have e₁₃ := hS.eq_trans₁ S' S'' e₁ e₂
        exact ⟨e₁₃, hD, hD'',
          fun x x'' d d'' r => (s₁ x d).elim fun y ⟨dy, rxy⟩ =>
            have ryz := hS.rel_trans₂ S' S'' (hS.eq_symm₁ S' e₁) e₁₃ (hS.rel_symm₁ S' e₁ rxy) r
            (hT x d).eq_trans₁ (T' y dy) (T'' x'' d'') (f₁ x y d dy rxy) (f₂ y x'' dy d'' ryz),
          fun x d => (s₁ x d).elim fun y ⟨dy, r₁⟩ => (s₂ y dy).elim fun z ⟨dz, r₂⟩ =>
            ⟨z, dz, hS.rel_trans₁ S' S'' e₁ e₂ r₁ r₂⟩,
          fun z dz => (u₂ z dz).elim fun y ⟨dy, r₂⟩ => (u₁ y dy).elim fun x ⟨dx, r₁⟩ =>
            ⟨x, dx, hS.rel_trans₁ S' S'' e₁ e₂ r₁ r₂⟩⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | pi D' S' T' => cases c with
      | pi D'' S'' T'' =>
        obtain ⟨e₁, hD', _, f₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, _, hD'', f₂, s₂, u₂⟩ := h₂
        have e₁₃ := hS.eq_trans₂ S' S'' e₁ e₂
        exact ⟨e₁₃, hD', hD'',
          fun x' x'' d' d'' r => (s₁ x' d').elim fun y ⟨dy, rxy⟩ =>
            have ryz := hS.rel_trans₁ S' S'' (hS.eq_symm₂ S' e₁) e₁₃ (hS.rel_symm₂ S' e₁ rxy) r
            (hT y dy).eq_trans₂ (T' x' d') (T'' x'' d'') (f₁ x' y d' dy rxy) (f₂ y x'' dy d'' ryz),
          fun x' d' => (s₁ x' d').elim fun y ⟨dy, r₁⟩ => (s₂ y dy).elim fun z ⟨dz, r₂⟩ =>
            ⟨z, dz, hS.rel_trans₂ S' S'' e₁ e₂ r₁ r₂⟩,
          fun z dz => (u₂ z dz).elim fun y ⟨dy, r₂⟩ => (u₁ y dy).elim fun x' ⟨dx', r₁⟩ =>
            ⟨x', dx', hS.rel_trans₂ S' S'' e₁ e₂ r₁ r₂⟩⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | pi D'' S'' T'' => cases b with
      | pi D' S' T' =>
        obtain ⟨e₁, hD', _, f₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, _, hD, f₂, s₂, u₂⟩ := h₂
        have e₁₃ := hS.eq_trans₃ S' S'' e₁ e₂
        exact ⟨e₁₃, hD', hD,
          fun x' x d' d r => (u₂ x d).elim fun y ⟨dy, ryx⟩ =>
            have rxy := hS.rel_trans₂ S' S'' e₁₃ (hS.eq_symm₂ S'' e₂) r (hS.rel_symm₂ S'' e₂ ryx)
            (hT x d).eq_trans₃ (T' x' d') (T'' y dy) (f₁ x' y d' dy rxy) (f₂ y x dy d ryx),
          fun x' d' => (s₁ x' d').elim fun y ⟨dy, r₁⟩ => (s₂ y dy).elim fun x ⟨dx, r₂⟩ =>
            ⟨x, dx, hS.rel_trans₃ S' S'' e₁ e₂ r₁ r₂⟩,
          fun x d => (u₂ x d).elim fun y ⟨dy, r₂⟩ => (u₁ y dy).elim fun x' ⟨dx', r₁⟩ =>
            ⟨x', dx', hS.rel_trans₃ S' S'' e₁ e₂ r₁ r₂⟩⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h f g r := by
    cases b with
    | pi D' S' T' =>
      obtain ⟨e, _, _, hf, _, _⟩ := h
      exact fun x' x d' d r' =>
        have r₀ := hS.rel_symm₂ S' (hS.eq_symm₁ S' e) r'
        (hT x d).rel_symm₁ (T' x' d') (hf x x' d d' r₀) (r x x' d d' r₀)
    | _ => exact False.elim h
  rel_symm₂ b h f g r := by
    cases b with
    | pi D' S' T' =>
      obtain ⟨e, _, _, hf, _, _⟩ := h
      exact fun x x' d d' r' =>
        have r₀ := hS.rel_symm₁ S' (hS.eq_symm₂ S' e) r'
        (hT x d).rel_symm₂ (T' x' d') (hf x' x d' d r₀) (r x' x d' d r₀)
    | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ f g k r₁ r₂ := by
    cases b with
    | pi D' S' T' => cases c with
      | pi D'' S'' T'' =>
        obtain ⟨e₁, _, _, f₁, s₁, _⟩ := h₁
        obtain ⟨e₂, _, _, f₂, _, _⟩ := h₂
        exact fun x x'' d d'' r => (s₁ x d).elim fun y ⟨dy, rxy⟩ =>
          have ryz := hS.rel_trans₂ S' S'' (hS.eq_symm₁ S' e₁) (hS.eq_trans₁ S' S'' e₁ e₂)
            (hS.rel_symm₁ S' e₁ rxy) r
          (hT x d).rel_trans₁ (T' y dy) (T'' x'' d'') (f₁ x y d dy rxy) (f₂ y x'' dy d'' ryz)
            (r₁ x y d dy rxy) (r₂ y x'' dy d'' ryz)
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ f g k r₁ r₂ := by
    cases b with
    | pi D' S' T' => cases c with
      | pi D'' S'' T'' =>
        obtain ⟨e₁, _, _, f₁, s₁, _⟩ := h₁
        obtain ⟨e₂, _, _, f₂, _, _⟩ := h₂
        exact fun x' x'' d' d'' r => (s₁ x' d').elim fun y ⟨dy, rxy⟩ =>
          have ryz := hS.rel_trans₁ S' S'' (hS.eq_symm₂ S' e₁) (hS.eq_trans₂ S' S'' e₁ e₂)
            (hS.rel_symm₂ S' e₁ rxy) r
          (hT y dy).rel_trans₂ (T' x' d') (T'' x'' d'') (f₁ x' y d' dy rxy) (f₂ y x'' dy d'' ryz)
            (r₁ x' y d' dy rxy) (r₂ y x'' dy d'' ryz)
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ f g k r₁ r₂ := by
    cases c with
    | pi D'' S'' T'' => cases b with
      | pi D' S' T' =>
        obtain ⟨e₁, _, _, f₁, _, _⟩ := h₁
        obtain ⟨e₂, _, _, f₂, _, u₂⟩ := h₂
        exact fun x' x d' d r => (u₂ x d).elim fun y ⟨dy, ryx⟩ =>
          have rxy := hS.rel_trans₂ S' S'' (hS.eq_trans₃ S' S'' e₁ e₂) (hS.eq_symm₂ S'' e₂) r
            (hS.rel_symm₂ S'' e₂ ryx)
          (hT x d).rel_trans₃ (T' x' d') (T'' y dy) (f₁ x' y d' dy rxy) (f₂ y x dy d ryx)
            (r₁ x' y d' dy rxy) (r₂ y x dy d ryx)
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂

theorem laws_sigma {A : Type u} (D : A → Prop) {B : (x : A) → D x → Type u} (S : Code A)
    (T : (x : A) → (d : D x) → Code (B x d)) (hS : Laws S) (hT : ∀ x d, Laws (T x d)) :
    Laws (Code.sigma D S T) where
  eq_symm₁ b h := by
    cases b with
    | sigma D' S' T' =>
      obtain ⟨e, hD, hD', hf, t₁, t₂⟩ := h
      exact ⟨hS.eq_symm₁ S' e, hD', hD,
        fun x' x d' d r =>
          (hT x d).eq_symm₁ (T' x' d') (hf x x' d d' (hS.rel_symm₂ S' (hS.eq_symm₁ S' e) r)),
        fun x' d' => (t₂ x' d').elim fun x ⟨dx, r⟩ => ⟨x, dx, hS.rel_symm₁ S' e r⟩,
        fun x d => (t₁ x d).elim fun x' ⟨dx', r⟩ => ⟨x', dx', hS.rel_symm₁ S' e r⟩⟩
    | _ => exact False.elim h
  eq_symm₂ b h := by
    cases b with
    | sigma D' S' T' =>
      obtain ⟨e, hD', hD, hf, t₁, t₂⟩ := h
      exact ⟨hS.eq_symm₂ S' e, hD, hD',
        fun x x' d d' r =>
          (hT x d).eq_symm₂ (T' x' d') (hf x' x d' d (hS.rel_symm₁ S' (hS.eq_symm₂ S' e) r)),
        fun x d => (t₂ x d).elim fun x' ⟨dx', r⟩ => ⟨x', dx', hS.rel_symm₂ S' e r⟩,
        fun x' d' => (t₁ x' d').elim fun x ⟨dx, r⟩ => ⟨x, dx, hS.rel_symm₂ S' e r⟩⟩
    | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | sigma D' S' T' => cases c with
      | sigma D'' S'' T'' =>
        obtain ⟨e₁, hD, _, f₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, _, hD'', f₂, s₂, u₂⟩ := h₂
        have e₁₃ := hS.eq_trans₁ S' S'' e₁ e₂
        exact ⟨e₁₃, hD, hD'',
          fun x x'' d d'' r => (s₁ x d).elim fun y ⟨dy, rxy⟩ =>
            have ryz := hS.rel_trans₂ S' S'' (hS.eq_symm₁ S' e₁) e₁₃ (hS.rel_symm₁ S' e₁ rxy) r
            (hT x d).eq_trans₁ (T' y dy) (T'' x'' d'') (f₁ x y d dy rxy) (f₂ y x'' dy d'' ryz),
          fun x d => (s₁ x d).elim fun y ⟨dy, r₁⟩ => (s₂ y dy).elim fun z ⟨dz, r₂⟩ =>
            ⟨z, dz, hS.rel_trans₁ S' S'' e₁ e₂ r₁ r₂⟩,
          fun z dz => (u₂ z dz).elim fun y ⟨dy, r₂⟩ => (u₁ y dy).elim fun x ⟨dx, r₁⟩ =>
            ⟨x, dx, hS.rel_trans₁ S' S'' e₁ e₂ r₁ r₂⟩⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | sigma D' S' T' => cases c with
      | sigma D'' S'' T'' =>
        obtain ⟨e₁, hD', _, f₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, _, hD'', f₂, s₂, u₂⟩ := h₂
        have e₁₃ := hS.eq_trans₂ S' S'' e₁ e₂
        exact ⟨e₁₃, hD', hD'',
          fun x' x'' d' d'' r => (s₁ x' d').elim fun y ⟨dy, rxy⟩ =>
            have ryz := hS.rel_trans₁ S' S'' (hS.eq_symm₂ S' e₁) e₁₃ (hS.rel_symm₂ S' e₁ rxy) r
            (hT y dy).eq_trans₂ (T' x' d') (T'' x'' d'') (f₁ x' y d' dy rxy) (f₂ y x'' dy d'' ryz),
          fun x' d' => (s₁ x' d').elim fun y ⟨dy, r₁⟩ => (s₂ y dy).elim fun z ⟨dz, r₂⟩ =>
            ⟨z, dz, hS.rel_trans₂ S' S'' e₁ e₂ r₁ r₂⟩,
          fun z dz => (u₂ z dz).elim fun y ⟨dy, r₂⟩ => (u₁ y dy).elim fun x' ⟨dx', r₁⟩ =>
            ⟨x', dx', hS.rel_trans₂ S' S'' e₁ e₂ r₁ r₂⟩⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | sigma D'' S'' T'' => cases b with
      | sigma D' S' T' =>
        obtain ⟨e₁, hD', _, f₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, _, hD, f₂, s₂, u₂⟩ := h₂
        have e₁₃ := hS.eq_trans₃ S' S'' e₁ e₂
        exact ⟨e₁₃, hD', hD,
          fun x' x d' d r => (u₂ x d).elim fun y ⟨dy, ryx⟩ =>
            have rxy := hS.rel_trans₂ S' S'' e₁₃ (hS.eq_symm₂ S'' e₂) r (hS.rel_symm₂ S'' e₂ ryx)
            (hT x d).eq_trans₃ (T' x' d') (T'' y dy) (f₁ x' y d' dy rxy) (f₂ y x dy d ryx),
          fun x' d' => (s₁ x' d').elim fun y ⟨dy, r₁⟩ => (s₂ y dy).elim fun x ⟨dx, r₂⟩ =>
            ⟨x, dx, hS.rel_trans₃ S' S'' e₁ e₂ r₁ r₂⟩,
          fun x d => (u₂ x d).elim fun y ⟨dy, r₂⟩ => (u₁ y dy).elim fun x' ⟨dx', r₁⟩ =>
            ⟨x', dx', hS.rel_trans₃ S' S'' e₁ e₂ r₁ r₂⟩⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h p q r := by
    cases b with
    | sigma D' S' T' =>
      obtain ⟨e, _, _, hf, _, _⟩ := h
      exact ⟨hS.rel_symm₁ S' e r.1,
        (hT p.1 p.2.1.down).rel_symm₁ _ (hf _ _ _ _ r.1) r.2⟩
    | _ => exact False.elim h
  rel_symm₂ b h p q r := by
    cases b with
    | sigma D' S' T' =>
      obtain ⟨e, _, _, hf, _, _⟩ := h
      exact ⟨hS.rel_symm₂ S' e r.1,
        (hT p.1 p.2.1.down).rel_symm₂ _ (hf _ _ _ _ r.1) r.2⟩
    | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ p q s r₁ r₂ := by
    cases b with
    | sigma D' S' T' => cases c with
      | sigma D'' S'' T'' =>
        obtain ⟨e₁, _, _, f₁, _, _⟩ := h₁
        obtain ⟨e₂, _, _, f₂, _, _⟩ := h₂
        exact ⟨hS.rel_trans₁ S' S'' e₁ e₂ r₁.1 r₂.1,
          (hT p.1 p.2.1.down).rel_trans₁ _ _ (f₁ _ _ _ _ r₁.1) (f₂ _ _ _ _ r₂.1) r₁.2 r₂.2⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ p q s r₁ r₂ := by
    cases b with
    | sigma D' S' T' => cases c with
      | sigma D'' S'' T'' =>
        obtain ⟨e₁, _, _, f₁, _, _⟩ := h₁
        obtain ⟨e₂, _, _, f₂, _, _⟩ := h₂
        exact ⟨hS.rel_trans₂ S' S'' e₁ e₂ r₁.1 r₂.1,
          (hT q.1 q.2.1.down).rel_trans₂ _ _ (f₁ _ _ _ _ r₁.1) (f₂ _ _ _ _ r₂.1) r₁.2 r₂.2⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ p q s r₁ r₂ := by
    cases c with
    | sigma D'' S'' T'' => cases b with
      | sigma D' S' T' =>
        obtain ⟨e₁, _, _, f₁, _, _⟩ := h₁
        obtain ⟨e₂, _, _, f₂, _, _⟩ := h₂
        exact ⟨hS.rel_trans₃ S' S'' e₁ e₂ r₁.1 r₂.1,
          (hT s.1 s.2.1.down).rel_trans₃ _ _ (f₁ _ _ _ _ r₁.1) (f₂ _ _ _ _ r₂.1) r₁.2 r₂.2⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂

theorem laws_sum {A B : Type u} (S : Code A) (R : Code B) (hS : Laws S) (hR : Laws R) :
    Laws (Code.sum S R) where
  eq_symm₁ b h := by
    cases b with
    | sum S' R' => exact ⟨hS.eq_symm₁ S' h.1, hR.eq_symm₁ R' h.2⟩
    | _ => exact False.elim h
  eq_symm₂ b h := by
    cases b with
    | sum S' R' => exact ⟨hS.eq_symm₂ S' h.1, hR.eq_symm₂ R' h.2⟩
    | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | sum S' R' => cases c with
      | sum S'' R'' =>
        exact ⟨hS.eq_trans₁ S' S'' h₁.1 h₂.1, hR.eq_trans₁ R' R'' h₁.2 h₂.2⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | sum S' R' => cases c with
      | sum S'' R'' =>
        exact ⟨hS.eq_trans₂ S' S'' h₁.1 h₂.1, hR.eq_trans₂ R' R'' h₁.2 h₂.2⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | sum S'' R'' => cases b with
      | sum S' R' =>
        exact ⟨hS.eq_trans₃ S' S'' h₁.1 h₂.1, hR.eq_trans₃ R' R'' h₁.2 h₂.2⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h x y r := by
    cases b with
    | sum S' R' =>
      cases x <;> cases y
      · exact hS.rel_symm₁ S' h.1 r
      · exact False.elim r
      · exact False.elim r
      · exact hR.rel_symm₁ R' h.2 r
    | _ => exact False.elim h
  rel_symm₂ b h x y r := by
    cases b with
    | sum S' R' =>
      cases x <;> cases y
      · exact hS.rel_symm₂ S' h.1 r
      · exact False.elim r
      · exact False.elim r
      · exact hR.rel_symm₂ R' h.2 r
    | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ x y z r₁ r₂ := by
    cases b with
    | sum S' R' => cases c with
      | sum S'' R'' =>
        cases x <;> cases y <;> cases z
        all_goals first
          | exact False.elim r₁ | exact False.elim r₂
          | exact hS.rel_trans₁ S' S'' h₁.1 h₂.1 r₁ r₂
          | exact hR.rel_trans₁ R' R'' h₁.2 h₂.2 r₁ r₂
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ x y z r₁ r₂ := by
    cases b with
    | sum S' R' => cases c with
      | sum S'' R'' =>
        cases x <;> cases y <;> cases z
        all_goals first
          | exact False.elim r₁ | exact False.elim r₂
          | exact hS.rel_trans₂ S' S'' h₁.1 h₂.1 r₁ r₂
          | exact hR.rel_trans₂ R' R'' h₁.2 h₂.2 r₁ r₂
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ x y z r₁ r₂ := by
    cases c with
    | sum S'' R'' => cases b with
      | sum S' R' =>
        cases x <;> cases y <;> cases z
        all_goals first
          | exact False.elim r₁ | exact False.elim r₂
          | exact hS.rel_trans₃ S' S'' h₁.1 h₂.1 r₁ r₂
          | exact hR.rel_trans₃ R' R'' h₁.2 h₂.2 r₁ r₂
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂

theorem laws_id {A : Type u} (S : Code A) (x y : A) (hS : Laws S) : Laws (Code.id S x y) where
  eq_symm₁ b h := by
    cases b with
    | id S' x' y' =>
      exact ⟨hS.eq_symm₁ S' h.1, hS.rel_symm₁ S' h.1 h.2.1, hS.rel_symm₁ S' h.1 h.2.2⟩
    | _ => exact False.elim h
  eq_symm₂ b h := by
    cases b with
    | id S' x' y' =>
      exact ⟨hS.eq_symm₂ S' h.1, hS.rel_symm₂ S' h.1 h.2.1, hS.rel_symm₂ S' h.1 h.2.2⟩
    | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | id S' x' y' => cases c with
      | id S'' x'' y'' =>
        exact ⟨hS.eq_trans₁ S' S'' h₁.1 h₂.1, hS.rel_trans₁ S' S'' h₁.1 h₂.1 h₁.2.1 h₂.2.1,
          hS.rel_trans₁ S' S'' h₁.1 h₂.1 h₁.2.2 h₂.2.2⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | id S' x' y' => cases c with
      | id S'' x'' y'' =>
        exact ⟨hS.eq_trans₂ S' S'' h₁.1 h₂.1, hS.rel_trans₂ S' S'' h₁.1 h₂.1 h₁.2.1 h₂.2.1,
          hS.rel_trans₂ S' S'' h₁.1 h₂.1 h₁.2.2 h₂.2.2⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | id S'' x'' y'' => cases b with
      | id S' x' y' =>
        exact ⟨hS.eq_trans₃ S' S'' h₁.1 h₂.1, hS.rel_trans₃ S' S'' h₁.1 h₂.1 h₁.2.1 h₂.2.1,
          hS.rel_trans₃ S' S'' h₁.1 h₂.1 h₁.2.2 h₂.2.2⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h _ _ r := by
    cases b with
    | id S' x' y' =>
      obtain ⟨e, rx, ry⟩ := h
      have eSS := hS.eq_trans₁ S' S e (hS.eq_symm₁ S' e)
      exact hS.rel_trans₂ S' S' (hS.eq_symm₁ S' e) e
        (hS.rel_trans₂ S' S (hS.eq_symm₁ S' e) eSS (hS.rel_symm₁ S' e rx) r) ry
    | _ => exact False.elim h
  rel_symm₂ b h _ _ r := by
    cases b with
    | id S' x' y' =>
      obtain ⟨e, rx, ry⟩ := h
      have eS'S' := hS.eq_trans₂ S' S' e (hS.eq_symm₂ S' e)
      exact hS.rel_trans₁ S' S (hS.eq_symm₂ S' e) e
        (hS.rel_trans₁ S' S' (hS.eq_symm₂ S' e) eS'S' (hS.rel_symm₂ S' e rx) r) ry
    | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ _ _ _ r₁ _ := by
    cases b with
    | id S' x' y' => cases c with
      | id S'' x'' y'' => exact r₁
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ _ _ _ r₁ _ := by
    cases b with
    | id S' x' y' => cases c with
      | id S'' x'' y'' => exact r₁
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ _ _ _ r₁ _ := by
    cases c with
    | id S'' x'' y'' => cases b with
      | id S' x' y' => exact r₁
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂

/-! ### Quotients: the equivalence closure -/

theorem closure_good {X : Type u} {r R : X → X → Prop} {u v : X} (h : Closure (qstep r R) u v) :
    u = v ∨ (r u u ∧ r v v) := by
  induction h with
  | base h => exact .inr ⟨h.1, h.2.1⟩
  | refl x => exact .inl rfl
  | symm _ ih =>
    rcases ih with e | h
    · exact .inl e.symm
    · exact .inr ⟨h.2, h.1⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with e₁ | h₁ <;> rcases ih₂ with e₂ | h₂
    · exact .inl (e₁.trans e₂)
    · subst e₁
      exact .inr h₂
    · subst e₂
      exact .inr h₁
    · exact .inr ⟨h₁.1, h₂.2⟩

theorem closure_good_right {X : Type u} {r R : X → X → Prop} {u v : X} (h : Closure (qstep r R) u v)
    (hu : r u u) : r v v := by
  rcases closure_good h with e | h'
  · subst e
    exact hu
  · exact h'.2

theorem closure_good_left {X : Type u} {r R : X → X → Prop} {u v : X} (h : Closure (qstep r R) u v)
    (hv : r v v) : r u u := by
  rcases closure_good h with e | h'
  · subst e
    exact hv
  · exact h'.1

/-- A chain of generating steps of a quotient is carried along a relation between two types
that is compatible with their relations, their quotienting relations, and total. -/
theorem closure_transport {X Y : Type u} {rX : X → X → Prop} {rY : Y → Y → Prop}
    {RX : X → X → Prop} {RY : Y → Y → Prop} (rXY : X → Y → Prop)
    (H1 : ∀ {u v y}, rX u v → rXY u y → rXY v y)
    (H2 : ∀ {x y₁ y₂}, rXY x y₁ → rXY x y₂ → rY y₁ y₂)
    (H5 : ∀ {x₁ x₂ y₁ y₂}, rX x₁ x₁ → rX x₂ x₂ → rXY x₁ y₁ → rXY x₂ y₂ → RX x₁ x₂ → RY y₁ y₂)
    (H6 : ∀ x, rX x x → ∃ y, rXY x y)
    {u v : X} (h : Closure (qstep rX RX) u v) :
    rX u u → ∀ u', rXY u u' → ∃ v', Closure (qstep rY RY) u' v' ∧ rXY v v' := by
  induction h with
  | base h =>
    intro _ u' hu'
    obtain ⟨hu, hv, h⟩ := h
    rcases h with r | r
    · exact ⟨u', .refl u', H1 r hu'⟩
    · obtain ⟨v', hv'⟩ := H6 _ hv
      exact ⟨v', .base ⟨H2 hu' hu', H2 hv' hv', .inr (H5 hu hv hu' hv' r)⟩, hv'⟩
  | refl x =>
    intro _ u' hu'
    exact ⟨u', .refl u', hu'⟩
  | symm hc ih =>
    intro hu u' hu'
    have hv := closure_good_left hc hu
    obtain ⟨v', hv'⟩ := H6 _ hv
    obtain ⟨u'', c, hu''⟩ := ih hv v' hv'
    exact ⟨v', .trans (.base ⟨H2 hu' hu', H2 hu'' hu'', .inl (H2 hu' hu'')⟩) (.symm c), hv'⟩
  | trans h₁ _ ih₁ ih₂ =>
    intro hu u' hu'
    obtain ⟨w', c₁, hw'⟩ := ih₁ hu u' hu'
    obtain ⟨v', c₂, hv'⟩ := ih₂ (closure_good_right h₁ hu) w' hw'
    exact ⟨v', .trans c₁ c₂, hv'⟩

section QuotLaws

variable {A B C : Type u} {S : Code A} {R : A → A → Prop} (hS : Laws S)
include hS

theorem gr₁ {b : Code B} (e : S.eq b) {x : A} {y : B} (r : S.rel b x y) : b.rel b y y :=
  hS.rel_trans₂ b b (hS.eq_symm₁ b e) e (hS.rel_symm₁ b e r) r

theorem gl₂ {b : Code B} (e : b.eq S) {x : A} {y : B} (r : b.rel S y x) : S.rel S x x :=
  hS.rel_trans₁ b S (hS.eq_symm₂ b e) e (hS.rel_symm₂ b e r) r

theorem quot_eq_symm₁ {b : Code B} {R' : B → B → Prop}
    (h : (Code.quot S R).eq (Code.quot b R')) : (Code.quot b R').eq (Code.quot S R) := by
  obtain ⟨e, hR, s, t⟩ := h
  have e' := hS.eq_symm₁ b e
  exact ⟨e', fun x' x y' y gx' gy' r r' =>
      (hR x x' y y' (gl₂ hS e' r) (gl₂ hS e' r') (hS.rel_symm₂ b e' r)
        (hS.rel_symm₂ b e' r')).symm,
    fun x' gx' => (t x' gx').elim fun x h => ⟨x, h.1, hS.rel_symm₁ b e h.2⟩,
    fun x gx => (s x gx).elim fun x' h => ⟨x', h.1, hS.rel_symm₁ b e h.2⟩⟩

theorem quot_eq_symm₂ {b : Code B} {R' : B → B → Prop}
    (h : (Code.quot b R').eq (Code.quot S R)) : (Code.quot S R).eq (Code.quot b R') := by
  obtain ⟨e, hR, s, t⟩ := h
  have e' := hS.eq_symm₂ b e
  exact ⟨e', fun x x' y y' gx gy r r' =>
      (hR x' x y' y (gr₁ hS e' r) (gr₁ hS e' r') (hS.rel_symm₁ b e' r)
        (hS.rel_symm₁ b e' r')).symm,
    fun x gx => (t x gx).elim fun x' h => ⟨x', h.1, hS.rel_symm₂ b e h.2⟩,
    fun x' gx' => (s x' gx').elim fun x h => ⟨x, h.1, hS.rel_symm₂ b e h.2⟩⟩

/-- Transport of a chain of `S` to `b` along an equality `quot S R = quot b R'`. -/
theorem quot_trF {b : Code B} {R' : B → B → Prop} (h : (Code.quot S R).eq (Code.quot b R'))
    {u v : A} (c : Closure (qstep (S.rel S) R) u v) (hu : S.rel S u u) (u' : B) (hu' : S.rel b u u') :
    ∃ v', Closure (qstep (b.rel b) R') u' v' ∧ S.rel b v v' := by
  obtain ⟨e, hR, s, _⟩ := h
  have eS : S.eq S := hS.eq_trans₁ b S e (hS.eq_symm₁ b e)
  exact closure_transport (S.rel b)
    (fun r h => hS.rel_trans₁ S b eS e (hS.rel_symm₁ S eS r) h)
    (fun h₁ h₂ => hS.rel_trans₂ b b (hS.eq_symm₁ b e) e (hS.rel_symm₁ b e h₁) h₂)
    (fun g₁ g₂ h₁ h₂ r => (hR _ _ _ _ g₁ g₂ h₁ h₂).mp r)
    (fun x gx => (s x gx).elim fun x' h => ⟨x', h.2⟩) c hu u' hu'

/-- Transport of a chain of `b` to `S` along an equality `quot b R' = quot S R`. -/
theorem quot_trB {b : Code B} {R' : B → B → Prop} (h : (Code.quot b R').eq (Code.quot S R))
    {u' v' : B} (c : Closure (qstep (b.rel b) R') u' v') (hu' : b.rel b u' u') (u : A)
    (hu : b.rel S u' u) : ∃ v, Closure (qstep (S.rel S) R) u v ∧ b.rel S v' v := by
  obtain ⟨e, hR, s, _⟩ := h
  have eb : b.eq b := hS.eq_trans₂ b b e (hS.eq_symm₂ b e)
  exact closure_transport (fun x' x => b.rel S x' x)
    (fun r h => hS.rel_symm₁ b (hS.eq_symm₂ b e)
      (hS.rel_trans₁ b b (hS.eq_symm₂ b e) eb (hS.rel_symm₂ b e h) r))
    (fun h₁ h₂ => hS.rel_trans₁ b S (hS.eq_symm₂ b e) e (hS.rel_symm₂ b e h₁) h₂)
    (fun g₁ g₂ h₁ h₂ r => (hR _ _ _ _ g₁ g₂ h₁ h₂).mp r)
    (fun x gx => (s x gx).elim fun x' h => ⟨x', h.2⟩) c hu' u hu

theorem quot_eq_trans₃ {B C : Type u} {S' : Code B} {S'' : Code C} {R' : B → B → Prop}
    {R'' : C → C → Prop} (h₁ : (Code.quot S' R').eq (Code.quot S'' R''))
    (h₂ : (Code.quot S'' R'').eq (Code.quot S R)) : (Code.quot S' R').eq (Code.quot S R) := by
  obtain ⟨e₁, hR₁, s₁, u₁⟩ := h₁
  obtain ⟨e₂, hR₂, s₂, u₂⟩ := h₂
  have e₁₃ := hS.eq_trans₃ S' S'' e₁ e₂
  refine ⟨e₁₃, fun x' x y' y gx' gy' r r' => ?_, fun x' gx' => ?_, fun x gx => ?_⟩
  · obtain ⟨x'', gx'', rx⟩ := u₂ x (gl₂ hS e₁₃ r)
    obtain ⟨y'', gy'', ry⟩ := u₂ y (gl₂ hS e₁₃ r')
    exact (hR₁ x' x'' y' y'' gx' gy'
      (hS.rel_trans₂ S' S'' e₁₃ (hS.eq_symm₂ S'' e₂) r (hS.rel_symm₂ S'' e₂ rx))
      (hS.rel_trans₂ S' S'' e₁₃ (hS.eq_symm₂ S'' e₂) r' (hS.rel_symm₂ S'' e₂ ry))).trans
      (hR₂ x'' x y'' y gx'' gy'' rx ry)
  · obtain ⟨x'', gx'', r₁⟩ := s₁ x' gx'
    obtain ⟨x, gx, r₂⟩ := s₂ x'' gx''
    exact ⟨x, gx, hS.rel_trans₃ S' S'' e₁ e₂ r₁ r₂⟩
  · obtain ⟨x'', gx'', r₂⟩ := u₂ x gx
    obtain ⟨x', gx', r₁⟩ := u₁ x'' gx''
    exact ⟨x', gx', hS.rel_trans₃ S' S'' e₁ e₂ r₁ r₂⟩

end QuotLaws

theorem laws_quot {A : Type u} (S : Code A) (R : A → A → Prop) (hS : Laws S) :
    Laws (Code.quot S R) where
  eq_symm₁ b h := by
    cases b with
    | quot S' R' => exact quot_eq_symm₁ hS h
    | _ => exact False.elim h
  eq_symm₂ b h := by
    cases b with
    | quot S' R' => exact quot_eq_symm₂ hS h
    | _ => exact False.elim h
  eq_trans₁ b c h₁ h₂ := by
    cases b with
    | quot S' R' => cases c with
      | quot S'' R'' =>
        obtain ⟨e₁, hR₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, hR₂, s₂, u₂⟩ := h₂
        have e₁₃ := hS.eq_trans₁ S' S'' e₁ e₂
        refine ⟨e₁₃, fun x x'' y y'' gx gy r r' => ?_, fun x gx => ?_, fun x'' gx'' => ?_⟩
        · obtain ⟨x', gx', rx⟩ := s₁ x gx
          obtain ⟨y', gy', ry⟩ := s₁ y gy
          exact (hR₁ x x' y y' gx gy rx ry).trans (hR₂ x' x'' y' y'' gx' gy'
            (hS.rel_trans₂ S' S'' (hS.eq_symm₁ S' e₁) e₁₃ (hS.rel_symm₁ S' e₁ rx) r)
            (hS.rel_trans₂ S' S'' (hS.eq_symm₁ S' e₁) e₁₃ (hS.rel_symm₁ S' e₁ ry) r'))
        · obtain ⟨x', gx', r₁⟩ := s₁ x gx
          obtain ⟨x'', gx'', r₂⟩ := s₂ x' gx'
          exact ⟨x'', gx'', hS.rel_trans₁ S' S'' e₁ e₂ r₁ r₂⟩
        · obtain ⟨x', gx', r₂⟩ := u₂ x'' gx''
          obtain ⟨x, gx, r₁⟩ := u₁ x' gx'
          exact ⟨x, gx, hS.rel_trans₁ S' S'' e₁ e₂ r₁ r₂⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ b c h₁ h₂ := by
    cases b with
    | quot S' R' => cases c with
      | quot S'' R'' =>
        obtain ⟨e₁, hR₁, s₁, u₁⟩ := h₁
        obtain ⟨e₂, hR₂, s₂, u₂⟩ := h₂
        have e₂₃ := hS.eq_trans₂ S' S'' e₁ e₂
        refine ⟨e₂₃, fun x' x'' y' y'' gx' gy' r r' => ?_, fun x' gx' => ?_, fun x'' gx'' => ?_⟩
        · obtain ⟨x, gx, rx⟩ := s₁ x' gx'
          obtain ⟨y, gy, ry⟩ := s₁ y' gy'
          exact (hR₁ x' x y' y gx' gy' rx ry).trans (hR₂ x x'' y y'' gx gy
            (hS.rel_trans₁ S' S'' (hS.eq_symm₂ S' e₁) e₂₃ (hS.rel_symm₂ S' e₁ rx) r)
            (hS.rel_trans₁ S' S'' (hS.eq_symm₂ S' e₁) e₂₃ (hS.rel_symm₂ S' e₁ ry) r'))
        · obtain ⟨x, gx, r₁⟩ := s₁ x' gx'
          obtain ⟨x'', gx'', r₂⟩ := s₂ x gx
          exact ⟨x'', gx'', hS.rel_trans₂ S' S'' e₁ e₂ r₁ r₂⟩
        · obtain ⟨x, gx, r₂⟩ := u₂ x'' gx''
          obtain ⟨x', gx', r₁⟩ := u₁ x gx
          exact ⟨x', gx', hS.rel_trans₂ S' S'' e₁ e₂ r₁ r₂⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ b c h₁ h₂ := by
    cases c with
    | quot S'' R'' => cases b with
      | quot S' R' => exact quot_eq_trans₃ hS h₁ h₂
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ b h x x' r := by
    cases b with
    | quot S' R' =>
      obtain ⟨gx, y, c, ry⟩ := r
      have e := h.1
      obtain ⟨v', c', rv'⟩ := quot_trF hS h (Closure.symm c) (closure_good_right c gx) x' ry
      exact ⟨gr₁ hS e ry, v', c', hS.rel_symm₁ S' e rv'⟩
    | _ => exact False.elim h
  rel_symm₂ b h x x' r := by
    cases b with
    | quot S' R' =>
      obtain ⟨gx', y', c', ry'⟩ := r
      have e := h.1
      obtain ⟨v, c, rv⟩ := quot_trB hS h (Closure.symm c') (closure_good_right c' gx') x ry'
      exact ⟨gl₂ hS e ry', v, c, hS.rel_symm₂ S' e rv⟩
    | _ => exact False.elim h
  rel_trans₁ b c h₁ h₂ x x' x'' r₁ r₂ := by
    cases b with
    | quot S' R' => cases c with
      | quot S'' R'' =>
        obtain ⟨gx, y, c₁, ry⟩ := r₁
        obtain ⟨gx', z', c₂, rz'⟩ := r₂
        have e₁ := h₁.1
        have e₂ := h₂.1
        have e₁' := hS.eq_symm₁ S' e₁
        obtain ⟨z, c, rz⟩ := quot_trB hS (quot_eq_symm₁ hS h₁) c₂ gx' y (hS.rel_symm₁ S' e₁ ry)
        exact ⟨gx, z, .trans c₁ c, hS.rel_trans₁ S' S'' e₁ e₂ (hS.rel_symm₂ S' e₁' rz) rz'⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ b c h₁ h₂ x' x x'' r₁ r₂ := by
    cases b with
    | quot S' R' => cases c with
      | quot S'' R'' =>
        obtain ⟨gx', y', c₁, ry'⟩ := r₁
        obtain ⟨gx, z, c₂, rz⟩ := r₂
        have e₁ := h₁.1
        have e₂ := h₂.1
        obtain ⟨w', c, rw'⟩ := quot_trF hS (quot_eq_symm₂ hS h₁) c₂ gx y'
          (hS.rel_symm₂ S' e₁ ry')
        exact ⟨gx', w', .trans c₁ c, hS.rel_trans₂ S' S'' e₁ e₂
          (hS.rel_symm₁ S' (hS.eq_symm₂ S' e₁) rw') rz⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ b c h₁ h₂ x' x'' x r₁ r₂ := by
    cases c with
    | quot S'' R'' => cases b with
      | quot S' R' =>
        obtain ⟨gx', y', c₁, ry'⟩ := r₁
        obtain ⟨gx'', z'', c₂, rz''⟩ := r₂
        have e₁ := h₁.1
        have e₂ := h₂.1
        have e₁₃ := hS.eq_trans₃ S' S'' e₁ e₂
        have eS : S.eq S := hS.eq_trans₁ S' S (hS.eq_symm₂ S' e₁₃) e₁₃
        obtain ⟨u, gu, ru⟩ := h₂.2.2.1 x'' gx''
        obtain ⟨v, c, rv⟩ := quot_trB hS h₂ c₂ gx'' u ru
        have ry'u : S'.rel S y' u := hS.rel_trans₃ S' S'' e₁ e₂ ry' ru
        obtain ⟨w', c', rw'⟩ := quot_trF hS (quot_eq_symm₂ hS (quot_eq_trans₃ hS h₁ h₂))
          c (gl₂ hS e₂ ru) y' (hS.rel_symm₂ S' e₁₃ ry'u)
        have rvx : S.rel S v x := hS.rel_trans₁ S'' S (hS.eq_symm₂ S'' e₂) e₂
          (hS.rel_symm₂ S'' e₂ rv) rz''
        exact ⟨gx', w', .trans c₁ c', hS.rel_trans₂ S' S e₁₃ eS
          (hS.rel_symm₁ S' (hS.eq_symm₂ S' e₁₃) rw') rvx⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂

/-! ### Indexed W-types -/

section IWEqLaws

variable {S S' S'' : Type u} {sc : Code S} {sc' : Code S'} {sc'' : Code S''}
  {A : S → Type u} {A' : S' → Type u} {A'' : S'' → Type u}
  {D : ∀ s, A s → Prop} {D' : ∀ s, A' s → Prop} {D'' : ∀ s, A'' s → Prop}
  {B : ∀ s (x : A s), D s x → Type u} {B' : ∀ s (x : A' s), D' s x → Type u}
  {B'' : ∀ s (x : A'' s), D'' s x → Type u}
  {a : ∀ s, Code (A s)} {a' : ∀ s, Code (A' s)} {a'' : ∀ s, Code (A'' s)}
  {b : ∀ s x (d : D s x), Code (B s x d)} {b' : ∀ s x (d : D' s x), Code (B' s x d)}
  {b'' : ∀ s x (d : D'' s x), Code (B'' s x d)}
  {E : ∀ s x (d : D s x), B s x d → Prop} {E' : ∀ s x (d : D' s x), B' s x d → Prop}
  {E'' : ∀ s x (d : D'' s x), B'' s x d → Prop}
  {nxt : ∀ s x (d : D s x), B s x d → S} {nxt' : ∀ s x (d : D' s x), B' s x d → S'}
  {nxt'' : ∀ s x (d : D'' s x), B'' s x d → S''}
  {ρA : ∀ s₁ s₂, A s₁ → A s₂ → Prop} {ρA' : ∀ s₁ s₂, A' s₁ → A' s₂ → Prop}
  {ρA'' : ∀ s₁ s₂, A'' s₁ → A'' s₂ → Prop}
  {ρB : ∀ s₁ (x₁ : A s₁) (d₁ : D s₁ x₁) s₂ (x₂ : A s₂) (d₂ : D s₂ x₂), B s₁ x₁ d₁ → B s₂ x₂ d₂ → Prop}
  {ρB' : ∀ s₁ (x₁ : A' s₁) (d₁ : D' s₁ x₁) s₂ (x₂ : A' s₂) (d₂ : D' s₂ x₂),
    B' s₁ x₁ d₁ → B' s₂ x₂ d₂ → Prop}
  {ρB'' : ∀ s₁ (x₁ : A'' s₁) (d₁ : D'' s₁ x₁) s₂ (x₂ : A'' s₂) (d₂ : D'' s₂ x₂),
    B'' s₁ x₁ d₁ → B'' s₂ x₂ d₂ → Prop}
  {s₀ : S} {s₀' : S'} {s₀'' : S''}
  {eS₁ : Prop} {eA₁ : S → S' → Prop} {eB₁ : ∀ s (x : A s) (_ : D s x) s' (x' : A' s') (_ : D' s' x'), Prop}
  {eS₂ : Prop} {eA₂ : S' → S'' → Prop}
  {eB₂ : ∀ s (x : A' s) (_ : D' s x) s' (x' : A'' s') (_ : D'' s' x'), Prop}

/-- The clauses in the other direction, from symmetry of the relations of the components. -/
theorem IWEq.symm' (h : IWEq sc sc' D D' a a' b b' E E' nxt nxt' ρA ρA' ρB ρB' s₀ s₀' eS₁ eA₁ eB₁)
    {eS : Prop} {eA : S' → S → Prop} {eB : ∀ s' (x' : A' s') (_ : D' s' x') s (x : A s) (_ : D s x), Prop}
    (hS : eS)
    (sS : ∀ s s', sc.rel sc' s s' ↔ sc'.rel sc s' s)
    (hA : ∀ s s', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' → eA s' s)
    (sA : ∀ s s' x x', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' →
      ((a s).rel (a' s') x x' ↔ (a' s').rel (a s) x' x))
    (hB : ∀ s s' x x' d d', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' → (a s).rel (a' s') x x' →
      eB s' x' d' s x d)
    (sB : ∀ s s' x x' d d' y y', sc.rel sc s s → sc'.rel sc' s' s' → sc.rel sc' s s' →
      (a s).rel (a' s') x x' → ((b s x d).rel (b' s' x' d') y y' ↔ (b' s' x' d').rel (b s x d) y' y)) :
    IWEq sc' sc D' D a' a b' b E' E nxt' nxt ρA' ρA ρB' ρB s₀' s₀ eS eA eB where
  eS := hS
  dA := h.dA'
  dB := h.dB'
  dA' := h.dA
  dB' := h.dB
  eA := fun s' s g' g r => hA s s' g g' ((sS s s').mpr r)
  eB := fun s' s x' x d' d g' g r rx =>
    have r' := (sS s s').mpr r
    hB s s' x x' d d' g g' r' ((sA s s' x x' g g' r').mpr rx)
  tS := fun s' g' => (h.tS' s' g').elim fun s ⟨g, r⟩ => ⟨s, g, (sS s s').mp r⟩
  tS' := fun s g => (h.tS s g).elim fun s' ⟨g', r⟩ => ⟨s', g', (sS s s').mp r⟩
  tA := fun s' s x' g' g r d' =>
    have r' := (sS s s').mpr r
    (h.tA' s s' x' g g' r' d').elim fun x ⟨dx, rx⟩ => ⟨x, dx, (sA s s' x x' g g' r').mp rx⟩
  tA' := fun s' s x g' g r d =>
    have r' := (sS s s').mpr r
    (h.tA s s' x g g' r' d).elim fun x' ⟨dx', rx⟩ => ⟨x', dx', (sA s s' x x' g g' r').mp rx⟩
  tB := fun s' s x' x d' d y' g' g r rx ey' =>
    have r' := (sS s s').mpr r
    have rx' := (sA s s' x x' g g' r').mpr rx
    (h.tB' s s' x x' d d' y' g g' r' rx' ey').elim fun y ⟨ey, ry⟩ =>
      ⟨y, ey, (sB s s' x x' d d' y y' g g' r' rx').mp ry⟩
  tB' := fun s' s x' x d' d y g' g r rx ey =>
    have r' := (sS s s').mpr r
    have rx' := (sA s s' x x' g g' r').mpr rx
    (h.tB s s' x x' d d' y g g' r' rx' ey).elim fun y' ⟨ey', ry⟩ =>
      ⟨y', ey', (sB s s' x x' d d' y y' g g' r' rx').mp ry⟩
  nx := fun s' s x' x d' d y' y g' g r rx ey' ey ry =>
    have r' := (sS s s').mpr r
    have rx' := (sA s s' x x' g g' r').mpr rx
    have ry' := (sB s s' x x' d d' y y' g g' r' rx').mpr ry
    (sS _ _).mp (h.nx s s' x x' d d' y y' g g' r' rx' ey ey' ry')
  rA := fun s₁' s₂' s₁ s₂ x₁' x₂' x₁ x₂ g₁' g₂' g₁ g₂ r₁ r₂ d₁' d₂' d₁ d₂ rx₁ rx₂ =>
    have r₁' := (sS s₁ s₁').mpr r₁
    have r₂' := (sS s₂ s₂').mpr r₂
    (h.rA s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' g₁ g₂ g₁' g₂' r₁' r₂' d₁ d₂ d₁' d₂'
      ((sA s₁ s₁' x₁ x₁' g₁ g₁' r₁').mpr rx₁) ((sA s₂ s₂' x₂ x₂' g₂ g₂' r₂').mpr rx₂)).symm
  rB := fun s₁' s₂' s₁ s₂ x₁' x₂' x₁ x₂ d₁' d₂' d₁ d₂ y₁' y₂' y₁ y₂ g₁' g₂' g₁ g₂ r₁ r₂ rx₁ rx₂ e₁' e₂' e₁ e₂
      ry₁ ry₂ =>
    have r₁' := (sS s₁ s₁').mpr r₁
    have r₂' := (sS s₂ s₂').mpr r₂
    have rx₁' := (sA s₁ s₁' x₁ x₁' g₁ g₁' r₁').mpr rx₁
    have rx₂' := (sA s₂ s₂' x₂ x₂' g₂ g₂' r₂').mpr rx₂
    (h.rB s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' d₁ d₂ d₁' d₂' y₁ y₂ y₁' y₂' g₁ g₂ g₁' g₂' r₁' r₂' rx₁' rx₂' e₁ e₂ e₁' e₂'
      ((sB s₁ s₁' x₁ x₁' d₁ d₁' y₁ y₁' g₁ g₁' r₁' rx₁').mpr ry₁)
      ((sB s₂ s₂' x₂ x₂' d₂ d₂' y₂ y₂' g₂ g₂' r₂' rx₂').mpr ry₂)).symm
  ix := (sS s₀ s₀').mp h.ix

/-- The clauses compose, from transitivity of the relations of the components and an index, a shape and a position
in the middle. -/
theorem IWEq.trans' (h₁ : IWEq sc sc' D D' a a' b b' E E' nxt nxt' ρA ρA' ρB ρB' s₀ s₀' eS₁ eA₁ eB₁)
    (h₂ : IWEq sc' sc'' D' D'' a' a'' b' b'' E' E'' nxt' nxt'' ρA' ρA'' ρB' ρB'' s₀' s₀'' eS₂ eA₂ eB₂)
    {eS : Prop} {eA : S → S'' → Prop}
    {eB : ∀ s (x : A s) (_ : D s x) s'' (x'' : A'' s'') (_ : D'' s'' x''), Prop}
    (hS : eS)
    (tS : ∀ s s' s'', sc.rel sc' s s' → sc'.rel sc'' s' s'' → sc.rel sc'' s s'')
    (mS : ∀ s s'', sc.rel sc s s → sc''.rel sc'' s'' s'' → sc.rel sc'' s s'' →
      ∃ s', sc'.rel sc' s' s' ∧ sc.rel sc' s s' ∧ sc'.rel sc'' s' s'')
    (hA : ∀ s s' s'', sc.rel sc s s → sc'.rel sc' s' s' → sc''.rel sc'' s'' s'' → sc.rel sc' s s' →
      sc'.rel sc'' s' s'' → eA s s'')
    (tA : ∀ s s' s'' x x' x'', sc.rel sc s s → sc'.rel sc' s' s' → sc''.rel sc'' s'' s'' → sc.rel sc' s s' →
      sc'.rel sc'' s' s'' → (a s).rel (a' s') x x' → (a' s').rel (a'' s'') x' x'' → (a s).rel (a'' s'') x x'')
    (mA : ∀ s s' s'' x x'', sc.rel sc s s → sc'.rel sc' s' s' → sc''.rel sc'' s'' s'' → sc.rel sc' s s' →
      sc'.rel sc'' s' s'' → D s x → D'' s'' x'' → (a s).rel (a'' s'') x x'' →
      ∃ x', D' s' x' ∧ (a s).rel (a' s') x x' ∧ (a' s').rel (a'' s'') x' x'')
    (hB : ∀ s s' s'' x x' x'' (d : D s x) (_ : D' s' x') (d'' : D'' s'' x''), sc.rel sc s s →
      sc'.rel sc' s' s' → sc''.rel sc'' s'' s'' →
      sc.rel sc' s s' → sc'.rel sc'' s' s'' → (a s).rel (a' s') x x' → (a' s').rel (a'' s'') x' x'' →
      eB s x d s'' x'' d'')
    (tB : ∀ s s' s'' x x' x'' d d' d'' y y' y'', sc.rel sc s s → sc'.rel sc' s' s' → sc''.rel sc'' s'' s'' →
      sc.rel sc' s s' → sc'.rel sc'' s' s'' → (a s).rel (a' s') x x' → (a' s').rel (a'' s'') x' x'' →
      (b s x d).rel (b' s' x' d') y y' → (b' s' x' d').rel (b'' s'' x'' d'') y' y'' →
      (b s x d).rel (b'' s'' x'' d'') y y'')
    (mB : ∀ s s' s'' x x' x'' d d' d'' y y'', sc.rel sc s s → sc'.rel sc' s' s' → sc''.rel sc'' s'' s'' →
      sc.rel sc' s s' → sc'.rel sc'' s' s'' → (a s).rel (a' s') x x' → (a' s').rel (a'' s'') x' x'' →
      E s x d y → E'' s'' x'' d'' y'' → (b s x d).rel (b'' s'' x'' d'') y y'' →
      ∃ y', E' s' x' d' y' ∧ (b s x d).rel (b' s' x' d') y y' ∧ (b' s' x' d').rel (b'' s'' x'' d'') y' y'') :
    IWEq sc sc'' D D'' a a'' b b'' E E'' nxt nxt'' ρA ρA'' ρB ρB'' s₀ s₀'' eS eA eB where
  eS := hS
  dA := h₁.dA
  dB := h₁.dB
  dA' := h₂.dA'
  dB' := h₂.dB'
  eA := fun s s'' g g'' r => by
    obtain ⟨s', g', r₁, r₂⟩ := mS s s'' g g'' r
    exact hA s s' s'' g g' g'' r₁ r₂
  eB := fun s s'' x x'' d d'' g g'' r rx => by
    obtain ⟨s', g', r₁, r₂⟩ := mS s s'' g g'' r
    obtain ⟨x', d', rx₁, rx₂⟩ := mA s s' s'' x x'' g g' g'' r₁ r₂ d d'' rx
    exact hB s s' s'' x x' x'' d d' d'' g g' g'' r₁ r₂ rx₁ rx₂
  tS := fun s g => by
    obtain ⟨s', g', r₁⟩ := h₁.tS s g
    obtain ⟨s'', g'', r₂⟩ := h₂.tS s' g'
    exact ⟨s'', g'', tS s s' s'' r₁ r₂⟩
  tS' := fun s'' g'' => by
    obtain ⟨s', g', r₂⟩ := h₂.tS' s'' g''
    obtain ⟨s, g, r₁⟩ := h₁.tS' s' g'
    exact ⟨s, g, tS s s' s'' r₁ r₂⟩
  tA := fun s s'' x g g'' r d => by
    obtain ⟨s', g', r₁, r₂⟩ := mS s s'' g g'' r
    obtain ⟨x', d', rx₁⟩ := h₁.tA s s' x g g' r₁ d
    obtain ⟨x'', d'', rx₂⟩ := h₂.tA s' s'' x' g' g'' r₂ d'
    exact ⟨x'', d'', tA s s' s'' x x' x'' g g' g'' r₁ r₂ rx₁ rx₂⟩
  tA' := fun s s'' x'' g g'' r d'' => by
    obtain ⟨s', g', r₁, r₂⟩ := mS s s'' g g'' r
    obtain ⟨x', d', rx₂⟩ := h₂.tA' s' s'' x'' g' g'' r₂ d''
    obtain ⟨x, d, rx₁⟩ := h₁.tA' s s' x' g g' r₁ d'
    exact ⟨x, d, tA s s' s'' x x' x'' g g' g'' r₁ r₂ rx₁ rx₂⟩
  tB := fun s s'' x x'' d d'' y g g'' r rx ey => by
    obtain ⟨s', g', r₁, r₂⟩ := mS s s'' g g'' r
    obtain ⟨x', d', rx₁, rx₂⟩ := mA s s' s'' x x'' g g' g'' r₁ r₂ d d'' rx
    obtain ⟨y', ey', ry₁⟩ := h₁.tB s s' x x' d d' y g g' r₁ rx₁ ey
    obtain ⟨y'', ey'', ry₂⟩ := h₂.tB s' s'' x' x'' d' d'' y' g' g'' r₂ rx₂ ey'
    exact ⟨y'', ey'', tB s s' s'' x x' x'' d d' d'' y y' y'' g g' g'' r₁ r₂ rx₁ rx₂ ry₁ ry₂⟩
  tB' := fun s s'' x x'' d d'' y'' g g'' r rx ey'' => by
    obtain ⟨s', g', r₁, r₂⟩ := mS s s'' g g'' r
    obtain ⟨x', d', rx₁, rx₂⟩ := mA s s' s'' x x'' g g' g'' r₁ r₂ d d'' rx
    obtain ⟨y', ey', ry₂⟩ := h₂.tB' s' s'' x' x'' d' d'' y'' g' g'' r₂ rx₂ ey''
    obtain ⟨y, ey, ry₁⟩ := h₁.tB' s s' x x' d d' y' g g' r₁ rx₁ ey'
    exact ⟨y, ey, tB s s' s'' x x' x'' d d' d'' y y' y'' g g' g'' r₁ r₂ rx₁ rx₂ ry₁ ry₂⟩
  nx := fun s s'' x x'' d d'' y y'' g g'' r rx ey ey'' ry => by
    obtain ⟨s', g', r₁, r₂⟩ := mS s s'' g g'' r
    obtain ⟨x', d', rx₁, rx₂⟩ := mA s s' s'' x x'' g g' g'' r₁ r₂ d d'' rx
    obtain ⟨y', ey', ry₁, ry₂⟩ := mB s s' s'' x x' x'' d d' d'' y y'' g g' g'' r₁ r₂ rx₁ rx₂ ey ey'' ry
    exact tS _ _ _ (h₁.nx s s' x x' d d' y y' g g' r₁ rx₁ ey ey' ry₁)
      (h₂.nx s' s'' x' x'' d' d'' y' y'' g' g'' r₂ rx₂ ey' ey'' ry₂)
  rA := fun s₁ s₂ s₁'' s₂'' x₁ x₂ x₁'' x₂'' g₁ g₂ g₁'' g₂'' r₁ r₂ d₁ d₂ d₁'' d₂'' rx₁ rx₂ => by
    obtain ⟨s₁', g₁', p₁, q₁⟩ := mS s₁ s₁'' g₁ g₁'' r₁
    obtain ⟨s₂', g₂', p₂, q₂⟩ := mS s₂ s₂'' g₂ g₂'' r₂
    obtain ⟨x₁', d₁', px₁, qx₁⟩ := mA s₁ s₁' s₁'' x₁ x₁'' g₁ g₁' g₁'' p₁ q₁ d₁ d₁'' rx₁
    obtain ⟨x₂', d₂', px₂, qx₂⟩ := mA s₂ s₂' s₂'' x₂ x₂'' g₂ g₂' g₂'' p₂ q₂ d₂ d₂'' rx₂
    exact (h₁.rA s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' g₁ g₂ g₁' g₂' p₁ p₂ d₁ d₂ d₁' d₂' px₁ px₂).trans
      (h₂.rA s₁' s₂' s₁'' s₂'' x₁' x₂' x₁'' x₂'' g₁' g₂' g₁'' g₂'' q₁ q₂ d₁' d₂' d₁'' d₂'' qx₁ qx₂)
  rB := fun s₁ s₂ s₁'' s₂'' x₁ x₂ x₁'' x₂'' d₁ d₂ d₁'' d₂'' y₁ y₂ y₁'' y₂'' g₁ g₂ g₁'' g₂'' r₁ r₂ rx₁ rx₂
      e₁ e₂ e₁'' e₂'' ry₁ ry₂ => by
    obtain ⟨s₁', g₁', p₁, q₁⟩ := mS s₁ s₁'' g₁ g₁'' r₁
    obtain ⟨s₂', g₂', p₂, q₂⟩ := mS s₂ s₂'' g₂ g₂'' r₂
    obtain ⟨x₁', d₁', px₁, qx₁⟩ := mA s₁ s₁' s₁'' x₁ x₁'' g₁ g₁' g₁'' p₁ q₁ d₁ d₁'' rx₁
    obtain ⟨x₂', d₂', px₂, qx₂⟩ := mA s₂ s₂' s₂'' x₂ x₂'' g₂ g₂' g₂'' p₂ q₂ d₂ d₂'' rx₂
    obtain ⟨y₁', e₁', py₁, qy₁⟩ :=
      mB s₁ s₁' s₁'' x₁ x₁' x₁'' d₁ d₁' d₁'' y₁ y₁'' g₁ g₁' g₁'' p₁ q₁ px₁ qx₁ e₁ e₁'' ry₁
    obtain ⟨y₂', e₂', py₂, qy₂⟩ :=
      mB s₂ s₂' s₂'' x₂ x₂' x₂'' d₂ d₂' d₂'' y₂ y₂'' g₂ g₂' g₂'' p₂ q₂ px₂ qx₂ e₂ e₂'' ry₂
    exact (h₁.rB s₁ s₂ s₁' s₂' x₁ x₂ x₁' x₂' d₁ d₂ d₁' d₂' y₁ y₂ y₁' y₂' g₁ g₂ g₁' g₂' p₁ p₂ px₁ px₂
        e₁ e₂ e₁' e₂' py₁ py₂).trans
      (h₂.rB s₁' s₂' s₁'' s₂'' x₁' x₂' x₁'' x₂'' d₁' d₂' d₁'' d₂'' y₁' y₂' y₁'' y₂'' g₁' g₂' g₁'' g₂'' q₁ q₂
        qx₁ qx₂ e₁' e₂' e₁'' e₂'' qy₁ qy₂)
  ix := tS _ _ _ h₁.ix h₂.ix

end IWEqLaws

section IWLaws

variable {A B : Type u} {S : Code A} (hS : Laws S)
include hS

theorem gl₁ {b : Code B} (e : S.eq b) {x : A} {y : B} (r : S.rel b x y) : S.rel S x x :=
  hS.rel_trans₁ b S e (hS.eq_symm₁ b e) r (hS.rel_symm₁ b e r)

theorem gr₂ {b : Code B} (e : b.eq S) {x : A} {y : B} (r : b.rel S y x) : b.rel b y y :=
  hS.rel_trans₂ b b e (hS.eq_symm₂ b e) r (hS.rel_symm₂ b e r)

end IWLaws

theorem laws_iw {S : Type u} (sc : Code S) {A : S → Type u} (D : ∀ s, A s → Prop)
    {B : ∀ s (x : A s), D s x → Type u} (a : ∀ s, Code (A s)) (b : ∀ s x (d : D s x), Code (B s x d))
    (E : ∀ s x (d : D s x), B s x d → Prop) (nxt : ∀ s x (d : D s x), B s x d → S)
    (ρA : ∀ s₁ s₂, A s₁ → A s₂ → Prop)
    (ρB : ∀ s₁ (x₁ : A s₁) (d₁ : D s₁ x₁) s₂ (x₂ : A s₂) (d₂ : D s₂ x₂), B s₁ x₁ d₁ → B s₂ x₂ d₂ → Prop)
    (s₀ : S) (hS : Laws sc) (hA : ∀ s, Laws (a s)) (hB : ∀ s x d, Laws (b s x d)) :
    Laws (Code.iw sc D a b E nxt ρA ρB s₀) where
  eq_symm₁ c h := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' =>
      have e := h.eS
      exact h.symm' (hS.eq_symm₁ sc' e)
        (fun s s' => ⟨hS.rel_symm₁ sc' e, hS.rel_symm₂ sc' (hS.eq_symm₁ sc' e)⟩)
        (fun s s' g g' r => (hA s).eq_symm₁ _ (h.eA s s' g g' r))
        (fun s s' x x' g g' r => ⟨(hA s).rel_symm₁ _ (h.eA s s' g g' r),
          (hA s).rel_symm₂ _ ((hA s).eq_symm₁ _ (h.eA s s' g g' r))⟩)
        (fun s s' x x' d d' g g' r rx => (hB s x d).eq_symm₁ _ (h.eB s s' x x' d d' g g' r rx))
        (fun s s' x x' d d' y y' g g' r rx => ⟨(hB s x d).rel_symm₁ _ (h.eB s s' x x' d d' g g' r rx),
          (hB s x d).rel_symm₂ _ ((hB s x d).eq_symm₁ _ (h.eB s s' x x' d d' g g' r rx))⟩)
    | _ => exact False.elim h
  eq_symm₂ c h := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' =>
      have e := h.eS
      exact h.symm' (hS.eq_symm₂ sc' e)
        (fun s' s => ⟨hS.rel_symm₂ sc' e, hS.rel_symm₁ sc' (hS.eq_symm₂ sc' e)⟩)
        (fun s' s g' g r => (hA s).eq_symm₂ _ (h.eA s' s g' g r))
        (fun s' s x' x g' g r => ⟨(hA s).rel_symm₂ _ (h.eA s' s g' g r),
          (hA s).rel_symm₁ _ ((hA s).eq_symm₂ _ (h.eA s' s g' g r))⟩)
        (fun s' s x' x d' d g' g r rx => (hB s x d).eq_symm₂ _ (h.eB s' s x' x d' d g' g r rx))
        (fun s' s x' x d' d y' y g' g r rx => ⟨(hB s x d).rel_symm₂ _ (h.eB s' s x' x d' d g' g r rx),
          (hB s x d).rel_symm₁ _ ((hB s x d).eq_symm₂ _ (h.eB s' s x' x d' d g' g r rx))⟩)
    | _ => exact False.elim h
  eq_trans₁ c c' h₁ h₂ := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' => cases c' with
      | iw sc'' D'' a'' b'' E'' nxt'' ρA'' ρB'' s₀'' =>
        have e₁ := h₁.eS
        have e₂ := h₂.eS
        have e₃ := hS.eq_trans₁ sc' sc'' e₁ e₂
        exact h₁.trans' h₂ e₃ (fun _ _ _ => hS.rel_trans₁ sc' sc'' e₁ e₂)
          (fun s s'' g g'' r => (h₁.tS s g).elim fun s' ⟨g', r₁⟩ =>
            ⟨s', g', r₁, hS.rel_trans₂ sc' sc'' (hS.eq_symm₁ sc' e₁) e₃ (hS.rel_symm₁ sc' e₁ r₁) r⟩)
          (fun s s' s'' g g' g'' r₁ r₂ =>
            (hA s).eq_trans₁ _ _ (h₁.eA s s' g g' r₁) (h₂.eA s' s'' g' g'' r₂))
          (fun s s' s'' x x' x'' g g' g'' r₁ r₂ =>
            (hA s).rel_trans₁ _ _ (h₁.eA s s' g g' r₁) (h₂.eA s' s'' g' g'' r₂))
          (fun s s' s'' x x'' g g' g'' r₁ r₂ d d'' rx =>
            have f₁ := h₁.eA s s' g g' r₁
            have f₃ := (hA s).eq_trans₁ _ _ f₁ (h₂.eA s' s'' g' g'' r₂)
            (h₁.tA s s' x g g' r₁ d).elim fun x' ⟨d', rx₁⟩ => ⟨x', d', rx₁,
              (hA s).rel_trans₂ _ _ ((hA s).eq_symm₁ _ f₁) f₃ ((hA s).rel_symm₁ _ f₁ rx₁) rx⟩)
          (fun s s' s'' x x' x'' d d' d'' g g' g'' r₁ r₂ rx₁ rx₂ =>
            (hB s x d).eq_trans₁ _ _ (h₁.eB s s' x x' d d' g g' r₁ rx₁)
              (h₂.eB s' s'' x' x'' d' d'' g' g'' r₂ rx₂))
          (fun s s' s'' x x' x'' d d' d'' y y' y'' g g' g'' r₁ r₂ rx₁ rx₂ =>
            (hB s x d).rel_trans₁ _ _ (h₁.eB s s' x x' d d' g g' r₁ rx₁)
              (h₂.eB s' s'' x' x'' d' d'' g' g'' r₂ rx₂))
          (fun s s' s'' x x' x'' d d' d'' y y'' g g' g'' r₁ r₂ rx₁ rx₂ ey ey'' ry =>
            have f₁ := h₁.eB s s' x x' d d' g g' r₁ rx₁
            have f₃ := (hB s x d).eq_trans₁ _ _ f₁ (h₂.eB s' s'' x' x'' d' d'' g' g'' r₂ rx₂)
            (h₁.tB s s' x x' d d' y g g' r₁ rx₁ ey).elim fun y' ⟨ey', ry₁⟩ => ⟨y', ey', ry₁,
              (hB s x d).rel_trans₂ _ _ ((hB s x d).eq_symm₁ _ f₁) f₃ ((hB s x d).rel_symm₁ _ f₁ ry₁) ry⟩)
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₂ c c' h₁ h₂ := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' => cases c' with
      | iw sc'' D'' a'' b'' E'' nxt'' ρA'' ρB'' s₀'' =>
        have e₁ := h₁.eS
        have e₂ := h₂.eS
        have e₃ := hS.eq_trans₂ sc' sc'' e₁ e₂
        exact h₁.trans' h₂ e₃ (fun _ _ _ => hS.rel_trans₂ sc' sc'' e₁ e₂)
          (fun s' s'' g' g'' r => (h₁.tS s' g').elim fun s ⟨g, r₁⟩ =>
            ⟨s, g, r₁, hS.rel_trans₁ sc' sc'' (hS.eq_symm₂ sc' e₁) e₃ (hS.rel_symm₂ sc' e₁ r₁) r⟩)
          (fun s' s s'' g' g g'' r₁ r₂ =>
            (hA s).eq_trans₂ _ _ (h₁.eA s' s g' g r₁) (h₂.eA s s'' g g'' r₂))
          (fun s' s s'' x' x x'' g' g g'' r₁ r₂ =>
            (hA s).rel_trans₂ _ _ (h₁.eA s' s g' g r₁) (h₂.eA s s'' g g'' r₂))
          (fun s' s s'' x' x'' g' g g'' r₁ r₂ d' d'' rx =>
            have f₁ := h₁.eA s' s g' g r₁
            have f₃ := (hA s).eq_trans₂ _ _ f₁ (h₂.eA s s'' g g'' r₂)
            (h₁.tA s' s x' g' g r₁ d').elim fun x ⟨d, rx₁⟩ => ⟨x, d, rx₁,
              (hA s).rel_trans₁ _ _ ((hA s).eq_symm₂ _ f₁) f₃ ((hA s).rel_symm₂ _ f₁ rx₁) rx⟩)
          (fun s' s s'' x' x x'' d' d d'' g' g g'' r₁ r₂ rx₁ rx₂ =>
            (hB s x d).eq_trans₂ _ _ (h₁.eB s' s x' x d' d g' g r₁ rx₁)
              (h₂.eB s s'' x x'' d d'' g g'' r₂ rx₂))
          (fun s' s s'' x' x x'' d' d d'' y' y y'' g' g g'' r₁ r₂ rx₁ rx₂ =>
            (hB s x d).rel_trans₂ _ _ (h₁.eB s' s x' x d' d g' g r₁ rx₁)
              (h₂.eB s s'' x x'' d d'' g g'' r₂ rx₂))
          (fun s' s s'' x' x x'' d' d d'' y' y'' g' g g'' r₁ r₂ rx₁ rx₂ ey' ey'' ry =>
            have f₁ := h₁.eB s' s x' x d' d g' g r₁ rx₁
            have f₃ := (hB s x d).eq_trans₂ _ _ f₁ (h₂.eB s s'' x x'' d d'' g g'' r₂ rx₂)
            (h₁.tB s' s x' x d' d y' g' g r₁ rx₁ ey').elim fun y ⟨ey, ry₁⟩ => ⟨y, ey, ry₁,
              (hB s x d).rel_trans₁ _ _ ((hB s x d).eq_symm₂ _ f₁) f₃ ((hB s x d).rel_symm₂ _ f₁ ry₁) ry⟩)
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  eq_trans₃ c c' h₁ h₂ := by
    cases c' with
    | iw sc'' D'' a'' b'' E'' nxt'' ρA'' ρB'' s₀'' => cases c with
      | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' =>
        have e₁ := h₁.eS
        have e₂ := h₂.eS
        have e₃ := hS.eq_trans₃ sc' sc'' e₁ e₂
        exact h₁.trans' h₂ e₃ (fun _ _ _ => hS.rel_trans₃ sc' sc'' e₁ e₂)
          (fun s' s g' g r => (h₂.tS' s g).elim fun s'' ⟨g'', r₂⟩ =>
            ⟨s'', g'', hS.rel_trans₂ sc' sc'' e₃ (hS.eq_symm₂ sc'' e₂) r (hS.rel_symm₂ sc'' e₂ r₂), r₂⟩)
          (fun s' s'' s g' g'' g r₁ r₂ =>
            (hA s).eq_trans₃ _ _ (h₁.eA s' s'' g' g'' r₁) (h₂.eA s'' s g'' g r₂))
          (fun s' s'' s x' x'' x g' g'' g r₁ r₂ =>
            (hA s).rel_trans₃ _ _ (h₁.eA s' s'' g' g'' r₁) (h₂.eA s'' s g'' g r₂))
          (fun s' s'' s x' x g' g'' g r₁ r₂ d' d rx =>
            have f₂ := h₂.eA s'' s g'' g r₂
            have f₃ := (hA s).eq_trans₃ _ _ (h₁.eA s' s'' g' g'' r₁) f₂
            (h₂.tA' s'' s x g'' g r₂ d).elim fun x'' ⟨d'', rx₂⟩ => ⟨x'', d'',
              (hA s).rel_trans₂ _ _ f₃ ((hA s).eq_symm₂ _ f₂) rx ((hA s).rel_symm₂ _ f₂ rx₂), rx₂⟩)
          (fun s' s'' s x' x'' x d' d'' d g' g'' g r₁ r₂ rx₁ rx₂ =>
            (hB s x d).eq_trans₃ _ _ (h₁.eB s' s'' x' x'' d' d'' g' g'' r₁ rx₁)
              (h₂.eB s'' s x'' x d'' d g'' g r₂ rx₂))
          (fun s' s'' s x' x'' x d' d'' d y' y'' y g' g'' g r₁ r₂ rx₁ rx₂ =>
            (hB s x d).rel_trans₃ _ _ (h₁.eB s' s'' x' x'' d' d'' g' g'' r₁ rx₁)
              (h₂.eB s'' s x'' x d'' d g'' g r₂ rx₂))
          (fun s' s'' s x' x'' x d' d'' d y' y g' g'' g r₁ r₂ rx₁ rx₂ ey' ey ry =>
            have f₂ := h₂.eB s'' s x'' x d'' d g'' g r₂ rx₂
            have f₃ := (hB s x d).eq_trans₃ _ _ (h₁.eB s' s'' x' x'' d' d'' g' g'' r₁ rx₁) f₂
            (h₂.tB' s'' s x'' x d'' d y g'' g r₂ rx₂ ey).elim fun y'' ⟨ey'', ry₂⟩ => ⟨y'', ey'',
              (hB s x d).rel_trans₂ _ _ f₃ ((hB s x d).eq_symm₂ _ f₂) ry ((hB s x d).rel_symm₂ _ f₂ ry₂),
              ry₂⟩)
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂
  rel_symm₁ c h T T' r := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' =>
      have e := h.eS
      exact ⟨IWRel.symm (fun s s' => hS.rel_symm₁ sc' e)
        (fun s s' x x' rs rx =>
          (hA s).rel_symm₁ _ (h.eA s s' (gl₁ hS e rs) (gr₁ hS e rs) rs) rx)
        (fun s x d s' x' d' y y' rs rx ry =>
          (hB s x d).rel_symm₂ _ ((hB s x d).eq_symm₁ _
            (h.eB s s' x x' d d' (gl₁ hS e rs) (gr₁ hS e rs) rs rx)) ry) r.1, r.2.2, r.2.1⟩
    | _ => exact False.elim h
  rel_symm₂ c h T T' r := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' =>
      have e := h.eS
      exact ⟨IWRel.symm (fun s' s => hS.rel_symm₂ sc' e)
        (fun s' s x' x rs rx =>
          (hA s).rel_symm₂ _ (h.eA s' s (gr₂ hS e rs) (gl₂ hS e rs) rs) rx)
        (fun s' x' d' s x d y' y rs rx ry =>
          (hB s x d).rel_symm₁ _ ((hB s x d).eq_symm₂ _
            (h.eB s' s x' x d' d (gr₂ hS e rs) (gl₂ hS e rs) rs rx)) ry) r.1, r.2.2, r.2.1⟩
    | _ => exact False.elim h
  rel_trans₁ c c' h₁ h₂ T T' T'' r₁ r₂ := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' => cases c' with
      | iw sc'' D'' a'' b'' E'' nxt'' ρA'' ρB'' s₀'' =>
        have e₁ := h₁.eS
        have e₂ := h₂.eS
        have e₃ := hS.eq_trans₁ sc' sc'' e₁ e₂
        have tS := fun {s s' s''} => hS.rel_trans₁ sc' sc'' e₁ e₂ (x := s) (y := s') (z := s'')
        refine ⟨IWRel.trans (rs₁ := sc.rel sc') (rs₂ := sc'.rel sc'') (rs₃ := sc.rel sc'')
          (fun _ _ _ => tS)
          (fun s s' s'' x x' x'' q₁ q₂ => (hA s).rel_trans₁ _ _
            (h₁.eA s s' (gl₁ hS e₁ q₁) (gr₁ hS e₁ q₁) q₁)
            (h₂.eA s' s'' (gr₁ hS e₁ q₁) (gr₁ hS e₃ (tS q₁ q₂)) q₂))
          (fun s x d s' x' d' s'' x'' d'' y y'' q₁ q₂ rx₁ rx₂ ey ey'' ry => ?_) r₁.1 r₂.1, r₁.2.1, r₂.2.2⟩
        have g := gl₁ hS e₁ q₁
        have g' := gr₁ hS e₁ q₁
        have g'' := gr₁ hS e₃ (tS q₁ q₂)
        have f₁ := h₁.eB s s' x x' d d' g g' q₁ rx₁
        have f₃ := (hB s x d).eq_trans₁ _ _ f₁ (h₂.eB s' s'' x' x'' d' d'' g' g'' q₂ rx₂)
        obtain ⟨y', ey', ry₁⟩ := h₁.tB s s' x x' d d' y g g' q₁ rx₁ ey
        exact ⟨y', ey', ry₁,
          (hB s x d).rel_trans₂ _ _ ((hB s x d).eq_symm₁ _ f₁) f₃ ((hB s x d).rel_symm₁ _ f₁ ry₁) ry⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₂ c c' h₁ h₂ T' T T'' r₁ r₂ := by
    cases c with
    | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' => cases c' with
      | iw sc'' D'' a'' b'' E'' nxt'' ρA'' ρB'' s₀'' =>
        have e₁ := h₁.eS
        have e₂ := h₂.eS
        refine ⟨IWRel.trans (rs₁ := sc'.rel sc) (rs₂ := sc.rel sc'') (rs₃ := sc'.rel sc'')
          (fun _ _ _ => hS.rel_trans₂ sc' sc'' e₁ e₂)
          (fun s' s s'' x' x x'' q₁ q₂ => (hA s).rel_trans₂ _ _
            (h₁.eA s' s (gr₂ hS e₁ q₁) (gl₂ hS e₁ q₁) q₁)
            (h₂.eA s s'' (gl₂ hS e₁ q₁) (gr₁ hS e₂ q₂) q₂))
          (fun s' x' d' s x d s'' x'' d'' y' y'' q₁ q₂ rx₁ rx₂ ey' ey'' ry => ?_) r₁.1 r₂.1, r₁.2.1, r₂.2.2⟩
        have g' := gr₂ hS e₁ q₁
        have g := gl₂ hS e₁ q₁
        have g'' := gr₁ hS e₂ q₂
        have f₁ := h₁.eB s' s x' x d' d g' g q₁ rx₁
        have f₃ := (hB s x d).eq_trans₂ _ _ f₁ (h₂.eB s s'' x x'' d d'' g g'' q₂ rx₂)
        obtain ⟨y, ey, ry₁⟩ := h₁.tB s' s x' x d' d y' g' g q₁ rx₁ ey'
        exact ⟨y, ey, ry₁,
          (hB s x d).rel_trans₁ _ _ ((hB s x d).eq_symm₂ _ f₁) f₃ ((hB s x d).rel_symm₂ _ f₁ ry₁) ry⟩
      | _ => exact False.elim h₂
    | _ => exact False.elim h₁
  rel_trans₃ c c' h₁ h₂ T' T'' T r₁ r₂ := by
    cases c' with
    | iw sc'' D'' a'' b'' E'' nxt'' ρA'' ρB'' s₀'' => cases c with
      | iw sc' D' a' b' E' nxt' ρA' ρB' s₀' =>
        have e₁ := h₁.eS
        have e₂ := h₂.eS
        have e₃ := hS.eq_trans₃ sc' sc'' e₁ e₂
        have tS := fun {s' s'' s} => hS.rel_trans₃ sc' sc'' e₁ e₂ (x := s') (y := s'') (z := s)
        refine ⟨IWRel.trans (rs₁ := sc'.rel sc'') (rs₂ := sc''.rel sc) (rs₃ := sc'.rel sc)
          (fun _ _ _ => tS)
          (fun s' s'' s x' x'' x q₁ q₂ => (hA s).rel_trans₃ _ _
            (h₁.eA s' s'' (gr₂ hS e₃ (tS q₁ q₂)) (gr₂ hS e₂ q₂) q₁)
            (h₂.eA s'' s (gr₂ hS e₂ q₂) (gl₂ hS e₂ q₂) q₂))
          (fun s' x' d' s'' x'' d'' s x d y' y q₁ q₂ rx₁ rx₂ ey' ey ry => ?_) r₁.1 r₂.1, r₁.2.1, r₂.2.2⟩
        have g' := gr₂ hS e₃ (tS q₁ q₂)
        have g'' := gr₂ hS e₂ q₂
        have g := gl₂ hS e₂ q₂
        have f₂ := h₂.eB s'' s x'' x d'' d g'' g q₂ rx₂
        have f₃ := (hB s x d).eq_trans₃ _ _ (h₁.eB s' s'' x' x'' d' d'' g' g'' q₁ rx₁) f₂
        obtain ⟨y'', ey'', ry₂⟩ := h₂.tB' s'' s x'' x d'' d y g'' g q₂ rx₂ ey
        exact ⟨y'', ey'',
          (hB s x d).rel_trans₂ _ _ f₃ ((hB s x d).eq_symm₂ _ f₂) ry ((hB s x d).rel_symm₂ _ f₂ ry₂), ry₂⟩
      | _ => exact False.elim h₁
    | _ => exact False.elim h₂

/-- Every code satisfies the laws. -/
theorem laws : ∀ {A : Type u} (a : Code A), Laws a := by
  intro A a
  induction a with
  | unit => exact laws_unit
  | prop => exact laws_prop
  | embed X => exact laws_embed X
  | pi D S T hS hT => exact laws_pi D S T hS hT
  | sigma D S T hS hT => exact laws_sigma D S T hS hT
  | sum S R hS hR => exact laws_sum S R hS hR
  | id S x y hS => exact laws_id S x y hS
  | quot S R hS => exact laws_quot S R hS
  | iw sc D a b E nxt ρA ρB s₀ hS hA hB => exact laws_iw sc D a b E nxt ρA ρB s₀ hS hA hB

/-! ## Consequences of the laws -/

section Consequences

variable {A B C : Type u} {a : Code A} {b : Code B} {c : Code C}

theorem eq_symm (h : a.eq b) : b.eq a := (laws a).eq_symm₁ b h

theorem eq_trans (h₁ : a.eq b) (h₂ : b.eq c) : a.eq c := (laws a).eq_trans₁ b c h₁ h₂

theorem rel_symm (h : a.eq b) {x : A} {y : B} (r : a.rel b x y) : b.rel a y x :=
  (laws a).rel_symm₁ b h r

theorem rel_trans (h₁ : a.eq b) (h₂ : b.eq c) {x : A} {y : B} {z : C} (r₁ : a.rel b x y)
    (r₂ : b.rel c y z) : a.rel c x z :=
  (laws a).rel_trans₁ b c h₁ h₂ r₁ r₂

/-- A code to which some code is equal is equal to itself. -/
theorem eq_right (h : a.eq b) : b.eq b := eq_trans (eq_symm h) h

/-- An element related to some element is an element. -/
theorem rel_left (h : a.eq b) {x : A} {y : B} (r : a.rel b x y) : a.rel a x x :=
  rel_trans h (eq_symm h) r (rel_symm h r)

/-- An element to which some element is related is an element. -/
theorem rel_right (h : a.eq b) {x : A} {y : B} (r : a.rel b x y) : b.rel b y y :=
  rel_trans (eq_symm h) h (rel_symm h r) r

end Consequences

end Code

end Sheaf
