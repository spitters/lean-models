/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Formers

/-!
# Codes for the types of the models of sets and of families over groupoids

`Code.U ℓ` is the collection of the types of level `ℓ` used by the set model
(`Cwf/Instances/Set.lean`) and by the model of families over groupoids
(`Cwf/Instances/Groupoid.lean`): the propositions at level `0`, all of `Type u` at each level
`ℓ + 1`. `Code.El` is the decoding. The formers on codes come with an isomorphism between the
decoding of the code and the type it codes (`Iso`; `Cwf` does not import Mathlib's `Equiv`).

The levels `ℓ + 1` are not a hierarchy (they are all `Type u`), so these instances have no
universe tower `CwF.Univ`: `Type u` has no code in `Type u`. A tower whose levels are closed under
the formers needs a sequence of universes inside one universe, which Lean does not prove to exist.

Nothing here uses `Classical.choice`.
-/

namespace Cwf

universe u v

/-- **An isomorphism of types**: two maps, inverse to each other. -/
structure Iso (X : Type u) (Y : Type v) where
  /-- The map. -/
  to : X → Y
  /-- The inverse. -/
  inv : Y → X
  inv_to : ∀ x, inv (to x) = x
  to_inv : ∀ y, to (inv y) = y

namespace Iso

/-- The identity isomorphism. -/
def refl (X : Type u) : Iso X X := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

theorem to_injective {X : Type u} {Y : Type v} (e : Iso X Y) {x x' : X} (h : e.to x = e.to x') :
    x = x' := by
  rw [← e.inv_to x, h, e.inv_to]

end Iso

namespace Code

/-- The types of level `ℓ`: propositions at `0`, all types of `Type u` above. -/
def U : Nat → Type (u + 1)
  | 0 => ULift.{u + 1} Prop
  | _ + 1 => Type u

/-- The elements of a type of level `ℓ`. -/
def El : {ℓ : Nat} → U.{u} ℓ → Type u
  | 0, P => ULift.{u} (PLift P.down)
  | _ + 1, A => A

/-- Proof irrelevance at level `0`. -/
theorem el_prop {P : U.{u} 0} (x y : El P) : x = y := by
  obtain ⟨⟨_⟩⟩ := x
  obtain ⟨⟨_⟩⟩ := y
  rfl

/-! ## Propositions -/

/-- The code of a proposition. -/
def prop (P : Prop) : U.{u} 0 := ULift.up P

/-- A proof as an element. -/
def prove {P : Prop} (h : P) : El (prop.{u} P) := ULift.up (PLift.up h)

/-- An element as a proof. -/
theorem holds {P : Prop} (x : El (prop.{u} P)) : P := x.down.down

/-- Propositional extensionality for codes. -/
theorem prop_ext {P Q : U.{u} 0} (f : El P → El Q) (g : El Q → El P) : P = Q := by
  have h : P.down = Q.down :=
    propext ⟨fun x => (f ⟨⟨x⟩⟩).down.down, fun y => (g ⟨⟨y⟩⟩).down.down⟩
  exact congrArg ULift.up h

/-! ## Types of positive level -/

/-- The code of a type, at a positive level. -/
def ofType : (ℓ : Nat) → 0 < ℓ → Type u → U.{u} ℓ
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _, X => X

/-- The code decodes to the type. -/
def ofTypeIso : (ℓ : Nat) → (h : 0 < ℓ) → (X : Type u) → Iso (El (ofType ℓ h X)) X
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _, X => Iso.refl X

/-! ## Dependent products -/

theorem imax_pos (ℓ n : Nat) : 0 < Level.imax ℓ (n + 1) :=
  Nat.pos_of_ne_zero fun h => Nat.succ_ne_zero n (PiRule.eq_zero (r := Level.imax) h)

/-- The code of a dependent product: a universally quantified proposition when the codomain is a
family of propositions. -/
def pi : {ℓ ℓ' : Nat} → (A : U.{u} ℓ) → (El A → U.{u} ℓ') → U.{u} (Level.imax ℓ ℓ')
  | _, 0, A, B => prop (∀ a : El A, (B a).down)
  | ℓ, n + 1, A, B => ofType (Level.imax ℓ (n + 1)) (imax_pos ℓ n) (∀ a : El A, El (B a))

/-- The product's code decodes to the dependent functions. -/
def piIso : {ℓ ℓ' : Nat} → (A : U.{u} ℓ) → (B : El A → U.{u} ℓ') →
    Iso (El (pi A B)) (∀ a : El A, El (B a))
  | _, 0, _, _ =>
    { to := fun f a => ⟨⟨(holds f) a⟩⟩
      inv := fun f => prove fun a => (f a).down.down
      inv_to := fun _ => el_prop _ _
      to_inv := fun _ => funext fun _ => el_prop _ _ }
  | ℓ, n + 1, _, _ => ofTypeIso (Level.imax ℓ (n + 1)) (imax_pos ℓ n) _

/-! ## Dependent sums and quotients -/

theorem max_pos (ℓ : Nat) : 0 < max 1 ℓ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left 1 ℓ)

/-- The code of a dependent sum. -/
def sig {ℓ ℓ' : Nat} (A : U.{u} ℓ) (B : El A → U.{u} ℓ') : U.{u} (max 1 (max ℓ ℓ')) :=
  ofType _ (max_pos _) (Σ a : El A, El (B a))

/-- The sum's code decodes to the pairs. -/
def sigIso {ℓ ℓ' : Nat} (A : U.{u} ℓ) (B : El A → U.{u} ℓ') :
    Iso (El (sig A B)) (Σ a : El A, El (B a)) :=
  ofTypeIso _ _ _

/-- The code of a quotient. -/
def quot {ℓ : Nat} (A : U.{u} ℓ) (R : El A → El A → U.{u} 0) : U.{u} (max 1 ℓ) :=
  ofType _ (max_pos _) (Quot fun a b => Nonempty (El (R a b)))

/-- The quotient's code decodes to the quotient. -/
def quotIso {ℓ : Nat} (A : U.{u} ℓ) (R : El A → El A → U.{u} 0) :
    Iso (El (quot A R)) (Quot fun a b => Nonempty (El (R a b))) :=
  ofTypeIso _ _ _

/-- The code of the booleans. -/
def bool : U.{u} 1 := ULift.{u} Bool

/-! ## Casts along equations of codes -/

/-- The cast of an element along an equation of codes. -/
abbrev castEl {ℓ : Nat} {A B : U.{u} ℓ} (h : A = B) (x : El A) : El B := cast (congrArg El h) x

theorem castEl_heq {ℓ : Nat} {A B : U.{u} ℓ} (h : A = B) (x : El A) : HEq (castEl h x) x :=
  cast_heq _ _

/-- Equality of pointed codes. -/
theorem sigma_ext {ℓ : Nat} {s t : Σ A : U.{u} ℓ, El A} (h : s.1 = t.1) (h' : HEq s.2 t.2) :
    s = t := by
  obtain ⟨a, x⟩ := s
  obtain ⟨b, y⟩ := t
  cases h
  cases h'
  rfl

/-- The elements of equal pointed codes. -/
theorem sigma_snd {ℓ : Nat} {s t : Σ A : U.{u} ℓ, El A} (h : s = t) : HEq s.2 t.2 := by
  subst h
  rfl

theorem castEl_congr{ℓ : Nat} {s t : Σ A : U.{u} ℓ, El A} (e : s = t) {X : U.{u} ℓ}
    (h₁ : s.1 = X) (h₂ : t.1 = X) : castEl h₁ s.2 = castEl h₂ t.2 := by
  subst e
  rfl

end Code

end Cwf
