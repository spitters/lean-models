/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Instances.Cont

/-!
# Relations of containers

A relation between the containers `X` and `Y` relates **shapes** `x : X.S` and `y : Y.S`, and over a
proof that they are related it relates **positions** `p : X.P x` and `q : Y.P y` (`ContRel`). Two
morphisms are related (`RelHom`) when they send related shapes to related shapes, and send related
positions of the target back to related positions of the source. This is a container in the
category of relations: containers over the relational model, and not a gluing of the container
model.

* `relCat`: containers with relations and related pairs of morphisms, with the projection `ends` to
  pairs of containers.
* `eqRel`: the equality relation; every morphism is related to itself (`eqRel_hom`).
* `pt_iff`: a global point of a container is a shape **without positions**. So gluing the container
  model along its global points (`glueCwF`) relates only these shapes.
* `no_pt`: a container all of whose shapes have a position has no global point, so its relation in the
  glued model is empty.

Counterpart: relations of containers as types over the walking edge in the polynomial model over
the model of reflexive graphs (R. Atkey, N. Ghani, P. Johann, POPL 2014, for the base).
-/

namespace Cwf

universe u v

namespace ContF

open Cat

/-- **A relation of containers**: on shapes, and over related shapes on positions. -/
structure ContRel (X Y : Cont.{u}) : Type (max u (v + 1)) where
  /-- The relation of the shapes. -/
  sh : X.S → Y.S → Type v
  /-- The relation of the positions over related shapes. -/
  pos : {x : X.S} → {y : Y.S} → sh x y → X.P x → Y.P y → Prop

/-- The relation of the elements: related shapes, and related positions of these shapes are sent to
related elements of `Q` and `Q'`. -/
structure EltRel {Q Q' : Type u} (E : Q → Q' → Prop) {X Y : Cont.{u}} (R : ContRel.{u, v} X Y)
    (x : Elt Q X) (y : Elt Q' Y) : Type v where
  /-- The shapes are related. -/
  sh : R.sh x.sh y.sh
  pos : ∀ p q, R.pos sh p q → E (x.pos p) (y.pos q)

/-- **Related morphisms**: at related shapes, related elements for the relation of the positions
of the source. -/
abbrev RelHom {X Y X' Y' : Cont.{u}} (R : ContRel.{u, v} X Y) (R' : ContRel.{u, v} X' Y')
    (f : contCat.Hom X X') (g : contCat.Hom Y Y') : Type (max u v) :=
  ∀ (x : X.S) (y : Y.S) (r : R.sh x y), EltRel (R.pos r) R' (f x) (g y)

/-- A pair of containers with a relation. -/
structure RCont : Type (max (u + 1) (v + 1)) where
  /-- The first container. -/
  fst : Cont.{u}
  /-- The second container. -/
  snd : Cont.{u}
  /-- The relation. -/
  rel : ContRel.{u, v} fst snd

/-- A pair of related morphisms. -/
structure RHomC (A B : RCont.{u, v}) : Type (max u v) where
  /-- The first morphism. -/
  fst : contCat.Hom A.fst B.fst
  /-- The second morphism. -/
  snd : contCat.Hom A.snd B.snd
  /-- They are related. -/
  rel : RelHom A.rel B.rel fst snd

set_option linter.checkUnivs false in
/-- **The category of containers with relations.** -/
@[reducible] def relCat : Cat.{max (u + 1) (v + 1), max u v} where
  Obj := RCont.{u, v}
  Hom := RHomC
  id A := ⟨contCat.id A.fst, contCat.id A.snd, fun _ _ r => ⟨r, fun _ _ h => h⟩⟩
  comp f g := ⟨contCat.comp f.fst g.fst, contCat.comp f.snd g.snd, fun x y r =>
    let s := f.rel x y r
    let t := g.rel _ _ s.sh
    ⟨t.sh, fun p q h => s.pos _ _ (t.pos p q h)⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The two containers of a relation. -/
@[reducible] def ends : Functor relCat.{u, v} (prodCat contCat.{u} contCat.{u}) where
  obj A := (A.fst, A.snd)
  map f := (f.fst, f.snd)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The equality relation of a container. -/
def eqRel (X : Cont.{u}) : ContRel.{u, u} X X where
  sh x y := ULift (PLift (x = y))
  pos {_ _} h p q := h.down.down ▸ p = q

/-- **Every morphism of containers preserves equality.** -/
def eqRel_hom {X Y : Cont.{u}} (f : contCat.Hom X Y) : RelHom (eqRel X) (eqRel Y) f f :=
  fun x y r =>
    { sh := ⟨⟨congrArg (fun x => (f x).sh) r.down.down⟩⟩
      pos := by
        obtain ⟨⟨h⟩⟩ := r
        subst h
        intro p q (h : p = q)
        subst h
        rfl }

/-! ## Global points -/

/-- **A global point of a container is a shape without positions.** -/
theorem pt_iff (X : Cont.{u}) (s : X.S) :
    (∃ γ : contCat.Hom cwf.one X, (γ PUnit.unit).sh = s) ↔ (X.P s → False) := by
  constructor
  · intro ⟨γ, h⟩ p
    subst h
    exact ((γ PUnit.unit).pos p).elim
  · intro h
    exact ⟨fun _ => ⟨s, fun p => (h p).elim⟩, rfl⟩

/-- A container all of whose shapes have a position has no global point. -/
theorem no_pt (X : Cont.{u}) (h : ∀ s, Nonempty (X.P s)) (γ : contCat.Hom cwf.one X) : False :=
  let ⟨p⟩ := h (γ PUnit.unit).sh
  ((γ PUnit.unit).pos p).elim

end ContF

end Cwf
