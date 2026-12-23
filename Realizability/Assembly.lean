/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.CombinatoryAlgebra
import Realizability.ApplicativeStructure
import Cwf.Cat

/-!
# The category of assemblies

An assembly over a partial combinatory algebra `P` is a type with a relation between its elements and
values of `P`, their realizers, such that every element has a realizer (van Oosten, *Realizability*,
§1.5). A map of assemblies is a function for which one value sends every realizer of `x` to a realizer
of the image of `x` (`TrackedMap`). `Tracked` states this for sections of a family of assemblies; a map
is a section of a constant family. `assemblyCat P` is the category of assemblies.

For a proposition `p` the assembly `nabla P p` has the proofs of `p` as elements, and every value
realizes them.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w w'

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- **An assembly over the PCA `P`**: a carrier, a realizer relation with values as realizers,
every element realised. -/
structure Assembly : Type (max u (w + 1)) where
  /-- The carrier. -/
  X : Type w
  /-- The realizer relation. -/
  R : X → A.V → Prop
  /-- Every element is realised. -/
  total : ∀ x, ∃ a, R x a
  /-- Every realizer is a value. -/
  val : ∀ x a, R x a → P.D a

variable {P}

/-- **A tracked section** of the family `Y` over the assembly `X`: one value `r` sends every
realizer of `x` to a realizer of `s x`. -/
def Tracked (X : Assembly.{u, w} P) (Y : X.X → Assembly.{u, w'} P) (s : (x : X.X) → (Y x).X) : Prop :=
  ∃ r, P.D r ∧ ∀ x a, X.R x a → ∃ b, A.app r a b ∧ (Y x).R (s x) b

/-- The identity is tracked (by `ident`). -/
theorem Tracked.id (X : Assembly.{u, w} P) : Tracked X (fun _ => X) (fun x => x) := by
  obtain ⟨f, hfD, hf⟩ := P.ident
  exact ⟨f, hfD, fun x a ha => ⟨a, (hf (X.val x a ha)).mpr rfl, ha⟩⟩

/-- **Tracked sections compose** (by `compose`). -/
theorem Tracked.comp {X : Assembly.{u, w} P} {Y : Assembly.{u, w} P} {Z : Y.X → Assembly.{u, w'} P}
    {f : X.X → Y.X} {g : (y : Y.X) → (Z y).X} (hf : Tracked X (fun _ => Y) f) (hg : Tracked Y Z g) :
    Tracked X (fun x => Z (f x)) (fun x => g (f x)) := by
  obtain ⟨r₁, h₁, hr₁⟩ := hf
  obtain ⟨r₂, h₂, hr₂⟩ := hg
  obtain ⟨c, hcD, hc⟩ := P.compose h₁ h₂
  refine ⟨c, hcD, fun x a ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := hr₁ x a ha
  obtain ⟨d, hd, hd'⟩ := hr₂ (f x) b hb'
  exact ⟨d, (hc (X.val x a ha)).mpr ⟨b, hb, hd⟩, hd'⟩

/-- **A tracked map** between assemblies over `P`. -/
structure TrackedMap (X Y : Assembly.{u, w} P) : Type w where
  /-- The function. -/
  f : X.X → Y.X
  /-- One value tracks it. -/
  tracked : Tracked X (fun _ => Y) f

@[ext] theorem TrackedMap.ext {X Y : Assembly.{u, w} P} {h k : TrackedMap X Y} (e : h.f = k.f) : h = k := by
  cases h; cases k; cases e; rfl

variable (P)

/-- **The category of assemblies over `P`.** -/
@[reducible] def assemblyCat : Cat.{max u (w + 1), w} where
  Obj := Assembly.{u, w} P
  Hom X Y := TrackedMap X Y
  id X := ⟨fun x => x, Tracked.id X⟩
  comp f g := ⟨fun x => g.f (f.f x), Tracked.comp f.tracked g.tracked⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- **The ∇ assembly of a proposition**: carrier `ULift (PLift p)`, realised by every value. -/
def nabla (p : Prop) : Assembly.{u, w} P where
  X := ULift.{w} (PLift p)
  R _ a := P.D a
  total _ := ⟨P.k, P.k_D⟩
  val _ _ h := h

/-- The terminal assembly. -/
def one : Assembly.{u, w} P where
  X := PUnit.{w + 1}
  R _ a := P.D a
  total _ := ⟨P.k, P.k_D⟩
  val _ _ h := h

variable {P}

/-- Every value-producing constant map into a ∇ assembly is tracked (by `ident`): a map into
`nabla p` or `one` needs no computation. -/
theorem Tracked.toNablaLike {X : Assembly.{u, w} P} {Y : X.X → Assembly.{u, w'} P}
    (hY : ∀ x y a, P.D a → (Y x).R y a) (s : (x : X.X) → (Y x).X) : Tracked X Y s := by
  obtain ⟨f, hfD, hf⟩ := P.ident
  exact ⟨f, hfD, fun x a ha =>
    ⟨a, (hf (X.val x a ha)).mpr rfl, hY x (s x) a (X.val x a ha)⟩⟩

end Realizability
