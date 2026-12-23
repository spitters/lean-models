/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.FamilyProduct

/-!
# Filters and germs

A filter `F` on an index type `I` (`SetFilter`; its sets are predicates on `I`) gives an equivalence
relation on families over `I`: two families are equal modulo `F` when they agree on a set of `F`
(`germRel`). A germ is a class of this relation (`Germ`), and functions of one and of two variables
act on germs at each index (`Germ.map`, `Germ.map₂`).

These are the germs of the filter quotient of a topos (Johnstone, *Sketches of an Elephant*); for
sets they form the reduced product of the family.
-/

namespace Cwf

open Cat

universe uI u v w w₁ w₂ w₃

/-! ## Filters -/

/-- **A filter on `I`**: an upward closed family of sets (predicates) containing the whole set and
closed under binary intersection. -/
structure SetFilter (I : Type uI) where
  /-- The sets of the filter. -/
  mem : (I → Prop) → Prop
  univ_mem : mem fun _ => True
  mono : ∀ {A B : I → Prop}, mem A → (∀ i, A i → B i) → mem B
  inter_mem : ∀ {A B : I → Prop}, mem A → mem B → mem fun i => A i ∧ B i

namespace SetFilter

variable {I : Type uI} (F : SetFilter I)

/-- A filter is proper when it does not contain the empty set. -/
def Proper : Prop := ¬ F.mem fun _ => False

/-- **An ultrafilter**: a proper filter containing every set or its complement. -/
def IsUltra : Prop := F.Proper ∧ ∀ A : I → Prop, F.mem A ∨ F.mem fun i => ¬ A i

/-- The filter containing only the whole set. -/
def top (I : Type uI) : SetFilter I where
  mem A := ∀ i, A i
  univ_mem _ := trivial
  mono h f i := f i (h i)
  inter_mem h1 h2 i := ⟨h1 i, h2 i⟩

/-- The principal filter at `i₀`. -/
def principal (i₀ : I) : SetFilter I where
  mem A := A i₀
  univ_mem := trivial
  mono h f := f _ h
  inter_mem h1 h2 := ⟨h1, h2⟩

/-! ## Germs -/

/-- Two families are **equal modulo `F`** when they agree on a set of `F`. -/
def germRel {β : I → Type w} (f g : ∀ i, β i) : Prop := F.mem fun i => f i = g i

theorem germRel_equivalence (β : I → Type w) : Equivalence (F.germRel (β := β)) :=
  ⟨fun _ => F.mono F.univ_mem fun _ _ => rfl, fun h => F.mono h fun _ e => e.symm,
    fun h1 h2 => F.mono (F.inter_mem h1 h2) fun _ e => e.1.trans e.2⟩

/-- The setoid of families modulo `F`. -/
def germSetoid (β : I → Type w) : Setoid (∀ i, β i) := ⟨F.germRel, F.germRel_equivalence β⟩

/-- **The germs of families modulo `F`.** -/
def Germ (β : I → Type w) : Type (max uI w) := Quotient (F.germSetoid β)

/-- The germ of a family. -/
def germ {β : I → Type w} (f : ∀ i, β i) : F.Germ β := Quotient.mk (F.germSetoid β) f

/-- The componentwise map of germs along a family of functions. -/
def Germ.map {β : I → Type w₁} {γ : I → Type w₂} (φ : ∀ i, β i → γ i) : F.Germ β → F.Germ γ :=
  Quotient.map (fun f i => φ i (f i)) fun _ _ h => F.mono h fun i e => congrArg (φ i) e

/-- The componentwise map of germs along a family of binary functions. -/
def Germ.map₂ {β : I → Type w₁} {γ : I → Type w₂} {δ : I → Type w₃}
    (φ : ∀ i, β i → γ i → δ i) :
    F.Germ β → F.Germ γ → F.Germ δ :=
  Quotient.map₂ (fun f g i => φ i (f i) (g i)) fun _ _ h _ _ h' =>
    F.mono (F.inter_mem h h') fun i e => congr (congrArg (φ i) e.1) e.2

end SetFilter

end Cwf
