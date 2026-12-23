/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Classical
import Sheaf.Universe

/-!
# The topology of Friedman's translation

For a proposition `A`, `Topology.friedman A` is the Lawvere–Tierney topology `j_A(S) = (S ⇒ A) ⇒ A` on the sieves of a
preorder, with `A` as a constant sieve: a stage `q` is in the closure of `S` when for every `r ≤ q`, if every member of `S`
below `r` gives `A`, then `A`. In topos theory it is the quasi-closed topology of `A` (S. Mac Lane, I. Moerdijk, *Sheaves in
Geometry and Logic*, 1992, VI.1). For `A = False` it is double negation. Its laws use neither excluded middle nor `propext`.

* `Topology.Pointed K A`: a dense sieve gives `A` as soon as each of its members does; `Topology.friedman A` has this property
  (`Topology.friedman_pointed`).

The passage from `¬` to `⇒ A` is that of H. Friedman, *Classically and intuitionistically provably recursive functions*
(1978).
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf

variable {K : BasePreorder.{u}}

/-! ## The closure -/

/-- The A-translation closure of a sieve: `q` is in it when at every `r ≤ q`, `A` follows from
`A` at every member of the sieve below `r`. -/
def Sieve.friedman (A : Prop) {p : K.P} (S : Sieve K p) : Sieve K p :=
  ⟨fun q h => ∀ r (k : K.le r q),
      (∀ s (k' : K.le s r), S.1 s (K.trans k' (K.trans k h)) → A) → A,
    fun _ _ _ h₂ x r k => x r (K.trans k h₂)⟩

/-- **The A-translation topology** (`j_A(S) = (S ⇒ A) ⇒ A`). Not an instance. -/
@[reducible] def _root_.Sheaf.Topology.friedman (A : Prop) : Topology K where
  j := Sieve.friedman A
  j_res := fun _ _ _ => Iff.rfl
  mono := fun _ _ H _ _ x r k n => x r k fun s k' m => n s k' (H _ _ m)
  unit := fun S _ _ x _ k n => n _ (K.refl _) (S.2 _ _ _ k x)
  idem := fun _ _ _ x r k n => x r k fun s k' m => m s (K.refl s) fun t k'' mt =>
    n t (K.trans k'' k') mt
  meet := fun S _ _ _ x y r k n =>
    x r k fun s k' ms => y s (K.trans k' k) fun t k'' mt =>
      n t (K.trans k'' k') ⟨S.2 _ _ _ k'' ms, mt⟩

/-- A dense sieve gives `A` at its stage once each of its members does. -/
theorem dense_friedman_at (A : Prop) {p : K.P} {S : Sieve K p}
    (hS : @Sieve.Dense K (Topology.friedman A) p S) (H : ∀ s (k : K.le s p), S.1 s k → A) : A :=
  hS p (K.refl p) fun s _ m => H s _ m

/-- When `A` holds every sieve is dense. -/
theorem friedman_dense_of {A : Prop} (a : A) {p : K.P} (S : Sieve K p) :
    @Sieve.Dense K (Topology.friedman A) p S :=
  fun _ _ _ => a

/-! ## Pointedness relative to a proposition -/

/-- A topology is `A`-pointed when a dense sieve gives `A` as soon as each of its members does:
the analogue of `Topology.NNPointed` with `A` in place of `False`. -/
def _root_.Sheaf.Topology.Pointed (K : BasePreorder.{u}) [Topology K] (A : Prop) : Prop :=
  ∀ (p : K.P) (S : Sieve K p), S.Dense → (∀ t (k : K.le t p), S.1 t k → A) → A

/-- **The A-translation topology is `A`-pointed.** -/
theorem _root_.Sheaf.Topology.friedman_pointed (A : Prop) : @Topology.Pointed K (Topology.friedman A) A :=
  fun _ _ hS H => dense_friedman_at A hS H

end SheafModel
