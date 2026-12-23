/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.ClassicalAxioms
import SheafModel.Transfer

/-!
# `Π⁰₂` statements proved with `propext` and double-negation elimination

For derivations of the fragment `Der.InFragment 5` in the context of `propext` and of double-negation elimination:

* `sigma01_of_propext_dne`: if `∃ k, a k = b k` is derivable and `a`, `b` compute the functions `f`, `g` at the numerals, then
  `f k = g k` for some `k`;
* `pi02_of_propext_dne`: if `∀ x, ∃ y, a x y = b x y` is derivable, then for every `k` there is a `j` with `f k j = g k j`;
* `consistent_propext_dne`: `False` is not derivable.

The models are the sheaves for `Topology.friedman A` over any preorder with a stage. The proofs use no axiom: neither `propext`,
nor `Quot.sound`, nor `Classical.choice`.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}} {N : Nat}

/-- **Friedman's theorem for the fragment with `propext` and double-negation elimination**: in a
model of the fragment relative to `∃ k, f k = g k` whose core is Boolean relative to it, a
derivation of `∃ k, a k = b k` in `Der.InFragment N` over the context `propext, dne` gives
`∃ k, f k = g k`. -/
theorem sigma01_of_booleanCore {f g : Nat → Nat} {M : FragmentModel.{v, w} (∃ k, f k = g k) K N}
    (B : BooleanCore (∃ k, f k = g k) M.C) (p : K.P) (h3 : 3 < N) {e : Tm 2}
    {a b : Tm 3} (d : Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) e e (exEqTy a b))
    (hd : SheafModel.Der.InFragment N d)
    (da : ∀ k, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (a.inst (numeral k))
      (numeral (f k)) .nat) (hda : ∀ k, SheafModel.Der.InFragment N (da k))
    (db : ∀ k, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (b.inst (numeral k))
      (numeral (g k)) .nat) (hdb : ∀ k, SheafModel.Der.InFragment N (db k)) :
    ∃ k, f k = g k :=
  sigma01_of_valid B p _ (valid_propext_dne B h3 p) h3 d hd da hda db hdb

/-- **Friedman's theorem for `Π⁰₂` statements of the fragment with `propext` and double-negation
elimination**, one model of the fragment per `k`. -/
theorem pi02_of_booleanCore {f g : Nat → Nat → Nat}
    (M : ∀ k, FragmentModel.{v, w} (∃ j, f k j = g k j) K N)
    (B : ∀ k, BooleanCore (∃ j, f k j = g k j) (M k).C) (p : Nat → K.P) (h3 : 3 < N)
    {e : Tm 2} {a b : Tm 4}
    (d : Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) e e (.pi 1 0 .nat (exEqTy a b)))
    (hd : SheafModel.Der.InFragment N d)
    (da : ∀ k j, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (a.inst2 (numeral k) (numeral j))
      (numeral (f k j)) .nat) (hda : ∀ k j, SheafModel.Der.InFragment N (da k j))
    (db : ∀ k j, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (b.inst2 (numeral k) (numeral j))
      (numeral (g k j)) .nat) (hdb : ∀ k j, SheafModel.Der.InFragment N (db k j)) :
    ∀ k, ∃ j, f k j = g k j :=
  pi02_of_valid M B p _ (fun k => valid_propext_dne (B k) h3 (p k)) h3 d hd da hda db hdb

end SheafModel

namespace SheafModel

open Sheaf TypeTheory

/-- **A `Σ⁰₁` statement derivable in the fragment from `propext` and double-negation elimination is true**: if
`∃ k, a k = b k` is derivable, and `a`, `b` compute `f`, `g` at the numerals, then `f k = g k` for some `k`. -/
theorem sigma01_of_propext_dne (K : BasePreorder.{0}) (p : K.P) {f g : Nat → Nat} {e : Tm 2}
    {a b : Tm 3} (d : Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) e e (exEqTy a b))
    (hd : SheafModel.Der.InFragment 5 d)
    (da : ∀ k, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (a.inst (numeral k))
      (numeral (f k)) .nat) (hda : ∀ k, SheafModel.Der.InFragment 5 (da k))
    (db : ∀ k, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (b.inst (numeral k))
      (numeral (g k)) .nat) (hdb : ∀ k, SheafModel.Der.InFragment 5 (db k)) :
    ∃ k, f k = g k :=
  SheafModel.sigma01_of_booleanCore (friedmanFragmentModel_boolean K _) p (by decide)
    d hd da hda db hdb

/-- **A `Π⁰₂` statement derivable in the fragment from `propext` and double-negation elimination is true.** There is one
model for every `k`: the sheaves for `Topology.friedman (∃ j, f k j = g k j)`. -/
theorem pi02_of_propext_dne (K : BasePreorder.{0}) (p : K.P) {f g : Nat → Nat → Nat} {e : Tm 2}
    {a b : Tm 4} (d : Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) e e (.pi 1 0 .nat (exEqTy a b)))
    (hd : SheafModel.Der.InFragment 5 d)
    (da : ∀ k j, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (a.inst2 (numeral k) (numeral j))
      (numeral (f k j)) .nat) (hda : ∀ k j, SheafModel.Der.InFragment 5 (da k j))
    (db : ∀ k j, Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) (b.inst2 (numeral k) (numeral j))
      (numeral (g k j)) .nat) (hdb : ∀ k j, SheafModel.Der.InFragment 5 (db k j)) :
    ∀ k, ∃ j, f k j = g k j :=
  SheafModel.pi02_of_booleanCore (fun k => friedmanFragmentModel K _)
    (fun k => friedmanFragmentModel_boolean K _) (fun _ => p) (by decide) d hd da hda db hdb

/-- **The fragment with `propext` and double-negation elimination is consistent**: there is no derivation of a term of
`∀ P : Prop, P`. The model is that of the sheaves for double negation. -/
theorem consistent_propext_dne (K : BasePreorder.{0}) (p : K.P) {e : Tm 2}
    (d : Der ((Ctx.nil.snoc propextTy).snoc dneTy.wk) e e falseN) (hd : SheafModel.Der.InFragment 5 d) :
    False :=
  SheafModel.consistent_of_booleanCore (friedmanFragmentModel_boolean K False) (by decide) p d hd

end SheafModel
