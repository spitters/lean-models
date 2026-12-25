/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafCore
import Sheaf.PresheafUniversePi

/-!
# The codes of a model as codes of the presheaf model one universe higher

Let `T` be a Kripke core over a preorder `K₁`, in the universe of `K₁`. The codes of `T` of one level at a stage form a small
setoid of the next universe (`UnivS`), and so do the pairs of a code and an element of it (`TotS`). A code `X` of `T` is then
a code of the next universe: the pairs whose code is equal to `X` (`fibCode`), the fibre over `X` of the projection from the
pairs to the codes. This is the step from a universe to the next as one construction: it uses of `T` only its core.

* `fib hp X`: the presheaf of codes over the lifted preorder of a code `X` of `T` at `p₀`, at a stage `p ≤ p₀`. The restriction
  of `fib hp X` along `q ≤ p` is `fib (trans hq hp) X` by definition (`fib_res`).
* `fib_rel_iff`: two such presheaves are related exactly when the codes of `T` are equal.
* `toT`, `ofT`: the elements of `fib hp X` and the elements of `X` at `p` in `T`, with `toT_related_iff`, `toT_ofT`,
  `toT_res`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code SmallSetoid)

namespace Fibre

variable {K₁ : BasePreorder.{u}} (T : KripkeCore.{u, u} K₁)

/-- The codes of one level at a stage, as a small setoid. -/
def UnivS (ℓ : Nat) (q : K₁.P) : SmallSetoid.{u} where
  carrier := (T.S q).U ℓ
  eqv := fun A B => (T.S q).CodeEq A B
  eqv_refl := fun A => (T.S q).codeEq_refl A
  eqv_symm := fun h => ((T.S q).codeEq_equiv ℓ).symm h
  eqv_trans := fun h h' => ((T.S q).codeEq_equiv ℓ).trans h h'

/-- The pairs of a code of one level at a stage and an element of it, as a small setoid. -/
def TotS (ℓ : Nat) (q : K₁.P) : SmallSetoid.{u} where
  carrier := (B : (T.S q).U ℓ) × (T.S q).El B
  eqv := fun x y => Related (T.S q) x.2 y.2
  eqv_refl := fun x => Related.refl x.2
  eqv_symm := fun h => Related.symm h
  eqv_trans := fun h h' => Related.trans h h'

/-- The carrier of the fibre: a pair of a code and an element, between trivial components. -/
abbrev FibCarrier (ℓ : Nat) (q : K₁.P) : Type u :=
  (_ : PUnit.{u + 1}) × (_ : PLift True) × ((_ : (TotS T ℓ q).carrier) × (_ : PLift True) × PUnit.{u + 1})

variable {T}

/-- The element of the carrier of the fibre of a pair. -/
abbrev FibCarrier.mk {ℓ : Nat} {q : K₁.P} {B : (T.S q).U ℓ} (b : (T.S q).El B) : FibCarrier T ℓ q :=
  ⟨⟨⟩, ⟨trivial⟩, ⟨⟨B, b⟩, ⟨trivial⟩, ⟨⟩⟩⟩

/-- The code of the pair. -/
abbrev FibCarrier.ty {ℓ : Nat} {q : K₁.P} (e : FibCarrier T ℓ q) : (T.S q).U ℓ := e.2.2.1.1

/-- The element of the pair. -/
abbrev FibCarrier.el {ℓ : Nat} {q : K₁.P} (e : FibCarrier T ℓ q) : (T.S q).El e.ty := e.2.2.1.2

/-- The code of the fibre over a code `X`: the pairs whose code is equal to `X`. The first component, the identity code of
`X` with itself, makes the equality of two such codes the equality of `X` also when no code has an element. -/
noncomputable def fibRaw {ℓ : Nat} {q : K₁.P} (X : (T.S q).U ℓ) : Code (FibCarrier T ℓ q) :=
  Code.sigma (fun _ => True) (Code.id (Code.embed (UnivS T ℓ q)) X X)
    (fun _ _ => Code.sigma (fun _ => True) (Code.embed (TotS T ℓ q))
      (fun t _ => Code.id (Code.embed (UnivS T ℓ q)) t.1 X))

/-- The relation of two elements of the fibres over two codes: the elements are related, and the code of the first is
equal to the first code. -/
theorem fibRaw_rel {ℓ : Nat} {q : K₁.P} {X Y : (T.S q).U ℓ} {e e' : FibCarrier T ℓ q} :
    (fibRaw X).rel (fibRaw Y) e e' ↔ Related (T.S q) e.el e'.el ∧ (T.S q).CodeEq e.ty X :=
  ⟨fun r => ⟨r.2.1.elim fun _ r => r, r.2.2.elim fun _ r => r⟩,
    fun r => ⟨⟨rfl, (T.S q).codeEq_refl X⟩, ⟨rfl, r.1⟩, ⟨rfl, r.2⟩⟩⟩

/-- The fibres over two codes are equal exactly when the codes are. -/
theorem fibRaw_eq {ℓ : Nat} {q : K₁.P} {X Y : (T.S q).U ℓ} :
    (fibRaw X).eq (fibRaw Y) ↔ (T.S q).CodeEq X Y :=
  ⟨fun h => h.1.2.1.elim fun _ r => r,
    fun h => ⟨⟨rfl, ⟨rfl, h⟩, ⟨rfl, h⟩⟩, fun _ => ⟨fun _ => ⟨rfl, (T.S q).codeEq_refl X⟩, fun _ => trivial⟩,
      fun _ => ⟨fun _ => ⟨rfl, (T.S q).codeEq_refl Y⟩, fun _ => trivial⟩,
      fun _ _ _ _ _ => ⟨rfl, fun t => ⟨fun _ => ⟨rfl, Related.refl t.2⟩, fun _ => trivial⟩,
        fun t => ⟨fun _ => ⟨rfl, Related.refl t.2⟩, fun _ => trivial⟩,
        fun _ _ _ _ r => ⟨rfl, ⟨rfl, r.elim fun _ r => Related.codeEq r⟩, ⟨rfl, h⟩⟩,
        fun t _ => ⟨t, trivial, ⟨rfl, Related.refl t.2⟩⟩, fun t _ => ⟨t, trivial, ⟨rfl, Related.refl t.2⟩⟩⟩,
      fun x _ => ⟨x, trivial, ⟨rfl, (T.S q).codeEq_refl X⟩⟩, fun x _ => ⟨x, trivial, ⟨rfl, (T.S q).codeEq_refl X⟩⟩⟩⟩

/-- The fibre over a code, as a code equal to itself. -/
noncomputable def fibCode {ℓ : Nat} {q : K₁.P} (X : (T.S q).U ℓ) : CodedSetoid.{u} :=
  ⟨FibCarrier T ℓ q, fibRaw X, fibRaw_eq.mpr ((T.S q).codeEq_refl X)⟩

theorem fibCode_rel {ℓ : Nat} {q : K₁.P} {X Y : (T.S q).U ℓ} {e e' : FibCarrier T ℓ q} :
    CodeRel (fibCode X) (fibCode Y) e e' ↔ Related (T.S q) e.el e'.el ∧ (T.S q).CodeEq e.ty X :=
  fibRaw_rel

theorem fibCode_eq {ℓ : Nat} {q : K₁.P} {X Y : (T.S q).U ℓ} :
    CodeEq (fibCode X) (fibCode Y) ↔ (T.S q).CodeEq X Y :=
  fibRaw_eq

/-- The restriction of a pair. -/
abbrev fibRes {ℓ : Nat} {q s : K₁.P} (h : K₁.le s q) (e : FibCarrier T ℓ q) : FibCarrier T ℓ s :=
  FibCarrier.mk (T.resEl h e.el)

/-- Restriction of pairs respects the relations of the fibres, over codes that restrict to each other. -/
theorem fibRes_rel {ℓ : Nat} {q s : K₁.P} (h : K₁.le s q) {X Y : (T.S q).U ℓ} {X' Y' : (T.S s).U ℓ}
    (c : (T.S s).CodeEq (T.resU h X) X') {e e' : FibCarrier T ℓ q} (r : CodeRel (fibCode X) (fibCode Y) e e') :
    CodeRel (fibCode X') (fibCode Y') (fibRes h e) (fibRes h e') :=
  (fibCode_rel (T := T)).mpr ⟨T.resEl_related h ((fibCode_rel (T := T)).mp r).1,
    ((T.S s).codeEq_equiv ℓ).trans (T.resU_congr h ((fibCode_rel (T := T)).mp r).2) c⟩

variable (T) in
/-- **The presheaf of codes of a code of `T`**, at a stage below the stage of the code. -/
noncomputable def fib {ℓ : Nat} {p p₀ : (BasePreorder.lift K₁).P} (hp : (BasePreorder.lift K₁).le p p₀)
    (X : (T.S p₀.down).U ℓ) : CodePresheaf (BasePreorder.lift K₁) p where
  c := fun _ hs => fibCode (T.resU (K₁.trans hs hp) X)
  ρ := fun _ _ _ h' e => fibRes (T := T) h' e
  ρ_rel := fun _ _ _ h' {_ _} r => fibRes_rel (T := T) h' (T.resU_trans _ h' X) r
  ρ_refl := fun q _ {e} r => (fibCode_rel (T := T)).mpr
    ⟨T.resEl_refl_related e.el,
      ((T.S q.down).codeEq_equiv ℓ).trans (T.resU_refl e.ty) ((fibCode_rel (T := T)).mp r).2⟩
  ρ_trans := fun _ _ t _ h' h'' {e} r => (fibCode_rel (T := T)).mpr
    ⟨T.resEl_trans_related h' h'' e.el,
      ((T.S t.down).codeEq_equiv ℓ).trans
        (T.resU_congr h'' (((T.S _).codeEq_equiv ℓ).trans (T.resU_congr h' ((fibCode_rel (T := T)).mp r).2) (T.resU_trans _ h' X)))
        (T.resU_trans _ h'' X)⟩

/-- The restriction of the presheaf of a code is the presheaf of the code at the later stage. -/
theorem fib_res {ℓ : Nat} {p p₀ q : (BasePreorder.lift K₁).P} (hp : (BasePreorder.lift K₁).le p p₀)
    (hq : (BasePreorder.lift K₁).le q p) (X : (T.S p₀.down).U ℓ) :
    CodePresheaf.res hq (fib T hp X) = fib T ((BasePreorder.lift K₁).trans hq hp) X :=
  rfl

/-- **The presheaves of two codes are related along an arrow exactly when the codes are equal at its source.** -/
theorem fib_rel_iff {ℓ : Nat} {p p₀ q q₀ : (BasePreorder.lift K₁).P} (hp : (BasePreorder.lift K₁).le p p₀)
    (hq : (BasePreorder.lift K₁).le q q₀) (h : (BasePreorder.lift K₁).le q p) (X : (T.S p₀.down).U ℓ)
    (Y : (T.S q₀.down).U ℓ) :
    CodePresheaf.Rel h (fib T hp X) (fib T hq Y) ↔
      (T.S q.down).CodeEq (T.resU (K₁.trans h hp) X) (T.resU hq Y) := by
  constructor
  · intro H
    exact (fibCode_eq (T := T)).mp (H.1 q (K₁.refl q.down))
  · intro H
    have key : ∀ (s : (BasePreorder.lift K₁).P) (h' : K₁.le s.down q.down),
        (T.S s.down).CodeEq (T.resU (K₁.trans (K₁.trans h' h) hp) X) (T.resU (K₁.trans h' hq) Y) := fun s h' =>
      ((T.S s.down).codeEq_equiv ℓ).trans
        (((T.S s.down).codeEq_equiv ℓ).symm (T.resU_trans (K₁.trans h hp) h' X))
        (((T.S s.down).codeEq_equiv ℓ).trans (T.resU_congr h' H) (T.resU_trans hq h' Y))
    exact ⟨fun s h' => (fibCode_eq (T := T)).mpr (key s h'), fun s t h' h'' x y r =>
      fibRes_rel (T := T) h'' (T.resU_trans _ h'' X) r⟩

/-! ## The elements -/

open PresheafModel

/-- The element of `T` of an element of the presheaf of a code. -/
noncomputable def toT {ℓ : Nat} {p p₀ : (BasePreorder.lift K₁).P} {hp : (BasePreorder.lift K₁).le p p₀}
    {X : (T.S p₀.down).U ℓ} (x : El₁ (fib T hp X)) : (T.S p.down).El (T.resU hp X) :=
  (T.S p.down).cast ((fibCode_rel (T := T)).mp x.down.2).2 (FibCarrier.el (T := T) x.down.1)

/-- The element of the presheaf of a code of an element of `T`. -/
noncomputable def ofT {ℓ : Nat} {p p₀ : (BasePreorder.lift K₁).P} {hp : (BasePreorder.lift K₁).le p p₀}
    {X : (T.S p₀.down).U ℓ} (y : (T.S p.down).El (T.resU hp X)) : El₁ (fib T hp X) :=
  ⟨⟨FibCarrier.mk (T := T) y, (fibCode_rel (T := T)).mpr ⟨Related.refl y, (T.S p.down).codeEq_refl _⟩⟩⟩

/-- The element of `T` is related to the element of the pair. -/
theorem toT_el {ℓ : Nat} {p p₀ : (BasePreorder.lift K₁).P} {hp : (BasePreorder.lift K₁).le p p₀}
    {X : (T.S p₀.down).U ℓ} (x : El₁ (fib T hp X)) : Related (T.S p.down) (FibCarrier.el (T := T) x.down.1) (toT x) :=
  Related.cast _ _

/-- **Two elements of the presheaves of two codes are related exactly when their elements of `T` are.** -/
theorem toT_related_iff {ℓ : Nat} {p p₀ p₁ : (BasePreorder.lift K₁).P} {hp : (BasePreorder.lift K₁).le p p₀}
    {hp' : (BasePreorder.lift K₁).le p p₁} {X : (T.S p₀.down).U ℓ} {Y : (T.S p₁.down).U ℓ}
    (x : El₁ (fib T hp X)) (y : El₁ (fib T hp' Y)) :
    Related (T.S p.down) (toT x) (toT y) ↔
      CodeRel ((fib T hp X).c p ((BasePreorder.lift K₁).refl p)) ((fib T hp' Y).c p ((BasePreorder.lift K₁).refl p))
        x.down.1 y.down.1 :=
  ⟨fun r => (fibCode_rel (T := T)).mpr ⟨Related.trans (toT_el x) (Related.trans r (Related.symm (toT_el y))),
      ((fibCode_rel (T := T)).mp x.down.2).2⟩,
    fun r => Related.trans (Related.symm (toT_el x)) (Related.trans ((fibCode_rel (T := T)).mp r).1 (toT_el y))⟩

theorem toT_ofT {ℓ : Nat} {p p₀ : (BasePreorder.lift K₁).P} {hp : (BasePreorder.lift K₁).le p p₀}
    {X : (T.S p₀.down).U ℓ} (y : (T.S p.down).El (T.resU hp X)) :
    (T.S p.down).Eqv _ (toT (ofT (hp := hp) y)) y :=
  (T.S p.down).cast_refl _ y

/-- The element of `T` of a restriction is the restriction of the element of `T`. -/
theorem toT_res {ℓ : Nat} {p p₀ q : (BasePreorder.lift K₁).P} {hp : (BasePreorder.lift K₁).le p p₀}
    (hq : (BasePreorder.lift K₁).le q p) {X : (T.S p₀.down).U ℓ} (x : El₁ (fib T hp X)) :
    Related (T.S q.down) (toT (hp := (BasePreorder.lift K₁).trans hq hp) (resEl₁ hq x)) (T.resEl hq (toT x)) :=
  Related.trans (Related.symm (toT_el (hp := (BasePreorder.lift K₁).trans hq hp) (resEl₁ hq x)))
    (T.resEl_related hq (toT_el x))

end Fibre

end SheafModel
