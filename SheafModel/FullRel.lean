/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullPull

/-!
# The Kripke relation of an element of `A → A → Prop`

In a full model with a universe of propositions (`0 < n`), the type `A → A → Prop` of relations on a code `A` is the
code `relCode M h0 A`, and an element `r` of it gives a `KripkeRelation` on `A` (`relOf M h0 r`): the proposition for `x`
and `y` at a later stage is the code that the value of `r` at `x` and `y` stands for. `relCode_along` and `relOf_along`
are the congruence and the naturality. The quotient of a code by the value of a term is the quotient by this relation.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (M : FullModelCore.{v, w} Goal K n)

namespace FullModelCore

/-- The constant family of the universe of propositions over a code. -/
def propFam (h0 : 0 < n) {p : K.P} {ℓ : Nat} (A : (M.C.S p).U ℓ) : KripkeFamily M.C A 1 where
  fam {q} _ _ := M.univ.univ q 0 h0
  resp := fun {_} _ {_ _} _ => (M.C.S _).codeEq_refl _
  nat _ h' _ := M.univ.univ_along h' h0

/-- The code of the predicates on a code, `A → Prop`. -/
def predCode (h0 : 0 < n) {p : K.P} {ℓ : Nat} (A : (M.C.S p).U ℓ) : (M.C.S p).U (TypeTheory.imax ℓ 1) :=
  M.pi.pi rfl A (M.propFam h0 A)

theorem predCode_along (h0 : 0 < n) {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (M.C.S p).U ℓ}
    {A₁ : (M.C.S q).U ℓ} (c : CodeAlong M.C h A A₁) : CodeAlong M.C h (M.predCode h0 A) (M.predCode h0 A₁) :=
  M.pi.pi_along h rfl c (fun _ _ _ _ => (M.C.S _).codeEq_refl _)

theorem predCode_congr (h0 : 0 < n) {p : K.P} {ℓ : Nat} {A A₁ : (M.C.S p).U ℓ} (c : (M.C.S p).CodeEq A A₁) :
    (M.C.S p).CodeEq (M.predCode h0 A) (M.predCode h0 A₁) :=
  FullPi.pi_congr M.pi rfl c (fun _ _ _ _ => (M.C.S _).codeEq_refl _)

/-- The family of the predicates on the restrictions of a code, over the code. -/
def relFam (h0 : 0 < n) {p : K.P} {ℓ : Nat} (A : (M.C.S p).U ℓ) : KripkeFamily M.C A (TypeTheory.imax ℓ 1) where
  fam hq _ := M.predCode h0 (M.C.resU hq A)
  resp := fun {_} _ {_ _} _ => (M.C.S _).codeEq_refl _
  nat hq h' _ := M.predCode_along h0 h' (M.C.resU_trans hq h' A)

/-- **The code of the relations on a code**, `A → A → Prop`. -/
def relCode (h0 : 0 < n) {p : K.P} {ℓ : Nat} (A : (M.C.S p).U ℓ) :
    (M.C.S p).U (TypeTheory.imax ℓ (TypeTheory.imax ℓ 1)) :=
  M.pi.pi rfl A (M.relFam h0 A)

theorem relFam_along (h0 : 0 < n) {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (M.C.S p).U ℓ}
    {A₁ : (M.C.S q).U ℓ} (c : CodeAlong M.C h A A₁) : FamilyAlong M.C h (M.relFam h0 A) (M.relFam h0 A₁) :=
  fun h' _ _ _ => M.predCode_congr h0 (((M.C.S _).codeEq_equiv _).symm (pullEq M.C h c h'))

theorem relCode_along (h0 : 0 < n) {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (M.C.S p).U ℓ}
    {A₁ : (M.C.S q).U ℓ} (c : CodeAlong M.C h A A₁) : CodeAlong M.C h (M.relCode h0 A) (M.relCode h0 A₁) :=
  M.pi.pi_along h rfl c (M.relFam_along h0 h c)

/-- The value of a relation at two elements of a later stage, an element of the universe of propositions. -/
def relVal (h0 : 0 < n) {p : K.P} {ℓ : Nat} {A : (M.C.S p).U ℓ} (r : (M.C.S p).El (M.relCode h0 A)) {q : K.P}
    (hq : K.le q p) (x y : (M.C.S q).El (M.C.resU hq A)) : (M.C.S q).El (M.univ.univ q 0 h0) :=
  (M.pi.app (rfl : TypeTheory.imax ℓ 1 = TypeTheory.imax ℓ 1)
    ((M.pi.app (rfl : TypeTheory.imax ℓ (TypeTheory.imax ℓ 1) = TypeTheory.imax ℓ (TypeTheory.imax ℓ 1)) r).f hq
      x)).f (K.refl q) (atR M.C y)

/-- **Congruence and naturality of the value of a relation.** -/
theorem relVal_along (h0 : 0 < n) {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (M.C.S p).U ℓ} {A₁ : (M.C.S q).U ℓ}
    (c : CodeAlong M.C h A A₁) (r : (M.C.S p).El (M.relCode h0 A)) (r₁ : (M.C.S q).El (M.relCode h0 A₁))
    (hr : ElAlong M.C h r r₁) {s : K.P} (h' : K.le s q) (x y : (M.C.S s).El (M.C.resU (K.trans h' h) A))
    (x₁ y₁ : (M.C.S s).El (M.C.resU h' A₁)) (rx : Related (M.C.S s) x x₁) (ry : Related (M.C.S s) y y₁) :
    Related (M.C.S s) (M.relVal h0 r (K.trans h' h) x y) (M.relVal h0 r₁ h' x₁ y₁) :=
  M.pi.app_related rfl _ _ (((M.C.S s).codeEq_equiv _).symm (pullEq M.C h c h'))
    (M.pi.app_along h rfl c (M.relFam_along h0 h c) r r₁ hr h' x x₁ rx) (K.refl s) _ _
    (Related.trans (Related.symm (Related.cast _ _)) (Related.trans ry (Related.cast _ _)))

/-- The restriction of the value of a relation is its value at the restrictions. -/
theorem relVal_res (h0 : 0 < n) {p : K.P} {ℓ : Nat} {A : (M.C.S p).U ℓ} (r : (M.C.S p).El (M.relCode h0 A))
    {q s : K.P} (hq : K.le q p) (h' : K.le s q) (x y : (M.C.S q).El (M.C.resU hq A))
    (x' y' : (M.C.S s).El (M.C.resU (K.trans h' hq) A)) (rx : Related (M.C.S s) (M.C.resEl h' x) x')
    (ry : Related (M.C.S s) (M.C.resEl h' y) y') :
    Related (M.C.S s) (M.C.resEl h' (M.relVal h0 r hq x y)) (M.relVal h0 r (K.trans h' hq) x' y') := by
  have rF : ElAlong M.C h' ((M.pi.app rfl r).f hq x) ((M.pi.app rfl r).f (K.trans h' hq) x') :=
    Related.trans ⟨_, (M.pi.app rfl r).nat hq h' x⟩
      ⟨_, (M.pi.app rfl r).resp (K.trans h' hq)
        (Related.eqv (Related.trans (Related.symm (Related.cast _ _)) rx))⟩
  have h1 := (M.pi.app rfl ((M.pi.app rfl r).f hq x)).nat (K.refl q) h' (atR M.C y)
  have h2 := M.pi.app_along h' rfl (M.C.resU_trans hq h' A) (fun _ _ _ _ => (M.C.S _).codeEq_refl _)
    ((M.pi.app rfl r).f hq x) ((M.pi.app rfl r).f (K.trans h' hq) x') rF (K.refl s)
    (resR M.C (K.refl q) h' (atR M.C y)) (atR M.C y') (resR_atR_related M.C h' y y' ry)
  exact Related.trans ⟨_, h1⟩ h2

/-- **The Kripke relation of an element of `A → A → Prop`.** -/
def relOf (h0 : 0 < n) {p : K.P} {ℓ : Nat} {A : (M.C.S p).U ℓ} (r : (M.C.S p).El (M.relCode h0 A)) :
    KripkeRelation M.C A where
  rel hq x y := M.univ.univOut h0 (M.relVal h0 r hq x y)
  coh hq h' x y x' y' rx ry := M.univ.univOut_along h' h0 _ _ (M.relVal_res h0 r hq h' x y x' y' rx ry)

/-- **Congruence and naturality of the relation of an element.** -/
theorem relOf_along (h0 : 0 < n) {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (M.C.S p).U ℓ} {A₁ : (M.C.S q).U ℓ}
    (c : CodeAlong M.C h A A₁) (r : (M.C.S p).El (M.relCode h0 A)) (r₁ : (M.C.S q).El (M.relCode h0 A₁))
    (hr : ElAlong M.C h r r₁) : RelationAlong M.C h (M.relOf h0 r) (M.relOf h0 r₁) :=
  fun h' x y x₁ y₁ rx ry =>
    (M.univ.univ_eqv h0 _ _).mp (Related.eqv (M.relVal_along h0 h c r r₁ hr h' x y x₁ y₁ rx ry))

end FullModelCore

end SheafModel
