/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepBase
import SheafModel.StepIso

/-!
# Functions, isomorphisms and relations of the model below, in the model above

For the data `S : StepBase Goal K n` of a step, a code `X` of a positive level of the model below `S.T` is the code
`S.fib X` of the model above `S.B`, with the same elements. This file carries functions between such codes, and
isomorphisms and relations on them, from the model below to the model above.

* `S.dn e x`, `S.up e y`: the element of `X` of an element of a code equal to `S.fib X`, and back; `dn_rel`,
  `up_rel`, `dn_up`, `up_dn`, `dn_res`, `up_res`;
* `S.fibFun g`: the function from `S.fib X` to `S.fib Y` of a function `g` from `X` to `Y`; `dn_fibFun`,
  `fibFun_along`;
* `S.fibIso i`: the isomorphism of `S.fib X` and `S.fib Y` of an isomorphism of `X` and `Y`; `fibIso_along`;
* `S.relB R`: the relation on `S.fib X` of a relation `R` on `X`; `relB_along`;
* `KIso.Along.of_inv`: an isomorphism restricts to another one when its inverse does.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf Tower

/-- An isomorphism restricts to another one when its inverse does and the codomains restrict to each other. -/
theorem KIso.Along.of_inv {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} {p q : K.P} (hq : K.le q p)
    {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'} {A₁ : (C.S q).U ℓ} {A₁' : (C.S q).U ℓ'} (i : KIso C A A')
    (i₁ : KIso C A₁ A₁') (cA' : CodeAlong C hq A' A₁') (hinv : FunctionAlong C hq i.inv i₁.inv) :
    KIso.Along hq i i₁ := by
  refine ⟨?_, hinv⟩
  intro s h' x x₁ r
  have c : (C.S s).CodeEq (C.resU (K.trans h' hq) A') (C.resU h' A₁') :=
    ((C.S s).codeEq_equiv ℓ').trans (((C.S s).codeEq_equiv ℓ').symm (C.resU_trans hq h' A')) (C.resU_congr h' cA')
  have rb : Related (C.S s) (i.to.f (K.trans h' hq) x) ((C.S s).cast c (i.to.f (K.trans h' hq) x)) :=
    Related.cast c _
  have r1 := hinv h' _ _ rb
  have r2 : Related (C.S s) (i₁.inv.f h' ((C.S s).cast c (i.to.f (K.trans h' hq) x))) x₁ :=
    Related.trans (Related.symm r1) (Related.trans (i.inv_to (K.trans h' hq) x) r)
  exact Related.trans rb (Related.trans (Related.symm (i₁.to_inv h' _)) (fun_related i₁.to h' r2))

namespace StepBase

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## Elements -/

/-- The element of the model below of an element of a code equal to the code of a code of the model below. -/
def dn {p : K.P} {ℓ : Nat} {A : (S.B.C.S p).U (ℓ + 1)} {X : (S.T.C.S p).U (ℓ + 1)}
    (e : (S.B.C.S p).CodeEq A (S.fib X)) (x : (S.B.C.S p).El A) : (S.T.C.S p).El X :=
  S.toT ((S.B.C.S p).cast e x)

/-- The element of a code equal to the code of a code of the model below, of an element of the model below. -/
def up {p : K.P} {ℓ : Nat} {A : (S.B.C.S p).U (ℓ + 1)} {X : (S.T.C.S p).U (ℓ + 1)}
    (e : (S.B.C.S p).CodeEq A (S.fib X)) (y : (S.T.C.S p).El X) : (S.B.C.S p).El A :=
  (S.B.C.S p).cast (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm e) (S.ofT y)

theorem dn_rel {p : K.P} {ℓ : Nat} {A A' : (S.B.C.S p).U (ℓ + 1)} {X X' : (S.T.C.S p).U (ℓ + 1)}
    (e : (S.B.C.S p).CodeEq A (S.fib X)) (e' : (S.B.C.S p).CodeEq A' (S.fib X')) (x : (S.B.C.S p).El A)
    (x' : (S.B.C.S p).El A') : Related (S.T.C.S p) (S.dn e x) (S.dn e' x') ↔ Related (S.B.C.S p) x x' :=
  ⟨fun r => Related.trans (Related.cast e x) (Related.trans ((S.toT_rel _ _).mp r) (Related.symm (Related.cast e' x'))),
    fun r => (S.toT_rel _ _).mpr (Related.trans (Related.symm (Related.cast e x))
      (Related.trans r (Related.cast e' x')))⟩

theorem dn_up {p : K.P} {ℓ : Nat} {A : (S.B.C.S p).U (ℓ + 1)} {X : (S.T.C.S p).U (ℓ + 1)}
    (e : (S.B.C.S p).CodeEq A (S.fib X)) (e' : (S.B.C.S p).CodeEq A (S.fib X)) (y : (S.T.C.S p).El X) :
    Related (S.T.C.S p) (S.dn e (S.up e' y)) y :=
  Related.trans ((S.toT_rel _ _).mpr (Related.trans (Related.symm (Related.cast e _))
    (Related.symm (Related.cast (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm e') (S.ofT y)))))
    (Related.of_eqv (S.toT_ofT y))

theorem up_rel {p : K.P} {ℓ : Nat} {A A' : (S.B.C.S p).U (ℓ + 1)} {X X' : (S.T.C.S p).U (ℓ + 1)}
    (e : (S.B.C.S p).CodeEq A (S.fib X)) (e' : (S.B.C.S p).CodeEq A' (S.fib X')) (y : (S.T.C.S p).El X)
    (y' : (S.T.C.S p).El X') : Related (S.B.C.S p) (S.up e y) (S.up e' y') ↔ Related (S.T.C.S p) y y' :=
  ⟨fun r => Related.trans (Related.symm (S.dn_up e e y))
      (Related.trans ((S.dn_rel e e' _ _).mpr r) (S.dn_up e' e' y')),
    fun r => (S.dn_rel e e' _ _).mp (Related.trans (S.dn_up e e y) (Related.trans r (Related.symm (S.dn_up e' e' y'))))⟩

theorem up_dn {p : K.P} {ℓ : Nat} {A A' : (S.B.C.S p).U (ℓ + 1)} {X : (S.T.C.S p).U (ℓ + 1)}
    (e : (S.B.C.S p).CodeEq A (S.fib X)) (e' : (S.B.C.S p).CodeEq A' (S.fib X)) (x : (S.B.C.S p).El A) :
    Related (S.B.C.S p) (S.up e' (S.dn e x)) x :=
  (S.dn_rel e' e _ _).mp (S.dn_up e' e' (S.dn e x))

/-- The element of the model below of a restriction is the restriction of the element of the model below. -/
theorem dn_res {q s : K.P} (h' : K.le s q) {ℓ : Nat} {A : (S.B.C.S q).U (ℓ + 1)} {X : (S.T.C.S q).U (ℓ + 1)}
    {A' : (S.B.C.S s).U (ℓ + 1)} {X' : (S.T.C.S s).U (ℓ + 1)} (e : (S.B.C.S q).CodeEq A (S.fib X))
    (e' : (S.B.C.S s).CodeEq A' (S.fib X')) (x : (S.B.C.S q).El A) (x' : (S.B.C.S s).El A')
    (r : Related (S.B.C.S s) (S.B.C.resEl h' x) x') :
    Related (S.T.C.S s) (S.T.C.resEl h' (S.dn e x)) (S.dn e' x') :=
  Related.trans (Related.symm (S.toT_res h' ((S.B.C.S q).cast e x)))
    ((S.toT_rel _ _).mpr (Related.trans (Related.symm (Related.cast (S.fib_res h' X) _))
      (Related.trans (S.B.C.resEl_related h' (Related.symm (Related.cast e x)))
        (Related.trans r (Related.cast e' x')))))

/-- The element of the model above of a restriction is the restriction of the element of the model above. -/
theorem up_res {q s : K.P} (h' : K.le s q) {ℓ : Nat} {A : (S.B.C.S q).U (ℓ + 1)} {X : (S.T.C.S q).U (ℓ + 1)}
    {A' : (S.B.C.S s).U (ℓ + 1)} {X' : (S.T.C.S s).U (ℓ + 1)} (e : (S.B.C.S q).CodeEq A (S.fib X))
    (e' : (S.B.C.S s).CodeEq A' (S.fib X')) (y : (S.T.C.S q).El X) (y' : (S.T.C.S s).El X')
    (r : Related (S.T.C.S s) (S.T.C.resEl h' y) y') :
    Related (S.B.C.S s) (S.B.C.resEl h' (S.up e y)) (S.up e' y') :=
  (S.dn_rel (((S.B.C.S s).codeEq_equiv (ℓ + 1)).trans (S.B.C.resU_congr h' e) (S.fib_res h' X)) e' _ _).mp
    (Related.trans
      (Related.symm (S.dn_res h' e (((S.B.C.S s).codeEq_equiv (ℓ + 1)).trans (S.B.C.resU_congr h' e)
        (S.fib_res h' X)) (S.up e y) (S.B.C.resEl h' (S.up e y)) (Related.refl _)))
      (Related.trans (S.T.C.resEl_related h' (S.dn_up e e y))
        (Related.trans r (Related.symm (S.dn_up e' e' y')))))

/-! ## Functions -/

/-- **The function of the model above of a function of the model below** between two codes of positive levels. -/
def fibFun {p : K.P} {ℓ ℓ' : Nat} {X : (S.T.C.S p).U (ℓ + 1)} {Y : (S.T.C.S p).U (ℓ' + 1)}
    (g : KripkeFunction S.T.C X (constFamily S.T.C X Y)) :
    KripkeFunction S.B.C (S.fib X) (constFamily S.B.C (S.fib X) (S.fib Y)) :=
  KripkeFunction.mkConst (fun {_} h x => S.up (S.fib_res h Y) (g.f h (S.dn (S.fib_res h X) x)))
    (fun {_} h {_ _} r => (S.up_rel (S.fib_res h Y) (S.fib_res h Y) _ _).mpr
      (fun_related g h ((S.dn_rel (S.fib_res h X) (S.fib_res h X) _ _).mpr r)))
    (fun {_ _} h h' x => S.up_res h' (S.fib_res h Y) (S.fib_res (K.trans h' h) Y) _ _
      (fun_res_related g h h' (S.dn (S.fib_res h X) x) (S.dn (S.fib_res (K.trans h' h) X) (resR S.B.C h h' x))
        (S.dn_res h' _ _ x _ (resR_related h h' x))))

/-- The element of the model below of a value of the function of the model above. -/
theorem dn_fibFun {p : K.P} {ℓ ℓ' : Nat} {X : (S.T.C.S p).U (ℓ + 1)} {Y : (S.T.C.S p).U (ℓ' + 1)}
    (g : KripkeFunction S.T.C X (constFamily S.T.C X Y)) {q : K.P} (h : K.le q p)
    (x : (S.B.C.S q).El (S.B.C.resU h (S.fib X))) :
    Related (S.T.C.S q) (S.dn (S.fib_res h Y) ((S.fibFun g).f h x)) (g.f h (S.dn (S.fib_res h X) x)) :=
  S.dn_up (S.fib_res h Y) (S.fib_res h Y) _

/-- Functions of the model below that restrict to each other have functions of the model above that restrict to
each other. -/
theorem fibFun_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {X : (S.T.C.S p).U (ℓ + 1)}
    {Y : (S.T.C.S p).U (ℓ' + 1)} {X₁ : (S.T.C.S q).U (ℓ + 1)} {Y₁ : (S.T.C.S q).U (ℓ' + 1)}
    {g : KripkeFunction S.T.C X (constFamily S.T.C X Y)} {g₁ : KripkeFunction S.T.C X₁ (constFamily S.T.C X₁ Y₁)}
    (cg : FunctionAlong S.T.C hq g g₁) : FunctionAlong S.B.C hq (S.fibFun g) (S.fibFun g₁) :=
  fun {_} h' _ _ r => (S.up_rel (S.fib_res (K.trans h' hq) Y) (S.fib_res h' Y₁) _ _).mpr
    (cg h' _ _ ((S.dn_rel (S.fib_res (K.trans h' hq) X) (S.fib_res h' X₁) _ _).mpr r))

/-! ## Isomorphisms -/

/-- **The isomorphism of the model above of an isomorphism of the model below.** -/
def fibIso {p : K.P} {ℓ ℓ' : Nat} {X : (S.T.C.S p).U (ℓ + 1)} {Y : (S.T.C.S p).U (ℓ' + 1)} (i : KIso S.T.C X Y) :
    KIso S.B.C (S.fib X) (S.fib Y) where
  to := S.fibFun i.to
  inv := S.fibFun i.inv
  inv_to := fun {_} h x => (S.dn_rel (S.fib_res h X) (S.fib_res h X) _ _).mp
    (Related.trans (S.dn_fibFun i.inv h _)
      (Related.trans (fun_related i.inv h (S.dn_fibFun i.to h x)) (i.inv_to h _)))
  to_inv := fun {_} h y => (S.dn_rel (S.fib_res h Y) (S.fib_res h Y) _ _).mp
    (Related.trans (S.dn_fibFun i.to h _)
      (Related.trans (fun_related i.to h (S.dn_fibFun i.inv h y)) (i.to_inv h _)))

theorem fibIso_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {X : (S.T.C.S p).U (ℓ + 1)}
    {Y : (S.T.C.S p).U (ℓ' + 1)} {X₁ : (S.T.C.S q).U (ℓ + 1)} {Y₁ : (S.T.C.S q).U (ℓ' + 1)} {i : KIso S.T.C X Y}
    {i₁ : KIso S.T.C X₁ Y₁} (a : KIso.Along hq i i₁) : KIso.Along hq (S.fibIso i) (S.fibIso i₁) :=
  ⟨S.fibFun_along hq a.to, S.fibFun_along hq a.inv⟩

/-! ## Propositions and relations -/

/-- Equal propositions of the model below are equal propositions of the model above. -/
theorem prp'_congr {p : K.P} {P P' : (S.T.C.S p).U 0} (c : (S.T.C.S p).CodeEq P P') :
    (S.B.C.S p).CodeEq (S.prp' P) (S.prp' P') :=
  (S.prp_eq _ _).mpr (((S.T.C.S p).codeEq_equiv 0).trans (S.prp_prp' P)
    (((S.T.C.S p).codeEq_equiv 0).trans c (((S.T.C.S p).codeEq_equiv 0).symm (S.prp_prp' P'))))

/-- The proposition of the model above of a restriction. -/
theorem prp'_res {p q : K.P} (h : K.le q p) (P : (S.T.C.S p).U 0) :
    (S.B.C.S q).CodeEq (S.B.C.resU h (S.prp' P)) (S.prp' (S.T.C.resU h P)) :=
  (S.prp_eq _ _).mpr (((S.T.C.S q).codeEq_equiv 0).trans (S.prp_res h (S.prp' P))
    (((S.T.C.S q).codeEq_equiv 0).trans (S.T.C.resU_congr h (S.prp_prp' P))
      (((S.T.C.S q).codeEq_equiv 0).symm (S.prp_prp' _))))

/-- **The relation of the model above of a relation of the model below** on a code of a positive level. -/
def relB {p : K.P} {ℓ : Nat} {X : (S.T.C.S p).U (ℓ + 1)} (R : KripkeRelation S.T.C X) :
    KripkeRelation S.B.C (S.fib X) where
  rel := fun {_} h x y => S.prp' (R.rel h (S.dn (S.fib_res h X) x) (S.dn (S.fib_res h X) y))
  coh := fun {_ s} h h' x y x' y' rx ry => ((S.B.C.S s).codeEq_equiv 0).trans (S.prp'_res h' _)
    (S.prp'_congr (R.coh h h' _ _ _ _ (S.dn_res h' _ _ x x' rx) (S.dn_res h' _ _ y y' ry)))

theorem relB_along {p q : K.P} (hq : K.le q p) {ℓ : Nat} {X : (S.T.C.S p).U (ℓ + 1)}
    {X₁ : (S.T.C.S q).U (ℓ + 1)} {R : KripkeRelation S.T.C X} {R₁ : KripkeRelation S.T.C X₁}
    (cR : RelationAlong S.T.C hq R R₁) : RelationAlong S.B.C hq (S.relB R) (S.relB R₁) :=
  fun {_} h' _ _ _ _ rx ry => S.prp'_congr (cR h' _ _ _ _
    ((S.dn_rel (S.fib_res (K.trans h' hq) X) (S.fib_res h' X₁) _ _).mpr rx)
    ((S.dn_rel (S.fib_res (K.trans h' hq) X) (S.fib_res h' X₁) _ _).mpr ry))

end StepBase

end SheafModel
