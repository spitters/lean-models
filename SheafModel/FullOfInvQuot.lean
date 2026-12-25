/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullFormers

/-!
# The lift and the induction principle of quotients from a representative

A former of quotients (`QuotFormer`) with an inversion (`QuotInv`: a representative of every element of a quotient,
where two elements with related classes are related by the closure of the relation) is a `FullQuot`
(`fullQuotOf`).

* `KripkeRelation.res`: the restriction of a relation to a later stage, and `KripkeRelation.res_along`: it is the
  restriction of the relation.
* `QuotInv.repAt`: a representative at a later stage, the representative in the quotient of the restricted code by
  the restricted relation. `QuotInv.spec_at`, `QuotInv.eff_at`: the two laws of the inversion at a later stage.
* `QuotInv.closure_resp`: a function that respects a relation respects its closure, by induction on the closure.
* `QuotInv.lift`: the lift of a function is the function at the representative. `QuotInv.ind`: the induction
  principle is the transport of the hypothesis at the representative.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## Restriction of a relation -/

/-- An element is related to itself seen as an element of the restriction along the identity. -/
theorem related_atR {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (a : (C.S p).El A) : Related (C.S p) a (atR C a) :=
  Related.cast _ a

/-- The restriction of an element is related to it seen as an element of the restriction along the composite. -/
theorem related_resR {p q s : K.P} (h : K.le q p) (h' : K.le s q) {ℓ : Nat} {A : (C.S p).U ℓ}
    (y : (C.S q).El (C.resU h A)) : Related (C.S s) (C.resEl h' y) (resR C h h' y) :=
  Related.cast _ (C.resEl h' y)

namespace KripkeRelation

/-- **Congruence of a relation at a stage**: the codes of the relation at related elements are equal. -/
theorem rel_related {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P} (h : K.le q p)
    {x y x' y' : (C.S q).El (C.resU h A)} (rx : Related (C.S q) x x') (ry : Related (C.S q) y y') :
    (C.S q).CodeEq (R.rel h x y) (R.rel h x' y') :=
  ((C.S q).codeEq_equiv _).trans (((C.S q).codeEq_equiv _).symm (C.resU_refl _))
    (R.coh h (K.refl q) x y x' y' (Related.trans (C.resEl_refl_related x) rx)
      (Related.trans (C.resEl_refl_related y) ry))

/-- **The restriction of a relation** to a later stage. -/
def res {p q : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (h : K.le q p) :
    KripkeRelation C (C.resU h A) where
  rel h' x y := R.rel (K.trans h' h) ((C.S _).cast (C.resU_trans h h' A) x) ((C.S _).cast (C.resU_trans h h' A) y)
  coh h' h'' x y x' y' rx ry :=
    R.coh (K.trans h' h) h'' ((C.S _).cast (C.resU_trans h h' A) x) ((C.S _).cast (C.resU_trans h h' A) y)
      ((C.S _).cast (C.resU_trans h (K.trans h'' h') A) x') ((C.S _).cast (C.resU_trans h (K.trans h'' h') A) y')
      (Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _))) (Related.trans rx (Related.cast _ _)))
      (Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _))) (Related.trans ry (Related.cast _ _)))

/-- The restriction of a relation is the restriction of the relation. -/
theorem res_along {p q : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (h : K.le q p) :
    RelationAlong C h R (R.res h) :=
  fun {_} h' _ _ _ _ rx ry =>
    R.rel_related (K.trans h' h) (Related.trans rx (Related.cast _ _)) (Related.trans ry (Related.cast _ _))

end KripkeRelation

/-- **Naturality of the quotient**: the restriction of a quotient is the quotient of the restricted code by the
restricted relation. -/
theorem QuotFormer.quot_res (F : QuotFormer C) {p q : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (h : K.le q p) : (C.S q).CodeEq (C.resU h (F.quot A R)) (F.quot (C.resU h A) (R.res h)) :=
  F.quot_along h (show CodeAlong C h A (C.resU h A) from (C.S q).codeEq_refl _) (R.res_along h)

/-- The class map of the restricted data at the identity is the class map at the later stage. -/
theorem QuotFormer.cls_res (F : QuotFormer C) {p q : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (h : K.le q p) (a : (C.S q).El (C.resU h A)) :
    Related (C.S q) ((F.cls A R).f h a) ((F.cls (C.resU h A) (R.res h)).f (K.refl q) (atR C a)) :=
  F.cls_along h (show CodeAlong C h A (C.resU h A) from (C.S q).codeEq_refl _) (R.res_along h) (K.refl q) a
    (atR C a) (related_atR a)

/-! ## The inversion at a later stage -/

namespace QuotInv

variable {F : QuotFormer C} (I : QuotInv C F)

/-- **A representative at a later stage** of an element of the restriction of a quotient. -/
def repAt {p q : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (h : K.le q p)
    (x : (C.S q).El (C.resU h (F.quot A R))) : (C.S q).El (C.resU h A) :=
  I.rep (C.resU h A) (R.res h) ((C.S q).cast (F.quot_res R h) x)

/-- An element of the restriction of a quotient is related to the class of its representative. -/
theorem spec_at {p q : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (h : K.le q p)
    (x : (C.S q).El (C.resU h (F.quot A R))) : Related (C.S q) x ((F.cls A R).f h (I.repAt R h x)) :=
  Related.trans (Related.cast (F.quot_res R h) x)
    (Related.trans (I.spec (C.resU h A) (R.res h) ((C.S q).cast (F.quot_res R h) x))
      (Related.symm (F.cls_res R h (I.repAt R h x))))

include I in
/-- Two elements at a later stage with related classes are related by the closure of the restricted relation. -/
theorem eff_at {p q : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (h : K.le q p)
    (a b : (C.S q).El (C.resU h A)) (r : Related (C.S q) ((F.cls A R).f h a) ((F.cls A R).f h b)) :
    QClosure C (R.res h) a b :=
  I.eff (C.resU h A) (R.res h) a b
    (Related.trans (Related.symm (F.cls_res R h a)) (Related.trans r (F.cls_res R h b)))

/-- **A function that respects a relation respects its closure**, by induction on the closure. -/
theorem closure_resp {p : K.P} {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (B : (C.S p).U ℓ₂)
    (f : KripkeFunction C A (constFamily C A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) →
      (C.S q).Eqv _ (f.f h a) (f.f h b)) {q : K.P} (h : K.le q p) {a b : (C.S q).El (C.resU h A)}
    (c : QClosure C (R.res h) a b) : (C.S q).Eqv _ (f.f h a) (f.f h b) := by
  induction c with
  | eqv r => exact Related.eqv ⟨_, f.resp h r⟩
  | @rel a b r =>
    exact hf h a b ((C.S q).cast (R.rel_related h
      (Related.symm (Related.trans (related_atR a) (Related.cast _ _)))
      (Related.symm (Related.trans (related_atR b) (Related.cast _ _)))) r)
  | symm _ ih => exact (C.S q).eqv_symm ih
  | trans _ _ ih₁ ih₂ => exact (C.S q).eqv_trans ih₁ ih₂

/-- The value of a function that respects the relation at an element whose class is related to `x` is its value
at the representative of `x`. -/
theorem lift_eqv {p : K.P} {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (B : (C.S p).U ℓ₂)
    (f : KripkeFunction C A (constFamily C A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) →
      (C.S q).Eqv _ (f.f h a) (f.f h b)) {q : K.P} (h : K.le q p) (a : (C.S q).El (C.resU h A))
    (x : (C.S q).El (C.resU h (F.quot A R))) (r : Related (C.S q) ((F.cls A R).f h a) x) :
    (C.S q).Eqv _ (f.f h a) (f.f h (I.repAt R h x)) :=
  closure_resp R B f hf h (I.eff_at R h a (I.repAt R h x) (Related.trans r (I.spec_at R h x)))

/-! ## The lift and the induction principle -/

/-- **`Quot.lift`**: the function at the representative. -/
def lift {p : K.P} {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (B : (C.S p).U ℓ₂)
    (f : KripkeFunction C A (constFamily C A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) →
      (C.S q).Eqv _ (f.f h a) (f.f h b)) : KripkeFunction C (F.quot A R) (constFamily C (F.quot A R) B) where
  f := fun {_} h x => f.f h (I.repAt R h x)
  resp := fun {_} h {y y'} r =>
    Related.hEqv (Related.of_eqv (I.lift_eqv R B f hf h (I.repAt R h y) y'
      (Related.trans (Related.symm (I.spec_at R h y)) (Related.of_eqv r)))) _
  nat := fun {_ _} h h' y =>
    Related.hEqv (Related.trans ⟨_, f.nat h h' (I.repAt R h y)⟩
      (Related.of_eqv (I.lift_eqv R B f hf (K.trans h' h) (resR C h h' (I.repAt R h y)) (resR C h h' y)
        (Related.trans (Related.symm ⟨_, (F.cls A R).nat h h' (I.repAt R h y)⟩)
          (Related.trans (C.resEl_related h' (Related.symm (I.spec_at R h y))) (related_resR h h' y)))))) _

/-- The lift at a class is the function. -/
theorem lift_cls {p : K.P} {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (B : (C.S p).U ℓ₂)
    (f : KripkeFunction C A (constFamily C A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) →
      (C.S q).Eqv _ (f.f h a) (f.f h b)) {q : K.P} (h : K.le q p) (a : (C.S q).El (C.resU h A)) :
    (C.S q).Eqv _ ((I.lift R B f hf).f h ((F.cls A R).f h a)) (f.f h a) :=
  (C.S q).eqv_symm (I.lift_eqv R B f hf h a ((F.cls A R).f h a) (Related.refl _))

/-- Congruence and naturality of the lift. -/
theorem lift_along {p q : K.P} (h : K.le q p) {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁} {B : (C.S p).U ℓ₂} {B₁ : (C.S q).U ℓ₂}
    {f : KripkeFunction C A (constFamily C A B)} {f₁ : KripkeFunction C A₁ (constFamily C A₁ B₁)}
    (hf : ∀ {s : K.P} (h : K.le s p) (a b : (C.S s).El (C.resU h A)), (C.S s).El (R.rel h a b) →
      (C.S s).Eqv _ (f.f h a) (f.f h b))
    (hf₁ : ∀ {s : K.P} (h : K.le s q) (a b : (C.S s).El (C.resU h A₁)), (C.S s).El (R₁.rel h a b) →
      (C.S s).Eqv _ (f₁.f h a) (f₁.f h b))
    (cA : CodeAlong C h A A₁) (cR : RelationAlong C h R R₁) (_cB : CodeAlong C h B B₁)
    (cf : FunctionAlong C h f f₁) : FunctionAlong C h (I.lift R B f hf) (I.lift R₁ B₁ f₁ hf₁) := by
  intro s h' y y₁ ry
  have c : (C.S s).CodeEq (C.resU (K.trans h' h) A) (C.resU h' A₁) :=
    ((C.S s).codeEq_equiv _).trans (((C.S s).codeEq_equiv _).symm (C.resU_trans h h' A)) (C.resU_congr h' cA)
  have ra : Related (C.S s) (I.repAt R (K.trans h' h) y) ((C.S s).cast c (I.repAt R (K.trans h' h) y)) :=
    Related.cast _ _
  have h1 := cf h' _ _ ra
  have h2 := F.cls_along h cA cR h' _ _ ra
  have h3 := I.lift_eqv R₁ B₁ f₁ hf₁ h' _ y₁
    (Related.trans (Related.symm h2) (Related.trans (Related.symm (I.spec_at R (K.trans h' h) y)) ry))
  exact Related.trans h1 (Related.of_eqv h3)

/-- **`Quot.ind`**: the hypothesis at the representative, transported along the family. -/
def ind {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (β : KripkeFamily C (F.quot A R) 0)
    (H : ∀ {q : K.P} (h : K.le q p) (a : (C.S q).El (C.resU h A)), (C.S q).El (β.fam h ((F.cls A R).f h a)))
    {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.quot A R))) : (C.S q).El (β.fam h x) :=
  (C.S q).cast (β.resp h (Related.eqv (Related.symm (I.spec_at R h x)))) (H h (I.repAt R h x))

end QuotInv

/-! ## The full quotients -/

/-- **Quotients with the lift and the induction principle, from a representative.** -/
noncomputable def fullQuotOf {C : KripkeCore.{v, w} K} (F : QuotFormer C) (I : QuotInv C F) : FullQuot C where
  quot := F.quot
  cls := F.cls
  quot_along := F.quot_along
  cls_along := F.cls_along
  sound := F.sound
  lift := fun {_ _ _ _} R B f hf => I.lift R B f hf
  lift_cls := fun {_ _ _ _} R B f hf {_} h a => I.lift_cls R B f hf h a
  lift_along := fun {_ _} h {_ _ _ _ _ _ _ _ _ _} hf hf₁ cA cR cB cf => I.lift_along h hf hf₁ cA cR cB cf
  ind := fun {_ _ _} R β H {_} h x => I.ind R β H h x

/-- The formers of the full quotients are the given ones. -/
theorem fullQuotOf_toFormer {C : KripkeCore.{v, w} K} (F : QuotFormer C) (I : QuotInv C F) :
    (fullQuotOf F I).toFormer = F := rfl

end SheafModel
