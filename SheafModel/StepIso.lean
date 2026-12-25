/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv

/-!
# Isomorphisms of codes of a Kripke core

The step for sheaves forms the inductive types of a level up to `n` from codes of the model below. Such a code is
not equal to the inductive type of the model above: it is isomorphic to it. The recursors are those of the model
above, carried along the isomorphism (`SheafModel/StepNat.lean`, `StepSum.lean`, `StepQuot.lean`, `StepW.lean`).

* `KripkeFunction.mkConst`: a Kripke function into a constant family from values that respect the relation and
  restriction;
* `KripkeFunction.castC`, `KripkeFunction.compC`: the function of an equality of codes, the composite;
* `KIso C A A'`: two Kripke functions between two codes at one stage, inverse to each other up to the relation;
  `KIso.refl`, `KIso.ofCodeEq`, `KIso.symm`, `KIso.trans`;
* `KIso.Along h i i₁`: the isomorphism `i₁` at a later stage is the restriction of `i`;
* `KripkeFamily.comap`: a family over `A` along a function from `A'` into `A`.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf Tower

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## Functions into a constant family -/

/-- A Kripke function into a constant family, from values that respect the relation and restriction. -/
def KripkeFunction.mkConst {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'}
    (f : ∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h A'))
    (resp : ∀ {q : K.P} (h : K.le q p) {y y' : (C.S q).El (C.resU h A)}, Related (C.S q) y y' →
      Related (C.S q) (f h y) (f h y'))
    (nat : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : (C.S q).El (C.resU h A)),
      Related (C.S s) (C.resEl h' (f h y)) (f (K.trans h' h) (resR C h h' y))) :
    KripkeFunction C A (constFamily C A A') where
  f := fun {_} h y => f h y
  resp := fun {_} h {_ _} r => Related.hEqv (resp h (Related.of_eqv r)) _
  nat := fun {_ _} h h' y => Related.hEqv (nat h h' y) _

/-- The value of a function into a constant family, as an element of the restriction of the code. -/
abbrev KripkeFunction.app {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'}
    (f : KripkeFunction C A (constFamily C A A')) {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)) :
    (C.S q).El (C.resU h A') :=
  f.f h y

/-- The element of a restriction of an element of the restriction along a composite is related to it. -/
theorem resR_related {p q s : K.P} (h : K.le q p) (h' : K.le s q) {ℓ : Nat} {A : (C.S p).U ℓ}
    (y : (C.S q).El (C.resU h A)) : Related (C.S s) (C.resEl h' y) (resR C h h' y) :=
  Related.cast _ _

/-- The element of the restriction along the identity of an element is related to it. -/
theorem atR_related {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (y : (C.S p).El A) :
    Related (C.S p) y (atR C y) :=
  Related.cast _ _

/-- The function of an equality of codes. -/
def KripkeFunction.castC {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} (c : (C.S p).CodeEq A A') :
    KripkeFunction C A (constFamily C A A') :=
  KripkeFunction.mkConst (fun {q} h y => (C.S q).cast (C.resU_congr h c) y)
    (fun {_} _ {y y'} r => Related.trans (Related.symm (Related.cast _ y)) (Related.trans r (Related.cast _ y')))
    (fun {_ _} h h' y => Related.trans (C.resEl_related h' (Related.symm (Related.cast _ y)))
      (Related.trans (resR_related h h' y) (Related.cast _ _)))

theorem KripkeFunction.castC_related {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} (c : (C.S p).CodeEq A A')
    {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)) :
    Related (C.S q) ((KripkeFunction.castC c).f h y) y :=
  Related.symm (Related.cast _ y)

/-- The composite of two functions into constant families. -/
def KripkeFunction.compC {p : K.P} {ℓ ℓ' ℓ'' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'} {A'' : (C.S p).U ℓ''}
    (g : KripkeFunction C A' (constFamily C A' A'')) (f : KripkeFunction C A (constFamily C A A')) :
    KripkeFunction C A (constFamily C A A'') :=
  KripkeFunction.mkConst (fun {_} h y => g.f h (f.f h y))
    (fun {_} h {_ _} r => fun_related g h (fun_related f h r))
    (fun {_ _} h h' y => fun_res_related g h h' (f.f h y) (f.f (K.trans h' h) (resR C h h' y))
      (fun_res_related f h h' y (resR C h h' y) (resR_related h h' y)))

/-- Functions that restrict to each other have composites that restrict to each other. -/
theorem KripkeFunction.compC_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' ℓ'' : Nat} {A : (C.S p).U ℓ}
    {A' : (C.S p).U ℓ'} {A'' : (C.S p).U ℓ''} {A₁ : (C.S q).U ℓ} {A₁' : (C.S q).U ℓ'} {A₁'' : (C.S q).U ℓ''}
    {g : KripkeFunction C A' (constFamily C A' A'')} {f : KripkeFunction C A (constFamily C A A')}
    {g₁ : KripkeFunction C A₁' (constFamily C A₁' A₁'')} {f₁ : KripkeFunction C A₁ (constFamily C A₁ A₁')}
    (cg : FunctionAlong C hq g g₁) (cf : FunctionAlong C hq f f₁) :
    FunctionAlong C hq (KripkeFunction.compC g f) (KripkeFunction.compC g₁ f₁) :=
  fun {_} h' y y₁ r => cg h' _ _ (cf h' y y₁ r)

/-- The functions of two equalities of codes restrict to each other. -/
theorem KripkeFunction.castC_along {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A A' : (C.S p).U ℓ}
    {A₁ A₁' : (C.S q).U ℓ} (c : (C.S p).CodeEq A A') (c₁ : (C.S q).CodeEq A₁ A₁') :
    FunctionAlong C hq (KripkeFunction.castC c) (KripkeFunction.castC c₁) :=
  fun {_} h' y y₁ r => Related.trans (KripkeFunction.castC_related c (K.trans h' hq) y)
    (Related.trans r (Related.symm (KripkeFunction.castC_related c₁ h' y₁)))

/-! ## Isomorphisms -/

/-- **An isomorphism of two codes at one stage**: two Kripke functions, inverse to each other up to the relation. -/
structure KIso (C : KripkeCore.{v, w} K) {p : K.P} {ℓ ℓ' : Nat} (A : (C.S p).U ℓ) (A' : (C.S p).U ℓ') :
    Type (max v w) where
  to : KripkeFunction C A (constFamily C A A')
  inv : KripkeFunction C A' (constFamily C A' A)
  inv_to : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)), Related (C.S q) (inv.f h (to.f h x)) x
  to_inv : ∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A')), Related (C.S q) (to.f h (inv.f h y)) y

namespace KIso

/-- The isomorphism of an equality of codes. -/
def ofCodeEq {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} (c : (C.S p).CodeEq A A') : KIso C A A' where
  to := KripkeFunction.castC c
  inv := KripkeFunction.castC (((C.S p).codeEq_equiv ℓ).symm c)
  inv_to := fun {_} h x => Related.trans (KripkeFunction.castC_related _ h _) (KripkeFunction.castC_related c h x)
  to_inv := fun {_} h y => Related.trans (KripkeFunction.castC_related c h _) (KripkeFunction.castC_related _ h y)

/-- The identity. -/
def refl {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) : KIso C A A :=
  ofCodeEq ((C.S p).codeEq_refl A)

/-- The inverse. -/
def symm {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'} (i : KIso C A A') : KIso C A' A where
  to := i.inv
  inv := i.to
  inv_to := i.to_inv
  to_inv := i.inv_to

/-- The composite. -/
def trans {p : K.P} {ℓ ℓ' ℓ'' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'} {A'' : (C.S p).U ℓ''}
    (i : KIso C A A') (j : KIso C A' A'') : KIso C A A'' where
  to := KripkeFunction.compC j.to i.to
  inv := KripkeFunction.compC i.inv j.inv
  inv_to := fun {_} h x => Related.trans (fun_related i.inv h (j.inv_to h (i.to.f h x))) (i.inv_to h x)
  to_inv := fun {_} h y => Related.trans (fun_related j.to h (i.to_inv h (j.inv.f h y))) (j.to_inv h y)

/-- **The isomorphism `i₁` at a later stage is the restriction of `i`.** -/
structure Along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'}
    {A₁ : (C.S q).U ℓ} {A₁' : (C.S q).U ℓ'} (i : KIso C A A') (i₁ : KIso C A₁ A₁') : Prop where
  to : FunctionAlong C hq i.to i₁.to
  inv : FunctionAlong C hq i.inv i₁.inv

theorem Along.symm {p q : K.P} {hq : K.le q p} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'}
    {A₁ : (C.S q).U ℓ} {A₁' : (C.S q).U ℓ'} {i : KIso C A A'} {i₁ : KIso C A₁ A₁'} (a : Along hq i i₁) :
    Along hq i.symm i₁.symm :=
  ⟨a.inv, a.to⟩

theorem Along.trans {p q : K.P} {hq : K.le q p} {ℓ ℓ' ℓ'' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'}
    {A'' : (C.S p).U ℓ''} {A₁ : (C.S q).U ℓ} {A₁' : (C.S q).U ℓ'} {A₁'' : (C.S q).U ℓ''} {i : KIso C A A'}
    {j : KIso C A' A''} {i₁ : KIso C A₁ A₁'} {j₁ : KIso C A₁' A₁''} (a : Along hq i i₁) (b : Along hq j j₁) :
    Along hq (i.trans j) (i₁.trans j₁) :=
  ⟨KripkeFunction.compC_along hq b.to a.to, KripkeFunction.compC_along hq a.inv b.inv⟩

theorem Along.ofCodeEq {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A A' : (C.S p).U ℓ} {A₁ A₁' : (C.S q).U ℓ}
    (c : (C.S p).CodeEq A A') (c₁ : (C.S q).CodeEq A₁ A₁') : Along hq (KIso.ofCodeEq c) (KIso.ofCodeEq c₁) :=
  ⟨KripkeFunction.castC_along hq c c₁, KripkeFunction.castC_along hq (((C.S p).codeEq_equiv ℓ).symm c)
    (((C.S q).codeEq_equiv ℓ).symm c₁)⟩

/-- An isomorphism reflects the relation. -/
theorem to_related_iff {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'} (i : KIso C A A')
    {q : K.P} (h : K.le q p) (x y : (C.S q).El (C.resU h A)) :
    Related (C.S q) (i.to.f h x) (i.to.f h y) ↔ Related (C.S q) x y :=
  ⟨fun r => Related.trans (Related.symm (i.inv_to h x)) (Related.trans (fun_related i.inv h r) (i.inv_to h y)),
    fun r => fun_related i.to h r⟩

/-- The value of the isomorphism at a restriction, at related elements of two stages. -/
theorem to_res {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'} (i : KIso C A A')
    {q s : K.P} (h : K.le q p) (h' : K.le s q) (x : (C.S q).El (C.resU h A))
    (x' : (C.S s).El (C.resU (K.trans h' h) A)) (r : Related (C.S s) (C.resEl h' x) x') :
    Related (C.S s) (C.resEl h' (i.to.f h x)) (i.to.f (K.trans h' h) x') :=
  fun_res_related i.to h h' x x' r

end KIso

/-! ## Families along a function -/

/-- **A family over `A` along a function from `A'` into `A`.** -/
def KripkeFamily.comap {p : K.P} {ℓ ℓ' ℓ'' : Nat} {A : (C.S p).U ℓ} {A' : (C.S p).U ℓ'}
    (M : KripkeFamily C A ℓ'') (g : KripkeFunction C A' (constFamily C A' A)) : KripkeFamily C A' ℓ'' where
  fam := fun {_} h y => M.fam h (g.f h y)
  resp := fun {_} h {_ _} r => M.resp h (Related.eqv (fun_related g h (Related.of_eqv r)))
  nat := fun {_ s} h h' y => ((C.S s).codeEq_equiv ℓ'').trans (M.nat h h' (g.f h y))
    (M.resp (K.trans h' h) (Related.eqv (Related.trans (Related.symm (resR_related h h' (g.f h y)))
      (fun_res_related g h h' y (resR C h h' y) (resR_related h h' y)))))

/-- The values of a family at related elements are equal codes. -/
theorem KripkeFamily.fam_related {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (M : KripkeFamily C A ℓ')
    {q : K.P} (h : K.le q p) {y y' : (C.S q).El (C.resU h A)} (r : Related (C.S q) y y') :
    (C.S q).CodeEq (M.fam h y) (M.fam h y') :=
  M.resp h (Related.eqv r)

/-- Families that restrict to each other, along functions that restrict to each other. -/
theorem KripkeFamily.comap_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' ℓ'' : Nat} {A : (C.S p).U ℓ}
    {A' : (C.S p).U ℓ'} {A₁ : (C.S q).U ℓ} {A₁' : (C.S q).U ℓ'} {M : KripkeFamily C A ℓ''}
    {M₁ : KripkeFamily C A₁ ℓ''} {g : KripkeFunction C A' (constFamily C A' A)}
    {g₁ : KripkeFunction C A₁' (constFamily C A₁' A₁)} (cM : FamilyAlong C hq M M₁)
    (cg : FunctionAlong C hq g g₁) : FamilyAlong C hq (M.comap g) (M₁.comap g₁) :=
  fun {_} h' y y₁ r => cM h' _ _ (cg h' y y₁ r)

end SheafModel
