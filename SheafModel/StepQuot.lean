/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepIso
import SheafModel.TowerCore
import SheafModel.FullModel

/-!
# Quotients of a core of named codes, from isomorphisms

Let `N` be the quotients of a core `C` and `D` names for the codes of `C`. A quotient former on the named codes
whose codes are isomorphic to the quotients of `N` (`QuotCmp N D`) gives the quotients of the core `D.core` of
named codes (`QuotCmp.full`): the class map, `sound`, `lift` and `ind` are those of `N`, carried along the
isomorphism.

* `Deco.funFstC`, `Deco.funOfFstC`: a function of `D.core` into a constant family is a function of `C` into a
  constant family, and conversely;
* `Deco.relFst_along`: relations on named codes that restrict to each other do so in `C`;
* `QuotCmp N D`: the former `quot`, the isomorphism `iso` with the quotient of `N`, both stable under restriction;
* `QuotCmp.cls`, `QuotCmp.lift`, `QuotCmp.ind` with their equations and their stability under restriction;
* `QuotCmp.full : FullQuot D.core`.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf Tower

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## Functions of named codes into constant families -/

/-- A function of named codes into a constant family is a function of the codes into the constant family. -/
def Deco.funFstC (D : Deco C) {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} {B : (D.core.S p).U ℓ'}
    (f : KripkeFunction D.core A (constFamily D.core A B)) : KripkeFunction C A.1 (constFamily C A.1 B.1) where
  f := fun h y => f.f h y
  resp := fun {_} h {_ _} r => f.resp h r
  nat := fun h h' y => f.nat h h' y

/-- A function of the codes into a constant family is a function of the named codes into the constant family. -/
def Deco.funOfFstC (D : Deco C) {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} {B : (D.core.S p).U ℓ'}
    (f : KripkeFunction C A.1 (constFamily C A.1 B.1)) : KripkeFunction D.core A (constFamily D.core A B) where
  f := fun h y => f.f h y
  resp := fun {_} h {_ _} r => f.resp h r
  nat := fun h h' y => f.nat h h' y

/-- Relations on named codes that restrict to each other are relations on the codes that restrict to each other. -/
theorem Deco.relFst_along (D : Deco C) {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (D.core.S p).U ℓ}
    {A₁ : (D.core.S q).U ℓ} {R : KripkeRelation D.core A} {R₁ : KripkeRelation D.core A₁}
    (cR : RelationAlong D.core h R R₁) : RelationAlong C h (D.relFst R) (D.relFst R₁) :=
  fun {_} h' x y x₁ y₁ r r' => cR h' x y x₁ y₁ r r'

/-- Functions of named codes that restrict to each other are functions of the codes that restrict to each other. -/
theorem Deco.funFstC_along (D : Deco C) {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ}
    {A₁ : (D.core.S q).U ℓ} {B : (D.core.S p).U ℓ'} {B₁ : (D.core.S q).U ℓ'}
    {f : KripkeFunction D.core A (constFamily D.core A B)}
    {f₁ : KripkeFunction D.core A₁ (constFamily D.core A₁ B₁)} (cf : FunctionAlong D.core h f f₁) :
    FunctionAlong C h (D.funFstC f) (D.funFstC f₁) :=
  fun {_} h' y y₁ r => cf h' y y₁ r

/-- Functions of the codes that restrict to each other are functions of the named codes that restrict to each
other. -/
theorem Deco.funOfFstC_along (D : Deco C) {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ}
    {A₁ : (D.core.S q).U ℓ} {B : (D.core.S p).U ℓ'} {B₁ : (D.core.S q).U ℓ'}
    {f : KripkeFunction C A.1 (constFamily C A.1 B.1)} {f₁ : KripkeFunction C A₁.1 (constFamily C A₁.1 B₁.1)}
    (cf : FunctionAlong C h f f₁) : FunctionAlong D.core h (D.funOfFstC f) (D.funOfFstC f₁) :=
  fun {_} h' y y₁ r => cf h' y y₁ r

/-! ## The data -/

/-- A quotient former on named codes, isomorphic to the quotients of the core. -/
structure QuotCmp (N : FullQuot C) (D : Deco C) : Type (max v w) where
  quot : ∀ {p : K.P} {ℓ : Nat} (A : (D.core.S p).U ℓ), KripkeRelation D.core A → (D.core.S p).U ℓ
  quot_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (D.core.S p).U ℓ} {A₁ : (D.core.S q).U ℓ}
    {R : KripkeRelation D.core A} {R₁ : KripkeRelation D.core A₁}, CodeAlong D.core h A A₁ →
    RelationAlong D.core h R R₁ → CodeAlong D.core h (quot A R) (quot A₁ R₁)
  iso : ∀ {p : K.P} {ℓ : Nat} (A : (D.core.S p).U ℓ) (R : KripkeRelation D.core A),
    KIso C (quot A R).1 (N.quot A.1 (D.relFst R))
  iso_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (D.core.S p).U ℓ} {A₁ : (D.core.S q).U ℓ}
    {R : KripkeRelation D.core A} {R₁ : KripkeRelation D.core A₁}, CodeAlong D.core h A A₁ →
    RelationAlong D.core h R R₁ → KIso.Along h (iso A R) (iso A₁ R₁)

namespace QuotCmp

variable {N : FullQuot C} {D : Deco C} (X : QuotCmp N D)

/-! ## The class map -/

/-- The class map on the codes: the class map of the core, then the inverse of the isomorphism. -/
def clsC {p : K.P} {ℓ : Nat} (A : (D.core.S p).U ℓ) (R : KripkeRelation D.core A) :
    KripkeFunction C A.1 (constFamily C A.1 (X.quot A R).1) :=
  KripkeFunction.compC (X.iso A R).inv (N.cls A.1 (D.relFst R))

/-- **The class map** of the quotient of a named code. -/
def cls {p : K.P} {ℓ : Nat} (A : (D.core.S p).U ℓ) (R : KripkeRelation D.core A) :
    KripkeFunction D.core A (constFamily D.core A (X.quot A R)) :=
  D.funOfFstC (X.clsC A R)

/-- The class maps on the codes restrict to each other. -/
theorem clsC_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (D.core.S p).U ℓ} {A₁ : (D.core.S q).U ℓ}
    {R : KripkeRelation D.core A} {R₁ : KripkeRelation D.core A₁} (cA : CodeAlong D.core h A A₁)
    (cR : RelationAlong D.core h R R₁) : FunctionAlong C h (X.clsC A R) (X.clsC A₁ R₁) :=
  KripkeFunction.compC_along h (X.iso_along h cA cR).inv (N.cls_along h cA (D.relFst_along h cR))

/-- The class maps restrict to each other. -/
theorem cls_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (D.core.S p).U ℓ} {A₁ : (D.core.S q).U ℓ}
    {R : KripkeRelation D.core A} {R₁ : KripkeRelation D.core A₁} (cA : CodeAlong D.core h A A₁)
    (cR : RelationAlong D.core h R R₁) : FunctionAlong D.core h (X.cls A R) (X.cls A₁ R₁) :=
  D.funOfFstC_along h (X.clsC_along h cA cR)

/-- The classes of two elements in the relation are related. -/
theorem clsC_sound {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A) {q : K.P}
    (h : K.le q p) (a b : (C.S q).El (C.resU h A.1)) (e : (C.S q).El ((D.relFst R).rel h a b)) :
    Related (C.S q) ((X.clsC A R).f h a) ((X.clsC A R).f h b) :=
  fun_related (X.iso A R).inv h (Related.of_eqv (N.sound (D.relFst R) h a b e))

/-- `Quot.sound` for the quotient of a named code. -/
theorem sound {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A) {q : K.P}
    (h : K.le q p) (a b : (D.core.S q).El (D.core.resU h A)) (e : (D.core.S q).El (R.rel h a b)) :
    (D.core.S q).Eqv _ ((X.cls A R).f h a) ((X.cls A R).f h b) :=
  Related.eqv (X.clsC_sound R h a b e)

/-! ## The lift -/

/-- A function of named codes that respects a relation respects it as a function of the codes. -/
theorem respFst {p : K.P} {ℓ ℓ₂ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A)
    {B : (D.core.S p).U ℓ₂} (f : KripkeFunction D.core A (constFamily D.core A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (D.core.S q).El (D.core.resU h A)), (D.core.S q).El (R.rel h a b) →
      (D.core.S q).Eqv _ (f.f h a) (f.f h b)) {q : K.P} (h : K.le q p) (a b : (C.S q).El (C.resU h A.1))
    (e : (C.S q).El ((D.relFst R).rel h a b)) : (C.S q).Eqv _ ((D.funFstC f).f h a) ((D.funFstC f).f h b) :=
  hf h a b e

/-- The lift on the codes: the isomorphism, then the lift of the core. -/
def liftC {p : K.P} {ℓ ℓ₂ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A) (B : (D.core.S p).U ℓ₂)
    (f : KripkeFunction D.core A (constFamily D.core A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (D.core.S q).El (D.core.resU h A)), (D.core.S q).El (R.rel h a b) →
      (D.core.S q).Eqv _ (f.f h a) (f.f h b)) :
    KripkeFunction C (X.quot A R).1 (constFamily C (X.quot A R).1 B.1) :=
  KripkeFunction.compC (N.lift (D.relFst R) B.1 (D.funFstC f) (fun {_} h a b e => respFst R f hf h a b e))
    (X.iso A R).to

/-- **The lift** of a function that respects the relation to the quotient of a named code. -/
def lift {p : K.P} {ℓ ℓ₂ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A) (B : (D.core.S p).U ℓ₂)
    (f : KripkeFunction D.core A (constFamily D.core A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (D.core.S q).El (D.core.resU h A)), (D.core.S q).El (R.rel h a b) →
      (D.core.S q).Eqv _ (f.f h a) (f.f h b)) :
    KripkeFunction D.core (X.quot A R) (constFamily D.core (X.quot A R) B) :=
  D.funOfFstC (X.liftC R B f hf)

/-- The lift on the codes at a class is the function. -/
theorem liftC_clsC {p : K.P} {ℓ ℓ₂ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A)
    (B : (D.core.S p).U ℓ₂) (f : KripkeFunction D.core A (constFamily D.core A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (D.core.S q).El (D.core.resU h A)), (D.core.S q).El (R.rel h a b) →
      (D.core.S q).Eqv _ (f.f h a) (f.f h b)) {q : K.P} (h : K.le q p) (a : (C.S q).El (C.resU h A.1)) :
    Related (C.S q) ((X.liftC R B f hf).f h ((X.clsC A R).f h a)) ((D.funFstC f).f h a) :=
  Related.trans
    (fun_related (N.lift (D.relFst R) B.1 (D.funFstC f) (fun {_} h a b e => respFst R f hf h a b e)) h
      ((X.iso A R).to_inv h ((N.cls A.1 (D.relFst R)).f h a)))
    (Related.of_eqv (N.lift_cls (D.relFst R) B.1 (D.funFstC f) (fun {_} h a b e => respFst R f hf h a b e) h a))

/-- The lift at a class is the function. -/
theorem lift_cls {p : K.P} {ℓ ℓ₂ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A)
    (B : (D.core.S p).U ℓ₂) (f : KripkeFunction D.core A (constFamily D.core A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (D.core.S q).El (D.core.resU h A)), (D.core.S q).El (R.rel h a b) →
      (D.core.S q).Eqv _ (f.f h a) (f.f h b)) {q : K.P} (h : K.le q p) (a : (D.core.S q).El (D.core.resU h A)) :
    (D.core.S q).Eqv _ ((X.lift R B f hf).f h ((X.cls A R).f h a)) (f.f h a) :=
  Related.eqv (X.liftC_clsC R B f hf h a)

/-- The lifts on the codes restrict to each other. -/
theorem liftC_along {p q : K.P} (h : K.le q p) {ℓ ℓ₂ : Nat} {A : (D.core.S p).U ℓ} {A₁ : (D.core.S q).U ℓ}
    {R : KripkeRelation D.core A} {R₁ : KripkeRelation D.core A₁} {B : (D.core.S p).U ℓ₂}
    {B₁ : (D.core.S q).U ℓ₂} {f : KripkeFunction D.core A (constFamily D.core A B)}
    {f₁ : KripkeFunction D.core A₁ (constFamily D.core A₁ B₁)}
    (hf : ∀ {s : K.P} (h : K.le s p) (a b : (D.core.S s).El (D.core.resU h A)), (D.core.S s).El (R.rel h a b) →
      (D.core.S s).Eqv _ (f.f h a) (f.f h b))
    (hf₁ : ∀ {s : K.P} (h : K.le s q) (a b : (D.core.S s).El (D.core.resU h A₁)),
      (D.core.S s).El (R₁.rel h a b) → (D.core.S s).Eqv _ (f₁.f h a) (f₁.f h b))
    (cA : CodeAlong D.core h A A₁) (cR : RelationAlong D.core h R R₁) (cB : CodeAlong D.core h B B₁)
    (cf : FunctionAlong D.core h f f₁) : FunctionAlong C h (X.liftC R B f hf) (X.liftC R₁ B₁ f₁ hf₁) :=
  KripkeFunction.compC_along h
    (N.lift_along h (fun {_} h a b e => respFst R f hf h a b e) (fun {_} h a b e => respFst R₁ f₁ hf₁ h a b e)
      cA (D.relFst_along h cR) cB (D.funFstC_along h cf))
    (X.iso_along h cA cR).to

/-- The lifts restrict to each other. -/
theorem lift_along {p q : K.P} (h : K.le q p) {ℓ ℓ₂ : Nat} {A : (D.core.S p).U ℓ} {A₁ : (D.core.S q).U ℓ}
    {R : KripkeRelation D.core A} {R₁ : KripkeRelation D.core A₁} {B : (D.core.S p).U ℓ₂}
    {B₁ : (D.core.S q).U ℓ₂} {f : KripkeFunction D.core A (constFamily D.core A B)}
    {f₁ : KripkeFunction D.core A₁ (constFamily D.core A₁ B₁)}
    (hf : ∀ {s : K.P} (h : K.le s p) (a b : (D.core.S s).El (D.core.resU h A)), (D.core.S s).El (R.rel h a b) →
      (D.core.S s).Eqv _ (f.f h a) (f.f h b))
    (hf₁ : ∀ {s : K.P} (h : K.le s q) (a b : (D.core.S s).El (D.core.resU h A₁)),
      (D.core.S s).El (R₁.rel h a b) → (D.core.S s).Eqv _ (f₁.f h a) (f₁.f h b))
    (cA : CodeAlong D.core h A A₁) (cR : RelationAlong D.core h R R₁) (cB : CodeAlong D.core h B B₁)
    (cf : FunctionAlong D.core h f f₁) : FunctionAlong D.core h (X.lift R B f hf) (X.lift R₁ B₁ f₁ hf₁) :=
  D.funOfFstC_along h (X.liftC_along h hf hf₁ cA cR cB cf)

/-! ## Induction -/

/-- The family of propositions over the quotient of the core of a family over the quotient of a named code. -/
def indFam {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A)
    (β : KripkeFamily D.core (X.quot A R) 0) : KripkeFamily C (N.quot A.1 (D.relFst R)) 0 :=
  (D.famFst β).comap (X.iso A R).inv

/-- The family at an element and at the inverse of its image are equal codes. -/
theorem indFam_codeEq {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A)
    (β : KripkeFamily D.core (X.quot A R) 0) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h (X.quot A R).1)) :
    (C.S q).CodeEq ((X.indFam R β).fam h ((X.iso A R).to.f h x)) ((D.famFst β).fam h x) :=
  (D.famFst β).fam_related h ((X.iso A R).inv_to h x)

/-- The induction principle of the core at the image of an element. -/
def indC {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A)
    (β : KripkeFamily D.core (X.quot A R) 0)
    (H : ∀ {q : K.P} (h : K.le q p) (a : (D.core.S q).El (D.core.resU h A)),
      (D.core.S q).El (β.fam h ((X.cls A R).f h a)))
    {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (X.quot A R).1)) :
    (C.S q).El ((X.indFam R β).fam h ((X.iso A R).to.f h x)) :=
  N.ind (D.relFst R) (X.indFam R β) (fun {_} h a => H h a) h ((X.iso A R).to.f h x)

/-- **`Quot.ind`** for the quotient of a named code. -/
def ind {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A)
    (β : KripkeFamily D.core (X.quot A R) 0)
    (H : ∀ {q : K.P} (h : K.le q p) (a : (D.core.S q).El (D.core.resU h A)),
      (D.core.S q).El (β.fam h ((X.cls A R).f h a)))
    {q : K.P} (h : K.le q p) (x : (D.core.S q).El (D.core.resU h (X.quot A R))) : (D.core.S q).El (β.fam h x) :=
  (C.S q).cast (X.indFam_codeEq R β h x) (X.indC R β H h x)

/-! ## The quotients -/

/-- **The quotients of the named codes**: the former `quot`, with the class map, `sound`, `lift` and `ind` of the
core carried along the isomorphism. -/
def full : FullQuot D.core where
  quot := fun {_ _} A R => X.quot A R
  cls := fun {_ _} A R => X.cls A R
  quot_along := fun {_ _} h {_ _ _ _ _} cA cR => X.quot_along h cA cR
  cls_along := fun {_ _} h {_ _ _ _ _} cA cR => X.cls_along h cA cR
  sound := fun {_ _ _} R {_} h a b e => X.sound R h a b e
  lift := fun {_ _ _ _} R B f hf => X.lift R B f hf
  lift_cls := fun {_ _ _ _} R B f hf {_} h a => X.lift_cls R B f hf h a
  lift_along := fun {_ _} h {_ _ _ _ _ _ _ _ _ _} hf hf₁ cA cR cB cf => X.lift_along h hf hf₁ cA cR cB cf
  ind := fun {_ _ _} R β H {_} h x => X.ind R β H h x

/-- The former of the quotients of the named codes is the given one. -/
theorem full_quot {p : K.P} {ℓ : Nat} (A : (D.core.S p).U ℓ) (R : KripkeRelation D.core A) :
    X.full.quot A R = X.quot A R :=
  rfl

end QuotCmp

end SheafModel
