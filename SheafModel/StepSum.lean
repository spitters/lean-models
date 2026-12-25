/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepIso
import SheafModel.TowerCore

/-!
# Binary sums of a core of named codes, from isomorphisms

Let `N : FullSum C` be the sums of a core `C` and `D : Deco C` names for its codes. A sum former on the named codes
whose codes are isomorphic to the sums of `C`, naturally in the stage (`SumCmp N D`), gives the sums of the core of
named codes (`SumCmp.full : FullSum D.core`).

* `SumCmp.inl`, `SumCmp.inr`: the injections of `N` followed by the inverse of the isomorphism;
* `SumCmp.motive`: the motive over the sum of `C`, along the inverse of the isomorphism;
* `SumCmp.recC`: the case analysis of `N` for this motive;
* `SumCmp.sumRec`: the case analysis of the named codes, the value of `recC` at the image under the isomorphism;
* `SumCmp.sumRec_inl`, `SumCmp.sumRec_inr`, `SumCmp.sumRec_along`: its laws.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf Tower

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-- A sum former on named codes, isomorphic to the sums of the core. -/
structure SumCmp (N : FullSum C) (D : Deco C) : Type (max v w) where
  sum : ∀ {p : K.P} {ℓ : Nat}, 1 ≤ ℓ → (D.core.S p).U ℓ → (D.core.S p).U ℓ → (D.core.S p).U ℓ
  sum_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    {A₁ B₁ : (D.core.S q).U ℓ}, CodeAlong D.core h A A₁ → CodeAlong D.core h B B₁ →
    CodeAlong D.core h (sum hℓ A B) (sum hℓ A₁ B₁)
  iso : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (D.core.S p).U ℓ), KIso C (sum hℓ A B).1 (N.sum hℓ A.1 B.1)
  iso_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    {A₁ B₁ : (D.core.S q).U ℓ}, CodeAlong D.core h A A₁ → CodeAlong D.core h B B₁ →
    KIso.Along h (iso hℓ A B) (iso hℓ A₁ B₁)

namespace SumCmp

variable {N : FullSum C} {D : Deco C} (X : SumCmp N D)

/-! ## The injections -/

/-- The left injection: that of the core, followed by the inverse of the isomorphism. -/
def inl {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (D.core.S p).U ℓ) :
    KripkeFunction D.core A (constFamily D.core A (X.sum hℓ A B)) :=
  D.funOfFst (KripkeFunction.compC (X.iso hℓ A B).inv (N.inl hℓ A.1 B.1))

/-- The right injection: that of the core, followed by the inverse of the isomorphism. -/
def inr {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (D.core.S p).U ℓ) :
    KripkeFunction D.core B (constFamily D.core B (X.sum hℓ A B)) :=
  D.funOfFst (KripkeFunction.compC (X.iso hℓ A B).inv (N.inr hℓ A.1 B.1))

theorem inl_along {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    {A₁ B₁ : (D.core.S q).U ℓ} (cA : CodeAlong D.core h A A₁) (cB : CodeAlong D.core h B B₁) :
    FunctionAlong D.core h (X.inl hℓ A B) (X.inl hℓ A₁ B₁) :=
  fun {_} h' y y₁ r => (X.iso_along h hℓ cA cB).inv h' _ _
    (N.inl_along h hℓ (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1) cA cB h' y y₁ r)

theorem inr_along {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    {A₁ B₁ : (D.core.S q).U ℓ} (cA : CodeAlong D.core h A A₁) (cB : CodeAlong D.core h B B₁) :
    FunctionAlong D.core h (X.inr hℓ A B) (X.inr hℓ A₁ B₁) :=
  fun {_} h' y y₁ r => (X.iso_along h hℓ cA cB).inv h' _ _
    (N.inr_along h hℓ (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1) cA cB h' y y₁ r)

/-! ## The case analysis -/

/-- The motive over the sum of the core: the motive along the inverse of the isomorphism. -/
def motive {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ') : KripkeFamily C (N.sum hℓ A.1 B.1) ℓ' :=
  (D.famFst M).comap (X.iso hℓ A B).inv

/-- The left branch, as a section of the motive over the sum of the core. -/
def secL {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a))) :
    KripkeSection C A.1 (fun h a => (X.motive hℓ M).fam h ((N.inl hℓ A.1 B.1).f h a)) where
  f := fun {_} h a => l.f h a
  coh := fun {_ _} h h' y y' r => l.coh h h' y y' r

/-- The right branch, as a section of the motive over the sum of the core. -/
def secR {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) :
    KripkeSection C B.1 (fun h b => (X.motive hℓ M).fam h ((N.inr hℓ A.1 B.1).f h b)) where
  f := fun {_} h b => r.f h b
  coh := fun {_ _} h h' y y' c => r.coh h h' y y' c

/-- The case analysis of the core for the motive along the inverse of the isomorphism. -/
def recC {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) :
    KripkeFunction C (N.sum hℓ A.1 B.1) (X.motive hℓ M) :=
  N.sumRec hℓ (X.motive hℓ M) (X.secL hℓ M l) (X.secR hℓ M r)

/-- The value of the case analysis: that of the core at the image under the isomorphism, cast to the motive. -/
def recVal {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h (X.sum hℓ A B).1)) : (C.S q).El (M.fam h x).1 :=
  (C.S q).cast (KripkeFamily.fam_related (D.famFst M) h ((X.iso hℓ A B).inv_to h x))
    ((X.recC hℓ M l r).f h ((X.iso hℓ A B).to.f h x))

/-- The value of the case analysis is related to that of the core at the image under the isomorphism. -/
theorem recVal_related {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h (X.sum hℓ A B).1)) :
    Related (C.S q) (X.recVal hℓ M l r h x) ((X.recC hℓ M l r).f h ((X.iso hℓ A B).to.f h x)) :=
  Related.symm (Related.cast _ _)

/-- The value of the case analysis respects the relation. -/
theorem recVal_resp {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) {q : K.P} (h : K.le q p)
    {x x' : (C.S q).El (C.resU h (X.sum hℓ A B).1)} (c : Related (C.S q) x x') :
    Related (C.S q) (X.recVal hℓ M l r h x) (X.recVal hℓ M l r h x') :=
  Related.trans (X.recVal_related hℓ M l r h x)
    (Related.trans (fun_related (X.recC hℓ M l r) h (fun_related (X.iso hℓ A B).to h c))
      (Related.symm (X.recVal_related hℓ M l r h x')))

/-- The restriction of a value of the case analysis is its value at every element related to the restriction. -/
theorem recVal_res {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) {q s : K.P} (h : K.le q p)
    (h' : K.le s q) (x : (C.S q).El (C.resU h (X.sum hℓ A B).1))
    (x' : (C.S s).El (C.resU (K.trans h' h) (X.sum hℓ A B).1)) (c : Related (C.S s) (C.resEl h' x) x') :
    Related (C.S s) (C.resEl h' (X.recVal hℓ M l r h x)) (X.recVal hℓ M l r (K.trans h' h) x') :=
  Related.trans (C.resEl_related h' (X.recVal_related hℓ M l r h x))
    (Related.trans (fun_res_related (X.recC hℓ M l r) h h' _ _ ((X.iso hℓ A B).to_res h h' x x' c))
      (Related.symm (X.recVal_related hℓ M l r (K.trans h' h) x')))

/-- **The case analysis of the named codes.** -/
def sumRec {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) :
    KripkeFunction D.core (X.sum hℓ A B) M where
  f := fun {_} h x => X.recVal hℓ M l r h x
  resp := fun {_} h {_ _} c => Related.hEqv (X.recVal_resp hℓ M l r h (Related.of_eqv c)) _
  nat := fun {_ _} h h' y => Related.hEqv (X.recVal_res hℓ M l r h h' y _ (resR_related h h' y)) _

/-- The case analysis at a left injection. -/
theorem sumRec_inl {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) {q : K.P} (h : K.le q p)
    (a : (C.S q).El (C.resU h A.1)) :
    Related (C.S q) (X.recVal hℓ M l r h ((X.inl hℓ A B).f h a)) (l.f h a) :=
  Related.trans (X.recVal_related hℓ M l r h _)
    (Related.trans (fun_related (X.recC hℓ M l r) h ((X.iso hℓ A B).to_inv h ((N.inl hℓ A.1 B.1).f h a)))
      (Related.of_eqv (N.sumRec_inl hℓ (X.motive hℓ M) (X.secL hℓ M l) (X.secR hℓ M r) h a)))

/-- The case analysis at a right injection. -/
theorem sumRec_inr {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    (M : KripkeFamily D.core (X.sum hℓ A B) ℓ')
    (l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a)))
    (r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))) {q : K.P} (h : K.le q p)
    (b : (C.S q).El (C.resU h B.1)) :
    Related (C.S q) (X.recVal hℓ M l r h ((X.inr hℓ A B).f h b)) (r.f h b) :=
  Related.trans (X.recVal_related hℓ M l r h _)
    (Related.trans (fun_related (X.recC hℓ M l r) h ((X.iso hℓ A B).to_inv h ((N.inr hℓ A.1 B.1).f h b)))
      (Related.of_eqv (N.sumRec_inr hℓ (X.motive hℓ M) (X.secL hℓ M l) (X.secR hℓ M r) h b)))

/-- The motives over the sums of the core of motives that restrict to each other restrict to each other. -/
theorem motive_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    {A₁ B₁ : (D.core.S q).U ℓ} {M : KripkeFamily D.core (X.sum hℓ A B) ℓ'}
    {M₁ : KripkeFamily D.core (X.sum hℓ A₁ B₁) ℓ'} (cA : CodeAlong D.core h A A₁) (cB : CodeAlong D.core h B B₁)
    (cM : FamilyAlong D.core h M M₁) : FamilyAlong C h (X.motive hℓ M) (X.motive hℓ M₁) :=
  fun {_} h' y y₁ c => cM h' _ _ ((X.iso_along h hℓ cA cB).inv h' y y₁ c)

/-- The case analyses of the core of data that restrict to each other restrict to each other. -/
theorem recC_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    {A₁ B₁ : (D.core.S q).U ℓ} {M : KripkeFamily D.core (X.sum hℓ A B) ℓ'}
    {M₁ : KripkeFamily D.core (X.sum hℓ A₁ B₁) ℓ'}
    {l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a))}
    {r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))}
    {l₁ : KripkeSection D.core A₁ (fun h a => M₁.fam h ((X.inl hℓ A₁ B₁).f h a))}
    {r₁ : KripkeSection D.core B₁ (fun h b => M₁.fam h ((X.inr hℓ A₁ B₁).f h b))}
    (cA : CodeAlong D.core h A A₁) (cB : CodeAlong D.core h B B₁) (cM : FamilyAlong D.core h M M₁)
    (cl : SectionAlong D.core h l l₁) (cr : SectionAlong D.core h r r₁) :
    FunctionAlong C h (X.recC hℓ M l r) (X.recC hℓ M₁ l₁ r₁) :=
  N.sumRec_along h hℓ (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1) (l := X.secL hℓ M l) (r := X.secR hℓ M r)
    (l₁ := X.secL hℓ M₁ l₁) (r₁ := X.secR hℓ M₁ r₁) cA cB (X.motive_along h hℓ cA cB cM)
    (fun {_} h' y y₁ c => cl h' y y₁ c) (fun {_} h' y y₁ c => cr h' y y₁ c)

/-- The case analyses of data that restrict to each other restrict to each other. -/
theorem sumRec_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (D.core.S p).U ℓ}
    {A₁ B₁ : (D.core.S q).U ℓ} {M : KripkeFamily D.core (X.sum hℓ A B) ℓ'}
    {M₁ : KripkeFamily D.core (X.sum hℓ A₁ B₁) ℓ'}
    {l : KripkeSection D.core A (fun h a => M.fam h ((X.inl hℓ A B).f h a))}
    {r : KripkeSection D.core B (fun h b => M.fam h ((X.inr hℓ A B).f h b))}
    {l₁ : KripkeSection D.core A₁ (fun h a => M₁.fam h ((X.inl hℓ A₁ B₁).f h a))}
    {r₁ : KripkeSection D.core B₁ (fun h b => M₁.fam h ((X.inr hℓ A₁ B₁).f h b))}
    (cA : CodeAlong D.core h A A₁) (cB : CodeAlong D.core h B B₁) (cM : FamilyAlong D.core h M M₁)
    (cl : SectionAlong D.core h l l₁) (cr : SectionAlong D.core h r r₁) :
    FunctionAlong D.core h (X.sumRec hℓ M l r) (X.sumRec hℓ M₁ l₁ r₁) :=
  fun {_} h' y y₁ c => Related.trans (X.recVal_related hℓ M l r (K.trans h' h) y)
    (Related.trans (X.recC_along h hℓ cA cB cM cl cr h' _ _ ((X.iso_along h hℓ cA cB).to h' y y₁ c))
      (Related.symm (X.recVal_related hℓ M₁ l₁ r₁ h' y₁)))

/-! ## The sums -/

/-- **The sums of the named codes**: the former `sum`, with the injections and the case analysis of the core
carried along the isomorphism. -/
def full : FullSum D.core where
  sum := fun {_ _} hℓ A B => X.sum hℓ A B
  inl := fun {_ _} hℓ A B => X.inl hℓ A B
  inr := fun {_ _} hℓ A B => X.inr hℓ A B
  sum_along := fun {_ _} h {_} hℓ {_ _ _ _} cA cB => X.sum_along h hℓ cA cB
  inl_along := fun {_ _} h {_} hℓ {_ _ _ _} cA cB => X.inl_along h hℓ cA cB
  inr_along := fun {_ _} h {_} hℓ {_ _ _ _} cA cB => X.inr_along h hℓ cA cB
  sumRec := fun {_ _ _} hℓ {_ _} M l r => X.sumRec hℓ M l r
  sumRec_inl := fun {_ _ _} hℓ {_ _} M l r {_} h a => Related.eqv (X.sumRec_inl hℓ M l r h a)
  sumRec_inr := fun {_ _ _} hℓ {_ _} M l r {_} h b => Related.eqv (X.sumRec_inr hℓ M l r h b)
  sumRec_along := fun {_ _} h {_ _} hℓ {_ _ _ _ _ _ _ _ _ _} cA cB cM cl cr =>
    X.sumRec_along h hℓ cA cB cM cl cr

/-- The sum former of the sums of the named codes is the given one. -/
theorem full_sum {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (D.core.S p).U ℓ) :
    X.full.sum hℓ A B = X.sum hℓ A B :=
  rfl

end SumCmp

end SheafModel
