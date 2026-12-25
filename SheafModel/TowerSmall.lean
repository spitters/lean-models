/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv
import SheafModel.PresheafFull
import SheafModel.PresheafInv

/-!
# The small formers of the step from `n` universes to `n + 1`

For the core `Tower.core T.C n` of the step over the formers `T` of a full model with `n` universes whose propositions
are the sieves:

* `tower_prop_ext`: extensionality of propositions;
* `towerEq`: equality, a proposition, formed in the presheaf model;
* `towerPropSieve`: the propositions of the step are the sieves;
* `towerAcc`, `towerAccInv`: accessibility, a proposition, formed in the presheaf model, and accessibility at the
  stages from an element of it;
* `towerUnit`: the unit types, those of `T` at the levels `1` to `n` and those of the presheaf model above;
* `towerSum`: the sums with their injections, those of `T` at the levels `1` to `n` and those of the presheaf model
  above.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf

/-! ## Accessibility at the stages for named codes -/

section Deco

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K} (D : Deco C)

/-- Accessibility at the stages for a relation on a named code is that of the relation on the code. -/
theorem Deco.kacc_of_fst {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A) {q : K.P}
    {h : K.le q p} {x : (C.S q).El (C.resU h A.1)} (a : KAcc C (D.relFst R) h x) :
    KAcc D.core R (A := A) h x := by
  induction a with
  | intro h x _ ih => exact KAcc.intro (C := D.core) (A := A) h x fun h' y r => ih h' y r

end Deco

namespace Tower

open PresheafModel

variable {K₁ : BasePreorder.{u + 1}}

/-! ## Extensionality of propositions, equality, sieves, accessibility: formed in the presheaf model -/

/-- **Extensionality of propositions** of the step. -/
theorem tower_prop_ext (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) {p : (BasePreorder.lift K₁).P}
    {A B : ((core TC n).S p).U 0}
    (f : ∀ {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p),
      ((core TC n).S q).El ((core TC n).resU h A) → ((core TC n).S q).El ((core TC n).resU h B))
    (g : ∀ {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p),
      ((core TC n).S q).El ((core TC n).resU h B) → ((core TC n).S q).El ((core TC n).resU h A)) :
    ((core TC n).S p).CodeEq A B :=
  presheaf_prop_ext (BasePreorder.lift K₁) (A := A.1) (B := B.1) f g

/-- **Equality** of the step: the equality of the presheaf model, a proposition. -/
noncomputable def towerEq (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) : FullEq (core TC n) where
  eq := fun {_ _} A x y => ⟨(presheafFull.{u + 1} K₁).eq.eq A.1 x y, PUnit.unit⟩
  eq_intro := fun {_ _ A _ _} r => (presheafFull.{u + 1} K₁).eq.eq_intro (A := A.1) r
  eq_elim := fun {_ _ A _ _} t => (presheafFull.{u + 1} K₁).eq.eq_elim (A := A.1) t
  eq_along := fun {_ _} h {_ A A₁ _ _ _ _} rx ry =>
    (presheafFull.{u + 1} K₁).eq.eq_along h (A := A.1) (A₁ := A₁.1) rx ry

/-- **The propositions of the step are the sieves.** -/
noncomputable def towerPropSieve (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) : PropSieve (core TC n) where
  out := fun {_} A ne => (presheafPropSieveK (BasePreorder.lift K₁)).out A.1 ne
  ofSieve := fun {_} S => ⟨S, PUnit.unit⟩
  prf := fun {_} S hS => (presheafPropSieveK (BasePreorder.lift K₁)).prf S hS
  holds := fun {_} S x => (presheafPropSieveK (BasePreorder.lift K₁)).holds S x
  res := fun {_ _} h S => (presheafPropSieveK (BasePreorder.lift K₁)).res h S

/-- **Accessibility** of the step: the proposition of accessibility of the presheaf model. -/
noncomputable def towerAcc (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) : AccFormer (core TC n) where
  acc := fun {_ _} A R =>
    { fam := fun h x =>
        ⟨((presheafFull.{u + 1} K₁).acc.acc A.1 ((deco TC n).relFst R)).fam h x, PUnit.unit⟩
      resp := fun {_} h {_ _} r => ((presheafFull.{u + 1} K₁).acc.acc A.1 ((deco TC n).relFst R)).resp h r
      nat := fun h h' x => ((presheafFull.{u + 1} K₁).acc.acc A.1 ((deco TC n).relFst R)).nat h h' x }
  intro := fun {_ _ A} R {_} h x H =>
    (presheafFull.{u + 1} K₁).acc.intro (A := A.1) ((deco TC n).relFst R) h x H
  inv := fun {_ _ A} R {_} h x e {_} h' y r =>
    (presheafFull.{u + 1} K₁).acc.inv (A := A.1) ((deco TC n).relFst R) h x e h' y r
  acc_along := fun {_ _} h {_ A A₁ R R₁} cA cR =>
    (presheafFull.{u + 1} K₁).acc.acc_along h (A := A.1) (A₁ := A₁.1) (R := (deco TC n).relFst R)
      (R₁ := (deco TC n).relFst R₁) cA cR

/-- **An element of the proposition of accessibility of the step gives accessibility at the stages.** -/
theorem towerAccInv (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) {p : (BasePreorder.lift K₁).P} {ℓ : Nat}
    {A : ((core TC n).S p).U ℓ} (R : KripkeRelation (core TC n) A) {q : (BasePreorder.lift K₁).P}
    (h : (BasePreorder.lift K₁).le q p) (x : ((core TC n).S q).El ((core TC n).resU h A))
    (e : ((core TC n).S q).El (((towerAcc TC n).acc A R).fam h x)) : KAcc (core TC n) R h x :=
  (deco TC n).kacc_of_fst R (accOfEl (K := BasePreorder.lift K₁) (A := A.1) ((deco TC n).relFst R) h x e)

/-! ## Transport of elements between the model below and the step -/

section Low

variable {n : Nat} {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-- Related elements of `T` have related elements of the step. -/
theorem ofElT_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {X Y : (T.C.S p.down).U ℓ} (h : ℓ ≤ n)
    {a : (T.C.S p.down).El X} {b : (T.C.S p.down).El Y} (r : Related (T.C.S p.down) a b) :
    Related ((core T.C n).S p) (ofElT P h a) (ofElT P h b) :=
  (elT_related_iff P h _ _).mpr
    (Related.trans (elT_ofElT P h a) (Related.trans r (Related.symm (elT_ofElT P h b))))

/-- The restriction of the element of the step of an element of `T` is the element of the step of the restriction. -/
theorem ofElT_res {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {X : (T.C.S p.down).U ℓ} (h : ℓ ≤ n) (a : (T.C.S p.down).El X) :
    Related ((core T.C n).S q) ((core T.C n).resEl hq (ofElT P h a)) (ofElT P h (T.C.resEl hq a)) :=
  (elT_related_iff P h _ _).mpr
    (Related.trans (elT_res P hq h (ofElT P h a))
      (Related.trans (T.C.resEl_related hq (elT_ofElT P h a)) (Related.symm (elT_ofElT P h (T.C.resEl hq a)))))

/-- The element of `T` of a restriction of an element of a restricted code. -/
theorem elRes_resR {p q s : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    (h : (BasePreorder.lift K₁).le q p) (h' : (BasePreorder.lift K₁).le s q)
    (y : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    Related (T.C.S s.down) (elRes P A hA ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' y))
      (resR T.C h h' (elRes P A hA h y)) :=
  Related.trans (elRes_related P A hA ((BasePreorder.lift K₁).trans h' h) (resR (core T.C n) h h' y))
    (Related.trans
      ((elT_related_iff P hA (resR (core T.C n) h h' y) ((core T.C n).resEl h' y)).mp
        (Related.symm (Related.cast _ _)))
      (Related.trans (elT_res P h' hA y)
        (Related.trans (T.C.resEl_related h' (Related.symm (elRes_related P A hA h y))) (Related.cast _ _))))

/-- A code of the step that is a restriction has a code of `T` that is a restriction. -/
theorem codeT_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n) (c : CodeAlong (core T.C n) hq A A₁) :
    CodeAlong T.C hq (codeT P A hA) (codeT P A₁ hA) :=
  ((T.C.S q.down).codeEq_equiv ℓ).trans (((T.C.S q.down).codeEq_equiv ℓ).symm (codeT_res P hq A hA))
    ((codeT_eq_iff P _ _ hA).mp c)

/-- **The function of the step into a constant family of a function of `T` into a constant family.** -/
noncomputable def constFunC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hX : ℓ' ≤ n) {X : (T.C.S p.down).U ℓ'}
    (g : KripkeFunction T.C (codeT P A hA) (constFamily T.C (codeT P A hA) X)) :
    KripkeFunction (core T.C n) A (constFamily (core T.C n) A (ofCodeT X hX)) where
  f := fun {q} h y => ((core T.C n).S q).cast ((((core T.C n).S q).codeEq_equiv ℓ').symm (ofCodeT_res P h X hX))
    (ofElT P hX (g.f h (elRes P A hA h y)))
  resp := fun {q} h {y y'} r => Related.hEqv
    (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans
        (ofElT_related P hX ⟨_, g.resp h (Related.eqv ((elRes_related_iff P hA h h y y').mp
          (Related.of_eqv (S := (core T.C n).S q) r)))⟩)
        (Related.cast _ _))) _
  nat := fun {_ _} h h' y => Related.hEqv
    (Related.trans ((core T.C n).resEl_related h' (Related.symm (Related.cast _ _)))
      (Related.trans (ofElT_res P h' hX (g.f h (elRes P A hA h y)))
        (Related.trans (ofElT_related P hX ⟨_, g.nat h h' (elRes P A hA h y)⟩)
          (Related.trans
            (ofElT_related P hX ⟨_, g.resp (K₁.trans h' h) (Related.eqv (Related.symm (elRes_resR P A hA h h' y)))⟩)
            (Related.cast _ _))))) _

/-- Functions of `T` that restrict to each other have functions of the step that restrict to each other. -/
theorem constFunC_along {p q : (BasePreorder.lift K₁).P} (hq : (BasePreorder.lift K₁).le q p) {ℓ ℓ' : Nat}
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ} (hA : ℓ ≤ n) (hX : ℓ' ≤ n)
    {X : (T.C.S p.down).U ℓ'} {X₁ : (T.C.S q.down).U ℓ'}
    {g : KripkeFunction T.C (codeT P A hA) (constFamily T.C (codeT P A hA) X)}
    {g₁ : KripkeFunction T.C (codeT P A₁ hA) (constFamily T.C (codeT P A₁ hA) X₁)}
    (c : FunctionAlong T.C hq g g₁) : FunctionAlong (core T.C n) hq (constFunC P hA hX g) (constFunC P hA hX g₁) :=
  fun {s} h' y y₁ r => Related.trans
    (Related.symm (Related.cast ((((core T.C n).S s).codeEq_equiv ℓ').symm
      (ofCodeT_res P ((BasePreorder.lift K₁).trans h' hq) X hX)) _))
    (Related.trans
      (ofElT_related P hX (c h' _ _ ((elRes_related_iff P hA ((BasePreorder.lift K₁).trans h' hq) h' y y₁).mp r)))
      (Related.cast ((((core T.C n).S s).codeEq_equiv ℓ').symm (ofCodeT_res P h' X₁ hX)) _))

end Low

/-! ## The unit types -/

/-- The unit type of one level. -/
structure UnitAt {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) (ℓ : Nat) : Type (max v w) where
  unit : (p : K.P) → 1 ≤ ℓ → (C.S p).U ℓ
  star : (p : K.P) → (hℓ : 1 ≤ ℓ) → (C.S p).El (unit p hℓ)
  unit_eqv : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (x y : (C.S p).El (unit p hℓ)), (C.S p).Eqv _ x y
  unit_along : ∀ {p q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ), CodeAlong C h (unit p hℓ) (unit q hℓ)

/-- The unit type of a level, by the kind of the level. -/
noncomputable def unitAt {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) {ℓ : Nat} :
    Lvl n ℓ → UnitAt (core T.C n) ℓ
  | .direct h =>
    { unit := fun p hℓ => hiCode ((presheafFull.{u + 1} K₁).unit.unit p hℓ) h
      star := fun p hℓ => (presheafFull.{u + 1} K₁).unit.star p hℓ
      unit_eqv := fun {_} hℓ x y => (presheafFull.{u + 1} K₁).unit.unit_eqv hℓ x y
      unit_along := fun {_ _} hq hℓ => (presheafFull.{u + 1} K₁).unit.unit_along hq hℓ }
  | .low _ h₂ =>
    { unit := fun p hℓ => ofCodeT (T.unit.unit p.down hℓ) h₂
      star := fun p hℓ => ofElT P h₂ (T.unit.star p.down hℓ)
      unit_eqv := fun {_} hℓ x y => Related.eqv ((elT_related_iff P h₂ x y).mpr
        (Related.trans (Related.symm (toElT_related P h₂ x))
          (Related.trans (Related.of_eqv (T.unit.unit_eqv hℓ (toElT P h₂ x) (toElT P h₂ y)))
            (toElT_related P h₂ y))))
      unit_along := fun {p q} hq hℓ => (((core T.C n).S q).codeEq_equiv _).trans
        (ofCodeT_res P hq (T.unit.unit p.down hℓ) h₂) (ofCodeT_congr P h₂ (T.unit.unit_along hq hℓ)) }

/-- **The unit types** of the step. -/
noncomputable def towerUnit {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) :
    FullUnit (core T.C n) where
  unit := fun p {ℓ} hℓ => (unitAt T P (lvl n ℓ)).unit p hℓ
  star := fun p {ℓ} hℓ => (unitAt T P (lvl n ℓ)).star p hℓ
  unit_eqv := fun {_ ℓ} hℓ x y => (unitAt T P (lvl n ℓ)).unit_eqv hℓ x y
  unit_along := fun {_ _} h {ℓ} hℓ => (unitAt T P (lvl n ℓ)).unit_along h hℓ

/-! ## The sums -/

/-- The sums of one level, with the injections. -/
structure SumAt {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) (ℓ : Nat) : Type (max v w) where
  sum : ∀ {p : K.P}, 1 ≤ ℓ → (C.S p).U ℓ → (C.S p).U ℓ → (C.S p).U ℓ
  inl : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), KripkeFunction C A (constFamily C A (sum hℓ A B))
  inr : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), KripkeFunction C B (constFamily C B (sum hℓ A B))
  sum_along : ∀ {p q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → CodeAlong C h (sum hℓ A B) (sum hℓ A₁ B₁)
  inl_along : ∀ {p q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → FunctionAlong C h (inl hℓ A B) (inl hℓ A₁ B₁)
  inr_along : ∀ {p q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → FunctionAlong C h (inr hℓ A B) (inr hℓ A₁ B₁)

/-- The sums of a level, by the kind of the level. -/
noncomputable def sumAt {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) {ℓ : Nat} :
    Lvl n ℓ → SumAt (core T.C n) ℓ
  | .direct h =>
    { sum := fun {_} hℓ A B => hiCode ((presheafFull.{u + 1} K₁).sum.sum hℓ A.1 B.1) h
      inl := fun {_} hℓ A B =>
        { f := fun hq y => ((presheafFull.{u + 1} K₁).sum.inl hℓ A.1 B.1).f hq y
          resp := fun {_} hq {_ _} r => ((presheafFull.{u + 1} K₁).sum.inl hℓ A.1 B.1).resp hq r
          nat := fun hq h' y => ((presheafFull.{u + 1} K₁).sum.inl hℓ A.1 B.1).nat hq h' y }
      inr := fun {_} hℓ A B =>
        { f := fun hq y => ((presheafFull.{u + 1} K₁).sum.inr hℓ A.1 B.1).f hq y
          resp := fun {_} hq {_ _} r => ((presheafFull.{u + 1} K₁).sum.inr hℓ A.1 B.1).resp hq r
          nat := fun hq h' y => ((presheafFull.{u + 1} K₁).sum.inr hℓ A.1 B.1).nat hq h' y }
      sum_along := fun {_ _} hq hℓ {A B A₁ B₁} cA cB =>
        (presheafFull.{u + 1} K₁).sum.sum_along hq hℓ (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1) cA cB
      inl_along := fun {_ _} hq hℓ {A B A₁ B₁} cA cB =>
        (presheafFull.{u + 1} K₁).sum.inl_along hq hℓ (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1) cA cB
      inr_along := fun {_ _} hq hℓ {A B A₁ B₁} cA cB =>
        (presheafFull.{u + 1} K₁).sum.inr_along hq hℓ (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1) cA cB }
  | .low _ h₂ =>
    { sum := fun {_} hℓ A B => ofCodeT (T.sum.sum hℓ (codeT P A h₂) (codeT P B h₂)) h₂
      inl := fun {_} hℓ A B => constFunC P h₂ h₂ (T.sum.inl hℓ (codeT P A h₂) (codeT P B h₂))
      inr := fun {_} hℓ A B => constFunC P h₂ h₂ (T.sum.inr hℓ (codeT P A h₂) (codeT P B h₂))
      sum_along := fun {_ q} hq hℓ {_ _ _ _} cA cB => (((core T.C n).S q).codeEq_equiv _).trans
        (ofCodeT_res P hq _ h₂)
        (ofCodeT_congr P h₂ (T.sum.sum_along hq hℓ (codeT_along P hq h₂ cA) (codeT_along P hq h₂ cB)))
      inl_along := fun {_ _} hq hℓ {_ _ _ _} cA cB => constFunC_along P hq h₂ h₂
        (T.sum.inl_along hq hℓ (codeT_along P hq h₂ cA) (codeT_along P hq h₂ cB))
      inr_along := fun {_ _} hq hℓ {_ _ _ _} cA cB => constFunC_along P hq h₂ h₂
        (T.sum.inr_along hq hℓ (codeT_along P hq h₂ cA) (codeT_along P hq h₂ cB)) }

/-- **The sums** of the step, with their injections. -/
noncomputable def towerSum {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) :
    SumFormer (core T.C n) where
  sum := fun {_ ℓ} hℓ A B => (sumAt T P (lvl n ℓ)).sum hℓ A B
  inl := fun {_ ℓ} hℓ A B => (sumAt T P (lvl n ℓ)).inl hℓ A B
  inr := fun {_ ℓ} hℓ A B => (sumAt T P (lvl n ℓ)).inr hℓ A B
  sum_along := fun {_ _} h {ℓ} hℓ {_ _ _ _} cA cB => (sumAt T P (lvl n ℓ)).sum_along h hℓ cA cB
  inl_along := fun {_ _} h {ℓ} hℓ {_ _ _ _} cA cB => (sumAt T P (lvl n ℓ)).inl_along h hℓ cA cB
  inr_along := fun {_ _} h {ℓ} hℓ {_ _ _ _} cA cB => (sumAt T P (lvl n ℓ)).inr_along h hℓ cA cB

end Tower

end SheafModel
