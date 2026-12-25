/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv
import SheafModel.TowerNat
import SheafModel.PresheafFull
import SheafModel.PresheafInv
import SheafModel.FullOfInvQuot

/-!
# Quotients of the step from `n` universes to `n + 1`

`towerQuot T P : QuotFormer (Tower.core T.C n)` and, from an inversion `I` of the quotients of the model below,
`towerQuotInv T P I : QuotInv (Tower.core T.C n) (towerQuot T P)`. A quotient has the level `ℓ` of its code; by the
kind `Tower.lvl n ℓ` of that level:

* at the level `0` and the levels above `n` (`QuotStep.quotD`, `clsD`, `repD`) the quotient is that of the presheaf
  model on the first components, and the representative is that of the presheaf model; the closure of a relation of
  the step is the closure of the relation of the first components (`QuotStep.closureD`);
* at the levels `1` to `n` (`QuotStep.quotL`, `clsL`, `repL`) the quotient is that of the model below, of `codeT` of the
  code by `relT` of the relation; the closure of the relation of the model below gives the closure of the relation
  of the step (`QuotStep.closureL`).
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf

namespace Tower

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

namespace QuotStep

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-! ## The direct path: the quotient of the presheaf model -/

section Direct

/-- The quotient at a level formed directly: that of the presheaf model. -/
noncomputable def quotD {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ)
    (A : ((core T.C n).S p).U ℓ) (R : KripkeRelation (core T.C n) A) : ((core T.C n).S p).U ℓ :=
  hiCode ((presheafFull.{u + 1} K₁).quot.quot A.1 (Deco.relFst _ R)) hd

noncomputable def clsD {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ)
    (A : ((core T.C n).S p).U ℓ) (R : KripkeRelation (core T.C n) A) :
    KripkeFunction (core T.C n) A (constFamily (core T.C n) A (quotD hd A R)) where
  f := fun hq y => ((presheafFull.{u + 1} K₁).quot.cls A.1 (Deco.relFst _ R)).f hq y
  resp := fun {_} hq {_ _} r => ((presheafFull.{u + 1} K₁).quot.cls A.1 (Deco.relFst _ R)).resp hq r
  nat := fun hq h' y => ((presheafFull.{u + 1} K₁).quot.cls A.1 (Deco.relFst _ R)).nat hq h' y

theorem quotD_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    (hd : ℓ = 0 ∨ n < ℓ) {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ}
    {R : KripkeRelation (core T.C n) A} {R₁ : KripkeRelation (core T.C n) A₁}
    (cA : CodeAlong (core T.C n) h A A₁) (cR : RelationAlong (core T.C n) h R R₁) :
    CodeAlong (core T.C n) h (quotD hd A R) (quotD hd A₁ R₁) :=
  (presheafFull.{u + 1} K₁).quot.quot_along h (A := A.1) (A₁ := A₁.1) (R := Deco.relFst _ R)
    (R₁ := Deco.relFst _ R₁) cA (fun h' x y x₁ y₁ rx ry => cR h' x y x₁ y₁ rx ry)

theorem clsD_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    (hd : ℓ = 0 ∨ n < ℓ) {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ}
    {R : KripkeRelation (core T.C n) A} {R₁ : KripkeRelation (core T.C n) A₁}
    (cA : CodeAlong (core T.C n) h A A₁) (cR : RelationAlong (core T.C n) h R R₁) :
    FunctionAlong (core T.C n) h (clsD hd A R) (clsD hd A₁ R₁) :=
  fun h' y y₁ ry => (presheafFull.{u + 1} K₁).quot.cls_along h (A := A.1) (A₁ := A₁.1) (R := Deco.relFst _ R)
    (R₁ := Deco.relFst _ R₁) cA (fun h' x y x₁ y₁ rx ry => cR h' x y x₁ y₁ rx ry) h' y y₁ ry

theorem soundD {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ) {A : ((core T.C n).S p).U ℓ}
    (R : KripkeRelation (core T.C n) A) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (a b : ((core T.C n).S q).El ((core T.C n).resU h A)) (e : ((core T.C n).S q).El (R.rel h a b)) :
    ((core T.C n).S q).Eqv _ ((clsD hd A R).f h a) ((clsD hd A R).f h b) :=
  (presheafFull.{u + 1} K₁).quot.sound (A := A.1) (Deco.relFst _ R) h a b e

/-- The closure of the relation of the first components is the closure of the relation of the step. -/
theorem closureD {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A : ((core T.C n).S p).U ℓ}
    (R : KripkeRelation (core T.C n) A) {a b : ((core T.C n).S p).El A}
    (c : QClosure (presheafCore (BasePreorder.lift K₁)) (A := A.1) (Deco.relFst (deco T.C n) R) a b) :
    QClosure (core T.C n) R a b :=
  QClosure.rec (C := presheafCore (BasePreorder.lift K₁)) (A := A.1) (R := Deco.relFst (deco T.C n) R)
    (motive := fun a b _ => QClosure (core T.C n) R a b)
    (eqv := fun e => QClosure.eqv e)
    (rel := fun e => QClosure.rel e)
    (symm := fun _ ih => QClosure.symm ih)
    (trans := fun _ _ ih₁ ih₂ => QClosure.trans ih₁ ih₂) c

/-- The representative at a level formed directly: that of the presheaf model. -/
noncomputable def repD {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ)
    (A : ((core T.C n).S p).U ℓ) (R : KripkeRelation (core T.C n) A)
    (x : ((core T.C n).S p).El (quotD hd A R)) : ((core T.C n).S p).El A :=
  (presheafQuotInv.{u + 1} K₁).rep A.1 (Deco.relFst _ R) x

theorem specD {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ)
    (A : ((core T.C n).S p).U ℓ) (R : KripkeRelation (core T.C n) A)
    (x : ((core T.C n).S p).El (quotD hd A R)) :
    Related ((core T.C n).S p) x
      ((clsD hd A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) (repD hd A R x))) :=
  (presheafQuotInv.{u + 1} K₁).spec A.1 (Deco.relFst _ R) x

theorem effD {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ)
    (A : ((core T.C n).S p).U ℓ) (R : KripkeRelation (core T.C n) A) (a b : ((core T.C n).S p).El A)
    (r : Related ((core T.C n).S p) ((clsD hd A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a))
      ((clsD hd A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) b))) :
    QClosure (core T.C n) R a b :=
  closureD R ((presheafQuotInv.{u + 1} K₁).eff A.1 (Deco.relFst _ R) a b r)

end Direct

/-! ## The low path: the quotient of the model below -/

section Low

/-- An element of the step is related to the element of the step of every element of `T` related to its element
of `T`. -/
theorem related_elRes' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (hA : ℓ ≤ n)
    {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (x : ((core T.C n).S q).El ((core T.C n).resU h A)) (y : (T.C.S q.down).El (T.C.resU h (codeT P A hA)))
    (r : Related (T.C.S q.down) (elT P ((core T.C n).resU h A) hA x) y) :
    Related ((core T.C n).S q) x (elRes' P A hA h y) :=
  (elT_related_iff P hA _ _).mpr (Related.trans r (Related.symm (elT_elRes' P A hA h y)))

/-- The quotient at a level from `1` to `n`: that of the model below. -/
noncomputable def quotL {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) (A : ((core T.C n).S p).U ℓ)
    (R : KripkeRelation (core T.C n) A) : ((core T.C n).S p).U ℓ :=
  ofCodeT (T.quot.quot (codeT P A h₂) (relT P h₂ R)) h₂

noncomputable def clsL {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) (A : ((core T.C n).S p).U ℓ)
    (R : KripkeRelation (core T.C n) A) :
    KripkeFunction (core T.C n) A (constFamily (core T.C n) A (quotL P h₂ A R)) :=
  NatStep.constFunC P h₂ h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂)) (T.quot.cls (codeT P A h₂) (relT P h₂ R))

theorem quotL_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat} (h₂ : ℓ ≤ n)
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ}
    {R : KripkeRelation (core T.C n) A} {R₁ : KripkeRelation (core T.C n) A₁}
    (cA : CodeAlong (core T.C n) h A A₁) (cR : RelationAlong (core T.C n) h R R₁) :
    CodeAlong (core T.C n) h (quotL P h₂ A R) (quotL P h₂ A₁ R₁) :=
  (((core T.C n).S q).codeEq_equiv ℓ).trans (ofCodeT_res P h _ h₂)
    (ofCodeT_congr P h₂ (T.quot.quot_along h ((codeAlong_iff P h A A₁ h₂).mp cA) (relT_along P h h₂ cR)))

theorem clsL_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat} (h₂ : ℓ ≤ n)
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ}
    {R : KripkeRelation (core T.C n) A} {R₁ : KripkeRelation (core T.C n) A₁}
    (cA : CodeAlong (core T.C n) h A A₁) (cR : RelationAlong (core T.C n) h R R₁) :
    FunctionAlong (core T.C n) h (clsL P h₂ A R) (clsL P h₂ A₁ R₁) :=
  NatStep.constFunC_along P h h₂ h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂))
    ((T.C.S q.down).codeEq_refl (codeT P A₁ h₂))
    (T.quot.cls_along h ((codeAlong_iff P h A A₁ h₂).mp cA) (relT_along P h h₂ cR))

/-- An element of the relation of the step at two elements gives an element of the relation of `T` at every two
elements of `T` related to their elements of `T`. -/
noncomputable def relEl {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) {A : ((core T.C n).S p).U ℓ}
    (R : KripkeRelation (core T.C n) A) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (a b : ((core T.C n).S q).El ((core T.C n).resU h A))
    (ya yb : (T.C.S q.down).El (T.C.resU h (codeT P A h₂)))
    (ra : Related (T.C.S q.down) (elT P ((core T.C n).resU h A) h₂ a) ya)
    (rb : Related (T.C.S q.down) (elT P ((core T.C n).resU h A) h₂ b) yb)
    (e : ((core T.C n).S q).El (R.rel h a b)) : (T.C.S q.down).El ((relT P h₂ R).rel h ya yb) :=
  (T.C.S q.down).cast
    ((codeT_eq_iff P _ _ (Nat.zero_le n)).mp
      (R.rel_related h (related_elRes' P A h₂ h a ya ra) (related_elRes' P A h₂ h b yb rb)))
    (elT P (R.rel h a b) (Nat.zero_le n) e)

theorem soundL {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) {A : ((core T.C n).S p).U ℓ}
    (R : KripkeRelation (core T.C n) A) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (a b : ((core T.C n).S q).El ((core T.C n).resU h A)) (e : ((core T.C n).S q).El (R.rel h a b)) :
    ((core T.C n).S q).Eqv _ ((clsL P h₂ A R).f h a) ((clsL P h₂ A R).f h b) :=
  Related.eqv ((elT_related_iff P h₂ _ _).mpr
    (Related.trans
      (NatStep.elT_constFunC P h₂ h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂))
        (T.quot.cls (codeT P A h₂) (relT P h₂ R)) h a
        (NatStep.argT P h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂)) h a)
        (Related.symm (NatStep.argT_related P h₂ _ h a)))
      (Related.trans
        (Related.of_eqv (T.quot.sound (relT P h₂ R) h
          (NatStep.argT P h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂)) h a)
          (NatStep.argT P h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂)) h b)
          (relEl P h₂ R h a b _ _ (Related.symm (NatStep.argT_related P h₂ _ h a))
            (Related.symm (NatStep.argT_related P h₂ _ h b)) e)))
        (Related.symm (NatStep.elT_constFunC P h₂ h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂))
          (T.quot.cls (codeT P A h₂) (relT P h₂ R)) h b
          (NatStep.argT P h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂)) h b)
          (Related.symm (NatStep.argT_related P h₂ _ h b)))))))

/-- The closure of the relation of `T` gives the closure of the relation of the step. -/
theorem closureL {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) {A : ((core T.C n).S p).U ℓ}
    (R : KripkeRelation (core T.C n) A) {y y' : (T.C.S p.down).El (codeT P A h₂)}
    (c : QClosure T.C (relT P h₂ R) y y') : QClosure (core T.C n) R (elT' P A h₂ y) (elT' P A h₂ y') := by
  induction c with
  | @eqv y y' e =>
    exact QClosure.eqv (Related.eqv ((elT_related_iff P h₂ _ _).mpr
      (Related.trans (Related.of_eqv (elT_elT' P A h₂ y))
        (Related.trans (Related.of_eqv e) (Related.symm (Related.of_eqv (elT_elT' P A h₂ y')))))))
  | @rel y y' e =>
    exact QClosure.rel (((core T.C n).S p).cast
      (R.rel_related ((BasePreorder.lift K₁).refl p)
        (Related.symm (related_elRes' P A h₂ ((BasePreorder.lift K₁).refl p) (atR (core T.C n) (elT' P A h₂ y))
          (atR T.C y) (NatStep.elT_atR P h₂ (elT' P A h₂ y) y (Related.of_eqv (elT_elT' P A h₂ y)))))
        (Related.symm (related_elRes' P A h₂ ((BasePreorder.lift K₁).refl p) (atR (core T.C n) (elT' P A h₂ y'))
          (atR T.C y') (NatStep.elT_atR P h₂ (elT' P A h₂ y') y' (Related.of_eqv (elT_elT' P A h₂ y'))))))
      (elT' P _ (Nat.zero_le n) e))
  | symm _ ih => exact QClosure.symm ih
  | trans _ _ ih₁ ih₂ => exact QClosure.trans ih₁ ih₂

variable (I : QuotInv T.C T.quot)

/-- The representative at a level from `1` to `n`: that of the model below. -/
noncomputable def repL {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) (A : ((core T.C n).S p).U ℓ)
    (R : KripkeRelation (core T.C n) A) (x : ((core T.C n).S p).El (quotL P h₂ A R)) : ((core T.C n).S p).El A :=
  elT' P A h₂ (I.rep (codeT P A h₂) (relT P h₂ R) (toElT P h₂ x))

theorem specL {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) (A : ((core T.C n).S p).U ℓ)
    (R : KripkeRelation (core T.C n) A) (x : ((core T.C n).S p).El (quotL P h₂ A R)) :
    Related ((core T.C n).S p) x
      ((clsL P h₂ A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) (repL P I h₂ A R x))) :=
  (elT_related_iff P h₂ _ _).mpr
    (Related.trans (Related.symm (toElT_related P h₂ x))
      (Related.trans (I.spec (codeT P A h₂) (relT P h₂ R) (toElT P h₂ x))
        (Related.symm (NatStep.elT_constFunC P h₂ h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂))
          (T.quot.cls (codeT P A h₂) (relT P h₂ R)) ((BasePreorder.lift K₁).refl p)
          (atR (core T.C n) (repL P I h₂ A R x))
          (atR T.C (I.rep (codeT P A h₂) (relT P h₂ R) (toElT P h₂ x)))
          (NatStep.elT_atR P h₂ (repL P I h₂ A R x) _ (Related.of_eqv (elT_elT' P A h₂ _)))))))

include I in
theorem effL {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (h₂ : ℓ ≤ n) (A : ((core T.C n).S p).U ℓ)
    (R : KripkeRelation (core T.C n) A) (a b : ((core T.C n).S p).El A)
    (r : Related ((core T.C n).S p) ((clsL P h₂ A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a))
      ((clsL P h₂ A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) b))) :
    QClosure (core T.C n) R a b :=
  QClosure.trans (QClosure.eqv (((core T.C n).S p).eqv_symm (elT'_elT P A h₂ a)))
    (QClosure.trans
      (closureL P h₂ R (I.eff (codeT P A h₂) (relT P h₂ R) (elT P A h₂ a) (elT P A h₂ b)
        (Related.trans
          (Related.symm (NatStep.elT_constFunC P h₂ h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂))
            (T.quot.cls (codeT P A h₂) (relT P h₂ R)) ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a)
            (atR T.C (elT P A h₂ a)) (NatStep.elT_atR P h₂ a _ (Related.refl _))))
          (Related.trans ((elT_related_iff P h₂ _ _).mp r)
            (NatStep.elT_constFunC P h₂ h₂ ((T.C.S p.down).codeEq_refl (codeT P A h₂))
              (T.quot.cls (codeT P A h₂) (relT P h₂ R)) ((BasePreorder.lift K₁).refl p) (atR (core T.C n) b)
              (atR T.C (elT P A h₂ b)) (NatStep.elT_atR P h₂ b _ (Related.refl _)))))))
      (QClosure.eqv (elT'_elT P A h₂ b)))

end Low

/-! ## The two paths together -/

section Both

/-- The quotient, by the kind of its level. -/
noncomputable def quotK {p : (BasePreorder.lift K₁).P} {ℓ : Nat} :
    Lvl n ℓ → (A : ((core T.C n).S p).U ℓ) → KripkeRelation (core T.C n) A → ((core T.C n).S p).U ℓ
  | .direct hd, A, R => quotD hd A R
  | .low _ h₂, A, R => quotL P h₂ A R

noncomputable def clsK {p : (BasePreorder.lift K₁).P} {ℓ : Nat} :
    (d : Lvl n ℓ) → (A : ((core T.C n).S p).U ℓ) → (R : KripkeRelation (core T.C n) A) →
      KripkeFunction (core T.C n) A (constFamily (core T.C n) A (quotK P d A R))
  | .direct hd, A, R => clsD hd A R
  | .low _ h₂, A, R => clsL P h₂ A R

theorem quotK_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat} (d : Lvl n ℓ)
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ}
    {R : KripkeRelation (core T.C n) A} {R₁ : KripkeRelation (core T.C n) A₁}
    (cA : CodeAlong (core T.C n) h A A₁) (cR : RelationAlong (core T.C n) h R R₁) :
    CodeAlong (core T.C n) h (quotK P d A R) (quotK P d A₁ R₁) :=
  match d with
  | .direct hd => quotD_along h hd cA cR
  | .low _ h₂ => quotL_along P h h₂ cA cR

theorem clsK_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat} (d : Lvl n ℓ)
    {A : ((core T.C n).S p).U ℓ} {A₁ : ((core T.C n).S q).U ℓ}
    {R : KripkeRelation (core T.C n) A} {R₁ : KripkeRelation (core T.C n) A₁}
    (cA : CodeAlong (core T.C n) h A A₁) (cR : RelationAlong (core T.C n) h R R₁) :
    FunctionAlong (core T.C n) h (clsK P d A R) (clsK P d A₁ R₁) :=
  match d with
  | .direct hd => clsD_along h hd cA cR
  | .low _ h₂ => clsL_along P h h₂ cA cR

theorem soundK {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (d : Lvl n ℓ) {A : ((core T.C n).S p).U ℓ}
    (R : KripkeRelation (core T.C n) A) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (a b : ((core T.C n).S q).El ((core T.C n).resU h A)) (e : ((core T.C n).S q).El (R.rel h a b)) :
    ((core T.C n).S q).Eqv _ ((clsK P d A R).f h a) ((clsK P d A R).f h b) :=
  match d with
  | .direct hd => soundD hd R h a b e
  | .low _ h₂ => soundL P h₂ R h a b e

variable (I : QuotInv T.C T.quot)

/-- The representative, by the kind of the level. -/
noncomputable def repK {p : (BasePreorder.lift K₁).P} {ℓ : Nat} :
    (d : Lvl n ℓ) → (A : ((core T.C n).S p).U ℓ) → (R : KripkeRelation (core T.C n) A) →
      ((core T.C n).S p).El (quotK P d A R) → ((core T.C n).S p).El A
  | .direct hd, A, R => repD hd A R
  | .low _ h₂, A, R => repL P I h₂ A R

theorem specK {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (d : Lvl n ℓ) (A : ((core T.C n).S p).U ℓ)
    (R : KripkeRelation (core T.C n) A) (x : ((core T.C n).S p).El (quotK P d A R)) :
    Related ((core T.C n).S p) x
      ((clsK P d A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) (repK P I d A R x))) :=
  match d with
  | .direct hd => specD hd A R x
  | .low _ h₂ => specL P I h₂ A R x

include I in
theorem effK {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (d : Lvl n ℓ) (A : ((core T.C n).S p).U ℓ)
    (R : KripkeRelation (core T.C n) A) (a b : ((core T.C n).S p).El A)
    (r : Related ((core T.C n).S p) ((clsK P d A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a))
      ((clsK P d A R).f ((BasePreorder.lift K₁).refl p) (atR (core T.C n) b))) :
    QClosure (core T.C n) R a b :=
  match d with
  | .direct hd => effD hd A R a b r
  | .low _ h₂ => effL P I h₂ A R a b r

end Both

end QuotStep

/-- **Quotients of the step**: those of the presheaf model at the level `0` and the levels above `n`, those of the
model below at the levels `1` to `n`. -/
noncomputable def towerQuot (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) :
    QuotFormer (Tower.core T.C n) where
  quot := fun {_ ℓ} A R => QuotStep.quotK P (lvl n ℓ) A R
  cls := fun {_ ℓ} A R => QuotStep.clsK P (lvl n ℓ) A R
  quot_along := fun {_ _} h {ℓ _ _ _ _} cA cR => QuotStep.quotK_along P h (lvl n ℓ) cA cR
  cls_along := fun {_ _} h {ℓ _ _ _ _} cA cR => QuotStep.clsK_along P h (lvl n ℓ) cA cR
  sound := fun {_ ℓ _} R {_} h a b e => QuotStep.soundK P (lvl n ℓ) R h a b e

/-- **A representative of an element of a quotient of the step**: that of the presheaf model at the level `0` and
the levels above `n`, that of the model below at the levels `1` to `n`. -/
noncomputable def towerQuotInv (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C)
    (I : QuotInv T.C T.quot) : QuotInv (Tower.core T.C n) (towerQuot T P) where
  rep := fun {_ ℓ} A R x => QuotStep.repK P I (lvl n ℓ) A R x
  spec := fun {_ ℓ} A R x => QuotStep.specK P I (lvl n ℓ) A R x
  eff := fun {_ ℓ} A R a b r => QuotStep.effK P I (lvl n ℓ) A R a b r

end Tower

end SheafModel
