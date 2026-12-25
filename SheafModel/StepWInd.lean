/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepCod
import SheafModel.StepInd

/-!
# Indexed W-types of the general step, from the comparison

For the data `S : StepBase Goal K n` of a step and a comparison `c : S.WHyp` of the indexed W-types of the model
below `S.T` with those of the model above `S.B`, `stepWCmp S c : WCmp S.B.w S.deco` is the former of the indexed
W-types of the step with its isomorphism to the W-types of the model above. The node and the recursor follow from
`WCmp.full`.

General part, for a Kripke core:

* `FamIso.refl`, `FamIso.refl_along`: the identity isomorphism of a family;
* `FamAgree F G`: two families over two codes have equal values at related indices;
* `FamIso.transport`, `FamIso.transport_along`: an isomorphism of families over a code `J`, as an isomorphism of
  families over an equal code `I` that agree with them.

For the step, by the kind `Tower.lvl n ℓW` of the level of the W-type:

* at the levels above `n` (`StepWInd.directW`) the former is that of the model above at the signature of the first
  components, with the identity as isomorphism;
* at the levels `1` to `n` (`StepWInd.lowW`) the levels of the signature are at most `n`, the former is the family of
  the step (`StepWInd.famC`) of the W-type of the model below at the signature of the model below
  (`StepWInd.sigT`), and the isomorphism is that of the comparison, transported along the equality of the index
  codes (`StepWInd.cod_codeT`) to the two families that agree with those of the comparison
  (`StepWInd.wLow_agree`, `StepWInd.wB_agree`). The second agreement follows from
  `StepWInd.sigB_sigT_along`: the signature of the model above of the signature of the model below restricts along
  the identity to the signature of the first components.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

/-! ## Isomorphisms of families: identity and transport -/

section FamIso

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-- The positions of related shapes at related indices of one stage are equal codes. -/
theorem WSig.B_congr {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig C p ℓI ℓA ℓB) {q : K.P} (h : K.le q p)
    {i i' : (C.S q).El (C.resU h D.I)} {a : (C.S q).El (D.A.fam h i)} {a' : (C.S q).El (D.A.fam h i')}
    (ri : Related (C.S q) i i') (ra : Related (C.S q) a a') : (C.S q).CodeEq (D.B h i a) (D.B h i' a') :=
  ((C.S q).codeEq_equiv ℓB).trans (((C.S q).codeEq_equiv ℓB).symm (C.resU_refl (D.B h i a)))
    (D.B_coh h (K.refl q) i a i' a' (Related.trans (C.resEl_refl_related i) ri)
      (Related.trans (C.resEl_refl_related a) ra))

/-- **The identity isomorphism of a family.** -/
def FamIso.refl {p : K.P} {ℓ ℓ' : Nat} {I : (C.S p).U ℓ} (F : KripkeFamily C I ℓ') : FamIso C F F where
  to := fun {_} _ _ x => x
  inv := fun {_} _ _ y => y
  to_res := fun {_ _} _ _ _ _ _ _ _ rx => rx
  inv_res := fun {_ _} _ _ _ _ _ _ _ ry => ry
  to_rel := fun {_} _ _ _ _ _ _ rx => rx
  inv_rel := fun {_} _ _ _ _ _ _ ry => ry
  inv_to := fun {_} _ _ x => Related.refl x
  to_inv := fun {_} _ _ y => Related.refl y

/-- The identity isomorphisms of two families restrict to each other. -/
theorem FamIso.refl_along {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {I : (C.S p).U ℓ} {I₁ : (C.S q).U ℓ}
    (F : KripkeFamily C I ℓ') (F₁ : KripkeFamily C I₁ ℓ') : FamIso.Along h (FamIso.refl F) (FamIso.refl F₁) :=
  ⟨fun {_} _ _ _ _ _ _ rx => rx, fun {_} _ _ _ _ _ _ ry => ry⟩

/-- **Two families over two codes agree**: equal values at related indices. -/
def FamAgree {p : K.P} {ℓ ℓ' : Nat} {I J : (C.S p).U ℓ} (F : KripkeFamily C I ℓ') (G : KripkeFamily C J ℓ') :
    Prop :=
  ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)) (j : (C.S q).El (C.resU h J)),
    Related (C.S q) i j → (C.S q).CodeEq (F.fam h i) (G.fam h j)

section Transport

variable {p : K.P} {ℓ ℓ' : Nat} {I J : (C.S p).U ℓ}

/-- The index over `J` of an index over an equal code `I`. -/
def trIdx (cI : (C.S p).CodeEq I J) {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)) :
    (C.S q).El (C.resU h J) :=
  (C.S q).cast (C.resU_congr h cI) i

theorem trIdx_related (cI : (C.S p).CodeEq I J) {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)) :
    Related (C.S q) i (trIdx cI h i) :=
  Related.cast _ i

variable {F : KripkeFamily C I ℓ'} {G : KripkeFamily C J ℓ'}

/-- The element of the value of `G` of an element of the value of a family `F` that agrees with `G`. -/
def trEl (cI : (C.S p).CodeEq I J) (a : FamAgree F G) {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I))
    (x : (C.S q).El (F.fam h i)) : (C.S q).El (G.fam h (trIdx cI h i)) :=
  (C.S q).cast (a h i (trIdx cI h i) (trIdx_related cI h i)) x

theorem trEl_related (cI : (C.S p).CodeEq I J) (a : FamAgree F G) {q : K.P} (h : K.le q p)
    (i : (C.S q).El (C.resU h I)) (x : (C.S q).El (F.fam h i)) : Related (C.S q) x (trEl cI a h i x) :=
  Related.cast _ x

/-- The element of the value of `F` of an element of the value of a family `G` that agrees with `F`. -/
def trBack (cI : (C.S p).CodeEq I J) (a : FamAgree F G) {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I))
    (y : (C.S q).El (G.fam h (trIdx cI h i))) : (C.S q).El (F.fam h i) :=
  (C.S q).cast (((C.S q).codeEq_equiv ℓ').symm (a h i (trIdx cI h i) (trIdx_related cI h i))) y

theorem trBack_related (cI : (C.S p).CodeEq I J) (a : FamAgree F G) {q : K.P} (h : K.le q p)
    (i : (C.S q).El (C.resU h I)) (y : (C.S q).El (G.fam h (trIdx cI h i))) :
    Related (C.S q) y (trBack cI a h i y) :=
  Related.cast _ y

variable {F' : KripkeFamily C I ℓ'} {G' : KripkeFamily C J ℓ'}

/-- **An isomorphism of families over `J`, as an isomorphism of two families over an equal code `I`** that agree
with them. -/
def FamIso.transport (cI : (C.S p).CodeEq I J) (a : FamAgree F G) (a' : FamAgree F' G') (f : FamIso C G G') :
    FamIso C F F' where
  to := fun {_} h i x => trBack cI a' h i (f.to h (trIdx cI h i) (trEl cI a h i x))
  inv := fun {_} h i y => trBack cI a h i (f.inv h (trIdx cI h i) (trEl cI a' h i y))
  to_res := fun {_ _} h h' i x i' x' ri rx =>
    Related.trans (C.resEl_related h' (Related.symm (trBack_related cI a' h i _)))
      (Related.trans
        (f.to_res h h' (trIdx cI h i) (trEl cI a h i x) (trIdx cI (K.trans h' h) i')
          (trEl cI a (K.trans h' h) i' x')
          (Related.trans (C.resEl_related h' (Related.symm (trIdx_related cI h i)))
            (Related.trans ri (trIdx_related cI (K.trans h' h) i')))
          (Related.trans (C.resEl_related h' (Related.symm (trEl_related cI a h i x)))
            (Related.trans rx (trEl_related cI a (K.trans h' h) i' x'))))
        (trBack_related cI a' (K.trans h' h) i' _))
  inv_res := fun {_ _} h h' i y i' y' ri ry =>
    Related.trans (C.resEl_related h' (Related.symm (trBack_related cI a h i _)))
      (Related.trans
        (f.inv_res h h' (trIdx cI h i) (trEl cI a' h i y) (trIdx cI (K.trans h' h) i')
          (trEl cI a' (K.trans h' h) i' y')
          (Related.trans (C.resEl_related h' (Related.symm (trIdx_related cI h i)))
            (Related.trans ri (trIdx_related cI (K.trans h' h) i')))
          (Related.trans (C.resEl_related h' (Related.symm (trEl_related cI a' h i y)))
            (Related.trans ry (trEl_related cI a' (K.trans h' h) i' y'))))
        (trBack_related cI a (K.trans h' h) i' _))
  to_rel := fun {_} h i i' x x' ri rx =>
    Related.trans (Related.symm (trBack_related cI a' h i _))
      (Related.trans
        (f.to_rel h (trIdx cI h i) (trIdx cI h i') (trEl cI a h i x) (trEl cI a h i' x')
          (Related.trans (Related.symm (trIdx_related cI h i)) (Related.trans ri (trIdx_related cI h i')))
          (Related.trans (Related.symm (trEl_related cI a h i x)) (Related.trans rx (trEl_related cI a h i' x'))))
        (trBack_related cI a' h i' _))
  inv_rel := fun {_} h i i' y y' ri ry =>
    Related.trans (Related.symm (trBack_related cI a h i _))
      (Related.trans
        (f.inv_rel h (trIdx cI h i) (trIdx cI h i') (trEl cI a' h i y) (trEl cI a' h i' y')
          (Related.trans (Related.symm (trIdx_related cI h i)) (Related.trans ri (trIdx_related cI h i')))
          (Related.trans (Related.symm (trEl_related cI a' h i y)) (Related.trans ry (trEl_related cI a' h i' y'))))
        (trBack_related cI a h i' _))
  inv_to := fun {_} h i x =>
    Related.trans (Related.symm (trBack_related cI a h i _))
      (Related.trans
        (f.inv_rel h (trIdx cI h i) (trIdx cI h i) _ (f.to h (trIdx cI h i) (trEl cI a h i x))
          (Related.refl (trIdx cI h i))
          (Related.trans (Related.symm (trEl_related cI a' h i _)) (Related.symm (trBack_related cI a' h i _))))
        (Related.trans (f.inv_to h (trIdx cI h i) (trEl cI a h i x)) (Related.symm (trEl_related cI a h i x))))
  to_inv := fun {_} h i y =>
    Related.trans (Related.symm (trBack_related cI a' h i _))
      (Related.trans
        (f.to_rel h (trIdx cI h i) (trIdx cI h i) _ (f.inv h (trIdx cI h i) (trEl cI a' h i y))
          (Related.refl (trIdx cI h i))
          (Related.trans (Related.symm (trEl_related cI a h i _)) (Related.symm (trBack_related cI a h i _))))
        (Related.trans (f.to_inv h (trIdx cI h i) (trEl cI a' h i y)) (Related.symm (trEl_related cI a' h i y))))

end Transport

/-- **Isomorphisms that restrict to each other have transports that restrict to each other.** -/
theorem FamIso.transport_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {I J : (C.S p).U ℓ} {I₁ J₁ : (C.S q).U ℓ}
    {F F' : KripkeFamily C I ℓ'} {G G' : KripkeFamily C J ℓ'} {F₁ F₁' : KripkeFamily C I₁ ℓ'}
    {G₁ G₁' : KripkeFamily C J₁ ℓ'} (cI : (C.S p).CodeEq I J) (a : FamAgree F G) (a' : FamAgree F' G')
    (cI₁ : (C.S q).CodeEq I₁ J₁) (a₁ : FamAgree F₁ G₁) (a₁' : FamAgree F₁' G₁') {f : FamIso C G G'}
    {f₁ : FamIso C G₁ G₁'} (hf : FamIso.Along hq f f₁) :
    FamIso.Along hq (FamIso.transport cI a a' f) (FamIso.transport cI₁ a₁ a₁' f₁) :=
  ⟨fun {_} h' i x i₁ x₁ ri rx =>
      Related.trans (Related.symm (trBack_related cI a' (K.trans h' hq) i _))
        (Related.trans
          (hf.to h' (trIdx cI (K.trans h' hq) i) (trEl cI a (K.trans h' hq) i x) (trIdx cI₁ h' i₁)
            (trEl cI₁ a₁ h' i₁ x₁)
            (Related.trans (Related.symm (trIdx_related cI (K.trans h' hq) i))
              (Related.trans ri (trIdx_related cI₁ h' i₁)))
            (Related.trans (Related.symm (trEl_related cI a (K.trans h' hq) i x))
              (Related.trans rx (trEl_related cI₁ a₁ h' i₁ x₁))))
          (trBack_related cI₁ a₁' h' i₁ _)),
    fun {_} h' i y i₁ y₁ ri ry =>
      Related.trans (Related.symm (trBack_related cI a (K.trans h' hq) i _))
        (Related.trans
          (hf.inv h' (trIdx cI (K.trans h' hq) i) (trEl cI a' (K.trans h' hq) i y) (trIdx cI₁ h' i₁)
            (trEl cI₁ a₁' h' i₁ y₁)
            (Related.trans (Related.symm (trIdx_related cI (K.trans h' hq) i))
              (Related.trans ri (trIdx_related cI₁ h' i₁)))
            (Related.trans (Related.symm (trEl_related cI a' (K.trans h' hq) i y))
              (Related.trans ry (trEl_related cI₁ a₁' h' i₁ y₁))))
          (trBack_related cI₁ a₁ h' i₁ _))⟩

end FamIso

namespace StepWInd

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## Codes and elements of the step, of the model below and of the model above -/

/-- The code of the step of a code of the model below has the code of the model above of every equal code as its
first component. -/
theorem ofCodeT_cod {p : K.P} : ∀ {ℓ : Nat} {Y Y' : (S.T.C.S p).U ℓ} (h : ℓ ≤ n), (S.T.C.S p).CodeEq Y Y' →
    (S.B.C.S p).CodeEq (S.ofCodeT Y h).1 (S.cod Y')
  | 0, Y, Y', _, c => (S.cod_eq Y Y').mpr c
  | _ + 1, Y, Y', _, c => (S.cod_eq Y Y').mpr c

/-- **A code of the step of a level up to `n` is equal to the code of the model above of its code of the model
below.** -/
theorem cod_codeT {p : K.P} : ∀ {ℓ : Nat} (A : (S.core.S p).U ℓ) (h : ℓ ≤ n),
    (S.B.C.S p).CodeEq A.1 (S.cod (S.codeT A h))
  | 0, A, h => ((S.B.C.S p).codeEq_equiv 0).symm (S.ofCodeT_codeT A h)
  | _ + 1, A, h => S.eq_fib A h

/-- The element of the model below of an element of a code of the step, along `cod_codeT`. -/
theorem elT_cdn {p : K.P} : ∀ {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) (x : (S.core.S p).El A),
    Related (S.T.C.S p) (S.elT A hA x) (S.cdn (cod_codeT S A hA) x)
  | 0, A, hA, _ => related_of_prop (C := S.T.C) ((S.T.C.S p).codeEq_refl (S.codeT A hA)) _ _
  | _ + 1, _, _, _ => Related.refl _

/-- The element of the model below of an element of a code of the step is related to that of an element of a code
of the model above exactly when the elements are related. -/
theorem elT_cdn_iff {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {A' : (S.B.C.S p).U ℓ}
    {Y : (S.T.C.S p).U ℓ} (e : (S.B.C.S p).CodeEq A' (S.cod Y)) (x : (S.core.S p).El A)
    (x' : (S.B.C.S p).El A') :
    Related (S.T.C.S p) (S.elT A hA x) (S.cdn e x') ↔ Related (S.B.C.S p) (A := A.1) x x' :=
  ⟨fun r => (S.cdn_rel (cod_codeT S A hA) e x x').mp (Related.trans (Related.symm (elT_cdn S A hA x)) r),
    fun r => Related.trans (elT_cdn S A hA x) ((S.cdn_rel (cod_codeT S A hA) e x x').mpr r)⟩

/-- The element of the step of the element of the model below of an element of the model above is related to every
element related to that element. -/
theorem elT'_cdn {p : K.P} {ℓ : Nat} {A A₂ : (S.core.S p).U ℓ} (hA : ℓ ≤ n) {A' : (S.B.C.S p).U ℓ}
    (e : (S.B.C.S p).CodeEq A' (S.cod (S.codeT A hA))) (y : (S.B.C.S p).El A') (x : (S.core.S p).El A₂)
    (r : Related (S.B.C.S p) (B := A₂.1) y x) : Related (S.core.S p) (S.elT' A hA (S.cdn e y)) x :=
  (S.elT_related_iff hA (S.elT' A hA (S.cdn e y)) x).mpr
    (Related.trans (Related.of_eqv (S.elT_elT' A hA (S.cdn e y)))
      (Related.symm ((elT_cdn_iff S A₂ hA e x y).mpr (Related.symm r))))

/-- The element of the restriction of a code of the step of the element of the model below of an element of the
model above is related to every element related to that element. -/
theorem elRes'_cdn {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    {A' : (S.B.C.S q).U ℓ} (e : (S.B.C.S q).CodeEq A' (S.cod (S.T.C.resU h (S.codeT A hA))))
    (y : (S.B.C.S q).El A') {A₂ : (S.core.S q).U ℓ} (x : (S.core.S q).El A₂)
    (r : Related (S.B.C.S q) (B := A₂.1) y x) : Related (S.core.S q) (S.elRes' A hA h (S.cdn e y)) x :=
  (S.elT_related_iff hA (S.elRes' A hA h (S.cdn e y)) x).mpr
    (Related.trans (S.elT_elRes' A hA h (S.cdn e y))
      (Related.symm ((elT_cdn_iff S A₂ hA e x y).mpr (Related.symm r))))

/-- The element of the model below of an element of the restriction of a code of the step is related to that of
every related element of the model above. -/
theorem elRes_cdn {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    {A' : (S.B.C.S q).U ℓ} {Y : (S.T.C.S q).U ℓ} (e : (S.B.C.S q).CodeEq A' (S.cod Y))
    (x : (S.core.S q).El (S.core.resU h A)) (y : (S.B.C.S q).El A')
    (r : Related (S.B.C.S q) (A := (S.core.resU h A).1) x y) :
    Related (S.T.C.S q) (S.elRes A hA h x) (S.cdn e y) :=
  Related.trans (S.elRes_related A hA h x) ((elT_cdn_iff S (S.core.resU h A) hA e x y).mpr r)

/-- The element of the model above of the element of the model below of an element of the restriction of a code of
the step is related to that element. -/
theorem cup_elRes {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    {A' : (S.B.C.S q).U ℓ} (e : (S.B.C.S q).CodeEq A' (S.cod (S.T.C.resU h (S.codeT A hA))))
    (x : (S.core.S q).El (S.core.resU h A)) :
    Related (S.B.C.S q) (B := (S.core.resU h A).1) (S.cup e (S.elRes A hA h x)) x :=
  Related.symm ((elT_cdn_iff S (S.core.resU h A) hA e x (S.cup e (S.elRes A hA h x))).mp
    (Related.trans (Related.symm (S.elRes_related A hA h x))
      (Related.symm (S.cdn_cup e e (S.elRes A hA h x)))))

/-- Related elements of the model below have related elements of the step. -/
theorem elT'_related {p : K.P} {ℓ : Nat} {A A₂ : (S.core.S p).U ℓ} (h : ℓ ≤ n)
    (y : (S.T.C.S p).El (S.codeT A h)) (y' : (S.T.C.S p).El (S.codeT A₂ h)) (r : Related (S.T.C.S p) y y') :
    Related (S.core.S p) (S.elT' A h y) (S.elT' A₂ h y') :=
  (S.elT_related_iff h (S.elT' A h y) (S.elT' A₂ h y')).mpr
    (Related.trans (Related.of_eqv (S.elT_elT' A h y))
      (Related.trans r (Related.symm (Related.of_eqv (S.elT_elT' A₂ h y')))))

/-- The restriction of the element of the step of an element of the model below. -/
theorem elT'_res {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A : (S.core.S p).U ℓ} {A₂ : (S.core.S q).U ℓ}
    (h : ℓ ≤ n) (y : (S.T.C.S p).El (S.codeT A h)) (y' : (S.T.C.S q).El (S.codeT A₂ h))
    (r : Related (S.T.C.S q) (S.T.C.resEl hq y) y') :
    Related (S.core.S q) (S.core.resEl hq (S.elT' A h y)) (S.elT' A₂ h y') :=
  (StepPi.elAlong_iff S hq h (S.elT' A h y) (S.elT' A₂ h y')).mpr
    (Related.trans (S.T.C.resEl_related hq (Related.of_eqv (S.elT_elT' A h y)))
      (Related.trans r (Related.symm (Related.of_eqv (S.elT_elT' A₂ h y')))))

/-! ## Families of the step -/

/-- The family of the step of a family of the model above at a level formed directly. -/
def famHi {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hd : ℓ' = 0 ∨ n < ℓ')
    (W : KripkeFamily S.B.C A.1 ℓ') : KripkeFamily S.core A ℓ' where
  fam := fun {_} h x => StepBase.hiCode (S := S) (W.fam h x) hd
  resp := fun {_} h {_ _} r => W.resp h r
  nat := fun {_ _} h h' x => W.nat h h' x

/-- **The family of the step of a family of the model below.** -/
def famC {p : K.P} {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} (hA : ℓ ≤ n) (hB : ℓ' ≤ n)
    (G : KripkeFamily S.T.C (S.codeT A hA) ℓ') : KripkeFamily S.core A ℓ' where
  fam := fun {_} h x => S.ofCodeT (G.fam h (S.elRes A hA h x)) hB
  resp := fun {_} h {x x'} r => S.ofCodeT_congr hB
    (G.resp_related h h ((S.elRes_related_iff hA h h x x').mp (Related.of_eqv r)))
  nat := fun {_ s} h h' x => ((S.core.S s).codeEq_equiv ℓ').trans (S.ofCodeT_res h' _ hB)
    (S.ofCodeT_congr hB (G.res_related h h' _ _ (StepPi.elRes_res S A hA h h' x _ (Related.cast _ _))))

theorem famC_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) (hB : ℓ' ≤ n) {G : KripkeFamily S.T.C (S.codeT A hA) ℓ'}
    {G₁ : KripkeFamily S.T.C (S.codeT A₁ hA) ℓ'} (c : FamilyAlong S.T.C hq G G₁) :
    FamilyAlong S.core hq (famC S hA hB G) (famC S hA hB G₁) :=
  fun {_} h' y y₁ r => S.ofCodeT_congr hB (c h' _ _ ((S.elRes_related_iff hA _ _ y y₁).mp r))

/-! ## The signature of the model below -/

/-- **The signature of the model below of a signature of the step** of levels up to `n`. -/
def sigT {p : K.P} {ℓI ℓA ℓB : Nat} (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n) (X : WSig S.core p ℓI ℓA ℓB) :
    WSig S.T.C p ℓI ℓA ℓB where
  I := S.codeT X.I hI
  A := StepPi.famT S hI hA X.A
  B := fun {_} h i a => S.codeT (X.B h (S.elRes' X.I hI h i) (S.elT' _ hA a)) hB
  B_coh := fun {_ s} h h' i a i' a' ri ra => ((S.T.C.S s).codeEq_equiv ℓB).trans
    (((S.T.C.S s).codeEq_equiv ℓB).symm (S.codeT_res h' _ hB))
    ((S.codeT_eq_iff _ _ hB).mp (X.B_coh h h' _ _ _ _ (StepPi.elRes'_res S X.I hI h h' i i' ri)
      (elT'_res S h' hA a a' ra)))
  src := fun {_} h i a b => S.elRes X.I hI h (X.src h (S.elRes' X.I hI h i) (S.elT' _ hA a) (S.elT' _ hB b))
  src_coh := fun {_ _} h h' i a b i' a' b' ri ra rb => StepPi.elRes_res S X.I hI h h' _ _
    (X.src_coh h h' _ _ _ _ _ _ (StepPi.elRes'_res S X.I hI h h' i i' ri) (elT'_res S h' hA a a' ra)
      (elT'_res S h' hB b b' rb))

/-- **Signatures that restrict to each other have signatures of the model below that restrict to each other.** -/
theorem sigT_along {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB : Nat} (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n)
    {X : WSig S.core p ℓI ℓA ℓB} {X₁ : WSig S.core q ℓI ℓA ℓB} (c : WSig.Along h X X₁) :
    WSig.Along h (sigT S hI hA hB X) (sigT S hI hA hB X₁) :=
  ⟨(StepPi.codeAlong_iff S h X.I X₁.I hI).mp c.1, StepPi.famT_along S h hI hA c.2.1,
    fun {_} h' i a i₁ a₁ ri ra => (S.codeT_eq_iff _ _ hB).mp (c.2.2.1 h' _ _ _ _
      ((S.elRes'_related_iff hI _ _ i i₁).mpr ri) (elT'_related S hA a a₁ ra)),
    fun {_} h' i a b i₁ a₁ b₁ ri ra rb => (S.elRes_related_iff hI _ _ _ _).mp (c.2.2.2 h' _ _ _ _ _ _
      ((S.elRes'_related_iff hI _ _ i i₁).mpr ri) (elT'_related S hA a a₁ ra) (elT'_related S hB b b₁ rb))⟩

/-- **The signature of the model above of the signature of the model below of a signature of the step restricts,
along the identity, to the signature of the first components.** -/
theorem sigB_sigT_along {p : K.P} {ℓI ℓA ℓB : Nat} (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n)
    (X : WSig S.core p ℓI ℓA ℓB) :
    WSig.Along (K.refl p) (S.sigB (sigT S hI hA hB X)) (S.deco.wsigFst X) :=
  ⟨CodeAlong.of_codeEq (((S.B.C.S p).codeEq_equiv ℓI).symm (cod_codeT S X.I hI)),
    fun {s} h' y y₁ r => ((S.B.C.S s).codeEq_equiv ℓA).trans
      (((S.B.C.S s).codeEq_equiv ℓA).symm (cod_codeT S
        (X.A.fam h' (S.elRes' X.I hI h' (S.cdn (S.cod_res h' (S.codeT X.I hI)) y))) hA))
      (X.A.resp_related h' h'
        (elRes'_cdn S X.I hI h' (S.cod_res h' (S.codeT X.I hI)) y (A₂ := S.core.resU h' X.I) y₁ r)),
    fun {s} h' i a i₁ a₁ ri ra => ((S.B.C.S s).codeEq_equiv ℓB).trans
      (((S.B.C.S s).codeEq_equiv ℓB).symm (cod_codeT S _ hB))
      (X.B_congr h' (elRes'_cdn S X.I hI h' (S.cod_res h' (S.codeT X.I hI)) i (A₂ := S.core.resU h' X.I) i₁ ri)
        (elT'_cdn S (A₂ := X.A.fam h' i₁) hA ((S.B.C.S s).codeEq_refl _) a a₁ ra)),
    fun {s} h' i a b i₁ a₁ b₁ ri ra rb =>
      Related.trans (cup_elRes S X.I hI h' (S.cod_res h' (S.codeT X.I hI)) _)
        (X.src_congr h' (elRes'_cdn S X.I hI h' (S.cod_res h' (S.codeT X.I hI)) i (A₂ := S.core.resU h' X.I) i₁ ri)
          (elT'_cdn S (A₂ := X.A.fam h' i₁) hA ((S.B.C.S s).codeEq_refl _) a a₁ ra)
          (elT'_cdn S (A₂ := X.B h' i₁ a₁) hB ((S.B.C.S s).codeEq_refl _) b b₁ rb))⟩

/-! ## The W-type at a level from `1` to `n` -/

section Low

variable {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (hI : ℓI ≤ n) (hA : ℓA ≤ n) (hB : ℓB ≤ n)
  (hW : ℓW ≤ n) (X : WSig S.core p ℓI ℓA ℓB)

/-- **The W-type at a level from `1` to `n`**: the family of the step of the W-type of the model below at the
signature of the model below. -/
def wLow : KripkeFamily S.core X.I ℓW :=
  famC S hI hW (S.T.w.w lv (sigT S hI hA hB X))

theorem wLow_along {q : K.P} (h : K.le q p) {X₁ : WSig S.core q ℓI ℓA ℓB} (c : WSig.Along h X X₁) :
    FamilyAlong S.core h (wLow S lv hI hA hB hW X) (wLow S lv hI hA hB hW X₁) :=
  famC_along S h hI hW (S.T.w.w_along h lv (sigT_along S h hI hA hB c))

/-- The codes of the W-type of the step agree with the codes of the model above of the W-type of the model
below. -/
theorem wLow_agree :
    FamAgree (S.deco.famFst (wLow S lv hI hA hB hW X)) (S.famB (S.T.w.w lv (sigT S hI hA hB X))) :=
  fun {_} h i j r => ofCodeT_cod S hW
    ((S.T.w.w lv (sigT S hI hA hB X)).fam_related h (elRes_cdn S X.I hI h (S.cod_res h (S.codeT X.I hI)) i j r))

/-- The W-types of the model above at the signature of the first components and at the signature of the model above
of the signature of the model below agree. -/
theorem wB_agree : FamAgree (S.B.w.w lv (S.deco.wsigFst X)) (S.B.w.w lv (S.sigB (sigT S hI hA hB X))) :=
  fun {q} h i j r => ((S.B.C.S q).codeEq_equiv ℓW).symm
    (S.B.w.w_along (K.refl p) lv (sigB_sigT_along S hI hA hB X) h j i (Related.symm r))

/-- **The isomorphism at a level from `1` to `n`**: that of the comparison, transported. -/
def lowIso (c : S.WHyp) :
    FamIso S.B.C (S.deco.famFst (wLow S lv hI hA hB hW X)) (S.B.w.w lv (S.deco.wsigFst X)) :=
  FamIso.transport (cod_codeT S X.I hI) (wLow_agree S lv hI hA hB hW X) (wB_agree S lv hI hA hB X)
    (c.w lv (sigT S hI hA hB X))

theorem lowIso_along (c : S.WHyp) {q : K.P} (h : K.le q p) {X₁ : WSig S.core q ℓI ℓA ℓB}
    (hX : WSig.Along h X X₁) :
    FamIso.Along h (lowIso S lv hI hA hB hW X c) (lowIso S lv hI hA hB hW X₁ c) :=
  FamIso.transport_along h (cod_codeT S X.I hI) (wLow_agree S lv hI hA hB hW X) (wB_agree S lv hI hA hB X)
    (cod_codeT S X₁.I hI) (wLow_agree S lv hI hA hB hW X₁) (wB_agree S lv hI hA hB X₁)
    (c.w_along h lv (sigT_along S h hI hA hB hX))

end Low

/-! ## The former of one level -/

/-- The former of the indexed W-types of one level of the step, with its isomorphism with the W-types of the model
above. -/
structure WAt (ℓW : Nat) : Type (max v (w + 1)) where
  w : ∀ {p : K.P} {ℓI ℓA ℓB : Nat}, WLevel ℓI ℓA ℓB ℓW → (X : WSig S.core p ℓI ℓA ℓB) →
    KripkeFamily S.core X.I ℓW
  w_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {X : WSig S.core p ℓI ℓA ℓB} {X₁ : WSig S.core q ℓI ℓA ℓB}, WSig.Along h X X₁ →
    FamilyAlong S.core h (w lv X) (w lv X₁)
  iso : ∀ {p : K.P} {ℓI ℓA ℓB : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (X : WSig S.core p ℓI ℓA ℓB),
    FamIso S.B.C (S.deco.famFst (w lv X)) (S.B.w.w lv (S.deco.wsigFst X))
  iso_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {X : WSig S.core p ℓI ℓA ℓB} {X₁ : WSig S.core q ℓI ℓA ℓB}, WSig.Along h X X₁ →
    FamIso.Along h (iso lv X) (iso lv X₁)

/-- The W-types at a level formed directly: those of the model above, with the identity. -/
def directW {ℓW : Nat} (hd : ℓW = 0 ∨ n < ℓW) : WAt S ℓW where
  w := fun {_ _ _ _} lv X => famHi S hd (S.B.w.w lv (S.deco.wsigFst X))
  w_along := fun {_ _} h {_ _ _} lv {_ _} c => fun {_} h' y y₁ r =>
    S.B.w.w_along h lv (S.deco.wsigFst_along h c) h' y y₁ r
  iso := fun {_ _ _ _} lv X => FamIso.refl (S.B.w.w lv (S.deco.wsigFst X))
  iso_along := fun {_ _} h {_ _ _} lv {X X₁} _ =>
    FamIso.refl_along h (S.B.w.w lv (S.deco.wsigFst X)) (S.B.w.w lv (S.deco.wsigFst X₁))

/-- The W-types at a level from `1` to `n`: the family of the step of the W-type of the model below, with the
isomorphism of the comparison. -/
def lowW (c : S.WHyp) {ℓW : Nat} (h₂ : ℓW ≤ n) : WAt S ℓW where
  w := fun {_ _ _ _} lv X =>
    wLow S lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ X
  w_along := fun {_ _} h {_ _ _} lv {X _} cX =>
    wLow_along S lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ X h cX
  iso := fun {_ _ _ _} lv X =>
    lowIso S lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ X c
  iso_along := fun {_ _} h {_ _ _} lv {X _} cX =>
    lowIso_along S lv (Nat.le_trans lv.1 h₂) (Nat.le_trans lv.2.1 h₂) (Nat.le_trans lv.2.2.1 h₂) h₂ X c h cX

/-- The W-types of a level, by the kind of the level. -/
def wAt (c : S.WHyp) : {ℓW : Nat} → Tower.Lvl n ℓW → WAt S ℓW
  | _, .direct hd => directW S hd
  | _, .low _ h₂ => lowW S c h₂

end StepWInd

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-- **The indexed W-types of the step, compared with those of the model above.** -/
def stepWCmp (c : S.WHyp) : WCmp S.B.w S.deco where
  w := fun {_ _ _ _ ℓW} lv X => (StepWInd.wAt S c (Tower.lvl n ℓW)).w lv X
  w_along := fun {_ _} h {_ _ _ ℓW} lv {_ _} cX => (StepWInd.wAt S c (Tower.lvl n ℓW)).w_along h lv cX
  iso := fun {_ _ _ _ ℓW} lv X => (StepWInd.wAt S c (Tower.lvl n ℓW)).iso lv X
  iso_along := fun {_ _} h {_ _ _ ℓW} lv {_ _} cX => (StepWInd.wAt S c (Tower.lvl n ℓW)).iso_along h lv cX

end SheafModel
