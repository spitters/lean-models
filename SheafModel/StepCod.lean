/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepFib
import SheafModel.StepW

/-!
# Codes of every level, families and signatures of the model below, in the model above

`SheafModel/StepFib.lean` carries the codes of the positive levels of the model below of a step to the model above.
The signature of an indexed W-type may have components of level `0`. This file treats all levels together:

* `S.cod X`: the code of the model above of a code of the model below, of any level (`S.prp'` at level `0`,
  `S.fib` above); `cod_eq`, `cod_res`;
* `S.cdn e x`, `S.cup e y`: the elements, with `cdn_rel`, `cup_rel`, `cdn_cup`, `cup_cdn`, `cdn_res`, `cup_res`;
* `S.famB F`: the family of the model above of a family of the model below; `famB_along`;
* `S.sigB Z`: the signature of the model above of a signature of an indexed W-type of the model below;
  `sigB_along`;
* `S.famIsoB f`: the isomorphism of families of the model above of one of the model below; `famIsoB_along`;
* `StepBase.WHyp S`: the comparison of the indexed W-types of a step.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf Tower

namespace StepBase

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## Codes -/

/-- **The code of the model above of a code of the model below**, of any level. -/
def cod {p : K.P} : {ℓ : Nat} → (S.T.C.S p).U ℓ → (S.B.C.S p).U ℓ
  | 0, X => S.prp' X
  | _ + 1, X => S.fib X

theorem cod_eq {p : K.P} : ∀ {ℓ : Nat} (X Y : (S.T.C.S p).U ℓ),
    (S.B.C.S p).CodeEq (S.cod X) (S.cod Y) ↔ (S.T.C.S p).CodeEq X Y
  | 0, X, Y => ⟨fun c => ((S.T.C.S p).codeEq_equiv 0).trans (((S.T.C.S p).codeEq_equiv 0).symm (S.prp_prp' X))
      (((S.T.C.S p).codeEq_equiv 0).trans ((S.prp_eq _ _).mp c) (S.prp_prp' Y)), fun c => S.prp'_congr c⟩
  | _ + 1, X, Y => S.fib_eq X Y

theorem cod_res {p q : K.P} (h : K.le q p) : ∀ {ℓ : Nat} (X : (S.T.C.S p).U ℓ),
    (S.B.C.S q).CodeEq (S.B.C.resU h (S.cod X)) (S.cod (S.T.C.resU h X))
  | 0, X => S.prp'_res h X
  | _ + 1, X => S.fib_res h X

/-! ## Elements -/

/-- The element of the model below of an element of a code equal to the code of a code of the model below. -/
def cdn {p : K.P} : {ℓ : Nat} → {A : (S.B.C.S p).U ℓ} → {X : (S.T.C.S p).U ℓ} →
    (S.B.C.S p).CodeEq A (S.cod X) → (S.B.C.S p).El A → (S.T.C.S p).El X
  | 0, _, X, e, x => (S.T.C.S p).cast (S.prp_prp' X) (S.prpEl ((S.B.C.S p).cast e x))
  | _ + 1, _, _, e, x => S.dn e x

/-- The element of a code equal to the code of a code of the model below, of an element of the model below. -/
def cup {p : K.P} : {ℓ : Nat} → {A : (S.B.C.S p).U ℓ} → {X : (S.T.C.S p).U ℓ} →
    (S.B.C.S p).CodeEq A (S.cod X) → (S.T.C.S p).El X → (S.B.C.S p).El A
  | 0, _, X, e, y => (S.B.C.S p).cast (((S.B.C.S p).codeEq_equiv 0).symm e)
      (S.prpEl' ((S.T.C.S p).cast (((S.T.C.S p).codeEq_equiv 0).symm (S.prp_prp' X)) y))
  | _ + 1, _, _, e, y => S.up e y

theorem cdn_rel {p : K.P} : ∀ {ℓ : Nat} {A A' : (S.B.C.S p).U ℓ} {X X' : (S.T.C.S p).U ℓ}
    (e : (S.B.C.S p).CodeEq A (S.cod X)) (e' : (S.B.C.S p).CodeEq A' (S.cod X')) (x : (S.B.C.S p).El A)
    (x' : (S.B.C.S p).El A'), Related (S.T.C.S p) (S.cdn e x) (S.cdn e' x') ↔ Related (S.B.C.S p) x x'
  | 0, _, _, _, _, e, e', x, x' =>
    ⟨fun r => related_of_prop (C := S.B.C) (((S.B.C.S p).codeEq_equiv 0).trans e
        (((S.B.C.S p).codeEq_equiv 0).trans ((S.cod_eq _ _).mpr r.codeEq) (((S.B.C.S p).codeEq_equiv 0).symm e'))) x x',
      fun r => related_of_prop (C := S.T.C) ((S.cod_eq _ _).mp (((S.B.C.S p).codeEq_equiv 0).trans
        (((S.B.C.S p).codeEq_equiv 0).symm e) (((S.B.C.S p).codeEq_equiv 0).trans r.codeEq e'))) _ _⟩
  | _ + 1, _, _, _, _, e, e', x, x' => S.dn_rel e e' x x'

theorem cdn_cup {p : K.P} : ∀ {ℓ : Nat} {A : (S.B.C.S p).U ℓ} {X : (S.T.C.S p).U ℓ}
    (e e' : (S.B.C.S p).CodeEq A (S.cod X)) (y : (S.T.C.S p).El X), Related (S.T.C.S p) (S.cdn e (S.cup e' y)) y
  | 0, _, X, _, _, _ => related_of_prop (C := S.T.C) ((S.T.C.S p).codeEq_refl X) _ _
  | _ + 1, _, _, e, e', y => S.dn_up e e' y

theorem cup_rel {p : K.P} {ℓ : Nat} {A A' : (S.B.C.S p).U ℓ} {X X' : (S.T.C.S p).U ℓ}
    (e : (S.B.C.S p).CodeEq A (S.cod X)) (e' : (S.B.C.S p).CodeEq A' (S.cod X')) (y : (S.T.C.S p).El X)
    (y' : (S.T.C.S p).El X') : Related (S.B.C.S p) (S.cup e y) (S.cup e' y') ↔ Related (S.T.C.S p) y y' :=
  ⟨fun r => Related.trans (Related.symm (S.cdn_cup e e y))
      (Related.trans ((S.cdn_rel e e' _ _).mpr r) (S.cdn_cup e' e' y')),
    fun r => (S.cdn_rel e e' _ _).mp (Related.trans (S.cdn_cup e e y)
      (Related.trans r (Related.symm (S.cdn_cup e' e' y'))))⟩

theorem cup_cdn {p : K.P} {ℓ : Nat} {A A' : (S.B.C.S p).U ℓ} {X : (S.T.C.S p).U ℓ}
    (e : (S.B.C.S p).CodeEq A (S.cod X)) (e' : (S.B.C.S p).CodeEq A' (S.cod X)) (x : (S.B.C.S p).El A) :
    Related (S.B.C.S p) (S.cup e' (S.cdn e x)) x :=
  (S.cdn_rel e' e _ _).mp (S.cdn_cup e' e' (S.cdn e x))

theorem cdn_res {q s : K.P} (h' : K.le s q) : ∀ {ℓ : Nat} {A : (S.B.C.S q).U ℓ} {X : (S.T.C.S q).U ℓ}
    {A' : (S.B.C.S s).U ℓ} {X' : (S.T.C.S s).U ℓ} (e : (S.B.C.S q).CodeEq A (S.cod X))
    (e' : (S.B.C.S s).CodeEq A' (S.cod X')) (x : (S.B.C.S q).El A) (x' : (S.B.C.S s).El A'),
    Related (S.B.C.S s) (S.B.C.resEl h' x) x' → Related (S.T.C.S s) (S.T.C.resEl h' (S.cdn e x)) (S.cdn e' x')
  | 0, _, X, _, _, e, e', _, _, r => related_of_prop (C := S.T.C) ((S.cod_eq _ _).mp
      (((S.B.C.S s).codeEq_equiv 0).trans (((S.B.C.S s).codeEq_equiv 0).symm (S.cod_res h' X))
        (((S.B.C.S s).codeEq_equiv 0).trans (((S.B.C.S s).codeEq_equiv 0).symm (S.B.C.resU_congr h' e))
          (((S.B.C.S s).codeEq_equiv 0).trans r.codeEq e')))) _ _
  | _ + 1, _, _, _, _, e, e', x, x', r => S.dn_res h' e e' x x' r

theorem cup_res {q s : K.P} (h' : K.le s q) {ℓ : Nat} {A : (S.B.C.S q).U ℓ} {X : (S.T.C.S q).U ℓ}
    {A' : (S.B.C.S s).U ℓ} {X' : (S.T.C.S s).U ℓ} (e : (S.B.C.S q).CodeEq A (S.cod X))
    (e' : (S.B.C.S s).CodeEq A' (S.cod X')) (y : (S.T.C.S q).El X) (y' : (S.T.C.S s).El X')
    (r : Related (S.T.C.S s) (S.T.C.resEl h' y) y') :
    Related (S.B.C.S s) (S.B.C.resEl h' (S.cup e y)) (S.cup e' y') :=
  (S.cdn_rel (((S.B.C.S s).codeEq_equiv ℓ).trans (S.B.C.resU_congr h' e) (S.cod_res h' X)) e' _ _).mp
    (Related.trans
      (Related.symm (S.cdn_res h' e (((S.B.C.S s).codeEq_equiv ℓ).trans (S.B.C.resU_congr h' e)
        (S.cod_res h' X)) (S.cup e y) (S.B.C.resEl h' (S.cup e y)) (Related.refl _)))
      (Related.trans (S.T.C.resEl_related h' (S.cdn_cup e e y))
        (Related.trans r (Related.symm (S.cdn_cup e' e' y')))))

/-! ## Families -/

/-- **The family of the model above of a family of the model below.** -/
def famB {p : K.P} {ℓ ℓ' : Nat} {I : (S.T.C.S p).U ℓ} (F : KripkeFamily S.T.C I ℓ') :
    KripkeFamily S.B.C (S.cod I) ℓ' where
  fam := fun {_} h i => S.cod (F.fam h (S.cdn (S.cod_res h I) i))
  resp := fun {_} h {_ _} r => (S.cod_eq _ _).mpr
    (F.fam_related h ((S.cdn_rel (S.cod_res h I) (S.cod_res h I) _ _).mpr (Related.of_eqv r)))
  nat := fun {_ s} h h' i => ((S.B.C.S s).codeEq_equiv ℓ').trans (S.cod_res h' _)
    ((S.cod_eq _ _).mpr (((S.T.C.S s).codeEq_equiv ℓ').trans (F.nat h h' _)
      (F.fam_related (K.trans h' h) (Related.trans (Related.symm (resR_related h h' _))
        (S.cdn_res h' (S.cod_res h I) (S.cod_res (K.trans h' h) I) i _ (resR_related h h' i))))))

theorem famB_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {I : (S.T.C.S p).U ℓ} {I₁ : (S.T.C.S q).U ℓ}
    {F : KripkeFamily S.T.C I ℓ'} {F₁ : KripkeFamily S.T.C I₁ ℓ'} (c : FamilyAlong S.T.C hq F F₁) :
    FamilyAlong S.B.C hq (S.famB F) (S.famB F₁) :=
  fun {_} h' _ _ r => (S.cod_eq _ _).mpr
    (c h' _ _ ((S.cdn_rel (S.cod_res (K.trans h' hq) I) (S.cod_res h' I₁) _ _).mpr r))

/-- The element of the model below of an element of a value of the family of the model above. -/
abbrev fdn {p : K.P} {ℓ ℓ' : Nat} {I : (S.T.C.S p).U ℓ} (F : KripkeFamily S.T.C I ℓ') {q : K.P} (h : K.le q p)
    (i : (S.B.C.S q).El (S.B.C.resU h (S.cod I))) (x : (S.B.C.S q).El ((S.famB F).fam h i)) :
    (S.T.C.S q).El (F.fam h (S.cdn (S.cod_res h I) i)) :=
  S.cdn ((S.B.C.S q).codeEq_refl _) x

/-- The element of a value of the family of the model above of an element of the model below. -/
abbrev fup {p : K.P} {ℓ ℓ' : Nat} {I : (S.T.C.S p).U ℓ} (F : KripkeFamily S.T.C I ℓ') {q : K.P} (h : K.le q p)
    (i : (S.B.C.S q).El (S.B.C.resU h (S.cod I))) (y : (S.T.C.S q).El (F.fam h (S.cdn (S.cod_res h I) i))) :
    (S.B.C.S q).El ((S.famB F).fam h i) :=
  S.cup ((S.B.C.S q).codeEq_refl _) y

/-! ## Signatures of indexed W-types -/

/-- **The signature of the model above of a signature of an indexed W-type of the model below.** -/
def sigB {p : K.P} {ℓI ℓA ℓB : Nat} (Z : WSig S.T.C p ℓI ℓA ℓB) : WSig S.B.C p ℓI ℓA ℓB where
  I := S.cod Z.I
  A := S.famB Z.A
  B := fun {_} h i a => S.cod (Z.B h (S.cdn (S.cod_res h Z.I) i) (S.fdn Z.A h i a))
  B_coh := fun {_ s} h h' i a i' a' ri ra => ((S.B.C.S s).codeEq_equiv ℓB).trans (S.cod_res h' _)
    ((S.cod_eq _ _).mpr (Z.B_coh h h' _ _ _ _ (S.cdn_res h' _ _ i i' ri) (S.cdn_res h' _ _ a a' ra)))
  src := fun {_} h i a b => S.cup (S.cod_res h Z.I)
    (Z.src h (S.cdn (S.cod_res h Z.I) i) (S.fdn Z.A h i a) (S.cdn ((S.B.C.S _).codeEq_refl _) b))
  src_coh := fun {_ _} h h' i a b i' a' b' ri ra rb => S.cup_res h' _ _ _ _
    (Z.src_coh h h' _ _ _ _ _ _ (S.cdn_res h' _ _ i i' ri) (S.cdn_res h' _ _ a a' ra) (S.cdn_res h' _ _ b b' rb))

theorem sigB_along {p q : K.P} (hq : K.le q p) {ℓI ℓA ℓB : Nat} {Z : WSig S.T.C p ℓI ℓA ℓB}
    {Z₁ : WSig S.T.C q ℓI ℓA ℓB} (c : WSig.Along hq Z Z₁) : WSig.Along hq (S.sigB Z) (S.sigB Z₁) :=
  ⟨((S.B.C.S q).codeEq_equiv ℓI).trans (S.cod_res hq Z.I) ((S.cod_eq _ _).mpr c.1),
    S.famB_along hq c.2.1,
    fun {_} h' _ _ _ _ ri ra => (S.cod_eq _ _).mpr (c.2.2.1 h' _ _ _ _
      ((S.cdn_rel (S.cod_res (K.trans h' hq) Z.I) (S.cod_res h' Z₁.I) _ _).mpr ri)
      ((S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr ra)),
    fun {_} h' _ _ _ _ _ _ ri ra rb => (S.cup_rel (S.cod_res (K.trans h' hq) Z.I) (S.cod_res h' Z₁.I) _ _).mpr
      (c.2.2.2 h' _ _ _ _ _ _
        ((S.cdn_rel (S.cod_res (K.trans h' hq) Z.I) (S.cod_res h' Z₁.I) _ _).mpr ri)
        ((S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr ra)
        ((S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr rb))⟩

/-! ## Isomorphisms of families -/

/-- **The isomorphism of families of the model above of an isomorphism of families of the model below.** -/
def famIsoB {p : K.P} {ℓ ℓ' : Nat} {I : (S.T.C.S p).U ℓ} {F F' : KripkeFamily S.T.C I ℓ'} (f : FamIso S.T.C F F') :
    FamIso S.B.C (S.famB F) (S.famB F') where
  to := fun {_} h i x => S.fup F' h i (f.to h _ (S.fdn F h i x))
  inv := fun {_} h i y => S.fup F h i (f.inv h _ (S.fdn F' h i y))
  to_res := fun {_ _} h h' i x i' x' ri rx => S.cup_res h' _ _ _ _
    (f.to_res h h' _ _ _ _ (S.cdn_res h' _ _ i i' ri) (S.cdn_res h' _ _ x x' rx))
  inv_res := fun {_ _} h h' i y i' y' ri ry => S.cup_res h' _ _ _ _
    (f.inv_res h h' _ _ _ _ (S.cdn_res h' _ _ i i' ri) (S.cdn_res h' _ _ y y' ry))
  to_rel := fun {_} h _ _ _ _ ri rx => (S.cup_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr
    (f.to_rel h _ _ _ _ ((S.cdn_rel (S.cod_res h I) (S.cod_res h I) _ _).mpr ri)
      ((S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr rx))
  inv_rel := fun {_} h _ _ _ _ ri ry =>
    (S.cup_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr
      (f.inv_rel h _ _ _ _ ((S.cdn_rel (S.cod_res h I) (S.cod_res h I) _ _).mpr ri)
        ((S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr ry))
  inv_to := fun {_} h _ _ => (S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mp
    (Related.trans (S.cdn_cup _ _ _)
      (Related.trans (f.inv_rel h _ _ _ _ (Related.refl _) (S.cdn_cup _ _ _)) (f.inv_to h _ _)))
  to_inv := fun {_} h _ _ => (S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mp
    (Related.trans (S.cdn_cup _ _ _)
      (Related.trans (f.to_rel h _ _ _ _ (Related.refl _) (S.cdn_cup _ _ _)) (f.to_inv h _ _)))

theorem famIsoB_along {p q : K.P} (hq : K.le q p) {ℓ ℓ' : Nat} {I : (S.T.C.S p).U ℓ} {I₁ : (S.T.C.S q).U ℓ}
    {F F' : KripkeFamily S.T.C I ℓ'} {F₁ F₁' : KripkeFamily S.T.C I₁ ℓ'} {f : FamIso S.T.C F F'}
    {f₁ : FamIso S.T.C F₁ F₁'} (a : FamIso.Along hq f f₁) : FamIso.Along hq (S.famIsoB f) (S.famIsoB f₁) :=
  ⟨fun {_} h' _ _ _ _ ri rx => (S.cup_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr
      (a.to h' _ _ _ _ ((S.cdn_rel (S.cod_res (K.trans h' hq) I) (S.cod_res h' I₁) _ _).mpr ri)
        ((S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr rx)),
    fun {_} h' _ _ _ _ ri ry => (S.cup_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr
      (a.inv h' _ _ _ _ ((S.cdn_rel (S.cod_res (K.trans h' hq) I) (S.cod_res h' I₁) _ _).mpr ri)
        ((S.cdn_rel ((S.B.C.S _).codeEq_refl _) ((S.B.C.S _).codeEq_refl _) _ _).mpr ry))⟩

/-! ## The comparison of the indexed W-types -/

/-- **The comparison of the indexed W-types of a step**: the family of the model above of the W-type of a signature
of the model below is isomorphic to the W-type of the model above of the signature of the model above. -/
structure WHyp (S : StepBase.{v, w} Goal K n) : Type (max v (w + 1)) where
  w : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (Z : WSig S.T.C p ℓI ℓA ℓB),
    FamIso S.B.C (S.famB (S.T.w.w lv Z)) (S.B.w.w lv (S.sigB Z))
  w_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {Z : WSig S.T.C p ℓI ℓA ℓB} {Z₁ : WSig S.T.C q ℓI ℓA ℓB}, WSig.Along h Z Z₁ →
    FamIso.Along h (w lv Z) (w lv Z₁)

end StepBase

end SheafModel
