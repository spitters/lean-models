/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFamily
import SheafModel.PresheafAccessible

/-!
# Accessibility as a proposition in the sheaf model

The stagewise inductive predicate `KAcc` is not closed under covers for a general topology, and its closure under
covers has no introduction rule in general. The proposition of accessibility of the sheaf model is therefore the
*least* family of closed sieves that is closed under the rule of accessibility, defined impredicatively. There is no
condition on the topology.

The first part holds over every Kripke core on a preorder with a topology.

* `AccAdm C R P`: the family `P` of properties of the elements of a code at the later stages is *admissible* for the
  Kripke relation `R`: it is monotone along restriction up to the relation of the elements (`mono`), local (`loc`:
  it holds at an element when it holds at its restrictions to a cover) and closed under the rule (`step`: it holds
  at an element when it holds at all its predecessors at all later stages).
* `AccCl C R q h x`: every admissible family holds at `x`. It is admissible (`accCl_adm`), so it is the least
  admissible family.
* `accCl_inv`: the predecessors of an element of `AccCl` are in `AccCl`.
* `AccCl.along_mp`, `AccCl.along_mpr`: `AccCl` is the same for two relations related along an arrow of stages. The
  first needs the extension of an admissible family over the later stage to the earlier one (`AccAdm.extend`), the
  second the restriction (`AccAdm.restrict`).
* `accCl_of_kacc`, `accCl_of_loc_kacc`: `KAcc` and its closure under covers are contained in `AccCl`;
  `kacc_of_accCl`: the converse when `KAcc` is local.

The second part is the sheaf model.

* `accProp R h x`: the closed sieve of the stages where the restriction of `x` is in `AccCl`; `accFam R`: the
  Kripke family of these propositions.
* `glueAccProp X : AccProp (glueCore X)`: introduction, inversion and induction into the propositions.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf Sheaf.Glue

/-! ## The least admissible family, over a Kripke core -/

section Generic

variable {K : BasePreorder.{v}} [Topology K] (C : KripkeCore.{v, w} K)

/-- **An admissible family** for a Kripke relation: monotone along restriction up to the relation of the elements,
local, and closed under the rule of accessibility. -/
structure AccAdm {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (P : ∀ q (h : K.le q p), (C.S q).El (C.resU h A) → Prop) : Prop where
  mono : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (x : (C.S q).El (C.resU h A))
    (x' : (C.S s).El (C.resU (K.trans h' h) A)), P q h x → Related (C.S s) (C.resEl h' x) x' →
    P s (K.trans h' h) x'
  loc : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)),
    Loc q (fun s k => P s (K.trans k h) (resR C h k x)) → P q h x
  step : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)),
    (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
      (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → P s (K.trans h' h) y) → P q h x

/-- **The least admissible family**: accessibility in the sheaf model. -/
def AccCl {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (q : K.P) (h : K.le q p)
    (x : (C.S q).El (C.resU h A)) : Prop :=
  ∀ P : ∀ q (h : K.le q p), (C.S q).El (C.resU h A) → Prop, AccAdm C R P → P q h x

variable {C}

section One

variable {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {R : KripkeRelation C A}

/-- An admissible family respects the relation of the elements of one stage. -/
theorem AccAdm.of_related {P : ∀ q (h : K.le q p), (C.S q).El (C.resU h A) → Prop} (hP : AccAdm C R P)
    {q : K.P} {h : K.le q p} {x x' : (C.S q).El (C.resU h A)} (a : P q h x) (r : Related (C.S q) x x') :
    P q h x' :=
  hP.mono h (K.refl q) x x' a (Related.trans (C.resEl_refl_related x) r)

variable (C R)

/-- The least admissible family is admissible. -/
theorem accCl_adm : AccAdm C R (AccCl C R) where
  mono := fun h h' x x' a r P hP => hP.mono h h' x x' (a P hP) r
  loc := fun h x H P hP => hP.loc h x (Loc.mono (fun _ _ a => a P hP) H)
  step := fun h x H P hP => hP.step h x (fun h' y r => H h' y r P hP)

/-- The family "in `AccCl`, and all predecessors in `AccCl`" is admissible. -/
theorem accCl_inv_adm : AccAdm C R (fun q h x => AccCl C R q h x ∧
    ∀ s (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
      (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → AccCl C R s (K.trans h' h) y) where
  mono := fun {q s} h h' x x' a r => by
    refine ⟨(accCl_adm C R).mono h h' x x' a.1 r, fun t h'' y ry => ?_⟩
    refine a.2 t (K.trans h'' h') y ((C.S t).cast (R.congr C _ (Related.refl y) ?_) ry)
    exact Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (C.resEl_related h'' (Related.symm r))
        (Related.trans (C.resEl_trans_related h' h'' x) (Related.cast _ _)))
  loc := fun {q} h x H => by
    refine ⟨(accCl_adm C R).loc h x (Loc.mono (fun _ _ a => a.1) H), fun s h' y r => ?_⟩
    refine (accCl_adm C R).loc (K.trans h' h) y (Loc.mono (fun t kt a => ?_) (Loc.res H s h'))
    refine a.2 t (K.refl t) (resR C (K.trans h' h) kt y) ((C.S t).cast ?_ (C.resEl kt r))
    exact R.coh (K.trans h' h) kt y (resR C h h' x) _ _ (Related.cast _ _)
      (Related.trans (resEl_resR C h h' kt x) (Related.symm (resR_refl C _ _)))
  step := fun {q} h x H =>
    ⟨(accCl_adm C R).step h x (fun h' y r => (H h' y r).1), fun _ h' y r => (H h' y r).1⟩

variable {C R}

/-- **Inversion**: the predecessors of an element of the least admissible family are in it. -/
theorem accCl_inv {q : K.P} {h : K.le q p} {x : (C.S q).El (C.resU h A)} (a : AccCl C R q h x) {s : K.P}
    (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A))
    (r : (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x))) : AccCl C R s (K.trans h' h) y :=
  (a _ (accCl_inv_adm C R)).2 s h' y r

end One

/-! ### Two relations related along an arrow of stages -/

section Along

variable {p q : K.P} {h : K.le q p} {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {R : KripkeRelation C A}
  {R₁ : KripkeRelation C A₁}

/-- **The extension of an admissible family** over the later stage `q` to the stage `p`: it holds at an element of
a stage `t` below `p` when the family holds at every element related to a restriction of it to a stage below `t`
and `q`. -/
theorem AccAdm.extend (hA : CodeAlong C h A A₁) (hR : RelationAlong C h R R₁)
    {P₁ : ∀ s (k : K.le s q), (C.S s).El (C.resU k A₁) → Prop} (hP : AccAdm C R₁ P₁) :
    AccAdm C R (fun t _ y => ∀ u (ku : K.le u t) (kq : K.le u q) (y₁ : (C.S u).El (C.resU kq A₁)),
      Related (C.S u) (C.resEl ku y) y₁ → P₁ u kq y₁) where
  mono := fun {t t'} kp h' y y' a r u ku kq y₁ ry =>
    a u (K.trans ku h') kq y₁ (Related.trans (Related.symm (C.resEl_trans_related h' ku y))
      (Related.trans (C.resEl_related ku r) ry))
  loc := fun {t} kp y H u ku kq y₁ ry => by
    refine hP.loc kq y₁ (Loc.mono (fun w kw a => ?_) (Loc.res H u ku))
    refine a w (K.refl w) (K.trans kw kq) (resR C kq kw y₁) ?_
    exact Related.trans (C.resEl_refl_related _) (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (Related.symm (C.resEl_trans_related ku kw y))
        (Related.trans (C.resEl_related kw ry) (Related.cast _ _))))
  step := fun {t} kp y H u ku kq y₁ ry => by
    refine hP.step kq y₁ fun {w} kw z₁ r₁ => ?_
    have e := (C.S w).codeEq_equiv ℓ |>.symm (hA.at (K.trans kw kq))
    have rz : Related (C.S w) ((C.S w).cast e z₁) z₁ := Related.symm (Related.cast e z₁)
    have rx : Related (C.S w) (resR C kp (K.trans kw ku) y) (resR C kq kw y₁) :=
      Related.trans (Related.symm (Related.cast _ _))
        (Related.trans (Related.symm (C.resEl_trans_related ku kw y))
          (Related.trans (C.resEl_related kw ry) (Related.cast _ _)))
    exact H (K.trans kw ku) ((C.S w).cast e z₁)
      ((C.S w).cast ((C.S w).codeEq_equiv 0 |>.symm
        (hR (K.trans kw kq) ((C.S w).cast e z₁) (resR C kp (K.trans kw ku) y) z₁ (resR C kq kw y₁) rz rx)) r₁)
      w (K.refl w) (K.trans kw kq) z₁ (Related.trans (C.resEl_refl_related _) rz)

/-- **The restriction of an admissible family** over the stage `p` to the later stage `q`: it holds at an element
when the family holds at every element related to it. -/
theorem AccAdm.restrict (hA : CodeAlong C h A A₁) (hR : RelationAlong C h R R₁)
    {P : ∀ s (k : K.le s p), (C.S s).El (C.resU k A) → Prop} (hP : AccAdm C R P) :
    AccAdm C R₁ (fun t kq y₁ => ∀ y : (C.S t).El (C.resU (K.trans kq h) A), Related (C.S t) y y₁ →
      P t (K.trans kq h) y) where
  mono := fun {t t'} kq h' y₁ y₁' a r y' ry' => by
    have e := (C.S t).codeEq_equiv ℓ |>.symm (hA.at kq)
    refine hP.mono (K.trans kq h) h' ((C.S t).cast e y₁) y' (a _ (Related.symm (Related.cast e y₁))) ?_
    exact Related.trans (C.resEl_related h' (Related.symm (Related.cast e y₁)))
      (Related.trans r (Related.symm ry'))
  loc := fun {t} kq y₁ H y ry =>
    hP.loc (K.trans kq h) y (Loc.mono (fun s k a => a _ (resR_congr C k ry)) H)
  step := fun {t} kq y₁ H y ry => by
    refine hP.step (K.trans kq h) y fun {s} h' z r => ?_
    have e := hA.at (K.trans h' kq)
    exact H h' ((C.S s).cast e z)
      ((C.S s).cast (hR (K.trans h' kq) z (resR C (K.trans kq h) h' y) ((C.S s).cast e z) (resR C kq h' y₁)
        (Related.cast e z) (resR_congr C h' ry)) r)
      z (Related.cast e z)

/-- Accessibility for a relation gives accessibility for a relation related to it along an arrow of stages. -/
theorem AccCl.along_mp (hA : CodeAlong C h A A₁) (hR : RelationAlong C h R R₁) {s : K.P} {k : K.le s p}
    {x : (C.S s).El (C.resU k A)} (a : AccCl C R s k x) (h' : K.le s q) (x₁ : (C.S s).El (C.resU h' A₁))
    (r : Related (C.S s) x x₁) : AccCl C R₁ s h' x₁ :=
  fun _ hP => a _ (hP.extend hA hR) s (K.refl s) h' x₁ (Related.trans (C.resEl_refl_related x) r)

/-- Accessibility for a relation related to a relation along an arrow of stages gives accessibility for it. -/
theorem AccCl.along_mpr (hA : CodeAlong C h A A₁) (hR : RelationAlong C h R R₁) {s : K.P} {h' : K.le s q}
    {x₁ : (C.S s).El (C.resU h' A₁)} (a : AccCl C R₁ s h' x₁) (x : (C.S s).El (C.resU (K.trans h' h) A))
    (r : Related (C.S s) x x₁) : AccCl C R s (K.trans h' h) x :=
  fun _ hP => a _ (hP.restrict hA hR) x r

end Along

/-! ### Comparison with the stagewise inductive predicate -/

section Compare

variable {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {R : KripkeRelation C A}

/-- **Stagewise accessibility is contained in the least admissible family.** -/
theorem accCl_of_kacc {q : K.P} {h : K.le q p} {x : (C.S q).El (C.resU h A)} (a : KAcc C R h x) :
    AccCl C R q h x := by
  induction a with
  | intro h x _ IH => exact (accCl_adm C R).step h x IH

/-- **The closure of stagewise accessibility under covers is contained in the least admissible family.** -/
theorem accCl_of_loc_kacc {q : K.P} {h : K.le q p} {x : (C.S q).El (C.resU h A)}
    (H : Loc q (fun _ k => KAcc C R (K.trans k h) (resR C h k x))) : AccCl C R q h x :=
  (accCl_adm C R).loc h x (Loc.mono (fun _ _ a => accCl_of_kacc a) H)

/-- Stagewise accessibility is admissible when it is local. -/
theorem kacc_adm
    (hloc : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)),
      Loc q (fun _ k => KAcc C R (K.trans k h) (resR C h k x)) → KAcc C R h x) :
    AccAdm C R (fun _ h x => KAcc C R h x) where
  mono := fun _ h' _ x' a r => a.mono h' x' r
  loc := fun h x H => hloc h x H
  step := fun h x H => KAcc.intro h x H

/-- **If stagewise accessibility is local, it is the least admissible family.** -/
theorem kacc_of_accCl
    (hloc : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)),
      Loc q (fun _ k => KAcc C R (K.trans k h) (resR C h k x)) → KAcc C R h x)
    {q : K.P} {h : K.le q p} {x : (C.S q).El (C.resU h A)} (a : AccCl C R q h x) : KAcc C R h x :=
  a _ (kacc_adm hloc)

/-- If stagewise accessibility is local, it coincides with the least admissible family. -/
theorem kacc_iff_accCl
    (hloc : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)),
      Loc q (fun _ k => KAcc C R (K.trans k h) (resR C h k x)) → KAcc C R h x)
    {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)) : KAcc C R h x ↔ AccCl C R q h x :=
  ⟨accCl_of_kacc, kacc_of_accCl hloc⟩

end Compare

end Generic

/-! ## The sheaf model -/

section Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

section Fam

variable {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A)

/-- **The proposition of accessibility**: the closed sieve of the stages where the restriction of the element is
in the least admissible family. -/
def accProp {q : K.P} (h : K.le q p) (x : GEl (A.code.res h)) : GProp.{v, u} q where
  P := fun s k => AccCl (glueCore X) R s (K.trans k h) (resR (glueCore X) h k x)
  mono := fun _ k H _ kt => (accCl_adm (glueCore X) R).mono (K.trans k h) kt _ _ H
    (resEl_resR (glueCore X) h k kt x)
  closed := fun _ k H => (accCl_adm (glueCore X) R).loc (K.trans k h) _
    (Loc.mono (fun _ kt a => (accCl_adm (glueCore X) R).of_related a
      (Related.symm (resR_resR (glueCore X) h k kt x))) H)

/-- **The family of the propositions of accessibility.** -/
def accFam : KripkeFamily (glueCore X) A 0 where
  fam := fun {_} h x => ⟨(accProp R h x).toCode X, fun _ => ⟨accProp R h x, rfl⟩⟩
  resp := fun {_} h {x y} r => GU.codeEq_of_iff (X := X) ⟨(accProp R h x).toCode X, fun _ => ⟨accProp R h x, rfl⟩⟩
    ⟨(accProp R h y).toCode X, fun _ => ⟨accProp R h y, rfl⟩⟩ fun _ k =>
      ⟨fun a => (accCl_adm (glueCore X) R).of_related a (resR_congr (glueCore X) k (Related.of_eqv r)),
        fun a => (accCl_adm (glueCore X) R).of_related a
          (resR_congr (glueCore X) k (Related.symm (Related.of_eqv r)))⟩
  nat := fun {_ _} h h' x => GU.codeEq_of_iff (X := X)
    (GU.res ⟨(accProp R h x).toCode X, fun _ => ⟨accProp R h x, rfl⟩⟩ h')
    ⟨(accProp R (K.trans h' h) (resR (glueCore X) h h' x)).toCode X, fun _ => ⟨_, rfl⟩⟩ fun _ k =>
      ⟨fun a => (accCl_adm (glueCore X) R).of_related a (Related.symm (resR_resR (glueCore X) h h' k x)),
        fun a => (accCl_adm (glueCore X) R).of_related a (resR_resR (glueCore X) h h' k x)⟩

/-- The proposition of accessibility holds at a later stage when the restriction is in the least admissible
family. -/
theorem accFam_holds {q : K.P} (h : K.le q p) (x : GEl (A.code.res h)) (s : K.P) (k : K.le s q) :
    ((accFam R).fam h x).Holds s k ↔ AccCl (glueCore X) R s (K.trans k h) (resR (glueCore X) h k x) :=
  Iff.rfl

/-- An element of the proposition of accessibility gives a member of the least admissible family. -/
theorem accClOfEl {q : K.P} (h : K.le q p) (x : GEl (A.code.res h)) (e : GEl ((accFam R).fam h x).code) :
    AccCl (glueCore X) R q h x :=
  (accCl_adm (glueCore X) R).of_related ((accProp R h x).holds_of_el (X := X) e) (resR_refl (glueCore X) h x)

/-- A member of the least admissible family gives an element of the proposition of accessibility. -/
def elOfAccCl {q : K.P} (h : K.le q p) (x : GEl (A.code.res h)) (a : AccCl (glueCore X) R q h x) :
    GEl ((accFam R).fam h x).code :=
  (accProp R h x).elem (X := X) ((accCl_adm (glueCore X) R).of_related a
    (Related.symm (resR_refl (glueCore X) h x)))

/-- The relation of a restriction to an element of a later stage, as a relation of the raw elements. -/
theorem hrel_of_resEl {q s : K.P} (h : K.le q p) (h' : K.le s q) (x : GEl (A.code.res h))
    (x' : GEl (A.code.res (K.trans h' h)))
    (r : Related ((glueCore X).S s) (A := (A.res h).res h') (B := A.res (K.trans h' h)) (gResEl h' x) x') :
    HRel (A.code.res h).top (A.code.res (K.trans h' h)).top s h' (K.refl s) (rs x.val h') x'.val :=
  (gResEl_hrel h' x).trans ((related_iff (A := (A.res h).res h') (B := A.res (K.trans h' h)) _ _).1 r)

/-- **A family of propositions that is closed under the rule of accessibility is admissible**: the family of the
stages and elements where it holds. -/
theorem holds_adm (M : KripkeFamily (glueCore X) A 0)
    (Hs : ∀ {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)),
      (∀ {s : K.P} (h' : K.le s q) (y : ((glueCore X).S s).El ((glueCore X).resU (K.trans h' h) A)),
        ((glueCore X).S s).El (R.rel (K.trans h' h) y (resR (glueCore X) h h' x)) →
        ((glueCore X).S s).El (M.fam (K.trans h' h) y)) → ((glueCore X).S q).El (M.fam h x)) :
    AccAdm (glueCore X) R (fun q h x => (M.fam h x).Holds q (K.refl q)) where
  mono := fun {q s} h h' x x' a r =>
    (fam_holds M h (K.trans h' h) h' x x' (hrel_of_resEl h h' x x' r)).1
      ((M.fam h x).prop.mono q (K.refl q) a s h')
  loc := fun {q} h x H => (M.fam h x).prop.closed q (K.refl q)
    (Loc.mono (fun _ k a => (fam_holds M h (K.trans k h) k x (resR (glueCore X) h k x)
      (hrel_of_resEl h k x _ (Related.cast _ _))).2 a) H)
  step := fun {_} h x H => GU.holds_of_el _ (Hs h x (fun h' y r => GU.proof _ (H h' y r)))

end Fam

/-- The families of the propositions of accessibility of two relations related along an arrow of stages are
related. -/
theorem accFam_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : GU X p ℓ} {A₁ : GU X q ℓ}
    {R : KripkeRelation (glueCore X) A} {R₁ : KripkeRelation (glueCore X) A₁}
    (hA : CodeAlong (glueCore X) h A A₁) (hR : RelationAlong (glueCore X) h R R₁) :
    FamilyAlong (glueCore X) h (accFam R) (accFam R₁) :=
  fun {_} h' y y₁ ry => GU.codeEq_of_iff (X := X) ((accFam R).fam (K.trans h' h) y) ((accFam R₁).fam h' y₁)
    fun _ k =>
      ⟨fun a => AccCl.along_mp hA hR a (K.trans k h') _ (resR_congr (glueCore X) k ry),
        fun a => AccCl.along_mpr hA hR a _ (resR_congr (glueCore X) k ry)⟩

variable (X)

/-- **Accessibility as a proposition in the sheaf model**, for an arbitrary topology: the least family of closed
sieves closed under the rule, with introduction, inversion and induction into the propositions. -/
def glueAccProp : AccProp (glueCore X) where
  acc := fun _ R => accFam R
  intro := fun {_ _ _} R {_} h x H =>
    elOfAccCl R h x ((accCl_adm (glueCore X) R).step h x (fun h' y r => accClOfEl R _ y (H h' y r)))
  inv := fun {_ _ _} R {_} h x e {_} h' y r => elOfAccCl R _ y (accCl_inv (accClOfEl R h x e) h' y r)
  acc_along := fun {_ _} h {_ _ _ _ _} hA hR => accFam_along h hA hR
  accInd := fun {_ _ _} R M Hs {_} h x e => GU.proof _ (accClOfEl R h x e _ (holds_adm R M Hs))

end Glue

end SheafModel
