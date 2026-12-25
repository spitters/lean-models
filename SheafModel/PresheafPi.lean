/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily
import Sheaf.PresheafUniversePi

/-!
# Dependent products of the presheaf model

The presheaf model over a small preorder has dependent products from every level into every level
(`SheafModel.FullPi`).

* Into the propositions (`pi0`): the product of a family of sieves over a code is the sieve of the stages below which
  every value of the family holds. It is a proposition for a domain of any level.
* Into a positive level (`piT`): the code is the sum of `Sheaf.Tm.codePi` (`piP`), applied to the code and the family
  as terms of the universe over the context `famCtx` of the codes with a family, and of a tag. The elements of `piP`
  correspond to the natural Kripke functions of the library (`Sheaf.ElCode.codePiIso`), and these correspond to the
  `KripkeFunction`s of the core (`toKF`, `ofKF`).
* The tag (`tag`) is the code of the identity of the function `fun x z => z` of `Π (x : A) (z : B x), B x` with
  itself. It has one element up to the relation. The equality of two tags contains the equality of the codes of
  `Π (x : A) (z : B x), B x`, and this gives that the restriction functions of the two codomains commute with the
  relation (`tag_compat`). So two equal product codes have equal codomains at related arguments (`piT_codomain`), and
  related functions have related values for any two families (`appT_related`).

`presheafPi` puts the two cases together by cases on the levels.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf Sheaf.Code TypeTheory
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

/-! ## Lemmas over any Kripke core -/

section Generic

variable {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K)

/-- A code along an arrow is also a code along every composite. -/
theorem codeAlong_res {p q s : K.P} {h : K.le q p} {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (H : CodeAlong C h A A₁) (k : K.le s q) : (C.S s).CodeEq (C.resU (K.trans k h) A) (C.resU k A₁) :=
  (C.S s).codeEq_equiv ℓ |>.trans ((C.S s).codeEq_equiv ℓ |>.symm (C.resU_trans h k A)) (C.resU_congr k H)

/-- Related elements are related along the identity. -/
theorem elAlong_refl {p : K.P} {ℓ : Nat} {A A₁ : (C.S p).U ℓ} {x : (C.S p).El A} {x₁ : (C.S p).El A₁}
    (r : Related (C.S p) x x₁) : ElAlong C (K.refl p) x x₁ :=
  Related.trans (C.resEl_refl_related x) r

/-- Elements related along the identity are related. -/
theorem related_of_elAlong_refl {p : K.P} {ℓ : Nat} {A A₁ : (C.S p).U ℓ} {x : (C.S p).El A}
    {x₁ : (C.S p).El A₁} (r : ElAlong C (K.refl p) x x₁) : Related (C.S p) x x₁ :=
  Related.trans (Related.symm (C.resEl_refl_related x)) r

/-- Elements of equal codes of level `0` are related. -/
theorem related_prop {p : K.P} {A B : (C.S p).U 0} (c : (C.S p).CodeEq A B) (x : (C.S p).El A)
    (y : (C.S p).El B) : Related (C.S p) x y :=
  ⟨c, C.prop_irrel _ _⟩

/-- The value of a restricted family at an element is the value of the family. -/
theorem KripkeFamily.res_at {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (B : KripkeFamily C A ℓ')
    (h : K.le q p) (y : (C.S q).El (C.resU h A)) : (C.S q).CodeEq ((B.res h).at y) (B.fam h y) :=
  B.resp_related _ _ (Related.symm (Related.trans (Related.cast _ _) (Related.cast _ _)))

end Generic

/-! ## Levels -/

/-- A successor is not zero. -/
theorem succ_ne_zero (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

/-- A conditional with two nonzero branches is not zero. -/
theorem ite_ne_zero {c : Prop} (d : Decidable c) {x y : Nat} (hx : c → x ≠ 0) (hy : ¬ c → y ≠ 0) :
    @ite Nat c d x y ≠ 0 := by
  cases d with
  | isFalse h => exact hy h
  | isTrue h => exact hx h

/-- The level of a product into a positive level is positive. -/
theorem imax_succ_ne_zero (ℓ n : Nat) : imax ℓ (n + 1) ≠ 0 :=
  ite_ne_zero _ (fun h => absurd h (succ_ne_zero n))
    (fun _ => ite_ne_zero _ (fun _ => succ_ne_zero n) (fun hc e => hc (e ▸ Nat.zero_le _)))

namespace PresheafModel

/-! ## Products into the propositions -/

section Zero

variable {K : BasePreorder.{u + 1}}

/-- A proof that a sieve contains its stage, as an element of its code. -/
def prf {p : K.P} {S : Sieve K p} (H : S.1 p (K.refl p)) : El₁ (sieveCode S) :=
  ⟨⟨⟨⟩, (propCode_rel _ _).mpr H⟩⟩

/-- A sieve whose code has an element contains its stage. -/
theorem holds {p : K.P} {S : Sieve K p} (x : El₁ (sieveCode S)) : S.1 p (K.refl p) :=
  (propCode_rel x.down.1 x.down.1).mp x.down.2

/-- Equal sieves contain their stage together. -/
theorem sieve_iff {p : K.P} {S T : Sieve K p} (c : ((presheafCore K).S p).CodeEq (ℓ := 0) S T) :
    S.1 p (K.refl p) ↔ T.1 p (K.refl p) :=
  (sieveCode_rel (K.refl p) S T).mp c p (K.refl p)

/-- **The product of a family of propositions**: the sieve of the stages below which every value holds. -/
def pi0 {p : K.P} {ℓ : Nat} (A : PU K p ℓ) (B : KripkeFamily (presheafCore K) A 0) : Sieve K p :=
  ⟨fun q h => ∀ (s : K.P) (h' : K.le s q) (y : ((presheafCore K).S s).El ((presheafCore K).resU (K.trans h' h) A)),
      (B.fam (K.trans h' h) y : Sieve K s).1 s (K.refl s),
    fun _ _ _ h'' H s h' y => H s (K.trans h' h'') y⟩

/-- Abstraction. -/
def lam0 {p : K.P} {ℓ : Nat} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A 0}
    (f : KripkeFunction (presheafCore K) A B) : El₁ (sieveCode (pi0 A B)) :=
  prf (S := pi0 A B) (fun _ h' y => holds (f.f h' y))

/-- Application. -/
noncomputable def app0 {p : K.P} {ℓ : Nat} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A 0}
    (F : El₁ (sieveCode (pi0 A B))) : KripkeFunction (presheafCore K) A B where
  f := fun {q} h y => prf (S := B.fam h y) (holds F q h y)
  resp := fun {_} _ {_ _} _ => (presheafCore K).prop_irrel _ _
  nat := fun {_ _} _ _ _ => (presheafCore K).prop_irrel _ _

theorem pi0_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : PU K p ℓ} {A₁ : PU K q ℓ}
    {B : KripkeFamily (presheafCore K) A 0} {B₁ : KripkeFamily (presheafCore K) A₁ 0}
    (HA : CodeAlong (presheafCore K) h A A₁) (HB : FamilyAlong (presheafCore K) h B B₁) :
    CodeAlong (presheafCore K) h (ℓ := 0) (pi0 A B) (pi0 A₁ B₁) :=
  (sieveCode_rel (K.refl q) (Sieve.res h (pi0 A B)) (pi0 A₁ B₁)).mpr fun _ h' =>
    ⟨fun H t h'' y₁ =>
        (sieve_iff (HB (K.trans h'' h')
          (((presheafCore K).S t).cast
            ((((presheafCore K).S t).codeEq_equiv ℓ).symm (codeAlong_res (presheafCore K) HA (K.trans h'' h'))) y₁)
          y₁ (Related.symm (Related.cast _ y₁)))).mp (H t h'' _),
      fun H t h'' y =>
        (sieve_iff (HB (K.trans h'' h') y
          (((presheafCore K).S t).cast (codeAlong_res (presheafCore K) HA (K.trans h'' h')) y)
          (Related.cast _ y))).mpr (H t h'' _)⟩

theorem app0_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : PU K p ℓ} {A₁ : PU K q ℓ}
    {B : KripkeFamily (presheafCore K) A 0} {B₁ : KripkeFamily (presheafCore K) A₁ 0}
    (HB : FamilyAlong (presheafCore K) h B B₁) (F : El₁ (sieveCode (pi0 A B)))
    (F₁ : El₁ (sieveCode (pi0 A₁ B₁))) : FunctionAlong (presheafCore K) h (app0 F) (app0 F₁) :=
  fun h' y y₁ r => related_prop (presheafCore K) (HB h' y y₁ r) _ _

/-- Every value of a family of propositions whose product has an element holds at every later stage. -/
theorem fam_holds {p : K.P} {ℓ : Nat} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A 0}
    (F : El₁ (sieveCode (pi0 A B))) {q : K.P} (h : K.le q p)
    (y : ((presheafCore K).S q).El ((presheafCore K).resU h A)) (t : K.P) (k : K.le t q) :
    (B.fam h y : Sieve K q).1 t k :=
  (sieve_iff (S := Sieve.res k (B.fam h y)) (B.nat h k y)).mpr (holds F t (K.trans k h) _)

/-- The values of two elements of products of propositions are related, for any two families. -/
theorem app0_related {p : K.P} {ℓ : Nat} {A A₁ : PU K p ℓ} {B : KripkeFamily (presheafCore K) A 0}
    {B₁ : KripkeFamily (presheafCore K) A₁ 0} (F : El₁ (sieveCode (pi0 A B)))
    (F₁ : El₁ (sieveCode (pi0 A₁ B₁))) {q : K.P} (h : K.le q p)
    (y : ((presheafCore K).S q).El ((presheafCore K).resU h A))
    (y₁ : ((presheafCore K).S q).El ((presheafCore K).resU h A₁)) :
    Related ((presheafCore K).S q) ((app0 F).f h y) ((app0 F₁).f h y₁) :=
  related_prop (presheafCore K)
    ((sieveCode_rel (K.refl q) (B.fam h y) (B₁.fam h y₁)).mpr fun t k =>
      ⟨fun _ => fam_holds F₁ h y₁ t k, fun _ => fam_holds F h y t _⟩) _ _

end Zero

/-! ## The relations of the decodings of a code with a family -/

section Bridge

variable {K : BasePreorder.{u + 1}} {ℓ ℓ' : Nat}

/-- The restriction relation of the decoding of the code is the relation of elements along the arrow. -/
theorem domR_iff {p q : K.P} {h : K.le q p} {γ : (famCtx (presheafCore K) ℓ ℓ').V p}
    {γ' : (famCtx (presheafCore K) ℓ ℓ').V q} (e : (famCtx (presheafCore K) ℓ ℓ').R h γ γ')
    (x : (ElCode (famDom K ℓ ℓ')).V p γ) (x' : (ElCode (famDom K ℓ ℓ')).V q γ') :
    (ElCode (famDom K ℓ ℓ')).R e x x' ↔ ElAlong (presheafCore K) h (A := γ.1) (A₁ := γ'.1) x x' :=
  ⟨fun H => (elAlong_iff h (A := γ.1) (A₁ := γ'.1) x x').mpr ⟨(famDom K ℓ ℓ').R e, H⟩,
    fun H => ((elAlong_iff h (A := γ.1) (A₁ := γ'.1) x x').mp H).2⟩

/-- The restriction relation of the decoding of the family is the relation of elements along the arrow. -/
theorem codR_iff {p q : K.P} {h : K.le q p}
    {γ : (ext (famCtx (presheafCore K) ℓ ℓ') (ElCode (famDom K ℓ ℓ'))).V p}
    {γ' : (ext (famCtx (presheafCore K) ℓ ℓ') (ElCode (famDom K ℓ ℓ'))).V q}
    (e : (ext (famCtx (presheafCore K) ℓ ℓ') (ElCode (famDom K ℓ ℓ'))).R h γ γ')
    (x : (ElCode (famCod K ℓ ℓ')).V p γ) (x' : (ElCode (famCod K ℓ ℓ')).V q γ') :
    (ElCode (famCod K ℓ ℓ')).R e x x' ↔
      ElAlong (presheafCore K) h (A := γ.1.2.at (C := presheafCore K) γ.2)
        (A₁ := γ'.1.2.at (C := presheafCore K) γ'.2) x x' :=
  ⟨fun H => (elAlong_iff h (A := γ.1.2.at (C := presheafCore K) γ.2)
      (A₁ := γ'.1.2.at (C := presheafCore K) γ'.2) x x').mpr ⟨(famCod K ℓ ℓ').R e, H⟩,
    fun H => ((elAlong_iff h (A := γ.1.2.at (C := presheafCore K) γ.2)
      (A₁ := γ'.1.2.at (C := presheafCore K) γ'.2) x x').mp H).2⟩

/-- The natural Kripke functions of the library over a code with a family. -/
abbrev PiEl {p : K.P} (X : (famCtx (presheafCore K) ℓ ℓ').V p) : Type (u + 1) :=
  Ty.PiV (ElCode (famDom K ℓ ℓ')) (ElCode (famCod K ℓ ℓ')) p X

/-- The value of a natural Kripke function, as an element of the value of the family. -/
abbrev piVal {p : K.P} {X : (famCtx (presheafCore K) ℓ ℓ').V p} (F : PiEl X) {q : K.P} (h : K.le q p)
    (γ' : (famCtx (presheafCore K) ℓ ℓ').V q) (r : (famCtx (presheafCore K) ℓ ℓ').R h X γ')
    (x : ((presheafCore K).S q).El γ'.1) : ((presheafCore K).S q).El (γ'.2.at x) :=
  F.1 q h γ' r x

/-- The values of a natural Kripke function at elements related along an arrow are related along it. -/
theorem piEl_along {p : K.P} {X : (famCtx (presheafCore K) ℓ ℓ').V p} (F : PiEl X) {q s : K.P}
    (h : K.le q p) (h' : K.le s q) {γ' : (famCtx (presheafCore K) ℓ ℓ').V q}
    {γ'' : (famCtx (presheafCore K) ℓ ℓ').V s} (r : (famCtx (presheafCore K) ℓ ℓ').R h X γ')
    (r' : (famCtx (presheafCore K) ℓ ℓ').R h' γ' γ'')
    (r₂ : (famCtx (presheafCore K) ℓ ℓ').R (K.trans h' h) X γ'')
    (x : ((presheafCore K).S q).El γ'.1) (x' : ((presheafCore K).S s).El γ''.1)
    (rx : ElAlong (presheafCore K) h' x x') :
    ElAlong (presheafCore K) h' (A := γ'.2.at x) (A₁ := γ''.2.at x') (piVal F h γ' r x)
      (piVal F (K.trans h' h) γ'' r₂ x') :=
  (codR_iff (edge (A := ElCode (famDom K ℓ ℓ')) (a := x) (a' := x') r' ((domR_iff r' x x').mpr rx)) _ _).mp
    (F.2 q s h h' γ' γ'' r r' x x' ((domR_iff r' x x').mpr rx))

/-- The values of a natural Kripke function at related elements of one stage are related. -/
theorem piEl_related {p : K.P} {X : (famCtx (presheafCore K) ℓ ℓ').V p} (F : PiEl X) {s : K.P}
    (h h₂ : K.le s p) {γ' γ'' : (famCtx (presheafCore K) ℓ ℓ').V s}
    (r : (famCtx (presheafCore K) ℓ ℓ').R h X γ') (r₂ : (famCtx (presheafCore K) ℓ ℓ').R h₂ X γ'')
    (x : ((presheafCore K).S s).El γ'.1) (x' : ((presheafCore K).S s).El γ''.1)
    (rx : Related ((presheafCore K).S s) x x') :
    Related ((presheafCore K).S s) (A := γ'.2.at x) (B := γ''.2.at x') (piVal F h γ' r x) (piVal F h₂ γ'' r₂ x') :=
  related_of_elAlong_refl (presheafCore K)
    (piEl_along F h (K.refl s) r ((famCtx (presheafCore K) ℓ ℓ').R_func r r₂) r₂ x x'
      (elAlong_refl (presheafCore K) rx))

/-- The value of the Kripke function of a natural Kripke function of the library. -/
noncomputable def toKFun {p : K.P} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    (F : PiEl (ℓ := ℓ) (ℓ' := ℓ') (K := K) ⟨A, B⟩) {q : K.P} (h : K.le q p)
    (y : ((presheafCore K).S q).El ((presheafCore K).resU h A)) : ((presheafCore K).S q).El (B.fam h y) :=
  ((presheafCore K).S q).cast (KripkeFamily.res_at (presheafCore K) B h y)
    (piVal F h ((famCtx (presheafCore K) ℓ ℓ').res h ⟨A, B⟩) ((famCtx (presheafCore K) ℓ ℓ').res_R h ⟨A, B⟩) y)

theorem toKFun_related {p : K.P} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    (F : PiEl (ℓ := ℓ) (ℓ' := ℓ') (K := K) ⟨A, B⟩) {q : K.P} (h : K.le q p)
    (y : ((presheafCore K).S q).El ((presheafCore K).resU h A)) :
    Related ((presheafCore K).S q)
      (piVal F h ((famCtx (presheafCore K) ℓ ℓ').res h ⟨A, B⟩) ((famCtx (presheafCore K) ℓ ℓ').res_R h ⟨A, B⟩) y)
      (toKFun F h y) :=
  Related.cast (KripkeFamily.res_at (presheafCore K) B h y) _

/-- **The Kripke function of a natural Kripke function of the library.** -/
noncomputable def toKF {p : K.P} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    (F : PiEl (ℓ := ℓ) (ℓ' := ℓ') (K := K) ⟨A, B⟩) : KripkeFunction (presheafCore K) A B where
  f := fun {_} h y => toKFun F h y
  resp := fun {_} h {y y'} r =>
    Related.hEqv (Related.trans (Related.symm (toKFun_related F h y))
      (Related.trans
        (piEl_related F h h ((famCtx (presheafCore K) ℓ ℓ').res_R h ⟨A, B⟩)
          ((famCtx (presheafCore K) ℓ ℓ').res_R h ⟨A, B⟩) y y' (Related.of_eqv r))
        (toKFun_related F h y'))) _
  nat := fun {_ _} h h' y =>
    Related.hEqv (Related.trans ((presheafCore K).resEl_related h' (Related.symm (toKFun_related F h y)))
      (Related.trans
        (piEl_along F h h' ((famCtx (presheafCore K) ℓ ℓ').res_R h ⟨A, B⟩)
          (resEdge (Γ := famCtx (presheafCore K) ℓ ℓ') h h' ⟨A, B⟩)
          ((famCtx (presheafCore K) ℓ ℓ').res_R (K.trans h' h) ⟨A, B⟩) y (resR (presheafCore K) h h' y)
          (Related.cast ((presheafCore K).resU_trans h h' A) ((presheafCore K).resEl h' y)))
        (toKFun_related F (K.trans h' h) (resR (presheafCore K) h h' y)))) _

/-- The argument of a Kripke function for an element of a code along the arrow. -/
noncomputable abbrev backEl {p q : K.P} {h : K.le q p} {A : PU K p ℓ} {A₁ : PU K q ℓ}
    (HA : CodeAlong (presheafCore K) h A A₁) (x : ((presheafCore K).S q).El A₁) :
    ((presheafCore K).S q).El ((presheafCore K).resU h A) :=
  ((presheafCore K).S q).cast ((((presheafCore K).S q).codeEq_equiv ℓ).symm HA) x

/-- The value of the natural Kripke function of a Kripke function. -/
noncomputable def ofKFun {p : K.P} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    (f : KripkeFunction (presheafCore K) A B) (q : K.P) (h : K.le q p)
    (γ' : (famCtx (presheafCore K) ℓ ℓ').V q) (r : (famCtx (presheafCore K) ℓ ℓ').R h ⟨A, B⟩ γ')
    (x : ((presheafCore K).S q).El γ'.1) : ((presheafCore K).S q).El (γ'.2.at x) :=
  ((presheafCore K).S q).cast
    (r.2 (K.refl q) (backEl r.1 x) (atR (presheafCore K) x)
      (Related.trans (Related.symm (Related.cast _ x)) (Related.cast _ x)))
    (f.f h (backEl r.1 x))

theorem backEl_related {p q : K.P} {h : K.le q p} {A : PU K p ℓ} {A₁ : PU K q ℓ}
    (HA : CodeAlong (presheafCore K) h A A₁) (x : ((presheafCore K).S q).El A₁) :
    Related ((presheafCore K).S q) x (backEl HA x) :=
  Related.cast ((((presheafCore K).S q).codeEq_equiv ℓ).symm HA) x

theorem ofKFun_related {p : K.P} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    (f : KripkeFunction (presheafCore K) A B) (q : K.P) (h : K.le q p)
    (γ' : (famCtx (presheafCore K) ℓ ℓ').V q) (r : (famCtx (presheafCore K) ℓ ℓ').R h ⟨A, B⟩ γ')
    (x : ((presheafCore K).S q).El γ'.1) :
    Related ((presheafCore K).S q) (f.f h (backEl r.1 x)) (ofKFun f q h γ' r x) :=
  Related.cast
    (r.2 (K.refl q) (backEl r.1 x) (atR (presheafCore K) x)
      (Related.trans (Related.symm (Related.cast _ x)) (Related.cast _ x)))
    (f.f h (backEl r.1 x))

theorem ofKFun_nat {p : K.P} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    (f : KripkeFunction (presheafCore K) A B) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (γ' : (famCtx (presheafCore K) ℓ ℓ').V q) (γ'' : (famCtx (presheafCore K) ℓ ℓ').V s)
    (r : (famCtx (presheafCore K) ℓ ℓ').R h ⟨A, B⟩ γ')
    (r₂ : (famCtx (presheafCore K) ℓ ℓ').R (K.trans h' h) ⟨A, B⟩ γ'')
    (x : ((presheafCore K).S q).El γ'.1) (x' : ((presheafCore K).S s).El γ''.1)
    (rx : ElAlong (presheafCore K) h' x x') :
    ElAlong (presheafCore K) h' (ofKFun f q h γ' r x) (ofKFun f s (K.trans h' h) γ'' r₂ x') := by
  have E : Related ((presheafCore K).S s) (resR (presheafCore K) h h' (backEl r.1 x)) (backEl r₂.1 x') :=
    Related.trans
      (Related.symm (Related.cast ((presheafCore K).resU_trans h h' A) ((presheafCore K).resEl h' (backEl r.1 x))))
      (Related.trans ((presheafCore K).resEl_related h' (Related.symm (backEl_related r.1 x)))
        (Related.trans rx (backEl_related r₂.1 x')))
  have N : Related ((presheafCore K).S s) ((presheafCore K).resEl h' (f.f h (backEl r.1 x)))
      (f.f (K.trans h' h) (resR (presheafCore K) h h' (backEl r.1 x))) := ⟨_, f.nat h h' (backEl r.1 x)⟩
  have R : Related ((presheafCore K).S s) (f.f (K.trans h' h) (resR (presheafCore K) h h' (backEl r.1 x)))
      (f.f (K.trans h' h) (backEl r₂.1 x')) := ⟨_, f.resp (K.trans h' h) (Related.eqv E)⟩
  exact Related.trans ((presheafCore K).resEl_related h' (Related.symm (ofKFun_related f q h γ' r x)))
    (Related.trans N (Related.trans R (ofKFun_related f s (K.trans h' h) γ'' r₂ x')))

/-- **The natural Kripke function of the library of a Kripke function.** -/
noncomputable def ofKF {p : K.P} {A : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    (f : KripkeFunction (presheafCore K) A B) : PiEl (ℓ := ℓ) (ℓ' := ℓ') (K := K) ⟨A, B⟩ :=
  ⟨ofKFun f, fun q s h h' γ' γ'' r r'
      (x : ((presheafCore K).S q).El γ'.1) (x' : ((presheafCore K).S s).El γ''.1) rx =>
    (codR_iff (edge (A := ElCode (famDom K ℓ ℓ')) (a := x) (a' := x') r' rx) _ _).mpr
      (ofKFun_nat f h h' γ' γ'' r _ x x' ((domR_iff r' x x').mp rx))⟩

end Bridge

/-! ## Products into a positive level -/

section Positive

variable {K₀ : BasePreorder.{u}} {ℓ ℓ' : Nat}

/-- **The code of the product**, for all levels of the domain and of the family. -/
noncomputable def piP {p : (BasePreorder.lift K₀).P} (A : PU (BasePreorder.lift K₀) p ℓ)
    (B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ') : CodePresheaf (BasePreorder.lift K₀) p :=
  (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')).V p ⟨A, B⟩

/-- The elements of the code are the natural Kripke functions. -/
noncomputable abbrev piIso (K₀ : BasePreorder.{u}) (ℓ ℓ' : Nat) :=
  ElCode.codePiIso (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')

/-- Abstraction. -/
noncomputable def lamP {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    (f : KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B) : El₁ (piP A B) :=
  (piIso K₀ ℓ ℓ').inv p ⟨A, B⟩ (ofKF f)

/-- Application. -/
noncomputable def appP {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} (F : El₁ (piP A B)) :
    KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B :=
  toKF ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ F)

theorem piP_along {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    {A : PU (BasePreorder.lift K₀) p ℓ} {A₁ : PU (BasePreorder.lift K₀) q ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'}
    (HA : CodeAlong (presheafCore (BasePreorder.lift K₀)) h A A₁)
    (HB : FamilyAlong (presheafCore (BasePreorder.lift K₀)) h B B₁) :
    CodePresheaf.Rel h (piP A B) (piP A₁ B₁) :=
  (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')).R
    (γ := ⟨A, B⟩) (γ' := ⟨A₁, B₁⟩) ⟨HA, HB⟩

theorem appP_along {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    {A : PU (BasePreorder.lift K₀) p ℓ} {A₁ : PU (BasePreorder.lift K₀) q ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'}
    (HA : CodeAlong (presheafCore (BasePreorder.lift K₀)) h A A₁)
    (HB : FamilyAlong (presheafCore (BasePreorder.lift K₀)) h B B₁) (F : El₁ (piP A B)) (F₁ : El₁ (piP A₁ B₁))
    (HF : CodeRel ((piP A B).c q h) ((piP A₁ B₁).c q ((BasePreorder.lift K₀).refl q))
      ((piP A B).ρ p q ((BasePreorder.lift K₀).refl p) h F.down.1) F₁.down.1) :
    FunctionAlong (presheafCore (BasePreorder.lift K₀)) h (appP F) (appP F₁) :=
  fun {s} h' y y₁ ry =>
    Related.trans (Related.symm (toKFun_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ F) _ y))
      (Related.trans
        (piEl_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ F) _ _
          ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R _ ⟨A, B⟩)
          ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').R_trans (x := ⟨A, B⟩) (y := ⟨A₁, B₁⟩) ⟨HA, HB⟩
            ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R h' ⟨A₁, B₁⟩)) y y₁ ry)
        (Related.trans
          (related_of_elAlong_refl (presheafCore (BasePreorder.lift K₀))
            ((codR_iff _ _ _).mp
              ((piIso K₀ ℓ ℓ').to_R (γ := ⟨A, B⟩) (γ' := ⟨A₁, B₁⟩) ⟨HA, HB⟩ (x := F) (y := F₁) HF s h'
                ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res h' ⟨A₁, B₁⟩)
                ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R h' ⟨A₁, B₁⟩) y₁)))
          (toKFun_related ((piIso K₀ ℓ ℓ').to q ⟨A₁, B₁⟩ F₁) h' y₁)))

theorem betaP {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    (f : KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B) {q : (BasePreorder.lift K₀).P}
    (h : (BasePreorder.lift K₀).le q p)
    (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A)) :
    ((presheafCore (BasePreorder.lift K₀)).S q).Eqv _ ((appP (lamP f)).f h y) (f.f h y) :=
  Related.eqv (Related.trans
    (Related.symm (toKFun_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ ((piIso K₀ ℓ ℓ').inv p ⟨A, B⟩ (ofKF f))) h y))
    (Related.trans
      (related_of_elAlong_refl (presheafCore (BasePreorder.lift K₀))
        ((codR_iff _ _ _).mp
          ((piIso K₀ ℓ ℓ').to_inv p ⟨A, B⟩ (ofKF f) q h
            ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res h ⟨A, B⟩)
            ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R h ⟨A, B⟩) y)))
      (Related.trans
        (Related.symm (ofKFun_related f q h _ ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R h ⟨A, B⟩) y))
        ⟨_, f.resp h (Related.eqv (Related.symm
          (backEl_related ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R h ⟨A, B⟩).1 y)))⟩)))

theorem extP {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} (F G : El₁ (piP A B))
    (H : ∀ {q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
      (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A)),
      ((presheafCore (BasePreorder.lift K₀)).S q).Eqv _ ((appP F).f h y) ((appP G).f h y)) :
    Eqv₁ (piP A B) F G := by
  have PR : (Ty.pi (ElCode (famDom (BasePreorder.lift K₀) ℓ ℓ')) (ElCode (famCod (BasePreorder.lift K₀) ℓ ℓ'))).R
      ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').R_refl p ⟨A, B⟩)
      ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ F) ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ G) := by
    refine fun s h' γ'' r' (x : ((presheafCore (BasePreorder.lift K₀)).S s).El γ''.1) => ?_
    refine (codR_iff _ _ _).mpr (elAlong_refl (presheafCore (BasePreorder.lift K₀)) ?_)
    have rx : Related ((presheafCore (BasePreorder.lift K₀)).S s) x (backEl r'.1 x) := backEl_related r'.1 x
    exact Related.trans
      (piEl_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ F) _ h' _
        ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R h' ⟨A, B⟩) x (backEl r'.1 x) rx)
      (Related.trans
        (Related.trans (toKFun_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ F) h' (backEl r'.1 x))
          (Related.trans (Related.of_eqv (H h' (backEl r'.1 x)))
            (Related.symm (toKFun_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ G) h' (backEl r'.1 x)))))
        (piEl_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ G) h' h'
          ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res_R h' ⟨A, B⟩) r' (backEl r'.1 x) x
          (Related.symm rx)))
  have I := (piIso K₀ ℓ ℓ').inv_R _ PR
  have iF := (piIso K₀ ℓ ℓ').inv_to p ⟨A, B⟩ F
  have iG := (piIso K₀ ℓ ℓ').inv_to p ⟨A, B⟩ G
  exact ElCode.rel_of_R (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')) _
    ((ElCode _).R_trans ((ElCode _).R_symm iF) ((ElCode _).R_trans I iG))

/-- Related elements of two product codes over equal domains have related values, when the two values of the
families are equal codes. -/
theorem appP_related {p : (BasePreorder.lift K₀).P} {A A₁ : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'} (F : El₁ (piP A B)) (F₁ : El₁ (piP A₁ B₁))
    (HF : CodeRel ((piP A B).c p ((BasePreorder.lift K₀).refl p)) ((piP A₁ B₁).c p ((BasePreorder.lift K₀).refl p))
      F.down.1 F₁.down.1)
    {q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A))
    (y₁ : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A₁))
    (ry : Related ((presheafCore (BasePreorder.lift K₀)).S q) y y₁)
    (cB : ((presheafCore (BasePreorder.lift K₀)).S q).CodeEq (B.fam h y) (B₁.fam h y₁)) :
    Related ((presheafCore (BasePreorder.lift K₀)).S q) ((appP F).f h y) ((appP F₁).f h y₁) := by
  refine Related.trans (Related.symm (toKFun_related ((piIso K₀ ℓ ℓ').to p ⟨A, B⟩ F) h y))
    (Related.trans ?_ (toKFun_related ((piIso K₀ ℓ ℓ').to p ⟨A₁, B₁⟩ F₁) h y₁))
  have cB' : ((presheafCore (BasePreorder.lift K₀)).S q).CodeEq ((B.res h).at y) ((B₁.res h).at y₁) :=
    (((presheafCore (BasePreorder.lift K₀)).S q).codeEq_equiv ℓ').trans
      (KripkeFamily.res_at (presheafCore (BasePreorder.lift K₀)) B h y)
      ((((presheafCore (BasePreorder.lift K₀)).S q).codeEq_equiv ℓ').trans cB
        ((((presheafCore (BasePreorder.lift K₀)).S q).codeEq_equiv ℓ').symm
          (KripkeFamily.res_at (presheafCore (BasePreorder.lift K₀)) B₁ h y₁)))
  refine (related_iff (A := (B.res h).at y) (B := (B₁.res h).at y₁) _ _).mpr ⟨cB', ?_⟩
  let a := famDom (BasePreorder.lift K₀) ℓ ℓ'
  let b := famCod (BasePreorder.lift K₀) ℓ ℓ'
  let Γ := famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ'
  have r : Γ.R h ⟨A, B⟩ (Γ.res h ⟨A, B⟩) := Γ.res_R h ⟨A, B⟩
  have r₁ : Γ.R h ⟨A₁, B₁⟩ (Γ.res h ⟨A₁, B₁⟩) := Γ.res_R h ⟨A₁, B₁⟩
  have dK := kArg_dom a r y
  have dK₁ := kArg_dom a r₁ y₁
  -- the arguments are related
  have ea := a.cd_eq (Γ.R_symm (kEdge r))
  have ea₁ := a.cd_eq (Γ.R_symm (kEdge r₁))
  have ry' := (related_iff (A := (presheafCore (BasePreorder.lift K₀)).resU h A)
    (B := (presheafCore (BasePreorder.lift K₀)).resU h A₁) y y₁).mp ry
  have em := ry'.1.1 q ((BasePreorder.lift K₀).refl q)
  have hA : CodeRel _ _ (kArg a r y).2.2 (kArg a r₁ y₁).2.2 :=
    rel_trans (eq_symm ea) (eq_trans em ea₁) (rel_symm ea (a.rawRes_self (Γ.R_symm (kEdge r)) y.down.2))
      (rel_trans em ea₁ ry'.2 (a.rawRes_self (Γ.R_symm (kEdge r₁)) y₁.down.2))
  have HZ := HF.1 (kArg a r y) (kArg a r₁ y₁) dK dK₁ ⟨⟨rfl, rfl⟩, hA⟩
  -- the values are the restrictions of the values of the codes
  let Z : (ElCode b).V _ _ := ⟨⟨F.down.1.1 _ dK, F.down.1.2.1.down _ _ dK dK dK⟩⟩
  let Z₁ : (ElCode b).V _ _ := ⟨⟨F₁.down.1.1 _ dK₁, F₁.down.1.2.1.down _ _ dK₁ dK₁ dK₁⟩⟩
  have eb := b.cd_eq (kExt a r y)
  have eb₁ := b.cd_eq (kExt a r₁ y₁)
  have R := ElCode.rel_of_R b (kExt a r y) ((ElCode b).res_R (kExt a r y) Z)
  have R₁ := ElCode.rel_of_R b (kExt a r₁ y₁) ((ElCode b).res_R (kExt a r₁ y₁) Z₁)
  have eM := cB'.1 q ((BasePreorder.lift K₀).refl q)
  exact rel_trans (eq_symm eb) (eq_trans eb eM) (rel_symm eb R)
    (rel_trans (eq_trans eb (eq_trans eM (eq_symm eb₁))) eb₁ HZ R₁)

end Positive

/-! ## Presheaves of codes that agree from their own stage -/

section Own

variable {K : BasePreorder.{u + 1}}

/-- Two presheaves of codes at a stage have equal codes at every later stage, and their restriction functions from
the stage itself commute with the relation. -/
def OwnCompat {q : K.P} (F G : CodePresheaf K q) : Prop :=
  (∀ t (k : K.le t q), CodeEq (F.c t k) (G.c t k)) ∧
  (∀ t (k : K.le t q) z z₁, CodeRel (F.c q (K.refl q)) (G.c q (K.refl q)) z z₁ →
    CodeRel (F.c t (K.trans k (K.refl q))) (G.c t (K.trans k (K.refl q)))
      (F.ρ q t (K.refl q) k z) (G.ρ q t (K.refl q) k z₁))

/-- The property passes to equal presheaves of codes. -/
theorem OwnCompat.transfer {q : K.P} {F F' G G' : CodePresheaf K q} (N : CodePresheaf.Rel (K.refl q) F F')
    (N₁ : CodePresheaf.Rel (K.refl q) G G') (H : OwnCompat F G) : OwnCompat F' G' := by
  have C : ∀ t (k : K.le t q), CodeEq (F'.c t k) (G'.c t k) :=
    fun t k => eq_trans (eq_symm (N.1 t k)) (eq_trans (H.1 t k) (N₁.1 t k))
  refine ⟨C, ?_⟩
  intro t k z z₁ r
  have e := N.1 q (K.refl q)
  have e₁ := N₁.1 q (K.refl q)
  have dz : CodeRel (F'.c q (K.refl q)) (F'.c q (K.refl q)) z z := rel_left (C q (K.refl q)) r
  have dz₁ : CodeRel (G'.c q (K.refl q)) (G'.c q (K.refl q)) z₁ z₁ := rel_right (C q (K.refl q)) r
  have w := coeBack_rel _ _ e dz
  have w₁ := coeBack_rel _ _ e₁ dz₁
  have rm : CodeRel (F.c q (K.refl q)) (G.c q (K.refl q)) (coeBack _ _ e z) (coeBack _ _ e₁ z₁) :=
    rel_trans e (eq_trans (C q (K.refl q)) (eq_symm e₁)) w
      (rel_trans (C q (K.refl q)) (eq_symm e₁) r (rel_symm e₁ w₁))
  have s := H.2 t k _ _ rm
  have n := N.2 q t (K.refl q) k _ _ w
  have n₁ := N₁.2 q t (K.refl q) k _ _ w₁
  exact rel_trans (eq_symm (N.1 t k)) (eq_trans (H.1 t k) (N₁.1 t k)) (rel_symm (N.1 t k) n)
    (rel_trans (H.1 t k) (N₁.1 t k) s n₁)

/-- Two values of two families are equal codes when their restrictions to every later stage agree from that
stage. -/
theorem rel_of_ownCompat {p q : K.P} {ℓ ℓ' : Nat} {A A₁ : PU K p ℓ} {B : KripkeFamily (presheafCore K) A ℓ'}
    {B₁ : KripkeFamily (presheafCore K) A₁ ℓ'} (h : K.le q p)
    (y : ((presheafCore K).S q).El ((presheafCore K).resU h A))
    (y₁ : ((presheafCore K).S q).El ((presheafCore K).resU h A₁))
    (H : ∀ s (k : K.le s q), OwnCompat (up (B.fam (K.trans k h) (resR (presheafCore K) h k y)))
      (up (B₁.fam (K.trans k h) (resR (presheafCore K) h k y₁)))) :
    CodePresheaf.Rel (K.refl q) (up (B.fam h y)) (up (B₁.fam h y₁)) := by
  have N : ∀ s (k : K.le s q), CodePresheaf.Rel (K.refl s) (CodePresheaf.res k (up (B.fam h y)))
      (up (B.fam (K.trans k h) (resR (presheafCore K) h k y))) := by
    cases ℓ' <;> exact fun s k => B.nat h k y
  have N₁ : ∀ s (k : K.le s q), CodePresheaf.Rel (K.refl s) (CodePresheaf.res k (up (B₁.fam h y₁)))
      (up (B₁.fam (K.trans k h) (resR (presheafCore K) h k y₁))) := by
    cases ℓ' <;> exact fun s k => B₁.nat h k y₁
  have C : ∀ t (k : K.le t q), CodeEq ((up (B.fam h y)).c t k) ((up (B₁.fam h y₁)).c t k) :=
    fun t k => eq_trans ((N t k).1 t (K.refl t))
      (eq_trans ((H t k).1 t (K.refl t)) (eq_symm ((N₁ t k).1 t (K.refl t))))
  refine ⟨fun s k => C s k, ?_⟩
  intro s t k k'' x x₁ r
  have e := (N s k).1 s (K.refl s)
  have e₁ := (N₁ s k).1 s (K.refl s)
  have w := coe_rel _ _ e (rel_left (C s k) r)
  have w₁ := coe_rel _ _ e₁ (rel_right (C s k) r)
  have rm := rel_trans (eq_symm e) (eq_trans (C s k) e₁) (rel_symm e w) (rel_trans (C s k) e₁ r w₁)
  have s2 := (H s k).2 t k'' _ _ rm
  have n := (N s k).2 s t (K.refl s) k'' _ _ w
  have n₁ := (N₁ s k).2 s t (K.refl s) k'' _ _ w₁
  have et := (N s k).1 t k''
  have et₁ := (N₁ s k).1 t k''
  exact rel_trans et (eq_trans ((H s k).1 t k'') (eq_symm et₁)) n
    (rel_trans ((H s k).1 t k'') (eq_symm et₁) s2 (rel_symm et₁ n₁))

end Own

/-! ## The tag: the code of the identity of `Π (x : A) (z : B x), B x` -/

section Tag

variable {K₀ : BasePreorder.{u}}

/-- The inverse of an isomorphism on terms. -/
def isoInv {Δ : Ctx (BasePreorder.lift K₀)} {X Y : Ty Δ} (i : Ty.Iso X Y) (t : Tm Δ Y) : Tm Δ X where
  V := fun p γ => i.inv p γ (t.V p γ)
  R := fun r => i.inv_R r (t.R r)

/-- A term of the universe weakened by its own decoding. -/
noncomputable abbrev wkCode {Δ : Ctx (BasePreorder.lift K₀)} (c : Tm Δ (Ty.U Δ)) :
    Tm (ext Δ (ElCode c)) (Ty.U (ext Δ (ElCode c))) :=
  c.sub (wk (ElCode c))

/-- The identity function of a code, as an element of the code of the functions. -/
noncomputable def idIn {Δ : Ctx (BasePreorder.lift K₀)} (c : Tm Δ (Ty.U Δ)) :
    Tm Δ (ElCode (Tm.codePi c (wkCode c))) :=
  isoInv (ElCode.codePiIso c (wkCode c)) (Tm.lam (A := ElCode c) (B := ElCode (wkCode c)) (var (ElCode c)))

/-- Equal codes of the functions from a code to itself: the code agrees from its own stage at the two points. -/
theorem inner_compat {Δ : Ctx (BasePreorder.lift K₀)} (c : Tm Δ (Ty.U Δ)) {q : (BasePreorder.lift K₀).P}
    {δ δ₁ : Δ.V q} (EI : (piCode c (wkCode c) δ).eq (piCode c (wkCode c) δ₁)) :
    OwnCompat (c.V q (Δ.res ((BasePreorder.lift K₀).refl q) δ))
      (c.V q (Δ.res ((BasePreorder.lift K₀).refl q) δ₁)) := by
  have C : ∀ t (k : (BasePreorder.lift K₀).le t q),
      CodeEq ((c.V q (Δ.res ((BasePreorder.lift K₀).refl q) δ)).c t k)
        ((c.V q (Δ.res ((BasePreorder.lift K₀).refl q) δ₁)).c t k) := by
    intro t k
    let n : (below2 q).carrier := ⟨(q.down, t.down), ⟨k, K₀.refl q.down⟩⟩
    have e := c.cd_eq (Δ.at2 δ n)
    have e₁ := c.cd_eq (Δ.at2 δ₁ n)
    have m := EI.1.1.2.2.2.1 (sndStage n) (sndStage n) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact eq_trans e (eq_trans m (eq_symm e₁))
  refine ⟨C, ?_⟩
  intro t k z z₁ hz
  let n : (below2 q).carrier := ⟨(q.down, t.down), ⟨k, K₀.refl q.down⟩⟩
  have dz := rel_left (C q ((BasePreorder.lift K₀).refl q)) hz
  have dz₁ := rel_right (C q ((BasePreorder.lift K₀).refl q)) hz
  let m : NCar c δ := ⟨n, ⟨⟨rfl, rfl⟩⟩, z⟩
  let m₁ : NCar c δ₁ := ⟨n, ⟨⟨rfl, rfl⟩⟩, z₁⟩
  have dm : Dn c δ m := ⟨⟨rfl, rfl⟩, dz⟩
  have dm₁ : Dn c δ₁ m₁ := ⟨⟨rfl, rfl⟩, dz₁⟩
  have hm : (nCode c δ).rel (nCode c δ₁) m m₁ := ⟨⟨rfl, rfl⟩, hz⟩
  let g : FnCar c (wkCode c) δ := fun u _ => u.2.2
  let g₁ : FnCar c (wkCode c) δ₁ := fun u _ => u.2.2
  have dg : (fnCode c (wkCode c) δ).rel (fnCode c (wkCode c) δ) g g := fun _ _ _ _ H => H.2
  have dg₁ : (fnCode c (wkCode c) δ₁).rel (fnCode c (wkCode c) δ₁) g₁ g₁ := fun _ _ _ _ H => H.2
  have Hg : (fnCode c (wkCode c) δ).rel (fnCode c (wkCode c) δ₁) g g₁ := fun _ _ _ _ H => H.2
  have NE := EI.2.2.2.1 g g₁ dg dg₁ Hg
  have ID := NE.2.2.2.1 m m₁ dm dm₁ hm
  have R := (wkCode c).rawRes_R (nEdge c m dm) (x := z) dz
  have R₁ := (wkCode c).rawRes_R (nEdge c m₁ dm₁) (x := z₁) dz₁
  have E := (wkCode c).cd_eq (nEdge c m dm)
  have E₁ := (wkCode c).cd_eq (nEdge c m₁ dm₁)
  exact rel_trans E (eq_trans ID.1 (eq_symm E₁)) R (rel_trans ID.1 (eq_symm E₁) ID.2.1 (rel_symm E₁ R₁))

variable {Γ : Ctx (BasePreorder.lift K₀)} (a : Tm Γ (Ty.U Γ))
  (b : Tm (ext Γ (ElCode a)) (Ty.U (ext Γ (ElCode a))))

/-- The code of `Π (x : A) (z : B x), B x`. -/
noncomputable abbrev tagTy : Tm Γ (Ty.U Γ) := Tm.codePi a (Tm.codePi b (wkCode b))

/-- Equal codes of `Π (x : A) (z : B x), B x` at two points: the values of the family at related elements agree from
their own stage. -/
theorem outer_compat {q : (BasePreorder.lift K₀).P} {γ γ₁ γ'' γ₁'' : Γ.V q}
    (r : Γ.R ((BasePreorder.lift K₀).refl q) γ γ'') (r₁ : Γ.R ((BasePreorder.lift K₀).refl q) γ₁ γ₁'')
    (E : (piCode a (Tm.codePi b (wkCode b)) (Γ.res ((BasePreorder.lift K₀).refl q) γ)).eq
      (piCode a (Tm.codePi b (wkCode b)) (Γ.res ((BasePreorder.lift K₀).refl q) γ₁)))
    (x : (ElCode a).V q γ'') (x₁ : (ElCode a).V q γ₁'')
    (hx : CodeRel (a.cd q γ'') (a.cd q γ₁'') x.down.1 x₁.down.1) :
    OwnCompat (b.V q ⟨γ'', x⟩) (b.V q ⟨γ₁'', x₁⟩) := by
  have dK := kArg_dom a r x
  have dK₁ := kArg_dom a r₁ x₁
  have ea := a.cd_eq (Γ.R_symm (kEdge r))
  have ea₁ := a.cd_eq (Γ.R_symm (kEdge r₁))
  have em := E.1.1.2.2.2.1 (stageOf ((BasePreorder.lift K₀).refl q)) (stageOf ((BasePreorder.lift K₀).refl q))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hA : CodeRel _ _ (kArg a r x).2.2 (kArg a r₁ x₁).2.2 :=
    rel_trans (eq_symm ea) (eq_trans ea em) (rel_symm ea (a.rawRes_self (Γ.R_symm (kEdge r)) x.down.2))
      (rel_trans (eq_trans ea (eq_trans em (eq_symm ea₁))) ea₁ hx
        (a.rawRes_self (Γ.R_symm (kEdge r₁)) x₁.down.2))
  have EI := E.1.2.2.2.1 (kArg a r x) (kArg a r₁ x₁) dK dK₁ ⟨⟨rfl, rfl⟩, hA⟩
  have I := inner_compat b EI
  exact OwnCompat.transfer
    (b.R ((ext Γ (ElCode a)).R_trans (resReflEdge _) ((ext Γ (ElCode a)).R_trans (resReflEdge _) (kExt a r x))))
    (b.R ((ext Γ (ElCode a)).R_trans (resReflEdge _) ((ext Γ (ElCode a)).R_trans (resReflEdge _) (kExt a r₁ x₁))))
    I

/-- The function `fun x z => z`, as an element of the code. -/
noncomputable def idFun : Tm Γ (ElCode (tagTy a b)) :=
  isoInv (ElCode.codePiIso a (Tm.codePi b (wkCode b)))
    (Tm.lam (A := ElCode a) (B := ElCode (Tm.codePi b (wkCode b))) (idIn b))

/-- **The tag**: the code of the identity of the function `fun x z => z` with itself. It has one element up to the
relation, and its equality at two points contains the equality of the codes of `Π (x : A) (z : B x), B x`. -/
noncomputable def tag : Tm Γ (Ty.U Γ) := Tm.codeId (idFun a b) (idFun a b)

/-- Equal tags at two points: the values of the family at related elements agree from their own stage. -/
theorem tag_compat {q : (BasePreorder.lift K₀).P} {γ γ₁ : Γ.V q}
    (T : CodeEq ((tag a b).cd q γ) ((tag a b).cd q γ₁)) (x : (ElCode a).V q γ) (x₁ : (ElCode a).V q γ₁)
    (hx : CodeRel (a.cd q γ) (a.cd q γ₁) x.down.1 x₁.down.1) :
    OwnCompat (b.V q ⟨γ, x⟩) (b.V q ⟨γ₁, x₁⟩) :=
  outer_compat a b (resReflEdge γ) (resReflEdge γ₁) T.1 x x₁ hx

/-- The tag over the elements of the code of the product. -/
noncomputable abbrev tagW : Tm (ext Γ (ElCode (Tm.codePi a b))) (Ty.U (ext Γ (ElCode (Tm.codePi a b)))) :=
  (tag a b).sub (wk (ElCode (Tm.codePi a b)))

/-- The element of the tag. -/
noncomputable def tagEl {p : (BasePreorder.lift K₀).P} (Y : (ext Γ (ElCode (Tm.codePi a b))).V p) :
    (ElCode (tagW a b)).V p Y :=
  ⟨⟨⟨⟩, ((idFun a b).V p (Γ.res ((BasePreorder.lift K₀).refl p) Y.1)).down.2⟩⟩

/-- Any two elements of the tag are related. -/
theorem tag_unique {p q : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le q p}
    {Y : (ext Γ (ElCode (Tm.codePi a b))).V p} {Y' : (ext Γ (ElCode (Tm.codePi a b))).V q}
    (e : (ext Γ (ElCode (Tm.codePi a b))).R h Y Y') (v : (ElCode (tagW a b)).V p Y)
    (v' : (ElCode (tagW a b)).V q Y') : (ElCode (tagW a b)).R e v v' :=
  ((idFun a b).V q (Γ.res h Y.1)).down.2

end Tag

/-! ## Products into a positive level, with the tag -/

section Tagged

variable {K₀ : BasePreorder.{u}} {ℓ ℓ' : Nat}

/-- The code of the product with its tag, as a term of the universe over the codes with a family. -/
noncomputable abbrev piTm (K₀ : BasePreorder.{u}) (ℓ ℓ' : Nat) :
    Tm (famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ') (Ty.U (famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ')) :=
  Tm.codeSigma (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ'))
    (tagW (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ'))

/-- The elements of the tagged code are the pairs of an element of the code of the product and an element of the
tag. -/
noncomputable abbrev sIso (K₀ : BasePreorder.{u}) (ℓ ℓ' : Nat) :=
  ElCode.codeSigmaIso (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ'))
    (tagW (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ'))

/-- **The code of the product into a positive level**: the code of the natural Kripke functions with the tag, whose
equality records the restriction functions of the codomain. -/
noncomputable def piT {p : (BasePreorder.lift K₀).P} (A : PU (BasePreorder.lift K₀) p ℓ)
    (B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ') : CodePresheaf (BasePreorder.lift K₀) p :=
  (piTm K₀ ℓ ℓ').V p ⟨A, B⟩

/-- The pair of the code of a Kripke function and the element of the tag. -/
noncomputable def pairT {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    (f : KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B) :
    (Ty.sigma (ElCode (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')))
      (ElCode (tagW (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')))).V p ⟨A, B⟩ :=
  Sigma.mk (lamP f)
    (tagEl (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ') ⟨⟨A, B⟩, lamP f⟩)

/-- Abstraction. -/
noncomputable def lamT {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    (f : KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B) : El₁ (piT A B) :=
  (sIso K₀ ℓ ℓ').inv p ⟨A, B⟩ (pairT f)

/-- The element of the code of the natural Kripke functions of an element of the tagged code. -/
noncomputable def fstT {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} (F : El₁ (piT A B)) : El₁ (piP A B) :=
  ((sIso K₀ ℓ ℓ').to p ⟨A, B⟩ F).1

/-- Application. -/
noncomputable def appT {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} (F : El₁ (piT A B)) :
    KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B :=
  appP (fstT F)

theorem piT_along {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    {A : PU (BasePreorder.lift K₀) p ℓ} {A₁ : PU (BasePreorder.lift K₀) q ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'}
    (HA : CodeAlong (presheafCore (BasePreorder.lift K₀)) h A A₁)
    (HB : FamilyAlong (presheafCore (BasePreorder.lift K₀)) h B B₁) :
    CodePresheaf.Rel h (piT A B) (piT A₁ B₁) :=
  (piTm K₀ ℓ ℓ').R (γ := ⟨A, B⟩) (γ' := ⟨A₁, B₁⟩) ⟨HA, HB⟩

theorem appT_along {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    {A : PU (BasePreorder.lift K₀) p ℓ} {A₁ : PU (BasePreorder.lift K₀) q ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'}
    (HA : CodeAlong (presheafCore (BasePreorder.lift K₀)) h A A₁)
    (HB : FamilyAlong (presheafCore (BasePreorder.lift K₀)) h B B₁) (F : El₁ (piT A B)) (F₁ : El₁ (piT A₁ B₁))
    (HF : CodeRel ((piT A B).c q h) ((piT A₁ B₁).c q ((BasePreorder.lift K₀).refl q))
      ((piT A B).ρ p q ((BasePreorder.lift K₀).refl p) h F.down.1) F₁.down.1) :
    FunctionAlong (presheafCore (BasePreorder.lift K₀)) h (appT F) (appT F₁) :=
  appP_along h HA HB (fstT F) (fstT F₁)
    ((sIso K₀ ℓ ℓ').to_R (γ := ⟨A, B⟩) (γ' := ⟨A₁, B₁⟩) ⟨HA, HB⟩ (x := F) (y := F₁) HF).fst

/-- Application respects the relation of the functions. -/
theorem appP_congr {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} (F G : El₁ (piP A B))
    (H : Eqv₁ (piP A B) F G) {q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A)) :
    ((presheafCore (BasePreorder.lift K₀)).S q).Eqv _ ((appP F).f h y) ((appP G).f h y) :=
  Related.eqv (appP_related F G H h y y (Related.refl y)
    (((presheafCore (BasePreorder.lift K₀)).S q).codeEq_refl _))

theorem betaT {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    (f : KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B) {q : (BasePreorder.lift K₀).P}
    (h : (BasePreorder.lift K₀).le q p)
    (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A)) :
    ((presheafCore (BasePreorder.lift K₀)).S q).Eqv _ ((appT (lamT f)).f h y) (f.f h y) :=
  ((presheafCore (BasePreorder.lift K₀)).S q).eqv_trans
    (appP_congr (fstT (lamT f)) (lamP f)
      (ElCode.rel_of_R (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')) _
        ((sIso K₀ ℓ ℓ').to_inv p ⟨A, B⟩ (pairT f)).fst) h y)
    (betaP f h y)

theorem extT {p : (BasePreorder.lift K₀).P} {A : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} (F G : El₁ (piT A B))
    (H : ∀ {q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
      (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A)),
      ((presheafCore (BasePreorder.lift K₀)).S q).Eqv _ ((appT F).f h y) ((appT G).f h y)) :
    Eqv₁ (piT A B) F G := by
  have e1 : Eqv₁ (piP A B) (fstT F) (fstT G) := extP (fstT F) (fstT G) H
  have S : (Ty.sigma (ElCode (Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')))
      (ElCode (tagW (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')))).R
      ((famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').R_refl p ⟨A, B⟩)
      ((sIso K₀ ℓ ℓ').to p ⟨A, B⟩ F) ((sIso K₀ ℓ ℓ').to p ⟨A, B⟩ G) :=
    ⟨ElCode.R_of_rel _ _ e1, tag_unique _ _ _ _ _⟩
  have I := (sIso K₀ ℓ ℓ').inv_R _ S
  have iF := (sIso K₀ ℓ ℓ').inv_to p ⟨A, B⟩ F
  have iG := (sIso K₀ ℓ ℓ').inv_to p ⟨A, B⟩ G
  exact ElCode.rel_of_R (piTm K₀ ℓ ℓ') _ ((ElCode _).R_trans ((ElCode _).R_symm iF) ((ElCode _).R_trans I iG))

/-- Two equal tagged codes with related elements: the values of the two families at related elements agree from
their own stage. -/
theorem piT_ownCompat {p : (BasePreorder.lift K₀).P} {A A₁ : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'} (F : El₁ (piT A B)) (F₁ : El₁ (piT A₁ B₁))
    (c : CodePresheaf.Rel ((BasePreorder.lift K₀).refl p) (piT A B) (piT A₁ B₁))
    (HF : CodeRel ((piT A B).c p ((BasePreorder.lift K₀).refl p)) ((piT A₁ B₁).c p ((BasePreorder.lift K₀).refl p))
      F.down.1 F₁.down.1)
    {q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A))
    (y₁ : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A₁))
    (ry : Related ((presheafCore (BasePreorder.lift K₀)).S q) y y₁) :
    OwnCompat (up (B.fam h y)) (up (B₁.fam h y₁)) := by
  have cq := c.1 q h
  have rq := c.2 p q ((BasePreorder.lift K₀).refl p) h F.down.1 F₁.down.1 HF
  let P := Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')
  let Γ := famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ'
  have e0 : CodeEq (P.cd q (Γ.res h ⟨A, B⟩)) (P.cd q (Γ.res h ⟨A₁, B₁⟩)) := cq.1
  have r0 : CodeRel (P.cd q (Γ.res h ⟨A, B⟩)) (P.cd q (Γ.res h ⟨A₁, B₁⟩)) _ _ := rq.1
  have T := cq.2.2.2.1 _ _ (rel_left e0 r0) (rel_right e0 r0) r0
  have hy := ((related_iff (A := (presheafCore (BasePreorder.lift K₀)).resU h A)
    (B := (presheafCore (BasePreorder.lift K₀)).resU h A₁) y y₁).mp ry).2
  have O := tag_compat (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')
    (γ := (famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res h ⟨A, B⟩)
    (γ₁ := (famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ').res h ⟨A₁, B₁⟩) T y y₁ hy
  exact OwnCompat.transfer (KripkeFamily.res_at (presheafCore (BasePreorder.lift K₀)) B h y)
    (KripkeFamily.res_at (presheafCore (BasePreorder.lift K₀)) B₁ h y₁) O

/-- Two equal tagged codes with related elements: the values of the two families at related elements are equal
codes. -/
theorem piT_codomain {p : (BasePreorder.lift K₀).P} {A A₁ : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'} (F : El₁ (piT A B)) (F₁ : El₁ (piT A₁ B₁))
    (c : CodePresheaf.Rel ((BasePreorder.lift K₀).refl p) (piT A B) (piT A₁ B₁))
    (HF : CodeRel ((piT A B).c p ((BasePreorder.lift K₀).refl p)) ((piT A₁ B₁).c p ((BasePreorder.lift K₀).refl p))
      F.down.1 F₁.down.1)
    {q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A))
    (y₁ : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A₁))
    (ry : Related ((presheafCore (BasePreorder.lift K₀)).S q) y y₁) :
    ((presheafCore (BasePreorder.lift K₀)).S q).CodeEq (B.fam h y) (B₁.fam h y₁) :=
  rel_of_ownCompat h y y₁ fun _ k =>
    piT_ownCompat F F₁ c HF ((BasePreorder.lift K₀).trans k h) _ _
      (Related.trans (Related.symm (Related.cast _ _))
        (Related.trans ((presheafCore (BasePreorder.lift K₀)).resEl_related k ry) (Related.cast _ _)))

/-- **Related functions over any two families have related values.** -/
theorem appT_related {p : (BasePreorder.lift K₀).P} {A A₁ : PU (BasePreorder.lift K₀) p ℓ}
    {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'}
    {B₁ : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A₁ ℓ'} (F : El₁ (piT A B)) (F₁ : El₁ (piT A₁ B₁))
    (c : CodePresheaf.Rel ((BasePreorder.lift K₀).refl p) (piT A B) (piT A₁ B₁))
    (HF : CodeRel ((piT A B).c p ((BasePreorder.lift K₀).refl p)) ((piT A₁ B₁).c p ((BasePreorder.lift K₀).refl p))
      F.down.1 F₁.down.1)
    {q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    (y : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A))
    (y₁ : ((presheafCore (BasePreorder.lift K₀)).S q).El ((presheafCore (BasePreorder.lift K₀)).resU h A₁))
    (ry : Related ((presheafCore (BasePreorder.lift K₀)).S q) y y₁) :
    Related ((presheafCore (BasePreorder.lift K₀)).S q) ((appT F).f h y) ((appT F₁).f h y₁) := by
  let P := Tm.codePi (famDom (BasePreorder.lift K₀) ℓ ℓ') (famCod (BasePreorder.lift K₀) ℓ ℓ')
  let Γ := famCtx (presheafCore (BasePreorder.lift K₀)) ℓ ℓ'
  have e := P.cd_eq (resReflEdge (Γ := Γ) ⟨A, B⟩)
  have e₁ := P.cd_eq (resReflEdge (Γ := Γ) ⟨A₁, B₁⟩)
  have M : CodeEq (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A, B⟩))
      (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A₁, B₁⟩)) := (c.1 p ((BasePreorder.lift K₀).refl p)).1
  have H1 : CodeRel (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A, B⟩))
      (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A₁, B₁⟩)) F.down.1.1 F₁.down.1.1 := HF.1
  have d : CodeRel (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A, B⟩))
      (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A, B⟩)) F.down.1.1 F.down.1.1 := F.down.2.1
  have d₁ : CodeRel (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A₁, B₁⟩))
      (P.cd p (Γ.res ((BasePreorder.lift K₀).refl p) ⟨A₁, B₁⟩)) F₁.down.1.1 F₁.down.1.1 := F₁.down.2.1
  have HF' : CodeRel ((piP A B).c p ((BasePreorder.lift K₀).refl p))
      ((piP A₁ B₁).c p ((BasePreorder.lift K₀).refl p)) (fstT F).down.1 (fstT F₁).down.1 :=
    rel_trans (eq_symm e) (eq_trans M e₁)
      (rel_symm e (P.rawRes_self (resReflEdge (Γ := Γ) ⟨A, B⟩) d))
      (rel_trans M e₁ H1 (P.rawRes_self (resReflEdge (Γ := Γ) ⟨A₁, B₁⟩) d₁))
  exact appP_related (fstT F) (fstT F₁) HF' h y y₁ ry (piT_codomain F F₁ c HF h y y₁ ry)

end Tagged

/-! ## All levels -/

section All

variable {K₀ : BasePreorder.{u}}

/-- The code of the product at every level: a sieve at level `0`, the code of the natural Kripke functions at a
positive level. -/
noncomputable def piCode {p : (BasePreorder.lift K₀).P} : {ℓ ℓ' ℓ'' : Nat} → ℓ'' = imax ℓ ℓ' →
    (A : PU (BasePreorder.lift K₀) p ℓ) → KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ' →
    PU (BasePreorder.lift K₀) p ℓ''
  | _, 0, 0, _, A, B => pi0 A B
  | _, 0, _ + 1, e, _, _ => absurd e (succ_ne_zero _)
  | ℓ, n + 1, 0, e, _, _ => absurd e.symm (imax_succ_ne_zero ℓ n)
  | _, _ + 1, _ + 1, _, A, B => piT A B

/-- Abstraction at every level. -/
noncomputable def piLam {p : (BasePreorder.lift K₀).P} : {ℓ ℓ' ℓ'' : Nat} → (e : ℓ'' = imax ℓ ℓ') →
    {A : PU (BasePreorder.lift K₀) p ℓ} → {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} →
    KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B → El₁ (up (piCode e A B))
  | _, 0, 0, _, _, _, f => lam0 f
  | _, 0, _ + 1, e, _, _, _ => absurd e (succ_ne_zero _)
  | ℓ, n + 1, 0, e, _, _, _ => absurd e.symm (imax_succ_ne_zero ℓ n)
  | _, _ + 1, _ + 1, _, _, _, f => lamT f

/-- Application at every level. -/
noncomputable def piApp {p : (BasePreorder.lift K₀).P} : {ℓ ℓ' ℓ'' : Nat} → (e : ℓ'' = imax ℓ ℓ') →
    {A : PU (BasePreorder.lift K₀) p ℓ} → {B : KripkeFamily (presheafCore (BasePreorder.lift K₀)) A ℓ'} →
    El₁ (up (piCode e A B)) → KripkeFunction (presheafCore (BasePreorder.lift K₀)) A B
  | _, 0, 0, _, _, _, F => app0 F
  | _, 0, _ + 1, e, _, _, _ => absurd e (succ_ne_zero _)
  | ℓ, n + 1, 0, e, _, _, _ => absurd e.symm (imax_succ_ne_zero ℓ n)
  | _, _ + 1, _ + 1, _, _, _, F => appT F

end All

end PresheafModel

open PresheafModel

/-- **The dependent products of the presheaf model** over a small preorder: from every level into every level, a
proposition when the family is a family of propositions. -/
noncomputable def presheafPi (K₀ : BasePreorder.{u}) : FullPi (presheafCore (BasePreorder.lift K₀)) where
  pi := fun {_ _ _ _} e A B => piCode e A B
  lam := fun {_ _ _ _} e {_ _} f => piLam e f
  app := fun {_ _ _ _} e {_ _} F => piApp e F
  pi_along := fun {p q} h {ℓ ℓ' ℓ''} e {A A₁ B B₁} HA HB => by
    cases ℓ' with
    | zero =>
      cases ℓ'' with
      | zero => exact pi0_along h HA HB
      | succ m => exact absurd e (succ_ne_zero _)
    | succ n =>
      cases ℓ'' with
      | zero => exact absurd e.symm (imax_succ_ne_zero ℓ n)
      | succ m => exact piT_along h HA HB
  app_along := fun {p q} h {ℓ ℓ' ℓ''} e {A A₁ B B₁} HA HB F F₁ HF => by
    cases ℓ' with
    | zero =>
      cases ℓ'' with
      | zero => exact app0_along h HB F F₁
      | succ m => exact absurd e (succ_ne_zero _)
    | succ n =>
      cases ℓ'' with
      | zero => exact absurd e.symm (imax_succ_ne_zero ℓ n)
      | succ m =>
        exact appT_along h HA HB F F₁ ((elAlong_iff h (ℓ := m + 1) (A := piT A B) (A₁ := piT A₁ B₁) F F₁).mp HF).2
  app_related := fun {p ℓ ℓ' ℓ''} e {A A₁ B B₁} F F₁ HA HF {q} h y y₁ ry => by
    cases ℓ' with
    | zero =>
      cases ℓ'' with
      | zero => exact app0_related F F₁ h y y₁
      | succ m => exact absurd e (succ_ne_zero _)
    | succ n =>
      cases ℓ'' with
      | zero => exact absurd e.symm (imax_succ_ne_zero ℓ n)
      | succ m =>
        have HF' := (related_iff (ℓ := m + 1) (A := piT A B) (B := piT A₁ B₁) F F₁).mp HF
        exact appT_related F F₁ HF'.1 HF'.2 h y y₁ ry
  beta := fun {p ℓ ℓ' ℓ''} e {A B} f {q} h y => by
    cases ℓ' with
    | zero => exact (presheafCore (BasePreorder.lift K₀)).prop_irrel _ _
    | succ n =>
      cases ℓ'' with
      | zero => exact absurd e.symm (imax_succ_ne_zero ℓ n)
      | succ m => exact betaT f h y
  ext := fun {p ℓ ℓ' ℓ''} e {A B} F G H => by
    cases ℓ' with
    | zero =>
      cases ℓ'' with
      | zero => exact (presheafCore (BasePreorder.lift K₀)).prop_irrel _ _
      | succ m => exact absurd e (succ_ne_zero _)
    | succ n =>
      cases ℓ'' with
      | zero => exact absurd e.symm (imax_succ_ne_zero ℓ n)
      | succ m => exact extT F G H

end SheafModel
