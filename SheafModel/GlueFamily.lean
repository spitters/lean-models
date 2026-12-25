/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueCore

/-!
# Families and functions of the sheaf model as families of codes and elements of products

A Kripke family over a code `A` of the sheaf model (`KripkeFamily (glueCore X) A ℓ'`) gives a code at a later stage
for an element of the restricted section. The formers of `Sheaf/Glue` take a family of codes over the *raw* elements
of the code at the stage of `A`, at every later stage, with the coherence `Cd.Coh`.

* `famU B q h x d`: the code of the family at the raw element `x` of the code of `A`, at the stage `q`: the value of
  `B` at the cast of `x` to the member of the section at `q`.
* `fam_eq`: the values of a Kripke family at two stages, at elements that are related below, are equal codes;
  `fam_coh`: the family of codes is coherent; `fam_along`: two families related by `FamilyAlong` have equal codes at
  related raw elements.
* `fun_hrel`: the values of a Kripke function at related elements are related; `funRaw`: a Kripke function as a raw
  element of the product, `funRaw_el`: it is an element; `funOf`: an element of the product as a Kripke function.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-! ## Raw elements and elements of the restricted section -/

section Raw

variable {p : K.P} (A : GCode X p)

/-- The casts of two related raw elements, at two stages, are related. -/
theorem GEl.ofRaw_ofRaw {s t : K.P} (hs : K.le s p) (ht : K.le t p) (kt : K.le t s) {x : Sec.{v, u} A.top.L s hs}
    {x' : Sec.{v, u} A.top.L t ht} (d : Cd.el A.top.code s hs x) (d' : Cd.el A.top.code t ht x')
    (r : Cd.rel A.top.code A.top.code t ht ht (rs x kt) x') :
    HRel (A.res hs).top (A.res ht).top t kt (K.refl t) (rs (GEl.ofRaw A hs x d).val kt)
      (GEl.ofRaw A ht x' d').val :=
  (((GEl.ofRaw_hrel A hs x d).symm.mono t kt).trans ⟨Cd.ok_refl _ A.top.ok _ _, r⟩).trans
    (GEl.ofRaw_hrel A ht x' d')

/-- The cast back of the cast of a raw element is related to it. -/
theorem GEl.raw_ofRaw {q : K.P} (h : K.le q p) {x : Sec.{v, u} A.top.L q h} (d : Cd.el A.top.code q h x) :
    Cd.rel A.top.code A.top.code q h h (GEl.ofRaw A h x d).raw x :=
  ((GEl.raw_hrel (GEl.ofRaw A h x d)).symm.trans (GEl.ofRaw_hrel A h x d).symm).2

/-- The cast of the cast back of an element is related to it. -/
theorem GEl.ofRaw_raw {q : K.P} {h : K.le q p} (y : GEl (A.res h)) :
    HRel (A.res h).top (A.res h).top q (K.refl q) (K.refl q) (GEl.ofRaw A h y.raw y.raw_el).val y.val :=
  (GEl.ofRaw_hrel A h y.raw y.raw_el).symm.trans y.raw_hrel.symm

/-- The casts back of two related elements, at two stages, are related. -/
theorem GEl.raw_raw {s t : K.P} (hs : K.le s p) (ht : K.le t p) (kt : K.le t s) (y : GEl (A.res hs))
    (y' : GEl (A.res ht)) (r : HRel (A.res hs).top (A.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    Cd.rel A.top.code A.top.code t ht ht (rs y.raw kt) y'.raw :=
  (((y.raw_hrel.mono t kt).symm.trans r).trans y'.raw_hrel).2

end Raw

/-! ## Families -/

section Fam

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ}

/-- The elements of the code of `A` at the stage, at every later stage: the domain of the families of codes. -/
abbrev GU.Dom (A : GU X p ℓ) : ∀ q (h : K.le q p), Sec.{v, u} A.code.top.L q h → Prop :=
  fun q h x => Cd.el A.code.top.code q h x

variable (B : KripkeFamily (glueCore X) A ℓ')

/-- The code of a Kripke family at a raw element of the code of `A` at a later stage. -/
def famU (q : K.P) (h : K.le q p) (x : Sec.{v, u} A.code.top.L q h) (d : A.Dom q h x) : UCode X.Bs q :=
  (B.fam h (GEl.ofRaw A.code h x d)).code.top

/-- **The values of a Kripke family at two stages, at elements that are related below, are equal codes.** -/
theorem fam_eq {s t : K.P} (hs : K.le s p) (ht : K.le t p) (kt : K.le t s) (y : GEl (A.code.res hs))
    (y' : GEl (A.code.res ht))
    (r : HRel (A.code.res hs).top (A.code.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    Cd.eq (B.fam hs y).code.top.code (B.fam ht y').code.top.code t kt (K.refl t) := by
  have e1 := (B.fam hs y).code.coh_top kt
  have e2 : Cd.eq ((B.fam hs y).code.sec t kt).code
      (B.fam (K.trans kt hs) (resR (glueCore X) hs kt y)).code.top.code t (K.refl t) (K.refl t) := B.nat hs kt y
  have h1 : HRel ((A.code.res hs).res kt).top (A.code.res ht).top t (K.refl t) (K.refl t)
      (gResEl kt y).val (resR (glueCore X) hs kt y).val :=
    HRel.coe X.am _ (gResEl kt y).el
  have r' : (glueSetoid X t).Eqv (A.res ht) (resR (glueCore X) hs kt y) y' :=
    (h1.symm.trans ((gResEl_hrel kt y).symm.trans r)).2
  exact Cd.eq_trans _ _ _ e1 (Cd.eq_trans _ _ _ e2 (B.resp (K.trans kt hs) r'))

/-- The family of codes of a Kripke family is coherent. -/
theorem fam_coh : Cd.Coh (D := A.Dom) A.code.top.code (fun q h x d => (famU B q h x d).code) :=
  fun _ hs _ d _ kt _ d' r => fam_eq B hs _ kt _ _ (GEl.ofRaw_ofRaw A.code hs _ kt d d' r)

/-- The values of a Kripke family at two stages, at raw elements related below both. -/
theorem fam_eq2 {s s' t : K.P} (hs : K.le s p) (hs' : K.le s' p) (kt : K.le t s) (kt' : K.le t s')
    {x : Sec.{v, u} A.code.top.L s hs} {x' : Sec.{v, u} A.code.top.L s' hs'} (d : A.Dom s hs x)
    (d' : A.Dom s' hs' x')
    (r : Cd.rel A.code.top.code A.code.top.code t (K.trans kt hs) (K.trans kt' hs') (rs x kt) (rs x' kt')) :
    Cd.eq (famU B s hs x d).code (famU B s' hs' x' d').code t kt kt' :=
  Cd.eq_trans _ (famU B t (K.trans kt hs) (rs x kt) (Cd.el_mono _ d t kt)).code _
    (fam_coh B s hs x d t kt (rs x kt) (Cd.el_mono _ d t kt) (Cd.rel_mono _ _ s hs hs x x (Cd.el_rel _ d) t kt))
    (Cd.eq_symm _ _ (fam_coh B s' hs' x' d' t kt' (rs x kt) (Cd.el_mono _ d t kt) (Cd.rel_symm _ _ r)))

/-- The product or sum over a Kripke family is a code of the universe: the four clauses of `Cd.Ok`. -/
theorem fam_ok : A.code.top.code.Ok ∧ (∀ q h x, A.Dom q h x ↔ Cd.el A.code.top.code q h x) ∧
    (∀ q h x d, (famU B q h x d).code.Ok) ∧
    Cd.Coh (D := A.Dom) A.code.top.code (fun q h x d => (famU B q h x d).code) :=
  ⟨A.code.top.ok, fun _ _ _ => Iff.rfl, fun q h x d => (famU B q h x d).ok, fam_coh B⟩

variable {B}

/-- **Two families related by `FamilyAlong` have equal codes at related raw elements.** This is the hypothesis of
the congruences of the formers (`Cd.pi_congr`, `Cd.sigma_congr`, `Cd.w_congr`). -/
theorem fam_along {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {B₁ : KripkeFamily (glueCore X) A₁ ℓ'}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) (H : FamilyAlong (glueCore X) h B B₁) :
    ∀ s (k : K.le s q) x x₁ d d₁,
      Cd.rel A.code.top.code A₁.code.top.code s (K.trans k h) (K.trans k (K.refl q)) x x₁ →
      Cd.eq (famU B s (K.trans k h) x d).code (famU B₁ s k x₁ d₁).code s (K.refl s) (K.refl s) :=
  fun s k x x₁ d d₁ r => H k _ _ ((related_iff (A := A.res (K.trans k h)) (B := A₁.res k) _ _).2
    (((GEl.ofRaw_hrel A.code (K.trans k h) x d).symm.trans ⟨Cd.eq_mono _ _ q h _ E s k, r⟩).trans
      (GEl.ofRaw_hrel A₁.code k x₁ d₁)))

end Fam

/-! ## Functions -/

section Fun

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ} {B : KripkeFamily (glueCore X) A ℓ'}

/-- **The values of a Kripke function at two stages, at elements that are related below, are related.** -/
theorem fun_hrel (f : KripkeFunction (glueCore X) A B) {s t : K.P} (hs : K.le s p) (ht : K.le t p)
    (kt : K.le t s) (y : GEl (A.code.res hs)) (y' : GEl (A.code.res ht))
    (r : HRel (A.code.res hs).top (A.code.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    HRel (B.fam hs y).code.top (B.fam ht y').code.top t kt (K.refl t) (rs (f.f hs y).val kt) (f.f ht y').val := by
  have h1 : HRel ((A.code.res hs).res kt).top (A.code.res ht).top t (K.refl t) (K.refl t)
      (gResEl kt y).val (resR (glueCore X) hs kt y).val :=
    HRel.coe X.am _ (gResEl kt y).el
  have r' : (glueSetoid X t).Eqv (A.res ht) (resR (glueCore X) hs kt y) y' :=
    (h1.symm.trans ((gResEl_hrel kt y).symm.trans r)).2
  have n := (related_iff (A := (B.fam hs y).res kt) (B := B.fam (K.trans kt hs) (resR (glueCore X) hs kt y)) _ _).1
    ⟨_, f.nat hs kt y⟩
  have n' := (related_iff (A := B.fam (K.trans kt hs) (resR (glueCore X) hs kt y)) (B := B.fam ht y') _ _).1
    ⟨_, f.resp (K.trans kt hs) r'⟩
  exact (gResEl_hrel kt (f.f hs y)).trans (n.trans n')

/-- The types of the local values of the product over a Kripke family. -/
abbrev piL (B : KripkeFamily (glueCore X) A ℓ') : ∀ q, K.le q p → Type (max v u) :=
  fun q h => (x : Sec.{v, u} A.code.top.L q h) → (d : A.Dom q h x) → Sec.{v, u} (famU B q h x d).L q (K.refl q)

/-- The code of the product over a Kripke family, at the stage of the family. -/
abbrev piCd (B : KripkeFamily (glueCore X) A ℓ') : Cd X.Bs p (piL B) :=
  .pi A.Dom A.code.top.code (fun q h x d => (famU B q h x d).code)

theorem piCd_ok (B : KripkeFamily (glueCore X) A ℓ') : (piCd B).Ok := fam_ok B

/-- A Kripke function as a raw element of the product. -/
def funRaw (f : KripkeFunction (glueCore X) A B) : Sec.{v, u} (piL B) p (K.refl p) :=
  fun _ k x d => (f.f k (GEl.ofRaw A.code k x d)).val

/-- A Kripke function is an element of the product. -/
theorem funRaw_el (f : KripkeFunction (glueCore X) A B) : Cd.el (piCd B) p (K.refl p) (funRaw f) :=
  fun _ k => ⟨fun x d => (f.f k (GEl.ofRaw A.code k x d)).el,
    fun _ kt _ _ d d' r => (fun_hrel f k _ kt _ _ (GEl.ofRaw_ofRaw A.code k _ kt d d' r)).2⟩

/-- An element of the product as a Kripke function: the value at an element of the restricted section is the cast
of the value at its cast back. -/
def funOf (F : Sec.{v, u} (piL B) p (K.refl p)) (hF : Cd.el (piCd B) p (K.refl p) F) :
    KripkeFunction (glueCore X) A B where
  f := fun {q} h y => (glueSetoid X q).cast (A := B.fam h (GEl.ofRaw A.code h y.raw y.raw_el)) (B := B.fam h y)
    (B.resp h (GEl.ofRaw_raw A.code y).2) ⟨F q h y.raw y.raw_el, (hF q h).1 y.raw y.raw_el⟩
  resp := fun {q} h {y y'} r => by
    refine (hEqv_iff _ _ _).2 (HRel.trans (HRel.symm (HRel.coe X.am _ _)) (HRel.trans ?_ (HRel.coe X.am _ _))).2
    have e := fam_eq B h h (K.refl q) (GEl.ofRaw A.code h y.raw y.raw_el) (GEl.ofRaw A.code h y'.raw y'.raw_el)
      ((GEl.ofRaw_raw A.code y).trans (HRel.trans ⟨Cd.ok_refl _ (A.code.res h).top.ok _ _, r⟩
        (GEl.ofRaw_raw A.code y').symm))
    exact ⟨e, (hF q h).2 q (K.refl q) y.raw y'.raw y.raw_el y'.raw_el
      (GEl.raw_raw A.code h h (K.refl q) y y' ⟨Cd.ok_refl _ (A.code.res h).top.ok _ _, r⟩)⟩
  nat := fun {q s} h h' y => by
    have h1 : HRel ((A.code.res h).res h').top (A.code.res (K.trans h' h)).top s (K.refl s) (K.refl s)
        (gResEl h' y).val (resR (glueCore X) h h' y).val :=
      HRel.coe X.am _ (gResEl h' y).el
    have r0 : HRel (A.code.res h).top (A.code.res (K.trans h' h)).top s h' (K.refl s) (rs y.val h')
        (resR (glueCore X) h h' y).val := (gResEl_hrel h' y).trans h1
    have r1 := GEl.raw_raw A.code h (K.trans h' h) h' y (resR (glueCore X) h h' y) r0
    have e := fam_eq B h (K.trans h' h) h' (GEl.ofRaw A.code h y.raw y.raw_el)
      (GEl.ofRaw A.code (K.trans h' h) (resR (glueCore X) h h' y).raw (resR (glueCore X) h h' y).raw_el)
      (((GEl.ofRaw_raw A.code y).mono s h').trans (r0.trans (GEl.ofRaw_raw A.code _).symm))
    refine (hEqv_iff _ _ _).2 (HRel.trans (HRel.symm (gResEl_hrel h' _)) (HRel.trans
      (HRel.mono (HRel.symm (HRel.coe X.am _ _)) s h') (HRel.trans ?_ (HRel.coe X.am _ _)))).2
    exact ⟨e, (hF q h).2 s h' y.raw (resR (glueCore X) h h' y).raw y.raw_el
      (resR (glueCore X) h h' y).raw_el r1⟩

/-- The value of the Kripke function of an element of the product is related to the value of the element at the
cast back. -/
theorem funOf_hrel (F : Sec.{v, u} (piL B) p (K.refl p)) (hF : Cd.el (piCd B) p (K.refl p) F) {q : K.P}
    (h : K.le q p) (y : GEl (A.code.res h)) :
    HRel (famU B q h y.raw y.raw_el) (B.fam h y).code.top q (K.refl q) (K.refl q) (F q h y.raw y.raw_el)
      ((funOf F hF).f h y).val :=
  HRel.coe X.am _ _

end Fun

/-! ## Restriction without a cast, and families of propositions -/

section Sub

variable {p : K.P} {ℓ ℓ' : Nat} {A : GU X p ℓ}

/-- **The restriction of a Kripke family to a later stage, without a cast.** In the sheaf model the restriction of
a restricted section is the restriction along the composite by definition, so the value at an element is the value
of the family itself. `B.sub (K.refl p)` is `B` by definition. -/
def KripkeFamily.sub (B : KripkeFamily (glueCore X) A ℓ') {s : K.P} (k : K.le s p) :
    KripkeFamily (glueCore X) (A.res k) ℓ' where
  fam := fun {_} h y => B.fam (K.trans h k) y
  resp := fun {_} h {_ _} r => B.resp (K.trans h k) r
  nat := fun {_ _} h h' y => B.nat (K.trans h k) h' y

/-- The restriction of a Kripke function to a later stage, without a cast. -/
def KripkeFunction.sub {B : KripkeFamily (glueCore X) A ℓ'} (f : KripkeFunction (glueCore X) A B) {s : K.P}
    (k : K.le s p) : KripkeFunction (glueCore X) (A.res k) (B.sub k) where
  f := fun {_} h y => f.f (K.trans h k) y
  resp := fun {_} h {_ _} r => f.resp (K.trans h k) r
  nat := fun {_ _} h h' y => f.nat (K.trans h k) h' y

/-- The restrictions of a family to two stages are related along the arrow between them. -/
theorem KripkeFamily.sub_along (B : KripkeFamily (glueCore X) A ℓ') {s t : K.P} (k : K.le s p) (kt : K.le t s) :
    FamilyAlong (glueCore X) kt (B.sub k) (B.sub (K.trans kt k)) :=
  fun h' _ _ r => B.resp (K.trans h' (K.trans kt k)) (Related.eqv r)

/-- The members of two sections at a later stage are equal when the sections are equal along the arrow. -/
theorem res_eq_of_along {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) {t : K.P} (k : K.le t q) :
    Cd.eq (A.code.res (K.trans k h)).top.code (A₁.code.res k).top.code t (K.refl t) (K.refl t) :=
  Cd.eq_trans _ _ _ (Cd.eq_symm _ _ (A.code.coh_top (K.trans k h)))
    (Cd.eq_trans _ _ _ (Cd.eq_mono _ _ q h _ E t k) (A₁.code.coh_top k))

/-- An element of the restriction of a section, as an element of the restriction of an equal section: the cast.
It is related to the given element. -/
def GEl.along {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) {t : K.P} (k : K.le t q)
    (y : GEl (A.code.res (K.trans k h))) : GEl (A₁.code.res k) :=
  ⟨Cd.coe X.am (A.code.res (K.trans k h)).top.ok (A₁.code.res k).top.ok (res_eq_of_along E k) y.val y.el,
    Cd.coe_el X.am (A.code.res (K.trans k h)).top.ok (A₁.code.res k).top.ok (res_eq_of_along E k) y.el⟩

theorem GEl.along_hrel {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) {t : K.P} (k : K.le t q)
    (y : GEl (A.code.res (K.trans k h))) :
    HRel (A.code.res (K.trans k h)).top (A₁.code.res k).top t (K.refl t) (K.refl t) y.val (GEl.along E k y).val :=
  HRel.coe X.am _ y.el

/-- The other direction of `GEl.along`. -/
def GEl.back {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) {t : K.P} (k : K.le t q)
    (y : GEl (A₁.code.res k)) : GEl (A.code.res (K.trans k h)) :=
  ⟨Cd.coe X.am (A₁.code.res k).top.ok (A.code.res (K.trans k h)).top.ok
      (Cd.eq_symm _ _ (res_eq_of_along E k)) y.val y.el,
    Cd.coe_el X.am (A₁.code.res k).top.ok (A.code.res (K.trans k h)).top.ok
      (Cd.eq_symm _ _ (res_eq_of_along E k)) y.el⟩

theorem GEl.back_hrel {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) {t : K.P} (k : K.le t q)
    (y : GEl (A₁.code.res k)) :
    HRel (A.code.res (K.trans k h)).top (A₁.code.res k).top t (K.refl t) (K.refl t) (GEl.back E k y).val y.val :=
  (HRel.coe X.am _ y.el).symm

/-- The values of a family of propositions at two stages, at elements related below, hold together. -/
theorem fam_holds (B : KripkeFamily (glueCore X) A 0) {s t : K.P} (hs : K.le s p) (ht : K.le t p)
    (kt : K.le t s) (y : GEl (A.code.res hs)) (y' : GEl (A.code.res ht))
    (r : HRel (A.code.res hs).top (A.code.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    (B.fam hs y).Holds t kt ↔ (B.fam ht y').Holds t (K.refl t) :=
  GU.holds_iff_of_eq (B.fam hs y) (B.fam ht y') t kt (K.refl t) (fam_eq B hs ht kt y y' r)

/-- Two elements of two equal codes of level `0` are related. -/
theorem gRelated_of_prop {A B : GU X p 0} (c : (glueSetoid X p).CodeEq A B) (x : GEl A.code) (y : GEl B.code) :
    Related (glueSetoid X p) (A := A) (B := B) x y :=
  ⟨c, (glueCore X).prop_irrel _ _⟩

/-- Two codes of level `0` that both hold at the stage are equal. -/
theorem GU.codeEq_of_holds (A B : GU X p 0) (a : A.Holds p (K.refl p)) (b : B.Holds p (K.refl p)) :
    (glueSetoid X p).CodeEq A B :=
  GU.codeEq_of_iff A B fun q h => ⟨fun _ => B.prop.mono p (K.refl p) b q h, fun _ => A.prop.mono p (K.refl p) a q h⟩

end Sub

end SheafModel
