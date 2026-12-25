/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueFamily
import Sheaf.Glue.Quotient
import Sheaf.Glue.SigmaOps

/-!
# Quotients of the sheaf model

The quotient of a code `A` of the sheaf model by a Kripke relation `R` with values in the propositions lies in the
level of `A`. In level `0` it is `A` itself: a proposition has at most one element up to the relation. In a positive
level it is the section of the quotients `Cd.quot` of the universe of sheaves with gluing: at a later stage, the
quotient of the member of `A` by the restricted relation.

* `KripkeRelation.sub`: the restriction of a relation to a later stage, without a cast; `rel_holds`: the values of
  a relation at two stages, at elements related below, hold together.
* `qR R`: the relation of the raw elements of the code of `A` that `Cd.quot` takes: two raw elements are elements and
  the relation holds at their casts. `qR_iff`: two relations related by `RelationAlong` hold together at related
  raw elements.
* `quotCd R`, `quotU R`: the quotient of the universe at the stage; `quotCd_eq`: the congruence; `quotSec A R`: the
  section; `gQuot`: the code of the model.
* `qmk_hrel`: the classes of two related raw elements of two quotients equal along an arrow are related.
* `clsS`, `gCls`: the class map, with `clsS_sound`.
* `liftMap f`: a Kripke function into a constant family on the raw elements; `liftVal`: the lift `Cd.qlift` at the
  stage; `liftVal_along`: **the lifts of two functions related along an arrow have related values at related elements
  of the two quotients**; this one statement gives that the lift respects the relation, is natural, and is stable
  along an arrow. `liftS`, `gLift`: the lift as a Kripke function.
* `indS`: the induction principle into the propositions, by `Cd.quot_locally_mk`.
* `glueFullQuot X : FullQuot (glueCore X)`.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-! ## Relations: restriction without a cast -/

section Rel

variable {p : K.P} {ℓ : Nat} {A : GU X p ℓ}

/-- **The restriction of a Kripke relation to a later stage, without a cast.** `R.sub (K.refl p)` is `R` by
definition. -/
def KripkeRelation.sub (R : KripkeRelation (glueCore X) A) {s : K.P} (k : K.le s p) :
    KripkeRelation (glueCore X) (A.res k) where
  rel := fun {_} h x y => R.rel (K.trans h k) x y
  coh := fun {_ _} h h' x y x' y' rx ry => R.coh (K.trans h k) h' x y x' y' rx ry

/-- A Kripke relation has equal values at related elements of one stage. -/
theorem KripkeRelation.resp (R : KripkeRelation (glueCore X) A) {s : K.P} (hs hs' : K.le s p)
    (x y : GEl (A.code.res hs)) (x₁ y₁ : GEl (A.code.res hs'))
    (rx : Related (glueSetoid X s) (A := A.res hs) (B := A.res hs') x x₁)
    (ry : Related (glueSetoid X s) (A := A.res hs) (B := A.res hs') y y₁) :
    (glueSetoid X s).CodeEq (R.rel hs x y) (R.rel hs' x₁ y₁) :=
  R.coh hs (K.refl s) x y x₁ y₁
    (Related.trans ((glueCore X).resEl_refl_related (A := A.res hs) x) rx)
    (Related.trans ((glueCore X).resEl_refl_related (A := A.res hs) y) ry)

/-- The restrictions of a relation to two stages are related along the arrow between them. -/
theorem KripkeRelation.sub_along (R : KripkeRelation (glueCore X) A) {s t : K.P} (k : K.le s p) (kt : K.le t s) :
    RelationAlong (glueCore X) kt (R.sub k) (R.sub (K.trans kt k)) :=
  fun h' x y x₁ y₁ rx ry => R.resp (K.trans h' (K.trans kt k)) (K.trans h' (K.trans kt k)) x y x₁ y₁ rx ry

/-- A relation is related to itself along the identity. -/
theorem KripkeRelation.along_refl (R : KripkeRelation (glueCore X) A) :
    RelationAlong (glueCore X) (K.refl p) R R :=
  fun h' x y x₁ y₁ rx ry => R.resp h' h' x y x₁ y₁ rx ry

/-- Two relations related along an arrow have restrictions related along the identity. -/
theorem relationAlong_sub {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {R : KripkeRelation (glueCore X) A}
    {R₁ : KripkeRelation (glueCore X) A₁} (H : RelationAlong (glueCore X) h R R₁) {s : K.P} (k : K.le s q) :
    RelationAlong (glueCore X) (K.refl s) (R.sub (K.trans k h)) (R₁.sub k) :=
  fun h' x y x₁ y₁ rx ry => H (K.trans h' k) x y x₁ y₁ rx ry

/-- **The values of a Kripke relation at two stages, at elements related below, hold together.** -/
theorem rel_holds (R : KripkeRelation (glueCore X) A) {s t : K.P} (hs : K.le s p) (ht : K.le t p)
    (kt : K.le t s) (x y : GEl (A.code.res hs)) (x' y' : GEl (A.code.res ht))
    (rx : HRel (A.code.res hs).top (A.code.res ht).top t kt (K.refl t) (rs x.val kt) x'.val)
    (ry : HRel (A.code.res hs).top (A.code.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    (R.rel hs x y).Holds t kt ↔ (R.rel ht x' y').Holds t (K.refl t) :=
  GU.holds_iff_of_eq ((R.rel hs x y).res kt) (R.rel ht x' y') t (K.refl t) (K.refl t)
    (R.coh hs kt x y x' y'
      ((related_iff (A := (A.res hs).res kt) (B := A.res ht) _ _).2 ((gResEl_hrel kt x).symm.trans rx))
      ((related_iff (A := (A.res hs).res kt) (B := A.res ht) _ _).2 ((gResEl_hrel kt y).symm.trans ry)))

/-- **The quotienting relation on the raw elements**: the two raw elements are elements of the code and the
relation holds at their casts to the member of the section. -/
def qR (R : KripkeRelation (glueCore X) A) :
    ∀ q (h : K.le q p), Sec.{v, u} A.code.top.L q h → Sec.{v, u} A.code.top.L q h → Prop :=
  fun q h x y => ∃ (dx : A.Dom q h x) (dy : A.Dom q h y),
    (R.rel h (GEl.ofRaw A.code h x dx) (GEl.ofRaw A.code h y dy)).Holds q (K.refl q)

variable {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {R : KripkeRelation (glueCore X) A}
  {R₁ : KripkeRelation (glueCore X) A₁}

/-- The casts of two related raw elements of two codes equal along an arrow are related. -/
theorem ofRaw_related (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) {s : K.P} (k : K.le s q)
    {x : Sec.{v, u} A.code.top.L s (K.trans k h)} {x₁ : Sec.{v, u} A₁.code.top.L s k}
    (dx : A.Dom s (K.trans k h) x) (dx₁ : A₁.Dom s k x₁)
    (rx : Cd.rel A.code.top.code A₁.code.top.code s (K.trans k h) k x x₁) :
    Related (glueSetoid X s) (A := A.res (K.trans k h)) (B := A₁.res k) (GEl.ofRaw A.code (K.trans k h) x dx)
      (GEl.ofRaw A₁.code k x₁ dx₁) :=
  (related_iff (A := A.res (K.trans k h)) (B := A₁.res k) _ _).2
    (((GEl.ofRaw_hrel A.code (K.trans k h) x dx).symm.trans ⟨Cd.eq_mono _ _ q h _ E s k, rx⟩).trans
      (GEl.ofRaw_hrel A₁.code k x₁ dx₁))

/-- **Two relations related by `RelationAlong` hold together at related raw elements.** -/
theorem qR_iff (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q))
    (H : RelationAlong (glueCore X) h R R₁) {s : K.P} (k : K.le s q)
    {x y : Sec.{v, u} A.code.top.L s (K.trans k h)} {x₁ y₁ : Sec.{v, u} A₁.code.top.L s k}
    (dx : A.Dom s (K.trans k h) x) (dy : A.Dom s (K.trans k h) y) (dx₁ : A₁.Dom s k x₁) (dy₁ : A₁.Dom s k y₁)
    (rx : Cd.rel A.code.top.code A₁.code.top.code s (K.trans k h) k x x₁)
    (ry : Cd.rel A.code.top.code A₁.code.top.code s (K.trans k h) k y y₁) :
    qR R s (K.trans k h) x y ↔ qR R₁ s k x₁ y₁ :=
  have e := GU.holds_iff_of_eq
    (R.rel (K.trans k h) (GEl.ofRaw A.code (K.trans k h) x dx) (GEl.ofRaw A.code (K.trans k h) y dy))
    (R₁.rel k (GEl.ofRaw A₁.code k x₁ dx₁) (GEl.ofRaw A₁.code k y₁ dy₁)) s (K.refl s) (K.refl s)
    (H k _ _ _ _ (ofRaw_related E k dx dx₁ rx) (ofRaw_related E k dy dy₁ ry))
  ⟨fun ⟨_, _, G⟩ => ⟨dx₁, dy₁, e.1 G⟩, fun ⟨_, _, G⟩ => ⟨dx, dy, e.2 G⟩⟩

end Rel

/-! ## The code -/

section Code

variable {p : K.P} {ℓ : Nat} {A : GU X p ℓ}

/-- The code of the quotient by a Kripke relation, at the stage of the relation. -/
abbrev quotCd (R : KripkeRelation (glueCore X) A) : Cd X.Bs p (Glue.LE.{v, u} A.code.top.L) :=
  .quot A.Dom A.code.top.code (qR R)

theorem quotCd_ok (R : KripkeRelation (glueCore X) A) : (quotCd R).Ok :=
  Cd.quot_ok A.code.top.ok (fun _ _ _ => Iff.rfl) fun _ k _ _ _ _ hx hy hx' hy' rx ry G =>
    Loc.mono (fun w kw g => (qR_iff (A₁ := A) (h := K.refl p) (Cd.ok_refl _ A.code.top.ok _ _) R.along_refl
      (K.trans kw k) (Cd.el_mono _ hx w kw) (Cd.el_mono _ hy w kw) (Cd.el_mono _ hx' w kw)
      (Cd.el_mono _ hy' w kw) (Cd.rel_mono _ _ _ _ _ _ _ rx w kw) (Cd.rel_mono _ _ _ _ _ _ _ ry w kw)).1 g) G

/-- The quotient by a Kripke relation as a code of the universe. -/
def quotU (R : KripkeRelation (glueCore X) A) : UCode X.Bs p := ⟨_, quotCd R, quotCd_ok R⟩

/-- **Two relations related by `RelationAlong` over equal codes have equal quotients.** -/
theorem quotCd_eq {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {R : KripkeRelation (glueCore X) A}
    {R₁ : KripkeRelation (glueCore X) A₁} (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q))
    (H : RelationAlong (glueCore X) h R R₁) : Cd.eq (quotCd R) (quotCd R₁) q h (K.refl q) :=
  Cd.quot_congr X.am (quotCd_ok R) (quotCd_ok R₁) E fun _ k _ _ _ _ hx hy hx' hy' rx ry =>
    ⟨fun G => Loc.mono (fun w kw g => (qR_iff E H (K.trans kw k) (Cd.el_mono _ hx w kw) (Cd.el_mono _ hy w kw)
        (Cd.el_mono _ hx' w kw) (Cd.el_mono _ hy' w kw) (Cd.rel_mono _ _ _ _ _ _ _ rx w kw)
        (Cd.rel_mono _ _ _ _ _ _ _ ry w kw)).1 g) G,
      fun G => Loc.mono (fun w kw g => (qR_iff E H (K.trans kw k) (Cd.el_mono _ hx w kw) (Cd.el_mono _ hy w kw)
        (Cd.el_mono _ hx' w kw) (Cd.el_mono _ hy' w kw) (Cd.rel_mono _ _ _ _ _ _ _ rx w kw)
        (Cd.rel_mono _ _ _ _ _ _ _ ry w kw)).2 g) G⟩

variable (A)

/-- **The section of the quotients**: at a later stage, the quotient by the restricted relation. -/
def quotSec (R : KripkeRelation (glueCore X) A) : GCode X p where
  sec := fun _ k => quotU (R.sub k)
  coh := fun s k t kt => quotCd_eq (A := A.res k) (A₁ := A.res (K.trans kt k)) (h := kt) (A.code.coh s k t kt)
    (R.sub_along k kt)

variable {A}

/-- The code of the section of the quotients at the stage is the quotient of the universe. -/
theorem quotSec_top (R : KripkeRelation (glueCore X) A) : (quotSec A R).top = quotU R :=
  rfl

/-- **The classes of two related raw elements of two quotients that are equal along an arrow are related.** -/
theorem qmk_hrel {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {R : KripkeRelation (glueCore X) A}
    {R₁ : KripkeRelation (glueCore X) A₁} (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q))
    (H : RelationAlong (glueCore X) h R R₁) {s : K.P} (k : K.le s q)
    {x : Sec.{v, u} A.code.top.L s (K.trans k h)} {x₁ : Sec.{v, u} A₁.code.top.L s k}
    (dx : A.Dom s (K.trans k h) x) (dx₁ : A₁.Dom s k x₁)
    (r : Cd.rel A.code.top.code A₁.code.top.code s (K.trans k h) k x x₁) :
    HRel (quotU R) (quotU R₁) s (K.trans k h) k (Cd.qmk x) (Cd.qmk x₁) :=
  ⟨Cd.eq_mono _ _ q h _ (quotCd_eq E H) s k,
    (QRel.SR_pure (D := A.Dom) (D' := A₁.Dom) (R := qR R) (R' := qR R₁)
      (r := fun t k k' => Cd.rel A.code.top.code A₁.code.top.code t k k') x x₁).2
      (Loc.unit fun t kt => ⟨rs x kt, rs x₁ kt, .refl _, (Cd.quot_her (quotCd_ok R) dx).res t kt,
        (Cd.quot_her (quotCd_ok R₁) dx₁).res t kt, Cd.rel_mono _ _ _ _ _ _ _ r t kt, .refl _⟩)⟩

/-- Two classes of two quotients that are related: on a cover, chains of steps lead from the two raw elements to two
related raw elements. -/
theorem qmk_hrel_inv {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {R : KripkeRelation (glueCore X) A}
    {R₁ : KripkeRelation (glueCore X) A₁} {s : K.P} (k : K.le s q)
    {x : Sec.{v, u} A.code.top.L s (K.trans k h)} {x₁ : Sec.{v, u} A₁.code.top.L s k}
    (r : HRel (quotU R) (quotU R₁) s (K.trans k h) k (Cd.qmk x) (Cd.qmk x₁)) :
    Loc s (fun t kt => QRel A.Dom A₁.Dom (qR R) (qR R₁)
      (fun t k k' => Cd.rel A.code.top.code A₁.code.top.code t k k') t (K.trans kt (K.trans k h)) (K.trans kt k)
      (rs x kt) (rs x₁ kt)) :=
  (QRel.SR_pure (D := A.Dom) (D' := A₁.Dom) (R := qR R) (R' := qR R₁)
    (r := fun t k k' => Cd.rel A.code.top.code A₁.code.top.code t k k') x x₁).1 r.2

end Code

/-! ## The class map -/

section Cls

variable {p : K.P} {ℓ : Nat}

/-- The quotient of a code of a positive level. -/
def quotG (A : GU X p (ℓ + 1)) (R : KripkeRelation (glueCore X) A) : GU X p (ℓ + 1) :=
  GU.ofCode (Nat.succ_le_succ (Nat.zero_le ℓ)) (quotSec A R)

/-- **The quotient of the sheaf model**: the proposition itself in level `0`, the section of the quotients of the
universe in a positive level. -/
def gQuot : (ℓ : Nat) → (A : GU X p ℓ) → KripkeRelation (glueCore X) A → GU X p ℓ
  | 0, A, _ => A
  | _ + 1, A, R => quotG A R

/-- The classes of two elements of the section at two stages that are related below are related. -/
theorem cls_hrel {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) {s t : K.P} (hs : K.le s p)
    (ht : K.le t p) (kt : K.le t s) (y : GEl (A.code.res hs)) (y' : GEl (A.code.res ht))
    (r : HRel (A.code.res hs).top (A.code.res ht).top t kt (K.refl t) (rs y.val kt) y'.val) :
    HRel (quotU (R.sub hs)) (quotU (R.sub ht)) t kt (K.refl t) (rs (Cd.qmk y.val) kt) (Cd.qmk y'.val) :=
  qmk_hrel (A := A.res hs) (A₁ := A.res ht) (h := kt) (R := R.sub hs) (R₁ := R.sub ht) (A.code.coh s hs t kt)
    (R.sub_along hs kt) (K.refl t) (x := rs y.val kt) (Cd.el_mono _ y.el t kt) y'.el r.2

variable (A : GU X p (ℓ + 1)) (R : KripkeRelation (glueCore X) A)

/-- **The class map** into the quotient of a positive level. -/
def clsS : KripkeFunction (glueCore X) A (constFamily (glueCore X) A (quotG A R)) where
  f := fun {_} h y => ⟨Cd.qmk y.val, Cd.qmk_el (quotCd_ok (R.sub h)) y.el⟩
  resp := fun {_} h {y y'} r => (hEqv_iff _ _ _).2 (Cd.qmk_rel (quotCd_ok (R.sub h)) y.el y'.el r)
  nat := fun {q s} h h' y => by
    have h1 : HRel ((A.code.res h).res h').top (A.code.res (K.trans h' h)).top s (K.refl s) (K.refl s)
        (gResEl h' y).val (resR (glueCore X) h h' y).val :=
      HRel.coe X.am _ (gResEl h' y).el
    have c := cls_hrel R h (K.trans h' h) h' y (resR (glueCore X) h h' y) ((gResEl_hrel h' y).trans h1)
    have g := gResEl_hrel (A := (quotSec A R).res h) h' ⟨Cd.qmk y.val, Cd.qmk_el (quotCd_ok (R.sub h)) y.el⟩
    exact (hEqv_iff _ _ _).2 (HRel.trans (HRel.symm g) c).2

/-- `Quot.sound` in a positive level. -/
theorem clsS_sound {q : K.P} (h : K.le q p) (a b : GEl (A.code.res h)) (e : GEl (R.rel h a b).code) :
    Cd.rel (quotCd (R.sub h)) (quotCd (R.sub h)) q (K.refl q) (K.refl q) (Cd.qmk a.val) (Cd.qmk b.val) :=
  Cd.qmk_sound (quotCd_ok (R.sub h)) a.el b.el (Loc.unit fun s k =>
    ⟨Cd.el_mono _ a.el s k, Cd.el_mono _ b.el s k,
      (rel_holds R h (K.trans k h) k a b (gResEl k a) (gResEl k b) (gResEl_hrel k a) (gResEl_hrel k b)).1
        ((R.rel h a b).prop.mono q (K.refl q) (GU.holds_of_el (R.rel h a b) e) s k)⟩)

/-- The class maps of two quotients along an arrow. -/
theorem clsS_along {q : K.P} (h : K.le q p) {A₁ : GU X q (ℓ + 1)} {R₁ : KripkeRelation (glueCore X) A₁}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) (H : RelationAlong (glueCore X) h R R₁) :
    FunctionAlong (glueCore X) h (clsS A R) (clsS A₁ R₁) :=
  fun {s} h' y y₁ r => (related_iff (A := (quotG A R).res (K.trans h' h)) (B := (quotG A₁ R₁).res h') _ _).2
    (qmk_hrel (A := A.res (K.trans h' h)) (A₁ := A₁.res h') (h := K.refl s) (R := R.sub (K.trans h' h))
      (R₁ := R₁.sub h') (res_eq_of_along E h') (relationAlong_sub (h := h) H h') (K.refl s) y.el y₁.el
      ((related_iff (A := A.res (K.trans h' h)) (B := A₁.res h') y y₁).1 r).2)

end Cls

/-- The identity of a proposition, as a function into the constant family. -/
def idProp {p : K.P} (A : GU X p 0) : KripkeFunction (glueCore X) A (constFamily (glueCore X) A A) where
  f := fun {_} _ y => y
  resp := fun {_} _ {_ _} _ => (glueCore X).prop_irrel _ _
  nat := fun {_ _} _ _ _ => (glueCore X).prop_irrel _ _

/-- **The class map** at every level. -/
def gCls {p : K.P} : (ℓ : Nat) → (A : GU X p ℓ) → (R : KripkeRelation (glueCore X) A) →
    KripkeFunction (glueCore X) A (constFamily (glueCore X) A (gQuot ℓ A R))
  | 0, A, _ => idProp A
  | _ + 1, A, R => clsS A R

/-! ## The lift -/

section Lift

variable {p : K.P} {ℓ ℓ₂ : Nat} {A : GU X p ℓ} {B : GU X p ℓ₂}

/-- The restriction of a function into a constant family to a later stage, without a cast, as a function into the
constant family of the restricted code. -/
def subConst (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)) {s : K.P} (k : K.le s p) :
    KripkeFunction (glueCore X) (A.res k) (constFamily (glueCore X) (A.res k) (B.res k)) where
  f := fun {_} h y => f.f (K.trans h k) y
  resp := fun {_} h {_ _} r => f.resp (K.trans h k) r
  nat := fun {_ _} h h' y => f.nat (K.trans h k) h' y

/-- The restrictions of a function to two stages are related along the arrow between them. -/
theorem subConst_along (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)) {s t : K.P}
    (k : K.le s p) (kt : K.le t s) : FunctionAlong (glueCore X) kt (subConst f k) (subConst f (K.trans kt k)) :=
  fun h' _ _ r => ⟨_, f.resp (K.trans h' (K.trans kt k)) (Related.eqv r)⟩

/-- A function is related to itself along the identity. -/
theorem fun_along_refl (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)) :
    FunctionAlong (glueCore X) (K.refl p) f f :=
  fun h' _ _ r => ⟨_, f.resp h' (Related.eqv r)⟩

/-- Two functions related along an arrow have restrictions related along the identity. -/
theorem functionAlong_sub {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {B₁ : GU X q ℓ₂}
    {f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)}
    {f₁ : KripkeFunction (glueCore X) A₁ (constFamily (glueCore X) A₁ B₁)}
    (H : FunctionAlong (glueCore X) h f f₁) {s : K.P} (k : K.le s q) :
    FunctionAlong (glueCore X) (K.refl s) (subConst f (K.trans k h)) (subConst f₁ k) :=
  fun h' y y₁ r => H (K.trans h' k) y y₁ r

/-- **A Kripke function into a constant family on the raw elements**: the cast back of the value at the cast of the
raw element. -/
def liftMap (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)) :
    ∀ t (k : K.le t p) (x : Sec.{v, u} A.code.top.L t k), Cd.el A.code.top.code t k x →
      Sec.{v, u} B.code.top.L t k :=
  fun _ k x hx => GEl.raw (A := B.code) (h := k) (f.f k (GEl.ofRaw A.code k x hx))

theorem liftMap_el (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)) (t : K.P) (k : K.le t p)
    (x : Sec.{v, u} A.code.top.L t k) (hx : Cd.el A.code.top.code t k x) :
    Cd.el B.code.top.code t k (liftMap f t k x hx) :=
  GEl.raw_el (A := B.code) (h := k) (f.f k (GEl.ofRaw A.code k x hx))

/-- **The maps on raw elements of two functions related along an arrow have related values at related raw
elements.** -/
theorem liftMap_along {q : K.P} {h : K.le q p} {A₁ : GU X q ℓ} {B₁ : GU X q ℓ₂}
    {f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)}
    {f₁ : KripkeFunction (glueCore X) A₁ (constFamily (glueCore X) A₁ B₁)}
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) (H : FunctionAlong (glueCore X) h f f₁)
    {s : K.P} (k : K.le s q) {x : Sec.{v, u} A.code.top.L s (K.trans k h)} {x₁ : Sec.{v, u} A₁.code.top.L s k}
    (dx : A.Dom s (K.trans k h) x) (dx₁ : A₁.Dom s k x₁)
    (r : Cd.rel A.code.top.code A₁.code.top.code s (K.trans k h) k x x₁) :
    HRel B.code.top B₁.code.top s (K.trans k h) k (liftMap f s (K.trans k h) x dx) (liftMap f₁ s k x₁ dx₁) := by
  have R1 := (related_iff (A := B.res (K.trans k h)) (B := B₁.res k) _ _).1
    (H k (GEl.ofRaw A.code (K.trans k h) x dx) (GEl.ofRaw A₁.code k x₁ dx₁) (ofRaw_related E k dx dx₁ r))
  have r0 := GEl.raw_hrel (A := B.code) (h := K.trans k h) (f.f (K.trans k h) (GEl.ofRaw A.code (K.trans k h) x dx))
  have r1 := GEl.raw_hrel (A := B₁.code) (h := k) (f₁.f k (GEl.ofRaw A₁.code k x₁ dx₁))
  exact (r0.symm.trans R1).trans r1

variable (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B))

/-- The map on raw elements respects the relation of the code. -/
theorem liftMap_rel (t : K.P) (k : K.le t p) (x y : Sec.{v, u} A.code.top.L t k)
    (hx : Cd.el A.code.top.code t k x) (hy : Cd.el A.code.top.code t k y)
    (r : Cd.rel A.code.top.code A.code.top.code t k k x y) :
    Cd.rel B.code.top.code B.code.top.code t k k (liftMap f t k x hx) (liftMap f t k y hy) :=
  (liftMap_along (h := K.refl p) (A₁ := A) (B₁ := B) (Cd.ok_refl _ A.code.top.ok _ _) (fun_along_refl f) k hx hy
    r).2

/-- The map on raw elements commutes with restriction. -/
theorem liftMap_res (t : K.P) (k : K.le t p) (x : Sec.{v, u} A.code.top.L t k)
    (hx : Cd.el A.code.top.code t k x) (u : K.P) (ku : K.le u t) :
    Cd.rel B.code.top.code B.code.top.code u (K.trans ku k) (K.trans ku k)
      (liftMap f u (K.trans ku k) (rs x ku) (Cd.el_mono _ hx u ku)) (rs (liftMap f t k x hx) ku) :=
  Cd.rel_symm _ _ (GEl.raw_raw B.code k (K.trans ku k) ku (f.f k (GEl.ofRaw A.code k x hx))
    (f.f (K.trans ku k) (GEl.ofRaw A.code (K.trans ku k) (rs x ku) (Cd.el_mono _ hx u ku)))
    (fun_hrel f k (K.trans ku k) ku _ _ (GEl.ofRaw_ofRaw A.code k (K.trans ku k) ku hx (Cd.el_mono _ hx u ku)
      (Cd.rel_mono _ _ t k k x x (Cd.el_rel _ hx) u ku))))

variable (R : KripkeRelation (glueCore X) A)
  (hf : ∀ {q : K.P} (h : K.le q p) (a b : ((glueCore X).S q).El ((glueCore X).resU h A)),
    ((glueCore X).S q).El (R.rel h a b) → ((glueCore X).S q).Eqv _ (f.f h a) (f.f h b))

include hf in
/-- The map on raw elements of a function that respects the relation respects the quotienting relation. -/
theorem liftMap_R (t : K.P) (k : K.le t p) (x y : Sec.{v, u} A.code.top.L t k)
    (hx : Cd.el A.code.top.code t k x) (hy : Cd.el A.code.top.code t k y) (g : qR R t k x y) :
    Cd.rel B.code.top.code B.code.top.code t k k (liftMap f t k x hx) (liftMap f t k y hy) :=
  g.elim fun dx g => g.elim fun dy G =>
    GEl.raw_raw B.code k k (K.refl t) (f.f k (GEl.ofRaw A.code k x hx)) (f.f k (GEl.ofRaw A.code k y hy))
      ⟨Cd.ok_refl _ (B.code.res k).top.ok _ _,
        hf k (GEl.ofRaw A.code k x dx) (GEl.ofRaw A.code k y dy)
          ((R.rel k (GEl.ofRaw A.code k x dx) (GEl.ofRaw A.code k y dy)).proof G)⟩

/-- The lift of the universe for a Kripke function that respects the relation. -/
abbrev qliftG {q : K.P} {h : K.le q p} (z : Sec.{v, u} (Glue.LE.{v, u} A.code.top.L) q h)
    (hz : Cd.el (quotCd R) q h z) : Sec.{v, u} B.code.top.L q h :=
  Cd.qlift X.am (quotCd_ok R) B.code.top.ok (liftMap f) (liftMap_el f) (liftMap_rel f) (liftMap_res f)
    (liftMap_R f R hf) z hz

/-- **The lift at the stage.** -/
def liftVal (z : GEl (quotSec A R)) : GEl B.code :=
  ⟨qliftG f R hf (h := K.refl p) z.val z.el,
    Cd.qlift_el X.am (quotCd_ok R) B.code.top.ok (liftMap f) (liftMap_el f) (liftMap_rel f) (liftMap_res f)
      (liftMap_R f R hf) (h := K.refl p) (z := z.val) z.el⟩

/-- Every element of the quotient is, on a cover, related to a class at which the lift is the given map. -/
theorem qliftG_loc (z : Sec.{v, u} (Glue.LE.{v, u} A.code.top.L) p (K.refl p))
    (hz : Cd.el (quotCd R) p (K.refl p) z) :
    Loc p (fun s k => ∃ (x : Sec.{v, u} A.code.top.L s k) (hx : Cd.el A.code.top.code s k x),
      Cd.rel (quotCd R) (quotCd R) s k k (rs z k) (Cd.qmk x) ∧
      Cd.rel B.code.top.code B.code.top.code s k k (rs (qliftG f R hf z hz) k) (liftMap f s k x hx)) :=
  Loc.mono (fun s k ⟨x, hx, r⟩ => ⟨x, hx, r,
    Cd.rel_trans_self B.code.top.ok
      (Cd.qlift_res X.am (quotCd_ok R) B.code.top.ok (liftMap f) (liftMap_el f) (liftMap_rel f) (liftMap_res f)
        (liftMap_R f R hf) hz s k)
      (Cd.rel_trans_self B.code.top.ok
        (Cd.qlift_rel X.am (quotCd_ok R) B.code.top.ok (liftMap f) (liftMap_el f) (liftMap_rel f)
          (liftMap_res f) (liftMap_R f R hf) (Cd.el_mono (quotCd R) hz s k) (Cd.qmk_el (quotCd_ok R) hx) r)
        (Cd.qlift_mk X.am (quotCd_ok R) B.code.top.ok (liftMap f) (liftMap_el f) (liftMap_rel f)
          (liftMap_res f) (liftMap_R f R hf) hx))⟩)
    (Cd.quot_locally_mk (quotCd_ok R) hz)

include hf in
/-- The map on raw elements has related values at the two ends of a chain of steps. -/
theorem liftMap_chain {t : K.P} {k : K.le t p} {x y : Sec.{v, u} A.code.top.L t k}
    (c : QCl (QStep A.Dom (qR R) t k) x y) (hx : Cd.el A.code.top.code t k x)
    (hy : Cd.el A.code.top.code t k y) :
    Cd.rel B.code.top.code B.code.top.code t k k (liftMap f t k x hx) (liftMap f t k y hy) :=
  Cd.qcl_lift (quotCd_ok R) B.code.top.ok (liftMap f) (liftMap_rel f) (liftMap_R f R hf) c
    (Cd.quot_her (quotCd_ok R) hx) (Cd.quot_her (quotCd_ok R) hy)

end Lift

section LiftAlong

variable {p q : K.P} {h : K.le q p} {ℓ ℓ₂ : Nat} {A : GU X p ℓ} {B : GU X p ℓ₂} {A₁ : GU X q ℓ} {B₁ : GU X q ℓ₂}
  {f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)}
  {f₁ : KripkeFunction (glueCore X) A₁ (constFamily (glueCore X) A₁ B₁)}
  {R : KripkeRelation (glueCore X) A} {R₁ : KripkeRelation (glueCore X) A₁}
  (hf : ∀ {s : K.P} (h : K.le s p) (a b : ((glueCore X).S s).El ((glueCore X).resU h A)),
    ((glueCore X).S s).El (R.rel h a b) → ((glueCore X).S s).Eqv _ (f.f h a) (f.f h b))
  (hf₁ : ∀ {s : K.P} (h : K.le s q) (a b : ((glueCore X).S s).El ((glueCore X).resU h A₁)),
    ((glueCore X).S s).El (R₁.rel h a b) → ((glueCore X).S s).Eqv _ (f₁.f h a) (f₁.f h b))

/-- **The lifts of two functions related along an arrow have related values at related elements of the two
quotients.** No hypothesis on the two relations or the two codomains is needed: the relation of the two elements
contains the equality of the two quotients, and the codomains are equal on the cover on which the two elements are
classes. -/
theorem liftVal_along (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q))
    (H : FunctionAlong (glueCore X) h f f₁) (z : GEl (quotSec A R)) (z₁ : GEl (quotSec A₁ R₁))
    (r : HRel (quotU R) (quotU R₁) q h (K.refl q) (rs z.val h) z₁.val) :
    HRel B.code.top B₁.code.top q h (K.refl q) (rs (liftVal f R hf z).val h) (liftVal f₁ R₁ hf₁ z₁).val := by
  refine HRel.loc (Loc.mono (fun s k ⟨x₁, hx₁, r₁, l₁⟩ => ?_) (qliftG_loc f₁ R₁ hf₁ z₁.val z₁.el))
  refine HRel.loc (Loc.mono (fun t kt ⟨x, hx, r₀, l₀⟩ => ?_)
    (Loc.res (qliftG_loc f R hf z.val z.el) s (K.trans k h)))
  have oQ := Cd.ok_refl _ (quotCd_ok R) t (K.trans kt (K.trans k h))
  have oQ₁ := Cd.ok_refl _ (quotCd_ok R₁) t (K.trans kt k)
  have g0 : HRel (quotU R) (quotU R) t (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (Cd.qmk x)
      (rs z.val (K.trans kt (K.trans k h))) := ⟨oQ, Cd.rel_symm _ _ r₀⟩
  have g1 : HRel (quotU R) (quotU R₁) t (K.trans kt (K.trans k h)) (K.trans kt k)
      (rs z.val (K.trans kt (K.trans k h))) (rs z₁.val (K.trans kt k)) := (r.mono s k).mono t kt
  have g2 : HRel (quotU R₁) (quotU R₁) t (K.trans kt k) (K.trans kt k) (rs z₁.val (K.trans kt k))
      (Cd.qmk (rs x₁ kt)) := ⟨oQ₁, Cd.rel_mono _ _ s k k _ _ r₁ t kt⟩
  have g : HRel (quotU R) (quotU R₁) t (K.trans (K.trans kt k) h) (K.trans kt k) (Cd.qmk x) (Cd.qmk (rs x₁ kt)) :=
    (g0.trans g1).trans g2
  have G := qmk_hrel_inv (h := h) (K.trans kt k) g
  refine HRel.loc (Loc.mono (fun w kw G' => ?_) G)
  obtain ⟨y, y₁, c, d, d₁, ry, c₁⟩ := G'
  have hy := Cd.quot_her_el (quotCd_ok R) d
  have hy₁ := Cd.quot_her_el (quotCd_ok R₁) d₁
  have hxw := Cd.el_mono _ hx w kw
  have hx₁w := Cd.el_mono _ hx₁ w (K.trans kw kt)
  have oB := Cd.ok_refl _ B.code.top.ok w (K.trans kw (K.trans kt (K.trans k h)))
  have oB₁ := Cd.ok_refl _ B₁.code.top.ok w (K.trans kw (K.trans kt k))
  have s1 : HRel B.code.top B.code.top w (K.trans kw (K.trans kt (K.trans k h)))
      (K.trans kw (K.trans kt (K.trans k h))) (rs (liftVal f R hf z).val (K.trans kw (K.trans kt (K.trans k h))))
      (rs (liftMap f t (K.trans kt (K.trans k h)) x hx) kw) := ⟨oB, Cd.rel_mono _ _ _ _ _ _ _ l₀ w kw⟩
  have s2 : HRel B.code.top B.code.top w (K.trans kw (K.trans kt (K.trans k h)))
      (K.trans kw (K.trans kt (K.trans k h))) (rs (liftMap f t (K.trans kt (K.trans k h)) x hx) kw)
      (liftMap f w (K.trans kw (K.trans kt (K.trans k h))) (rs x kw) hxw) :=
    ⟨oB, Cd.rel_symm _ _ (liftMap_res f t (K.trans kt (K.trans k h)) x hx w kw)⟩
  have s3 : HRel B.code.top B.code.top w (K.trans kw (K.trans kt (K.trans k h)))
      (K.trans kw (K.trans kt (K.trans k h)))
      (liftMap f w (K.trans kw (K.trans kt (K.trans k h))) (rs x kw) hxw)
      (liftMap f w (K.trans kw (K.trans kt (K.trans k h))) y hy) := ⟨oB, liftMap_chain f R hf c hxw hy⟩
  have s4 : HRel B.code.top B₁.code.top w (K.trans (K.trans kw (K.trans kt k)) h) (K.trans kw (K.trans kt k))
      (liftMap f w (K.trans (K.trans kw (K.trans kt k)) h) y hy)
      (liftMap f₁ w (K.trans kw (K.trans kt k)) y₁ hy₁) :=
    liftMap_along E H (K.trans kw (K.trans kt k)) hy hy₁ ry
  have s5 : HRel B₁.code.top B₁.code.top w (K.trans kw (K.trans kt k)) (K.trans kw (K.trans kt k))
      (liftMap f₁ w (K.trans kw (K.trans kt k)) y₁ hy₁)
      (liftMap f₁ w (K.trans kw (K.trans kt k)) (rs x₁ (K.trans kw kt)) hx₁w) :=
    ⟨oB₁, Cd.rel_symm _ _ (liftMap_chain f₁ R₁ hf₁ c₁ hx₁w hy₁)⟩
  have s6 : HRel B₁.code.top B₁.code.top w (K.trans kw (K.trans kt k)) (K.trans kw (K.trans kt k))
      (liftMap f₁ w (K.trans kw (K.trans kt k)) (rs x₁ (K.trans kw kt)) hx₁w)
      (rs (liftMap f₁ s k x₁ hx₁) (K.trans kw kt)) := ⟨oB₁, liftMap_res f₁ s k x₁ hx₁ w (K.trans kw kt)⟩
  have s7 : HRel B₁.code.top B₁.code.top w (K.trans kw (K.trans kt k)) (K.trans kw (K.trans kt k))
      (rs (liftMap f₁ s k x₁ hx₁) (K.trans kw kt)) (rs (liftVal f₁ R₁ hf₁ z₁).val (K.trans kw (K.trans kt k))) :=
    ⟨oB₁, Cd.rel_symm _ _ (Cd.rel_mono _ _ _ _ _ _ _ l₁ w (K.trans kw kt))⟩
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

end LiftAlong

section LiftS

variable {p : K.P} {ℓ ℓ₂ : Nat} {A : GU X p (ℓ + 1)} (R : KripkeRelation (glueCore X) A) (B : GU X p ℓ₂)
  (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B))
  (hf : ∀ {q : K.P} (h : K.le q p) (a b : ((glueCore X).S q).El ((glueCore X).resU h A)),
    ((glueCore X).S q).El (R.rel h a b) → ((glueCore X).S q).Eqv _ (f.f h a) (f.f h b))

include hf in
/-- The hypothesis of the lift for the restricted function. -/
theorem hf_sub {q : K.P} (h : K.le q p) :
    ∀ {s : K.P} (h' : K.le s q) (a b : ((glueCore X).S s).El ((glueCore X).resU h' (A.res h))),
      ((glueCore X).S s).El ((R.sub h).rel h' a b) →
      ((glueCore X).S s).Eqv _ ((subConst f h).f h' a) ((subConst f h).f h' b) :=
  fun h' a b e => hf (K.trans h' h) a b e

/-- **The lift of a function that respects the relation** to the quotient of a positive level: at a later stage,
the lift of the universe for the restricted function. -/
def liftS : KripkeFunction (glueCore X) (quotG A R) (constFamily (glueCore X) (quotG A R) B) where
  f := fun {_} h z => liftVal (A := A.res h) (B := B.res h) (subConst f h) (R.sub h) (hf_sub R B f hf h) z
  resp := fun {q} h {z z'} r => (hEqv_iff _ _ _).2
    (liftVal_along (h := K.refl q) (A := A.res h) (A₁ := A.res h) (B := B.res h) (B₁ := B.res h)
      (R := R.sub h) (R₁ := R.sub h) (hf_sub R B f hf h) (hf_sub R B f hf h)
      (Cd.ok_refl _ (A.res h).code.top.ok _ _) (fun_along_refl (subConst f h)) z z'
      ⟨Cd.ok_refl _ (quotCd_ok (R.sub h)) _ _, r⟩).2
  nat := fun {q s} h h' z => by
    have h1 : HRel (((quotSec A R).res h).res h').top ((quotSec A R).res (K.trans h' h)).top s (K.refl s)
        (K.refl s) (gResEl h' z).val (resR (glueCore X) (A := quotG A R) h h' z).val :=
      HRel.coe X.am ((glueCore X).resU_trans h h' (quotG A R)) (gResEl h' z).el
    have c := liftVal_along (h := h') (A := A.res h) (A₁ := A.res (K.trans h' h)) (B := B.res h)
      (B₁ := B.res (K.trans h' h)) (R := R.sub h) (R₁ := R.sub (K.trans h' h)) (hf_sub R B f hf h)
      (hf_sub R B f hf (K.trans h' h)) (A.code.coh q h s h') (subConst_along f h h') z
      (resR (glueCore X) (A := quotG A R) h h' z) ((gResEl_hrel h' z).trans h1)
    have g := gResEl_hrel (A := B.code.res h) h'
      (liftVal (A := A.res h) (B := B.res h) (subConst f h) (R.sub h) (hf_sub R B f hf h) z)
    exact (hEqv_iff _ _ _).2 (HRel.trans (HRel.symm g) c).2

/-- The lift computes on classes. -/
theorem liftS_cls {q : K.P} (h : K.le q p) (a : GEl (A.code.res h)) :
    Cd.rel (B.code.res h).top.code (B.code.res h).top.code q (K.refl q) (K.refl q)
      ((liftS R B f hf).f h ((clsS A R).f h a)).val (f.f h a).val := by
  have o := Cd.ok_refl _ (B.code.res h).top.ok q (K.refl q)
  have m := Cd.qlift_mk X.am (quotCd_ok (R.sub h)) (B.res h).code.top.ok (liftMap (subConst f h))
    (liftMap_el (subConst f h)) (liftMap_rel (subConst f h)) (liftMap_res (subConst f h))
    (liftMap_R (subConst f h) (R.sub h) (hf_sub R B f hf h)) (h := K.refl q) a.el
  have r0 := GEl.raw_hrel (A := B.code.res h) (h := K.refl q)
    (f.f h (GEl.ofRaw (A.code.res h) (K.refl q) a.val a.el))
  have r1 := (hEqv_iff _ _ _).1 (f.resp h (y := GEl.ofRaw (A.code.res h) (K.refl q) a.val a.el) (y' := a)
    (GEl.ofRaw_hrel (A.code.res h) (K.refl q) a.val a.el).symm.2)
  exact (HRel.trans (a := (B.code.res h).top) (b := (B.code.res h).top) ⟨o, m⟩
    (HRel.trans r0.symm ⟨o, r1⟩)).2

/-- The lifts of two functions related along an arrow are related along it. -/
theorem liftS_along {q : K.P} (h : K.le q p) {A₁ : GU X q (ℓ + 1)} {R₁ : KripkeRelation (glueCore X) A₁}
    {B₁ : GU X q ℓ₂} {f₁ : KripkeFunction (glueCore X) A₁ (constFamily (glueCore X) A₁ B₁)}
    (hf₁ : ∀ {s : K.P} (h : K.le s q) (a b : ((glueCore X).S s).El ((glueCore X).resU h A₁)),
      ((glueCore X).S s).El (R₁.rel h a b) → ((glueCore X).S s).Eqv _ (f₁.f h a) (f₁.f h b))
    (E : Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q)) (H : FunctionAlong (glueCore X) h f f₁) :
    FunctionAlong (glueCore X) h (liftS R B f hf) (liftS R₁ B₁ f₁ hf₁) :=
  fun {s} h' z z₁ r => (related_iff (A := B.res (K.trans h' h)) (B := B₁.res h') _ _).2
    (liftVal_along (h := K.refl s) (A := A.res (K.trans h' h)) (A₁ := A₁.res h') (B := B.res (K.trans h' h))
      (B₁ := B₁.res h') (R := R.sub (K.trans h' h)) (R₁ := R₁.sub h') (hf_sub R B f hf (K.trans h' h))
      (hf_sub R₁ B₁ f₁ hf₁ h') (res_eq_of_along E h') (functionAlong_sub (h := h) H h') z z₁
      ((related_iff (A := (quotG A R).res (K.trans h' h)) (B := (quotG A₁ R₁).res h') z z₁).1 r))

end LiftS

/-- **The lift** at every level. -/
def gLift {p : K.P} {ℓ₂ : Nat} : (ℓ : Nat) → {A : GU X p ℓ} → (R : KripkeRelation (glueCore X) A) →
    (B : GU X p ℓ₂) → (f : KripkeFunction (glueCore X) A (constFamily (glueCore X) A B)) →
    (∀ {q : K.P} (h : K.le q p) (a b : ((glueCore X).S q).El ((glueCore X).resU h A)),
      ((glueCore X).S q).El (R.rel h a b) → ((glueCore X).S q).Eqv _ (f.f h a) (f.f h b)) →
    KripkeFunction (glueCore X) (gQuot ℓ A R) (constFamily (glueCore X) (gQuot ℓ A R) B)
  | 0, _, _, _, f, _ => f
  | _ + 1, _, R, B, f, hf => liftS R B f hf

/-! ## Induction -/

/-- **`Quot.ind` in a positive level**: a family of propositions over the quotient that holds at the classes holds
at every element, since every element is a class on a cover. -/
theorem indS {p : K.P} {ℓ : Nat} {A : GU X p (ℓ + 1)} (R : KripkeRelation (glueCore X) A)
    (β : KripkeFamily (glueCore X) (quotG A R) 0)
    (H : ∀ {q : K.P} (h : K.le q p) (a : GEl (A.code.res h)), (β.fam h ((clsS A R).f h a)).Holds q (K.refl q))
    {q : K.P} (h : K.le q p) (x : GEl ((quotSec A R).res h)) : (β.fam h x).Holds q (K.refl q) := by
  refine (β.fam h x).prop.closed q (K.refl q) (Loc.mono (fun s k ⟨a, ha, r⟩ => ?_)
    (Cd.quot_locally_mk (quotCd_ok (R.sub h)) (h := K.refl q) x.el))
  have r1 : HRel (quotU (R.sub h)) (quotU (R.sub h)) s k k (rs x.val k) (Cd.qmk a) :=
    ⟨Cd.ok_refl _ (quotCd_ok (R.sub h)) _ _, r⟩
  have r2 : HRel (quotU (R.sub h)) (quotU (R.sub (K.trans k h))) s k (K.refl s) (Cd.qmk a)
      (Cd.qmk (GEl.ofRaw (A.code.res h) k a ha).val) :=
    qmk_hrel (A := A.res h) (A₁ := A.res (K.trans k h)) (h := k) (R := R.sub h) (R₁ := R.sub (K.trans k h))
      (A.code.coh q h s k) (R.sub_along h k) (K.refl s) ha (GEl.ofRaw (A.code.res h) k a ha).el
      (GEl.ofRaw_hrel (A.code.res h) k a ha).2
  exact (fam_holds β h (K.trans k h) k x ((clsS A R).f (K.trans k h) (GEl.ofRaw (A.code.res h) k a ha))
    (r1.trans r2)).2 (H (K.trans k h) (GEl.ofRaw (A.code.res h) k a ha))

/-! ## The structure -/

variable (X)

/-- **Quotients of the sheaf model.** -/
def glueFullQuot : FullQuot (glueCore X) where
  quot := fun {_ ℓ} A R => gQuot ℓ A R
  cls := fun {_ ℓ} A R => gCls ℓ A R
  quot_along := fun {p q} h {ℓ A A₁ R R₁} hA hR => by
    cases ℓ with
    | zero => exact hA
    | succ n =>
      exact (codeAlong_iff h (quotG A R) (quotG A₁ R₁)).2 (quotCd_eq ((codeAlong_iff h A A₁).1 hA) hR)
  cls_along := fun {p q} h {ℓ A A₁ R R₁} hA hR => by
    cases ℓ with
    | zero => exact fun _ _ _ r => r
    | succ n => exact clsS_along A R h ((codeAlong_iff h A A₁).1 hA) hR
  sound := fun {p ℓ A} R {q} h a b e => by
    cases ℓ with
    | zero => exact (glueCore X).prop_irrel _ _
    | succ n => exact clsS_sound A R h a b e
  lift := fun {_ ℓ _ _} R B f hf => gLift ℓ R B f hf
  lift_cls := fun {p ℓ ℓ₂ A} R B f hf {q} h a => by
    cases ℓ with
    | zero => exact ((glueCore X).S q).eqv_refl _ _
    | succ n => exact liftS_cls R B f hf h a
  lift_along := fun {p q} h {ℓ ℓ₂ A A₁ R R₁ B B₁ f f₁} hf hf₁ hA _ _ hff => by
    cases ℓ with
    | zero => exact hff
    | succ n => exact liftS_along R B f hf h hf₁ ((codeAlong_iff h A A₁).1 hA) hff
  ind := fun {p ℓ A} R β H {q} h x => by
    cases ℓ with
    | zero => exact H h x
    | succ n =>
      exact (β.fam h x).proof (indS R β (fun h a => GU.holds_of_el _ (H h a)) h x)

end SheafModel
