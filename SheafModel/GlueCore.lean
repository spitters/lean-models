/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullModel
import Sheaf.Glue.Universe

/-!
# The Kripke core of the sheaf model

Let `K` be a preorder with a topology and `X` a level of the universe of sheaves with gluing (`Sheaf.Glue.Level`: a
base family with its elements, amalgamation and cast). The codes of `Sheaf/Glue` have no restriction to a later
stage, so a code of the model at a stage `p` is a *section* of codes of the universe: a code at every stage below `p`,
equal to its later members (`GCode`). This is an element of the universe of `X` in the sense of
`Sheaf/Glue/Universe.lean`.

* `GCode X p`: the coherent sections of codes; `GCode.res`: restriction is reindexing.
* `GEl A`: the elements of the code of the section at its stage.
* `HRel`: two raw elements of two codes are related at a stage below both, and the codes are equal there. All
  relations of the class of full models (`Related`, `CodeAlong`, `ElAlong`) are instances of it
  (`related_iff`, `codeAlong_iff`, `elAlong_iff`).
* `GProp p`: the closed sieves on `p`, the propositions of the model; `GProp.toCode`: the section of the codes of
  proofs.
* `GU X p ℓ`: the codes of level `ℓ`: a section of codes which, for `ℓ = 0`, is the section of a closed sieve. All
  positive levels have the same codes.
* `glueCore X`: the `KripkeCore`. The cast is the cast of the universe, the restriction of an element is the cast of
  its reindexing to the member of the section at the later stage.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Related elements of two codes of the universe -/

section HRel

variable {Bs : Base.{v, u} K} [Base.Strict Bs]

/-- Two raw elements of two codes of the universe are related at a stage below the stages of both, and the codes are
equal there. -/
def HRel {p p' : K.P} (a : UCode Bs p) (b : UCode Bs p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, u} a.L q h) (y : Sec.{v, u} b.L q h') : Prop :=
  Cd.eq a.code b.code q h h' ∧ Cd.rel a.code b.code q h h' x y

variable {p p' p'' : K.P} {a : UCode Bs p} {b : UCode Bs p'} {c : UCode Bs p''} {q : K.P} {h : K.le q p}
  {h' : K.le q p'} {h'' : K.le q p''} {x : Sec.{v, u} a.L q h} {y : Sec.{v, u} b.L q h'}
  {z : Sec.{v, u} c.L q h''}

theorem HRel.symm (r : HRel a b q h h' x y) : HRel b a q h' h y x :=
  ⟨Cd.eq_symm _ _ r.1, Cd.rel_symm _ _ r.2⟩

theorem HRel.trans (r : HRel a b q h h' x y) (r' : HRel b c q h' h'' y z) : HRel a c q h h'' x z :=
  ⟨Cd.eq_trans _ _ _ r.1 r'.1, Cd.rel_trans _ _ _ r.1 r'.1 r.2 r'.2⟩

theorem HRel.mono (r : HRel a b q h h' x y) (s : K.P) (k : K.le s q) :
    HRel a b s (K.trans k h) (K.trans k h') (rs x k) (rs y k) :=
  ⟨Cd.eq_mono _ _ q h h' r.1 s k, Cd.rel_mono _ _ q h h' x y r.2 s k⟩

/-- The relation has local character. -/
theorem HRel.loc (H : Loc q (fun s k => HRel a b s (K.trans k h) (K.trans k h') (rs x k) (rs y k))) :
    HRel a b q h h' x y :=
  ⟨Cd.eq_loc _ _ q h h' (Loc.mono (fun _ _ r => r.1) H), Cd.rel_loc _ _ q h h' x y (Loc.mono (fun _ _ r => r.2) H)⟩

/-- An element is related to itself. -/
theorem HRel.refl (hx : Cd.el a.code q h x) : HRel a a q h h x x :=
  ⟨Cd.ok_refl a.code a.ok q h, Cd.el_rel a.code hx⟩

/-- An element is related to its cast. -/
theorem HRel.coe (S : Base.Amalg Bs) (e : Cd.eq a.code b.code q h h') (hx : Cd.el a.code q h x) :
    HRel a b q h h' x (Cd.coe S a.ok b.ok e x hx) :=
  ⟨e, Cd.coe_rel S a.ok b.ok e hx⟩

end HRel

/-! ## Sections of codes -/

/-- **A code of the sheaf model at a stage**: a code of the universe at every stage below, equal to its later
members. -/
structure GCode (X : Glue.Level.{v, u} K) (p : K.P) : Type (max v u + 1) where
  /-- The code at every stage below. -/
  sec : USec X.Bs p
  coh : ∀ s (k : K.le s p) t (kt : K.le t s),
    Cd.eq (sec s k).code (sec t (K.trans kt k)).code t kt (K.refl t)

namespace GCode

variable {X : Glue.Level.{v, u} K} {p : K.P}

/-- The code at the stage itself. -/
abbrev top (A : GCode X p) : UCode X.Bs p := A.sec p (K.refl p)

/-- The restriction of a section of codes is its reindexing. -/
def res (A : GCode X p) {q : K.P} (h : K.le q p) : GCode X q where
  sec := fun s k => A.sec s (K.trans k h)
  coh := fun s k t kt => A.coh s (K.trans k h) t kt

/-- The code at the stage is equal to the member at a later stage. -/
theorem coh_top (A : GCode X p) {q : K.P} (h : K.le q p) :
    Cd.eq A.top.code (A.sec q h).code q h (K.refl q) :=
  A.coh p (K.refl p) q h

/-- The members at two stages are equal below both. -/
theorem coh2 (A : GCode X p) {s s' t : K.P} (k : K.le s p) (k' : K.le s' p) (kt : K.le t s) (kt' : K.le t s') :
    Cd.eq (A.sec s k).code (A.sec s' k').code t kt kt' :=
  Cd.eq_trans _ _ _ (A.coh s k t kt) (Cd.eq_symm _ _ (A.coh s' k' t kt'))

end GCode

/-- **An element of a code of the sheaf model**: an element of the code at the stage. -/
structure GEl {X : Glue.Level.{v, u} K} {p : K.P} (A : GCode X p) : Type (max v u + 1) where
  /-- The raw element. -/
  val : Sec.{v, u} A.top.L p (K.refl p)
  el : Cd.el A.top.code p (K.refl p) val

namespace GEl

variable {X : Glue.Level.{v, u} K} {p : K.P} {A : GCode X p}

theorem hrel (x : GEl A) : HRel A.top A.top p (K.refl p) (K.refl p) x.val x.val :=
  HRel.refl x.el

/-- A raw element of the code at the stage, at a later stage, as an element of the restricted section: the cast to
the member at the later stage. -/
def ofRaw (A : GCode X p) {q : K.P} (h : K.le q p) (x : Sec.{v, u} A.top.L q h)
    (hx : Cd.el A.top.code q h x) : GEl (A.res h) where
  val := Cd.coe X.am A.top.ok (A.sec q h).ok (A.coh_top h) x hx
  el := Cd.coe_el X.am A.top.ok (A.sec q h).ok (A.coh_top h) hx

theorem ofRaw_hrel (A : GCode X p) {q : K.P} (h : K.le q p) (x : Sec.{v, u} A.top.L q h)
    (hx : Cd.el A.top.code q h x) :
    HRel A.top (A.res h).top q h (K.refl q) x (ofRaw A h x hx).val :=
  HRel.coe X.am (A.coh_top h) hx

/-- An element of the restricted section as a raw element of the code at the stage: the cast back. -/
def raw {q : K.P} {h : K.le q p} (y : GEl (A.res h)) : Sec.{v, u} A.top.L q h :=
  Cd.coe X.am (A.sec q h).ok A.top.ok (Cd.eq_symm _ _ (A.coh_top h)) y.val y.el

theorem raw_el {q : K.P} {h : K.le q p} (y : GEl (A.res h)) : Cd.el A.top.code q h y.raw :=
  Cd.coe_el X.am (A.sec q h).ok A.top.ok (Cd.eq_symm _ _ (A.coh_top h)) y.el

theorem raw_hrel {q : K.P} {h : K.le q p} (y : GEl (A.res h)) :
    HRel (A.res h).top A.top q (K.refl q) h y.val y.raw :=
  HRel.coe X.am (Cd.eq_symm _ _ (A.coh_top h)) y.el

end GEl

/-! ## Propositions -/

/-- **A proposition of the sheaf model at a stage**: a closed sieve. -/
structure GProp (p : K.P) : Type (max v u + 1) where
  /-- The stages below at which the proposition holds. -/
  P : ∀ q, K.le q p → Prop
  mono : ∀ q (h : K.le q p), P q h → ∀ s (k : K.le s q), P s (K.trans k h)
  closed : ∀ q (h : K.le q p), Loc q (fun s k => P s (K.trans k h)) → P q h

namespace GProp

variable {p : K.P}

/-- The restriction of a closed sieve. -/
def res (A : GProp.{v, u} p) {q : K.P} (h : K.le q p) : GProp.{v, u} q where
  P := fun s k => A.P s (K.trans k h)
  mono := fun s k H t kt => A.mono s (K.trans k h) H t kt
  closed := fun s k H => A.closed s (K.trans k h) H

variable (X : Glue.Level.{v, u} K)

/-- The code of the proofs of a closed sieve. -/
def code (A : GProp.{v, u} p) : UCode X.Bs p :=
  ⟨_, Cd.prf A.P, ⟨A.closed, A.mono⟩⟩

/-- The section of the codes of proofs of a closed sieve. -/
def toCode (A : GProp.{v, u} p) : GCode X p where
  sec := fun _ k => (A.res k).code X
  coh := fun _ _ _ _ => Loc.unit fun _ _ => Iff.rfl

theorem toCode_res (A : GProp.{v, u} p) {q : K.P} (h : K.le q p) : (A.res h).toCode X = (A.toCode X).res h :=
  rfl

end GProp

/-! ## The codes of a level -/

/-- **The codes of level `ℓ` at a stage**: a section of codes; in level `0` it is the section of a closed sieve.
The positive levels have the same codes. -/
structure GU (X : Glue.Level.{v, u} K) (p : K.P) (ℓ : Nat) : Type (max v u + 1) where
  /-- The section of codes. -/
  code : GCode X p
  /-- In level `0`, the closed sieve. -/
  pr : ℓ = 0 → { P : GProp.{v, u} p // code = P.toCode X }

namespace GU

variable {X : Glue.Level.{v, u} K} {p : K.P}

/-- A section of codes as a code of a positive level. -/
def ofCode {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A : GCode X p) : GU X p ℓ :=
  ⟨A, fun e => absurd hℓ (e ▸ Nat.not_succ_le_zero 0)⟩

/-- A closed sieve as a code of level `0`. -/
def ofProp (P : GProp.{v, u} p) : GU X p 0 :=
  ⟨P.toCode X, fun _ => ⟨P, rfl⟩⟩

/-- The closed sieve of a code of level `0`. -/
def prop (A : GU X p 0) : GProp.{v, u} p := (A.pr rfl).1

theorem code_eq (A : GU X p 0) : A.code = A.prop.toCode X := (A.pr rfl).2

/-- The restriction of a code. -/
def res {ℓ : Nat} (A : GU X p ℓ) {q : K.P} (h : K.le q p) : GU X q ℓ :=
  ⟨A.code.res h, fun e => ⟨((A.pr e).1).res h, congrArg (fun c => c.res h) (A.pr e).2⟩⟩

end GU

/-! ## The setoid model at a stage -/

section Core

variable (X : Glue.Level.{v, u} K)

/-- The setoid model of the sheaf model at a stage. -/
def glueSetoid (p : K.P) : SetoidCore.{max v u + 1} where
  U := GU X p
  El := fun A => GEl A.code
  Eqv := fun A x y => Cd.rel A.code.top.code A.code.top.code p (K.refl p) (K.refl p) x.val y.val
  eqv_equiv := fun A =>
    ⟨fun x => Cd.el_rel _ x.el, fun r => Cd.rel_symm _ _ r,
      fun r r' => Cd.rel_trans _ _ _ (Cd.ok_refl _ A.code.top.ok _ _) (Cd.ok_refl _ A.code.top.ok _ _) r r'⟩
  CodeEq := fun A B => Cd.eq A.code.top.code B.code.top.code p (K.refl p) (K.refl p)
  codeEq_equiv := fun _ =>
    ⟨fun A => Cd.ok_refl _ A.code.top.ok _ _, fun e => Cd.eq_symm _ _ e, fun e e' => Cd.eq_trans _ _ _ e e'⟩
  cast := fun {_ A B} c x =>
    ⟨Cd.coe X.am A.code.top.ok B.code.top.ok c x.val x.el, Cd.coe_el X.am A.code.top.ok B.code.top.ok c x.el⟩
  cast_eqv := fun {_ A B} c {x y} r => Cd.coe_congr X.am A.code.top.ok B.code.top.ok c x.el y.el r
  cast_refl := fun {_ A} c x => Cd.coe_refl X.am A.code.top.ok c x.el
  cast_trans := fun {_ A B C} h₁ h₂ h₃ x =>
    Cd.coe_trans X.am A.code.top.ok B.code.top.ok C.code.top.ok h₁ h₂ h₃ x.el

variable {X}

/-- The heterogeneous relation of the setoid model is the relation of the codes. -/
theorem hEqv_iff {p : K.P} {ℓ : Nat} {A B : GU X p ℓ} (c : (glueSetoid X p).CodeEq A B) (x : GEl A.code)
    (y : GEl B.code) :
    (glueSetoid X p).HEqv c x y ↔ Cd.rel A.code.top.code B.code.top.code p (K.refl p) (K.refl p) x.val y.val :=
  ⟨fun r => (HRel.trans (HRel.coe X.am c x.el) ⟨Cd.ok_refl _ B.code.top.ok _ _, r⟩).2,
    fun r => ((HRel.coe X.am c x.el).symm.trans ⟨c, r⟩).2⟩

/-- **`Related` is `HRel`.** -/
theorem related_iff {p : K.P} {ℓ : Nat} {A B : GU X p ℓ} (x : GEl A.code) (y : GEl B.code) :
    Related (glueSetoid X p) (A := A) (B := B) x y ↔
      HRel A.code.top B.code.top p (K.refl p) (K.refl p) x.val y.val :=
  ⟨fun r => r.elim fun c r => ⟨c, (hEqv_iff c x y).1 r⟩, fun r => ⟨r.1, (hEqv_iff r.1 x y).2 r.2⟩⟩

/-- The restriction of an element: the cast of its reindexing to the member of the section at the later stage. -/
def gResEl {p q : K.P} (h : K.le q p) {A : GCode X p} (x : GEl A) : GEl (A.res h) :=
  GEl.ofRaw A h (rs x.val h) (Cd.el_mono _ x.el q h)

theorem gResEl_hrel {p q : K.P} (h : K.le q p) {A : GCode X p} (x : GEl A) :
    HRel A.top (A.res h).top q h (K.refl q) (rs x.val h) (gResEl h x).val :=
  GEl.ofRaw_hrel A h _ _

theorem gRes_eq {p q : K.P} (h : K.le q p) {A B : GCode X p}
    (c : Cd.eq A.top.code B.top.code p (K.refl p) (K.refl p)) :
    Cd.eq (A.res h).top.code (B.res h).top.code q (K.refl q) (K.refl q) :=
  Cd.eq_trans _ _ _ (Cd.eq_symm _ _ (A.coh_top h))
    (Cd.eq_trans _ _ _ (Cd.eq_mono _ _ p _ _ c q h) (B.coh_top h))

variable (X)

/-- **The Kripke core of the sheaf model** over a level of the universe of sheaves with gluing. -/
def glueCore : KripkeCore.{v, max v u + 1} K where
  S := glueSetoid X
  resU := fun h _ A => A.res h
  resEl := fun h _ _ x => gResEl h x
  resU_congr := fun h _ _ _ c => gRes_eq h c
  resEl_hEqv := fun h _ A B c x y r =>
    (hEqv_iff _ _ _).2 (((gResEl_hrel h x).symm.trans
      ((HRel.mono ⟨c, (hEqv_iff c x y).1 r⟩ _ h).trans (gResEl_hrel h y))).2)
  resU_refl := fun A => Cd.ok_refl _ A.code.top.ok _ _
  resEl_refl := fun {_ _ A} x => (hEqv_iff _ _ _).2 ((gResEl_hrel (K.refl _) x).symm).2
  resU_trans := fun _ _ _ A => Cd.ok_refl _ (A.code.sec _ _).ok _ _
  resEl_trans := fun {_ _ _} h h' {_ A} x =>
    (hEqv_iff _ _ _).2 (((gResEl_hrel h' (gResEl h x)).symm.trans
      (((gResEl_hrel h x).symm.mono _ h').trans (gResEl_hrel (K.trans h' h) x))).2)
  prop_irrel := fun {p A} x y => by
    have H : ∀ (c : GCode X p) (P : GProp.{v, u} p), c = P.toCode X → ∀ x y : GEl c,
        Cd.rel c.top.code c.top.code p (K.refl p) (K.refl p) x.val y.val := by
      intro c P e
      subst e
      exact fun x y => Loc.unit fun s k => ⟨x.el s k, y.el s k⟩
    exact H A.code A.prop A.code_eq x y

variable {X}

/-! ## The relations of the class in terms of the codes -/

section Bridge

variable {p q : K.P} {ℓ : Nat}

/-- **`CodeAlong` is the equality of the codes at the later stage.** -/
theorem codeAlong_iff (h : K.le q p) (A : GU X p ℓ) (A₁ : GU X q ℓ) :
    CodeAlong (glueCore X) h A A₁ ↔ Cd.eq A.code.top.code A₁.code.top.code q h (K.refl q) :=
  ⟨fun c => Cd.eq_trans _ _ _ (A.code.coh_top h) c,
    fun c => Cd.eq_trans _ _ _ (Cd.eq_symm _ _ (A.code.coh_top h)) c⟩

/-- **`ElAlong` is `HRel` of the reindexed element.** -/
theorem elAlong_iff (h : K.le q p) {A : GU X p ℓ} {A₁ : GU X q ℓ} (x : GEl A.code) (x₁ : GEl A₁.code) :
    ElAlong (glueCore X) h (A := A) (A₁ := A₁) x x₁ ↔
      HRel A.code.top A₁.code.top q h (K.refl q) (rs x.val h) x₁.val :=
  ⟨fun r => (gResEl_hrel h x).trans ((related_iff (A := A.res h) (B := A₁) _ _).1 r),
    fun r => (related_iff (A := A.res h) (B := A₁) _ _).2 ((gResEl_hrel h x).symm.trans r)⟩

/-- The relation of the setoid model is `HRel`. -/
theorem eqv_iff {A : GU X p ℓ} (x y : GEl A.code) :
    (glueSetoid X p).Eqv A x y ↔ HRel A.code.top A.code.top p (K.refl p) (K.refl p) x.val y.val :=
  ⟨fun r => ⟨Cd.ok_refl _ A.code.top.ok _ _, r⟩, fun r => r.2⟩

end Bridge

/-! ## Propositions and their elements -/

section Props

variable {p : K.P}

/-- The element of the code of proofs of a closed sieve that holds at the stage. -/
def GProp.elem (P : GProp.{v, u} p) (H : P.P p (K.refl p)) : GEl (P.toCode X) where
  val := fun _ _ => PUnit.unit
  el := fun s k => P.mono p (K.refl p) H s k

/-- A closed sieve with an element holds at the stage. -/
theorem GProp.holds_of_el (P : GProp.{v, u} p) (x : GEl (P.toCode X)) : P.P p (K.refl p) :=
  x.el p (K.refl p)

/-- A code of level `0` holds at a later stage. -/
def GU.Holds (A : GU X p 0) (q : K.P) (h : K.le q p) : Prop := A.prop.P q h

/-- The element of a code of level `0` that holds at the stage. -/
def GU.proof (A : GU X p 0) (H : A.Holds p (K.refl p)) : GEl A.code :=
  A.code_eq ▸ A.prop.elem H

/-- A code of level `0` with an element holds at the stage. -/
theorem GU.holds_of_el (A : GU X p 0) (x : GEl A.code) : A.Holds p (K.refl p) := by
  have H : ∀ (c : GCode X p) (P : GProp.{v, u} p), c = P.toCode X → GEl c → P.P p (K.refl p) := by
    intro c P e
    subst e
    exact fun x => P.holds_of_el x
  exact H A.code A.prop A.code_eq x

/-- The equality of two codes of level `0` at two stages, at a stage below both: the two sieves agree on a cover. -/
theorem GU.eq_iff_holds {p' : K.P} (A : GU X p 0) (B : GU X p' 0) (q : K.P) (h : K.le q p) (h' : K.le q p') :
    Cd.eq A.code.top.code B.code.top.code q h h' ↔
      Loc q (fun s k => A.Holds s (K.trans k h) ↔ B.Holds s (K.trans k h')) := by
  have H : ∀ (c : GCode X p) (P : GProp.{v, u} p), c = P.toCode X → ∀ (c' : GCode X p') (P' : GProp.{v, u} p'),
      c' = P'.toCode X → (Cd.eq c.top.code c'.top.code q h h' ↔
        Loc q (fun s k => P.P s (K.trans k h) ↔ P'.P s (K.trans k h'))) := by
    intro c P e c' P' e'
    subst e
    subst e'
    exact Iff.rfl
  exact H A.code A.prop A.code_eq B.code B.prop B.code_eq

/-- Two codes of level `0` at a stage are equal when they hold at the same later stages. -/
theorem GU.codeEq_of_iff (A B : GU X p 0) (H : ∀ q (h : K.le q p), A.Holds q h ↔ B.Holds q h) :
    (glueSetoid X p).CodeEq A B :=
  (GU.eq_iff_holds A B p (K.refl p) (K.refl p)).2 (Loc.unit fun s _ => H s _)

/-- Equal codes of level `0` hold at the same later stages. -/
theorem GU.holds_iff_of_eq {p' : K.P} (A : GU X p 0) (B : GU X p' 0) (q : K.P) (h : K.le q p) (h' : K.le q p')
    (e : Cd.eq A.code.top.code B.code.top.code q h h') : A.Holds q h ↔ B.Holds q h' :=
  ⟨fun H => B.prop.closed q h' (Loc.mono (fun s k E => E.1 (A.prop.mono q h H s k))
      ((GU.eq_iff_holds A B q h h').1 e)),
    fun H => A.prop.closed q h (Loc.mono (fun s k E => E.2 (B.prop.mono q h' H s k))
      ((GU.eq_iff_holds A B q h h').1 e))⟩

theorem GU.holds_res (A : GU X p 0) {q : K.P} (h : K.le q p) (s : K.P) (k : K.le s q) :
    (A.res h).Holds s k ↔ A.Holds s (K.trans k h) :=
  Iff.rfl

end Props

end Core

end SheafModel
