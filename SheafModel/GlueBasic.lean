/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueLevel
import Sheaf.Glue.UniverseLaws

/-!
# The sheaf model: unit, equality, the universe of propositions, extensionality of propositions, the empty type

Parts of the instance of the class of full models (`SheafModel/FullModel.lean`) for the Kripke core `glueCore X` of
the sheaf model.

* `glueFullUnit X`: the unit type, the code of proofs of the true proposition.
* `glueFullEq X`: equality of two elements of a code is the closed sieve of the stages at which they are related
  (`eqProp`).
* `glueFullUniv K`: the universe of propositions of the level of the model. Its code is the base code of the type of
  propositions; an element is a closed sieve, and two elements are related when they agree on a cover.
* `glue_prop_ext X`: extensionality of propositions.
* `glueFullEmpty X`: the empty type, the closed sieve of the stages that the empty sieve covers; where it has an
  element every code has one, the amalgamation of the empty family.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K]

/-! ## The unit type -/

section Unit

variable (X : Glue.Level.{v, u} K)

/-- The section of codes of the unit type. -/
def unitCode (p : K.P) : GCode X p where
  sec := fun s _ => ⟨_, Cd.unitc X.Bs s, Cd.unitc_ok s⟩
  coh := fun _ _ _ _ => Loc.unit fun _ _ => Iff.rfl

/-- **The unit type of the sheaf model** in every positive level. -/
def glueFullUnit : FullUnit (glueCore X) where
  unit := fun p _ hℓ => GU.ofCode hℓ (unitCode X p)
  star := fun p _ _ => ⟨fun _ _ => PUnit.unit, Cd.el_unitc p p (K.refl p) _⟩
  unit_eqv := fun _ _ _ => Loc.unit fun _ _ => ⟨True.intro, True.intro⟩
  unit_along := fun h _ _ =>(codeAlong_iff h _ _).2 (Loc.unit fun _ _ => Iff.rfl)

end Unit

/-! ## Equality -/

section Eq

variable {X : Glue.Level.{v, u} K}

/-- The closed sieve of the stages at which two elements of a code are related. -/
def eqProp {p : K.P} {ℓ : Nat} (A : GU X p ℓ) (x y : GEl A.code) : GProp.{v, u} p where
  P := fun q h => Cd.rel A.code.top.code A.code.top.code q h h (rs x.val h) (rs y.val h)
  mono := fun q h H s k => Cd.rel_mono _ _ q h h _ _ H s k
  closed := fun q h H => Cd.rel_loc _ _ q h h _ _ H

/-- The code of the equality of two elements. -/
def eqCode {p : K.P} {ℓ : Nat} (A : GU X p ℓ) (x y : GEl A.code) : GU X p 0 :=
  ⟨(eqProp A x y).toCode X, fun _ => ⟨_, rfl⟩⟩

/-- The equalities of elements that are restrictions of each other are equal codes. -/
theorem eqCode_along {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : GU X p ℓ} {A₁ : GU X q ℓ} {x y : GEl A.code}
    {x₁ y₁ : GEl A₁.code} (rx : ElAlong (glueCore X) h (A := A) (A₁ := A₁) x x₁)
    (ry : ElAlong (glueCore X) h (A := A) (A₁ := A₁) y y₁) :
    CodeAlong (glueCore X) h (eqCode A x y) (eqCode A₁ x₁ y₁) := by
  have hx := (elAlong_iff h (A := A) (A₁ := A₁) x x₁).1 rx
  have hy := (elAlong_iff h (A := A) (A₁ := A₁) y y₁).1 ry
  refine (codeAlong_iff h _ _).2 ?_
  show Loc q (fun s k => (eqProp A x y).P s (K.trans k h) ↔ (eqProp A₁ x₁ y₁).P s (K.trans k (K.refl q)))
  refine Loc.unit fun s k => ⟨fun r => ?_, fun r => ?_⟩
  · have r' : HRel A.code.top A.code.top s (K.trans k h) (K.trans k h) (rs x.val (K.trans k h))
        (rs y.val (K.trans k h)) := ⟨Cd.ok_refl _ A.code.top.ok _ _, r⟩
    exact (((hx.mono s k).symm.trans r').trans (hy.mono s k)).2
  · have r' : HRel A₁.code.top A₁.code.top s (K.trans k (K.refl q)) (K.trans k (K.refl q)) (rs x₁.val k)
        (rs y₁.val k) := ⟨Cd.ok_refl _ A₁.code.top.ok _ _, r⟩
    exact ((hx.mono s k).trans (r'.trans (hy.mono s k).symm)).2

variable (X)

/-- **Equality in the sheaf model.** -/
def glueFullEq : FullEq (glueCore X) where
  eq := fun A x y => eqCode A x y
  eq_intro := fun {_ _ A x y} r => (eqProp A x y).elem r
  eq_elim := fun {_ _ A x y} e => (eqProp A x y).holds_of_el e
  eq_along := fun h _ _ _ _ _ _ _ rx ry => eqCode_along h rx ry

end Eq

/-! ## The universe of propositions -/

section Univ

variable (K) [XE : ExtraBase.{v, u} K]

/-- The section of codes of the type of propositions. -/
def omegaCode (p : K.P) : GCode (modelLevelE.{v, u} K) p where
  sec := fun s _ => ⟨_, Cd.base (omegaT.{v, u} K s), fun _ _ => True.intro⟩
  coh := fun _ _ _ _ => True.intro

variable {K}

/-- The raw element of an element of the type of propositions is a closed sieve. -/
theorem omegaCode_el {p : K.P} (a : GEl (omegaCode.{v, u} K p)) : OEl.{v, u} a.val :=
  a.el

/-- A proposition of the model as an element of the type of propositions. -/
def omegaIn {p : K.P} (A : GU (modelLevelE.{v, u} K) p 0) : GEl (omegaCode.{v, u} K p) where
  val := fun s k => ⟨A.Holds s k⟩
  el := ⟨fun s k t kt a => A.prop.mono s k a t kt, fun s k a => A.prop.closed s k a⟩

/-- The closed sieve of an element of the type of propositions. -/
def omegaGProp {p : K.P} (a : GEl (omegaCode.{v, u} K p)) : GProp.{v, u} p where
  P := fun q k => (a.val q k).down
  mono := fun q h H s k => (omegaCode_el a).1 q h s k H
  closed := fun q h H => (omegaCode_el a).2 q h H

/-- An element of the type of propositions as a proposition of the model. -/
def omegaOut {p : K.P} (a : GEl (omegaCode.{v, u} K p)) : GU (modelLevelE.{v, u} K) p 0 :=
  ⟨(omegaGProp a).toCode _, fun _ => ⟨_, rfl⟩⟩

theorem omegaOut_in {p : K.P} (A : GU (modelLevelE.{v, u} K) p 0) :
    (glueSetoid (modelLevelE.{v, u} K) p).CodeEq (omegaOut (omegaIn A)) A :=
  GU.codeEq_of_iff _ A fun _ _ => Iff.rfl

/-- Two elements of the type of propositions are related exactly when their propositions are equal codes: both say
that the two sieves agree on a cover. -/
theorem omega_eqv {p : K.P} (x y : GEl (omegaCode.{v, u} K p)) :
    Cd.rel (omegaCode.{v, u} K p).top.code (omegaCode.{v, u} K p).top.code p (K.refl p) (K.refl p) x.val y.val ↔
      (glueSetoid (modelLevelE.{v, u} K) p).CodeEq (omegaOut x) (omegaOut y) :=
  Iff.rfl

/-- The relation of two elements of the type of propositions at two stages is the equality of their codes. -/
theorem omegaOut_eq {p q : K.P} (h : K.le q p) (a : GEl (omegaCode.{v, u} K p)) (a₁ : GEl (omegaCode.{v, u} K q))
    (r : Cd.rel (omegaCode.{v, u} K p).top.code (omegaCode.{v, u} K q).top.code q h (K.refl q) (rs a.val h)
      a₁.val) :
    Cd.eq (omegaOut a).code.top.code (omegaOut a₁).code.top.code q h (K.refl q) :=
  r

variable (K)

/-- The only level below `1` is `0`. -/
theorem not_succ_lt_one {ℓ : Nat} (h : ℓ + 1 < 1) : False :=
  Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)

/-- **The universe of propositions of the sheaf model**: the code of the type of propositions. -/
def glueFullUniv : FullUniv (modelCoreE.{v, u} K) 1 where
  univ := fun p ℓ _ => GU.ofCode (Nat.succ_le_succ (Nat.zero_le ℓ)) (omegaCode.{v, u} K p)
  univIn := fun {_ ℓ} h A =>
    match ℓ, h, A with
    | 0, _, A => omegaIn A
    | _ + 1, h, _ => absurd h not_succ_lt_one
  univOut := fun {_ ℓ} h a =>
    match ℓ, h with
    | 0, _ => omegaOut a
    | _ + 1, h => absurd h not_succ_lt_one
  univOut_in := fun {_ ℓ} h A =>
    match ℓ, h, A with
    | 0, _, A => omegaOut_in A
    | _ + 1, h, _ => absurd h not_succ_lt_one
  univ_eqv := fun {_ ℓ} h x y =>
    match ℓ, h with
    | 0, _ => omega_eqv x y
    | _ + 1, h => absurd h not_succ_lt_one
  univ_along := fun hq _ _ => (codeAlong_iff hq _ _).2 True.intro
  univOut_along := fun {_ _} hq {ℓ} h a a₁ r =>
    match ℓ, h with
    | 0, _ => (codeAlong_iff hq _ _).2 (omegaOut_eq hq a a₁ ((elAlong_iff hq
        (A := GU.ofCode (Nat.le_refl 1) (omegaCode.{v, u} K _))
        (A₁ := GU.ofCode (Nat.le_refl 1) (omegaCode.{v, u} K _)) a a₁).1 r).2)
    | _ + 1, h => absurd h not_succ_lt_one

end Univ

/-! ## Extensionality of propositions -/

section PropExt

variable (X : Glue.Level.{v, u} K)

/-- **Extensionality of propositions in the sheaf model**: two propositions that imply each other at every later
stage are equal codes. -/
theorem glue_prop_ext {p : K.P} {A B : GU X p 0}
    (H₁ : ∀ {q : K.P} (h : K.le q p), GEl (A.res h).code → GEl (B.res h).code)
    (H₂ : ∀ {q : K.P} (h : K.le q p), GEl (B.res h).code → GEl (A.res h).code) :
    (glueSetoid X p).CodeEq A B :=
  GU.codeEq_of_iff A B fun _ h =>
    ⟨fun a => GU.holds_of_el (B.res h) (H₁ h (GU.proof (A.res h) a)),
      fun b => GU.holds_of_el (A.res h) (H₂ h (GU.proof (B.res h) b))⟩

/-- The statement is the field `prop_ext` of the class for the core `glueCore X`. -/
example : ∀ {p : K.P} {A B : ((glueCore X).S p).U 0},
    (∀ {q : K.P} (h : K.le q p), ((glueCore X).S q).El ((glueCore X).resU h A) →
      ((glueCore X).S q).El ((glueCore X).resU h B)) →
    (∀ {q : K.P} (h : K.le q p), ((glueCore X).S q).El ((glueCore X).resU h B) →
      ((glueCore X).S q).El ((glueCore X).resU h A)) → ((glueCore X).S p).CodeEq A B :=
  glue_prop_ext X

end PropExt

/-! ## The empty type -/

section Empty

variable (X : Glue.Level.{v, u} K)

/-- The closed sieve of the stages that the empty sieve covers. -/
def botProp (p : K.P) : GProp.{v, u} p where
  P := fun q _ => Bot q
  mono := fun _ _ H s k => Loc.res H s k
  closed := fun _ _ H => Loc.join H

/-- The code of the empty type, in every level. Its member at a stage is `Cd.emptyc`. -/
def emptyCode (p : K.P) (ℓ : Nat) : GU X p ℓ :=
  ⟨(botProp p).toCode X, fun _ => ⟨_, rfl⟩⟩

example (p : K.P) (ℓ : Nat) : (emptyCode X p ℓ).code.top.code = Cd.emptyc X.Bs p :=
  rfl

variable {X} in
/-- Where the empty type has an element, the empty sieve covers the stage. -/
theorem bot_of_empty {p : K.P} {ℓ : Nat} (x : GEl (emptyCode X p ℓ).code) : Bot p :=
  x.el p (K.refl p)

/-- **The empty type of the sheaf model**: where it has an element every code has one, the amalgamation of the
empty family, and all elements are related there. -/
def glueFullEmpty : FullEmpty (glueCore X) where
  empty := fun p ℓ => emptyCode X p ℓ
  empty_along := fun h _ => (codeAlong_iff h _ _).2 (Loc.unit fun _ _ => Iff.rfl)
  absurd := fun {p _ _} T x =>
    ⟨(Cd.botElem T.code.top.code (Cd.elGl X.am T.code.top.ok) (K.refl p) (bot_of_empty x)).1,
      (Cd.botElem T.code.top.code (Cd.elGl X.am T.code.top.ok) (K.refl p) (bot_of_empty x)).2⟩
  absurd_eqv := fun {p _ _} _ x _ => Cd.rel_of_bot _ _ p _ _ _ _ (bot_of_empty x)

end Empty

end SheafModel
