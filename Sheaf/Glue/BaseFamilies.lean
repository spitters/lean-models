/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.Glue.Basic

/-!
# Base families: the sum, the type of propositions, the one-code family

Let `K` be a preorder with a topology. A base family (`Base`) with elements (`Base.Strict`), amalgamation and cast
(`Base.Amalg`) is the interface of the base types of the universe of sheaves with gluing. This file has three
constructions of such families.

* `Base.sum B₁ B₂`: the base codes at a stage are the codes of `B₁` and the codes of `B₂`. On two codes of the same
  family the relation of elements and the equality of codes are those of the family. Two codes of different families
  are equal, and all their raw elements are related, exactly where the empty sieve covers (`Bot`); local character
  forces this. The cast between codes of different families is the amalgamation of the empty family
  (`Base.Amalg.sum`).
* `Base.omega`: the type of propositions. There is one code at every stage and a local value is a proposition, so a
  raw element at `q` is a family of propositions over the stages below `q`. Two raw elements are related when, on a
  cover, they agree at every stage. The elements are the closed sieves: the families that are monotone and that hold
  at a stage when they hold on a cover of it (`Base.omegaStrict`, `Base.omega_holds_closed`). The amalgamation of a
  compatible family over a cover holds at a stage when, on a cover of that stage, every member holds at its own
  stage (`Base.Amalg.omega`). The elements "true" and "the empty sieve covers" are related at `q` exactly when the
  empty sieve covers `q` (`Base.omega_r_top_bot`).
* `Base.single`: one code at every stage with one local value.
-/

set_option autoImplicit false

universe v u

namespace Sheaf.Glue

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## The sum of two base families -/

section Sum

variable (B₁ B₂ : Base.{v, u} K)

/-- The local values of the sum of two base families. -/
def Base.sumL {p : K.P} : B₁.T p ⊕ B₂.T p → ∀ q, K.le q p → Type (max v u)
  | .inl a => B₁.L a
  | .inr b => B₂.L b

/-- The relation of elements of the sum of two base families: that of the family on two codes of the same family,
and "the empty sieve covers" on codes of different families. -/
def Base.sumR : {p p' : K.P} → (t : B₁.T p ⊕ B₂.T p) → (t' : B₁.T p' ⊕ B₂.T p') → (q : K.P) → (h : K.le q p) →
    (h' : K.le q p') → Sec.{v, u} (Base.sumL B₁ B₂ t) q h → Sec.{v, u} (Base.sumL B₁ B₂ t') q h' → Prop
  | _, _, .inl a, .inl b, q, h, h', x, y => B₁.r a b q h h' x y
  | _, _, .inl _, .inr _, q, _, _, _, _ => Bot q
  | _, _, .inr _, .inl _, q, _, _, _, _ => Bot q
  | _, _, .inr a, .inr b, q, h, h', x, y => B₂.r a b q h h' x y

/-- The equality of codes of the sum of two base families: that of the family on two codes of the same family, and
"the empty sieve covers" on codes of different families. -/
def Base.sumE : {p p' : K.P} → B₁.T p ⊕ B₂.T p → B₁.T p' ⊕ B₂.T p' → (q : K.P) → K.le q p → K.le q p' → Prop
  | _, _, .inl a, .inl b, q, h, h' => B₁.e a b q h h'
  | _, _, .inl _, .inr _, q, _, _ => Bot q
  | _, _, .inr _, .inl _, q, _, _ => Bot q
  | _, _, .inr a, .inr b, q, h, h' => B₂.e a b q h h'

variable {B₁ B₂}

/-- Where the empty sieve covers, every property of the stages below holds on a cover. -/
theorem Bot.loc {q : K.P} (H : Bot q) (G : ∀ s, K.le s q → Prop) : Loc q G :=
  Loc.mono (G := fun _ _ => False) (fun _ _ F => F.elim) H

theorem Bot.mono {q : K.P} (H : Bot q) (s : K.P) (k : K.le s q) : Bot s :=
  Loc.res (G := fun _ _ => False) H s k

theorem Bot.join {q : K.P} (H : Loc q (fun s _ => Bot s)) : Bot q :=
  Loc.join (G := fun _ _ => False) H

/-- Where the empty sieve covers, all raw elements are related. -/
theorem Base.r_of_bot (Bs : Base.{v, u} K) {p p' : K.P} (t : Bs.T p) (t' : Bs.T p') {q : K.P} (h : K.le q p)
    (h' : K.le q p') (x : Sec.{v, u} (Bs.L t) q h) (y : Sec.{v, u} (Bs.L t') q h') (H : Bot q) :
    Bs.r t t' q h h' x y :=
  Bs.r_loc (Bot.loc H _)

/-- Where the empty sieve covers, all base codes are equal. -/
theorem Base.e_of_bot (Bs : Base.{v, u} K) {p p' : K.P} (t : Bs.T p) (t' : Bs.T p') {q : K.P} (h : K.le q p)
    (h' : K.le q p') (H : Bot q) : Bs.e t t' q h h' :=
  Bs.e_loc (Bot.loc H _)

theorem Base.sumR_mono {p p' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {q : K.P} {h : K.le q p}
    {h' : K.le q p'} {x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h} {y : Sec.{v, u} (Base.sumL B₁ B₂ t') q h'}
    (H : Base.sumR B₁ B₂ t t' q h h' x y) (s : K.P) (k : K.le s q) :
    Base.sumR B₁ B₂ t t' s (K.trans k h) (K.trans k h') (rs x k) (rs y k) := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact B₁.r_mono H s k
    | inr b => exact Bot.mono H s k
  | inr a =>
    cases t' with
    | inl b => exact Bot.mono H s k
    | inr b => exact B₂.r_mono H s k

theorem Base.sumR_loc {p p' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {q : K.P} {h : K.le q p}
    {h' : K.le q p'} {x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h} {y : Sec.{v, u} (Base.sumL B₁ B₂ t') q h'}
    (H : Loc q (fun s k => Base.sumR B₁ B₂ t t' s (K.trans k h) (K.trans k h') (rs x k) (rs y k))) :
    Base.sumR B₁ B₂ t t' q h h' x y := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact B₁.r_loc H
    | inr b => exact Bot.join H
  | inr a =>
    cases t' with
    | inl b => exact Bot.join H
    | inr b => exact B₂.r_loc H

theorem Base.sumE_mono {p p' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {q : K.P} {h : K.le q p}
    {h' : K.le q p'} (H : Base.sumE B₁ B₂ t t' q h h') (s : K.P) (k : K.le s q) :
    Base.sumE B₁ B₂ t t' s (K.trans k h) (K.trans k h') := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact B₁.e_mono H s k
    | inr b => exact Bot.mono H s k
  | inr a =>
    cases t' with
    | inl b => exact Bot.mono H s k
    | inr b => exact B₂.e_mono H s k

theorem Base.sumE_loc {p p' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {q : K.P} {h : K.le q p}
    {h' : K.le q p'} (H : Loc q (fun s k => Base.sumE B₁ B₂ t t' s (K.trans k h) (K.trans k h'))) :
    Base.sumE B₁ B₂ t t' q h h' := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact B₁.e_loc H
    | inr b => exact Bot.join H
  | inr a =>
    cases t' with
    | inl b => exact Bot.join H
    | inr b => exact B₂.e_loc H

theorem Base.sumR_symm {p p' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {q : K.P} {h : K.le q p}
    {h' : K.le q p'} {x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h} {y : Sec.{v, u} (Base.sumL B₁ B₂ t') q h'}
    (H : Base.sumR B₁ B₂ t t' q h h' x y) : Base.sumR B₁ B₂ t' t q h' h y x := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact B₁.r_symm H
    | inr b => exact H
  | inr a =>
    cases t' with
    | inl b => exact H
    | inr b => exact B₂.r_symm H

theorem Base.sumE_symm {p p' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {q : K.P} {h : K.le q p}
    {h' : K.le q p'} (H : Base.sumE B₁ B₂ t t' q h h') : Base.sumE B₁ B₂ t' t q h' h := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact B₁.e_symm H
    | inr b => exact H
  | inr a =>
    cases t' with
    | inl b => exact H
    | inr b => exact B₂.e_symm H

theorem Base.sumE_eucl {p p' p'' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {t'' : B₁.T p'' ⊕ B₂.T p''}
    {q : K.P} {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''} (H : Base.sumE B₁ B₂ t t' q h h')
    (H' : Base.sumE B₁ B₂ t t'' q h h'') : Base.sumE B₁ B₂ t' t'' q h' h'' := by
  cases t with
  | inl a =>
    cases t' with
    | inl b =>
      cases t'' with
      | inl c => exact B₁.eE H H'
      | inr c => exact H'
    | inr b =>
      cases t'' with
      | inl c => exact H
      | inr c => exact B₂.e_of_bot b c h' h'' H
  | inr a =>
    cases t' with
    | inl b =>
      cases t'' with
      | inl c => exact B₁.e_of_bot b c h' h'' H
      | inr c => exact H
    | inr b =>
      cases t'' with
      | inl c => exact H'
      | inr c => exact B₂.eE H H'

theorem Base.sumE_trans {p p' p'' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {t'' : B₁.T p'' ⊕ B₂.T p''}
    {q : K.P} {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''} (H : Base.sumE B₁ B₂ t t' q h h')
    (H' : Base.sumE B₁ B₂ t' t'' q h' h'') : Base.sumE B₁ B₂ t t'' q h h'' :=
  Base.sumE_eucl (Base.sumE_symm H) H'

theorem Base.sumR_eucl {p p' p'' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {t'' : B₁.T p'' ⊕ B₂.T p''}
    {q : K.P} {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''} {x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h}
    {y : Sec.{v, u} (Base.sumL B₁ B₂ t') q h'} {z : Sec.{v, u} (Base.sumL B₁ B₂ t'') q h''}
    (E : Base.sumE B₁ B₂ t t' q h h') (E' : Base.sumE B₁ B₂ t t'' q h h'') (H : Base.sumR B₁ B₂ t t' q h h' x y)
    (H' : Base.sumR B₁ B₂ t t'' q h h'' x z) : Base.sumR B₁ B₂ t' t'' q h' h'' y z := by
  cases t with
  | inl a =>
    cases t' with
    | inl b =>
      cases t'' with
      | inl c => exact B₁.rE E E' H H'
      | inr c => exact H'
    | inr b =>
      cases t'' with
      | inl c => exact H
      | inr c => exact B₂.r_of_bot b c h' h'' y z H
  | inr a =>
    cases t' with
    | inl b =>
      cases t'' with
      | inl c => exact B₁.r_of_bot b c h' h'' y z H
      | inr c => exact H
    | inr b =>
      cases t'' with
      | inl c => exact H'
      | inr c => exact B₂.rE E E' H H'

theorem Base.sumR_trans {p p' p'' : K.P} {t : B₁.T p ⊕ B₂.T p} {t' : B₁.T p' ⊕ B₂.T p'} {t'' : B₁.T p'' ⊕ B₂.T p''}
    {q : K.P} {h : K.le q p} {h' : K.le q p'} {h'' : K.le q p''} {x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h}
    {y : Sec.{v, u} (Base.sumL B₁ B₂ t') q h'} {z : Sec.{v, u} (Base.sumL B₁ B₂ t'') q h''}
    (E : Base.sumE B₁ B₂ t t' q h h') (E' : Base.sumE B₁ B₂ t' t'' q h' h'') (H : Base.sumR B₁ B₂ t t' q h h' x y)
    (H' : Base.sumR B₁ B₂ t' t'' q h' h'' y z) : Base.sumR B₁ B₂ t t'' q h h'' x z :=
  Base.sumR_eucl (Base.sumE_symm E) E' (Base.sumR_symm H) H'

variable (B₁ B₂)

/-- The sum of two base families: the base codes at a stage are the codes of the one and the codes of the other.
Codes of different families are equal, and their raw elements related, exactly where the empty sieve covers. -/
def Base.sum : Base.{v, u} K where
  T := fun p => B₁.T p ⊕ B₂.T p
  L := fun t => Base.sumL B₁ B₂ t
  r := fun t t' q h h' x y => Base.sumR B₁ B₂ t t' q h h' x y
  e := fun t t' q h h' => Base.sumE B₁ B₂ t t' q h h'
  r_mono := fun H s k => Base.sumR_mono H s k
  r_loc := fun H => Base.sumR_loc H
  e_mono := fun H s k => Base.sumE_mono H s k
  e_loc := fun H => Base.sumE_loc H
  r_symm := fun H => Base.sumR_symm H
  e_symm := fun H => Base.sumE_symm H
  eE := fun H H' => Base.sumE_eucl H H'
  eT := fun H H' => Base.sumE_trans H H'
  rE := fun E E' H H' => Base.sumR_eucl E E' H H'
  rT := fun E E' H H' => Base.sumR_trans E E' H H'

variable {B₁ B₂}

/-! ### The relation and the equality of the sum on the four combinations of codes -/

theorem Base.sum_r_inl_inl {p p' : K.P} (a : B₁.T p) (b : B₁.T p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, u} (B₁.L a) q h) (y : Sec.{v, u} (B₁.L b) q h') :
    (Base.sum B₁ B₂).r (.inl a) (.inl b) q h h' x y ↔ B₁.r a b q h h' x y :=
  Iff.rfl

theorem Base.sum_r_inl_inr {p p' : K.P} (a : B₁.T p) (b : B₂.T p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, u} (B₁.L a) q h) (y : Sec.{v, u} (B₂.L b) q h') :
    (Base.sum B₁ B₂).r (.inl a) (.inr b) q h h' x y ↔ Bot q :=
  Iff.rfl

theorem Base.sum_r_inr_inl {p p' : K.P} (a : B₂.T p) (b : B₁.T p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, u} (B₂.L a) q h) (y : Sec.{v, u} (B₁.L b) q h') :
    (Base.sum B₁ B₂).r (.inr a) (.inl b) q h h' x y ↔ Bot q :=
  Iff.rfl

theorem Base.sum_r_inr_inr {p p' : K.P} (a : B₂.T p) (b : B₂.T p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, u} (B₂.L a) q h) (y : Sec.{v, u} (B₂.L b) q h') :
    (Base.sum B₁ B₂).r (.inr a) (.inr b) q h h' x y ↔ B₂.r a b q h h' x y :=
  Iff.rfl

theorem Base.sum_e_inl_inl {p p' : K.P} (a : B₁.T p) (b : B₁.T p') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (Base.sum B₁ B₂).e (.inl a) (.inl b) q h h' ↔ B₁.e a b q h h' :=
  Iff.rfl

theorem Base.sum_e_inl_inr {p p' : K.P} (a : B₁.T p) (b : B₂.T p') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (Base.sum B₁ B₂).e (.inl a) (.inr b) q h h' ↔ Bot q :=
  Iff.rfl

theorem Base.sum_e_inr_inl {p p' : K.P} (a : B₂.T p) (b : B₁.T p') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (Base.sum B₁ B₂).e (.inr a) (.inl b) q h h' ↔ Bot q :=
  Iff.rfl

theorem Base.sum_e_inr_inr {p p' : K.P} (a : B₂.T p) (b : B₂.T p') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (Base.sum B₁ B₂).e (.inr a) (.inr b) q h h' ↔ B₂.e a b q h h' :=
  Iff.rfl

/-! ### The elements -/

section Strict

variable [S₁ : Base.Strict B₁] [S₂ : Base.Strict B₂]

variable (B₁ B₂) in
/-- The elements of the codes of the sum of two base families: those of the family of the code. -/
def Base.sumEl : {p : K.P} → (t : B₁.T p ⊕ B₂.T p) → (q : K.P) → (h : K.le q p) →
    Sec.{v, u} (Base.sumL B₁ B₂ t) q h → Prop
  | _, .inl a, q, h, x => S₁.el a q h x
  | _, .inr b, q, h, x => S₂.el b q h x

theorem Base.sumEl_mono {p : K.P} {t : B₁.T p ⊕ B₂.T p} {q : K.P} {h : K.le q p}
    {x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h} (H : Base.sumEl B₁ B₂ t q h x) (s : K.P) (k : K.le s q) :
    Base.sumEl B₁ B₂ t s (K.trans k h) (rs x k) := by
  cases t with
  | inl a => exact S₁.el_mono H s k
  | inr b => exact S₂.el_mono H s k

theorem Base.sumEl_rel {p : K.P} {t : B₁.T p ⊕ B₂.T p} {q : K.P} {h : K.le q p}
    {x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h} (H : Base.sumEl B₁ B₂ t q h x) : Base.sumR B₁ B₂ t t q h h x x := by
  cases t with
  | inl a => exact S₁.el_rel H
  | inr b => exact S₂.el_rel H

/-- The elements of the sum of two base families. -/
instance Base.sumStrict : Base.Strict (Base.sum B₁ B₂) where
  el := fun t q h x => Base.sumEl B₁ B₂ t q h x
  el_mono := fun H s k => Base.sumEl_mono H s k
  el_rel := fun H => Base.sumEl_rel H

theorem Base.sum_el_inl {p : K.P} (a : B₁.T p) (q : K.P) (h : K.le q p) (x : Sec.{v, u} (B₁.L a) q h) :
    Base.Strict.el (Bs := Base.sum B₁ B₂) (.inl a) q h x ↔ Base.Strict.el a q h x :=
  Iff.rfl

theorem Base.sum_el_inr {p : K.P} (b : B₂.T p) (q : K.P) (h : K.le q p) (x : Sec.{v, u} (B₂.L b) q h) :
    Base.Strict.el (Bs := Base.sum B₁ B₂) (.inr b) q h x ↔ Base.Strict.el b q h x :=
  Iff.rfl

/-! ### The amalgamation and the cast -/

/-- The element of a base code at a stage where the empty sieve covers: the amalgamation of the empty family. -/
def Base.Amalg.ofBot {Bs : Base.{v, u} K} [Base.Strict Bs] (A : Base.Amalg Bs) {p : K.P} (t : Bs.T p) (q : K.P)
    (h : K.le q p) (H : Bot q) : Sec.{v, u} (Bs.L t) q h :=
  A.gl t q h (Loc.toCover H) (fun s _ m => (m.2 s (K.refl s)).elim) (fun s _ m => (m.2 s (K.refl s)).elim)
    (fun s _ m => (m.2 s (K.refl s)).elim)

theorem Base.Amalg.ofBot_el {Bs : Base.{v, u} K} [Base.Strict Bs] (A : Base.Amalg Bs) {p : K.P} (t : Bs.T p)
    (q : K.P) (h : K.le q p) (H : Bot q) : Base.Strict.el t q h (A.ofBot t q h H) :=
  A.gl_el t q h (Loc.toCover H) _ _ _

variable (A₁ : Base.Amalg B₁) (A₂ : Base.Amalg B₂)

/-- The amalgamation of the sum of two base families: that of the family of the code. -/
def Base.sumGl : {p : K.P} → (t : B₁.T p ⊕ B₂.T p) → (q : K.P) → (h : K.le q p) → (V : Cover K q) →
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Base.sumL B₁ B₂ t) s (K.trans k h)) →
    (∀ s k m, Base.sumEl B₁ B₂ t s (K.trans k h) (g s k m)) →
    (∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      Base.sumR B₁ B₂ t t t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt)
        (g t' (K.trans kt k) m')) →
    Sec.{v, u} (Base.sumL B₁ B₂ t) q h
  | _, .inl a, q, h, V, g, he, hc => A₁.gl a q h V g he hc
  | _, .inr b, q, h, V, g, he, hc => A₂.gl b q h V g he hc

theorem Base.sumGl_el {p : K.P} (t : B₁.T p ⊕ B₂.T p) (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Base.sumL B₁ B₂ t) s (K.trans k h))
    (he : ∀ s k m, Base.sumEl B₁ B₂ t s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      Base.sumR B₁ B₂ t t t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt)
        (g t' (K.trans kt k) m')) :
    Base.sumEl B₁ B₂ t q h (Base.sumGl A₁ A₂ t q h V g he hc) := by
  cases t with
  | inl a => exact A₁.gl_el a q h V g he hc
  | inr b => exact A₂.gl_el b q h V g he hc

theorem Base.sumGl_spec {p : K.P} (t : B₁.T p ⊕ B₂.T p) (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (Base.sumL B₁ B₂ t) s (K.trans k h))
    (he : ∀ s k m, Base.sumEl B₁ B₂ t s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      Base.sumR B₁ B₂ t t t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt)
        (g t' (K.trans kt k) m'))
    (s : K.P) (k : K.le s q) (m : V.C s k) :
    Base.sumR B₁ B₂ t t s (K.trans k h) (K.trans k h) (g s k m) (rs (Base.sumGl A₁ A₂ t q h V g he hc) k) := by
  cases t with
  | inl a => exact A₁.gl_spec a q h V g he hc s k m
  | inr b => exact A₂.gl_spec b q h V g he hc s k m

/-- The cast of the sum of two base families: that of the family on two codes of the same family; between codes of
different families, which are equal only where the empty sieve covers, the amalgamation of the empty family. -/
def Base.sumCast : {p p' : K.P} → (t : B₁.T p ⊕ B₂.T p) → (t' : B₁.T p' ⊕ B₂.T p') → (q : K.P) → (h : K.le q p) →
    (h' : K.le q p') → Base.sumE B₁ B₂ t t' q h h' → (x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h) →
    Base.sumEl B₁ B₂ t q h x → Sec.{v, u} (Base.sumL B₁ B₂ t') q h'
  | _, _, .inl a, .inl b, q, h, h', E, x, hx => A₁.cast a b q h h' E x hx
  | _, _, .inl _, .inr b, q, _, h', E, _, _ => A₂.ofBot b q h' E
  | _, _, .inr _, .inl b, q, _, h', E, _, _ => A₁.ofBot b q h' E
  | _, _, .inr a, .inr b, q, h, h', E, x, hx => A₂.cast a b q h h' E x hx

theorem Base.sumCast_el {p p' : K.P} (t : B₁.T p ⊕ B₂.T p) (t' : B₁.T p' ⊕ B₂.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (E : Base.sumE B₁ B₂ t t' q h h') (x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h)
    (hx : Base.sumEl B₁ B₂ t q h x) : Base.sumEl B₁ B₂ t' q h' (Base.sumCast A₁ A₂ t t' q h h' E x hx) := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact A₁.cast_el a b q h h' E x hx
    | inr b => exact A₂.ofBot_el b q h' E
  | inr a =>
    cases t' with
    | inl b => exact A₁.ofBot_el b q h' E
    | inr b => exact A₂.cast_el a b q h h' E x hx

theorem Base.sumCast_spec {p p' : K.P} (t : B₁.T p ⊕ B₂.T p) (t' : B₁.T p' ⊕ B₂.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (E : Base.sumE B₁ B₂ t t' q h h') (x : Sec.{v, u} (Base.sumL B₁ B₂ t) q h)
    (hx : Base.sumEl B₁ B₂ t q h x) : Base.sumR B₁ B₂ t t' q h h' x (Base.sumCast A₁ A₂ t t' q h h' E x hx) := by
  cases t with
  | inl a =>
    cases t' with
    | inl b => exact A₁.cast_spec a b q h h' E x hx
    | inr b => exact E
  | inr a =>
    cases t' with
    | inl b => exact E
    | inr b => exact A₂.cast_spec a b q h h' E x hx

/-- The amalgamation and the cast of the sum of two base families. -/
def Base.Amalg.sum : Base.Amalg (Base.sum B₁ B₂) where
  gl := fun t q h V g he hc => Base.sumGl A₁ A₂ t q h V g he hc
  gl_el := fun t q h V g he hc => Base.sumGl_el A₁ A₂ t q h V g he hc
  gl_spec := fun t q h V g he hc s k m => Base.sumGl_spec A₁ A₂ t q h V g he hc s k m
  cast := fun t t' q h h' E x hx => Base.sumCast A₁ A₂ t t' q h h' E x hx
  cast_el := fun t t' q h h' E x hx => Base.sumCast_el A₁ A₂ t t' q h h' E x hx
  cast_spec := fun t t' q h h' E x hx => Base.sumCast_spec A₁ A₂ t t' q h h' E x hx

theorem Base.Amalg.sum_gl_inl {p : K.P} (a : B₁.T p) (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (B₁.L a) s (K.trans k h))
    (he : ∀ s k m, Base.Strict.el a s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      B₁.r a a t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt) (g t' (K.trans kt k) m')) :
    (Base.Amalg.sum A₁ A₂).gl (.inl a) q h V g he hc = A₁.gl a q h V g he hc :=
  rfl

theorem Base.Amalg.sum_gl_inr {p : K.P} (b : B₂.T p) (q : K.P) (h : K.le q p) (V : Cover K q)
    (g : ∀ s (k : K.le s q), V.C s k → Sec.{v, u} (B₂.L b) s (K.trans k h))
    (he : ∀ s k m, Base.Strict.el b s (K.trans k h) (g s k m))
    (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
      B₂.r b b t' (K.trans kt (K.trans k h)) (K.trans kt (K.trans k h)) (rs (g s k m) kt) (g t' (K.trans kt k) m')) :
    (Base.Amalg.sum A₁ A₂).gl (.inr b) q h V g he hc = A₂.gl b q h V g he hc :=
  rfl

theorem Base.Amalg.sum_cast_inl_inl {p p' : K.P} (a : B₁.T p) (b : B₁.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (E : B₁.e a b q h h') (x : Sec.{v, u} (B₁.L a) q h) (hx : Base.Strict.el a q h x) :
    (Base.Amalg.sum A₁ A₂).cast (.inl a) (.inl b) q h h' E x hx = A₁.cast a b q h h' E x hx :=
  rfl

theorem Base.Amalg.sum_cast_inl_inr {p p' : K.P} (a : B₁.T p) (b : B₂.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (E : Bot q) (x : Sec.{v, u} (B₁.L a) q h) (hx : Base.Strict.el a q h x) :
    (Base.Amalg.sum A₁ A₂).cast (.inl a) (.inr b) q h h' E x hx = A₂.ofBot b q h' E :=
  rfl

theorem Base.Amalg.sum_cast_inr_inl {p p' : K.P} (a : B₂.T p) (b : B₁.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (E : Bot q) (x : Sec.{v, u} (B₂.L a) q h) (hx : Base.Strict.el a q h x) :
    (Base.Amalg.sum A₁ A₂).cast (.inr a) (.inl b) q h h' E x hx = A₁.ofBot b q h' E :=
  rfl

theorem Base.Amalg.sum_cast_inr_inr {p p' : K.P} (a : B₂.T p) (b : B₂.T p') (q : K.P) (h : K.le q p)
    (h' : K.le q p') (E : B₂.e a b q h h') (x : Sec.{v, u} (B₂.L a) q h) (hx : Base.Strict.el a q h x) :
    (Base.Amalg.sum A₁ A₂).cast (.inr a) (.inr b) q h h' E x hx = A₂.cast a b q h h' E x hx :=
  rfl

end Strict

end Sum

/-! ## The type of propositions -/

section Omega

/-- The raw elements of the type of propositions at the stage `q`: a proposition at every stage below `q`. -/
abbrev OSec (q : K.P) : Type (max v u) := ∀ s, K.le s q → ULift.{max v u} Prop

/-- Two raw elements of the type of propositions agree at a stage. -/
abbrev oAt {q : K.P} (x y : OSec.{v, u} q) (s : K.P) (k : K.le s q) : Prop := (x s k).down ↔ (y s k).down

/-- The relation of two raw elements of the type of propositions: they agree on a cover. -/
def ORel {q : K.P} (x y : OSec.{v, u} q) : Prop := Loc q (oAt x y)

/-- The elements of the type of propositions, the closed sieves: the raw elements that are monotone and that hold
at a stage when they hold on a cover of it. -/
def OEl {q : K.P} (x : OSec.{v, u} q) : Prop :=
  (∀ s (k : K.le s q) t (kt : K.le t s), (x s k).down → (x t (K.trans kt k)).down) ∧
    (∀ s (k : K.le s q), Loc s (fun t kt => (x t (K.trans kt k)).down) → (x s k).down)

theorem ORel.mono {q : K.P} {x y : OSec.{v, u} q} (H : ORel x y) (s : K.P) (k : K.le s q) :
    ORel (fun t kt => x t (K.trans kt k)) (fun t kt => y t (K.trans kt k)) :=
  Loc.res (G := oAt x y) H s k

theorem ORel.loc {q : K.P} {x y : OSec.{v, u} q}
    (H : Loc q (fun _ k => ORel (fun t kt => x t (K.trans kt k)) (fun t kt => y t (K.trans kt k)))) : ORel x y :=
  Loc.join (G := oAt x y) H

theorem ORel.symm {q : K.P} {x y : OSec.{v, u} q} (H : ORel x y) : ORel y x :=
  Loc.mono (G := oAt x y) (fun _ _ H => ⟨H.2, H.1⟩) H

theorem ORel.eucl {q : K.P} {x y z : OSec.{v, u} q} (H : ORel x y) (H' : ORel x z) : ORel y z :=
  Loc.mono (G := fun s k => oAt x y s k ∧ oAt x z s k)
    (fun _ _ H => ⟨fun a => H.2.1 (H.1.2 a), fun a => H.1.1 (H.2.2 a)⟩) (Loc.and H H')

theorem ORel.trans {q : K.P} {x y z : OSec.{v, u} q} (H : ORel x y) (H' : ORel y z) : ORel x z :=
  Loc.mono (G := fun s k => oAt x y s k ∧ oAt y z s k)
    (fun _ _ H => ⟨fun a => H.2.1 (H.1.1 a), fun a => H.1.2 (H.2.2 a)⟩) (Loc.and H H')

theorem ORel.refl {q : K.P} (x : OSec.{v, u} q) : ORel x x :=
  Loc.unit fun _ _ => Iff.rfl

theorem OEl.mono {q : K.P} {x : OSec.{v, u} q} (H : OEl x) (s : K.P) (k : K.le s q) :
    OEl (fun t kt => x t (K.trans kt k)) :=
  ⟨fun s' k' t kt a => H.1 s' (K.trans k' k) t kt a, fun s' k' a => H.2 s' (K.trans k' k) a⟩

/-- The type of propositions as a base family: one base code at every stage, a local value is a proposition. Two
raw elements are related when they agree on a cover. All base codes are equal. -/
def Base.omega : Base.{v, u} K where
  T := fun _ => PUnit
  L := fun _ _ _ => ULift.{max v u} Prop
  r := fun _ _ _ _ _ x y => ORel x y
  e := fun _ _ _ _ _ => True
  r_mono := fun H s k => ORel.mono H s k
  r_loc := fun H => ORel.loc H
  e_mono := fun _ _ _ => trivial
  e_loc := fun _ => trivial
  r_symm := fun H => ORel.symm H
  e_symm := fun _ => trivial
  eE := fun _ _ => trivial
  eT := fun _ _ => trivial
  rE := fun _ _ H H' => ORel.eucl H H'
  rT := fun _ _ H H' => ORel.trans H H'

/-- The elements of the type of propositions: the closed sieves. -/
instance Base.omegaStrict : Base.Strict (Base.omega.{v, u} (K := K)) where
  el := fun _ _ _ x => OEl x
  el_mono := fun H s k => OEl.mono H s k
  el_rel := fun {_ _ _ _ x} _ => ORel.refl x

theorem Base.omega_r {p p' : K.P} (t : (Base.omega.{v, u} (K := K)).T p) (t' : (Base.omega.{v, u} (K := K)).T p')
    (q : K.P) (h : K.le q p) (h' : K.le q p') (x : Sec.{v, u} (Base.omega.L t) q h)
    (y : Sec.{v, u} (Base.omega.L t') q h') :
    Base.omega.r t t' q h h' x y ↔ Loc q (fun s k => (x s k).down ↔ (y s k).down) :=
  Iff.rfl

theorem Base.omega_el {p : K.P} (t : (Base.omega.{v, u} (K := K)).T p) (q : K.P) (h : K.le q p)
    (x : Sec.{v, u} (Base.omega.L t) q h) :
    Base.Strict.el t q h x ↔
      (∀ s (k : K.le s q) t (kt : K.le t s), (x s k).down → (x t (K.trans kt k)).down) ∧
        (∀ s (k : K.le s q), Loc s (fun t kt => (x t (K.trans kt k)).down) → (x s k).down) :=
  Iff.rfl

/-- For elements, the relation is agreement at every stage below a cover: two elements are related exactly when the
one holds on a cover of every stage where the other holds. -/
theorem Base.omega_r_iff {p p' : K.P} (t : (Base.omega.{v, u} (K := K)).T p)
    (t' : (Base.omega.{v, u} (K := K)).T p') (q : K.P) (h : K.le q p) (h' : K.le q p')
    (x : Sec.{v, u} (Base.omega.L t) q h) (y : Sec.{v, u} (Base.omega.L t') q h') (hx : Base.Strict.el t q h x)
    (hy : Base.Strict.el t' q h' y) :
    Base.omega.r t t' q h h' x y ↔ ∀ s (k : K.le s q), (x s k).down ↔ (y s k).down := by
  refine ⟨fun H s k => ?_, fun H => Loc.unit H⟩
  have Hs : Loc s (fun t kt => (x t (K.trans kt k)).down ↔ (y t (K.trans kt k)).down) := Loc.res (G := oAt x y) H s k
  exact ⟨fun a => hy.2 s k (Loc.mono (fun t kt E => E.1 (hx.1 s k t kt a)) Hs),
    fun a => hx.2 s k (Loc.mono (fun t kt E => E.2 (hy.1 s k t kt a)) Hs)⟩

/-! ### The amalgamation -/

section Gl

variable {q : K.P} (V : Cover K q) (g : ∀ s (k : K.le s q), V.C s k → OSec.{v, u} s)
  (he : ∀ s k m, OEl (g s k m))
  (hc : ∀ s (k : K.le s q) (m : V.C s k) t' (kt : K.le t' s) (m' : V.C t' (K.trans kt k)),
    ORel (fun u ku => g s k m u (K.trans ku kt)) (g t' (K.trans kt k) m'))

/-- Every member of the family below a stage holds at its own stage. -/
abbrev oglAt (s : K.P) (k : K.le s q) : Prop := ∀ m : V.C s k, (g s k m s (K.refl s)).down

/-- The amalgamation of a family of elements of the type of propositions: it holds at a stage when, on a cover of
that stage, every member holds at its own stage. -/
def oglue : OSec.{v, u} q :=
  fun s k => ⟨Loc s (fun t kt => oglAt V g t (K.trans kt k))⟩

theorem oglue_el : OEl (oglue V g) :=
  ⟨fun _ k t kt a => Loc.res (G := fun t kt => oglAt V g t (K.trans kt k)) a t kt,
    fun _ k a => Loc.join (G := fun t kt => oglAt V g t (K.trans kt k)) a⟩

include he hc in
theorem oglue_spec (s : K.P) (k : K.le s q) (m : V.C s k) :
    ORel (g s k m) (fun t kt => oglue V g t (K.trans kt k)) := by
  refine Loc.unit fun t kt => ⟨fun a => ?_, fun a => ?_⟩
  · refine Loc.unit fun u ku m' => ?_
    refine (he u _ m').2 u (K.refl u) ?_
    exact Loc.mono (G := oAt (fun w kw => g s k m w (K.trans kw (K.trans ku kt))) (g u _ m'))
      (fun w kw E => E.1 ((he s k m).1 t kt w (K.trans kw ku) a)) (hc s k m u (K.trans ku kt) m')
  · refine (he s k m).2 t kt ?_
    refine Loc.join (G := fun u ku => (g s k m u (K.trans ku kt)).down) ?_
    refine Loc.mono (G := fun u ku => oglAt V g u (K.trans (K.trans ku kt) k)) (fun u ku Hu => ?_) a
    have mu : V.C u (K.trans (K.trans ku kt) k) := V.mono s u k (K.trans ku kt) m
    exact Loc.mono (G := oAt (fun w kw => g s k m w (K.trans kw (K.trans ku kt))) (g u _ mu))
      (fun w kw E => E.2 ((he u _ mu).1 u (K.refl u) w kw (Hu mu))) (hc s k m u (K.trans ku kt) mu)

end Gl

/-- The amalgamation and the cast of the type of propositions; the cast is the identity. -/
def Base.Amalg.omega : Base.Amalg (Base.omega.{v, u} (K := K)) where
  gl := fun _ _ _ V g _ _ => oglue V g
  gl_el := fun _ _ _ V g _ _ => oglue_el V g
  gl_spec := fun _ _ _ V g he hc s k m => oglue_spec V g he hc s k m
  cast := fun _ _ _ _ _ _ x _ => x
  cast_el := fun _ _ _ _ _ _ _ hx => hx
  cast_spec := fun _ _ _ _ _ _ x _ => ORel.refl x

/-! ### An element is a closed sieve -/

/-- The sieve of the stages where an element of the type of propositions holds. -/
def Base.omegaSieve {p : K.P} (t : (Base.omega.{v, u} (K := K)).T p) (q : K.P) (h : K.le q p)
    (x : Sec.{v, u} (Base.omega.L t) q h) (hx : Base.Strict.el t q h x) : Sieve K q :=
  ⟨fun s k => (x s k).down, fun s t k kt a => hx.1 s k t kt a⟩

/-- The family of propositions of an element of the type of propositions is monotone and closed: it holds at a
stage when it holds on a cover of that stage. -/
theorem Base.omega_holds_closed {p : K.P} (t : (Base.omega.{v, u} (K := K)).T p) (q : K.P) (h : K.le q p)
    (x : Sec.{v, u} (Base.omega.L t) q h) (hx : Base.Strict.el t q h x) :
    (∀ s (k : K.le s q) t (kt : K.le t s), (x s k).down → (x t (K.trans kt k)).down) ∧
      (∀ s (k : K.le s q), Loc s (fun t kt => (x t (K.trans kt k)).down) → (x s k).down) :=
  hx

/-- The sieve of an element of the type of propositions is closed for the topology. -/
theorem Base.omegaSieve_closed {p : K.P} (t : (Base.omega.{v, u} (K := K)).T p) (q : K.P) (h : K.le q p)
    (x : Sec.{v, u} (Base.omega.L t) q h) (hx : Base.Strict.el t q h x) (s : K.P) (k : K.le s q)
    (J : (Topology.j (Base.omegaSieve t q h x hx)).1 s k) : (Base.omegaSieve t q h x hx).1 s k := by
  refine hx.2 s k ?_
  have D : (Sieve.res k (Base.omegaSieve t q h x hx)).Dense := (Topology.j_iff_dense k _).1 J
  exact Sieve.Dense.mono D fun u ku a w kw => hx.1 u (K.trans ku k) w kw a

/-! ### The elements "true" and "the empty sieve covers" -/

/-- The element "true" of the type of propositions. -/
def oTop (q : K.P) : OSec.{v, u} q := fun _ _ => ⟨True⟩

/-- The element "the empty sieve covers" of the type of propositions. -/
def oBot (q : K.P) : OSec.{v, u} q := fun s _ => ⟨Bot s⟩

theorem Base.omega_el_top {p : K.P} (t : (Base.omega.{v, u} (K := K)).T p) (q : K.P) (h : K.le q p) :
    Base.Strict.el t q h (oTop.{v, u} q) :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem Base.omega_el_bot {p : K.P} (t : (Base.omega.{v, u} (K := K)).T p) (q : K.P) (h : K.le q p) :
    Base.Strict.el t q h (oBot.{v, u} q) :=
  ⟨fun _ _ t kt a => Loc.res (G := fun _ _ => False) a t kt, fun _ _ a => Loc.join (G := fun _ _ => False) a⟩

/-- The elements "true" and "the empty sieve covers" are related at a stage exactly when the empty sieve covers
it. -/
theorem Base.omega_r_top_bot {p p' : K.P} (t : (Base.omega.{v, u} (K := K)).T p)
    (t' : (Base.omega.{v, u} (K := K)).T p') (q : K.P) (h : K.le q p) (h' : K.le q p') :
    Base.omega.r t t' q h h' (oTop.{v, u} q) (oBot.{v, u} q) ↔ Bot q :=
  ⟨fun H => Loc.join (G := fun _ _ => False) (Loc.mono (G := oAt (oTop.{v, u} q) (oBot.{v, u} q))
      (fun _ _ E => E.1 trivial) H),
    fun H => Loc.mono (G := fun _ _ => False) (fun _ _ F => F.elim) H⟩

end Omega

/-! ## The one-code family -/

section Unit

/-- The base family with one code at every stage and one local value. All raw elements are related. -/
def Base.single : Base.{v, u} K where
  T := fun _ => PUnit
  L := fun _ _ _ => PUnit
  r := fun _ _ _ _ _ _ _ => True
  e := fun _ _ _ _ _ => True
  r_mono := fun _ _ _ => trivial
  r_loc := fun _ => trivial
  e_mono := fun _ _ _ => trivial
  e_loc := fun _ => trivial
  r_symm := fun _ => trivial
  e_symm := fun _ => trivial
  eE := fun _ _ => trivial
  eT := fun _ _ => trivial
  rE := fun _ _ _ _ => trivial
  rT := fun _ _ _ _ => trivial

/-- Every raw element of the one-code family is an element. -/
instance Base.singleStrict : Base.Strict (Base.single.{v, u} (K := K)) where
  el := fun _ _ _ _ => True
  el_mono := fun _ _ _ => trivial
  el_rel := fun _ => trivial

/-- The amalgamation and the cast of the one-code family. -/
def Base.Amalg.single : Base.Amalg (Base.single.{v, u} (K := K)) where
  gl := fun _ _ _ _ _ _ _ _ _ => PUnit.unit
  gl_el := fun _ _ _ _ _ _ _ => trivial
  gl_spec := fun _ _ _ _ _ _ _ _ _ _ => trivial
  cast := fun _ _ _ _ _ _ x _ => x
  cast_el := fun _ _ _ _ _ _ _ _ => trivial
  cast_spec := fun _ _ _ _ _ _ _ _ => trivial

end Unit

/-! ## The one-code family together with the type of propositions -/

/-- The elements of the sum of the one-code family and the type of propositions. -/
example : Base.Strict (Base.sum (Base.single.{v, u} (K := K)) Base.omega.{v, u}) :=
  inferInstance

/-- The amalgamation and the cast of the sum of the one-code family and the type of propositions. -/
def Base.Amalg.singleOmega : Base.Amalg (Base.sum (Base.single.{v, u} (K := K)) Base.omega.{v, u}) :=
  Base.Amalg.sum Base.Amalg.single Base.Amalg.omega

/-- In the sum, the code of the one-code family and the code of the type of propositions are equal exactly where
the empty sieve covers. -/
example {p p' : K.P} (q : K.P) (h : K.le q p) (h' : K.le q p') :
    (Base.sum (Base.single.{v, u} (K := K)) Base.omega.{v, u}).e (.inl PUnit.unit) (.inr PUnit.unit) q h h' ↔ Bot q :=
  Iff.rfl

end Sheaf.Glue
