/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerLow

/-!
# The step from `n` universes to `n + 1` over one preorder: the data and the core

The step of `SheafModel/TowerStep.lean` is for the presheaf model: its model above is the presheaf model over the
lifted preorder. Here the step is stated for any model above, over the same preorder, one universe of Lean higher.
The sheaf model over a preorder with a topology is the instance of `SheafModel/GlueStep*.lean`.

`StepBase Goal K n` is the data of a step:

* `T`, a model with `n ≥ 1` universes (the model below), and `B`, a model whose codes of all positive levels are
  those of one universe of sheaves (the model above);
* `fib`: a code of `T` of a positive level as a code of `B`, with the same equality (`fib_eq`), stable under
  restriction (`fib_res`), and with the same elements (`toT`, `ofT`, `toT_rel`, `toT_ofT`, `toT_res`);
* `prp`, `prp'`: the propositions of `B` and of `T` correspond;
* `uni`: a code of `B` whose elements are the codes of level `n` of `T` (the universe of level `n`).

From this data:

* `StepBase.core`: the Kripke core of the step. Its codes are the codes of `B` with a *name*
  (`SheafModel.Deco`): none at level `0`, a code of `T` at a level from `1` to `n` (`NameS.lo`), none above `n`
  (`NameS.hi`). Elements, relations, casts and restrictions are those of `B`.
* `codeT`, `elT`, `elT'`, `ofCodeT`, `ofElT`, `toElT`, `elRes`, `elRes'`: the codes and elements of the levels up to
  `n` of the step are those of `T`, with the lemmas of `SheafModel/TowerLow.lean` under the same names.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

/-- **The data of a step from `n` universes to `n + 1`** over one preorder: a model below, a model above, and the
codes of the model below as codes of the model above. -/
structure StepBase (Goal : Prop) (K : BasePreorder.{v}) (n : Nat) : Type (max (v + 1) (w + 2)) where
  /-- The model below, with `n` universes. -/
  T : FullModelCore.{v, w} Goal K n
  /-- The model above: all formers at all levels. -/
  B : FullModelCore.{v, w + 1} Goal K 1
  /-- There is a universe below. -/
  pos : 1 ≤ n
  /-- A code of a positive level of the model below, as a code of the model above. -/
  fib : ∀ {p : K.P} {ℓ : Nat}, (T.C.S p).U (ℓ + 1) → (B.C.S p).U (ℓ + 1)
  fib_eq : ∀ {p : K.P} {ℓ : Nat} (X Y : (T.C.S p).U (ℓ + 1)),
    (B.C.S p).CodeEq (fib X) (fib Y) ↔ (T.C.S p).CodeEq X Y
  fib_res : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (X : (T.C.S p).U (ℓ + 1)),
    (B.C.S q).CodeEq (B.C.resU h (fib X)) (fib (T.C.resU h X))
  /-- The element of the model below of an element of the code. -/
  toT : ∀ {p : K.P} {ℓ : Nat} {X : (T.C.S p).U (ℓ + 1)}, (B.C.S p).El (fib X) → (T.C.S p).El X
  /-- The element of the code of an element of the model below. -/
  ofT : ∀ {p : K.P} {ℓ : Nat} {X : (T.C.S p).U (ℓ + 1)}, (T.C.S p).El X → (B.C.S p).El (fib X)
  toT_rel : ∀ {p : K.P} {ℓ : Nat} {X Y : (T.C.S p).U (ℓ + 1)} (x : (B.C.S p).El (fib X))
    (y : (B.C.S p).El (fib Y)), Related (T.C.S p) (toT x) (toT y) ↔ Related (B.C.S p) x y
  toT_ofT : ∀ {p : K.P} {ℓ : Nat} {X : (T.C.S p).U (ℓ + 1)} (y : (T.C.S p).El X),
    (T.C.S p).Eqv X (toT (ofT y)) y
  toT_res : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {X : (T.C.S p).U (ℓ + 1)} (x : (B.C.S p).El (fib X)),
    Related (T.C.S q) (toT ((B.C.S q).cast (fib_res h X) (B.C.resEl h x))) (T.C.resEl h (toT x))
  /-- The proposition of the model below of a proposition of the model above. -/
  prp : ∀ {p : K.P}, (B.C.S p).U 0 → (T.C.S p).U 0
  /-- The proposition of the model above of a proposition of the model below. -/
  prp' : ∀ {p : K.P}, (T.C.S p).U 0 → (B.C.S p).U 0
  prp_eq : ∀ {p : K.P} (A A' : (B.C.S p).U 0), (B.C.S p).CodeEq A A' ↔ (T.C.S p).CodeEq (prp A) (prp A')
  prp_res : ∀ {p q : K.P} (h : K.le q p) (A : (B.C.S p).U 0),
    (T.C.S q).CodeEq (prp (B.C.resU h A)) (T.C.resU h (prp A))
  prp_prp' : ∀ {p : K.P} (X : (T.C.S p).U 0), (T.C.S p).CodeEq (prp (prp' X)) X
  prpEl : ∀ {p : K.P} {A : (B.C.S p).U 0}, (B.C.S p).El A → (T.C.S p).El (prp A)
  prpEl' : ∀ {p : K.P} {A : (B.C.S p).U 0}, (T.C.S p).El (prp A) → (B.C.S p).El A
  /-- The universe of level `n`: a code of the model above. -/
  uni : (p : K.P) → (B.C.S p).U (n + 1)
  /-- A code of level `n` of the model below, as an element of the universe. -/
  uniIn : ∀ {p : K.P}, (T.C.S p).U n → (B.C.S p).El (uni p)
  /-- The code of level `n` of the model below of an element of the universe. -/
  uniOut : ∀ {p : K.P}, (B.C.S p).El (uni p) → (T.C.S p).U n
  uniOut_in : ∀ {p : K.P} (X : (T.C.S p).U n), (T.C.S p).CodeEq (uniOut (uniIn X)) X
  /-- The relation of the universe is the equality of the codes of the model below. -/
  uni_eqv : ∀ {p : K.P} (x y : (B.C.S p).El (uni p)),
    (B.C.S p).Eqv (uni p) x y ↔ (T.C.S p).CodeEq (uniOut x) (uniOut y)
  uni_along : ∀ {p q : K.P} (h : K.le q p), CodeAlong B.C h (uni p) (uni q)
  uniOut_along : ∀ {p q : K.P} (h : K.le q p) (a : (B.C.S p).El (uni p)) (a₁ : (B.C.S q).El (uni q)),
    ElAlong B.C h a a₁ → CodeAlong T.C h (uniOut a) (uniOut a₁)

namespace StepBase

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## The names and the core -/

/-- **The names of the codes of the step** at a positive level: a code of the model below whose code of the model
above is equal to the code, at a level up to `n`; no condition above `n`. -/
inductive NameS (p : K.P) (ℓ : Nat) (A : (S.B.C.S p).U (ℓ + 1)) : Type (w + 1) where
  | lo (X : (S.T.C.S p).U (ℓ + 1)) (h : ℓ + 1 ≤ n) (e : (S.B.C.S p).CodeEq A (S.fib X)) : NameS p ℓ A
  | hi (h : n < ℓ + 1) : NameS p ℓ A

/-- The names of the codes of the step: none at level `0`, `NameS` at the levels above. -/
def Name (p : K.P) : (ℓ : Nat) → (S.B.C.S p).U ℓ → Type (w + 1)
  | 0, _ => PUnit
  | ℓ + 1, A => NameS S p ℓ A

variable {S}

/-- The name of a restriction, at a positive level: the restriction of the code of the model below. -/
def NameS.res {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A : (S.B.C.S p).U (ℓ + 1)} :
    NameS S p ℓ A → NameS S q ℓ (S.B.C.resU hq A)
  | .lo X h e => .lo (S.T.C.resU hq X) h
      (((S.B.C.S q).codeEq_equiv (ℓ + 1)).trans (S.B.C.resU_congr hq e) (S.fib_res hq X))
  | .hi h => .hi h

/-- The name of a restriction. -/
def Name.res {p q : K.P} (hq : K.le q p) :
    {ℓ : Nat} → {A : (S.B.C.S p).U ℓ} → Name S p ℓ A → Name S q ℓ (S.B.C.resU hq A)
  | 0, _, _ => PUnit.unit
  | _ + 1, _, nm => NameS.res hq nm

variable (S)

/-- The names of the step, on the core of the model above. -/
def deco : Deco S.B.C where
  Nm := Name S
  res := fun {_ _} h {_ _} nm => nm.res h

/-- **The core of the step.** -/
def core : KripkeCore.{v, w + 1} K :=
  S.deco.core

variable {S}

/-- The name of a code of the model above at a level formed directly (level `0` or above `n`). -/
def Name.ofDirect {p : K.P} : {ℓ : Nat} → (F : (S.B.C.S p).U ℓ) → (ℓ = 0 ∨ n < ℓ) → Name S p ℓ F
  | 0, _, _ => PUnit.unit
  | _ + 1, _, h => .hi (h.elim (fun e => Nat.noConfusion e) (fun h => h))

/-- **The code of the step of a code of the model above at a level formed directly.** Its first component is the
code, by definition, so its elements are those of the code. -/
def hiCode {p : K.P} {ℓ : Nat} (F : (S.B.C.S p).U ℓ) (h : ℓ = 0 ∨ n < ℓ) : (S.core.S p).U ℓ :=
  ⟨F, Name.ofDirect F h⟩

/-! ## The code of the model below of a code of a level up to `n` -/

/-- The code of the model below of a name. -/
def NameS.codeT {p : K.P} {ℓ : Nat} {A : (S.B.C.S p).U (ℓ + 1)} :
    NameS S p ℓ A → ℓ + 1 ≤ n → (S.T.C.S p).U (ℓ + 1)
  | .lo X _ _, _ => X
  | .hi h, h' => absurd h' (Nat.not_le_of_lt h)

/-- The code of a name is equal to the code of the model above of its code of the model below. -/
theorem NameS.eq_fib {p : K.P} {ℓ : Nat} {A : (S.B.C.S p).U (ℓ + 1)} :
    (nm : NameS S p ℓ A) → (h : ℓ + 1 ≤ n) → (S.B.C.S p).CodeEq A (S.fib (nm.codeT h))
  | .lo _ _ e, _ => e
  | .hi h, h' => absurd h' (Nat.not_le_of_lt h)

variable (S)

/-- **The code of the model below of a code of the step of a level up to `n`.** -/
def codeT {p : K.P} : {ℓ : Nat} → (S.core.S p).U ℓ → ℓ ≤ n → (S.T.C.S p).U ℓ
  | 0, A, _ => S.prp A.1
  | _ + 1, A, h => NameS.codeT A.2 h

/-- A code of a positive level up to `n` is equal to the code of the model above of its code of the model below. -/
theorem eq_fib {p : K.P} {ℓ : Nat} (A : (S.core.S p).U (ℓ + 1)) (h : ℓ + 1 ≤ n) :
    (S.B.C.S p).CodeEq A.1 (S.fib (S.codeT A h)) :=
  NameS.eq_fib A.2 h

/-- The element of the model below of an element of a code of a level up to `n`. -/
def elT {p : K.P} : {ℓ : Nat} → (A : (S.core.S p).U ℓ) → (h : ℓ ≤ n) → (S.core.S p).El A →
    (S.T.C.S p).El (S.codeT A h)
  | 0, _, _, x => S.prpEl x
  | _ + 1, A, h, x => S.toT ((S.B.C.S p).cast (S.eq_fib A h) x)

/-- The element of a code of a level up to `n` of an element of the model below. -/
def elT' {p : K.P} : {ℓ : Nat} → (A : (S.core.S p).U ℓ) → (h : ℓ ≤ n) → (S.T.C.S p).El (S.codeT A h) →
    (S.core.S p).El A
  | 0, _, _, y => S.prpEl' y
  | ℓ + 1, A, h, y => (S.B.C.S p).cast (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm (S.eq_fib A h)) (S.ofT y)

/-- **Two codes of a level up to `n` are equal exactly when their codes of the model below are.** -/
theorem codeT_eq_iff {p : K.P} {ℓ : Nat} (A B : (S.core.S p).U ℓ) (h : ℓ ≤ n) :
    (S.core.S p).CodeEq A B ↔ (S.T.C.S p).CodeEq (S.codeT A h) (S.codeT B h) := by
  cases ℓ with
  | zero => exact S.prp_eq A.1 B.1
  | succ ℓ =>
    exact ⟨fun c => (S.fib_eq _ _).mp (((S.B.C.S p).codeEq_equiv (ℓ + 1)).trans
        (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm (S.eq_fib A h))
        (((S.B.C.S p).codeEq_equiv (ℓ + 1)).trans c (S.eq_fib B h))),
      fun c => ((S.B.C.S p).codeEq_equiv (ℓ + 1)).trans (S.eq_fib A h)
        (((S.B.C.S p).codeEq_equiv (ℓ + 1)).trans ((S.fib_eq _ _).mpr c)
          (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm (S.eq_fib B h)))⟩

/-- **The code of the model below of a restriction is the restriction of the code of the model below.** -/
theorem codeT_res {p q : K.P} (hq : K.le q p) {ℓ : Nat} (A : (S.core.S p).U ℓ) (h : ℓ ≤ n) :
    (S.T.C.S q).CodeEq (S.codeT (S.core.resU hq A) h) (S.T.C.resU hq (S.codeT A h)) := by
  cases ℓ with
  | zero => exact S.prp_res hq A.1
  | succ ℓ =>
    obtain ⟨A, a⟩ := A
    cases a with
    | lo X hn e => exact (S.T.C.S q).codeEq_refl _
    | hi hn => exact absurd h (Nat.not_le_of_lt hn)

/-- **Two elements of codes of a level up to `n` are related exactly when their elements of the model below
are.** -/
theorem elT_related_iff {p : K.P} {ℓ : Nat} {A B : (S.core.S p).U ℓ} (h : ℓ ≤ n) (x : (S.core.S p).El A)
    (y : (S.core.S p).El B) :
    Related (S.core.S p) x y ↔ Related (S.T.C.S p) (S.elT A h x) (S.elT B h y) := by
  cases ℓ with
  | zero =>
    exact ⟨fun r => related_of_prop (C := S.T.C) ((S.codeT_eq_iff A B h).mp r.codeEq) _ _,
      fun r => related_of_prop (C := S.core) ((S.codeT_eq_iff A B h).mpr r.codeEq) x y⟩
  | succ ℓ =>
    exact ⟨fun r => (S.toT_rel _ _).mpr (Related.trans (Related.symm (Related.cast (S := S.B.C.S p) _ x))
        (Related.trans r (Related.cast (S := S.B.C.S p) _ y))),
      fun r => (S.deco.related_iff x y).mpr (Related.trans (Related.cast (S := S.B.C.S p) (S.eq_fib A h) x)
        (Related.trans ((S.toT_rel _ _).mp r)
          (Related.symm (Related.cast (S := S.B.C.S p) (S.eq_fib B h) y))))⟩

theorem elT_elT' {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (h : ℓ ≤ n) (y : (S.T.C.S p).El (S.codeT A h)) :
    (S.T.C.S p).Eqv _ (S.elT A h (S.elT' A h y)) y := by
  cases ℓ with
  | zero => exact S.T.C.prop_irrel _ _
  | succ ℓ =>
    exact (S.T.C.S p).eqv_trans
      (Related.eqv ((S.toT_rel _ _).mpr (Related.symm (Related.trans
        (Related.cast (S := S.B.C.S p) (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm (S.eq_fib A h)) (S.ofT y))
        (Related.cast (S := S.B.C.S p) (S.eq_fib A h) _)))))
      (S.toT_ofT y)

theorem elT'_elT {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (h : ℓ ≤ n) (x : (S.core.S p).El A) :
    (S.core.S p).Eqv A (S.elT' A h (S.elT A h x)) x :=
  Related.eqv ((S.elT_related_iff h _ _).mpr (Related.of_eqv (S.elT_elT' A h _)))

/-- **The element of the model below of a restriction is the restriction of the element of the model below.** -/
theorem elT_res {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A : (S.core.S p).U ℓ} (h : ℓ ≤ n)
    (x : (S.core.S p).El A) :
    Related (S.T.C.S q) (S.elT (S.core.resU hq A) h (S.core.resEl hq x)) (S.T.C.resEl hq (S.elT A h x)) := by
  cases ℓ with
  | zero => exact related_of_prop (C := S.T.C) (S.codeT_res hq A h) _ _
  | succ ℓ =>
    obtain ⟨A, a⟩ := A
    cases a with
    | lo X hn e =>
      -- both sides are `toT` of elements of `fib (resU hq X)` that are related in the model above
      refine Related.trans ((S.toT_rel _ _).mpr ?_) (S.toT_res hq ((S.B.C.S p).cast e x))
      exact Related.trans (Related.symm (Related.cast (S := S.B.C.S q) _ (S.B.C.resEl hq x)))
        (Related.trans (S.B.C.resEl_related hq (Related.cast (S := S.B.C.S p) e x))
          (Related.cast (S := S.B.C.S q) _ _))
    | hi hn => exact absurd h (Nat.not_le_of_lt hn)

/-! ## The code of the step of a code of the model below -/

/-- **The code of the step of a code of the model below of a level up to `n`.** -/
def ofCodeT {p : K.P} : {ℓ : Nat} → (S.T.C.S p).U ℓ → ℓ ≤ n → (S.core.S p).U ℓ
  | 0, X, _ => ⟨S.prp' X, PUnit.unit⟩
  | _ + 1, X, h => ⟨S.fib X, .lo X h ((S.B.C.S p).codeEq_refl _)⟩

/-- The code of the model below of the code of the step of a code of the model below is that code. -/
theorem codeT_ofCodeT {p : K.P} :
    ∀ {ℓ : Nat} (X : (S.T.C.S p).U ℓ) (h : ℓ ≤ n), (S.T.C.S p).CodeEq (S.codeT (S.ofCodeT X h) h) X
  | 0, X, _ => S.prp_prp' X
  | _ + 1, X, _ => (S.T.C.S p).codeEq_refl X

/-- The code of the step of the code of the model below of a code is that code. -/
theorem ofCodeT_codeT {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (h : ℓ ≤ n) :
    (S.core.S p).CodeEq (S.ofCodeT (S.codeT A h) h) A :=
  (S.codeT_eq_iff _ _ h).mpr (S.codeT_ofCodeT _ h)

/-- Equal codes of the model below have equal codes of the step. -/
theorem ofCodeT_congr {p : K.P} {ℓ : Nat} {X Y : (S.T.C.S p).U ℓ} (h : ℓ ≤ n) (c : (S.T.C.S p).CodeEq X Y) :
    (S.core.S p).CodeEq (S.ofCodeT X h) (S.ofCodeT Y h) :=
  (S.codeT_eq_iff _ _ h).mpr (((S.T.C.S p).codeEq_equiv ℓ).trans (S.codeT_ofCodeT X h)
    (((S.T.C.S p).codeEq_equiv ℓ).trans c (((S.T.C.S p).codeEq_equiv ℓ).symm (S.codeT_ofCodeT Y h))))

/-- The code of the step of a restriction is the restriction of the code of the step. -/
theorem ofCodeT_res {p q : K.P} (hq : K.le q p) {ℓ : Nat} (X : (S.T.C.S p).U ℓ) (h : ℓ ≤ n) :
    (S.core.S q).CodeEq (S.core.resU hq (S.ofCodeT X h)) (S.ofCodeT (S.T.C.resU hq X) h) :=
  (S.codeT_eq_iff _ _ h).mpr (((S.T.C.S q).codeEq_equiv ℓ).trans (S.codeT_res hq (S.ofCodeT X h) h)
    (((S.T.C.S q).codeEq_equiv ℓ).trans (S.T.C.resU_congr hq (S.codeT_ofCodeT X h))
      (((S.T.C.S q).codeEq_equiv ℓ).symm (S.codeT_ofCodeT _ h))))

/-- The element of the code of the step of an element of a code of the model below. -/
def ofElT {p : K.P} {ℓ : Nat} {X : (S.T.C.S p).U ℓ} (h : ℓ ≤ n) (y : (S.T.C.S p).El X) :
    (S.core.S p).El (S.ofCodeT X h) :=
  S.elT' (S.ofCodeT X h) h ((S.T.C.S p).cast (((S.T.C.S p).codeEq_equiv ℓ).symm (S.codeT_ofCodeT X h)) y)

/-- The element of a code of the model below of an element of its code of the step. -/
def toElT {p : K.P} {ℓ : Nat} {X : (S.T.C.S p).U ℓ} (h : ℓ ≤ n) (x : (S.core.S p).El (S.ofCodeT X h)) :
    (S.T.C.S p).El X :=
  (S.T.C.S p).cast (S.codeT_ofCodeT X h) (S.elT (S.ofCodeT X h) h x)

theorem toElT_related {p : K.P} {ℓ : Nat} {X : (S.T.C.S p).U ℓ} (h : ℓ ≤ n)
    (x : (S.core.S p).El (S.ofCodeT X h)) :
    Related (S.T.C.S p) (S.toElT h x) (S.elT (S.ofCodeT X h) h x) :=
  Related.symm (Related.cast _ _)

theorem elT_ofElT {p : K.P} {ℓ : Nat} {X : (S.T.C.S p).U ℓ} (h : ℓ ≤ n) (y : (S.T.C.S p).El X) :
    Related (S.T.C.S p) (S.elT (S.ofCodeT X h) h (S.ofElT h y)) y :=
  Related.trans (Related.of_eqv (S.elT_elT' _ h _)) (Related.symm (Related.cast _ _))

theorem toElT_ofElT {p : K.P} {ℓ : Nat} {X : (S.T.C.S p).U ℓ} (h : ℓ ≤ n) (y : (S.T.C.S p).El X) :
    (S.T.C.S p).Eqv X (S.toElT h (S.ofElT h y)) y :=
  Related.eqv (Related.trans (S.toElT_related h _) (S.elT_ofElT h y))

/-! ## Elements of restrictions -/

/-- The element of the restriction of a code of the step of an element of the restriction of its code of the model
below. -/
def elRes' {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    (y : (S.T.C.S q).El (S.T.C.resU h (S.codeT A hA))) : (S.core.S q).El (S.core.resU h A) :=
  S.elT' (S.core.resU h A) hA
    ((S.T.C.S q).cast (((S.T.C.S q).codeEq_equiv ℓ).symm (S.codeT_res h A hA)) y)

/-- The element of the restriction of the code of the model below of an element of the restriction of a code of the
step. -/
def elRes {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    (x : (S.core.S q).El (S.core.resU h A)) : (S.T.C.S q).El (S.T.C.resU h (S.codeT A hA)) :=
  (S.T.C.S q).cast (S.codeT_res h A hA) (S.elT (S.core.resU h A) hA x)

theorem elRes_related {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    (x : (S.core.S q).El (S.core.resU h A)) :
    Related (S.T.C.S q) (S.elRes A hA h x) (S.elT (S.core.resU h A) hA x) :=
  Related.symm (Related.cast _ _)

theorem elT_elRes' {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    (y : (S.T.C.S q).El (S.T.C.resU h (S.codeT A hA))) :
    Related (S.T.C.S q) (S.elT (S.core.resU h A) hA (S.elRes' A hA h y)) y :=
  Related.trans (Related.of_eqv (S.elT_elT' _ hA _)) (Related.symm (Related.cast _ _))

theorem elRes_elRes' {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    (y : (S.T.C.S q).El (S.T.C.resU h (S.codeT A hA))) :
    (S.T.C.S q).Eqv _ (S.elRes A hA h (S.elRes' A hA h y)) y :=
  Related.eqv (Related.trans (S.elRes_related A hA h _) (S.elT_elRes' A hA h y))

theorem elRes'_elRes {p : K.P} {ℓ : Nat} (A : (S.core.S p).U ℓ) (hA : ℓ ≤ n) {q : K.P} (h : K.le q p)
    (x : (S.core.S q).El (S.core.resU h A)) :
    (S.core.S q).Eqv _ (S.elRes' A hA h (S.elRes A hA h x)) x :=
  Related.eqv ((S.elT_related_iff hA _ _).mpr
    (Related.trans (S.elT_elRes' A hA h _) (S.elRes_related A hA h x)))

/-- Elements of restrictions of codes of the step are related exactly when their elements of the model below
are. -/
theorem elRes_related_iff {p p' : K.P} {ℓ : Nat} {A : (S.core.S p).U ℓ} {A' : (S.core.S p').U ℓ} (hA : ℓ ≤ n)
    {q : K.P} (h : K.le q p) (h' : K.le q p') (x : (S.core.S q).El (S.core.resU h A))
    (x' : (S.core.S q).El (S.core.resU h' A')) :
    Related (S.core.S q) x x' ↔ Related (S.T.C.S q) (S.elRes A hA h x) (S.elRes A' hA h' x') :=
  ⟨fun r => Related.trans (S.elRes_related A hA h x)
      (Related.trans ((S.elT_related_iff hA x x').mp r) (Related.symm (S.elRes_related A' hA h' x'))),
    fun r => (S.elT_related_iff hA x x').mpr (Related.trans (Related.symm (S.elRes_related A hA h x))
      (Related.trans r (S.elRes_related A' hA h' x')))⟩

/-- Elements of restrictions of codes of the model below are related exactly when their elements of the step
are. -/
theorem elRes'_related_iff {p p' : K.P} {ℓ : Nat} {A : (S.core.S p).U ℓ} {A' : (S.core.S p').U ℓ} (hA : ℓ ≤ n)
    {q : K.P} (h : K.le q p) (h' : K.le q p') (y : (S.T.C.S q).El (S.T.C.resU h (S.codeT A hA)))
    (y' : (S.T.C.S q).El (S.T.C.resU h' (S.codeT A' hA))) :
    Related (S.core.S q) (S.elRes' A hA h y) (S.elRes' A' hA h' y') ↔ Related (S.T.C.S q) y y' :=
  ⟨fun r => Related.trans (Related.symm (S.elT_elRes' A hA h y))
      (Related.trans ((S.elT_related_iff hA _ _).mp r) (S.elT_elRes' A' hA h' y')),
    fun r => (S.elT_related_iff hA _ _).mpr (Related.trans (S.elT_elRes' A hA h y)
      (Related.trans r (Related.symm (S.elT_elRes' A' hA h' y'))))⟩

end StepBase

end SheafModel
