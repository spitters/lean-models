/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepBase
import SheafModel.TowerUniv

/-!
# The universes of the general step from `n` universes to `n + 1`

For the core `S.core` of the data `S : StepBase Goal K n` of a step (`SheafModel/StepBase.lean`), the `n + 1`
universes of the step (`stepUniv`):

* the universe of a level `ℓ < n` is that of the model below `S.T` (`StepUniv.univAtLo`): the code of the step of the
  universe of `S.T`;
* the universe of level `n` is the code `S.uni` of the model above (`StepUniv.univAtTop`), a code of level `n + 1`,
  formed directly. Its elements are the codes of level `n` of the model below, and the code of the step of an
  element `x` is `S.ofCodeT (S.uniOut x)`.

`stepUniv_lo` and `stepUniv_top` state the codes of the universes of the two kinds.

This is `towerUniv` of `SheafModel/TowerUniv.lean` for the general step. There the universe of level `n` is built
from the presheaf of the codes of the model below; here it is the data `S.uni`, `S.uniIn`, `S.uniOut`.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

namespace StepUniv

/-! ## Codes and elements of the model below and of the step -/

/-- Two codes of the model below are equal exactly when their codes of the step are. -/
theorem ofCodeT_eq_iff {p : K.P} {ℓ : Nat} {X Y : (S.T.C.S p).U ℓ} (h : ℓ ≤ n) :
    (S.core.S p).CodeEq (S.ofCodeT X h) (S.ofCodeT Y h) ↔ (S.T.C.S p).CodeEq X Y :=
  ⟨fun c => ((S.T.C.S p).codeEq_equiv ℓ).trans (((S.T.C.S p).codeEq_equiv ℓ).symm (S.codeT_ofCodeT X h))
      (((S.T.C.S p).codeEq_equiv ℓ).trans ((S.codeT_eq_iff _ _ h).mp c) (S.codeT_ofCodeT Y h)),
    fun c => S.ofCodeT_congr h c⟩

/-- An element of the step is the restriction of another exactly when their elements of the model below are. -/
theorem elAlong_iff {p q : K.P} (hq : K.le q p) {ℓ : Nat} {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    (hA : ℓ ≤ n) (x : (S.core.S p).El A) (x₁ : (S.core.S q).El A₁) :
    ElAlong S.core hq x x₁ ↔ ElAlong S.T.C hq (S.elT A hA x) (S.elT A₁ hA x₁) :=
  ⟨fun r => Related.trans (Related.symm (S.elT_res hq hA x)) ((S.elT_related_iff hA _ _).mp r),
    fun r => (S.elT_related_iff hA _ _).mpr (Related.trans (S.elT_res hq hA x) r)⟩

/-! ## The universe of one level -/

/-- The universe of level `ℓ` of the step: the fields of `FullUniv` at one level. -/
structure UnivAt (S : StepBase.{v, w} Goal K n) (ℓ : Nat) : Type (max v (w + 1)) where
  univ : (p : K.P) → (S.core.S p).U (ℓ + 1)
  univIn : ∀ {p : K.P}, (S.core.S p).U ℓ → (S.core.S p).El (univ p)
  univOut : ∀ {p : K.P}, (S.core.S p).El (univ p) → (S.core.S p).U ℓ
  univOut_in : ∀ {p : K.P} (A : (S.core.S p).U ℓ), (S.core.S p).CodeEq (univOut (univIn A)) A
  univ_eqv : ∀ {p : K.P} (x y : (S.core.S p).El (univ p)),
    (S.core.S p).Eqv (univ p) x y ↔ (S.core.S p).CodeEq (univOut x) (univOut y)
  univ_along : ∀ {p q : K.P} (hq : K.le q p), CodeAlong S.core hq (univ p) (univ q)
  univOut_along : ∀ {p q : K.P} (hq : K.le q p) (a : (S.core.S p).El (univ p)) (a₁ : (S.core.S q).El (univ q)),
    ElAlong S.core hq a a₁ → CodeAlong S.core hq (univOut a) (univOut a₁)

/-! ## The universes below `n`: those of the model below -/

/-- The universe of a level `ℓ < n`: the code of the step of the universe of the model below. -/
def univLo {ℓ : Nat} (h : ℓ < n) (p : K.P) : (S.core.S p).U (ℓ + 1) :=
  S.ofCodeT (S.T.univ.univ p ℓ h) h

/-- A code of the step of a level `ℓ < n`, as an element of the universe. -/
def univInLo {ℓ : Nat} (h : ℓ < n) {p : K.P} (A : (S.core.S p).U ℓ) : (S.core.S p).El (univLo S h p) :=
  S.ofElT h (S.T.univ.univIn h (S.codeT A (Nat.le_of_lt h)))

/-- The code of the step of an element of the universe of a level `ℓ < n`. -/
def univOutLo {ℓ : Nat} (h : ℓ < n) {p : K.P} (x : (S.core.S p).El (univLo S h p)) : (S.core.S p).U ℓ :=
  S.ofCodeT (S.T.univ.univOut h (S.toElT h x)) (Nat.le_of_lt h)

theorem univOutLo_in {ℓ : Nat} (h : ℓ < n) {p : K.P} (A : (S.core.S p).U ℓ) :
    (S.core.S p).CodeEq (univOutLo S h (univInLo S h A)) A :=
  ((S.core.S p).codeEq_equiv ℓ).trans
    (S.ofCodeT_congr (Nat.le_of_lt h)
      (((S.T.C.S p).codeEq_equiv ℓ).trans
        ((S.T.univ.univ_eqv h _ _).mp (S.toElT_ofElT h (S.T.univ.univIn h (S.codeT A (Nat.le_of_lt h)))))
        (S.T.univ.univOut_in h _)))
    (S.ofCodeT_codeT A (Nat.le_of_lt h))

theorem univLo_eqv {ℓ : Nat} (h : ℓ < n) {p : K.P} (x y : (S.core.S p).El (univLo S h p)) :
    (S.core.S p).Eqv (univLo S h p) x y ↔ (S.core.S p).CodeEq (univOutLo S h x) (univOutLo S h y) :=
  ⟨fun r => S.ofCodeT_congr (Nat.le_of_lt h) ((S.T.univ.univ_eqv h _ _).mp (Related.eqv
      (Related.trans (S.toElT_related h x) (Related.trans ((S.elT_related_iff h x y).mp (Related.of_eqv r))
        (Related.symm (S.toElT_related h y)))))),
    fun c => Related.eqv ((S.elT_related_iff h x y).mpr (Related.trans (Related.symm (S.toElT_related h x))
      (Related.trans (Related.of_eqv ((S.T.univ.univ_eqv h _ _).mpr ((ofCodeT_eq_iff S (Nat.le_of_lt h)).mp c)))
        (S.toElT_related h y))))⟩

theorem univLo_along {ℓ : Nat} (h : ℓ < n) {p q : K.P} (hq : K.le q p) :
    CodeAlong S.core hq (univLo S h p) (univLo S h q) :=
  ((S.core.S q).codeEq_equiv (ℓ + 1)).trans (S.ofCodeT_res hq _ h)
    (S.ofCodeT_congr h (S.T.univ.univ_along hq h))

theorem univOutLo_along {ℓ : Nat} (h : ℓ < n) {p q : K.P} (hq : K.le q p) (a : (S.core.S p).El (univLo S h p))
    (a₁ : (S.core.S q).El (univLo S h q)) (r : ElAlong S.core hq a a₁) :
    CodeAlong S.core hq (univOutLo S h a) (univOutLo S h a₁) := by
  have r' : ElAlong S.T.C hq (S.toElT h a) (S.toElT h a₁) :=
    Related.trans (S.T.C.resEl_related hq (S.toElT_related h a))
      (Related.trans ((elAlong_iff S hq h a a₁).mp r) (Related.symm (S.toElT_related h a₁)))
  exact ((S.core.S q).codeEq_equiv ℓ).trans (S.ofCodeT_res hq _ (Nat.le_of_lt h))
    (S.ofCodeT_congr (Nat.le_of_lt h) (S.T.univ.univOut_along hq h (S.toElT h a) (S.toElT h a₁) r'))

/-- The universe of a level below `n`. -/
def univAtLo {ℓ : Nat} (h : ℓ < n) : UnivAt S ℓ where
  univ := univLo S h
  univIn := fun {_} A => univInLo S h A
  univOut := fun {_} x => univOutLo S h x
  univOut_in := fun {_} A => univOutLo_in S h A
  univ_eqv := fun {_} x y => univLo_eqv S h x y
  univ_along := fun {_ _} hq => univLo_along S h hq
  univOut_along := fun {_ _} hq a a₁ r => univOutLo_along S h hq a a₁ r

/-! ## The universe of level `n`: the codes of level `n` of the model below -/

/-- The universe of level `n`: the code `S.uni` of the model above, a code of the level `n + 1`, formed directly. -/
def univTop (p : K.P) : (S.core.S p).U (n + 1) :=
  StepBase.hiCode (S.uni p) (.inr (Nat.lt_succ_self n))

/-- A code of the step of level `n`, as an element of the universe: its code of the model below. -/
def univInTop {p : K.P} (A : (S.core.S p).U n) : (S.core.S p).El (univTop S p) :=
  S.uniIn (S.codeT A (Nat.le_refl n))

/-- The code of the step of an element of the universe of level `n`. -/
def univOutTop {p : K.P} (x : (S.core.S p).El (univTop S p)) : (S.core.S p).U n :=
  S.ofCodeT (S.uniOut x) (Nat.le_refl n)

theorem univOutTop_in {p : K.P} (A : (S.core.S p).U n) :
    (S.core.S p).CodeEq (univOutTop S (univInTop S A)) A :=
  ((S.core.S p).codeEq_equiv n).trans (S.ofCodeT_congr (Nat.le_refl n) (S.uniOut_in _))
    (S.ofCodeT_codeT A (Nat.le_refl n))

theorem univTop_eqv {p : K.P} (x y : (S.core.S p).El (univTop S p)) :
    (S.core.S p).Eqv (univTop S p) x y ↔ (S.core.S p).CodeEq (univOutTop S x) (univOutTop S y) :=
  ⟨fun r => S.ofCodeT_congr (Nat.le_refl n) ((S.uni_eqv x y).mp r),
    fun c => (S.uni_eqv x y).mpr ((ofCodeT_eq_iff S (Nat.le_refl n)).mp c)⟩

theorem univTop_along {p q : K.P} (hq : K.le q p) : CodeAlong S.core hq (univTop S p) (univTop S q) :=
  S.uni_along hq

theorem univOutTop_along {p q : K.P} (hq : K.le q p) (a : (S.core.S p).El (univTop S p))
    (a₁ : (S.core.S q).El (univTop S q)) (r : ElAlong S.core hq a a₁) :
    CodeAlong S.core hq (univOutTop S a) (univOutTop S a₁) :=
  ((S.core.S q).codeEq_equiv n).trans (S.ofCodeT_res hq _ (Nat.le_refl n))
    (S.ofCodeT_congr (Nat.le_refl n) (S.uniOut_along hq a a₁ r))

/-- The universe of level `n`. -/
def univAtTop : UnivAt S n where
  univ := univTop S
  univIn := fun {_} A => univInTop S A
  univOut := fun {_} x => univOutTop S x
  univOut_in := fun {_} A => univOutTop_in S A
  univ_eqv := fun {_} x y => univTop_eqv S x y
  univ_along := fun {_ _} hq => univTop_along S hq
  univOut_along := fun {_ _} hq a a₁ r => univOutTop_along S hq a a₁ r

/-! ## The `n + 1` universes -/

/-- The universe of level `n`, at a level equal to `n`. -/
def univAtEq : {ℓ : Nat} → n = ℓ → UnivAt S ℓ
  | _, rfl => univAtTop S

/-- The universe of a level `ℓ < n + 1`: that of the model below for `ℓ < n`, the codes of the model below at `n`. -/
def univAt (ℓ : Nat) (h : ℓ < n + 1) : UnivAt S ℓ :=
  if h' : ℓ < n then univAtLo S h' else univAtEq S (Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_lt_succ h))

theorem univAt_lo {ℓ : Nat} (h : ℓ < n + 1) (h' : ℓ < n) : univAt S ℓ h = univAtLo S h' :=
  Tower.dite_pos' _ _ _ h'

theorem univAt_top (h : n < n + 1) : univAt S n h = univAtTop S :=
  Tower.dite_neg' _ _ _ (Nat.lt_irrefl n)

end StepUniv

/-- **The `n + 1` universes of the step**: the universes below `n` are those of the model below, and the elements of
the universe of level `n` are the codes of level `n` of the model below. -/
def stepUniv : FullUniv S.core (n + 1) where
  univ := fun p ℓ h => (StepUniv.univAt S ℓ h).univ p
  univIn := fun {_ _} h A => (StepUniv.univAt S _ h).univIn A
  univOut := fun {_ _} h x => (StepUniv.univAt S _ h).univOut x
  univOut_in := fun {_ _} h A => (StepUniv.univAt S _ h).univOut_in A
  univ_eqv := fun {_ _} h x y => (StepUniv.univAt S _ h).univ_eqv x y
  univ_along := fun {_ _} hq {_} h => (StepUniv.univAt S _ h).univ_along hq
  univOut_along := fun {_ _} hq {_} h a a₁ r => (StepUniv.univAt S _ h).univOut_along hq a a₁ r

/-- **The universe of level `n` of the step is the code `S.uni` of the model above**, formed directly: its elements
are the elements of `S.uni`, the codes of level `n` of the model below. -/
theorem stepUniv_top (p : K.P) :
    (stepUniv S).univ p n (Nat.lt_succ_self n) = StepBase.hiCode (S.uni p) (.inr (Nat.lt_succ_self n)) :=
  congrArg (fun U : StepUniv.UnivAt S n => U.univ p) (StepUniv.univAt_top S (Nat.lt_succ_self n))

/-- The universe of the step of a level below `n` is the code of the step of the universe of the model below. -/
theorem stepUniv_lo (p : K.P) {ℓ : Nat} (h : ℓ < n + 1) (h' : ℓ < n) :
    (stepUniv S).univ p ℓ h = S.ofCodeT (S.T.univ.univ p ℓ h') h' :=
  congrArg (fun U : StepUniv.UnivAt S ℓ => U.univ p) (StepUniv.univAt_lo S h h')

end SheafModel
