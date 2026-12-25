/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerFibre
import SheafModel.FullFormers
import SheafModel.PresheafFamily

/-!
# The core of the step from `n` universes to `n + 1`

Let `T` be the formers of a full model with `n` universes over a preorder `K₁`, in the universe of `K₁`, whose propositions
are the sieves (`P : PropSieve T.C`). The step builds a model with `n + 1` universes over `BasePreorder.lift K₁`, one
universe higher. Its codes are codes of the presheaf model over `BasePreorder.lift K₁` with a *name*:

* at level `0`, a sieve (no name);
* at a level `ℓ + 1 ≤ n`, the presheaf `Fibre.fib hp X` of a code `X` of `T` (`NameS.lo`): the codes of the levels up to
  `n` are those of `T`;
* at a level above `n`, any presheaf of codes (`NameS.hi`).

The elements, the relations, the equality of codes, the cast and the restrictions are those of the presheaf model
(`Deco.core`: a core with named codes). So every former of the presheaf model is a former of the step at the levels
`0` and above `n`, and the formers of `T` are transported at the levels `1` to `n` along

* `codeT A h : (T.C.S p.down).U ℓ`, the code of `T` of a code of level `ℓ ≤ n`, with `codeT_eq_iff` and `codeT_res`;
* `elT`, `elT'`, between the elements of `A` and those of `codeT A h`, with `elT_related_iff`, `elT_elT'`, `elT'_elT`,
  `elT_res`;
* `loCode X h`, the code of the step of a code `X` of `T` of a level `ℓ + 1 ≤ n`, with `loEl` and `loOut` on elements.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code SmallSetoid)

/-! ## A core with named codes -/

section Deco

variable {K : BasePreorder.{v}}

/-- **Names for the codes of a core**, stable under restriction. -/
structure Deco (C : KripkeCore.{v, w} K) : Type (max v (w + 1)) where
  /-- The names of a code. -/
  Nm : ∀ (p : K.P) (ℓ : Nat), (C.S p).U ℓ → Type w
  /-- The name of a restriction. -/
  res : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ}, Nm p ℓ A → Nm q ℓ (C.resU h A)

variable {C : KripkeCore.{v, w} K}

/-- The setoid model of the named codes at a stage: all its relations are those of the codes. -/
def Deco.stage (D : Deco C) (p : K.P) : SetoidCore.{w} where
  U := fun ℓ => (A : (C.S p).U ℓ) × D.Nm p ℓ A
  El := fun A => (C.S p).El A.1
  Eqv := fun A => (C.S p).Eqv A.1
  eqv_equiv := fun A => (C.S p).eqv_equiv A.1
  CodeEq := fun A B => (C.S p).CodeEq A.1 B.1
  codeEq_equiv := fun ℓ =>
    ⟨fun A => (C.S p).codeEq_refl A.1, fun h => ((C.S p).codeEq_equiv ℓ).symm h,
      fun h h' => ((C.S p).codeEq_equiv ℓ).trans h h'⟩
  cast := fun h x => (C.S p).cast h x
  cast_eqv := fun {_ _ _} h {_ _} r => (C.S p).cast_eqv h r
  cast_refl := fun h x => (C.S p).cast_refl h x
  cast_trans := fun h₁ h₂ h₃ x => (C.S p).cast_trans h₁ h₂ h₃ x

/-- **The core of the named codes.** -/
def Deco.core (D : Deco C) : KripkeCore.{v, w} K where
  S := D.stage
  resU := fun {_ _} h {_} A => ⟨C.resU h A.1, D.res h A.2⟩
  resEl := fun {_ _} h {_ _} x => C.resEl h x
  resU_congr := fun {_ _} h {_ _ _} c => C.resU_congr h c
  resEl_hEqv := fun {_ _} h {_ _ _} c {_ _} r => C.resEl_hEqv h c r
  resU_refl := fun A => C.resU_refl A.1
  resEl_refl := fun x => C.resEl_refl x
  resU_trans := fun {_ _ _} h h' {_} A => C.resU_trans h h' A.1
  resEl_trans := fun {_ _ _} h h' {_ _} x => C.resEl_trans h h' x
  prop_irrel := fun x y => C.prop_irrel x y

variable (D : Deco C)

/-- The relation of two elements of named codes is that of the codes. -/
theorem Deco.related_iff {p : K.P} {ℓ : Nat} {A B : (D.core.S p).U ℓ} (x : (D.core.S p).El A)
    (y : (D.core.S p).El B) : Related (D.core.S p) x y ↔ Related (C.S p) (A := A.1) (B := B.1) x y :=
  Iff.rfl

/-- The family of codes of a family of named codes. -/
def Deco.famFst {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} (B : KripkeFamily D.core A ℓ') :
    KripkeFamily C A.1 ℓ' where
  fam := fun h x => (B.fam h x).1
  resp := fun {_} h {_ _} r => B.resp h r
  nat := fun h h' x => B.nat h h' x

/-- A function into a family of named codes is a function into the family of the codes. -/
def Deco.funFst {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} {B : KripkeFamily D.core A ℓ'}
    (f : KripkeFunction D.core A B) : KripkeFunction C A.1 (D.famFst B) where
  f := fun h y => f.f h y
  resp := fun {_} h {_ _} r => f.resp h r
  nat := fun h h' y => f.nat h h' y

/-- A function into the family of the codes is a function into the family of named codes. -/
def Deco.funOfFst {p : K.P} {ℓ ℓ' : Nat} {A : (D.core.S p).U ℓ} {B : KripkeFamily D.core A ℓ'}
    (f : KripkeFunction C A.1 (D.famFst B)) : KripkeFunction D.core A B where
  f := fun h y => f.f h y
  resp := fun {_} h {_ _} r => f.resp h r
  nat := fun h h' y => f.nat h h' y

/-- The relation on a code of a relation on a named code. -/
def Deco.relFst {p : K.P} {ℓ : Nat} {A : (D.core.S p).U ℓ} (R : KripkeRelation D.core A) :
    KripkeRelation C A.1 where
  rel := fun h x y => (R.rel h x y).1
  coh := fun h h' x y x' y' r r' => R.coh h h' x y x' y' r r'

end Deco

/-! ## The names of the step -/

namespace Tower

open PresheafModel Fibre

variable {K₁ : BasePreorder.{u + 1}}

/-- The sieve on a stage of `K₁` of a sieve on the stage of the lifted preorder. -/
def sieveDown {p : (BasePreorder.lift K₁).P} (S : Sieve (BasePreorder.lift K₁) p) : Sieve K₁ p.down :=
  ⟨fun q h => S.1 ⟨q⟩ h, fun q s h h' x => S.2 ⟨q⟩ ⟨s⟩ h h' x⟩

/-- The sieve on a stage of the lifted preorder of a sieve on the stage of `K₁`. -/
def sieveUp {p : (BasePreorder.lift K₁).P} (S : Sieve K₁ p.down) : Sieve (BasePreorder.lift K₁) p :=
  ⟨fun q h => S.1 q.down h, fun q s h h' x => S.2 q.down s.down h h' x⟩

/-- **The names of the codes of the step**: a sieve at level `0`, a code of `T` at the levels `1` to `n`, and any
presheaf of codes above. A code of `T` at a stage `p₀` names a code at every stage `p ≤ p₀`, so that the name of a
restriction is formed without restricting in `T`. -/
inductive NameS (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) (p : (BasePreorder.lift K₁).P) (ℓ : Nat) :
    CodePresheaf (BasePreorder.lift K₁) p → Type (u + 2) where
  | lo {p₀ : (BasePreorder.lift K₁).P} (hp : (BasePreorder.lift K₁).le p p₀)
      (X : (TC.S p₀.down).U (ℓ + 1)) (h : ℓ + 1 ≤ n) : NameS TC n p ℓ (fib TC hp X)
  | hi (h : n < ℓ + 1) (F : CodePresheaf (BasePreorder.lift K₁) p) : NameS TC n p ℓ F

/-- The names of the codes of the step: none at level `0`, where every code is a sieve, and `NameS` at the levels
above. The level of `NameS` is a parameter, so that a case analysis of a name does not compare levels. -/
def Name (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) (p : (BasePreorder.lift K₁).P) :
    (ℓ : Nat) → PU (BasePreorder.lift K₁) p ℓ → Type (u + 2)
  | 0, _ => PUnit
  | ℓ + 1, F => NameS TC n p ℓ F

/-- The name of a restriction, at a level above `0`. -/
def NameS.res {TC : KripkeCore.{u + 1, u + 1} K₁} {n : Nat} {p q : (BasePreorder.lift K₁).P}
    (hq : (BasePreorder.lift K₁).le q p) {ℓ : Nat} :
    {F : CodePresheaf (BasePreorder.lift K₁) p} → NameS TC n p ℓ F → NameS TC n q ℓ (CodePresheaf.res hq F)
  | _, .lo hp X h => .lo ((BasePreorder.lift K₁).trans hq hp) X h
  | _, .hi h F => .hi h (CodePresheaf.res hq F)

/-- The name of a restriction. -/
def Name.res {TC : KripkeCore.{u + 1, u + 1} K₁} {n : Nat} {p q : (BasePreorder.lift K₁).P}
    (hq : (BasePreorder.lift K₁).le q p) :
    {ℓ : Nat} → {A : PU (BasePreorder.lift K₁) p ℓ} → Name TC n p ℓ A → Name TC n q ℓ (resPU hq A)
  | 0, _, _ => PUnit.unit
  | _ + 1, _, nm => NameS.res hq nm

/-- The names of the step, on the core of the presheaf model. -/
def deco (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) : Deco (presheafCore (BasePreorder.lift K₁)) where
  Nm := Name TC n
  res := fun {_ _} h {_ _} nm => nm.res h

/-- **The core of the step.** -/
noncomputable def core (TC : KripkeCore.{u + 1, u + 1} K₁) (n : Nat) :
    KripkeCore.{u + 2, u + 2} (BasePreorder.lift K₁) :=
  (deco TC n).core

/-! ## The two kinds of levels -/

/-- **A level of the step is formed directly in the presheaf model** (level `0` and the levels above `n`) **or in the
model below** (the levels `1` to `n`). -/
inductive Lvl (n ℓ : Nat) : Type where
  | direct (h : ℓ = 0 ∨ n < ℓ) : Lvl n ℓ
  | low (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ n) : Lvl n ℓ

/-- The kind of a level. -/
def lvl (n : Nat) : (ℓ : Nat) → Lvl n ℓ
  | 0 => .direct (.inl rfl)
  | ℓ + 1 => if h : ℓ + 1 ≤ n then .low (Nat.succ_le_succ (Nat.zero_le ℓ)) h else .direct (.inr (Nat.lt_of_not_le h))

/-- The name of a code of the presheaf model at a level formed directly. -/
def Name.ofDirect {TC : KripkeCore.{u + 1, u + 1} K₁} {n : Nat} {p : (BasePreorder.lift K₁).P} :
    {ℓ : Nat} → (F : PU (BasePreorder.lift K₁) p ℓ) → (ℓ = 0 ∨ n < ℓ) → Name TC n p ℓ F
  | 0, _, _ => PUnit.unit
  | _ + 1, F, h => .hi (h.elim (fun e => Nat.noConfusion e) (fun h => h)) F

/-- **The code of the step of a code of the presheaf model at a level formed directly.** Its first component is the
code, by definition, so its elements are those of the code. -/
def hiCode {TC : KripkeCore.{u + 1, u + 1} K₁} {n : Nat} {p : (BasePreorder.lift K₁).P} {ℓ : Nat}
    (F : PU (BasePreorder.lift K₁) p ℓ) (h : ℓ = 0 ∨ n < ℓ) : ((core TC n).S p).U ℓ :=
  ⟨F, Name.ofDirect F h⟩

end Tower

end SheafModel
