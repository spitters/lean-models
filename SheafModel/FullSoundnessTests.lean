/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullSoundnessInstances
import SheafModel.FullWithinLemmas
import SheafModel.FullUniverses
import Constructive.TypeTheory.LevelZero

/-!
# Tests of soundness in a full model

Derivations that are within one universe and derivations that are not, the values of their interpretations, and the
corollaries applied to them. The tests show that `Der.Within 1` is not empty where it matters (a sort as a term, a
type of the top level as a type, `Π` into the propositions, `∀ P : Sort 0, P`, sums and the unit type from level `1`,
a quotient) and that it excludes what it names.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

namespace Tests

universe v w

open TypeTheory Sheaf

/-! ## Within one universe -/

/-- `Sort 0 : Sort 1` is within one universe. -/
example : (Der.sortDF (Γ := Ctx.nil) 0).Within 1 := Nat.lt_succ_self 0

/-- `Sort 1 : Sort 2` is not: with one universe, `Sort 1` is the level of the types and not a term. -/
example : ¬ (Der.sortDF (Γ := Ctx.nil) 1).Within 1 := Nat.lt_irrefl 1

/-- `Sort 1 : Sort 2` is within two universes. -/
example : (Der.sortDF (Γ := Ctx.nil) 1).Within 2 := Nat.lt_succ_self 1

/-- `ℕ : Sort 1` is within every number of universes, also none: it is a judgement of types. -/
example : (Der.natDF (Γ := Ctx.nil)).Within 0 := trivial

/-- `∀ P : Sort 0, P : Sort 0`. -/
def dFalse : Der Ctx.nil (.pi 1 0 (.sort 0) (.var fz)) (.pi 1 0 (.sort 0) (.var fz)) (.sort (TypeTheory.imax 1 0)) :=
  .piDF 1 0 (.sortDF 0) (.var fz 1 (.sortDF 0)) (.var fz 1 (.sortDF 0))

example : dFalse.Within 1 := ⟨Nat.lt_succ_self 0, Nat.lt_succ_self 0, Nat.lt_succ_self 0⟩

/-- It is not within a model without universes. -/
example : ¬ dFalse.Within 0 := fun h => Nat.not_lt_zero 0 h.1

/-- The identity of the natural numbers, `λ x : ℕ, x : ℕ → ℕ`: a function between types of the top level. -/
def dId : Der Ctx.nil (.lam 1 1 .nat .nat (.var fz)) (.lam 1 1 .nat .nat (.var fz)) (.pi 1 1 .nat .nat) :=
  .lamDF 1 1 .natDF .natDF .natDF (.var fz 1 .natDF) (.var fz 1 .natDF)

example : dId.Within 0 := ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- `(λ x : ℕ, x) 0 ≡ 0 : ℕ`, by `β`. -/
def dBeta : Der Ctx.nil (.app 1 1 .nat .nat (.lam 1 1 .nat .nat (.var fz)) .zero) .zero .nat :=
  .beta 1 1 .natDF .natDF (.var fz 1 .natDF) .zeroDF

example : dBeta.Within 0 := ⟨trivial, trivial, trivial, trivial⟩

/-- `∀ x : ℕ, x = x : Sort 0`, a `Π` from the top level into the propositions. -/
def dAllRefl : Der Ctx.nil (.pi 1 0 .nat (.eq 1 .nat (.var fz) (.var fz)))
    (.pi 1 0 .nat (.eq 1 .nat (.var fz) (.var fz))) (.sort (TypeTheory.imax 1 0)) :=
  .piDF 1 0 .natDF (.eqDF 1 .natDF (.var fz 1 .natDF) (.var fz 1 .natDF))
    (.eqDF 1 .natDF (.var fz 1 .natDF) (.var fz 1 .natDF))

example : dAllRefl.Within 0 :=
  ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩

/-- The unit type of level `1` and the sum `ℕ + ℕ`. -/
example : (Der.unitDF (Γ := Ctx.nil) 1 (Nat.le_refl 1)).Within 0 := trivial

example : (Der.sumDF (Γ := Ctx.nil) 1 (Nat.le_refl 1) .natDF .natDF).Within 0 := ⟨trivial, trivial⟩

/-- The unit type of level `0` is not a type of the theory: the class has the unit type from level `1`. -/
example (d : Der Ctx.nil (.unit 0) (.unit 0) (.sort 0)) : False := d.not_unit_zero

/-- An instantiation of a variable of the type `Sort 1` by `ℕ` is outside one universe, although no rule `sortDF 1`
occurs: a valuation holds elements, and `ℕ` is an element of no universe of a model with one universe. -/
def dInstTop : Der Ctx.nil (Tm.inst (.zero : Tm 1) .nat) (Tm.inst (.zero : Tm 1) .nat) (Tm.inst (.nat : Tm 1) .nat) :=
  .instDF (A := .sort 1) .natDF .zeroDF

example : ¬ dInstTop.Within 1 := fun h => Nat.lt_irrefl 1 (h.1 1 rfl)

example : dInstTop.Within 2 := ⟨fun l e => by cases e; exact Nat.lt_succ_self 1, trivial, trivial⟩

/-- The check is decidable, and a derivation within `N` universes is within more. -/
example : dAllRefl.Within 0 := by decide

example : ¬ dInstTop.Within 1 := by decide

example (N : Nat) : dFalse.Within (N + 1) := Der.Within.mono (Nat.succ_le_succ (Nat.zero_le N)) (d := dFalse)
  ⟨Nat.lt_succ_self 0, Nat.lt_succ_self 0, Nat.lt_succ_self 0⟩

/-! ## A quotient

The quotient of `ℕ` by the relation `λ x y, x = y` is within one universe, and not within a model without the
universe of propositions. -/

def dEqVars : Der ((Ctx.nil.snoc .nat).snoc .nat) (.eq 1 .nat (.var (Fin.succ fz)) (.var fz))
    (.eq 1 .nat (.var (Fin.succ fz)) (.var fz)) (.sort 0) :=
  .eqDF 1 .natDF (.var (Fin.succ fz) 1 .natDF) (.var fz 1 .natDF)

def dPred : Der (Ctx.nil.snoc .nat) (.pi 1 1 .nat (.sort 0)) (.pi 1 1 .nat (.sort 0)) (.sort (TypeTheory.imax 1 1)) :=
  .piDF 1 1 .natDF (.sortDF 0) (.sortDF 0)

/-- The relation `λ x y : ℕ, x = y`. -/
abbrev eqRel : Tm 0 :=
  .lam 1 (TypeTheory.imax 1 1) .nat (.pi 1 1 .nat (.sort 0))
    (.lam 1 1 .nat (.sort 0) (.eq 1 .nat (.var (Fin.succ fz)) (.var fz)))

def dEqRel : Der Ctx.nil eqRel eqRel (Tm.relTy 1 .nat) :=
  .lamDF 1 (TypeTheory.imax 1 1) .natDF dPred dPred
    (.lamDF 1 1 .natDF (.sortDF 0) (.sortDF 0) dEqVars dEqVars)
    (.lamDF 1 1 .natDF (.sortDF 0) (.sortDF 0) dEqVars dEqVars)

/-- `ℕ / (=) : Sort 1`. -/
def dQuot : Der Ctx.nil (.quot 1 .nat eqRel) (.quot 1 .nat eqRel) (.sort 1) := .quotDF 1 .natDF dEqRel

theorem dEqVars_within (N : Nat) : dEqVars.Within N := ⟨trivial, trivial, trivial⟩

theorem dPred_within : dPred.Within 1 := ⟨trivial, Nat.lt_succ_self 0, Nat.lt_succ_self 0⟩

theorem dEqRel_within : dEqRel.Within 1 :=
  ⟨trivial, dPred_within, dPred_within,
    ⟨trivial, Nat.lt_succ_self 0, Nat.lt_succ_self 0, dEqVars_within 1, dEqVars_within 1⟩,
    ⟨trivial, Nat.lt_succ_self 0, Nat.lt_succ_self 0, dEqVars_within 1, dEqVars_within 1⟩⟩

example : dQuot.Within 1 := ⟨Nat.lt_succ_self 0, trivial, dEqRel_within⟩

example : ¬ dQuot.Within 0 := fun h => Nat.lt_irrefl 0 h.1

/-- The class of `0` in the quotient. Its value in a full model with a universe is in
`SheafModel/FullQuotientTestsValues.lean` (`quotMk_value`). -/
def dQuotMk : Der Ctx.nil (.quotMk 1 .nat eqRel .zero) (.quotMk 1 .nat eqRel .zero) (.quot 1 .nat eqRel) :=
  .quotMkDF 1 .natDF dEqRel .zeroDF

example : dQuotMk.Within 1 := ⟨Nat.lt_succ_self 0, trivial, dEqRel_within, trivial⟩

/-! ## The premise on the level of a sum is necessary

The rules of `Der` for sums and the unit type have the premise `1 ≤ l`. Without it the rules derive a closed term of
`0 = 1` through a sum of level `0`: `LevelZero.falseProof` in `Constructive/TypeTheory/LevelZero.lean`, over a copy of the
rules with the premise `k ≤ l`. -/

/-- Without the premise (`k = 0`): a closed term of `0 = 1`. -/
example : LevelZero.DerFrom 0 Ctx.nil (.refl 1 .nat .zero) (.refl 1 .nat .zero) (.eq 1 .nat .zero (.succ .zero)) :=
  LevelZero.falseProof

/-- With the premise (`k = 1`) the same rules are rules of `Der`, and a derivation of `0 = 1` in them needs more
universes than any full model with a stage has. -/
example {K : BasePreorder.{v}} {n : Nat} (M : FullModelCore.{v, w} False K n) (p : K.P) {e : Tm 0}
    (d : LevelZero.DerFrom 1 Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) : n < d.toDer.universes :=
  lt_universes_of_false M p d.toDer

/-- The sum of level `0` of the derivation is not a type in `Der`. -/
example (d : Der Ctx.nil LevelZero.S0 LevelZero.S0 (.sort 0)) : False := d.not_sum_zero

/-- The same case analysis over a sum of level `1` is a derivation in `Der`: the case `inl 0` of `ℕ + ℕ` gives `0`. -/
def dCaseInl : Der Ctx.nil
    (.sumRec 1 1 .nat .nat .nat .zero (.succ .zero) (.inl 1 .nat .nat .zero)) .zero .nat :=
  .iotaInl 1 1 (Nat.le_refl 1) (C := .nat) (c₁ := .zero) (c₂ := .succ .zero) .natDF .natDF .natDF .zeroDF
    (.succDF .zeroDF) .zeroDF

/-- It needs no universe. -/
example : dCaseInl.universes = 0 := rfl

example : dCaseInl.Within 0 := by decide

/-- The number of universes of a derivation is exact: `Sort 1 : Sort 2` needs two and not one. -/
example : (Der.sortDF (Γ := Ctx.nil) 1).universes = 2 := rfl

example : dInstTop.universes = 2 := rfl

example : dQuotMk.universes = 1 := rfl

/-- The condition `l < n` of `sortDF` is necessary: `Sort n : Sort (n + 1)` has no interpretation in a model with `n`
universes and a stage. -/
example {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n} (p : K.P)
    (s : Interp M Ctx.nil (.sort n) (.sort n) (.sort (n + 1))) : False :=
  Nat.lt_irrefl _ (denotesTy_sort_lt (s.den_code₁ p (fun i => i.elim0) (fun i => i.elim0)))

/-! ## The values of interpretations -/

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (M : FullModelCore.{v, w} Goal K n)

/-- The interpretation of `ℕ : Sort 1` is a judgement of types, with the code of the natural numbers. -/
example (p : K.P) (ρ : Valuation M.C p 0) (h : Valid M Ctx.nil p ρ) :
    (interp M (Der.natDF (Γ := Ctx.nil)) trivial).code₁ p ρ h = M.nat.natC p := rfl

/-- The interpretation of `0 : ℕ` is the zero of the model. -/
example (p : K.P) (ρ : Valuation M.C p 0) (h : Valid M Ctx.nil p ρ) :
    (interp M (Der.zeroDF (Γ := Ctx.nil)) trivial).el₁ p ρ h (M.nat.natC p) (denotesTy_nat p ρ) =
      (M.C.S p).cast ((M.C.S p).codeEq_refl _) (M.nat.zero p) := rfl

/-- Soundness of `β` at the identity: the two sides denote related numbers, in every full model, with no universe. -/
example (M : FullModelCore.{v, w} Goal K 0) (p : K.P) :
    ∃ x₁ x₂ : (M.C.S p).El (M.nat.natC p),
      Denotes M (.app 1 1 .nat .nat (.lam 1 1 .nat .nat (.var fz)) .zero) p (emptyValuation p) 1 (M.nat.natC p) x₁ ∧
      Denotes M .zero p (emptyValuation p) 1 (M.nat.natC p) x₂ ∧ (M.C.S p).Eqv _ x₁ x₂ :=
  nat_sound M dBeta ⟨trivial, trivial, trivial, trivial⟩ p (emptyValuation p) (valid_nil p _)

/-! ## The corollaries -/

/-- `0 ≡ 1 : ℕ` is not derivable within one universe. -/
example (d : Der Ctx.nil (numeral 0) (numeral 1) .nat) (hd : d.Within 1) : False :=
  nomatch numerals_one d hd

/-- Nor within any number of universes, from any full model for `Goal := False` with a stage. -/
example (M : FullModelCore.{v, w} False K n) (p : K.P) (d : Der Ctx.nil (numeral 0) (numeral 1) .nat)
    (hd : d.Within n) : False :=
  numerals_sound M d hd p (emptyValuation p) (valid_nil p _) (fun h => nomatch h)

/-- `∀ P : Sort 0, P` has no closed term within one universe. -/
example (e : Tm 0) (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) (hd : d.Within 1) : False :=
  consistency_false_one d hd

end Tests

end Full

end SheafModel
