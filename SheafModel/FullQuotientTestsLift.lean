/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullSoundnessTests

/-!
# Tests of `Quot.lift` in a full model

Tests of the clauses for quotients of the values of terms (`Canon`). `Quot.lift` of the identity on `ℕ / (=)` and its
computation rule are within one universe, and both sides have the value of the numeral; the classes of `0` and `1`
are not related; `Quot.sound` between `0` and `1` has no value, for any proof argument.
-/

set_option autoImplicit false

namespace SheafModel
namespace Full
namespace QuotTestsLift

universe v w
open TypeTheory Sheaf SheafModel.Full.Tests

/-- `λ x y : ℕ, x = y` in any scope. -/
abbrev R (n : Nat) : Tm n :=
  .lam 1 (TypeTheory.imax 1 1) .nat (.pi 1 1 .nat (.sort 0))
    (.lam 1 1 .nat (.sort 0) (.eq 1 .nat (.var (Fin.succ fz)) (.var fz)))

abbrev idN (n : Nat) : Tm n := .lam 1 1 .nat .nat (.var fz)

def dEqVarsG {n : Nat} (Γ : Ctx n) : Der ((Γ.snoc .nat).snoc .nat) (.eq 1 .nat (.var (Fin.succ fz)) (.var fz))
    (.eq 1 .nat (.var (Fin.succ fz)) (.var fz)) (.sort 0) :=
  .eqDF 1 .natDF (.var (Fin.succ fz) 1 .natDF) (.var fz 1 .natDF)

def dPredG {n : Nat} (Γ : Ctx n) : Der (Γ.snoc .nat) (.pi 1 1 .nat (.sort 0)) (.pi 1 1 .nat (.sort 0))
    (.sort (TypeTheory.imax 1 1)) :=
  .piDF 1 1 .natDF (.sortDF 0) (.sortDF 0)

abbrev innerBody (n : Nat) : Tm (n + 1) := .lam 1 1 .nat (.sort 0) (.eq 1 .nat (.var (Fin.succ fz)) (.var fz))

def dInnerLam {n : Nat} (Γ : Ctx n) : Der (Γ.snoc .nat) (innerBody n) (innerBody n) (.pi 1 1 .nat (.sort 0)) :=
  .lamDF 1 1 .natDF (.sortDF 0) (.sortDF 0) (dEqVarsG Γ) (dEqVarsG Γ)

def dRG {n : Nat} (Γ : Ctx n) : Der Γ (R n) (R n) (Tm.relTy 1 .nat) :=
  .lamDF 1 (TypeTheory.imax 1 1) .natDF (dPredG Γ) (dPredG Γ) (dInnerLam Γ) (dInnerLam Γ)

abbrev Γ₂ : Ctx 2 := (Ctx.nil.snoc .nat).snoc .nat
abbrev va : Tm 2 := .var (Fin.succ fz)
abbrev vb : Tm 2 := .var fz

def dva : Der Γ₂ va va .nat := .var (Fin.succ fz) 1 .natDF
def dvb : Der Γ₂ vb vb .nat := .var fz 1 .natDF

def dInnerG : Der Γ₂ (.app 1 (TypeTheory.imax 1 1) .nat (.pi 1 1 .nat (.sort 0)) (R 2) va)
    (Tm.inst (innerBody 2) va) (.pi 1 1 .nat (.sort 0)) :=
  .beta 1 (TypeTheory.imax 1 1) .natDF (dPredG Γ₂) (dInnerLam Γ₂) dva

abbrev body2 : Tm 3 := .eq 1 .nat (.var (Fin.succ (Fin.succ fz))) (.var fz)

def dBody2 : Der (Γ₂.snoc .nat) body2 body2 (.sort 0) :=
  .eqDF 1 .natDF (.var (Fin.succ (Fin.succ fz)) 1 .natDF) (.var fz 1 .natDF)

/-- `R a b ≡ (a = b)` for the two variables. -/
def dConvG : Der Γ₂ (Tm.relApp 1 .nat (R 2) va vb) (.eq 1 .nat va vb) (.sort 0) :=
  .trans (.appDF 1 1 .natDF (.sortDF 0) dInnerG dvb) (.beta 1 1 .natDF (.sortDF 0) dBody2 dvb)

abbrev P : Tm 2 := Tm.relApp 1 .nat (R 2) va vb

def dP : Der Γ₂ P P (.sort 0) := .trans dConvG (.symm dConvG)

abbrev Γ₃ : Ctx 3 := Γ₂.snoc P
abbrev v2 : Tm 3 := .var (Fin.succ (Fin.succ fz))
abbrev v1 : Tm 3 := .var (Fin.succ fz)

def dv2 : Der Γ₃ v2 v2 .nat := .var (Fin.succ (Fin.succ fz)) 1 .natDF
def dv1 : Der Γ₃ v1 v1 .nat := .var (Fin.succ fz) 1 .natDF

def betaId {n : Nat} {Γ : Ctx n} {x : Tm n} (dx : Der Γ x x .nat) :
    Der Γ (.app 1 1 .nat .nat (idN n) x) x .nat :=
  .beta 1 1 .natDF .natDF (.var fz 1 .natDF) dx

abbrev E : Tm 3 := .eq 1 .nat (.app 1 1 .nat .nat (idN 3) v2) (.app 1 1 .nat .nat (idN 3) v1)

def dE : Der Γ₃ E (.eq 1 .nat v2 v1) (.sort 0) := .eqDF 1 .natDF (betaId dv2) (betaId dv1)

def dEty : Der Γ₃ E E (.sort 0) := .trans dE (.symm dE)

def dPwk : Der Γ₃ P.wk (.eq 1 .nat v2 v1) (.sort 0) := .wkDF 0 dP dConvG

def dp : Der Γ₃ (.var fz) (.var fz) E :=
  .defeqDF 0 (.trans dPwk (.symm dE)) (.var fz 0 (.trans dPwk (.symm dPwk)))

/-- `λ a b (p : R a b), p : ∀ a b, R a b → id a = id b`. -/
abbrev hT : Tm 0 :=
  .lam 1 0 .nat (.pi 1 0 .nat (.pi 0 0 P E)) (.lam 1 0 .nat (.pi 0 0 P E) (.lam 0 0 P E (.var fz)))

def d3 : Der Γ₂ (.lam 0 0 P E (.var fz)) (.lam 0 0 P E (.var fz)) (.pi 0 0 P E) := .lamDF 0 0 dP dEty dEty dp dp

def dPi3 : Der Γ₂ (.pi 0 0 P E) (.pi 0 0 P E) (.sort 0) := .piDF 0 0 dP dEty dEty

def d2 : Der (Ctx.nil.snoc .nat) (.lam 1 0 .nat (.pi 0 0 P E) (.lam 0 0 P E (.var fz)))
    (.lam 1 0 .nat (.pi 0 0 P E) (.lam 0 0 P E (.var fz))) (.pi 1 0 .nat (.pi 0 0 P E)) :=
  .lamDF 1 0 .natDF dPi3 dPi3 d3 d3

def dPi2 : Der (Ctx.nil.snoc .nat) (.pi 1 0 .nat (.pi 0 0 P E)) (.pi 1 0 .nat (.pi 0 0 P E)) (.sort 0) :=
  .piDF 1 0 .natDF dPi3 dPi3

def dh : Der Ctx.nil hT hT (Tm.respTy 1 1 .nat (R 0) .nat (idN 0)) := .lamDF 1 0 .natDF dPi2 dPi2 d2 d2

def dIdN : Der Ctx.nil (idN 0) (idN 0) (.pi 1 1 .nat (Tm.wk .nat)) :=
  .lamDF 1 1 .natDF .natDF .natDF (.var fz 1 .natDF) (.var fz 1 .natDF)

abbrev liftAt (a : Tm 0) : Tm 0 := .quotLift 1 1 .nat (R 0) .nat (idN 0) hT (.quotMk 1 .nat (R 0) a)

/-- `Quot.lift id h (Quot.mk a) ≡ a`. -/
def dLift {a : Tm 0} (da : Der Ctx.nil a a .nat) : Der Ctx.nil (liftAt a) a .nat :=
  .trans (.quotLiftIota 1 1 .natDF (dRG _) .natDF dIdN dh da) (betaId da)

def dLift0 : Der Ctx.nil (liftAt .zero) (numeral 0) .nat := dLift .zeroDF
def dLift1 : Der Ctx.nil (liftAt (.succ .zero)) (numeral 1) .nat := dLift (.succDF .zeroDF)

theorem dLift0_within : dLift0.Within 1 := by decide
theorem dLift1_within : dLift1.Within 1 := by decide

variable {Goal : Prop} {K : BasePreorder.{v}}

/-- In every model with one universe: `Quot.lift id h (Quot.mk k)` has a value, and it is the numeral `k`. So the
values at the classes of `0` and of `1` are related only if `Goal`. -/
theorem lift_values (M : FullModelCore.{v, w} Goal K 1) (p : K.P) :
    ∃ x₀ x₁ : (M.C.S p).El (M.nat.natC p),
      Denotes M (liftAt .zero) p (emptyValuation p) 1 (M.nat.natC p) x₀ ∧
      Denotes M (liftAt (.succ .zero)) p (emptyValuation p) 1 (M.nat.natC p) x₁ ∧
      ((M.C.S p).Eqv _ x₀ x₁ → Goal) := by
  obtain ⟨x₀, y₀, h₀, k₀, e₀⟩ := nat_sound M dLift0 dLift0_within p (emptyValuation p) (valid_nil p _)
  obtain ⟨x₁, y₁, h₁, k₁, e₁⟩ := nat_sound M dLift1 dLift1_within p (emptyValuation p) (valid_nil p _)
  refine ⟨x₀, x₁, h₀, h₁, fun e => ?_⟩
  have r₀ : Related (M.C.S p) (M.nat.num p 0) y₀ := valueRel_iff.mp (denotes_numeral _ 0 k₀)
  have r₁ : Related (M.C.S p) (M.nat.num p 1) y₁ := valueRel_iff.mp (denotes_numeral _ 1 k₁)
  exact M.nat.num_inj p 0 1
    (Related.eqv (Related.trans r₀ (Related.trans (Related.symm (Related.of_eqv e₀))
      (Related.trans (Related.of_eqv e) (Related.trans (Related.of_eqv e₁) (Related.symm r₁))))))
    (fun h => nomatch h)

/-- `Quot.lift id h q` for a variable `q` of the quotient. -/
abbrev liftVar : Tm 1 := .quotLift 1 1 .nat (R 1) .nat (idN 1) hT.wk (.var fz)

example (a : Tm 0) : Tm.inst liftVar (.quotMk 1 .nat (R 0) a) = liftAt a := rfl

/-- **The classes of `0` and `1` in `ℕ / (=)` are not related** (up to `Goal`), in every model with one universe. -/
theorem classes_apart (M : FullModelCore.{v, w} Goal K 1) (p : K.P) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {c₀ c₁ : (M.C.S p).El T}
    (h₀ : Denotes M (.quotMk 1 .nat (R 0) .zero) p (emptyValuation p) ℓ T c₀)
    (h₁ : Denotes M (.quotMk 1 .nat (R 0) (.succ .zero)) p (emptyValuation p) ℓ T c₁)
    (e : (M.C.S p).Eqv T c₀ c₁) : Goal := by
  obtain ⟨x₀, x₁, k₀, k₁, hne⟩ := lift_values M p
  have k₀' : Denotes M liftVar p (extendValuation (emptyValuation p) ⟨ℓ, T, c₀⟩) 1 (M.nat.natC p) x₀ :=
    (denotes_inst liftVar (.quotMk 1 .nat (R 0) .zero) (emptyValuation p) (v := ⟨ℓ, T, c₀⟩) h₀).mp k₀
  have k₁' : Denotes M liftVar p (extendValuation (emptyValuation p) ⟨ℓ, T, c₁⟩) 1 (M.nat.natC p) x₁ :=
    (denotes_inst liftVar (.quotMk 1 .nat (R 0) (.succ .zero)) (emptyValuation p) (v := ⟨ℓ, T, c₁⟩) h₁).mp k₁
  have r := denotes_functional
    (valuationRel_extendValuation (valuationRel_refl (emptyValuation p))
      (valueRel_iff.mpr (Related.of_eqv e) : ValueRel M.C ⟨ℓ, T, c₀⟩ ⟨ℓ, T, c₁⟩)) k₀' k₁'
  exact hne (Related.eqv (valueRel_iff.mp r))

/-- **`Quot.sound … 0 1 g` has no value**, whatever the raw term `g` is (up to `Goal`): the arm that takes any
element of the proposition is not satisfied for a trivial reason. -/
theorem quotSound_zero_one (M : FullModelCore.{v, w} Goal K 1) (p : K.P) (g : Tm 0) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T}
    (h : Denotes M (.quotSound 1 .nat (R 0) .zero (.succ .zero) g) p (emptyValuation p) ℓ T x) : Goal := by
  cases h with
  | inl h =>
    obtain ⟨c, ⟨h0, A₀, r₀, a₀, b₀, w, hA, hr, ha, hb, rfl⟩, rel⟩ := h
    exact classes_apart M p (denotes_quotMk h0 hA hr ha) (denotes_quotMk h0 hA hr hb) (M.eq.eq_elim w)
  | inr h =>
    obtain ⟨l₀, T₀, hl, ⟨c, ⟨h0, A₀, r₀, a₀, b₀, w, hA, hr, ha, hb, rfl⟩, rel⟩, _⟩ := h
    exact False.elim rel

/-- In the setoid model: no value at all. -/
example (g : Tm 0) {ℓ : Nat} {T : (setoidFull.{v}.C.S here).U ℓ} {x : (setoidFull.{v}.C.S here).El T}
    (h : Denotes setoidFull.{v}.toFullModelCore (.quotSound 1 .nat (R 0) .zero (.succ .zero) g) here
      (emptyValuation here) ℓ T x) : False :=
  quotSound_zero_one _ here g h

end QuotTestsLift
end Full
end SheafModel

/-- info: 'SheafModel.Full.QuotTestsLift.lift_values' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.QuotTestsLift.lift_values

/-- info: 'SheafModel.Full.QuotTestsLift.classes_apart' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.QuotTestsLift.classes_apart

/-- info: 'SheafModel.Full.QuotTestsLift.quotSound_zero_one' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.QuotTestsLift.quotSound_zero_one
