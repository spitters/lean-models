/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.TypeTheory.Syntax

/-!
# The axioms `propext` and `choice` as a context, and the arithmetical statements

An axiom is a variable of the context, so a proof from `propext` and `choice` is a derivation in the
context `ctxPropextChoice`.

* `nonemptyTm u A`: `Nonempty A` in its impredicative form, `∀ P : Prop, (A → P) → P`;
* `choiceTy u`: `Π (A : Sort u), Nonempty A → A`, the type of Lean's `Classical.choice`;
* `ctxChoice`, `ctxPropextChoice`: the contexts of `choice` at `Type`, and of `propext` and `choice`
  at `Type`;
* `falseN`: `False`, as `∀ P : Prop, P`;
* `exEqTy a b`: `∃ y : ℕ, a y = b y`, as `∀ P : Prop, (∀ y : ℕ, a y = b y → P) → P`.
-/

set_option autoImplicit false

namespace TypeTheory

/-- `Nonempty A`, impredicatively: `∀ P : Prop, (A → P) → P`, for `A : Sort u`. -/
def nonemptyTm {m : Nat} (u : Nat) (A : Tm m) : Tm m :=
  .pi 1 0 (.sort 0) (.pi 0 0 (.pi u 0 A.wk (.var (Fin.succ fz))) (.var (Fin.succ fz)))

/-- The type of `Classical.choice` at `Sort u`: `Π (A : Sort u), Nonempty A → A`. -/
def choiceTy (u : Nat) : Tm 0 :=
  .pi (u + 1) u (.sort u) (.pi 0 u (nonemptyTm u (.var fz)) (.var (Fin.succ fz)))

/-- `A : Type ⊢ Nonempty A : Prop`. -/
def nonemptyDer : Der (Ctx.nil.snoc (.sort 1)) (nonemptyTm 1 (.var fz)) (nonemptyTm 1 (.var fz))
    (.sort (imax 1 (imax 0 0))) :=
  .piDF 1 0 (.sortDF 0)
    (.piDF 0 0 (.piDF 1 0 (.var (Fin.succ fz) 2 (.sortDF 1)) (.var (Fin.succ fz) 1 (.sortDF 0))
        (.var (Fin.succ fz) 1 (.sortDF 0)))
      (.var (Fin.succ fz) 1 (.sortDF 0)) (.var (Fin.succ fz) 1 (.sortDF 0)))
    (.piDF 0 0 (.piDF 1 0 (.var (Fin.succ fz) 2 (.sortDF 1)) (.var (Fin.succ fz) 1 (.sortDF 0))
        (.var (Fin.succ fz) 1 (.sortDF 0)))
      (.var (Fin.succ fz) 1 (.sortDF 0)) (.var (Fin.succ fz) 1 (.sortDF 0)))

/-- `⊢ Π (A : Type), Nonempty A → A : Type 1`. -/
def choiceTyDer : Der .nil (choiceTy 1) (choiceTy 1) (.sort (imax 2 (imax 0 1))) :=
  .piDF 2 1 (.sortDF 1)
    (.piDF 0 1 nonemptyDer (.var (Fin.succ fz) 2 (.sortDF 1)) (.var (Fin.succ fz) 2 (.sortDF 1)))
    (.piDF 0 1 nonemptyDer (.var (Fin.succ fz) 2 (.sortDF 1)) (.var (Fin.succ fz) 2 (.sortDF 1)))

/-- The context of `choice` at `Type`. -/
abbrev ctxChoice : Ctx 1 := Ctx.nil.snoc (choiceTy 1)

/-- The context of `propext` and `choice` at `Type`. -/
abbrev ctxPropextChoice : Ctx 2 := (Ctx.nil.snoc propextTy).snoc (choiceTy 1).wk

/-- `False`, as `∀ P : Prop, P`, in any context. -/
def falseN {n : Nat} : Tm n := .pi 1 0 (.sort 0) (.var fz)

/-- `∃ y : ℕ, a y = b y`, impredicatively: `∀ P : Prop, (∀ y : ℕ, a y = b y → P) → P`. -/
def exEqTy {m : Nat} (a b : Tm (m + 1)) : Tm m :=
  .pi 1 0 (.sort 0) (.pi 0 0 (.pi 1 0 .nat (.pi 0 0
    (.eq 1 .nat (a.ren (Tm.liftR Fin.succ)) (b.ren (Tm.liftR Fin.succ)))
    (.var (Fin.succ (Fin.succ fz))))) (.var (Fin.succ fz)))

end TypeTheory
