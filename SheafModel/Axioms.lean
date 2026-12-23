/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.TypeTheory.Axioms

/-!
# Double-negation elimination as an axiom of the type theory

* `notTm A`: the negation `A → False`, with `False` the proposition `∀ P : Prop, P` (`falseN`);
* `dneTy`: double-negation elimination, `∀ P : Prop, ¬¬P → P`. Like `propextTy` it is the type of a variable of the
  context: a proof from `propext` and double-negation elimination is a derivation in the context of these two types.
-/

set_option autoImplicit false

namespace TypeTheory

variable {N : Nat}

theorem lt_of_add2 {l : Nat} (h : l + 2 < N) : l < N :=
  Nat.lt_trans (Nat.lt_succ_self l) (Nat.lt_trans (Nat.lt_succ_self (l + 1)) h)

theorem succ_lt_of_add2 {l : Nat} (h : l + 2 < N) : l + 1 < N :=
  Nat.lt_trans (Nat.lt_succ_self (l + 1)) h

/-- The negation of a proposition. -/
def notTm {n : Nat} (A : Tm n) : Tm n := .pi 0 0 A falseN

/-- Double-negation elimination, `∀ P : Prop, ¬¬P → P`. -/
def dneTy : Tm 0 := .pi 1 0 (.sort 0) (.pi 0 0 (notTm (notTm (.var fz))) (.var (Fin.succ fz)))

end TypeTheory
