/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.TypeTheory.Syntax

/-!
# The variables that a bounded derivation cannot use

The rules `instDF` and `substDF` take a derivation in a context whose types are not checked. A variable of such
a context may have the type `Sort 2` (instantiated by `Type`, a term whose shape is not `small`) or a higher
sort. The rule `var` of a bounded derivation cannot name such a variable: its type would be a type of a level
`≥ 3`. This file defines these variables.

* `Tm.big`: the term is `Sort l` with `2 ≤ l`.
* `Tm.hasBad b e`: one of the variables marked by `b` occurs in `e` at a place that the value of `e` reads
  (the value does not read the annotations of `app`, the codomain of `lam`, the motive of `natRec`, the types
  of `letE` and `eq`, any part of the proofs `refl`, `quotSound`, `quotInd`, any part of `eqRec` except the
  branch, the annotations of pairs and projections, of `inl`, `inr`, the motive of `sumRec`, and the type,
  relation, codomain and proof written on `quotLift`).
* `Ctx.bad Γ i`: the type of the variable `i` is a sort from `Sort 2` on, or a bad variable occurs in it.
* `Ctx.fix Γ`: the context with the types of the bad variables replaced by `Nat`.

`Constructive.Interpretation.Occurrence` proves that no bad variable occurs in a judgement of a bounded derivation;
`Constructive.Interpretation.Irrelevance` proves that the value does not depend on the variables that do not occur.
-/

set_option autoImplicit false

namespace TypeTheory

/-- The term is `Sort l` with `2 ≤ l`. -/
def Tm.big : {n : Nat} → Tm n → Bool
  | _, .var _ => false
  | _, .sort l => decide (2 ≤ l)
  | _, .pi _ _ _ _ => false
  | _, .lam _ _ _ _ _ => false
  | _, .app _ _ _ _ _ _ => false
  | _, .nat => false
  | _, .zero => false
  | _, .succ _ => false
  | _, .natRec _ _ _ _ _ => false
  | _, .letE _ _ _ => false
  | _, .eq _ _ _ _ => false
  | _, .refl _ _ _ => false
  | _, .eqRec _ _ _ _ _ _ _ _ => false
  | _, .sig _ _ _ _ => false
  | _, .pair _ _ _ _ _ _ => false
  | _, .fst _ _ _ _ _ => false
  | _, .snd _ _ _ _ _ => false
  | _, .quot _ _ _ => false
  | _, .quotMk _ _ _ _ => false
  | _, .quotSound _ _ _ _ _ _ => false
  | _, .quotLift _ _ _ _ _ _ _ _ => false
  | _, .quotInd _ _ _ _ _ _ => false
  | _, .sum _ _ _ => false
  | _, .inl _ _ _ _ => false
  | _, .inr _ _ _ _ => false
  | _, .sumRec _ _ _ _ _ _ _ _ => false
  | _, .unit _ => false
  | _, .star _ => false

/-- The marking under a binder: the bound variable is not marked. -/
def liftB {n : Nat} (b : Fin n → Bool) : Fin (n + 1) → Bool := fcases (α := fun _ => Bool) false b

@[simp] theorem liftB_fz {n : Nat} (b : Fin n → Bool) : liftB b fz = false := rfl

@[simp] theorem liftB_succ {n : Nat} (b : Fin n → Bool) (i : Fin n) : liftB b i.succ = b i := rfl

/-- **A marked variable occurs in the term at a place that the value reads.** -/
def Tm.hasBad : {n : Nat} → (Fin n → Bool) → Tm n → Bool
  | _, b, .var i => b i
  | _, _, .sort _ => false
  | _, b, .pi _ _ A B => A.hasBad b || B.hasBad (liftB b)
  | _, b, .lam _ _ A _ e => A.hasBad b || e.hasBad (liftB b)
  | _, b, .app _ _ _ _ f a => f.hasBad b || a.hasBad b
  | _, _, .nat => false
  | _, _, .zero => false
  | _, b, .succ e => e.hasBad b
  | _, b, .natRec _ _ z s e => z.hasBad b || s.hasBad (liftB (liftB b)) || e.hasBad b
  | _, b, .letE _ v e => v.hasBad b || e.hasBad (liftB b)
  | _, b, .eq _ _ x y => x.hasBad b || y.hasBad b
  | _, _, .refl _ _ _ => false
  | _, b, .eqRec _ _ _ _ _ r _ _ => r.hasBad b
  | _, b, .sig _ _ A B => A.hasBad b || B.hasBad (liftB b)
  | _, b, .pair _ _ _ _ x y => x.hasBad b || y.hasBad b
  | _, b, .fst _ _ _ _ p => p.hasBad b
  | _, b, .snd _ _ _ _ p => p.hasBad b
  | _, b, .quot _ A r => A.hasBad b || r.hasBad b
  | _, b, .quotMk _ A r a => A.hasBad b || r.hasBad b || a.hasBad b
  | _, _, .quotSound _ _ _ _ _ _ => false
  | _, b, .quotLift _ _ _ _ _ f _ q => f.hasBad b || q.hasBad b
  | _, _, .quotInd _ _ _ _ _ _ => false
  | _, b, .sum _ A B => A.hasBad b || B.hasBad b
  | _, b, .inl _ _ _ a => a.hasBad b
  | _, b, .inr _ _ _ a => a.hasBad b
  | _, b, .sumRec _ _ A B _ c₁ c₂ e =>
      A.hasBad b || B.hasBad b || c₁.hasBad (liftB b) || c₂.hasBad (liftB b) || e.hasBad b
  | _, _, .unit _ => false
  | _, _, .star _ => false

/-- **The bad variables of a context**: the type is a sort from `Sort 2` on, or a bad variable occurs in it. -/
def Ctx.bad : {n : Nat} → Ctx n → Fin n → Bool
  | _, .nil => fun i => i.elim0
  | _, .snoc Γ A => fcases (α := fun _ => Bool) (A.big || A.hasBad Γ.bad) Γ.bad

theorem Ctx.bad_fz {n : Nat} (Γ : Ctx n) (A : Tm n) : (Γ.snoc A).bad fz = (A.big || A.hasBad Γ.bad) := rfl

theorem Ctx.bad_succ {n : Nat} (Γ : Ctx n) (A : Tm n) (i : Fin n) : (Γ.snoc A).bad i.succ = Γ.bad i := rfl

/-- **The context with the types of the bad variables replaced by `Nat`.** -/
def Ctx.fix : {n : Nat} → Ctx n → Ctx n
  | _, .nil => .nil
  | _, .snoc Γ A => .snoc Γ.fix (if (A.big || A.hasBad Γ.bad) = true then .nat else A)

theorem Ctx.fix_snoc_good {n : Nat} {Γ : Ctx n} {A : Tm n} (h : (A.big || A.hasBad Γ.bad) = false) :
    (Γ.snoc A).fix = Γ.fix.snoc A := by
  simp only [Ctx.fix, h]
  rfl

theorem Ctx.fix_snoc_bad {n : Nat} {Γ : Ctx n} {A : Tm n} (h : (A.big || A.hasBad Γ.bad) = true) :
    (Γ.snoc A).fix = Γ.fix.snoc .nat := by
  simp only [Ctx.fix, h]
  rfl

/-- In a context whose innermost variable is good, the marking of the bad variables is the lifted one. -/
theorem Ctx.bad_snoc_good {n : Nat} {Γ : Ctx n} {A : Tm n} (h : (A.big || A.hasBad Γ.bad) = false) :
    (Γ.snoc A).bad = liftB Γ.bad := by
  funext i
  exact fcases (α := fun i => (Γ.snoc A).bad i = liftB Γ.bad i) h (fun _ => rfl) i

end TypeTheory
