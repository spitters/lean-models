/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Definable

/-!
# The two instances of `Truth`

* `Truth.classical em`: `J P := P`, from excluded middle; unique choice relative to it is `uc`, and a value is an
  element (`Val α := α`). The statement `succEquivDefClassical` is the analogue of `L.succEquivDef` in
  `Constructible.Definable`.
* `Truth.friedman A`: `J P := (P → A) → A`, without a hypothesis; a value is an element of the completion.

The instances are definitions, not global instances: each use names the one it takes.
-/

set_option linter.concreteInstances false

universe u

namespace Truth

/-- **The instance `J P := P`**, from excluded middle. -/
abbrev classical (em : ∀ p : Prop, p ∨ ¬ p) : Truth where
  J P := P
  ret h := h
  bind h f := f h
  em := em

/-- Unique choice for `J P := P`, from `uc`: a value is an element. -/
abbrev classicalUC (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) :
    @HasUC.{u} (classical em) :=
  letI := classical em
  { Val := fun α => α
    cut := fun α =>
      { toFun := fun a => ⟨fun x => a = x, fun _ => ⟨fun h => h⟩, ⟨a, rfl⟩, fun _ _ h h' => h.symm.trans h'⟩
        invFun := fun S => (uc {x // S.1 x} ⟨fun x y => Subtype.ext (S.2.2.2 x.1 y.1 x.2 y.2)⟩
          (by obtain ⟨x, hx⟩ := S.2.2.1; exact ⟨⟨x, hx⟩⟩)).1
        left_inv := fun a => (uc {x // a = x} _ _).2.symm
        right_inv := fun S => Subtype.ext (funext fun x => propext
          ⟨fun h => h ▸ (uc {x // S.1 x} _ _).2, fun h => S.2.2.2 _ _ (uc {x // S.1 x} _ _).2 h⟩) } }

/-- **The instance `J P := (P → A) → A`**, without a hypothesis. -/
abbrev friedman (A : Prop) : Truth where
  J P := (P → A) → A
  ret h k := k h
  bind h f k := h fun p => f p k
  em _ k := k (Or.inr fun p _ => k (Or.inl p))

/-- Unique choice for `J P := (P → A) → A`: a value is an element of the completion. -/
abbrev friedmanUC (A : Prop) : @HasUC.{u} (friedman A) :=
  letI := friedman A
  { Val := Completion
    cut := fun _ => Equiv.refl _ }

/-- `J False` is `A`: a statement `¬ P` of the classical text becomes `P → A`. -/
theorem friedman_J_false (A : Prop) : (friedman A).J False ↔ A := ⟨fun h => h False.elim, fun a _ => a⟩

end Truth

namespace Constructible.Modal

open Truth

variable {W : Type u}

/-- **`L_{w+1} ≃ Def L_w` at `J P := P`**, from `em` and `uc`: the analogue of
`Constructible.Hierarchy.L.succEquivDef` for `Constructible.Modal.L`. -/
def succEquivDefClassical (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) :
    letI := classical em
    ∀ (o : WO W) {w w' : W}, o.IsSucc w w' → (L.Stage o w' ≃ Def (L.Stage o w) (L.Stage.mem o w)) :=
  letI := classical em
  letI := classicalUC em uc
  fun o _ _ hs => L.succEquivDef o hs

/-- **`L_{w+1} ≃ Def L_w` at `J P := (P → A) → A`**, for the completion, without a hypothesis. -/
def succEquivDefFriedman (A : Prop) :
    letI := friedman A
    ∀ (o : WO W) {w w' : W}, o.IsSucc w w' → (Completion (L.Stage o w') ≃ Def (L.Stage o w) (L.Stage.mem o w)) :=
  letI := friedman A
  letI := friedmanUC.{u} A
  fun o _ _ hs => L.succEquivDef o hs

/-- The natural numbers are a well-order over `J P := (P → A) → A`, so the statements over `WO` are not vacuous. -/
def natWO (A : Prop) : letI := friedman A; WO Nat :=
  letI := friedman A
  { lt := fun a b => J (a < b)
    lt_closed := fun _ _ => inferInstance
    wf := ⟨fun x C hC hs => by
      have key : ∀ n x, x < n → C x := by
        intro n
        induction n with
        | zero => exact fun x h => absurd h (Nat.not_lt_zero x)
        | succ n ih =>
          intro x hx
          refine hs x fun y hy => ?_
          have := hC y
          jobtain h := hy
          exact ih y (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hx))
      exact key (x + 1) x (Nat.lt_succ_self x)⟩
    trans := fun h1 h2 => bind h1 fun h1 => map (Nat.lt_trans h1) h2
    tri := fun a b => ret ((Nat.lt_trichotomy a b).imp ret (Or.imp_right ret)) }

/-- In `natWO`, `n + 1` is the successor of `n`. -/
theorem natWO_succ (A : Prop) (n : Nat) : letI := friedman A; (natWO A).IsSucc n (n + 1) :=
  letI := friedman A
  ⟨ret (Nat.lt_succ_self n), fun _ h => map (fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp ret id) h⟩

end Constructible.Modal
