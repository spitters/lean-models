/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullFormersModel
import SheafModel.PresheafInvW
import SheafModel.TowerPi
import SheafModel.TowerSig
import SheafModel.TowerSumInv
import SheafModel.TowerNat
import SheafModel.TowerQuot
import SheafModel.TowerUniv
import SheafModel.TowerWInv

/-!
# The step from `n` universes to `n + 1`, as one construction

* `Tower K₁ n`: the formers of a full model with `n ≥ 1` universes over a preorder `K₁`, in the universe of `K₁`, with the
  inversions of its inductive formers, and with the sieves as propositions.
* `Tower.model`: its full model, `FullModel False K₁ n`.
* `presheafTower K₀ : Tower (BasePreorder.lift K₀) 1`: the presheaf model over `K₀`.
* **`Tower.step : Tower K₁ n → Tower (BasePreorder.lift K₁) (n + 1)`**: one more universe, over the lifted preorder, one
  universe of Lean higher. The codes of the levels `1` to `n` are those of the given tower, the universe of level `n` is
  new, and the levels above it are those of the presheaf model over the lifted preorder.

A definition `(n : Nat) → FullModel False K n` in one universe of Lean is not built here: each application of `step`
raises the universe of Lean, so the iteration is not a recursion on `n`. For a preorder with a stage such a definition
is not expected without axioms (the models would give, in one universe of Lean, universes of every height); this is not
a theorem of the development. For a preorder without a stage every clause of the class is vacuous. For each numeral
the iteration is a closed term (`SheafModel/TowerInstances.lean`).
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf

/-- **A full model with `n` universes that the step extends**: formers, inversions, and the sieves as propositions. -/
structure Tower (K₁ : BasePreorder.{u + 1}) (n : Nat) : Type (u + 2) where
  /-- The formers. -/
  F : FullFormers.{u + 1, u + 1} False K₁ n
  /-- The inversions of the inductive formers. -/
  I : FullInv F
  /-- The propositions are the sieves. -/
  P : PropSieve F.C
  /-- There is a universe. -/
  pos : 1 ≤ n

namespace Tower

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

/-- **The full model of a tower.** -/
noncomputable def model (t : Tower K₁ n) : FullModel.{u + 1, u + 1} False K₁ n :=
  t.F.toModel t.I

/-- The formers of the step. -/
noncomputable def stepFormers (t : Tower K₁ n) : FullFormers.{u + 2, u + 2} False (BasePreorder.lift K₁) (n + 1) where
  C := core t.F.C n
  univ := towerUniv t.F t.P
  prop_ext := fun f g => tower_prop_ext t.F.C n f g
  pi := towerPi t.F t.P
  sig := towerSig t.F t.P
  sum := towerSum t.F t.P
  unit := towerUnit t.F t.P
  eq := towerEq t.F.C n
  nat := towerNat t.F t.P t.pos
  quot := towerQuot t.F t.P
  w := towerW t.F t.P
  acc := towerAcc t.F.C n

/-- The inversions of the formers of the step. -/
noncomputable def stepInv (t : Tower K₁ n) : FullInv t.stepFormers where
  nat := towerNatInv t.F t.P t.pos t.I.nat
  sum := towerSumInv t.F t.P t.I.sum
  quot := towerQuotInv t.F t.P t.I.quot
  w := towerWInv t.F t.P t.I.w
  acc := fun {_ _ _} R {_} h x e => towerAccInv t.F.C n R h x e

/-- **The step from `n` universes to `n + 1`.** -/
noncomputable def step (t : Tower K₁ n) : Tower.{u + 1} (BasePreorder.lift K₁) (n + 1) where
  F := t.stepFormers
  I := t.stepInv
  P := towerPropSieve t.F.C n
  pos := Nat.succ_le_succ (Nat.zero_le n)

/-- The core of the step is the core of named codes of the presheaf model over the lifted preorder. -/
theorem step_core (t : Tower K₁ n) : t.step.model.C = core t.F.C n :=
  rfl

end Tower

/-- **The presheaf model over a preorder is a tower with one universe.** -/
noncomputable def presheafTower (K₀ : BasePreorder.{u}) : Tower (BasePreorder.lift K₀) 1 where
  F := (presheafFull K₀).toFormers
  I := presheafInv K₀
  P := presheafPropSieve K₀
  pos := Nat.le_refl 1

end SheafModel
