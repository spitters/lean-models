/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Model
import Cwf.Formers
import Cwf.Formers2
import Cwf.Quot
import Cwf.InductiveFamily
import Accessibility.Relation
import Cwf.Basic
import Cwf.Bool
import Accessibility.Projections
import Accessibility.Universe

/-!
# The true proposition

Implication, negation and the proposition `trueTy`, defined as `False → False`, with their naturality.
-/

namespace Cwf

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

/-- The non-dependent function type `X → G`. -/
def arrowTy {ℓ k : Nat} {Γ : C.Obj} (X : M.toCwF.Ty ℓ Γ) (G : M.toCwF.Ty k Γ) :
    M.toCwF.Ty (Level.imax ℓ k) Γ :=
  M.pi.Pi X (M.toCwF.subTy (M.toCwF.p X) G)

theorem arrowTy_sub {ℓ k : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (X : M.toCwF.Ty ℓ Γ)
    (G : M.toCwF.Ty k Γ) :
    M.toCwF.subTy σ (M.arrowTy X G) = M.arrowTy (M.toCwF.subTy σ X) (M.toCwF.subTy σ G) := by
  rw [arrowTy, arrowTy, M.pi.subTy_Pi, ← M.toCwF.subTy_comp, M.toCwF.wk_p, M.toCwF.subTy_comp]

variable {M}

variable (M) in
/-- `Π` into a proposition, as a proposition. -/
def propPi {ℓ : Nat} {Γ : C.Obj} (A : M.toCwF.Ty ℓ Γ) (B : M.toCwF.Ty 0 (M.toCwF.ext Γ A)) :
    M.toCwF.Ty 0 Γ :=
  M.pi.Pi A B

variable (M) in
/-- Implication of propositions. -/
def implies {Γ : C.Obj} (X Y : M.toCwF.Ty 0 Γ) : M.toCwF.Ty 0 Γ :=
  M.propPi X (M.toCwF.subTy (M.toCwF.p X) Y)

theorem implies_sub {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (X Y : M.toCwF.Ty 0 Γ) :
    M.toCwF.subTy σ (M.implies X Y) = M.implies (M.toCwF.subTy σ X) (M.toCwF.subTy σ Y) :=
  M.arrowTy_sub σ X Y

variable (M) in
/-- **`¬ P`**: `P → False`. -/
def negTy {Γ : C.Obj} (P : M.toCwF.Ty 0 Γ) : M.toCwF.Ty 0 Γ := M.implies P (M.empty.Empty Γ)

theorem negTy_sub {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (P : M.toCwF.Ty 0 Γ) :
    M.toCwF.subTy σ (M.negTy P) = M.negTy (M.toCwF.subTy σ P) := by
  rw [negTy, negTy, M.implies_sub, M.empty.subTy_Empty]

variable (M) in
/-- `True`, as `False → False`. -/
def trueTy (Γ : C.Obj) : M.toCwF.Ty 0 Γ := M.negTy (M.empty.Empty Γ)

theorem trueTy_sub {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) : M.toCwF.subTy σ (M.trueTy Γ) = M.trueTy Δ := by
  rw [trueTy, trueTy, negTy_sub, M.empty.subTy_Empty]

end Model

end Cwf
