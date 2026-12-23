/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.DependentRecursor
import Accessibility.Truth

/-!
# The accessibility family

Let `R` be a relation on a type `α`. The accessibility family is the inductive family over `α` with one shape at every index
`x`, with the pairs of an element `y` and a proof of `R y x` as positions, and with the index `y` of the child at such a pair.
An element at `x` is a well-founded tree of predecessors of `x`.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C) (W : M.toCwF.InductiveF M.pi)

variable {ℓ : Nat} {Γ : C.Obj} (α : M.toCwF.Ty ℓ Γ) (R : M.toCwF.Ty 0 (M.toCwF.ext2 Γ α))

/-- The shapes: one at every index. -/
abbrev shapeTy : M.toCwF.Ty 0 (M.toCwF.ext Γ α) := M.trueTy _

/-- The index type over the shapes. -/
abbrev carrierOverShape : M.toCwF.Ty ℓ (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) :=
  M.toCwF.subTy (C.comp (M.toCwF.p (M.shapeTy α)) (M.toCwF.p α)) α

/-- The map `(γ, x, _, y) ↦ (γ, y, x)` into the context of the relation. -/
def swapVars : C.Hom (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) (M.carrierOverShape α))
    (M.toCwF.ext2 Γ α) :=
  M.toCwF.pair
    (M.toCwF.pair (C.comp (M.toCwF.p (M.carrierOverShape α)) (C.comp (M.toCwF.p (M.shapeTy α)) (M.toCwF.p α)))
      (M.toCwF.q (M.carrierOverShape α)) (by rw [M.toCwF.tp_q, ← M.toCwF.subTy_comp]))
    (M.toCwF.subTm (C.comp (M.toCwF.p (M.carrierOverShape α)) (M.toCwF.p (M.shapeTy α)))
      (M.toCwF.q α))
    (by
      rw [M.toCwF.tp_subTm, M.toCwF.tp_q, CwF.wkSelf, ← M.toCwF.subTy_comp, ← M.toCwF.subTy_comp]
      exact congrArg (fun σ => M.toCwF.subTy σ α) (by rw [M.toCwF.p_pair, C.assoc]))

/-- The positions at the index `x`: `Σ (y : α), r y x`. -/
abbrev predecessorTy : M.toCwF.Ty (max 1 (max ℓ 0)) (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α)) :=
  M.sig.Sig (M.carrierOverShape α) (M.toCwF.subTy (M.swapVars α) R)

/-- The index of the child at the position `⟨y, _⟩`: `y`. -/
def predecessorIndex : M.toCwF.Tm ℓ (M.toCwF.ext (M.toCwF.ext (M.toCwF.ext Γ α) (M.shapeTy α))
    (M.predecessorTy α R)) :=
  M.sig.fst _ _ (M.toCwF.q (M.predecessorTy α R)) ((M.toCwF.tp_q _).trans (M.sig.subTy_Sig _ _ _))

theorem tp_predecessorIndex : M.toCwF.tp (M.predecessorIndex α R) =
    M.toCwF.subTy (M.toCwF.positionProj α (M.shapeTy α) (M.predecessorTy α R)) α := by
  rw [predecessorIndex, M.sig.tp_fst, ← M.toCwF.subTy_comp]

/-- **The accessibility family**, as an indexed W-type. -/
abbrev accFamily : M.toCwF.Ty (max 1 (max 0 (max 1 (max ℓ 0)))) (M.toCwF.ext Γ α) :=
  W.W α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)

variable {k : Nat} (Pm : M.toCwF.Ty k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accFamily W α R)))
  (c : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.argCtx M.pi α (M.shapeTy α) (M.predecessorTy α R)
    (M.predecessorIndex α R) (M.tp_predecessorIndex α R) (M.accFamily W α R))
    (M.toCwF.inductionHyps M.pi W α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R) Pm)))
  (hc : M.toCwF.tp c = M.toCwF.subTy (C.comp (M.toCwF.p _)
    (W.supHom α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R))) Pm)

/-- **The recursor of `Acc`** (large elimination, on the proof-relevant family). -/
def accFamilyRec : M.toCwF.Tm k (M.toCwF.ext (M.toCwF.ext Γ α) (M.accFamily W α R)) :=
  M.toCwF.dependentRec M.pi M.sig W α (M.shapeTy α) (M.predecessorTy α R) (M.predecessorIndex α R) (M.tp_predecessorIndex α R)
    Pm c hc

theorem tp_accFamilyRec : M.toCwF.tp (M.accFamilyRec W α R Pm c hc) = Pm :=
  M.toCwF.tp_dependentRec _ _ _ _ _ _ _ _ _ _ _ M.id

end Model

end

end Cwf
