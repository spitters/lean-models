/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.CurriedArgument
import Accessibility.Universe
import Accessibility.Weakening

/-!
# The context of a type and a relation

The context `(α : U ℓ, r : α → α → Prop)` with the type `carrier` and the relation `relation` over it.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

variable (ℓ : Nat)

/-- The type of the relation, `α → α → Prop`, over `(α : U ℓ)`. -/
abbrev relationTy : M.toCwF.Ty (Level.imax ℓ (Level.imax ℓ 1)) (M.toCwF.ext M.toCwF.one (M.universeTy ℓ)) :=
  M.pi.Pi (M.decodedTy ℓ) (M.pi.Pi (M.toCwF.wkSelf (M.decodedTy ℓ))
    (M.univ.U 0 (M.toCwF.ext2 _ (M.decodedTy ℓ))))

/-- The context `(α, r)`. -/
abbrev relationCtx : C.Obj := M.toCwF.ext (M.toCwF.ext M.toCwF.one (M.universeTy ℓ)) (M.relationTy ℓ)

/-- The decoding of `α` over `(α, r)`. -/
abbrev carrier : M.toCwF.Ty ℓ (M.relationCtx ℓ) :=
  M.toCwF.subTy (M.toCwF.p (M.relationTy ℓ)) (M.decodedTy ℓ)

theorem subTy_wk_wkSelf {ℓ' : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (A : M.toCwF.Ty ℓ' Γ) :
    M.toCwF.subTy (M.toCwF.wk σ A) (M.toCwF.wkSelf A) = M.toCwF.wkSelf (M.toCwF.subTy σ A) := by
  unfold CwF.wkSelf
  rw [← M.toCwF.subTy_comp, M.toCwF.wk_p, M.toCwF.subTy_comp]

theorem tp_q_relationTy : M.toCwF.tp (M.toCwF.q (M.relationTy ℓ)) =
    M.pi.Pi (M.carrier ℓ) (M.pi.Pi (M.toCwF.wkSelf (M.carrier ℓ))
      (M.univ.U 0 (M.toCwF.ext2 _ (M.carrier ℓ)))) := by
  rw [M.toCwF.tp_q, M.pi.subTy_Pi, M.pi.subTy_Pi, M.univ.subTy_U, M.subTy_wk_wkSelf]

/-- The relation read off the generic `r`, over `(α, r)`. -/
abbrev relation : M.toCwF.Ty 0 (M.toCwF.ext2 (M.relationCtx ℓ) (M.carrier ℓ)) :=
  M.relationOf (M.carrier ℓ) (M.toCwF.q (M.relationTy ℓ)) (M.tp_q_relationTy ℓ)

end Model

end

end Cwf
