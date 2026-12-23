/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.Relation
import Cwf.Formers
import Cwf.Formers2
import Cwf.Quot

/-!
# The generic type

The context `(α : U ℓ)` and the type `α` over it.
-/

namespace Cwf

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

variable (ℓ : Nat)

/-- The universe of the first argument. -/
abbrev universeTy : M.toCwF.Ty (ℓ + 1) M.toCwF.one := M.univ.U ℓ M.toCwF.one

theorem tp_q_universeTy : M.toCwF.tp (M.toCwF.q (M.universeTy ℓ)) =
    M.univ.U ℓ (M.toCwF.ext M.toCwF.one (M.universeTy ℓ)) := by
  rw [M.toCwF.tp_q, M.univ.subTy_U]

/-- The decoding of the first argument. -/
abbrev decodedTy : M.toCwF.Ty ℓ (M.toCwF.ext M.toCwF.one (M.universeTy ℓ)) :=
  M.univ.el _ (M.tp_q_universeTy ℓ)

end Model

end Cwf
