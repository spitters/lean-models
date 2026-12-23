/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Model

/-!
# Morphisms into the extension by a proposition

Two morphisms into the extension of a context by a proposition are equal if their projections are (`hom_prop_ext`).
-/

namespace Cwf

open Cat

universe u v w

namespace Model

variable {C : Cat.{u, v}} {M : Model.{u, v, w} C}

/-- Morphisms into an extension by a proposition agree when their bases agree. -/
theorem hom_prop_ext {Γ Θ : C.Obj} {A : M.toCwF.Ty 0 Θ} {σ σ' : C.Hom Γ (M.toCwF.ext Θ A)}
    (e : C.comp σ (M.toCwF.p A) = C.comp σ' (M.toCwF.p A)) : σ = σ' := by
  apply M.toCwF.hom_ext _ _ e
  apply M.omega.prop_irrel
  rw [M.toCwF.tp_subTm_q, M.toCwF.tp_subTm_q, e]

end Model

end Cwf
