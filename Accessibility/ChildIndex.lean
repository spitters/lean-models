/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Accessibility.DependentRecursor
import Cwf.InductiveFamily
import Accessibility.Projections
import Cwf.Model
import Cwf.Formers
import Cwf.Formers2
import Cwf.Quot
import Accessibility.Relation
import Cwf.Basic
import Cwf.Bool
import Accessibility.Universe
import Accessibility.Weakening

/-!
# The index of a child along a substitution

The typing of the index of the child at a position, after a substitution in the context.
-/

namespace Cwf

noncomputable section

open Cat

universe u v w

namespace CwF

variable {C : Cat.{u, v}} (M : CwF.{u, v, w} C)

/-- The typing of the source map along a substitution. -/
theorem tp_subTm_src {ℓI ℓA ℓB : Nat} {Δ Γ : C.Obj} (σ : C.Hom Δ Γ) (I : M.Ty ℓI Γ)
    (A : M.Ty ℓA (M.ext Γ I)) (B : M.Ty ℓB (M.ext (M.ext Γ I) A))
    (src : M.Tm ℓI (M.ext (M.ext (M.ext Γ I) A) B)) (h : M.tp src = M.subTy (M.positionProj I A B) I) :
    M.tp (M.subTm (M.wk (M.wk (M.wk σ I) A) B) src) =
      M.subTy (M.positionProj (M.subTy σ I) (M.subTy (M.wk σ I) A) (M.subTy (M.wk (M.wk σ I) A) B))
        (M.subTy σ I) := by
  rw [M.tp_subTm, h, ← M.subTy_comp, ← M.subTy_comp]
  congr 1
  simp only [positionProj, C.assoc, wk_p_assoc, M.wk_p]

end CwF

end

end Cwf
