/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LocallyConstant

/-!
# Relatedness of two terms

Two terms of a level that are related at a stage lie over equal codes, so they are related as elements of these codes
(`Levels.related_of_R`).
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open Sheaf

variable {K : BasePreorder.{v}} (L : Levels.{v, w} K)

namespace Levels

/-- **Two elements related at a stage are heterogeneously related.** -/
theorem related_of_R {p : K.P} {ℓ : Nat} {A B : (L.kripkeCore.S p).U ℓ} {a : (L.kripkeCore.S p).El A}
    {b : (L.kripkeCore.S p).El B} (e : (L.Tm ℓ).R (K.refl p) a.1 b.1) : Related (L.kripkeCore.S p) a b :=
  ⟨(L.Ty ℓ).R_trans ((L.Ty ℓ).R_symm a.2) ((L.Ty ℓ).R_trans ((L.tp ℓ).rel e) b.2), e⟩


end Levels

end SheafModel
