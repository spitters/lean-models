/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LiftedStages

/-!
# A presheaf as a code of the next level

A presheaf `X` of setoids is, below every stage, a presheaf of codes over the lifted stages (`SetoidPresheaf.codePresheaf`),
and these form a global element of the universe of presheaves one level up (`SetoidPresheaf.codeTm`). This is the first step in
the construction of a universe (M. Hofmann, T. Streicher, *Lifting Grothendieck universes*, 1997).
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf
open Sheaf.Setoid (SmallSetoid CodedSetoid)
open Sheaf

variable {K : BasePreorder.{u}}

/-- The elements of a setoid presheaf at a stage, as a setoid. -/
def SetoidPresheaf.stageSetoid (X : SetoidPresheaf.{u, u} K) (q : K.P) : SmallSetoid.{u} where
  carrier := X.V q
  eqv := X.R (K.refl q)
  eqv_refl := X.R_refl q
  eqv_symm := X.R_symm
  eqv_trans := X.R_trans

/-- The code of a stage: the embedded setoid of the elements. -/
def SetoidPresheaf.stageCode (X : SetoidPresheaf.{u, u} K) (q : K.P) : CodedSetoid.{u} :=
  ⟨X.V q, ⟨.embed (X.stageSetoid q), rfl⟩⟩

/-- **A setoid presheaf as a presheaf of codes of the next level** below a stage. -/
def SetoidPresheaf.codePresheaf (X : SetoidPresheaf.{u, u} K) (p : (BasePreorder.lift K).P) : CodePresheaf (BasePreorder.lift K) p where
  c q _ := X.stageCode q.down
  ρ _ _ _ h' x := X.res h' x
  ρ_rel _ _ _ h' _ _ r := r.elim fun _ r => ⟨rfl, SetoidPresheaf.R_func' X r (X.res_R h' _) (X.res_R h' _)⟩
  ρ_refl q _ x _ := ⟨rfl, X.R_func (X.res_R (K.refl q.down) x) (X.R_refl q.down x)⟩
  ρ_trans _ _ _ _ h' h'' x _ := ⟨rfl, SetoidPresheaf.res_res X h' h'' x⟩

/-- **A setoid presheaf as a global element of the presheaf universe one level up.** -/
def SetoidPresheaf.codeTm (X : SetoidPresheaf.{u, u} K) :
    Tm (unit (BasePreorder.lift K)) (Ty.U (unit (BasePreorder.lift K))) where
  V p _ := X.codePresheaf p
  R _ := ⟨fun _ _ => rfl, fun _ _ _ h'' _ _ r =>
    r.elim fun _ r => ⟨rfl, SetoidPresheaf.R_func' X r (X.res_R h'' _) (X.res_R h'' _)⟩⟩

end SheafModel
