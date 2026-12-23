/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Bound.Layers
import Constructive.Model.Instance
import Constructive.Interpretation.Interface

/-!
# `TowerCore` and `PowS` over the order in two layers

* `layCore : TowerCore (layO uc1) Dat`, every field, with no hypothesis besides `Truth` and unique choice at the
  levels `i` and `i + 1`. The data are those of the first layer, `top` is the first `Θ`, the stages `lev k` are the
  positions of `nxt^(k+1) b0` in the second layer.
* `powS_lay : PowS (layO uc1)`: every stage is below the position of a datum of the second layer, where `pow` holds.
* `layFrame`: the instance of `GFrame` from `ChS` alone.

The instance of unique choice at the level `i` is the one in scope; the one at the level `i + 1` is wrapped.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe i

variable [Truth] [uc : HasUC.{i}] (uc1 : LowUC.{i + 1})

/-- The order of the instance, at the two instances of unique choice. -/
abbrev layO : WO (@lay _ uc1.uc ⟨uc⟩).carrier := (@lay _ uc1.uc ⟨uc⟩).wo

/-- The stage of a datum of the second layer. -/
abbrev layTwo (b : Dat) : HasUC.Val (@lay _ uc1.uc ⟨uc⟩).carrier :=
  Val.of (@Dat.posOn _ uc1.uc ⟨uc⟩ (@theta _ uc1.uc ⟨uc⟩) b)

/-- The stages are increasing along the order. -/
theorem stage_mono {W : Type i} {o : WO W} {a b : W} (h : o.lt a b) {x : U o} (hx : U.stageLt o (Val.of a) x) :
    U.stageLt o (Val.of b) x := U.stageLt_mono o (o.val.le_of_lt ((o.val_lt a b).2 h)) hx

/-- The datum `nxt^k b0`. -/
def nxts : Nat → Dat
  | 0 => .b0
  | k + 1 => .nxt (nxts k)

theorem lay_unb (w : HasUC.Val (@lay _ uc1.uc ⟨uc⟩).carrier) : J (∃ w', (layO uc1).val.lt w w') := by
  jobtain ⟨c, rfl⟩ := Val.exists_of w
  jobtain ⟨d, hd⟩ := @thetaOn_hub _ uc1.uc ⟨uc⟩ (@theta _ uc1.uc ⟨uc⟩) c
  exact ret ⟨Val.of d, ((layO uc1).val_lt c d).2 hd⟩

/-- **`TowerCore` over the order in two layers.** -/
def layCore : TowerCore (layO uc1) Dat where
  pos b := Val.of (@layPos _ uc1.uc ⟨uc⟩ b)
  top := Val.of (@layTop _ uc1.uc ⟨uc⟩)
  top_iff x := by
    constructor
    · intro h
      jobtain ⟨n, hn, hlt⟩ := h
      jobtain ⟨b, hb⟩ := @layTop_cof _ uc1.uc ⟨uc⟩ _ (((layO uc1).val_lt _ _).1 hlt)
      exact ret ⟨b, ret ⟨n, hn, ((layO uc1).val_lt _ _).2 hb⟩⟩
    · intro h
      jobtain ⟨b, hb⟩ := h
      exact stage_mono (@layPos_lt_top _ uc1.uc ⟨uc⟩ b) hb
  nxt := .nxt
  pow b x hx := @powAt_layPos _ uc1.uc ⟨uc⟩ b x hx
  sup2 := .sup2
  sup2_l b c _ hx := stage_mono (@layPos_lt _ uc1.uc ⟨uc⟩ _ _ (@den_lt_sup2_l _ uc1.uc ⟨uc⟩ b c)) hx
  sup2_r b c _ hx := stage_mono (@layPos_lt _ uc1.uc ⟨uc⟩ _ _ (@den_lt_sup2_r _ uc1.uc ⟨uc⟩ b c)) hx
  supN := .supN
  supN_le g k _ hx := stage_mono (@layPos_lt _ uc1.uc ⟨uc⟩ _ _ (@den_lt_supN _ uc1.uc ⟨uc⟩ g k)) hx
  b0 := .b0
  lev k := layTwo uc1 (nxts (k + 1))
  lev_lt k := ((layO uc1).val_lt _ _).2 (@posOn_lt_nxt _ uc1.uc ⟨uc⟩ (@theta _ uc1.uc ⟨uc⟩) (nxts (k + 1)))
  top_lt := ((layO uc1).val_lt _ _).2 (@posOn_lt_nxt _ uc1.uc ⟨uc⟩ (@theta _ uc1.uc ⟨uc⟩) .b0)
  unb := lay_unb uc1

/-- **A power set at every stage of the order in two layers.** -/
theorem powS_lay : PowS (layO uc1) := by
  intro w
  jobtain ⟨c, rfl⟩ := Val.exists_of w
  jobtain ⟨b, hb⟩ := @thetaOn_cof _ uc1.uc ⟨uc⟩ (@theta _ uc1.uc ⟨uc⟩) c
  exact ret ⟨layTwo uc1 (.nxt b), fun x hx =>
    @powAt_posOn _ uc1.uc ⟨uc⟩ (@theta _ uc1.uc ⟨uc⟩) b x fun z hz => stage_mono hb (hx z hz)⟩

/-- **The instance of `GFrame`, from `ChS` alone.** -/
def layFrame (hC : (layCore uc1).ChS) : GFrame (U (layO uc1)) (LB (groundOf (layCore uc1).data)) :=
  (layCore uc1).frame (powS_lay uc1) hC

theorem layFrame_base (hC : (layCore uc1).ChS) : (layFrame uc1 hC).toBase = (layCore uc1).base := rfl

end Constructive
