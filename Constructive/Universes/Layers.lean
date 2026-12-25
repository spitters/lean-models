/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Bound.Core

/-!
# A layer of data inside a longer order

`Constructive.Bound.Layers` has an order with two layers over the empty order. Here the first layer is over any
well-order `A`, inside the order `thetaOn A'` for any `A'` with `thetaOn A ≤ A'` (`LeOn`).

* `posOver`, `topOver`, `topOver_cof`, `powAt_posOver`: the data over `A` and their supremum in the order `thetaOn A'`.
* `coreOn`: **`TowerCore` over `thetaOn A'` with the data over `A` and the top `thetaOn A`**.
* `powS_on`: a power set at every stage of `thetaOn A'`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe i

section Orders

variable [Truth] [HasUC.{i + 1}] (uc0 : LowUC.{i})

theorem denOn_lt_sup2_l (A : WellOrderType.{i}) (b c : Dat) :
    Omega.lt (Omega.mk (Dat.denOn uc0 A b)) (Omega.mk (Dat.denOn uc0 A (.sup2 b c))) :=
  (Omega.lt_ssup _ _).2 (ret ⟨⟨true⟩, ret (Or.inr rfl)⟩)

theorem denOn_lt_sup2_r (A : WellOrderType.{i}) (b c : Dat) :
    Omega.lt (Omega.mk (Dat.denOn uc0 A c)) (Omega.mk (Dat.denOn uc0 A (.sup2 b c))) :=
  (Omega.lt_ssup _ _).2 (ret ⟨⟨false⟩, ret (Or.inr rfl)⟩)

theorem denOn_lt_supN (A : WellOrderType.{i}) (g : Nat → Dat) (k : Nat) :
    Omega.lt (Omega.mk (Dat.denOn uc0 A (g k))) (Omega.mk (Dat.denOn uc0 A (.supN g))) :=
  (Omega.lt_ssup _ _).2 (ret ⟨⟨k⟩, ret (Or.inr rfl)⟩)

/-- The least datum is below the supremum. -/
theorem lt_thetaOn (A : WellOrderType.{i}) : Omega.lt (Omega.mk A) (Omega.mk (thetaOn uc0 A)) := denOn_lt uc0 A .b0


/-! ## A layer inside a longer order -/

section Inside

/-- `thetaOn A ≤ A'`: the data over `A` and their supremum fit below the data over `A'`. -/
def LeOn (A A' : WellOrderType.{i}) : Prop := Omega.le (Omega.mk (thetaOn uc0 A)) (Omega.mk A')

variable (A A' : WellOrderType.{i}) (hle : LeOn uc0 A A')

include hle

/-- The top of the data over `A` is below the supremum of the data over `A'`. -/
theorem thetaOn_lt_thetaOn : Omega.lt (Omega.mk (thetaOn uc0 A)) (Omega.mk (thetaOn uc0 A')) :=
  Omega.lt_of_le_of_lt hle (lt_thetaOn uc0 A')

theorem denOn_lt_thetaOn (b : Dat) : Omega.lt (Omega.mk (Dat.denOn uc0 A b)) (Omega.mk (thetaOn uc0 A')) :=
  Omega.lt_trans (denOn_lt uc0 A b) (thetaOn_lt_thetaOn uc0 A A' hle)

/-- The position of a datum over `A` in the order `thetaOn A'`. -/
def posOver (b : Dat) : (thetaOn uc0 A').carrier :=
  posIn (thetaOn uc0 A') (Dat.denOn uc0 A b) (denOn_lt_thetaOn uc0 A A' hle b)

/-- The position of `thetaOn A` in the order `thetaOn A'`. -/
def topOver : (thetaOn uc0 A').carrier :=
  posIn (thetaOn uc0 A') (thetaOn uc0 A) (thetaOn_lt_thetaOn uc0 A A' hle)

theorem posOver_lt {b c : Dat} (h : Omega.lt (Omega.mk (Dat.denOn uc0 A b)) (Omega.mk (Dat.denOn uc0 A c))) :
    (thetaOn uc0 A').wo.lt (posOver uc0 A A' hle b) (posOver uc0 A A' hle c) := posIn_lt _ _ _ h

theorem posOver_lt_top (b : Dat) : (thetaOn uc0 A').wo.lt (posOver uc0 A A' hle b) (topOver uc0 A A' hle) :=
  posIn_lt _ _ _ (denOn_lt uc0 A b)

/-- **The data over `A` are cofinal below the top.** -/
theorem topOver_cof {c : (thetaOn uc0 A').carrier} (h : (thetaOn uc0 A').wo.lt c (topOver uc0 A A' hle)) :
    J (∃ b, (thetaOn uc0 A').wo.lt c (posOver uc0 A A' hle b)) := by
  have h1 := Omega.seg_mono _ h
  rw [topOver, ← posIn_spec] at h1
  jobtain ⟨⟨b⟩, hb⟩ := (Omega.lt_ssup _ _).1 h1
  refine ret ⟨.nxt b, lt_of_seg_lt _ ?_⟩
  have h2 := Omega.lt_of_le_of_lt hb (denOn_lt_nxt uc0 A b)
  rw [posIn_spec (thetaOn uc0 A') _ (denOn_lt_thetaOn uc0 A A' hle (.nxt b))] at h2
  exact h2

/-- **`pow` for the data over `A`, in the order `thetaOn A'`.** -/
theorem powAt_posOver (b : Dat) :
    @PowAt _ uc0.uc _ (thetaOn uc0 A').wo (posOver uc0 A A' hle b) (posOver uc0 A A' hle (.nxt b)) :=
  powAt_posIn _ uc0 (thetaOn_hub uc0 A') _ _ (denOn_lt_thetaOn uc0 A A' hle (.nxt b))

/-- The top is below the position of the second datum over `A'`. -/
theorem topOver_lt : (thetaOn uc0 A').wo.lt (topOver uc0 A A' hle) (Dat.posOn uc0 A' (.nxt .b0)) :=
  posIn_lt _ _ _ (Omega.lt_of_le_of_lt hle (denOn_lt_nxt uc0 A' .b0))

end Inside

end Orders

end Constructible.Modal

namespace Constructive

open Constructible Constructible.Modal
open Truth

variable [Truth] [uc : HasUC.{i}] (uc1 : LowUC.{i + 1})

section Core

variable (A A' : WellOrderType.{i})

/-- The order `thetaOn A'`, at the two instances of unique choice. -/
abbrev onO : WO (@thetaOn _ uc1.uc ⟨uc⟩ A').carrier := (@thetaOn _ uc1.uc ⟨uc⟩ A').wo

theorem on_unb (w : HasUC.Val (@thetaOn _ uc1.uc ⟨uc⟩ A').carrier) : J (∃ w', (onO uc1 A').val.lt w w') := by
  jobtain ⟨c, rfl⟩ := Val.exists_of w
  jobtain ⟨d, hd⟩ := @thetaOn_hub _ uc1.uc ⟨uc⟩ A' c
  exact ret ⟨Val.of d, ((onO uc1 A').val_lt c d).2 hd⟩

variable (hle : @LeOn _ uc1.uc ⟨uc⟩ A A')

/-- **`TowerCore` over `thetaOn A'`, with the data over `A` and the top `thetaOn A`**, for every `A'` that is at
least `thetaOn A`. The fields are proved as those of `layCore`. -/
def coreOn : TowerCore (onO uc1 A') Dat where
  pos b := Val.of (@posOver _ uc1.uc ⟨uc⟩ A A' hle b)
  top := Val.of (@topOver _ uc1.uc ⟨uc⟩ A A' hle)
  top_iff x := by
    constructor
    · intro h
      jobtain ⟨n, hn, hlt⟩ := h
      jobtain ⟨b, hb⟩ := @topOver_cof _ uc1.uc ⟨uc⟩ A A' hle _ (((onO uc1 A').val_lt _ _).1 hlt)
      exact ret ⟨b, ret ⟨n, hn, ((onO uc1 A').val_lt _ _).2 hb⟩⟩
    · intro h
      jobtain ⟨b, hb⟩ := h
      exact stage_mono (@posOver_lt_top _ uc1.uc ⟨uc⟩ A A' hle b) hb
  nxt := .nxt
  pow b x hx := @powAt_posOver _ uc1.uc ⟨uc⟩ A A' hle b x hx
  sup2 := .sup2
  sup2_l b c _ hx := stage_mono (@posOver_lt _ uc1.uc ⟨uc⟩ A A' hle _ _ (@denOn_lt_sup2_l _ uc1.uc ⟨uc⟩ A b c)) hx
  sup2_r b c _ hx := stage_mono (@posOver_lt _ uc1.uc ⟨uc⟩ A A' hle _ _ (@denOn_lt_sup2_r _ uc1.uc ⟨uc⟩ A b c)) hx
  supN := .supN
  supN_le g k _ hx := stage_mono (@posOver_lt _ uc1.uc ⟨uc⟩ A A' hle _ _ (@denOn_lt_supN _ uc1.uc ⟨uc⟩ A g k)) hx
  b0 := .b0
  lev k := Val.of (@Dat.posOn _ uc1.uc ⟨uc⟩ A' (nxts (k + 1)))
  lev_lt k := ((onO uc1 A').val_lt _ _).2 (@posOn_lt_nxt _ uc1.uc ⟨uc⟩ A' (nxts (k + 1)))
  top_lt := ((onO uc1 A').val_lt _ _).2 (@topOver_lt _ uc1.uc ⟨uc⟩ A A' hle)
  unb := on_unb uc1 A'

/-- **A power set at every stage of `thetaOn A'`**, for every `A'`. -/
theorem powS_on : PowS (onO uc1 A') := by
  intro w
  jobtain ⟨c, rfl⟩ := Val.exists_of w
  jobtain ⟨b, hb⟩ := @thetaOn_cof _ uc1.uc ⟨uc⟩ A' c
  exact ret ⟨Val.of (@Dat.posOn _ uc1.uc ⟨uc⟩ A' (.nxt b)), fun x hx =>
    @powAt_posOn _ uc1.uc ⟨uc⟩ A' b x fun z hz => stage_mono hb (hx z hz)⟩

end Core

end Constructive
