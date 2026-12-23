/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Bound.PowerSet

/-!
# The order of the instance, in two layers

`TowerCore` asks for a stage `top` above all data, and `PowS` for a power set at every stage, also above `top`.
In `Θ` (`theta`, `Constructive.Bound.Next`) the positions of the data are cofinal, so it has no `top`. The order is
a second `Θ`, over data whose least datum denotes the first one:

* `posIn Θ W h`: the element of `Θ` whose initial segment is `W`, for `W < Θ`; `posIn_lt`: it is increasing.
* `powAt_posIn`: **`pow` in any order `Θ` without a last element**: a set whose members lie in the stage of `W`
  lies in the stage of `nxtW W`, for `W` and `nxtW W` below `Θ`. `powData` is the case `W := den b`, `Θ := theta`.
* `Dat.denOn A`: the well-order of a datum when `b0` denotes `A`; `thetaOn A`: the strict supremum; `thetaOn_cof`: the
  positions `Dat.posOn A b` are cofinal in it.
* `lay := thetaOn theta`, with `layPos b` the position of the datum `b` of the first layer and `layTop` the
  position of `theta`; `layTop_cof`: the first layer is cofinal below `layTop`.

Universes: `lay` is a well-order in `Type i`; unique choice is used at the levels `i` (the sets) and `i + 1`
(the type `Ω_i`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructible.Modal

open Truth

universe i

variable [Truth] [HasUC.{i + 1}]

/-! ## The position of a well-order in a longer one -/

section PosIn

variable (Θ : WellOrderType.{i})

/-- The element of `Θ` whose initial segment is `W`. -/
def posIn (W : WellOrderType.{i}) (h : Omega.lt (Omega.mk W) (Omega.mk Θ)) : Θ.carrier :=
  Complete.the (fun a => Omega.mk W = Omega.mk (Θ.seg a)) (fun _ => inferInstance)
    ((Omega.lt_mk_iff _ _).1 h) fun _ _ hx hy => Omega.seg_inj _ (hx.symm.trans hy)

theorem posIn_spec (W : WellOrderType.{i}) (h : Omega.lt (Omega.mk W) (Omega.mk Θ)) :
    Omega.mk W = Omega.mk (Θ.seg (posIn Θ W h)) :=
  Complete.the_spec (fun a => Omega.mk W = Omega.mk (Θ.seg a)) (fun _ => inferInstance)
    ((Omega.lt_mk_iff _ _).1 h) fun _ _ hx hy => Omega.seg_inj _ (hx.symm.trans hy)

/-- The order of `Θ` is the order of its initial segments. -/
theorem lt_of_seg_lt {a b : Θ.carrier} (h : Omega.lt (Omega.mk (Θ.seg a)) (Omega.mk (Θ.seg b))) :
    Θ.wo.lt a b := by
  jcases Θ.wo.tri a b with h1 | h1 | h1
  · exact h1
  · rw [h1] at h
    exact absurd' (Omega.irrefl _ h)
  · exact absurd' (Omega.irrefl _ (Omega.lt_trans h (Omega.seg_mono _ h1)))

/-- **Positions are increasing.** -/
theorem posIn_lt {W W' : WellOrderType.{i}} (h : Omega.lt (Omega.mk W) (Omega.mk Θ))
    (h' : Omega.lt (Omega.mk W') (Omega.mk Θ)) (hl : Omega.lt (Omega.mk W) (Omega.mk W')) :
    Θ.wo.lt (posIn Θ W h) (posIn Θ W' h') := by
  rw [posIn_spec Θ W h, posIn_spec Θ W' h'] at hl
  exact lt_of_seg_lt Θ hl

/-- `W` is isomorphic to the segment below its position. -/
theorem posIn_iso (W : WellOrderType.{i}) (h : Omega.lt (Omega.mk W) (Omega.mk Θ)) :
    J (Nonempty (WellOrderType.Iso W (Θ.seg (posIn Θ W h)))) := by
  jobtain ⟨c, ⟨f⟩⟩ := (Omega.lt_mk _ _).1 h
  have e : c = posIn Θ W h := Omega.seg_inj _ ((Omega.sound f).symm.trans (posIn_spec Θ W h))
  exact ret ⟨e ▸ f⟩

/-- **`pow` in any order `Θ` without a last element**: from the stage of `W` to the stage of `nxtW W`, when both `W`
and `nxtW W` are below `Θ`. -/
theorem powAt_posIn (uc0 : LowUC.{i}) (hub : ∀ c, J (∃ d, Θ.wo.lt c d)) (W : WellOrderType.{i})
    (h : Omega.lt (Omega.mk W) (Omega.mk Θ)) (h' : Omega.lt (Omega.mk (nxtW uc0 W)) (Omega.mk Θ)) :
    @PowAt _ uc0.uc _ Θ.wo (posIn Θ W h) (posIn Θ (nxtW uc0 W) h') := by
  have key : ∀ f : WellOrderType.Iso W (Θ.seg (posIn Θ W h)),
      @PowAt _ uc0.uc _ Θ.wo (posIn Θ W h) (posIn Θ (nxtW uc0 W) h') := fun f =>
    @powAt_of_no_surj _ uc0.uc W Θ _ _ f hub fun R hR hfun hsur => by
      have hl := @lt_nxtW_of_surj _ _ uc0 W _ R hR hfun hsur
      rw [← posIn_spec] at hl
      exact Omega.irrefl _ hl
  exact @powAt_of_J _ uc0.uc _ _ _ _ (map (fun ⟨f⟩ => key f) (posIn_iso Θ W h))

end PosIn

/-! ## Data over a given least datum -/

section On

variable (uc0 : LowUC.{i}) (A : WellOrderType.{i})

/-- **The well-order of a datum, with `A` for `b0`.** -/
def Dat.denOn : Dat → WellOrderType.{i}
  | .b0 => A
  | .nxt b => nxtW uc0 (Dat.denOn b)
  | .sup2 b c => Omega.ssup fun x : ULift.{i} Bool => bif x.down then Dat.denOn b else Dat.denOn c
  | .supN g => Omega.ssup fun n : ULift.{i} Nat => Dat.denOn (g n.down)

/-- The strict supremum of the data over `A`. -/
def thetaOn : WellOrderType.{i} := Omega.ssup fun b : ULift.{i} Dat => Dat.denOn uc0 A b.down

theorem denOn_lt_nxt (b : Dat) :
    Omega.lt (Omega.mk (Dat.denOn uc0 A b)) (Omega.mk (Dat.denOn uc0 A (.nxt b))) := lt_nxtW uc0 _

theorem denOn_lt (b : Dat) : Omega.lt (Omega.mk (Dat.denOn uc0 A b)) (Omega.mk (thetaOn uc0 A)) :=
  (Omega.lt_ssup _ _).2 (ret ⟨⟨b⟩, ret (Or.inr rfl)⟩)

/-- The position of a datum over `A`. -/
def Dat.posOn (b : Dat) : (thetaOn uc0 A).carrier := posIn (thetaOn uc0 A) (Dat.denOn uc0 A b) (denOn_lt uc0 A b)

/-- **The positions of the data are cofinal.** -/
theorem thetaOn_cof (c : (thetaOn uc0 A).carrier) : J (∃ b, (thetaOn uc0 A).wo.lt c (Dat.posOn uc0 A b)) := by
  jobtain ⟨⟨b⟩, hb⟩ := (Omega.lt_ssup _ _).1 (Omega.seg_lt (thetaOn uc0 A) c)
  refine ret ⟨.nxt b, lt_of_seg_lt _ ?_⟩
  have h := Omega.lt_of_le_of_lt hb (denOn_lt_nxt uc0 A b)
  rw [posIn_spec (thetaOn uc0 A) _ (denOn_lt uc0 A (.nxt b))] at h
  exact h

theorem thetaOn_hub (c : (thetaOn uc0 A).carrier) : J (∃ d, (thetaOn uc0 A).wo.lt c d) :=
  map (fun ⟨_, hb⟩ => ⟨_, hb⟩) (thetaOn_cof uc0 A c)

theorem posOn_lt_nxt (b : Dat) : (thetaOn uc0 A).wo.lt (Dat.posOn uc0 A b) (Dat.posOn uc0 A (.nxt b)) :=
  posIn_lt _ _ _ (denOn_lt_nxt uc0 A b)

/-- **`pow` for the data over `A`**, at the cofinal family of their positions. -/
theorem powAt_posOn (b : Dat) :
    @PowAt _ uc0.uc _ (thetaOn uc0 A).wo (Dat.posOn uc0 A b) (Dat.posOn uc0 A (.nxt b)) :=
  powAt_posIn _ uc0 (thetaOn_hub uc0 A) _ _ (denOn_lt uc0 A (.nxt b))

end On

/-! ## The two layers -/

section Lay

variable (uc0 : LowUC.{i})

/-- **The order of the instance**: the second `Θ`, over data whose least datum denotes the first. -/
def lay : WellOrderType.{i} := thetaOn uc0 (theta uc0)

theorem theta_lt_lay : Omega.lt (Omega.mk (theta uc0)) (Omega.mk (lay uc0)) := denOn_lt uc0 (theta uc0) .b0

theorem den_lt_lay (b : Dat) : Omega.lt (Omega.mk (Dat.den uc0 b)) (Omega.mk (lay uc0)) :=
  Omega.lt_trans (den_lt_theta uc0 b) (theta_lt_lay uc0)

/-- The position of a datum of the first layer. -/
def layPos (b : Dat) : (lay uc0).carrier := posIn (lay uc0) (Dat.den uc0 b) (den_lt_lay uc0 b)

/-- The position of the first `Θ`. -/
def layTop : (lay uc0).carrier := posIn (lay uc0) (theta uc0) (theta_lt_lay uc0)

theorem layPos_lt {b c : Dat} (h : Omega.lt (Omega.mk (Dat.den uc0 b)) (Omega.mk (Dat.den uc0 c))) :
    (lay uc0).wo.lt (layPos uc0 b) (layPos uc0 c) := posIn_lt _ _ _ h

theorem layPos_lt_top (b : Dat) : (lay uc0).wo.lt (layPos uc0 b) (layTop uc0) :=
  posIn_lt _ _ _ (den_lt_theta uc0 b)

/-- **The first layer is cofinal below `layTop`.** -/
theorem layTop_cof {c : (lay uc0).carrier} (h : (lay uc0).wo.lt c (layTop uc0)) :
    J (∃ b, (lay uc0).wo.lt c (layPos uc0 b)) := by
  have h1 := Omega.seg_mono _ h
  rw [layTop, ← posIn_spec] at h1
  jobtain ⟨⟨b⟩, hb⟩ := (Omega.lt_ssup _ _).1 h1
  refine ret ⟨.nxt b, lt_of_seg_lt _ ?_⟩
  have h2 := Omega.lt_of_le_of_lt hb (den_lt_nxt uc0 b)
  rw [posIn_spec (lay uc0) _ (den_lt_lay uc0 (.nxt b))] at h2
  exact h2

/-- **`pow` for the data of the first layer, in the order `lay`.** -/
theorem powAt_layPos (b : Dat) :
    @PowAt _ uc0.uc _ (lay uc0).wo (layPos uc0 b) (layPos uc0 (.nxt b)) :=
  powAt_posIn _ uc0 (thetaOn_hub uc0 (theta uc0)) _ _ (den_lt_lay uc0 (.nxt b))

end Lay

end Constructible.Modal
