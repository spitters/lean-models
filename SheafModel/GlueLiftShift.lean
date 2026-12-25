/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueStep
import SheafModel.GlueTowerAcc

/-!
# The shift of the level above gives the shift of the level

The shift of a level of the sheaf model (`Shift X`, `GlueAccLoc.lean`) is the introduction rule of the closure of
stagewise accessibility under covers. This file shows that the shift of the level above `nextLevel K` gives the shift
of the level `modelLevelE K` (`shift_of_next`).

* `liftRel R`: the relation on the code `liftU A` of the level above of a relation `R` on a code `A` of a positive
  level. Its value at two elements is the proposition of the level above of the value of `R` at their elements of
  the level.
* `liftDn h x`: the element of the restriction of `A` of an element of the restriction of `liftU A`; it commutes with
  restriction up to the relation of the elements (`liftDn_resR`).
* `kacc_down`, `kacc_up`: stagewise accessibility for `liftRel R` at an element is stagewise accessibility for `R`
  at its element of the level.
* `shift_of_next`: a code of any level is given a positive level (`GU.retag`), and the shift of the level above at
  the lifted code and relation gives the conclusion of the shift, because the two levels have the same preorder and
  the same topology.
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K]

/-! ## Propositions of the two levels -/

section Props

variable {p : K.P}

/-- A proof of a proposition of the level, from a proof of its proposition of the level above. -/
def prpUpDn (P : GU (modelLevelE.{v, u} K) p 0) (e : ((nextCore.{v, u} K).S p).El (prpUp P)) :
    ((glueCore (modelLevelE.{v, u} K)).S p).El P :=
  P.proof ((prpUp P).holds_of_el e)

/-- A proof of the proposition of the level above of a proposition of the level, from a proof of the proposition. -/
def prpUpUp (P : GU (modelLevelE.{v, u} K) p 0) (e : ((glueCore (modelLevelE.{v, u} K)).S p).El P) :
    ((nextCore.{v, u} K).S p).El (prpUp P) :=
  (prpUp P).proof (P.holds_of_el e)

end Props

/-! ## The lifted relation -/

variable (K) in
/-- The data of the step between the level and the level above, for the goal `True`. Only its codes, elements and
relations are used. -/
abbrev shiftStep : StepBase.{v, max v u + 1} True K 1 :=
  rawStep.{v, u} K True (fun _ _ => True.intro)

section Lift

variable {p : K.P} {ℓ : Nat} {A : GU (modelLevelE.{v, u} K) p (ℓ + 1)}

/-- **The relation of the level above of a relation of the level** on a code of a positive level: its value at two
elements is the proposition of the level above of the value of the relation at their elements of the level. -/
def liftRel (R : KripkeRelation (glueCore (modelLevelE.{v, u} K)) A) :
    KripkeRelation (nextCore.{v, u} K) (liftU A) :=
  (shiftStep.{v, u} K).relB R

/-- The element of the restriction of a code, of an element of the restriction of its code of the level above. -/
def liftDn {q : K.P} (h : K.le q p) (x : ((nextCore.{v, u} K).S q).El ((nextCore.{v, u} K).resU h (liftU A))) :
    ((glueCore (modelLevelE.{v, u} K)).S q).El ((glueCore (modelLevelE.{v, u} K)).resU h A) :=
  (shiftStep.{v, u} K).dn ((shiftStep.{v, u} K).fib_res h A) x

/-- The element of the restriction of the code of the level above, of an element of the restriction of a code. -/
def liftUpR {q : K.P} (h : K.le q p)
    (y : ((glueCore (modelLevelE.{v, u} K)).S q).El ((glueCore (modelLevelE.{v, u} K)).resU h A)) :
    ((nextCore.{v, u} K).S q).El ((nextCore.{v, u} K).resU h (liftU A)) :=
  (shiftStep.{v, u} K).up ((shiftStep.{v, u} K).fib_res h A) y

/-- The element of the level of the element of the level above of an element is related to it. -/
theorem liftDn_up {q : K.P} (h : K.le q p)
    (y : ((glueCore (modelLevelE.{v, u} K)).S q).El ((glueCore (modelLevelE.{v, u} K)).resU h A)) :
    Related ((glueCore (modelLevelE.{v, u} K)).S q) (liftDn h (liftUpR h y)) y :=
  (shiftStep.{v, u} K).dn_up _ _ y

/-- **The element of the level of a restriction is the restriction of the element of the level.** -/
theorem liftDn_resR {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (x : ((nextCore.{v, u} K).S q).El ((nextCore.{v, u} K).resU h (liftU A))) :
    Related ((glueCore (modelLevelE.{v, u} K)).S s) (liftDn (K.trans h' h) (resR (nextCore.{v, u} K) h h' x))
      (resR (glueCore (modelLevelE.{v, u} K)) h h' (liftDn h x)) :=
  Related.trans
    (Related.symm ((shiftStep.{v, u} K).dn_res h' ((shiftStep.{v, u} K).fib_res h A)
      ((shiftStep.{v, u} K).fib_res (K.trans h' h) A) x (resR (nextCore.{v, u} K) h h' x)
      (Related.cast _ _)))
    (Related.cast _ _)

/-- The value of the lifted relation is the proposition of the level above of the value of the relation. -/
theorem liftRel_rel (R : KripkeRelation (glueCore (modelLevelE.{v, u} K)) A) {q : K.P} (h : K.le q p)
    (x y : ((nextCore.{v, u} K).S q).El ((nextCore.{v, u} K).resU h (liftU A))) :
    (liftRel R).rel h x y = prpUp (R.rel h (liftDn h x) (liftDn h y)) :=
  rfl

variable {R : KripkeRelation (glueCore (modelLevelE.{v, u} K)) A}

/-- **An element that is stagewise accessible for the lifted relation has a stagewise accessible element of the
level**, and so has every element related to it. -/
theorem kacc_down {q : K.P} {h : K.le q p} {x : ((nextCore.{v, u} K).S q).El ((nextCore.{v, u} K).resU h (liftU A))}
    (a : KAcc (nextCore.{v, u} K) (liftRel R) h x) :
    ∀ x' : ((glueCore (modelLevelE.{v, u} K)).S q).El ((glueCore (modelLevelE.{v, u} K)).resU h A),
      Related ((glueCore (modelLevelE.{v, u} K)).S q) (liftDn h x) x' →
      KAcc (glueCore (modelLevelE.{v, u} K)) R h x' := by
  induction a with
  | intro h x _ ih =>
    intro x' rx
    refine KAcc.intro h x' fun {s} h' y' r' => ?_
    refine ih h' (liftUpR (K.trans h' h) y') ?_ y' (liftDn_up _ y')
    refine prpUpUp _ (((glueCore (modelLevelE.{v, u} K)).S s).cast
      (R.congr (glueCore (modelLevelE.{v, u} K)) _ (Related.symm (liftDn_up _ y')) ?_) r')
    exact Related.trans (resR_congr (glueCore (modelLevelE.{v, u} K)) h' (Related.symm rx))
      (Related.symm (liftDn_resR h h' x))

/-- **An element whose element of the level is related to a stagewise accessible element is stagewise accessible
for the lifted relation.** -/
theorem kacc_up {q : K.P} {h : K.le q p}
    {x' : ((glueCore (modelLevelE.{v, u} K)).S q).El ((glueCore (modelLevelE.{v, u} K)).resU h A)}
    (a : KAcc (glueCore (modelLevelE.{v, u} K)) R h x') :
    ∀ x : ((nextCore.{v, u} K).S q).El ((nextCore.{v, u} K).resU h (liftU A)),
      Related ((glueCore (modelLevelE.{v, u} K)).S q) (liftDn h x) x' →
      KAcc (nextCore.{v, u} K) (liftRel R) h x := by
  induction a with
  | intro h x' _ ih =>
    intro x rx
    refine KAcc.intro h x fun {s} h' y r => ?_
    refine ih h' (liftDn (K.trans h' h) y) ?_ y (Related.refl _)
    refine ((glueCore (modelLevelE.{v, u} K)).S s).cast
      (R.congr (glueCore (modelLevelE.{v, u} K)) _ (Related.refl _) ?_) (prpUpDn _ r)
    exact Related.trans (liftDn_resR h h' x) (resR_congr (glueCore (modelLevelE.{v, u} K)) h' rx)

/-- **Stagewise accessibility for the lifted relation is stagewise accessibility of the element of the level.** -/
theorem kacc_liftRel_iff {q : K.P} (h : K.le q p)
    (x : ((nextCore.{v, u} K).S q).El ((nextCore.{v, u} K).resU h (liftU A))) :
    KAcc (nextCore.{v, u} K) (liftRel R) h x ↔ KAcc (glueCore (modelLevelE.{v, u} K)) R h (liftDn h x) :=
  ⟨fun a => kacc_down a _ (Related.refl _), fun a => kacc_up a x (Related.refl _)⟩

end Lift

/-! ## The shift -/

/-- **The shift of the level above gives the shift of the level.** -/
theorem shift_of_next (hS : Shift (nextLevel.{v, u} K)) : Shift (modelLevelE.{v, u} K) :=
  fun {_ _ A} R {_} h x H =>
    (locAcc_retag_iff 0 R h x).1
      (Loc.mono
        (fun _ kt a => kacc_down a _
          (Related.trans (liftDn_resR h kt (liftUpR (A := A.retag 0) h x))
            (resR_congr (glueCore (modelLevelE.{v, u} K)) kt (liftDn_up (A := A.retag 0) h x))))
        (hS (liftRel (retagRel 0 R)) h (liftUpR (A := A.retag 0) h x) fun {s} h' y r =>
          Loc.mono (fun _ kt a => kacc_up a _ (liftDn_resR (A := A.retag 0) (K.trans h' h) kt y))
            ((locAcc_retag_iff 0 R (K.trans h' h) (liftDn (A := A.retag 0) (K.trans h' h) y)).2
              (H h' (liftDn (A := A.retag 0) (K.trans h' h) y)
                (((glueCore (modelLevelE.{v, u} K)).S s).cast
                  (R.congr (glueCore (modelLevelE.{v, u} K)) _ (Related.refl _)
                    (Related.trans (liftDn_resR (A := A.retag 0) h h' (liftUpR (A := A.retag 0) h x))
                      (resR_congr (glueCore (modelLevelE.{v, u} K)) h' (liftDn_up (A := A.retag 0) h x))))
                  (prpUpDn _ r))))))

end SheafModel
