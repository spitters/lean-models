/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullOfInvNat

/-!
# The recursor of the natural numbers from an inversion needs `Goal = False`

`fullNatOf` builds a `FullNat False C` from a `NatFormer False C` and a `NatInv`. For a general proposition `Goal` the
statement is false: here is a core `C0 K` with a `NatFormer True` (`N0`) and a `NatInv` (`I0`) on which there is no
`FullNat True` at all, at any stage (`no_fullNat`). In `C0 K` every level has one code with elements `Bool`; the relation
is total in the levels up to `1` and equality above. The numerals are all `false`; `num_inj` holds because `Goal` is
`True`. A recursor into level `2` with the step `not` would give `true = false`.

The corrected statement is `fullNatOf` (in `SheafModel/FullOfInvNat.lean`), for `Goal = False`: then related numerals
have equal numbers.
-/

set_option autoImplicit false

namespace SheafModel

namespace FullOfInvNatCounterexample

open Sheaf TypeTheory

/-- One code in every level, elements `Bool`; the relation is total in levels `≤ 1` and equality above. -/
def S0 : SetoidCore.{0} where
  U _ := PUnit
  El _ := Bool
  Eqv {ℓ} _ x y := ℓ ≤ 1 ∨ x = y
  eqv_equiv _ := ⟨fun _ => Or.inr rfl, fun h => h.elim Or.inl (fun e => Or.inr e.symm),
    fun h h' => h.elim Or.inl (fun e => h'.elim Or.inl (fun e' => Or.inr (e.trans e')))⟩
  CodeEq _ _ := True
  codeEq_equiv _ := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  cast _ x := x
  cast_eqv := by intro _ _ _ _ _ _ r; exact r
  cast_refl _ _ := Or.inr rfl
  cast_trans _ _ _ _ := Or.inr rfl

/-- The constant core on `S0`. -/
def C0 (K : BasePreorder.{0}) : KripkeCore.{0, 0} K where
  S _ := S0
  resU _ _ A := A
  resEl _ _ _ x := x
  resU_congr := by intros; exact trivial
  resEl_hEqv := by intro _ _ _ _ _ _ _ _ _ r; exact r
  resU_refl := by intros; exact trivial
  resEl_refl := by intros; exact Or.inr rfl
  resU_trans := by intros; exact trivial
  resEl_trans := by intros; exact Or.inr rfl
  prop_irrel := by intros; exact Or.inl (Nat.zero_le 1)

/-- A former of the natural numbers for `Goal = True`: all numerals are `false`. -/
def N0 (K : BasePreorder.{0}) : NatFormer True (C0 K) where
  natC _ := PUnit.unit
  zero _ := false
  succ _ := { f := fun _ y => y, resp := by intros; exact Or.inl (Nat.le_refl 1),
              nat := by intros; exact Or.inl (Nat.le_refl 1) }
  nat_along := by intros; exact trivial
  zero_along := by intros; exact ⟨trivial, Or.inl (Nat.le_refl 1)⟩
  succ_along := by intro _ _ _ _ _ _ _ _; exact ⟨trivial, Or.inl (Nat.le_refl 1)⟩
  num _ _ := false
  num_zero := by intros; exact Or.inl (Nat.le_refl 1)
  num_succ := by intros; exact ⟨trivial, Or.inl (Nat.le_refl 1)⟩
  num_inj := by intros; exact trivial

/-- Its inversion. -/
def I0 (K : BasePreorder.{0}) : NatInv (C0 K) (N0 K) where
  toNat _ := 0
  spec := by intros; exact Or.inl (Nat.le_refl 1)
  along := by intros; exact rfl

/-- The relation of level `2` is equality. -/
theorem two (x y : Bool) (h : (2 : Nat) ≤ 1 ∨ x = y) : x = y :=
  h.elim (fun h => absurd h (Nat.not_succ_le_self 1)) id

/-- **No `FullNat True` on this core**, so none with the formers `N0`: the recursor from the inversion `I0` does not
exist. -/
theorem no_fullNat (K : BasePreorder.{0}) (p : K.P) (F : FullNat True (C0 K)) : False := by
  let M : KripkeFamily (C0 K) (F.natC p) 2 :=
    { fam := fun _ _ => PUnit.unit, resp := by intros; exact trivial, nat := by intros; exact trivial }
  let z : ((C0 K).S p).El (M.at (F.zero p)) := true
  let t : StepSection (C0 K) M (F.succ p) :=
    { f := fun _ _ m => !m
      coh := by
        intro _ _ _ _ _ m _ m' _ r
        exact r.elim fun _ e => ⟨trivial, Or.inr (congrArg not (two m m' e))⟩ }
  have h0 : (F.natRec M z t).f (K.refl p) (F.zero p) = true :=
    (F.natRec_zero M z t (K.refl p)).elim fun _ e => two _ _ e
  have h1 : (F.natRec M z t).f (K.refl p) ((F.succ p).f (K.refl p) (F.zero p))
      = !((F.natRec M z t).f (K.refl p) (F.zero p)) := two _ _ (F.natRec_succ M z t (K.refl p) (F.zero p))
  have h2 : (F.natRec M z t).f (K.refl p) ((F.succ p).f (K.refl p) (F.zero p))
      = (F.natRec M z t).f (K.refl p) (F.zero p) :=
    two _ _ ((F.natRec M z t).resp (K.refl p) (Or.inl (Nat.le_refl 1)))
  rw [h0] at h1 h2
  rw [h2] at h1
  exact Bool.noConfusion h1

end FullOfInvNatCounterexample

end SheafModel
