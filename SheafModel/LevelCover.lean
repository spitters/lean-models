/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LargerUniverse
import SheafModel.CoverSystem

/-!
# Separation, gluing and the unit type

* `coverSystem`: the covers of the topology, with their members.
* `Levels.locallySeparated`, `Levels.coverGluing`: levels of sheaves have separation and gluing.
* `UnitStructure`: a unit type in a level. The closed sieves have one, the maximal sieve (`omegaUnit`), and it is carried along the
  lifts to the levels `1` to `5` (`sheafUnits`).
-/

set_option autoImplicit false

namespace SheafModel

universe v w w₀ w₁ x₀

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-! ## Covers -/

/-- **The covering system with data of the topology**: the covers with their witnesses. -/
def coverSystem (K : BasePreorder.{v}) [top : Topology K] : CoverSystem K top where
  Cov p := Cover K p
  mem c q h := c.C q h
  memRes c _ _ h h' m := c.mono _ _ h h' m
  dense c := c.sieve_dense

/-- A sheaf, in a larger universe. -/
def SetoidPresheaf.IsSheaf.ulift {X : SetoidPresheaf.{v, w} K} (hX : X.IsSheaf) : (SetoidPresheaf.ulift.{v, w, x₀} X).IsSheaf where
  separated p S hS a b H := hX.separated p S hS a.down b.down H
  glue p C x hx := ⟨hX.glue p C (fun q h m => (x q h m).down) hx⟩
  glue_amalg p C x hx q h m := hX.glue_amalg p C (fun q h m => (x q h m).down) hx q h m

namespace Levels

variable (L : Levels.{v, w} K)

/-- **Separation at every level.** -/
theorem locallySeparated (hTm : ∀ ℓ, (L.Tm ℓ).IsSheaf) : LocallySeparated L.kripkeCore inferInstance :=
  fun T hT x y H => (hTm _).separated _ T hT x.1 y.1 H

/-- **Gluing at every level along the covers.** -/
def coverGluing (hTm : ∀ ℓ, (L.Tm ℓ).IsSheaf) (hTy : ∀ ℓ, (L.Ty ℓ).IsSheaf) :
    CoverGluing L.kripkeCore (coverSystem K) where
  glue {p ℓ _} c f hc :=
    have cc : SetoidPresheaf.CoverFamily.Compat (X := L.Tm ℓ) (C := c) (fun q h m => (f q h m).1) :=
      fun q s h h' m m' => (hc q s h h' m m').elim fun _ e =>
        (L.Tm ℓ).R_trans ((L.Tm ℓ).res_R h' _) e
    ⟨(hTm ℓ).glue p c _ cc,
      (hTy ℓ).separated p c.sieve c.sieve_dense _ _ fun q h hq => hq.elim fun m =>
        (L.Ty ℓ).R_func ((L.Ty ℓ).res_R h _)
          ((L.Ty ℓ).R_trans ((L.tp ℓ).rel ((hTm ℓ).glue_amalg p c _ cc q h m)) (f q h m).2)⟩
  glue_amalg {p ℓ _} c _ _ q h m :=
    (L.Tm ℓ).R_func ((L.Tm ℓ).res_R h _) ((hTm ℓ).glue_amalg p c _ _ q h m)

end Levels

/-! ## The unit type -/

/-- **A unit type in a level**: a global type with an element, all of whose elements are
related. -/
structure UnitStructure {Ty Tm : SetoidPresheaf.{v, w} K} (tp : SetoidPresheaf.Hom Tm Ty) where
  U : ∀ p : K.P, Ty.V p
  U_R : ∀ {p q : K.P} (h : K.le q p), Ty.R h (U p) (U q)
  star : ∀ p : K.P, Tm.V p
  tp_star : ∀ p : K.P, Ty.R (K.refl p) (tp.map p (star p)) (U p)
  eqv : ∀ {p : K.P} (a b : Tm.V p), Ty.R (K.refl p) (tp.map p a) (U p) →
    Ty.R (K.refl p) (tp.map p b) (U p) → Tm.R (K.refl p) a b

/-- **The unit type of `Ω_J`**: the maximal sieve. -/
def omegaUnit (K : BasePreorder.{v}) [Topology K] : UnitStructure (omegaTp K) where
  U _ := ⟨⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩, fun _ _ _ => trivial⟩
  U_R _ _ _ := Iff.rfl
  star _ := ⟨⟨⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩, fun _ _ _ => trivial⟩, trivial⟩
  tp_star _ _ _ := Iff.rfl
  eqv a b _ _ := fun _ h' =>
    ⟨fun _ => b.1.1.2 _ _ (K.refl _) h' b.2, fun _ => a.1.1.2 _ _ (K.refl _) h' a.2⟩

/-- **A unit type carried along a lift.** -/
def UnitStructure.lift {Ty₀ Tm₀ : SetoidPresheaf.{v, w₀} K} {tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀}
    {Ty₁ Tm₁ : SetoidPresheaf.{v, w₁} K} {tp₁ : SetoidPresheaf.Hom Tm₁ Ty₁} (u : UnitStructure tp₀) (Lf : LiftStructure tp₀ tp₁) :
    UnitStructure tp₁ where
  U p := Lf.liftTy.map p (u.U p)
  U_R h := Lf.liftTy.rel (u.U_R h)
  star p := Lf.liftTm.map p (u.star p)
  tp_star p := Ty₁.R_trans (Lf.comm p _) (Lf.liftTy.rel (u.tp_star p))
  eqv a b ha hb := Tm₁.R_trans (Tm₁.R_symm (Lf.lift_down _ a ha))
    (Tm₁.R_trans (Lf.liftTm.rel (u.eqv _ _ (Lf.down_tp _ a ha) (Lf.down_tp _ b hb)))
      (Lf.lift_down _ b hb))

/-- A unit type in a larger universe. -/
def UnitStructure.ulift {Ty Tm : SetoidPresheaf.{v, w} K} {tp : SetoidPresheaf.Hom Tm Ty} (u : UnitStructure tp) :
    UnitStructure (SetoidPresheaf.Hom.ulift.{v, w, x₀} tp) where
  U p := ⟨u.U p⟩
  U_R h := u.U_R h
  star p := ⟨u.star p⟩
  tp_star p := u.tp_star p
  eqv a b ha hb := u.eqv a.down b.down ha hb

namespace Levels

variable (L : Levels.{v, w} K) {n : Nat} (u : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → UnitStructure (L.tp ℓ))

/-- The unit type of a positive level. -/
def unitCode (p : K.P) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) : (L.kripkeCore.S p).U ℓ := (u ℓ h₁ h).U p

def starEl (p : K.P) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) : (L.kripkeCore.S p).El (L.unitCode u p h₁ h) :=
  ⟨(u ℓ h₁ h).star p, (u ℓ h₁ h).tp_star p⟩

omit [Topology K] in
theorem unitCode_eqv {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n)
    (x y : (L.kripkeCore.S p).El (L.unitCode u p h₁ h)) : (L.kripkeCore.S p).Eqv _ x y :=
  (u ℓ h₁ h).eqv x.1 y.1 x.2 y.2

omit [Topology K] in
theorem res_unitCode {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) :
    (L.kripkeCore.S q).CodeEq (L.kripkeCore.resU hq (L.unitCode u p h₁ h)) (L.unitCode u q h₁ h) :=
  (L.Ty ℓ).R_func ((L.Ty ℓ).res_R hq _) ((u ℓ h₁ h).U_R hq)

end Levels

/-! ## At the sheaf model -/

section Sheaf

variable (K : BasePreorder.{0}) [Topology K]

/-- **The elements of every level of the sheaf model form a sheaf.** -/
noncomputable def sheafTmSheaf : ∀ ℓ, ((sheafLevels K).Tm ℓ).IsSheaf :=
  fun ℓ => Nat.casesOn (motive := fun ℓ => ((sheafLevels K).Tm ℓ).IsSheaf) ℓ
    (sheafTowerLift.{0} K).M0.tm_sheaf.ulift
    fun n => Nat.casesOn (motive := fun n => ((sheafLevels K).Tm (n + 1)).IsSheaf) n
      (sheafTowerLift.{0} K).M1.tm_sheaf.ulift
      fun n => Nat.casesOn (motive := fun n => ((sheafLevels K).Tm (n + 1 + 1)).IsSheaf) n
        (sheafTowerLift.{0} K).M2.tm_sheaf.ulift
        fun n => Nat.casesOn (motive := fun n => ((sheafLevels K).Tm (n + 1 + 1 + 1)).IsSheaf) n
          (sheafTowerLift.{0} K).M3.tm_sheaf.ulift
          fun n => Nat.casesOn
              (motive := fun n => ((sheafLevels K).Tm (n + 1 + 1 + 1 + 1)).IsSheaf) n
            (sheafTowerLift.{0} K).M4.tm_sheaf.ulift
            fun _ => (sheafTowerLift.{0} K).M5.tm_sheaf.ulift

/-- **The types of every level of the sheaf model form a sheaf.** -/
noncomputable def sheafTySheaf : ∀ ℓ, ((sheafLevels K).Ty ℓ).IsSheaf :=
  fun ℓ => Nat.casesOn (motive := fun ℓ => ((sheafLevels K).Ty ℓ).IsSheaf) ℓ
    (sheafTowerLift.{0} K).M0.ty_sheaf.ulift
    fun n => Nat.casesOn (motive := fun n => ((sheafLevels K).Ty (n + 1)).IsSheaf) n
      (sheafTowerLift.{0} K).M1.ty_sheaf.ulift
      fun n => Nat.casesOn (motive := fun n => ((sheafLevels K).Ty (n + 1 + 1)).IsSheaf) n
        (sheafTowerLift.{0} K).M2.ty_sheaf.ulift
        fun n => Nat.casesOn (motive := fun n => ((sheafLevels K).Ty (n + 1 + 1 + 1)).IsSheaf) n
          (sheafTowerLift.{0} K).M3.ty_sheaf.ulift
          fun n => Nat.casesOn
              (motive := fun n => ((sheafLevels K).Ty (n + 1 + 1 + 1 + 1)).IsSheaf) n
            (sheafTowerLift.{0} K).M4.ty_sheaf.ulift
            fun _ => (sheafTowerLift.{0} K).M5.ty_sheaf.ulift

/-- The unit type of `Ω_J` lifted to the levels `1` to `5`. -/
noncomputable def sheafUnit₁ : UnitStructure (sheafTowerLift.{0} K).M1.tp :=
  (omegaUnit K).lift (sheafTowerLift.{0} K).lift0

noncomputable def sheafUnit₂ : UnitStructure (sheafTowerLift.{0} K).M2.tp :=
  (sheafUnit₁ K).lift (sheafTowerLift.{0} K).lift1

noncomputable def sheafUnit₃ : UnitStructure (sheafTowerLift.{0} K).M3.tp :=
  (sheafUnit₂ K).lift (sheafTowerLift.{0} K).lift2

noncomputable def sheafUnit₄ : UnitStructure (sheafTowerLift.{0} K).M4.tp :=
  (sheafUnit₃ K).lift (sheafTowerLift.{0} K).lift3

noncomputable def sheafUnit₅ : UnitStructure (sheafTowerLift.{0} K).M5.tp :=
  (sheafUnit₄ K).lift (sheafTowerLift.{0} K).lift4

theorem not_one_le_zero : ¬ 1 ≤ 0 := Nat.not_succ_le_zero 0

theorem not_six_le_five (n : Nat) : ¬ n + 6 ≤ 5 :=
  Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 5) (Nat.le_add_left 6 n))

/-- **The unit type of the sheaf model at the levels `1` to `5`.** -/
noncomputable def sheafUnits : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ 5 → UnitStructure ((sheafLevels K).tp ℓ) :=
  fun ℓ => Nat.casesOn (motive := fun ℓ => 1 ≤ ℓ → ℓ ≤ 5 → UnitStructure ((sheafLevels K).tp ℓ)) ℓ
    (fun h _ => (not_one_le_zero h).elim)
    fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 → n + 1 ≤ 5 →
        UnitStructure ((sheafLevels K).tp (n + 1))) n
      (fun _ _ => (sheafUnit₁ K).ulift)
      fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 → n + 1 + 1 ≤ 5 →
          UnitStructure ((sheafLevels K).tp (n + 1 + 1))) n
        (fun _ _ => (sheafUnit₂ K).ulift)
        fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 + 1 → n + 1 + 1 + 1 ≤ 5 →
            UnitStructure ((sheafLevels K).tp (n + 1 + 1 + 1))) n
          (fun _ _ => (sheafUnit₃ K).ulift)
          fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 + 1 + 1 →
              n + 1 + 1 + 1 + 1 ≤ 5 → UnitStructure ((sheafLevels K).tp (n + 1 + 1 + 1 + 1))) n
            (fun _ _ => (sheafUnit₄ K).ulift)
            fun n => Nat.casesOn (motive := fun n => 1 ≤ n + 1 + 1 + 1 + 1 + 1 →
                n + 1 + 1 + 1 + 1 + 1 ≤ 5 → UnitStructure ((sheafLevels K).tp (n + 1 + 1 + 1 + 1 + 1))) n
              (fun _ _ => (sheafUnit₅ K).ulift)
              fun n _ h => (not_six_le_five n h).elim

end Sheaf

end SheafModel
