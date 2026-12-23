/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.Cumulativity
import SheafModel.KripkeCore

/-!
# The levels of a natural model as setoids over the stages

`Levels K` is a sequence of maps `tp ℓ : Tm ℓ → Ty ℓ`, with proof irrelevance at level `0`. It is a `KripkeCore`
(`Levels.kripkeCore`): the codes of level `ℓ` at a stage are the types of `Ty ℓ` there, the elements of a code are the terms of this
type, and the cast is the identity on terms. `sheafLevels` is the sequence of the closed sieves and the five levels of small
sheaves, all lifted to one universe, and `sheafKripkeCore` is its core.
-/

set_option autoImplicit false

namespace SheafModel

universe v w w'

open Sheaf

variable {K : BasePreorder.{v}}

/-- **Levels indexed by `Nat`** in one universe, proof irrelevant at level `0`. -/
structure Levels (K : BasePreorder.{v}) where
  Ty : Nat → SetoidPresheaf.{v, w} K
  Tm : Nat → SetoidPresheaf.{v, w} K
  tp : ∀ ℓ, SetoidPresheaf.Hom (Tm ℓ) (Ty ℓ)
  irrel : ∀ {p : K.P} (a b : (Tm 0).V p),
    (Ty 0).R (K.refl p) ((tp 0).map p a) ((tp 0).map p b) → (Tm 0).R (K.refl p) a b

namespace Levels

variable (L : Levels.{v, w} K)

/-- The elements over a type. -/
def El {p : K.P} {ℓ : Nat} (A : (L.Ty ℓ).V p) : Type w :=
  {a : (L.Tm ℓ).V p // (L.Ty ℓ).R (K.refl p) ((L.tp ℓ).map p a) A}

/-- The setoid model at a stage. -/
def setoidCore (p : K.P) : SetoidCore.{w} where
  U ℓ := (L.Ty ℓ).V p
  El A := L.El A
  Eqv _ x y := (L.Tm _).R (K.refl p) x.1 y.1
  eqv_equiv _ := ⟨fun x => (L.Tm _).R_refl p x.1, fun e => (L.Tm _).R_symm e,
    fun e e' => (L.Tm _).R_trans e e'⟩
  CodeEq A B := (L.Ty _).R (K.refl p) A B
  codeEq_equiv _ := ⟨fun A => (L.Ty _).R_refl p A, fun e => (L.Ty _).R_symm e,
    fun e e' => (L.Ty _).R_trans e e'⟩
  cast h x := ⟨x.1, (L.Ty _).R_trans x.2 h⟩
  cast_eqv _ := id
  cast_refl _ x := (L.Tm _).R_refl p x.1
  cast_trans _ _ _ x := (L.Tm _).R_refl p x.1

/-- **The Kripke setoid core of the levels.** -/
def kripkeCore : KripkeCore.{v, w} K where
  S := L.setoidCore
  resU h _ A := (L.Ty _).res h A
  resEl h _ A x := ⟨(L.Tm _).res h x.1,
    SetoidPresheaf.R_func' _ x.2 ((L.tp _).rel ((L.Tm _).res_R h x.1)) ((L.Ty _).res_R h A)⟩
  resU_congr h _ _ _ c := SetoidPresheaf.R_func' _ c ((L.Ty _).res_R h _) ((L.Ty _).res_R h _)
  resEl_hEqv h _ _ _ _ _ _ e := SetoidPresheaf.R_func' _ e ((L.Tm _).res_R h _) ((L.Tm _).res_R h _)
  resU_refl {p} _ A := (L.Ty _).R_func ((L.Ty _).res_R (K.refl p) A) ((L.Ty _).R_refl p A)
  resEl_refl {p} _ _ x :=
    (L.Tm _).R_func ((L.Tm _).res_R (K.refl p) x.1) ((L.Tm _).R_refl p x.1)
  resU_trans h h' _ A := SetoidPresheaf.res_res _ h h' A
  resEl_trans h h' _ _ x := SetoidPresheaf.res_res _ h h' x.1
  prop_irrel x y := L.irrel x.1 y.1 ((L.Ty 0).R_trans x.2 ((L.Ty 0).R_symm y.2))

end Levels

/-! ## Lifting a presheaf to a larger universe -/

/-- A setoid presheaf in a larger universe. -/
def SetoidPresheaf.ulift (X : SetoidPresheaf.{v, w} K) : SetoidPresheaf.{v, max w w'} K where
  V p := ULift.{w'} (X.V p)
  R h x y := X.R h x.down y.down
  R_refl p x := X.R_refl p x.down
  R_symm e := X.R_symm e
  R_trans e e' := X.R_trans e e'
  res h x := ⟨X.res h x.down⟩
  res_R h x := X.res_R h x.down
  R_func e e' := X.R_func e e'

/-- A map of presheaves, lifted. -/
def SetoidPresheaf.Hom.ulift {X Y : SetoidPresheaf.{v, w} K} (f : SetoidPresheaf.Hom X Y) :
    SetoidPresheaf.Hom (SetoidPresheaf.ulift.{v, w, w'} X) (SetoidPresheaf.ulift.{v, w, w'} Y) where
  map p x := ⟨f.map p x.down⟩
  rel e := f.rel e

/-! ## The levels of the sheaf model -/

/-- A level in `Type w`. -/
structure LevelIn (K : BasePreorder.{0}) where
  Ty : SetoidPresheaf.{0, w} K
  Tm : SetoidPresheaf.{0, w} K
  tp : SetoidPresheaf.Hom Tm Ty

/-- A natural model of `Type ℓ` as a level in `Type (max ℓ 5)`. -/
def NaturalModel.level5 {K : BasePreorder.{0}} [Topology K] (M : NaturalModel.{0, w, 0} K) : LevelIn.{max w 5} K :=
  ⟨SetoidPresheaf.ulift.{0, w, 5} M.Ty, SetoidPresheaf.ulift.{0, w, 5} M.Tm, SetoidPresheaf.Hom.ulift M.tp⟩

/-- The level `ℓ` of six levels, the last one from `5` on (one arm per constructor). -/
def selectLevel {α : Sort _} (a0 a1 a2 a3 a4 a5 : α) (ℓ : Nat) : α :=
  Nat.casesOn ℓ a0 fun n => Nat.casesOn n a1 fun n => Nat.casesOn n a2 fun n =>
    Nat.casesOn n a3 fun n => Nat.casesOn n a4 fun _ => a5

/-- **The levels of the sheaf model**, in `Type 5`. -/
noncomputable def sheafLevels (K : BasePreorder.{0}) [Topology K] : Levels.{0, 5} K :=
  let T := sheafTowerLift.{0} K
  let b := fun ℓ => selectLevel (NaturalModel.level5 T.M0) (NaturalModel.level5 T.M1) (NaturalModel.level5 T.M2)
    (NaturalModel.level5 T.M3) (NaturalModel.level5 T.M4) (NaturalModel.level5 T.M5) ℓ
  { Ty := fun ℓ => (b ℓ).Ty
    Tm := fun ℓ => (b ℓ).Tm
    tp := fun ℓ => (b ℓ).tp
    irrel := fun a b r => T.prop.irrel (ULift.down a) (ULift.down b) r }

/-- **The Kripke setoid core of the sheaf model.** -/
noncomputable def sheafKripkeCore (K : BasePreorder.{0}) [Topology K] : KripkeCore.{0, 5} K := (sheafLevels K).kripkeCore

end SheafModel
