/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LevelFormers

/-!
# Type formers in a larger universe

`Π`, equality, universes and propositions of a natural model are carried along the lift of presheaves to a larger universe. Applied
to the levels of the sheaf model they give `sheafUnivs`, `sheafPiPs`, `sheafEqs` and `sheafProp`.
-/

set_option autoImplicit false

namespace SheafModel

universe v w₀ w₁ w₂ w₃ x₀ x₁ x₂ x₃

open Sheaf

variable {K : BasePreorder.{v}}

/-! ## Transport along `SetoidPresheaf.ulift` -/

section Transport

variable {TyA TmA : SetoidPresheaf.{v, w₁} K} {tpA : SetoidPresheaf.Hom TmA TyA}

/-- A point of the polynomial functor of a lifted map, on the original map. -/
def polyDown {X : SetoidPresheaf.{v, w₂} K} {p : K.P}
    (x : (SetoidPresheaf.Polynomial (SetoidPresheaf.Hom.ulift.{v, w₁, x₁} tpA) (SetoidPresheaf.ulift.{v, w₂, x₂} X)).V p) :
    (SetoidPresheaf.Polynomial tpA X).V p :=
  ⟨x.1.down, { f := fun q h e r => (x.2.f q h ⟨e⟩ r).down
               nat := fun q s h h' e e' r r' ee => x.2.nat q s h h' ⟨e⟩ ⟨e'⟩ r r' ee }⟩

/-- A point of the polynomial functor, on the lifted map. -/
def polyUp {X : SetoidPresheaf.{v, w₂} K} {p : K.P} (x : (SetoidPresheaf.Polynomial tpA X).V p) :
    (SetoidPresheaf.Polynomial (SetoidPresheaf.Hom.ulift.{v, w₁, x₁} tpA) (SetoidPresheaf.ulift.{v, w₂, x₂} X)).V p :=
  ⟨⟨x.1⟩, { f := fun q h e r => ⟨x.2.f q h e.down r⟩
            nat := fun q s h h' e e' r r' ee => x.2.nat q s h h' e.down e'.down r r' ee }⟩

variable {TyB TmB : SetoidPresheaf.{v, w₂} K} {tpB : SetoidPresheaf.Hom TmB TyB}
  {TyC TmC : SetoidPresheaf.{v, w₃} K} {tpC : SetoidPresheaf.Hom TmC TyC}

/-- **`Π` in a larger universe.** -/
def PiStructure.ulift (PS : PiStructure tpA tpB tpC) :
    PiStructure (SetoidPresheaf.Hom.ulift.{v, w₁, x₁} tpA) (SetoidPresheaf.Hom.ulift.{v, w₂, x₂} tpB)
      (SetoidPresheaf.Hom.ulift.{v, w₃, x₃} tpC) where
  Pi := { map := fun p x => ⟨PS.Pi.map p (polyDown x)⟩
          rel := fun E => PS.Pi.rel ⟨E.1, fun s h' e r r' => E.2 s h' ⟨e⟩ r r'⟩ }
  lam := { map := fun p y => ⟨PS.lam.map p (polyDown y)⟩
           rel := fun E => PS.lam.rel ⟨E.1, fun s h' e r r' => E.2 s h' ⟨e⟩ r r'⟩ }
  comm p y := PS.comm p (polyDown y)
  app x f hf := polyUp (PS.app (polyDown x) f.down hf)
  app_over x f hf := ⟨(PS.app_over (polyDown x) f.down hf).1,
    fun s h' e r r' => (PS.app_over (polyDown x) f.down hf).2 s h' e.down r r'⟩
  lam_app x f hf := PS.lam_app (polyDown x) f.down hf
  app_lam y h := ⟨(PS.app_lam (polyDown y) h).1,
    fun s h' e r r' => (PS.app_lam (polyDown y) h).2 s h' e.down r r'⟩

variable {TyP TmP : SetoidPresheaf.{v, w₀} K} {tpP : SetoidPresheaf.Hom TmP TyP}

/-- **Equality in a larger universe.** -/
def EqStructure.ulift (E : EqStructure tpA tpP) :
    EqStructure (SetoidPresheaf.Hom.ulift.{v, w₁, x₁} tpA) (SetoidPresheaf.Hom.ulift.{v, w₀, x₀} tpP) where
  Id A a b ha hb := ⟨E.Id A.down a.down b.down ha hb⟩
  Id_R h _ _ _ _ _ _ ha hb ha' hb' eA ea eb := E.Id_R h _ _ _ _ _ _ ha hb ha' hb' eA ea eb
  rfl A a ha := ⟨E.rfl A.down a.down ha⟩
  tp_rfl A a ha := E.tp_rfl A.down a.down ha
  reflect A a b ha hb e he := E.reflect A.down a.down b.down ha hb e.down he
  Id_congr A a b ha hb e := E.Id_congr A.down a.down b.down ha hb e
  irrel A a b ha hb e e' he he' := E.irrel A.down a.down b.down ha hb e.down e'.down he he'

end Transport

section TransportU

variable {Ty₀ Tm₀ : SetoidPresheaf.{v, w₀} K} {tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀}
  {Ty₁ Tm₁ : SetoidPresheaf.{v, w₁} K} {tp₁ : SetoidPresheaf.Hom Tm₁ Ty₁}

/-- **A universe in a larger universe.** -/
def UniverseStructure.ulift (V : UniverseStructure tp₀ tp₁) :
    UniverseStructure (SetoidPresheaf.Hom.ulift.{v, w₀, x₀} tp₀) (SetoidPresheaf.Hom.ulift.{v, w₁, x₁} tp₁) where
  U p := ⟨V.U p⟩
  U_R h := V.U_R h
  code := { map := fun p A => ⟨V.code.map p A.down⟩
            rel := fun e => V.code.rel e }
  tp_code A := V.tp_code A.down
  el a ha := ⟨V.el a.down ha⟩
  el_R h a a' ha ha' e := V.el_R h a.down a'.down ha ha' e
  el_code A := V.el_code A.down
  code_el a ha := V.code_el a.down ha

variable [Topology K]

/-- **Propositions as `Ω_J`, in a larger universe.** -/
def PropStructure.ulift (S : PropStructure tp₀) : PropStructure (SetoidPresheaf.Hom.ulift.{v, w₀, x₀} tp₀) where
  toΩ := { map := fun p A => S.toΩ.map p A.down
           rel := fun e => S.toΩ.rel e }
  ofΩ := { map := fun p A => ⟨S.ofΩ.map p A⟩
           rel := fun e => S.ofΩ.rel e }
  to_of p A := S.to_of p A
  of_to p A := S.of_to p A.down
  inhab A h := ⟨⟨(S.inhab A.down h).1⟩, (S.inhab A.down h).2⟩
  holds A a e := S.holds A.down a.down e
  irrel a b e := S.irrel a.down b.down e

end TransportU

/-! ## At the levels of the sheaf model -/

section Sheaf

variable (K : BasePreorder.{0}) [Topology K]

theorem not_lt_five (n : Nat) : ¬ n + 5 < 5 := Nat.not_lt_of_le (Nat.le_add_left 5 n)

/-- **The universes of the sheaf model**, on its levels in `Type 5`. -/
noncomputable def sheafUnivs :
    ∀ ℓ, ℓ < 5 → UniverseStructure ((sheafLevels K).tp ℓ) ((sheafLevels K).tp (ℓ + 1)) :=
  fun ℓ => Nat.casesOn (motive := fun ℓ => ℓ < 5 →
      UniverseStructure ((sheafLevels K).tp ℓ) ((sheafLevels K).tp (ℓ + 1))) ℓ
    (fun _ => (sheafTowerLift.{0} K).univ0.ulift)
    fun n => Nat.casesOn (motive := fun n => n + 1 < 5 →
        UniverseStructure ((sheafLevels K).tp (n + 1)) ((sheafLevels K).tp (n + 1 + 1))) n
      (fun _ => (sheafTowerLift.{0} K).univ1.ulift)
      fun n => Nat.casesOn (motive := fun n => n + 1 + 1 < 5 →
          UniverseStructure ((sheafLevels K).tp (n + 1 + 1)) ((sheafLevels K).tp (n + 1 + 1 + 1))) n
        (fun _ => (sheafTowerLift.{0} K).univ2.ulift)
        fun n => Nat.casesOn (motive := fun n => n + 1 + 1 + 1 < 5 →
            UniverseStructure ((sheafLevels K).tp (n + 1 + 1 + 1))
              ((sheafLevels K).tp (n + 1 + 1 + 1 + 1))) n
          (fun _ => (sheafTowerLift.{0} K).univ3.ulift)
          fun n => Nat.casesOn (motive := fun n => n + 1 + 1 + 1 + 1 < 5 →
              UniverseStructure ((sheafLevels K).tp (n + 1 + 1 + 1 + 1))
                ((sheafLevels K).tp (n + 1 + 1 + 1 + 1 + 1))) n
            (fun _ => (sheafTowerLift.{0} K).univ4.ulift)
            fun n h => (not_lt_five n h).elim

/-- **The impredicative `Π` of the sheaf model**, from every level. -/
noncomputable def sheafPiPs :
    ∀ ℓ, PiStructure ((sheafLevels K).tp ℓ) ((sheafLevels K).tp 0) ((sheafLevels K).tp 0) :=
  fun ℓ => Nat.casesOn (motive := fun ℓ =>
      PiStructure ((sheafLevels K).tp ℓ) ((sheafLevels K).tp 0) ((sheafLevels K).tp 0)) ℓ
    (sheafTowerLift.{0} K).piP0.ulift
    fun n => Nat.casesOn (motive := fun n =>
        PiStructure ((sheafLevels K).tp (n + 1)) ((sheafLevels K).tp 0) ((sheafLevels K).tp 0)) n
      (sheafTowerLift.{0} K).piP1.ulift
      fun n => Nat.casesOn (motive := fun n =>
          PiStructure ((sheafLevels K).tp (n + 1 + 1)) ((sheafLevels K).tp 0) ((sheafLevels K).tp 0)) n
        (sheafTowerLift.{0} K).piP2.ulift
        fun n => Nat.casesOn (motive := fun n =>
            PiStructure ((sheafLevels K).tp (n + 1 + 1 + 1)) ((sheafLevels K).tp 0)
              ((sheafLevels K).tp 0)) n
          (sheafTowerLift.{0} K).piP3.ulift
          fun n => Nat.casesOn (motive := fun n =>
              PiStructure ((sheafLevels K).tp (n + 1 + 1 + 1 + 1)) ((sheafLevels K).tp 0)
                ((sheafLevels K).tp 0)) n
            (sheafTowerLift.{0} K).piP4.ulift
            fun _ => (sheafTowerLift.{0} K).piP5.ulift

/-- **Equality of the sheaf model**, at every level. -/
noncomputable def sheafEqs : ∀ ℓ, EqStructure ((sheafLevels K).tp ℓ) ((sheafLevels K).tp 0) :=
  fun ℓ => Nat.casesOn (motive := fun ℓ => EqStructure ((sheafLevels K).tp ℓ) ((sheafLevels K).tp 0)) ℓ
    (sheafTowerLift.{0} K).eq0.ulift
    fun n => Nat.casesOn (motive := fun n =>
        EqStructure ((sheafLevels K).tp (n + 1)) ((sheafLevels K).tp 0)) n
      (sheafTowerLift.{0} K).eq1.ulift
      fun n => Nat.casesOn (motive := fun n =>
          EqStructure ((sheafLevels K).tp (n + 1 + 1)) ((sheafLevels K).tp 0)) n
        (sheafTowerLift.{0} K).eq2.ulift
        fun n => Nat.casesOn (motive := fun n =>
            EqStructure ((sheafLevels K).tp (n + 1 + 1 + 1)) ((sheafLevels K).tp 0)) n
          (sheafTowerLift.{0} K).eq3.ulift
          fun n => Nat.casesOn (motive := fun n =>
              EqStructure ((sheafLevels K).tp (n + 1 + 1 + 1 + 1)) ((sheafLevels K).tp 0)) n
            (sheafTowerLift.{0} K).eq4.ulift
            fun _ => (sheafTowerLift.{0} K).eq5.ulift

/-- **Propositions of the sheaf model are `Ω_J`.** -/
noncomputable def sheafProp : PropStructure ((sheafLevels K).tp 0) :=
  (sheafTowerLift.{0} K).prop.ulift

end Sheaf

end SheafModel
