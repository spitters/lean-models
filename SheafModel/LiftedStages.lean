/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SheafLevel

/-!
# The levels over one preorder

The universe of `u`-small sheaves lies over stages in `Type (u + 1)`. To have all levels over one preorder `K`, a level over
`BasePreorder.lift K`, the same stages one universe up, is read over `K`.

* `Topology.lift`: the topology on the lifted stages.
* `SetoidPresheaf.unlift`, `SetoidPresheaf.IsSheaf.unlift`, `NaturalModel.unlift`: a presheaf, a sheaf and a natural model over
  the lifted stages, read over `K`.
* `gluedLevel₁`, …, `gluedLevel₅`: the small sheaves of five universes as levels over `K`.
* `sheafTowerCore`: the closed sieves as level `0` and these five levels, with `Π` into the propositions and equality.
-/

set_option autoImplicit false

namespace SheafModel

universe u w w' c

open Sheaf

variable {K : BasePreorder.{u}}

/-! ## The topology on the lifted stages -/

/-- A sieve of the lifted stages, on the stages. -/
def sieveDown {p : (BasePreorder.lift K).P} (S : Sieve (BasePreorder.lift K) p) : Sieve K p.down :=
  ⟨fun q h => S.1 ⟨q⟩ h, fun q s h h' x => S.2 ⟨q⟩ ⟨s⟩ h h' x⟩

/-- A sieve of the stages, on the lifted stages. -/
def sieveUp {p : (BasePreorder.lift K).P} (S : Sieve K p.down) : Sieve (BasePreorder.lift K) p :=
  ⟨fun q h => S.1 q.down h, fun q s h h' x => S.2 q.down s.down h h' x⟩

/-- **The topology of `K` on the lifted stages.** -/
instance Topology.lift (K : BasePreorder.{u}) [Topology K] : Topology (BasePreorder.lift K) where
  j S := sieveUp (Topology.j (sieveDown S))
  j_res h k S := Topology.j_res (K := K) h k (sieveDown S)
  mono S T H q h := Topology.mono (sieveDown S) (sieveDown T) (fun q h => H ⟨q⟩ h) q.down h
  unit S q h x := Topology.unit (sieveDown S) q.down h x
  idem S q h x := Topology.idem (sieveDown S) q.down h x
  meet S T q h a b := Topology.meet (sieveDown S) (sieveDown T) q.down h a b

/-! ## Presheaves over the lifted stages -/

/-- A setoid presheaf over the lifted stages, over the stages. -/
def SetoidPresheaf.unlift (X : SetoidPresheaf.{u + 1, w} (BasePreorder.lift K)) : SetoidPresheaf.{u, w} K where
  V p := X.V ⟨p⟩
  R h x y := X.R (p := ⟨_⟩) (q := ⟨_⟩) h x y
  R_refl p x := X.R_refl ⟨p⟩ x
  R_symm e := X.R_symm e
  R_trans e e' := X.R_trans e e'
  res h x := X.res (p := ⟨_⟩) (q := ⟨_⟩) h x
  res_R h x := X.res_R (p := ⟨_⟩) (q := ⟨_⟩) h x
  R_func e e' := X.R_func e e'

/-- A map of presheaves over the lifted stages, over the stages. -/
def SetoidPresheaf.Hom.unlift {X : SetoidPresheaf.{u + 1, w} (BasePreorder.lift K)} {Y : SetoidPresheaf.{u + 1, w'} (BasePreorder.lift K)}
    (f : SetoidPresheaf.Hom X Y) :
    SetoidPresheaf.Hom X.unlift Y.unlift where
  map p x := f.map ⟨p⟩ x
  rel e := f.rel e

/-- Witnesses of the stages, on the lifted stages. -/
def Wit.lift : Wit K → Wit (BasePreorder.lift K)
  | .leaf => .leaf
  | .node q l r => .node ⟨q⟩ (Wit.lift l) (Wit.lift r)

/-- Witnesses of the lifted stages, on the stages. -/
def Wit.down : Wit (BasePreorder.lift K) → Wit K
  | .leaf => .leaf
  | .node q l r => .node q.down (Wit.down l) (Wit.down r)

theorem Wit.down_lift : ∀ w : Wit K, Wit.down (Wit.lift w) = w
  | .leaf => rfl
  | .node q l r => by
    show Wit.node q (Wit.down (Wit.lift l)) (Wit.down (Wit.lift r)) = Wit.node q l r
    rw [Wit.down_lift l, Wit.down_lift r]

section Cover

variable [Topology K]

/-- **A cover of `K` as a cover of the lifted stages**, with the same members. -/
def Cover.lift {p : K.P} (C : Cover K p) :
    @Cover (BasePreorder.lift K) (Topology.lift K) (⟨p⟩ : (BasePreorder.lift K).P) where
  W q h w := C.W q.down h (Wit.down w)
  monoW q s h h' w hw := Wit.lift (C.monoW q.down s.down h h' (Wit.down w) hw)
  monoW_spec q s h h' w hw := by
    show C.W s.down _ (Wit.down (Wit.lift (C.monoW q.down s.down h h' (Wit.down w) hw)))
    rw [Wit.down_lift]
    exact C.monoW_spec q.down s.down h h' (Wit.down w) hw
  denseW := Topology.mono C.sieve (sieveDown (p := (⟨p⟩ : (BasePreorder.lift K).P))
      ⟨fun q h => Nonempty {w : Wit (BasePreorder.lift K) // C.W q.down h (Wit.down w)},
        fun q s h h' x => x.elim fun m => ⟨⟨Wit.lift (C.monoW q.down s.down h h' (Wit.down m.1) m.2),
          by rw [Wit.down_lift]; exact C.monoW_spec q.down s.down h h' (Wit.down m.1) m.2⟩⟩⟩)
    (fun q h hq => hq.elim fun m =>
      ⟨⟨Wit.lift m.1, by show C.W q h (Wit.down (Wit.lift m.1)); rw [Wit.down_lift]; exact m.2⟩⟩)
    p (K.refl p) C.sieve_dense

/-- **The sheaf condition descends from the lifted stages.** -/
def SetoidPresheaf.IsSheaf.unlift {X : SetoidPresheaf.{u + 1, w} (BasePreorder.lift K)}
    (hX : @SetoidPresheaf.IsSheaf _ (Topology.lift K) X) : X.unlift.IsSheaf where
  separated p S hS a b H := hX.separated ⟨p⟩ (sieveUp S) hS a b (fun q h hq => H q.down h hq)
  glue p C x hx := hX.glue ⟨p⟩ (Cover.lift C) (fun q h m => x q.down h ⟨(Wit.down m.1), m.2⟩)
    (fun q s h h' m m' => hx q.down s.down h h' _ _)
  glue_amalg p C x hx q h m := by
    have e := hX.glue_amalg ⟨p⟩ (Cover.lift C) (fun q h m => x q.down h ⟨(Wit.down m.1), m.2⟩)
      (fun q s h h' m m' => hx q.down s.down h h' _ _) ⟨q⟩ h
      ⟨Wit.lift m.1, by show C.W q h (Wit.down (Wit.lift m.1)); rw [Wit.down_lift]; exact m.2⟩
    exact X.R_trans e (hx q q h (K.refl q) _ m)

/-- **A natural model over the lifted stages is one over the stages.** -/
def NaturalModel.unlift (M : @NaturalModel (BasePreorder.lift K) (Topology.lift K)) : NaturalModel.{u, w, c} K where
  Ty := M.Ty.unlift
  Tm := M.Tm.unlift
  tp := M.tp.unlift
  ty_sheaf := SetoidPresheaf.IsSheaf.unlift M.ty_sheaf
  tm_sheaf := SetoidPresheaf.IsSheaf.unlift M.tm_sheaf
  ext A := ContextExtension.canonical M.tp.unlift A

end Cover

/-! ## The levels of the sheaf model over `K : BasePreorder.{0}` -/

section Levels

variable (K : BasePreorder.{0}) [Topology K]

/-- Level `1`: glued codes of `Type`-small sheaves, in `Type 1`. -/
noncomputable def gluedLevel₁ : NaturalModel.{0, 1, c} K :=
  NaturalModel.unlift (levelModel.{0, c} (K := BasePreorder.lift K))

/-- Level `2`. -/
noncomputable def gluedLevel₂ : NaturalModel.{0, 2, c} K :=
  NaturalModel.unlift.{0, 2, c, c} (NaturalModel.unlift.{1, 2, c, c}
    (levelModel.{1, c} (K := BasePreorder.lift (BasePreorder.lift K))))

/-- Level `3`. -/
noncomputable def gluedLevel₃ : NaturalModel.{0, 3, c} K :=
  NaturalModel.unlift.{0, 3, c, c} (NaturalModel.unlift.{1, 3, c, c} (NaturalModel.unlift.{2, 3, c, c}
    (levelModel.{2, c} (K := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))))

/-- Level `4`. -/
noncomputable def gluedLevel₄ : NaturalModel.{0, 4, c} K :=
  NaturalModel.unlift.{0, 4, c, c} (NaturalModel.unlift.{1, 4, c, c} (NaturalModel.unlift.{2, 4, c, c}
    (NaturalModel.unlift.{3, 4, c, c}
      (levelModel.{3, c} (K := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))))))

/-- Level `5`. -/
noncomputable def gluedLevel₅ : NaturalModel.{0, 5, c} K :=
  NaturalModel.unlift.{0, 5, c, c} (NaturalModel.unlift.{1, 5, c, c} (NaturalModel.unlift.{2, 5, c, c}
    (NaturalModel.unlift.{3, 5, c, c} (NaturalModel.unlift.{4, 5, c, c}
      (levelModel.{4, c} (K := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))))))))

end Levels

/-- **Six levels of a natural model**, propositions as `Ω_J`, the impredicative `Π` from every level into
propositions, equality at every level. -/
structure SheafTowerCore (K : BasePreorder.{0}) [Topology K] where
  M0 : NaturalModel.{0, 0, c} K
  M1 : NaturalModel.{0, 1, c} K
  M2 : NaturalModel.{0, 2, c} K
  M3 : NaturalModel.{0, 3, c} K
  M4 : NaturalModel.{0, 4, c} K
  M5 : NaturalModel.{0, 5, c} K
  prop : PropStructure M0.tp
  piP0 : PiStructure M0.tp M0.tp M0.tp
  piP1 : PiStructure M1.tp M0.tp M0.tp
  piP2 : PiStructure M2.tp M0.tp M0.tp
  piP3 : PiStructure M3.tp M0.tp M0.tp
  piP4 : PiStructure M4.tp M0.tp M0.tp
  piP5 : PiStructure M5.tp M0.tp M0.tp
  eq0 : EqStructure M0.tp M0.tp
  eq1 : EqStructure M1.tp M0.tp
  eq2 : EqStructure M2.tp M0.tp
  eq3 : EqStructure M3.tp M0.tp
  eq4 : EqStructure M4.tp M0.tp
  eq5 : EqStructure M5.tp M0.tp

/-- **The sheaf model, its part as a natural-model tower**: `Ω_J` at level `0`, the
glued sheaf codes at the levels `1` to `5`. -/
noncomputable def sheafTowerCore (K : BasePreorder.{0}) [Topology K] : SheafTowerCore.{c} K where
  M0 := omegaModel
  M1 := gluedLevel₁ K
  M2 := gluedLevel₂ K
  M3 := gluedLevel₃ K
  M4 := gluedLevel₄ K
  M5 := gluedLevel₅ K
  prop := omegaProp
  piP0 := omegaPiOver _
  piP1 := omegaPiOver _
  piP2 := omegaPiOver _
  piP3 := omegaPiOver _
  piP4 := omegaPiOver _
  piP5 := omegaPiOver _
  eq0 := omegaEqOver _ omegaTm_sheaf
  eq1 := omegaEqOver _ (gluedLevel₁ K).tm_sheaf
  eq2 := omegaEqOver _ (gluedLevel₂ K).tm_sheaf
  eq3 := omegaEqOver _ (gluedLevel₃ K).tm_sheaf
  eq4 := omegaEqOver _ (gluedLevel₄ K).tm_sheaf
  eq5 := omegaEqOver _ (gluedLevel₅ K).tm_sheaf

end SheafModel
