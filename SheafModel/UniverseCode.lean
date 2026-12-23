/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafCode

/-!
# Universes

The code of a presheaf that is a sheaf has descent data, so a sheaf `X` is a glued code of the next level
(`SetoidPresheaf.gluedCode`) whose decoding is isomorphic to `X` (`SetoidPresheaf.gluedCodeIso`). Applied to the types of a
level this gives the universe of the level.

* `universeOf`: the universe of a level of sheaves, in the next level.
* `levelUniverse`, `omegaUniverse`: the universe of the small sheaves, and that of the closed sieves.
* `sheafUniv₀`, …, `sheafUniv₄`: the five universes of the model, collected in `sheafTowerUniv`.
-/

set_option autoImplicit false

namespace SheafModel

universe u c

open Sheaf
open Sheaf.Setoid (SmallSetoid CodedSetoid)
open Sheaf

variable {K : BasePreorder.{u}}

/-- A setoid presheaf of `K` as a type over the terminal context of the lifted stages. -/
def tyOf (X : SetoidPresheaf.{u, u} K) : Ty (unit (BasePreorder.lift K)) where
  V p _ := ULift.{u + 1} (X.V p.down)
  R {_ _ h _ _} _ x y := X.R h x.down y.down
  R_refl p _ x := X.R_refl p.down x.down
  R_symm e := X.R_symm e
  R_trans e e' := X.R_trans e e'
  res {_ _ h _ _} _ x := ⟨X.res h x.down⟩
  res_R {_ _ h _ _} _ x := X.res_R h x.down
  R_func e e' := X.R_func e e'

theorem Wit.lift_down {K : BasePreorder.{u}} : ∀ w : Wit (BasePreorder.lift K), Wit.lift (Wit.down w) = w
  | .leaf => rfl
  | .node q l r => by
    show Wit.node (K := BasePreorder.lift K) ⟨q.down⟩ (Wit.lift (Wit.down l)) (Wit.lift (Wit.down r)) =
      Wit.node q l r
    rw [Wit.lift_down l, Wit.lift_down r]
    rfl

section Sheaf

variable [Topology K]

/-- **A cover of the lifted stages as a cover of `K`**, with the same members. -/
def Cover.down {p : (BasePreorder.lift K).P} (C : Cover (BasePreorder.lift K) p) : Cover K p.down where
  W q h w := C.W ⟨q⟩ h (Wit.lift w)
  monoW q s h h' w hw := Wit.down (C.monoW ⟨q⟩ ⟨s⟩ h h' (Wit.lift w) hw)
  monoW_spec q s h h' w hw := by
    show C.W ⟨s⟩ _ (Wit.lift (Wit.down (C.monoW ⟨q⟩ ⟨s⟩ h h' (Wit.lift w) hw)))
    rw [Wit.lift_down]
    exact C.monoW_spec ⟨q⟩ ⟨s⟩ h h' (Wit.lift w) hw
  denseW := Topology.mono (sieveDown C.sieve)
    ⟨fun q h => Nonempty {w : Wit K // C.W ⟨q⟩ h (Wit.lift w)}, fun q s h h' x => x.elim fun m =>
      ⟨⟨Wit.down (C.monoW ⟨q⟩ ⟨s⟩ h h' (Wit.lift m.1) m.2), by
        show C.W ⟨s⟩ _ (Wit.lift (Wit.down (C.monoW ⟨q⟩ ⟨s⟩ h h' (Wit.lift m.1) m.2)))
        rw [Wit.lift_down]
        exact C.monoW_spec ⟨q⟩ ⟨s⟩ h h' (Wit.lift m.1) m.2⟩⟩⟩
    (fun q h hq => hq.elim fun m =>
    ⟨⟨Wit.down m.1, by show C.W ⟨q⟩ h (Wit.lift (Wit.down m.1)); rw [Wit.lift_down]; exact m.2⟩⟩)
    p.down (K.refl p.down) C.sieve_dense

/-- **`tyOf X` is a sheaf** for the lifted topology when `X` is a sheaf. -/
def Ty.IsSheaf.tyOf {X : SetoidPresheaf.{u, u} K} (hX : X.IsSheaf) : (tyOf X).IsSheaf where
  separated p _ S hS a b H := hX.separated p.down (sieveDown S) hS a.down b.down (fun q h hq =>
    H ⟨q⟩ h hq ⟨⟩ trivial ⟨X.res h a.down⟩ ⟨X.res h b.down⟩ (X.res_R h a.down)
      (X.res_R h b.down))
  glue p _ C x hx := ⟨hX.glue p.down (Cover.down C)
    (fun q h m => (x ⟨q⟩ h ⟨Wit.lift m.1, m.2⟩ ⟨⟩ trivial).down)
    (fun q s h h' m m' => hx ⟨q⟩ ⟨s⟩ h h' _ _ ⟨⟩ ⟨⟩ trivial trivial)⟩
  glue_amalg p _ C x hx q h m _ _ := by
    have e := hX.glue_amalg p.down (Cover.down C)
      (fun q h m => (x ⟨q⟩ h ⟨Wit.lift m.1, m.2⟩ ⟨⟩ trivial).down)
      (fun q s h h' m m' => hx ⟨q⟩ ⟨s⟩ h h' _ _ ⟨⟩ ⟨⟩ trivial trivial) q.down h
      ⟨Wit.down m.1, by show C.W q h (Wit.lift (Wit.down m.1)); rw [Wit.lift_down]; exact m.2⟩
    exact X.R_trans e (hx q q h (K.refl q.down) _ m ⟨⟩ ⟨⟩ trivial trivial)

end Sheaf

/-- **The decoding of the code of `X` is `X`**, up to isomorphism. -/
noncomputable def elcCodeIso (X : SetoidPresheaf.{u, u} K) : Ty.Iso (tyOf X) (ElCode X.codeTm) where
  to _ _ x := ⟨⟨x.down, ⟨rfl, X.R_refl _ x.down⟩⟩⟩
  inv _ _ x := ⟨x.down.1⟩
  to_R {_ _ h _ _} _ x _ e := ⟨rfl, X.R_func (X.res_R h x.down) e⟩
  inv_R {_ _ h _ _} _ x _ e := e.elim fun _ r => X.R_trans (X.res_R h x.down.1) r
  inv_to p _ x := X.R_refl p.down x.down
  to_inv p _ x := ⟨rfl, X.R_func (X.res_R (K.refl p.down) x.down.1) (X.R_refl p.down x.down.1)⟩

variable [Topology K]

/-- **The code of a sheaf `X`, with descent data**. -/
noncomputable def SetoidPresheaf.descentCode (X : SetoidPresheaf.{u, u} K) (hX : X.IsSheaf) :
    Tm (unit (BasePreorder.lift K)) (Ty.descentUniverse (unit (BasePreorder.lift K))) :=
  Tm.toDescentUniverse X.codeTm (Ty.IsSheaf.ofIso (elcCodeIso X) (Ty.IsSheaf.tyOf hX))

/-- Its glued code. -/
noncomputable def SetoidPresheaf.gluedCode (X : SetoidPresheaf.{u, u} K) (hX : X.IsSheaf) :
    Tm (unit (BasePreorder.lift K)) (Ty.sheafUniverse (unit (BasePreorder.lift K))) :=
  Tm.toSheafUniverse (X.descentCode hX)

/-- **The glued code of `X` decodes to `X`**, up to isomorphism. -/
noncomputable def SetoidPresheaf.gluedCodeIso (X : SetoidPresheaf.{u, u} K) (hX : X.IsSheaf) :
    Ty.Iso (ElSheaf (X.gluedCode hX)) (tyOf X) :=
  (ElSheaf.toSheafUniverseIso (X.descentCode hX)).trans (elcCodeIso X).symm

/-! ## The universe classifies the level below -/

section Classify

variable (K : BasePreorder.{u}) [Topology K] {X : SetoidPresheaf.{u, u} K} {hX : X.IsSheaf}

/-- The context of a glued code of level `u + 1`. -/
noncomputable abbrev ctxU₁ : Ctx (BasePreorder.lift K) :=
  ext (unit (BasePreorder.lift K)) (Ty.sheafUniverse (unit (BasePreorder.lift K)))

variable {K}

/-- The edge from the code of an element to the universe, given their code equality. -/
theorem edgeU {p : K.P} (a : (levelTm (BasePreorder.lift K)).unlift.V p)
    (ha : (levelTy (BasePreorder.lift K)).unlift.R (K.refl p) ((levelTp (BasePreorder.lift K)).unlift.map p a)
      ((X.gluedCode hX).V ⟨p⟩ ⟨⟩)) :
    (ctxU₁ K).R ((BasePreorder.lift K).refl ⟨p⟩) ⟨⟨⟩, a.1⟩ ⟨⟨⟩, (X.gluedCode hX).V ⟨p⟩ ⟨⟩⟩ :=
  ⟨trivial, ha⟩

/-- The element cast to the decoding of the universe. -/
noncomputable abbrev castU {p : K.P} (a : (levelTm (BasePreorder.lift K)).unlift.V p)
    (ha : (levelTy (BasePreorder.lift K)).unlift.R (K.refl p) ((levelTp (BasePreorder.lift K)).unlift.map p a)
      ((X.gluedCode hX).V ⟨p⟩ ⟨⟩)) :
    (elGluedCode (BasePreorder.lift K)).V ⟨p⟩ ⟨⟨⟩, (X.gluedCode hX).V ⟨p⟩ ⟨⟩⟩ :=
  (elGluedCode (BasePreorder.lift K)).res (edgeU a ha) a.2

/-- The edge of the universe along `h`. -/
theorem edgeUU {p q : K.P} (h : K.le q p) :
    (ctxU₁ K).R (p := ⟨p⟩) (q := ⟨q⟩) h ⟨⟨⟩, (X.gluedCode hX).V ⟨p⟩ ⟨⟩⟩
      ⟨⟨⟩, (X.gluedCode hX).V ⟨q⟩ ⟨⟩⟩ :=
  ⟨trivial, (X.gluedCode hX).R (h := h) trivial⟩

variable (K)

/-- **The universe classifies a sheaf level** (`UniverseStructure`): the types `X` of a level over `K`
(a sheaf), the glued codes of the next level over the lifted stages read over `K`, the universe
the glued code of `X` (`SetoidPresheaf.gluedCode`); the code of a type is its element of the decoding of the
universe (`SetoidPresheaf.gluedCodeIso`), and the type of an element over the universe its image there, after
the cast along the code equality (`castU`). -/
noncomputable def universeOf {Tm₀ : SetoidPresheaf.{u, u} K} (tp₀ : SetoidPresheaf.Hom Tm₀ X) :
    UniverseStructure tp₀ (levelTp (BasePreorder.lift K)).unlift where
  U p := (X.gluedCode hX).V ⟨p⟩ ⟨⟩
  U_R h := (X.gluedCode hX).R (h := h) trivial
  code :=
    { map := fun p x => ⟨(X.gluedCode hX).V ⟨p⟩ ⟨⟩, (X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨x⟩⟩
      rel := fun {_ _ h _ _} e => ⟨(X.gluedCode hX).R (h := h) trivial,
        (X.gluedCodeIso hX).inv_R (h := h) trivial e⟩ }
  tp_code {p} _ := (Ty.sheafUniverse (unit (BasePreorder.lift K))).R_refl ⟨p⟩ ⟨⟩ ((X.gluedCode hX).V ⟨p⟩ ⟨⟩)
  el {p} a ha := ((X.gluedCodeIso hX).to ⟨p⟩ ⟨⟩ (castU a ha)).down
  el_R {p q} h a a' ha ha' e := by
    obtain ⟨_, e₂⟩ := e
    have r₁ := (elGluedCode (BasePreorder.lift K)).res_R (edgeU a ha) a.2
    have r₂ := (elGluedCode (BasePreorder.lift K)).res_R (edgeU a' ha') a'.2
    have r₃ := (elGluedCode (BasePreorder.lift K)).R_trans e₂ r₂
    have r₄ := Ty.R_div (elGluedCode (BasePreorder.lift K)) (edgeUU h) r₁ r₃
    exact (X.gluedCodeIso hX).to_R (h := h) trivial r₄
  el_code {p} x := by
    have r₀ : (levelTy (BasePreorder.lift K)).unlift.R (K.refl p)
        ((levelTp (BasePreorder.lift K)).unlift.map p ⟨(X.gluedCode hX).V ⟨p⟩ ⟨⟩,
          (X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨x⟩⟩) ((X.gluedCode hX).V ⟨p⟩ ⟨⟩) :=
      (Ty.sheafUniverse (unit (BasePreorder.lift K))).R_refl ⟨p⟩ ⟨⟩ ((X.gluedCode hX).V ⟨p⟩ ⟨⟩)
    have r₁ := (elGluedCode (BasePreorder.lift K)).res_R
      (edgeU (⟨(X.gluedCode hX).V ⟨p⟩ ⟨⟩, (X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨x⟩⟩ :
        (levelTm (BasePreorder.lift K)).unlift.V p) r₀) ((X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨x⟩)
    have r₂ := (elGluedCode (BasePreorder.lift K)).R_func r₁
      ((elGluedCode (BasePreorder.lift K)).R_refl ⟨p⟩ ⟨⟨⟩, (X.gluedCode hX).V ⟨p⟩ ⟨⟩⟩
        ((X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨x⟩))
    have r₃ : X.R (K.refl p) ((X.gluedCodeIso hX).to ⟨p⟩ ⟨⟩ (castU
        (⟨(X.gluedCode hX).V ⟨p⟩ ⟨⟩, (X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨x⟩⟩ :
          (levelTm (BasePreorder.lift K)).unlift.V p) r₀)).down
        ((X.gluedCodeIso hX).to ⟨p⟩ ⟨⟩ ((X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨x⟩)).down :=
      (X.gluedCodeIso hX).to_R (h := (BasePreorder.lift K).refl ⟨p⟩) trivial r₂
    have r₄ := (X.gluedCodeIso hX).to_inv ⟨p⟩ ⟨⟩ ⟨x⟩
    refine X.R_trans (h := K.refl p) (h' := K.refl p) ?_ r₄
    exact r₃
  code_el {p} a ha := by
    have r₁ := (elGluedCode (BasePreorder.lift K)).res_R (edgeU a ha) a.2
    have r₂ := (X.gluedCodeIso hX).inv_to ⟨p⟩ ⟨⟩ (castU a ha)
    have r₃ := (elGluedCode (BasePreorder.lift K)).R_trans (h := (BasePreorder.lift K).refl ⟨p⟩)
      (r₁ := (ctxU₁ K).R_refl ⟨p⟩ ⟨⟨⟩, (X.gluedCode hX).V ⟨p⟩ ⟨⟩⟩) r₂
      ((elGluedCode (BasePreorder.lift K)).R_symm r₁)
    refine Exists.intro (p := fun s => (elGluedCode (BasePreorder.lift K)).R ⟨trivial, s⟩
      ((X.gluedCodeIso hX).inv ⟨p⟩ ⟨⟩ ⟨((X.gluedCodeIso hX).to ⟨p⟩ ⟨⟩ (castU a ha)).down⟩) a.2)
      ((levelTy (BasePreorder.lift K)).unlift.R_symm ha) ?_
    exact r₃

end Classify

/-- **The universe of level `u` classifies the glued codes of level `u`.** -/
noncomputable def levelUniverse (K : BasePreorder.{u + 1}) [Topology K] :
    UniverseStructure (levelTp K) (levelTp (BasePreorder.lift K)).unlift :=
  universeOf.{u + 1} (hX := Ty.IsSheaf.toSetoidPresheaf Ty.IsSheaf.sheafUniverse) K (levelTp K)

/-- **`Ω_J` is classified by a universe of glued codes of `Type`-level**: the propositions as a
code of the next level. -/
noncomputable def omegaUniverse (K : BasePreorder.{u}) [Topology K] :
    UniverseStructure (omegaTp K) (levelTp (BasePreorder.lift K)).unlift :=
  universeOf (hX := omegaClosed_sheaf) K (omegaTp K)

/-! ## Universes over the lifted stages, read over the stages -/

section UnlifUniv

universe w₀ w₁

variable {K : BasePreorder.{u}} {Ty₀ Tm₀ : SetoidPresheaf.{u + 1, w₀} (BasePreorder.lift K)} {tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀}
  {Ty₁ Tm₁ : SetoidPresheaf.{u + 1, w₁} (BasePreorder.lift K)} {tp₁ : SetoidPresheaf.Hom Tm₁ Ty₁}

/-- **A universe over the lifted stages is one over the stages.** -/
def UniverseStructure.unlift (V : UniverseStructure tp₀ tp₁) : UniverseStructure tp₀.unlift tp₁.unlift where
  U p := V.U ⟨p⟩
  U_R h := V.U_R h
  code := V.code.unlift
  tp_code A := V.tp_code A
  el a ha := V.el a ha
  el_R h a a' ha ha' e := V.el_R h a a' ha ha' e
  el_code A := V.el_code A
  code_el a ha := V.code_el a ha

end UnlifUniv

/-! ## The universes of the sheaf model over `K : BasePreorder.{0}` -/

section Tower

variable (K : BasePreorder.{0}) [Topology K]

/-- `U_0`: the propositions as a code of level `1`. -/
noncomputable def sheafUniv₀ : UniverseStructure (omegaTp K) (gluedLevel₁.{c} K).tp := omegaUniverse K

/-- `U_1`. -/
noncomputable def sheafUniv₁ : UniverseStructure (gluedLevel₁.{c} K).tp (gluedLevel₂.{c} K).tp :=
  (levelUniverse (BasePreorder.lift K)).unlift

/-- `U_2`. -/
noncomputable def sheafUniv₂ : UniverseStructure (gluedLevel₂.{c} K).tp (gluedLevel₃.{c} K).tp :=
  (levelUniverse (BasePreorder.lift (BasePreorder.lift K))).unlift.unlift

/-- `U_3`. -/
noncomputable def sheafUniv₃ : UniverseStructure (gluedLevel₃.{c} K).tp (gluedLevel₄.{c} K).tp :=
  (levelUniverse (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K)))).unlift.unlift.unlift

/-- `U_4`. -/
noncomputable def sheafUniv₄ : UniverseStructure (gluedLevel₄.{c} K).tp (gluedLevel₅.{c} K).tp :=
  (levelUniverse (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))).unlift.unlift.unlift.unlift

end Tower

/-- **Six levels with universes**: `SheafTowerCore` with the universes `U_ℓ` classifying the level `ℓ`, for `ℓ < 5`. -/
structure SheafTowerUniv (K : BasePreorder.{0}) [Topology K] extends SheafTowerCore.{c} K where
  univ0 : UniverseStructure M0.tp M1.tp
  univ1 : UniverseStructure M1.tp M2.tp
  univ2 : UniverseStructure M2.tp M3.tp
  univ3 : UniverseStructure M3.tp M4.tp
  univ4 : UniverseStructure M4.tp M5.tp

/-- **The levels of the sheaf model, with universes**: `Ω_J`, the glued sheaf codes of levels `1` to `5`, the
universes, the impredicative `Π` into propositions and equality at every level. -/
noncomputable def sheafTowerUniv (K : BasePreorder.{0}) [Topology K] : SheafTowerUniv.{c} K where
  toSheafTowerCore := sheafTowerCore K
  univ0 := sheafUniv₀ K
  univ1 := sheafUniv₁ K
  univ2 := sheafUniv₂ K
  univ3 := sheafUniv₃ K
  univ4 := sheafUniv₄ K

end SheafModel
