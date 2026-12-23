/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FibreMapUnit
import SheafModel.RelatedElements

/-!
# Transport of a term between related glued codes

`moveEl` moves a term over a glued code to the decoding of a related code. `levelSumTy` is the sum of two types of a level.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K₀ : BasePreorder.{u}} [Topology K₀]

/-- The element of a glued code moved over a related glued code. -/
noncomputable def moveEl {p : (BasePreorder.lift K₀).P} (a : (levelTm (BasePreorder.lift K₀)).V p)
    {A : (levelTy (BasePreorder.lift K₀)).V p}
    (ha : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a) A) :
    (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).V p ⟨⟨⟩, A⟩ :=
  (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res (h := (BasePreorder.lift K₀).refl p) (γ := ⟨⟨⟩, a.1⟩)
    (γ' := ⟨⟨⟩, A⟩) ⟨(trivial : True), ha⟩ a.2

/-- `moveEl` respects the relations. -/
theorem moveEl_R {p q : (BasePreorder.lift K₀).P} {h : (BasePreorder.lift K₀).le q p}
    {a : (levelTm (BasePreorder.lift K₀)).V p} {a' : (levelTm (BasePreorder.lift K₀)).V q}
    {A : (levelTy (BasePreorder.lift K₀)).V p} {A' : (levelTy (BasePreorder.lift K₀)).V q}
    (ha : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a) A)
    (ha' : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl q) ((levelTp (BasePreorder.lift K₀)).map q a') A')
    (eA : (levelTy (BasePreorder.lift K₀)).R h A A') (ea : (levelTm (BasePreorder.lift K₀)).R h a a') :
    (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R (h := h) (γ := ⟨⟨⟩, A⟩) (γ' := ⟨⟨⟩, A'⟩)
      ⟨(trivial : True), eA⟩ (moveEl a ha) (moveEl a' ha') := by
  obtain ⟨_, ee⟩ := ea
  have r₁ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, a.1⟩) (γ' := ⟨⟨⟩, A⟩) ⟨(trivial : True), ha⟩ a.2
  have r₂ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl q)
    (γ := ⟨⟨⟩, a'.1⟩) (γ' := ⟨⟨⟩, A'⟩) ⟨(trivial : True), ha'⟩ a'.2
  exact (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans
    ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_symm r₁)
    ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans ee r₂)

/-- The sum of two glued codes at a stage. -/
noncomputable def levelSumTy {p : (BasePreorder.lift K₀).P} (A B : (levelTy (BasePreorder.lift K₀)).V p) :
    (levelTy (BasePreorder.lift K₀)).V p :=
  gluedSum (Γ := unit (BasePreorder.lift K₀)) (γ := ⟨⟩) ⟨A, B⟩

/-- `levelSumTy` respects the relations. -/
theorem levelSumTy_R {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    {A B : (levelTy (BasePreorder.lift K₀)).V p} {A' B' : (levelTy (BasePreorder.lift K₀)).V q}
    (eA : (levelTy (BasePreorder.lift K₀)).R h A A') (eB : (levelTy (BasePreorder.lift K₀)).R h B B') :
    (levelTy (BasePreorder.lift K₀)).R h (levelSumTy A B) (levelSumTy A' B') :=
  gluedSum_R (Γ := unit (BasePreorder.lift K₀)) (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial ⟨eA, eB⟩

/-- The element of the restricted first code at a member of the case analysis, as an element of
the level. -/
noncomputable def caseEl₁ {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    (A B : (levelTy (BasePreorder.lift K₀)).V p)
    (z : (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).V q ⟨(unit (BasePreorder.lift K₀)).res h ⟨⟩,
      ((Ty.prod (Ty.sheafUniverse (unit (BasePreorder.lift K₀))) (Ty.sheafUniverse (unit (BasePreorder.lift K₀)))).res
        ((unit (BasePreorder.lift K₀)).res_R h ⟨⟩) ⟨A, B⟩).1⟩) :
    {a : (levelTm (BasePreorder.lift K₀)).V q // (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl q)
      ((levelTp (BasePreorder.lift K₀)).map q a) ((levelTy (BasePreorder.lift K₀)).res h A)} :=
  ⟨⟨(levelTy (BasePreorder.lift K₀)).res h A, z⟩, (levelTy (BasePreorder.lift K₀)).R_refl q _⟩

/-- The element of the restricted second code at a member of the case analysis. -/
noncomputable def caseEl₂ {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    (A B : (levelTy (BasePreorder.lift K₀)).V p)
    (z : (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).V q ⟨(unit (BasePreorder.lift K₀)).res h ⟨⟩,
      ((Ty.prod (Ty.sheafUniverse (unit (BasePreorder.lift K₀))) (Ty.sheafUniverse (unit (BasePreorder.lift K₀)))).res
        ((unit (BasePreorder.lift K₀)).res_R h ⟨⟩) ⟨A, B⟩).2⟩) :
    {b : (levelTm (BasePreorder.lift K₀)).V q // (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl q)
      ((levelTp (BasePreorder.lift K₀)).map q b) ((levelTy (BasePreorder.lift K₀)).res h B)} :=
  ⟨⟨(levelTy (BasePreorder.lift K₀)).res h B, z⟩, (levelTy (BasePreorder.lift K₀)).R_refl q _⟩

end SheafModel
