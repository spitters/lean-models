/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GluedCase

/-!
# Sums of small sheaves

`levelSum`: the level of the small sheaves has sums. The sum of two sheaves is the sheafification of their disjoint union.
-/

set_option autoImplicit false

namespace SheafModel

universe u

open Sheaf

variable {K₀ : BasePreorder.{u}} [Topology K₀] {Goal : Prop} (hJ : Topology.PointedCollapsing K₀ Goal)

/-- The left injection at a stage. -/
noncomputable def levelInl {p : (BasePreorder.lift K₀).P} (A B : (levelTy (BasePreorder.lift K₀)).V p)
    (a : (levelTm (BasePreorder.lift K₀)).V p)
    (ha : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a) A) :
    (levelTm (BasePreorder.lift K₀)).V p :=
  ⟨levelSumTy A B, gluedInl hJ (Γ := unit (BasePreorder.lift K₀)) (γ := ⟨⟩) ⟨A, B⟩ (moveEl a ha)⟩

/-- The right injection at a stage. -/
noncomputable def levelInr {p : (BasePreorder.lift K₀).P} (A B : (levelTy (BasePreorder.lift K₀)).V p)
    (b : (levelTm (BasePreorder.lift K₀)).V p)
    (hb : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p b) B) :
    (levelTm (BasePreorder.lift K₀)).V p :=
  ⟨levelSumTy A B, gluedInr hJ (Γ := unit (BasePreorder.lift K₀)) (γ := ⟨⟩) ⟨A, B⟩ (moveEl b hb)⟩

/-- `levelInl` respects the relations. -/
theorem levelInl_R {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    {A B : (levelTy (BasePreorder.lift K₀)).V p} {A' B' : (levelTy (BasePreorder.lift K₀)).V q}
    {a : (levelTm (BasePreorder.lift K₀)).V p} {a' : (levelTm (BasePreorder.lift K₀)).V q}
    (ha : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a) A)
    (ha' : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl q) ((levelTp (BasePreorder.lift K₀)).map q a') A')
    (eA : (levelTy (BasePreorder.lift K₀)).R h A A') (eB : (levelTy (BasePreorder.lift K₀)).R h B B')
    (ea : (levelTm (BasePreorder.lift K₀)).R h a a') :
    (levelTm (BasePreorder.lift K₀)).R h (levelInl hJ A B a ha) (levelInl hJ A' B' a' ha') :=
  ⟨levelSumTy_R h eA eB, gluedInl_R hJ (Γ := unit (BasePreorder.lift K₀)) (h := h) (γ := ⟨⟩) (γ' := ⟨⟩)
    trivial (x := ⟨A, B⟩) (x' := ⟨A', B'⟩) ⟨eA, eB⟩ (moveEl_R ha ha' eA ea)⟩

/-- `levelInr` respects the relations. -/
theorem levelInr_R {p q : (BasePreorder.lift K₀).P} (h : (BasePreorder.lift K₀).le q p)
    {A B : (levelTy (BasePreorder.lift K₀)).V p} {A' B' : (levelTy (BasePreorder.lift K₀)).V q}
    {b : (levelTm (BasePreorder.lift K₀)).V p} {b' : (levelTm (BasePreorder.lift K₀)).V q}
    (hb : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p b) B)
    (hb' : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl q) ((levelTp (BasePreorder.lift K₀)).map q b') B')
    (eA : (levelTy (BasePreorder.lift K₀)).R h A A') (eB : (levelTy (BasePreorder.lift K₀)).R h B B')
    (eb : (levelTm (BasePreorder.lift K₀)).R h b b') :
    (levelTm (BasePreorder.lift K₀)).R h (levelInr hJ A B b hb) (levelInr hJ A' B' b' hb') :=
  ⟨levelSumTy_R h eA eB, gluedInr_R hJ (Γ := unit (BasePreorder.lift K₀)) (h := h) (γ := ⟨⟩) (γ' := ⟨⟩)
    trivial (x := ⟨A, B⟩) (x' := ⟨A', B'⟩) ⟨eA, eB⟩ (moveEl_R hb hb' eB eb)⟩

include hJ in
/-- The injections are disjoint, at related pairs of codes. -/
theorem levelInl_inr {p : (BasePreorder.lift K₀).P} {A B A' B' : (levelTy (BasePreorder.lift K₀)).V p}
    {a b : (levelTm (BasePreorder.lift K₀)).V p}
    (ha : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a) A)
    (hb : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p b) B')
    (eA : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) A A')
    (eB : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) B B') :
    (levelTm (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) (levelInl hJ A B a ha)
      (levelInr hJ A' B' b hb) → Goal := by
  rintro ⟨_, e₂⟩
  have m := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, B'⟩) (γ' := ⟨⟨⟩, B⟩) ⟨(trivial : True), (levelTy (BasePreorder.lift K₀)).R_symm eB⟩
    (moveEl b hb)
  have g := gluedInr_R hJ (Γ := unit (BasePreorder.lift K₀)) (h := (BasePreorder.lift K₀).refl p) (γ := ⟨⟩)
    (γ' := ⟨⟩) trivial (x := ⟨A', B'⟩) (x' := ⟨A, B⟩)
    ⟨(levelTy (BasePreorder.lift K₀)).R_symm eA, (levelTy (BasePreorder.lift K₀)).R_symm eB⟩ m
  exact gluedInl_inr hJ (Γ := unit (BasePreorder.lift K₀)) (γ := ⟨⟩) ⟨A, B⟩ _ _
    ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans e₂ g)

/-- The left injection is injective, at related pairs of codes. -/
theorem levelInl_inj {p : (BasePreorder.lift K₀).P} {A B A' B' : (levelTy (BasePreorder.lift K₀)).V p}
    {a a' : (levelTm (BasePreorder.lift K₀)).V p}
    (ha : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a) A)
    (ha' : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a') A')
    (eA : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) A A')
    (eB : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) B B')
    (e : (levelTm (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) (levelInl hJ A B a ha)
      (levelInl hJ A' B' a' ha')) :
    (levelTm (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) a a' := by
  obtain ⟨_, e₂⟩ := e
  have m := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, A'⟩) (γ' := ⟨⟨⟩, A⟩) ⟨(trivial : True), (levelTy (BasePreorder.lift K₀)).R_symm eA⟩
    (moveEl a' ha')
  have g := gluedInl_R hJ (Γ := unit (BasePreorder.lift K₀)) (h := (BasePreorder.lift K₀).refl p) (γ := ⟨⟩)
    (γ' := ⟨⟩) trivial (x := ⟨A', B'⟩) (x' := ⟨A, B⟩)
    ⟨(levelTy (BasePreorder.lift K₀)).R_symm eA, (levelTy (BasePreorder.lift K₀)).R_symm eB⟩ m
  have i := gluedInl_inj hJ (Γ := unit (BasePreorder.lift K₀)) (γ := ⟨⟩) ⟨A, B⟩
    ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans e₂ g)
  have r₁ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, a.1⟩) (γ' := ⟨⟨⟩, A⟩) ⟨(trivial : True), ha⟩ a.2
  have r₂ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, a'.1⟩) (γ' := ⟨⟨⟩, A'⟩) ⟨(trivial : True), ha'⟩ a'.2
  exact ⟨(levelTy (BasePreorder.lift K₀)).R_trans ha
      ((levelTy (BasePreorder.lift K₀)).R_trans eA ((levelTy (BasePreorder.lift K₀)).R_symm ha')),
    (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans r₁
      ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans i
        ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans
          ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_symm m)
          ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_symm r₂)))⟩

/-- The right injection is injective, at related pairs of codes. -/
theorem levelInr_inj {p : (BasePreorder.lift K₀).P} {A B A' B' : (levelTy (BasePreorder.lift K₀)).V p}
    {a a' : (levelTm (BasePreorder.lift K₀)).V p}
    (ha : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a) B)
    (ha' : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p a') B')
    (eA : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) A A')
    (eB : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) B B')
    (e : (levelTm (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) (levelInr hJ A B a ha)
      (levelInr hJ A' B' a' ha')) :
    (levelTm (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) a a' := by
  obtain ⟨_, e₂⟩ := e
  have m := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, B'⟩) (γ' := ⟨⟨⟩, B⟩) ⟨(trivial : True), (levelTy (BasePreorder.lift K₀)).R_symm eB⟩
    (moveEl a' ha')
  have g := gluedInr_R hJ (Γ := unit (BasePreorder.lift K₀)) (h := (BasePreorder.lift K₀).refl p) (γ := ⟨⟩)
    (γ' := ⟨⟩) trivial (x := ⟨A', B'⟩) (x' := ⟨A, B⟩)
    ⟨(levelTy (BasePreorder.lift K₀)).R_symm eA, (levelTy (BasePreorder.lift K₀)).R_symm eB⟩ m
  have i := gluedInr_inj hJ (Γ := unit (BasePreorder.lift K₀)) (γ := ⟨⟩) ⟨A, B⟩
    ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans e₂ g)
  have r₁ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, a.1⟩) (γ' := ⟨⟨⟩, B⟩) ⟨(trivial : True), ha⟩ a.2
  have r₂ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R (h := (BasePreorder.lift K₀).refl p)
    (γ := ⟨⟨⟩, a'.1⟩) (γ' := ⟨⟨⟩, B'⟩) ⟨(trivial : True), ha'⟩ a'.2
  exact ⟨(levelTy (BasePreorder.lift K₀)).R_trans ha
      ((levelTy (BasePreorder.lift K₀)).R_trans eB ((levelTy (BasePreorder.lift K₀)).R_symm ha')),
    (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans r₁
      ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans i
        ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans
          ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_symm m)
          ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_symm r₂)))⟩

/-- **The local case analysis of an element of a sum of glued codes, at the level.** -/
noncomputable def levelCase {p : (BasePreorder.lift K₀).P} (A B : (levelTy (BasePreorder.lift K₀)).V p)
    (s : (levelTm (BasePreorder.lift K₀)).V p)
    (hs : (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl p) ((levelTp (BasePreorder.lift K₀)).map p s)
      (levelSumTy A B)) :
    (C : Cover (BasePreorder.lift K₀) p) × ((q : (BasePreorder.lift K₀).P) → (h : (BasePreorder.lift K₀).le q p) → C.C q h →
      PSum {a : {a : (levelTm (BasePreorder.lift K₀)).V q // (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl q)
            ((levelTp (BasePreorder.lift K₀)).map q a) ((levelTy (BasePreorder.lift K₀)).res h A)} //
          (levelTm (BasePreorder.lift K₀)).R h s (levelInl hJ ((levelTy (BasePreorder.lift K₀)).res h A)
            ((levelTy (BasePreorder.lift K₀)).res h B) a.1 a.2)}
        {b : {b : (levelTm (BasePreorder.lift K₀)).V q // (levelTy (BasePreorder.lift K₀)).R ((BasePreorder.lift K₀).refl q)
            ((levelTp (BasePreorder.lift K₀)).map q b) ((levelTy (BasePreorder.lift K₀)).res h B)} //
          (levelTm (BasePreorder.lift K₀)).R h s (levelInr hJ ((levelTy (BasePreorder.lift K₀)).res h A)
            ((levelTy (BasePreorder.lift K₀)).res h B) b.1 b.2)}) :=
  let G := gluedCase hJ (Γ := unit (BasePreorder.lift K₀)) (γ := ⟨⟩) ⟨A, B⟩ (moveEl s hs)
  ⟨G.1, fun q h m => match G.2 q h m with
    | PSum.inl ⟨z, ez⟩ => PSum.inl ⟨caseEl₁ h A B z, by
        have r₀ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R
          (h := (BasePreorder.lift K₀).refl p) (γ := ⟨⟨⟩, s.1⟩) (γ' := ⟨⟨⟩, levelSumTy A B⟩)
          ⟨(trivial : True), hs⟩ s.2
        have r₁ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R
          (h := (BasePreorder.lift K₀).refl q) (γ := ⟨⟨⟩, (levelTy (BasePreorder.lift K₀)).res h A⟩)
          (γ' := ⟨⟨⟩, (levelTy (BasePreorder.lift K₀)).res h A⟩)
          ⟨(trivial : True), (levelTy (BasePreorder.lift K₀)).R_refl q _⟩ z
        have g := gluedInl_R hJ (Γ := unit (BasePreorder.lift K₀)) (h := (BasePreorder.lift K₀).refl q)
          (γ := ⟨⟩) (γ' := ⟨⟩) trivial
          (x := ⟨(levelTy (BasePreorder.lift K₀)).res h A, (levelTy (BasePreorder.lift K₀)).res h B⟩)
          (x' := ⟨(levelTy (BasePreorder.lift K₀)).res h A, (levelTy (BasePreorder.lift K₀)).res h B⟩)
          ⟨(levelTy (BasePreorder.lift K₀)).R_refl q _, (levelTy (BasePreorder.lift K₀)).R_refl q _⟩ r₁
        exact ⟨(levelTy (BasePreorder.lift K₀)).R_trans hs (levelSumTy_R h
            ((levelTy (BasePreorder.lift K₀)).res_R h A) ((levelTy (BasePreorder.lift K₀)).res_R h B)),
          (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans r₀
            ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans ez g)⟩⟩
    | PSum.inr ⟨z, ez⟩ => PSum.inr ⟨caseEl₂ h A B z, by
        have r₀ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R
          (h := (BasePreorder.lift K₀).refl p) (γ := ⟨⟨⟩, s.1⟩) (γ' := ⟨⟨⟩, levelSumTy A B⟩)
          ⟨(trivial : True), hs⟩ s.2
        have r₁ := (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).res_R
          (h := (BasePreorder.lift K₀).refl q) (γ := ⟨⟨⟩, (levelTy (BasePreorder.lift K₀)).res h B⟩)
          (γ' := ⟨⟨⟩, (levelTy (BasePreorder.lift K₀)).res h B⟩)
          ⟨(trivial : True), (levelTy (BasePreorder.lift K₀)).R_refl q _⟩ z
        have g := gluedInr_R hJ (Γ := unit (BasePreorder.lift K₀)) (h := (BasePreorder.lift K₀).refl q)
          (γ := ⟨⟩) (γ' := ⟨⟩) trivial
          (x := ⟨(levelTy (BasePreorder.lift K₀)).res h A, (levelTy (BasePreorder.lift K₀)).res h B⟩)
          (x' := ⟨(levelTy (BasePreorder.lift K₀)).res h A, (levelTy (BasePreorder.lift K₀)).res h B⟩)
          ⟨(levelTy (BasePreorder.lift K₀)).R_refl q _, (levelTy (BasePreorder.lift K₀)).R_refl q _⟩ r₁
        exact ⟨(levelTy (BasePreorder.lift K₀)).R_trans hs (levelSumTy_R h
            ((levelTy (BasePreorder.lift K₀)).res_R h A) ((levelTy (BasePreorder.lift K₀)).res_R h B)),
          (Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans r₀
            ((Ty.sheafDep (ElGeneric (unit (BasePreorder.lift K₀)))).R_trans ez g)⟩⟩⟩

/-- **Sums on the level of glued codes over `BasePreorder.lift K₀`**, for a topology whose dense sieves
are ¬¬-inhabited. -/
noncomputable def levelSum : SumStructure Goal (levelTp (BasePreorder.lift K₀)) where
  Sum A B := levelSumTy A B
  Sum_R h := fun eA eB => levelSumTy_R h eA eB
  inl A B a ha := levelInl hJ A B a ha
  inr A B b hb := levelInr hJ A B b hb
  tp_inl {p} _ _ _ _ := (levelTy (BasePreorder.lift K₀)).R_refl p _
  tp_inr {p} _ _ _ _ := (levelTy (BasePreorder.lift K₀)).R_refl p _
  inl_R h := fun ha ha' eA eB ea => levelInl_R hJ h ha ha' eA eB ea
  inr_R h := fun hb hb' eA eB eb => levelInr_R hJ h hb hb' eA eB eb
  inl_inj ha ha' eA eB e := levelInl_inj hJ ha ha' eA eB e
  inr_inj hb hb' eA eB e := levelInr_inj hJ hb hb' eA eB e
  inl_inr ha hb eA eB := levelInl_inr hJ ha hb eA eB
  case A B s hs := levelCase hJ A B s hs

end SheafModel
