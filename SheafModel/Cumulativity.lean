/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FibreCode
import SheafModel.PointwiseCounit

/-!
# Cumulativity

`liftOf`: every type of a level of sheaves is a type of the next level, with isomorphic terms. The lift of a type `A` is the glued
code of its fibre; the lift of a term is given by the inverse of the pointwise counit. `sheafLift₀`, …, `sheafLift₄` are the five
lifts of the model, collected in `sheafTowerLift`.
-/

set_option autoImplicit false

namespace SheafModel

universe u c

open Sheaf

section Lift

variable {K : BasePreorder.{u}} [Topology K] {Ty₀ Tm₀ : SetoidPresheaf.{u, u} K} (tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀)
  (hTm : Tm₀.IsSheaf) (hTy : Ty₀.IsSheaf)

/-- The context point of a type. -/
abbrev pointTy {p : K.P} (A : Ty₀.V p) : (ctxTy₀ Ty₀).V (⟨p⟩ : (BasePreorder.lift K).P) := ⟨⟨⟩, ⟨A⟩⟩

/-- The fibre code of a type, with descent data. -/
noncomputable abbrev liftGluedCode {p : K.P} (A : Ty₀.V p) :
    (Ty.descentUniverse (unit (BasePreorder.lift K))).V ⟨p⟩ ⟨⟩ :=
  (liftDescentCode tp₀ hTm hTy).V ⟨p⟩ (pointTy A)

omit [Topology K] in
/-- The context points of related types are related. -/
theorem pointTy_R {p q : K.P} {h : K.le q p} {A : Ty₀.V p} {A' : Ty₀.V q} (e : Ty₀.R h A A') :
    (ctxTy₀ Ty₀).R (p := ⟨p⟩) (q := ⟨q⟩) h (pointTy A) (pointTy A') :=
  ⟨trivial, e⟩

/-- The generic decoding of codes with descent data, and its first plus construction. -/
noncomputable abbrev elB₀ (K : BasePreorder.{u}) [Topology K] :
    Ty (ext (unit (BasePreorder.lift K)) (Ty.descentUniverse (unit (BasePreorder.lift K)))) :=
  ElGeneric (unit (BasePreorder.lift K))

noncomputable abbrev elB₁ (K : BasePreorder.{u}) [Topology K] :
    Ty (ext (unit (BasePreorder.lift K)) (Ty.plus (Ty.descentUniverse (unit (BasePreorder.lift K))))) :=
  Ty.plusDep (elB₀ K)

/-- Its sheaf condition. -/
noncomputable abbrev elB₁_sheaf (K : BasePreorder.{u}) [Topology K] : (elB₁ K).IsSheaf :=
  Ty.IsSheaf.plusDep (elB₀ K) Ty.IsSheaf.elGeneric.separated

example (K : BasePreorder.{u}) [Topology K] : elGluedCode (BasePreorder.lift K) = Ty.plusDep (elB₁ K) := rfl

include tp₀ hTm hTy

/-- The fibre codes of related types are related. -/
theorem liftGluedCode_R {p q : K.P} {h : K.le q p} {A : Ty₀.V p} {A' : Ty₀.V q} (e : Ty₀.R h A A') :
    (Ty.descentUniverse (unit (BasePreorder.lift K))).R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial
      (liftGluedCode tp₀ hTm hTy A) (liftGluedCode tp₀ hTm hTy A') :=
  (liftDescentCode tp₀ hTm hTy).R (pointTy_R e)

/-- Their units are related. -/
theorem liftPlusCode_R {p q : K.P} {h : K.le q p} {A : Ty₀.V p} {A' : Ty₀.V q} (e : Ty₀.R h A A') :
    (Ty.plus (Ty.descentUniverse (unit (BasePreorder.lift K)))).R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial
      (plusUnit _ (liftGluedCode tp₀ hTm hTy A)) (plusUnit _ (liftGluedCode tp₀ hTm hTy A')) :=
  plusUnit_R (A := Ty.descentUniverse (unit (BasePreorder.lift K))) (r := trivial) (liftGluedCode_R tp₀ hTm hTy e)

/-- The glued fibre codes of related types are related. -/
theorem liftTy_R {p q : K.P} {h : K.le q p} {A : Ty₀.V p} {A' : Ty₀.V q} (e : Ty₀.R h A A') :
    (Ty.sheafUniverse (unit (BasePreorder.lift K))).R (h := h) (γ := ⟨⟩) (γ' := ⟨⟩) trivial
      (plusUnit _ (plusUnit _ (liftGluedCode tp₀ hTm hTy A)))
      (plusUnit _ (plusUnit _ (liftGluedCode tp₀ hTm hTy A'))) :=
  plusUnit_R (A := Ty.plus (Ty.descentUniverse (unit (BasePreorder.lift K)))) (r := trivial) (liftPlusCode_R tp₀ hTm hTy e)

/-- **The lift of types**: the glued code of the fibre code. -/
noncomputable def liftTyOf : SetoidPresheaf.Hom Ty₀ (levelTy (BasePreorder.lift K)).unlift where
  map _ A := plusUnit _ (plusUnit _ (liftGluedCode tp₀ hTm hTy A))
  rel {_ _ _ _ _} e := liftTy_R tp₀ hTm hTy e

/-- The element of the decoding of the lift of `tp₀ a` given by `a`. -/
noncomputable def liftEl {p : K.P} (a : Tm₀.V p) :
    (elGluedCode (BasePreorder.lift K)).V ⟨p⟩ ⟨⟨⟩, (liftTyOf tp₀ hTm hTy).map p (tp₀.map p a)⟩ :=
  pointCounitInv (B := elB₁ K) (plusUnit _ (liftGluedCode tp₀ hTm hTy (tp₀.map p a)))
    (pointCounitInv (B := elB₀ K) (liftGluedCode tp₀ hTm hTy (tp₀.map p a))
      ((fiberIso tp₀).to ⟨p⟩ (pointTy (tp₀.map p a)) ⟨⟨a, Ty₀.R_refl p _⟩⟩))

/-- **The lift of elements.** -/
noncomputable def liftTmOf : SetoidPresheaf.Hom Tm₀ (levelTm (BasePreorder.lift K)).unlift where
  map p a := ⟨(liftTyOf tp₀ hTm hTy).map p (tp₀.map p a), liftEl tp₀ hTm hTy a⟩
  rel {p q _ _ _} e :=
    ⟨(liftTyOf tp₀ hTm hTy).rel (tp₀.rel e),
      pointCounit_inv_R (B := elB₁ K) (p := (⟨p⟩ : (BasePreorder.lift K).P)) (q := ⟨q⟩) trivial (liftPlusCode_R tp₀ hTm
          hTy (tp₀.rel e))
        (pointCounit_inv_R (B := elB₀ K) (p := (⟨p⟩ : (BasePreorder.lift K).P)) (q := ⟨q⟩) trivial (liftGluedCode_R tp₀
            hTm hTy (tp₀.rel e))
          ((fiberIso tp₀).to_R (pointTy_R (tp₀.rel e)) (x := ⟨⟨_, Ty₀.R_refl _ _⟩⟩)
            (y := ⟨⟨_, Ty₀.R_refl _ _⟩⟩) e))⟩

/-- The cast of an element over a code related to the lift of `A` to the decoding of that lift. -/
noncomputable abbrev castLift {p : K.P} (A : Ty₀.V p) (b : (levelTm (BasePreorder.lift K)).unlift.V p)
    (hb : (levelTy (BasePreorder.lift K)).unlift.R (K.refl p) ((levelTp (BasePreorder.lift K)).unlift.map p b)
      ((liftTyOf tp₀ hTm hTy).map p A)) :
    (elGluedCode (BasePreorder.lift K)).V ⟨p⟩ ⟨⟨⟩, (liftTyOf tp₀ hTm hTy).map p A⟩ :=
  (elGluedCode (BasePreorder.lift K)).res (h := (BasePreorder.lift K).refl ⟨p⟩) (γ := ⟨⟨⟩, b.1⟩)
    (γ' := ⟨⟨⟩, (liftTyOf tp₀ hTm hTy).map p A⟩) ⟨trivial, hb⟩ b.2

/-- **The element of the fibre under an element over the lift of `A`**: the pointwise counit,
twice, after the cast. -/
noncomputable def liftDown {p : K.P} (A : Ty₀.V p) (b : (levelTm (BasePreorder.lift K)).unlift.V p)
    (hb : (levelTy (BasePreorder.lift K)).unlift.R (K.refl p) ((levelTp (BasePreorder.lift K)).unlift.map p b)
      ((liftTyOf tp₀ hTm hTy).map p A)) :
    (fiberTy tp₀).V ⟨p⟩ (pointTy A) :=
  (fiberIso tp₀).inv ⟨p⟩ (pointTy A)
    (pointCounitTo (B := elB₀ K) (liftGluedCode tp₀ hTm hTy A) Ty.IsSheaf.elGeneric
      (pointCounitTo (B := elB₁ K) (plusUnit _ (liftGluedCode tp₀ hTm hTy A)) (elB₁_sheaf K)
        (castLift tp₀ hTm hTy A b hb)))

/-- **Cumulativity of a sheaf level into the glued codes of the next level.** -/
noncomputable def liftOf : LiftStructure tp₀ (levelTp (BasePreorder.lift K)).unlift where
  liftTy := liftTyOf tp₀ hTm hTy
  liftTm := liftTmOf tp₀ hTm hTy
  comm p _ := (levelTy (BasePreorder.lift K)).unlift.R_refl p _
  down A b hb := (liftDown tp₀ hTm hTy A b hb).down.1
  down_tp A b hb := (liftDown tp₀ hTm hTy A b hb).down.2
  lift_down {p} A b hb := by
    have hd := (liftDown tp₀ hTm hTy A b hb).down.2
    have eX : (Ty.descentUniverse (unit (BasePreorder.lift K))).R (h := (BasePreorder.lift K).refl ⟨p⟩) trivial
        (liftGluedCode tp₀ hTm hTy (tp₀.map p (liftDown tp₀ hTm hTy A b hb).down.1))
        (liftGluedCode tp₀ hTm hTy A) :=
      liftGluedCode_R tp₀ hTm hTy hd
    have t1 := (fiberIso tp₀).to_R (pointTy_R hd)
      (x := ⟨⟨(liftDown tp₀ hTm hTy A b hb).down.1, Ty₀.R_refl p _⟩⟩)
      (y := liftDown tp₀ hTm hTy A b hb) (Tm₀.R_refl p _)
    have t2 := (fiberIso tp₀).to_inv ⟨p⟩ (pointTy A)
      (pointCounitTo (B := elB₀ K) (liftGluedCode tp₀ hTm hTy A) Ty.IsSheaf.elGeneric
        (pointCounitTo (B := elB₁ K) (plusUnit _ (liftGluedCode tp₀ hTm hTy A)) (elB₁_sheaf K)
          (castLift tp₀ hTm hTy A b hb)))
    have t3 := (ElCode (liftCodeTm tp₀)).R_trans t1 t2
    have t4 := pointCounit_inv_R (B := elB₀ K) trivial eX t3
    have t5 := pointCounit_inv_to (B := elB₀ K) (liftGluedCode tp₀ hTm hTy A) Ty.IsSheaf.elGeneric
      (pointCounitTo (B := elB₁ K) (plusUnit _ (liftGluedCode tp₀ hTm hTy A)) (elB₁_sheaf K)
        (castLift tp₀ hTm hTy A b hb))
    have t4' : (elB₁ K).R (h := (BasePreorder.lift K).refl ⟨p⟩)
        (edge (Γ := unit _) trivial (plusUnit_R (A := Ty.descentUniverse (unit (BasePreorder.lift K))) (r := trivial)
            eX))
        _ _ := t4
    have t5' : (elB₁ K).R (h := (BasePreorder.lift K).refl ⟨p⟩)
        (edge (Γ := unit _) trivial
          ((Ty.plus (Ty.descentUniverse (unit (BasePreorder.lift K)))).R_refl ⟨p⟩ ⟨⟩ (plusUnit _ (liftGluedCode tp₀ hTm hTy
              A))))
        _ _ := t5
    have t6 := (elB₁ K).R_trans t4' t5'
    have t7 := pointCounit_inv_R (B := elB₁ K) trivial
      (plusUnit_R (A := Ty.descentUniverse (unit (BasePreorder.lift K))) (r := trivial) eX) t6
    have t8 := pointCounit_inv_to (B := elB₁ K) (plusUnit _ (liftGluedCode tp₀ hTm hTy A)) (elB₁_sheaf K)
      (castLift tp₀ hTm hTy A b hb)
    have t7' : (elGluedCode (BasePreorder.lift K)).R (h := (BasePreorder.lift K).refl ⟨p⟩)
        (edge (Γ := unit _) trivial (liftTy_R tp₀ hTm hTy hd)) _ _ := t7
    have t8' : (elGluedCode (BasePreorder.lift K)).R (h := (BasePreorder.lift K).refl ⟨p⟩)
        (edge (Γ := unit _) trivial ((Ty.sheafUniverse (unit (BasePreorder.lift K))).R_refl ⟨p⟩ ⟨⟩
          ((liftTyOf tp₀ hTm hTy).map p A))) _ _ := t8
    have t9 := (elGluedCode (BasePreorder.lift K)).R_trans t7' t8'
    have t10 := (elGluedCode (BasePreorder.lift K)).res_R (h := (BasePreorder.lift K).refl ⟨p⟩) (γ := ⟨⟨⟩, b.1⟩)
      (γ' := ⟨⟨⟩, (liftTyOf tp₀ hTm hTy).map p A⟩) ⟨trivial, hb⟩ b.2
    have hb' : (Ty.sheafUniverse (unit (BasePreorder.lift K))).R (h := (BasePreorder.lift K).refl ⟨p⟩) (γ := ⟨⟩) (γ' := ⟨⟩)
        trivial b.1 ((liftTyOf tp₀ hTm hTy).map p A) := hb
    exact ⟨(Ty.sheafUniverse (unit (BasePreorder.lift K))).R_trans (liftTy_R tp₀ hTm hTy hd)
      ((Ty.sheafUniverse (unit (BasePreorder.lift K))).R_symm hb'),
      (elGluedCode (BasePreorder.lift K)).R_trans t9 ((elGluedCode (BasePreorder.lift K)).R_symm t10)⟩
  down_lift {p} A a ha hb := by
    have eX : (Ty.descentUniverse (unit (BasePreorder.lift K))).R (h := (BasePreorder.lift K).refl ⟨p⟩) trivial
        (liftGluedCode tp₀ hTm hTy (tp₀.map p a)) (liftGluedCode tp₀ hTm hTy A) :=
      liftGluedCode_R tp₀ hTm hTy ha
    have s1 : PlusDepR (elB₁ K) (Γ := unit _) (h := (BasePreorder.lift K).refl ⟨p⟩) trivial
        ((liftTmOf tp₀ hTm hTy).map p a).2 (castLift tp₀ hTm hTy A _ hb) :=
      (elGluedCode (BasePreorder.lift K)).res_R (h := (BasePreorder.lift K).refl ⟨p⟩) (γ := ⟨⟨⟩, ((liftTmOf tp₀ hTm
          hTy).map p a).1⟩)
      (γ' := ⟨⟨⟩, (liftTyOf tp₀ hTm hTy).map p A⟩) ⟨trivial, hb⟩ ((liftTmOf tp₀ hTm hTy).map p a).2
    have s2 := pointCounit_to_R (B := elB₁ K) trivial (plusUnit_R (h := (BasePreorder.lift K).refl ⟨p⟩) (r :=
        trivial) eX) (elB₁_sheaf K) s1
    have s3 := pointCounit_to_inv (B := elB₁ K) (plusUnit _ (liftGluedCode tp₀ hTm hTy (tp₀.map p a)))
      (elB₁_sheaf K) (pointCounitInv (B := elB₀ K) (liftGluedCode tp₀ hTm hTy (tp₀.map p a))
        ((fiberIso tp₀).to ⟨p⟩ (pointTy (tp₀.map p a)) ⟨⟨a, Ty₀.R_refl p _⟩⟩))
    have s4 := (elB₁ K).R_trans ((elB₁ K).R_symm s3) s2
    have s5 := pointCounit_to_R (B := elB₀ K) trivial eX Ty.IsSheaf.elGeneric s4
    have s6 := pointCounit_to_inv (B := elB₀ K) (liftGluedCode tp₀ hTm hTy (tp₀.map p a)) Ty.IsSheaf.elGeneric
      ((fiberIso tp₀).to ⟨p⟩ (pointTy (tp₀.map p a)) ⟨⟨a, Ty₀.R_refl p _⟩⟩)
    have s7 := (elB₀ K).R_trans ((elB₀ K).R_symm s6) s5
    have s8 := (fiberIso tp₀).inv_R (pointTy_R ha) s7
    exact Tm₀.R_symm s8

end Lift

/-! ## Lifts over the lifted stages, read over the stages -/

section Unlift

universe w₀ w₁

variable {K : BasePreorder.{u}} {Ty₀ Tm₀ : SetoidPresheaf.{u + 1, w₀} (BasePreorder.lift K)} {tp₀ : SetoidPresheaf.Hom Tm₀ Ty₀}
  {Ty₁ Tm₁ : SetoidPresheaf.{u + 1, w₁} (BasePreorder.lift K)} {tp₁ : SetoidPresheaf.Hom Tm₁ Ty₁}

/-- **A lift over the lifted stages is one over the stages.** -/
def LiftStructure.unlift (L : LiftStructure tp₀ tp₁) : LiftStructure tp₀.unlift tp₁.unlift where
  liftTy := L.liftTy.unlift
  liftTm := L.liftTm.unlift
  comm p x := L.comm ⟨p⟩ x
  down A b h := L.down A b h
  down_tp A b h := L.down_tp A b h
  lift_down A b h := L.lift_down A b h
  down_lift A a ha h := L.down_lift A a ha h

end Unlift

/-! ## The lifts of the sheaf model over `K : BasePreorder.{0}` -/

section Tower

variable (K : BasePreorder.{0}) [Topology K]

/-- `Ω_J` into level `1`. -/
noncomputable def sheafLift₀ : LiftStructure (omegaTp K) (gluedLevel₁.{c} K).tp :=
  liftOf (omegaTp K) omegaTm_sheaf omegaClosed_sheaf

/-- Level `1` into level `2`. -/
noncomputable def sheafLift₁ : LiftStructure (gluedLevel₁.{c} K).tp (gluedLevel₂.{c} K).tp :=
  (liftOf (levelTp (BasePreorder.lift K)) (levelModel.{0, 0} (K := BasePreorder.lift K)).tm_sheaf
    (levelModel.{0, 0} (K := BasePreorder.lift K)).ty_sheaf).unlift

/-- Level `2` into level `3`. -/
noncomputable def sheafLift₂ : LiftStructure (gluedLevel₂.{c} K).tp (gluedLevel₃.{c} K).tp :=
  (liftOf (levelTp (BasePreorder.lift (BasePreorder.lift K)))
    (levelModel.{1, 0} (K := BasePreorder.lift (BasePreorder.lift K))).tm_sheaf
    (levelModel.{1, 0} (K := BasePreorder.lift (BasePreorder.lift K))).ty_sheaf).unlift.unlift

/-- Level `3` into level `4`. -/
noncomputable def sheafLift₃ : LiftStructure (gluedLevel₃.{c} K).tp (gluedLevel₄.{c} K).tp :=
  (liftOf (levelTp (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))
    (levelModel.{2, 0} (K := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K)))).tm_sheaf
    (levelModel.{2, 0} (K := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K)))).ty_sheaf).unlift.unlift.unlift

/-- Level `4` into level `5`. -/
noncomputable def sheafLift₄ : LiftStructure (gluedLevel₄.{c} K).tp (gluedLevel₅.{c} K).tp :=
  (liftOf (levelTp (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K)))))
    (levelModel.{3, 0} (K := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))).tm_sheaf
    (levelModel.{3, 0} (K := BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K))))).ty_sheaf
    ).unlift.unlift.unlift.unlift

end Tower

/-- **Six levels with universes and lifts**: every type of a level is a type of the next one. -/
structure SheafTowerLift (K : BasePreorder.{0}) [Topology K] extends SheafTowerUniv.{c} K where
  lift0 : LiftStructure M0.tp M1.tp
  lift1 : LiftStructure M1.tp M2.tp
  lift2 : LiftStructure M2.tp M3.tp
  lift3 : LiftStructure M3.tp M4.tp
  lift4 : LiftStructure M4.tp M5.tp

/-- **The levels of the sheaf model, with universes and lifts.** -/
noncomputable def sheafTowerLift (K : BasePreorder.{0}) [Topology K] : SheafTowerLift.{c} K where
  toSheafTowerUniv := sheafTowerUniv K
  lift0 := sheafLift₀ K
  lift1 := sheafLift₁ K
  lift2 := sheafLift₂ K
  lift3 := sheafLift₃ K
  lift4 := sheafLift₄ K

end SheafModel
