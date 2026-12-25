/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueWSup
import SheafModel.GlueLiftW1

/-!
# Indexed W-types of two signatures of two levels of the sheaf model, along maps of the signatures

Let `D` be a signature of an indexed W-type of the sheaf model over a level `X` and `D'` one over a level `X'`, at
one stage; the two levels may lie in two universes. A map `M : SigMap D D'` has maps of the indices and of the
shapes in both directions and maps of the positions in both directions, against the maps of the shapes. This file
carries the elements of the W-type of `D` to elements of the W-type of `D'` along `M`, by the map of the raw trees
of `SheafModel/GlueLiftW1.lean`.

* `WSig.Along.sh_gp`, `WSig.Along.sh_rel`: two raw shapes of two related signatures, at two stages, are related
  below both exactly when their indices and their shapes are.
* `SigMap`, `SigMap.symm`: the maps and the maps in the other direction.
* `SigMap.Rel M M₁`: the maps of two signature maps preserve the relations, at any two stages and below both.
* `SigMap.Inv M`: the maps of the two directions are inverse to each other, and commute with the indices of the
  subtrees.
* `SigMap.shp`, `SigMap.pos`: the map of the raw shapes and the map of the raw positions in the other direction.
* `SigMap.toAt`: the element of the W-type of `D'` of an element of the W-type of `D`; `SigMap.toAt_hrel`: related
  elements, of two related signatures at two stages, have related images; `SigMap.toAt_round`: the image along
  `M.symm` of the image along `M` is related to the element.
-/

set_option autoImplicit false

universe v u u₁ u₂

namespace SheafModel

open Sheaf Sheaf.Glue WModel

/-! ## Raw shapes of two related signatures -/

section Shapes

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K} {p q : K.P} {h : K.le q p}
  {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB} {D₁ : WSig (glueCore X) q ℓI ℓA ℓB}
  (H : WSig.Along h D D₁)

include H

/-- Two raw shapes of two related signatures, at two stages, that are related below both have related indices and
related shapes there. -/
theorem WSig.Along.sh_gp {s s₁ w : K.P} {hs : K.le s p} {hs₁ : K.le s₁ q} {x : Sec.{v, u} (wShL D) s hs}
    {x₁ : Sec.{v, u} (wShL D₁) s₁ hs₁} (d : wDom D s hs x) (d₁ : wDom D₁ s₁ hs₁ x₁) (kw : K.le w s)
    (kw₁ : K.le w s₁)
    (r : Cd.rel (wShape D) (wShape D₁) w (K.trans kw hs) (K.trans kw₁ hs₁) (rs x kw) (rs x₁ kw₁)) :
    HRel (D.I.code.res hs).top (D₁.I.code.res hs₁).top w kw kw₁ (rs (shI D hs x).val kw)
        (rs (shI D₁ hs₁ x₁).val kw₁) ∧
      HRel (D.A.fam hs (shI D hs x)).code.top (D₁.A.fam hs₁ (shI D₁ hs₁ x₁)).code.top w kw kw₁
        (rs (shA D hs x d).val kw) (rs (shA D₁ hs₁ x₁ d₁).val kw₁) := by
  have dw : wDom D w (K.trans kw hs) (rs x kw) := Cd.el_mono _ d w kw
  have d₁w : wDom D₁ w (K.trans kw₁ hs₁) (rs x₁ kw₁) := Cd.el_mono _ d₁ w kw₁
  have rz := Cd.rel_mono _ _ s hs hs x x (Cd.el_rel _ d) w kw
  have rz₁ := Cd.rel_mono _ _ s₁ hs₁ hs₁ x₁ x₁ (Cd.el_rel _ d₁) w kw₁
  have m := H.sh (k := K.trans kw₁ hs₁) (z := rs x kw) (z₁ := rs x₁ kw₁) dw d₁w r
  exact ⟨((shI_res D hs kw d dw rz).trans (ofRel m.1)).trans (shI_res D₁ hs₁ kw₁ d₁ d₁w rz₁).symm,
    ((shA_res D hs kw d dw rz).trans (ofRel m.2)).trans (shA_res D₁ hs₁ kw₁ d₁ d₁w rz₁).symm⟩

/-- Two raw shapes of two related signatures, at two stages, are related below both when their indices and their
shapes are. -/
theorem WSig.Along.sh_rel {s s₁ w : K.P} {hs : K.le s p} {hs₁ : K.le s₁ q} {x : Sec.{v, u} (wShL D) s hs}
    {x₁ : Sec.{v, u} (wShL D₁) s₁ hs₁} (d : wDom D s hs x) (d₁ : wDom D₁ s₁ hs₁ x₁) (kw : K.le w s)
    (kw₁ : K.le w s₁)
    (rI : HRel (D.I.code.res hs).top (D₁.I.code.res hs₁).top w kw kw₁ (rs (shI D hs x).val kw)
      (rs (shI D₁ hs₁ x₁).val kw₁))
    (rA : HRel (D.A.fam hs (shI D hs x)).code.top (D₁.A.fam hs₁ (shI D₁ hs₁ x₁)).code.top w kw kw₁
      (rs (shA D hs x d).val kw) (rs (shA D₁ hs₁ x₁ d₁).val kw₁)) :
    Cd.rel (wShape D) (wShape D₁) w (K.trans kw hs) (K.trans kw₁ hs₁) (rs x kw) (rs x₁ kw₁) := by
  have dw : wDom D w (K.trans kw hs) (rs x kw) := Cd.el_mono _ d w kw
  have d₁w : wDom D₁ w (K.trans kw₁ hs₁) (rs x₁ kw₁) := Cd.el_mono _ d₁ w kw₁
  have rz := Cd.rel_mono _ _ s hs hs x x (Cd.el_rel _ d) w kw
  have rz₁ := Cd.rel_mono _ _ s₁ hs₁ hs₁ x₁ x₁ (Cd.el_rel _ d₁) w kw₁
  have E : Cd.eq (wShape D) (wShape D₁) w (K.trans (K.trans kw₁ hs₁) h) (K.trans kw₁ hs₁) :=
    Cd.eq_mono _ _ q h (K.refl q) H.shape_eq w (K.trans kw₁ hs₁)
  have dc : wDom D₁ w (K.trans kw₁ hs₁) (Cd.coe X.am (wShape_ok D) (wShape_ok D₁) E (rs x kw) dw) :=
    Cd.coe_el X.am (wShape_ok D) (wShape_ok D₁) E dw
  have rc := Cd.coe_rel X.am (wShape_ok D) (wShape_ok D₁) E dw
  have m := H.sh (k := K.trans kw₁ hs₁) (z := rs x kw) dw dc rc
  have n := sh_rel_of D₁ dc d₁w (K.refl w) (K.refl w)
    ((ofRel m.1).symm.trans (((shI_res D hs kw d dw rz).symm.trans rI).trans (shI_res D₁ hs₁ kw₁ d₁ d₁w rz₁)))
    ((ofRel m.2).symm.trans (((shA_res D hs kw d dw rz).symm.trans rA).trans (shA_res D₁ hs₁ kw₁ d₁ d₁w rz₁)))
  exact Cd.rel_trans _ _ _ E (Cd.ok_refl _ (wShape_ok D₁) w (K.trans kw₁ hs₁)) rc n

end Shapes

/-- A raw shape presents, at a later stage, the index and the shape of its restriction. -/
theorem WModel.ShAt.self {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K} {p : K.P} {ℓI ℓA ℓB : Nat}
    (D : WSig (glueCore X) p ℓI ℓA ℓB) {s : K.P} (hs : K.le s p) (x : Sec.{v, u} (wShL D) s hs)
    (d : wDom D s hs x) {u : K.P} (ku : K.le u s) :
    ShAt D hs x d ku (shI D (K.trans ku hs) (rs x ku)) (shA D (K.trans ku hs) (rs x ku) (Cd.el_mono _ d u ku)) :=
  ⟨shI_res D hs ku d (Cd.el_mono _ d u ku) (Cd.rel_mono _ _ s hs hs x x (Cd.el_rel _ d) u ku),
    shA_res D hs ku d (Cd.el_mono _ d u ku) (Cd.rel_mono _ _ s hs hs x x (Cd.el_rel _ d) u ku)⟩

/-! ## Maps of signatures -/

section Map

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u₁} K} {X' : Glue.Level.{v, u₂} K}

/-- **A map of two signatures of indexed W-types of two levels**, at one stage: maps of the indices and of the
shapes in both directions, and maps of the positions in both directions, against the maps of the shapes. -/
structure SigMap {p : K.P} {ℓI ℓA ℓB : Nat} (D : WSig (glueCore X) p ℓI ℓA ℓB)
    (D' : WSig (glueCore X') p ℓI ℓA ℓB) where
  /-- The index of `D'` of an index of `D`. -/
  iTo : ∀ {s : K.P} (hs : K.le s p), GEl (D.I.code.res hs) → GEl (D'.I.code.res hs)
  /-- The index of `D` of an index of `D'`. -/
  iInv : ∀ {s : K.P} (hs : K.le s p), GEl (D'.I.code.res hs) → GEl (D.I.code.res hs)
  /-- The shape of `D'` of a shape of `D`. -/
  aTo : ∀ {s : K.P} (hs : K.le s p) (i : GEl (D.I.code.res hs)), GEl (D.A.fam hs i).code →
    GEl (D'.A.fam hs (iTo hs i)).code
  /-- The shape of `D` of a shape of `D'`. -/
  aInv : ∀ {s : K.P} (hs : K.le s p) (i' : GEl (D'.I.code.res hs)), GEl (D'.A.fam hs i').code →
    GEl (D.A.fam hs (iInv hs i')).code
  /-- The position of a shape of `D` of a position of its shape of `D'`. -/
  bBack : ∀ {s : K.P} (hs : K.le s p) (i : GEl (D.I.code.res hs)) (a : GEl (D.A.fam hs i).code),
    GEl (D'.B hs (iTo hs i) (aTo hs i a)).code → GEl (D.B hs i a).code
  /-- The position of a shape of `D'` of a position of its shape of `D`. -/
  bFwd : ∀ {s : K.P} (hs : K.le s p) (i' : GEl (D'.I.code.res hs)) (a' : GEl (D'.A.fam hs i').code),
    GEl (D.B hs (iInv hs i') (aInv hs i' a')).code → GEl (D'.B hs i' a').code

/-- The map of signatures in the other direction. -/
def SigMap.symm {p : K.P} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB}
    {D' : WSig (glueCore X') p ℓI ℓA ℓB} (M : SigMap D D') : SigMap D' D where
  iTo := M.iInv
  iInv := M.iTo
  aTo := M.aInv
  aInv := M.aTo
  bBack := M.bFwd
  bFwd := M.bBack

/-- **The maps of two maps of signatures preserve the relations**: related arguments at two stages, below both,
have related values there. For one map this contains the commutation with restriction. -/
structure SigMap.Rel {p p₁ : K.P} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB}
    {D' : WSig (glueCore X') p ℓI ℓA ℓB} {D₁ : WSig (glueCore X) p₁ ℓI ℓA ℓB}
    {D₁' : WSig (glueCore X') p₁ ℓI ℓA ℓB} (M : SigMap D D') (M₁ : SigMap D₁ D₁') : Prop where
  iTo : ∀ {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ p₁) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i : GEl (D.I.code.res hs)) (i₁ : GEl (D₁.I.code.res hs₁)),
    HRel (D.I.code.res hs).top (D₁.I.code.res hs₁).top t kt kt₁ (rs i.val kt) (rs i₁.val kt₁) →
    HRel (D'.I.code.res hs).top (D₁'.I.code.res hs₁).top t kt kt₁ (rs (M.iTo hs i).val kt)
      (rs (M₁.iTo hs₁ i₁).val kt₁)
  iInv : ∀ {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ p₁) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i' : GEl (D'.I.code.res hs)) (i₁' : GEl (D₁'.I.code.res hs₁)),
    HRel (D'.I.code.res hs).top (D₁'.I.code.res hs₁).top t kt kt₁ (rs i'.val kt) (rs i₁'.val kt₁) →
    HRel (D.I.code.res hs).top (D₁.I.code.res hs₁).top t kt kt₁ (rs (M.iInv hs i').val kt)
      (rs (M₁.iInv hs₁ i₁').val kt₁)
  aTo : ∀ {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ p₁) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i : GEl (D.I.code.res hs)) (i₁ : GEl (D₁.I.code.res hs₁)) (a : GEl (D.A.fam hs i).code)
    (a₁ : GEl (D₁.A.fam hs₁ i₁).code),
    HRel (D.I.code.res hs).top (D₁.I.code.res hs₁).top t kt kt₁ (rs i.val kt) (rs i₁.val kt₁) →
    HRel (D.A.fam hs i).code.top (D₁.A.fam hs₁ i₁).code.top t kt kt₁ (rs a.val kt) (rs a₁.val kt₁) →
    HRel (D'.A.fam hs (M.iTo hs i)).code.top (D₁'.A.fam hs₁ (M₁.iTo hs₁ i₁)).code.top t kt kt₁
      (rs (M.aTo hs i a).val kt) (rs (M₁.aTo hs₁ i₁ a₁).val kt₁)
  aInv : ∀ {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ p₁) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i' : GEl (D'.I.code.res hs)) (i₁' : GEl (D₁'.I.code.res hs₁)) (a' : GEl (D'.A.fam hs i').code)
    (a₁' : GEl (D₁'.A.fam hs₁ i₁').code),
    HRel (D'.I.code.res hs).top (D₁'.I.code.res hs₁).top t kt kt₁ (rs i'.val kt) (rs i₁'.val kt₁) →
    HRel (D'.A.fam hs i').code.top (D₁'.A.fam hs₁ i₁').code.top t kt kt₁ (rs a'.val kt) (rs a₁'.val kt₁) →
    HRel (D.A.fam hs (M.iInv hs i')).code.top (D₁.A.fam hs₁ (M₁.iInv hs₁ i₁')).code.top t kt kt₁
      (rs (M.aInv hs i' a').val kt) (rs (M₁.aInv hs₁ i₁' a₁').val kt₁)
  bBack : ∀ {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ p₁) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i : GEl (D.I.code.res hs)) (i₁ : GEl (D₁.I.code.res hs₁)) (a : GEl (D.A.fam hs i).code)
    (a₁ : GEl (D₁.A.fam hs₁ i₁).code) (b' : GEl (D'.B hs (M.iTo hs i) (M.aTo hs i a)).code)
    (b₁' : GEl (D₁'.B hs₁ (M₁.iTo hs₁ i₁) (M₁.aTo hs₁ i₁ a₁)).code),
    HRel (D.I.code.res hs).top (D₁.I.code.res hs₁).top t kt kt₁ (rs i.val kt) (rs i₁.val kt₁) →
    HRel (D.A.fam hs i).code.top (D₁.A.fam hs₁ i₁).code.top t kt kt₁ (rs a.val kt) (rs a₁.val kt₁) →
    HRel (D'.B hs (M.iTo hs i) (M.aTo hs i a)).code.top (D₁'.B hs₁ (M₁.iTo hs₁ i₁) (M₁.aTo hs₁ i₁ a₁)).code.top t
      kt kt₁ (rs b'.val kt) (rs b₁'.val kt₁) →
    HRel (D.B hs i a).code.top (D₁.B hs₁ i₁ a₁).code.top t kt kt₁ (rs (M.bBack hs i a b').val kt)
      (rs (M₁.bBack hs₁ i₁ a₁ b₁').val kt₁)
  bFwd : ∀ {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ p₁) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i' : GEl (D'.I.code.res hs)) (i₁' : GEl (D₁'.I.code.res hs₁)) (a' : GEl (D'.A.fam hs i').code)
    (a₁' : GEl (D₁'.A.fam hs₁ i₁').code) (c : GEl (D.B hs (M.iInv hs i') (M.aInv hs i' a')).code)
    (c₁ : GEl (D₁.B hs₁ (M₁.iInv hs₁ i₁') (M₁.aInv hs₁ i₁' a₁')).code),
    HRel (D'.I.code.res hs).top (D₁'.I.code.res hs₁).top t kt kt₁ (rs i'.val kt) (rs i₁'.val kt₁) →
    HRel (D'.A.fam hs i').code.top (D₁'.A.fam hs₁ i₁').code.top t kt kt₁ (rs a'.val kt) (rs a₁'.val kt₁) →
    HRel (D.B hs (M.iInv hs i') (M.aInv hs i' a')).code.top
      (D₁.B hs₁ (M₁.iInv hs₁ i₁') (M₁.aInv hs₁ i₁' a₁')).code.top t kt kt₁ (rs c.val kt) (rs c₁.val kt₁) →
    HRel (D'.B hs i' a').code.top (D₁'.B hs₁ i₁' a₁').code.top t kt kt₁ (rs (M.bFwd hs i' a' c).val kt)
      (rs (M₁.bFwd hs₁ i₁' a₁' c₁).val kt₁)

theorem SigMap.Rel.symm {p p₁ : K.P} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB}
    {D' : WSig (glueCore X') p ℓI ℓA ℓB} {D₁ : WSig (glueCore X) p₁ ℓI ℓA ℓB}
    {D₁' : WSig (glueCore X') p₁ ℓI ℓA ℓB} {M : SigMap D D'} {M₁ : SigMap D₁ D₁'} (R : M.Rel M₁) :
    M.symm.Rel M₁.symm :=
  ⟨R.iInv, R.iTo, R.aInv, R.aTo, R.bFwd, R.bBack⟩

/-- **The maps of the two directions of a map of signatures are inverse to each other**, up to the relations,
and commute with the indices of the subtrees. -/
structure SigMap.Inv {p : K.P} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB}
    {D' : WSig (glueCore X') p ℓI ℓA ℓB} (M : SigMap D D') : Prop where
  inv_to_i : ∀ {s : K.P} (hs : K.le s p) (i : GEl (D.I.code.res hs)),
    HRel (D.I.code.res hs).top (D.I.code.res hs).top s (K.refl s) (K.refl s) (M.iInv hs (M.iTo hs i)).val i.val
  to_inv_i : ∀ {s : K.P} (hs : K.le s p) (i' : GEl (D'.I.code.res hs)),
    HRel (D'.I.code.res hs).top (D'.I.code.res hs).top s (K.refl s) (K.refl s) (M.iTo hs (M.iInv hs i')).val
      i'.val
  inv_to_a : ∀ {s : K.P} (hs : K.le s p) (i : GEl (D.I.code.res hs)) (a : GEl (D.A.fam hs i).code),
    HRel (D.A.fam hs (M.iInv hs (M.iTo hs i))).code.top (D.A.fam hs i).code.top s (K.refl s) (K.refl s)
      (M.aInv hs _ (M.aTo hs i a)).val a.val
  to_inv_a : ∀ {s : K.P} (hs : K.le s p) (i' : GEl (D'.I.code.res hs)) (a' : GEl (D'.A.fam hs i').code),
    HRel (D'.A.fam hs (M.iTo hs (M.iInv hs i'))).code.top (D'.A.fam hs i').code.top s (K.refl s) (K.refl s)
      (M.aTo hs _ (M.aInv hs i' a')).val a'.val
  back_fwd : ∀ {s : K.P} (hs : K.le s p) (i : GEl (D.I.code.res hs)) (a : GEl (D.A.fam hs i).code)
    (i' : GEl (D'.I.code.res hs)) (a' : GEl (D'.A.fam hs i').code)
    (b' : GEl (D'.B hs (M.iTo hs i) (M.aTo hs i a)).code) (c : GEl (D.B hs (M.iInv hs i') (M.aInv hs i' a')).code),
    HRel (D'.I.code.res hs).top (D'.I.code.res hs).top s (K.refl s) (K.refl s) (M.iTo hs i).val i'.val →
    HRel (D'.A.fam hs (M.iTo hs i)).code.top (D'.A.fam hs i').code.top s (K.refl s) (K.refl s) (M.aTo hs i a).val
      a'.val →
    HRel (D'.B hs (M.iTo hs i) (M.aTo hs i a)).code.top (D'.B hs i' a').code.top s (K.refl s) (K.refl s) b'.val
      (M.bFwd hs i' a' c).val →
    HRel (D.B hs i a).code.top (D.B hs (M.iInv hs i') (M.aInv hs i' a')).code.top s (K.refl s) (K.refl s)
      (M.bBack hs i a b').val c.val
  fwd_back : ∀ {s : K.P} (hs : K.le s p) (i : GEl (D.I.code.res hs)) (a : GEl (D.A.fam hs i).code)
    (i' : GEl (D'.I.code.res hs)) (a' : GEl (D'.A.fam hs i').code)
    (b' : GEl (D'.B hs (M.iTo hs i) (M.aTo hs i a)).code) (c : GEl (D.B hs (M.iInv hs i') (M.aInv hs i' a')).code),
    HRel (D.I.code.res hs).top (D.I.code.res hs).top s (K.refl s) (K.refl s) (M.iInv hs i').val i.val →
    HRel (D.A.fam hs (M.iInv hs i')).code.top (D.A.fam hs i).code.top s (K.refl s) (K.refl s) (M.aInv hs i' a').val
      a.val →
    HRel (D.B hs (M.iInv hs i') (M.aInv hs i' a')).code.top (D.B hs i a).code.top s (K.refl s) (K.refl s) c.val
      (M.bBack hs i a b').val →
    HRel (D'.B hs i' a').code.top (D'.B hs (M.iTo hs i) (M.aTo hs i a)).code.top s (K.refl s) (K.refl s)
      (M.bFwd hs i' a' c).val b'.val
  src_to : ∀ {s : K.P} (hs : K.le s p) (i : GEl (D.I.code.res hs)) (a : GEl (D.A.fam hs i).code)
    (b' : GEl (D'.B hs (M.iTo hs i) (M.aTo hs i a)).code),
    HRel (D'.I.code.res hs).top (D'.I.code.res hs).top s (K.refl s) (K.refl s)
      (M.iTo hs (D.src hs i a (M.bBack hs i a b'))).val (D'.src hs (M.iTo hs i) (M.aTo hs i a) b').val
  src_inv : ∀ {s : K.P} (hs : K.le s p) (i' : GEl (D'.I.code.res hs)) (a' : GEl (D'.A.fam hs i').code)
    (c : GEl (D.B hs (M.iInv hs i') (M.aInv hs i' a')).code),
    HRel (D.I.code.res hs).top (D.I.code.res hs).top s (K.refl s) (K.refl s)
      (M.iInv hs (D'.src hs i' a' (M.bFwd hs i' a' c))).val (D.src hs (M.iInv hs i') (M.aInv hs i' a') c).val

theorem SigMap.Inv.symm {p : K.P} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB}
    {D' : WSig (glueCore X') p ℓI ℓA ℓB} {M : SigMap D D'} (V : M.Inv) : M.symm.Inv :=
  ⟨V.to_inv_i, V.inv_to_i, V.to_inv_a, V.inv_to_a, fun hs i' a' i a c b' => V.fwd_back hs i a i' a' b' c,
    fun hs i' a' i a c b' => V.back_fwd hs i a i' a' b' c, V.src_inv, V.src_to⟩

end Map

/-! ## The maps of the raw shapes and of the raw positions -/

namespace SigMap

section Raw

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u₁} K} {X' : Glue.Level.{v, u₂} K} {p : K.P}
  {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB} {D' : WSig (glueCore X') p ℓI ℓA ℓB} (M : SigMap D D')

/-- **The raw shape of `D'` of a raw shape of `D`**: the pair of the images of its index and of its shape. -/
def shp {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) :
    Sec.{v, u₂} (wShL D') s hs :=
  nx D' hs (M.iTo hs (shI D hs x)) (M.aTo hs (shI D hs x) (shA D hs x d))

theorem shp_el {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) :
    wDom D' s hs (M.shp hs x d) :=
  nx_el D' hs _ _

theorem shp_I {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) :
    HRel (D'.I.code.res hs).top (D'.I.code.res hs).top s (K.refl s) (K.refl s)
      (shI D' hs (M.shp hs x d)).val (M.iTo hs (shI D hs x)).val :=
  nx_I D' hs _ _

theorem shp_A {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) :
    HRel (D'.A.fam hs (shI D' hs (M.shp hs x d))).code.top (D'.A.fam hs (M.iTo hs (shI D hs x))).code.top s
      (K.refl s) (K.refl s) (shA D' hs (M.shp hs x d) (M.shp_el hs x d)).val
      (M.aTo hs (shI D hs x) (shA D hs x d)).val :=
  nx_A D' hs _ _

variable (R : M.Rel M)

include R in

/-- The image of a raw shape presents, at a later stage, the images of the index and of the shape of the
restriction of the raw shape. -/
theorem shpAt {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) {u : K.P}
    (ku : K.le u s) :
    ShAt D' hs (M.shp hs x d) (M.shp_el hs x d) ku (M.iTo (K.trans ku hs) (shI D (K.trans ku hs) (rs x ku)))
      (M.aTo (K.trans ku hs) _ (shA D (K.trans ku hs) (rs x ku) (Cd.el_mono _ d u ku))) :=
  have S := ShAt.self D hs x d ku
  ⟨((M.shp_I hs x d).mono u ku).trans (R.iTo hs (K.trans ku hs) ku (K.refl u) _ _ S.I),
    ((M.shp_A hs x d).mono u ku).trans (R.aTo hs (K.trans ku hs) ku (K.refl u) _ _ _ _ S.I S.A)⟩

/-- **The raw position of a raw shape of `D` of a raw position of its image.** -/
def pos {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) {u : K.P} (ku : K.le u s)
    (y' : Sec.{v, u₂} (wPosU D' s hs (M.shp hs x d) (M.shp_el hs x d)).L u ku)
    (e' : Cd.el (wPos D' s hs (M.shp hs x d) (M.shp_el hs x d)) u ku y') :
    Sec.{v, u₁} (wPosU D s hs x d).L u ku :=
  (ShAt.self D hs x d ku).raw (M.bBack (K.trans ku hs) _ _ ((M.shpAt R hs x d ku).pos y' e'))

theorem pos_el {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) {u : K.P}
    (ku : K.le u s) (y' : Sec.{v, u₂} (wPosU D' s hs (M.shp hs x d) (M.shp_el hs x d)).L u ku)
    (e' : Cd.el (wPos D' s hs (M.shp hs x d) (M.shp_el hs x d)) u ku y') :
    Cd.el (wPos D s hs x d) u ku (M.pos R hs x d ku y' e') :=
  (ShAt.self D hs x d ku).raw_el _

/-- The raw position of the shape is related to the position of the signature it is the cast of. -/
theorem pos_hrel {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) {u : K.P}
    (ku : K.le u s) (y' : Sec.{v, u₂} (wPosU D' s hs (M.shp hs x d) (M.shp_el hs x d)).L u ku)
    (e' : Cd.el (wPos D' s hs (M.shp hs x d) (M.shp_el hs x d)) u ku y') :
    HRel (D.B (K.trans ku hs) _ _).code.top (wPosU D s hs x d) u (K.refl u) ku
      (M.bBack (K.trans ku hs) _ _ ((M.shpAt R hs x d ku).pos y' e')).val (M.pos R hs x d ku y' e') :=
  (ShAt.self D hs x d ku).raw_hrel _

/-- **The map of the trees of `D` to the trees of `D'`**, on sections. -/
def mapS {q : K.P} {h : K.le q p} (z : Sec.{v, u₁} (WT D) q h) : Sec.{v, u₂} (WT D') q h :=
  MapTree.mapS (fun _ hs x d => M.shp hs x d) (fun _ hs x d => M.shp_el hs x d)
    (fun _ hs x d _ ku y' e' => M.pos R hs x d ku y' e') (fun _ hs x d _ ku y' e' => M.pos_el R hs x d ku y' e') z

end Raw

/-! ## Related trees -/

section RelTrees

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u₁} K} {X' : Glue.Level.{v, u₂} K} {p q : K.P}
  {h : K.le q p} {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB} {D' : WSig (glueCore X') p ℓI ℓA ℓB}
  {D₁ : WSig (glueCore X) q ℓI ℓA ℓB} {D₁' : WSig (glueCore X') q ℓI ℓA ℓB} {M : SigMap D D'}
  {M₁ : SigMap D₁ D₁'} (H : WSig.Along h D D₁) (H' : WSig.Along h D' D₁') (R : M.Rel M) (R₁ : M₁.Rel M₁)
  (R₀ : M.Rel M₁)

include H H' R₀ in
/-- The images of two related raw shapes of two related signatures are related. -/
theorem shp_rel {s s₁ u : K.P} (hs : K.le s p) (hs₁ : K.le s₁ q) (x : Sec.{v, u₁} (wShL D) s hs)
    (d : wDom D s hs x) (x₁ : Sec.{v, u₁} (wShL D₁) s₁ hs₁) (d₁ : wDom D₁ s₁ hs₁ x₁) (ku : K.le u s)
    (ku₁ : K.le u s₁)
    (r : Cd.rel (wShape D) (wShape D₁) u (K.trans ku hs) (K.trans ku₁ hs₁) (rs x ku) (rs x₁ ku₁)) :
    Cd.rel (wShape D') (wShape D₁') u (K.trans ku hs) (K.trans ku₁ hs₁) (rs (M.shp hs x d) ku)
      (rs (M₁.shp hs₁ x₁ d₁) ku₁) :=
  have g := H.sh_gp d d₁ ku ku₁ r
  H'.sh_rel (M.shp_el hs x d) (M₁.shp_el hs₁ x₁ d₁) ku ku₁
    (((M.shp_I hs x d).mono u ku).trans
      ((R₀.iTo hs hs₁ ku ku₁ _ _ g.1).trans ((M₁.shp_I hs₁ x₁ d₁).mono u ku₁).symm))
    (((M.shp_A hs x d).mono u ku).trans
      ((R₀.aTo hs hs₁ ku ku₁ _ _ _ _ g.1 g.2).trans ((M₁.shp_A hs₁ x₁ d₁).mono u ku₁).symm))

include H H' R₀ in
/-- The raw positions of two related raw positions of the images of two related raw shapes are related. -/
theorem pos_rel {s s₁ u u₁ w : K.P} (hs : K.le s p) (hs₁ : K.le s₁ q) (x : Sec.{v, u₁} (wShL D) s hs)
    (d : wDom D s hs x) (x₁ : Sec.{v, u₁} (wShL D₁) s₁ hs₁) (d₁ : wDom D₁ s₁ hs₁ x₁) (ku : K.le u s)
    (ku₁ : K.le u₁ s₁) (kw : K.le w u) (kw₁ : K.le w u₁)
    (y' : Sec.{v, u₂} (wPosU D' s hs (M.shp hs x d) (M.shp_el hs x d)).L u ku)
    (e' : Cd.el (wPos D' s hs (M.shp hs x d) (M.shp_el hs x d)) u ku y')
    (y₁' : Sec.{v, u₂} (wPosU D₁' s₁ hs₁ (M₁.shp hs₁ x₁ d₁) (M₁.shp_el hs₁ x₁ d₁)).L u₁ ku₁)
    (e₁' : Cd.el (wPos D₁' s₁ hs₁ (M₁.shp hs₁ x₁ d₁) (M₁.shp_el hs₁ x₁ d₁)) u₁ ku₁ y₁')
    (ra : Cd.rel (wShape D) (wShape D₁) w (K.trans (K.trans kw ku) hs) (K.trans (K.trans kw₁ ku₁) hs₁)
      (rs x (K.trans kw ku)) (rs x₁ (K.trans kw₁ ku₁)))
    (rb : Cd.rel (wPos D' s hs (M.shp hs x d) (M.shp_el hs x d))
      (wPos D₁' s₁ hs₁ (M₁.shp hs₁ x₁ d₁) (M₁.shp_el hs₁ x₁ d₁)) w (K.trans kw ku) (K.trans kw₁ ku₁) (rs y' kw)
      (rs y₁' kw₁)) :
    Cd.rel (wPos D s hs x d) (wPos D₁ s₁ hs₁ x₁ d₁) w (K.trans kw ku) (K.trans kw₁ ku₁)
      (rs (M.pos R hs x d ku y' e') kw) (rs (M₁.pos R₁ hs₁ x₁ d₁ ku₁ y₁' e₁') kw₁) := by
  have g := H.sh_gp (hs := K.trans ku hs) (hs₁ := K.trans ku₁ hs₁) (x := rs x ku) (x₁ := rs x₁ ku₁)
    (Cd.el_mono _ d u ku) (Cd.el_mono _ d₁ u₁ ku₁) kw kw₁ ra
  have eB : Cd.eq (wPos D' s hs (M.shp hs x d) (M.shp_el hs x d))
      (wPos D₁' s₁ hs₁ (M₁.shp hs₁ x₁ d₁) (M₁.shp_el hs₁ x₁ d₁)) w (K.trans kw ku) (K.trans kw₁ ku₁) :=
    Cd.pos_eq_het (h₀ := h) (h₀' := K.refl q) (wCd_ok D') (wCd_ok D₁') H'.pos_eq w
      (K.trans (K.trans kw₁ ku₁) hs₁) s hs _ _ s₁ hs₁ _ _
      (K.trans kw ku) (K.trans kw₁ ku₁)
      (shp_rel H H' R₀ hs hs₁ x d x₁ d₁ (K.trans kw ku) (K.trans kw₁ ku₁) ra)
  have c1 := ((((M.shpAt R hs x d ku).pos_hrel y' e').symm.mono w kw).trans
    (HRel.trans (a := wPosU D' s hs (M.shp hs x d) (M.shp_el hs x d))
      (b := wPosU D₁' s₁ hs₁ (M₁.shp hs₁ x₁ d₁) (M₁.shp_el hs₁ x₁ d₁)) ⟨eB, rb⟩
      (((M₁.shpAt R₁ hs₁ x₁ d₁ ku₁).pos_hrel y₁' e₁').mono w kw₁)))
  have c2 := R₀.bBack (K.trans ku hs) (K.trans ku₁ hs₁) kw kw₁ _ _ _ _ _ _ g.1 g.2 c1
  exact (((M.pos_hrel R hs x d ku y' e').symm.mono w kw).trans
    (c2.trans ((M₁.pos_hrel R₁ hs₁ x₁ d₁ ku₁ y₁' e₁').mono w kw₁))).2

include H H' R₀ in
/-- **The images of two related sections of trees of two related signatures are related.** -/
theorem mapS_rel {t : K.P} {k : K.le t p} {k₁ : K.le t q} {z : Sec.{v, u₁} (WT D) t k}
    {z₁ : Sec.{v, u₁} (WT D₁) t k₁} (r : Cd.rel (WU D).code (WU D₁).code t k k₁ z z₁) :
    Cd.rel (WU D').code (WU D₁').code t k k₁ (M.mapS R z) (M₁.mapS R₁ z₁) :=
  MapTree.SR_map (RA := Cd.WA (wShape D) (wShape D₁)) (RB := Cd.WB (wPos D) (wPos D₁))
    (RA' := Cd.WA (wShape D') (wShape D₁')) (RB' := Cd.WB (wPos D') (wPos D₁'))
    (fun _ hs x d _ hs₁ x₁ d₁ _ ku ku₁ r => shp_rel H H' R₀ hs hs₁ x d x₁ d₁ ku ku₁ r)
    (fun _ hs x d _ hs₁ x₁ d₁ _ ku _ ku₁ _ kw kw₁ y' e' y₁' e₁' ra rb =>
      pos_rel H H' R R₁ R₀ hs hs₁ x d x₁ d₁ ku ku₁ kw kw₁ y' e' y₁' e₁' ra rb) r

end RelTrees

/-! ## Elements, well-indexed trees and the composite of the two directions -/

section Elements

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u₁} K} {X' : Glue.Level.{v, u₂} K} {p : K.P}
  {ℓI ℓA ℓB : Nat} {D : WSig (glueCore X) p ℓI ℓA ℓB} {D' : WSig (glueCore X') p ℓI ℓA ℓB} (M : SigMap D D')
  (R : M.Rel M) (V : M.Inv)

include R in
/-- **The image of an element of the W-type of `D` is an element of the W-type of `D'`.** -/
theorem mapS_el {q : K.P} {h : K.le q p} {z : Sec.{v, u₁} (WT D) q h} (hz : Cd.el (WU D).code q h z) :
    Cd.el (WU D').code q h (M.mapS R z) :=
  MapTree.elS_map (RA := Cd.WA (wShape D) (wShape D)) (RB := Cd.WB (wPos D) (wPos D))
    (RA' := Cd.WA (wShape D') (wShape D')) (RB' := Cd.WB (wPos D') (wPos D'))
    (fun _ hs x d _ hs₁ x₁ d₁ _ ku ku₁ r =>
      shp_rel (WSig.along_refl D) (WSig.along_refl D') R hs hs₁ x d x₁ d₁ ku ku₁ r)
    (fun _ hs x d _ hs₁ x₁ d₁ _ ku _ ku₁ _ kw kw₁ y' e' y₁' e₁' ra rb =>
      pos_rel (WSig.along_refl D) (WSig.along_refl D') R R R hs hs₁ x d x₁ d₁ ku ku₁ kw kw₁ y' e' y₁' e₁' ra rb)
    (fun s hs x d w kw => Cd.rel_mono _ _ s hs hs x x (Cd.el_rel _ d) w kw) hz

/-- The correspondence of the raw indices of `D` and of `D'`: both are related to the raw elements of an index
and of its image. -/
def J : ∀ t (k : K.le t p), Sec.{v, u₁} D.I.code.top.L t k → Sec.{v, u₂} D'.I.code.top.L t k → Prop :=
  fun t k j j' => ∃ i : GEl (D.I.code.res k), Cd.rel D.I.code.top.code D.I.code.top.code t k k i.raw j ∧
    Cd.rel D'.I.code.top.code D'.I.code.top.code t k k (M.iTo k i).raw j'

include R in
theorem J_mono (t : K.P) (k : K.le t p) (j : Sec.{v, u₁} D.I.code.top.L t k)
    (j' : Sec.{v, u₂} D'.I.code.top.L t k) (Jj : M.J t k j j') (u : K.P) (ku : K.le u t) :
    M.J u (K.trans ku k) (rs j ku) (rs j' ku) :=
  Jj.elim fun i r => ⟨gResEl ku i,
    Cd.rel_trans_self (wI_ok D)
      (Cd.rel_symm _ _ (GEl.raw_raw D.I.code k (K.trans ku k) ku i (gResEl ku i) (gResEl_hrel ku i)))
      (Cd.rel_mono _ _ t k k _ _ r.1 u ku),
    Cd.rel_trans_self (wI_ok D')
      (Cd.rel_symm _ _ (GEl.raw_raw D'.I.code k (K.trans ku k) ku (M.iTo k i) (M.iTo (K.trans ku k) (gResEl ku i))
        (R.iTo k (K.trans ku k) ku (K.refl u) i (gResEl ku i) (gResEl_hrel ku i))))
      (Cd.rel_mono _ _ t k k _ _ r.2 u ku)⟩

include R in
theorem J_out {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) {u : K.P}
    (ku : K.le u s) (j : Sec.{v, u₁} D.I.code.top.L u (K.trans ku hs))
    (j' : Sec.{v, u₂} D'.I.code.top.L u (K.trans ku hs))
    (r : Cd.rel D.I.code.top.code D.I.code.top.code u (K.trans ku hs) (K.trans ku hs)
      (rs ((wIdx D).out s hs x d) ku) j)
    (Jj : M.J u (K.trans ku hs) j j') :
    Cd.rel D'.I.code.top.code D'.I.code.top.code u (K.trans ku hs) (K.trans ku hs)
      (rs ((wIdx D').out s hs (M.shp hs x d) (M.shp_el hs x d)) ku) j' := by
  obtain ⟨i, r1, r2⟩ := Jj
  have r : Cd.rel D.I.code.top.code D.I.code.top.code u (K.trans ku hs) (K.trans ku hs) (rs (Cd.sfst x) ku) j := r
  show Cd.rel D'.I.code.top.code D'.I.code.top.code u (K.trans ku hs) (K.trans ku hs)
    (rs (Cd.sfst (M.shp hs x d)) ku) j'
  have h1 := GEl.ofRaw_hrel D'.I.code hs (Cd.sfst (M.shp hs x d)) (Cd.sfst_dom (M.shp hs x d))
  have h2 := M.shp_I hs x d
  have m : HRel D.I.code.top D.I.code.top u (K.trans ku hs) (K.trans ku hs) (rs (Cd.sfst x) ku) i.raw :=
    ⟨Cd.ok_refl _ (wI_ok D) _ _, Cd.rel_trans_self (wI_ok D) r (Cd.rel_symm _ _ r1)⟩
  have h3 : HRel (D.I.code.res hs).top (D.I.code.res (K.trans ku hs)).top u ku (K.refl u)
      (rs (shI D hs x).val ku) i.val :=
    (((GEl.ofRaw_hrel D.I.code hs (Cd.sfst x) (Cd.sfst_dom x)).symm.mono u ku).trans m).trans i.raw_hrel.symm
  have h4 := R.iTo hs (K.trans ku hs) ku (K.refl u) (shI D hs x) i h3
  have m' : HRel D'.I.code.top D'.I.code.top u (K.trans ku hs) (K.trans ku hs) (M.iTo (K.trans ku hs) i).raw j' :=
    ⟨Cd.ok_refl _ (wI_ok D') _ _, r2⟩
  exact ((((h1.trans h2).mono u ku).trans h4).trans ((M.iTo (K.trans ku hs) i).raw_hrel.trans m')).2

include R V in
theorem J_inp {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) {u : K.P}
    (ku : K.le u s) (y' : Sec.{v, u₂} (wPosU D' s hs (M.shp hs x d) (M.shp_el hs x d)).L u ku)
    (e' : Cd.el (wPos D' s hs (M.shp hs x d) (M.shp_el hs x d)) u ku y') :
    M.J u (K.trans ku hs)
      ((wIdx D).inp s hs x d u ku (M.pos R hs x d ku y' e') (M.pos_el R hs x d ku y' e'))
      ((wIdx D').inp s hs (M.shp hs x d) (M.shp_el hs x d) u ku y' e') := by
  show M.J u (K.trans ku hs) (wInp D hs x d ku (M.pos R hs x d ku y' e') (M.pos_el R hs x d ku y' e')).raw
    (wInp D' hs (M.shp hs x d) (M.shp_el hs x d) ku y' e').raw
  have S := ShAt.self D hs x d ku
  have S' := M.shpAt R hs x d ku
  have k1 := S.inp (M.pos R hs x d ku y' e') (M.pos_el R hs x d ku y' e')
  have k2 := D.src_hrel (K.trans ku hs) (K.refl u) _ _ (S.pos (M.pos R hs x d ku y' e') (M.pos_el R hs x d ku y' e'))
    _ _ (M.bBack (K.trans ku hs) _ _ (S'.pos y' e')) (GEl.hrel _) (GEl.hrel _)
    ((S.pos_hrel (M.pos R hs x d ku y' e') (M.pos_el R hs x d ku y' e')).symm.trans
      (M.pos_hrel R hs x d ku y' e').symm)
  have k3 := R.iTo (K.trans ku hs) (K.trans ku hs) (K.refl u) (K.refl u) _ _ (k1.trans k2)
  have k4 := V.src_to (K.trans ku hs) _ _ (S'.pos y' e')
  have k5 := S'.inp y' e'
  exact ⟨wInp D hs x d ku (M.pos R hs x d ku y' e') (M.pos_el R hs x d ku y' e'),
    Cd.el_rel _ (GEl.raw_el _),
    GEl.raw_raw D'.I.code (K.trans ku hs) (K.trans ku hs) (K.refl u) _ _ ((k3.trans k4).trans k5.symm)⟩

include R V in
/-- **The image of a well-indexed section of trees is well-indexed at every corresponding index.** -/
theorem mapS_wis {q : K.P} {h : K.le q p} {z : Sec.{v, u₁} (WT D) q h} {j : Sec.{v, u₁} D.I.code.top.L q h}
    {j' : Sec.{v, u₂} D'.I.code.top.L q h} (Jj : M.J q h j j') (W : Cd.WIS (wIdx D) z j) :
    Cd.WIS (wIdx D') (M.mapS R z) j' := by
  have Jm := M.J_mono R
  have hout : ∀ s (hs : K.le s p) x d u (ku : K.le u s) j j',
      Cd.rel D.I.code.top.code D.I.code.top.code u (K.trans ku hs) (K.trans ku hs)
        (rs ((wIdx D).out s hs x d) ku) j → M.J u (K.trans ku hs) j j' →
      Cd.rel D'.I.code.top.code D'.I.code.top.code u (K.trans ku hs) (K.trans ku hs)
        (rs ((wIdx D').out s hs (M.shp hs x d) (M.shp_el hs x d)) ku) j' :=
    fun _ hs x d _ ku j j' r Jj => M.J_out R hs x d ku j j' r Jj
  have hinp : ∀ s (hs : K.le s p) x d u (ku : K.le u s) y' e', M.J u (K.trans ku hs)
      ((wIdx D).inp s hs x d u ku (M.pos R hs x d ku y' e') (M.pos_el R hs x d ku y' e'))
      ((wIdx D').inp s hs (M.shp hs x d) (M.shp_el hs x d) u ku y' e') :=
    fun _ hs x d _ ku y' e' => M.J_inp R V hs x d ku y' e'
  exact MapTree.WIS_map (L := wShL D) (D := wDom D) (M := fun s hs z d => (wPosU D s hs z d).L) (E := wPosEl D)
    (L' := wShL D') (D' := wDom D') (M' := fun s hs z d => (wPosU D' s hs z d).L) (E' := wPosEl D')
    (φ := fun _ hs x d => M.shp hs x d) (φD := fun _ hs x d => M.shp_el hs x d)
    (ψ := fun _ hs x d _ ku y' e' => M.pos R hs x d ku y' e')
    (ψE := fun _ hs x d _ ku y' e' => M.pos_el R hs x d ku y' e') (X := wIdx D) (X' := wIdx D') (J := M.J)
    Jm hout hinp (z := z) Jj W

include R V in
/-- The image along the other direction of the image of a raw shape is related to the raw shape. -/
theorem shp_round {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) :
    Cd.rel (wShape D) (wShape D) s hs hs (M.symm.shp hs (M.shp hs x d) (M.shp_el hs x d)) x :=
  sh_rel_of D (M.symm.shp_el hs (M.shp hs x d) (M.shp_el hs x d)) d (K.refl s) (K.refl s)
    ((M.symm.shp_I hs (M.shp hs x d) (M.shp_el hs x d)).trans
      ((R.iInv hs hs (K.refl s) (K.refl s) _ _ (M.shp_I hs x d)).trans (V.inv_to_i hs _)))
    ((M.symm.shp_A hs (M.shp hs x d) (M.shp_el hs x d)).trans
      ((R.aInv hs hs (K.refl s) (K.refl s) _ _ _ _ (M.shp_I hs x d) (M.shp_A hs x d)).trans (V.inv_to_a hs _ _)))

include V in
/-- The image along the two directions of a raw position of the image of the image of a raw shape is related to
the raw position. -/
theorem pos_round {s : K.P} (hs : K.le s p) (x : Sec.{v, u₁} (wShL D) s hs) (d : wDom D s hs x) {u : K.P}
    (ku : K.le u s)
    (y : Sec.{v, u₁} (wPosU D s hs (M.symm.shp hs (M.shp hs x d) (M.shp_el hs x d))
      (M.symm.shp_el hs (M.shp hs x d) (M.shp_el hs x d))).L u ku)
    (e : Cd.el (wPos D s hs (M.symm.shp hs (M.shp hs x d) (M.shp_el hs x d))
      (M.symm.shp_el hs (M.shp hs x d) (M.shp_el hs x d))) u ku y) :
    HRel (wPosU D s hs x d) (wPosU D s hs (M.symm.shp hs (M.shp hs x d) (M.shp_el hs x d))
        (M.symm.shp_el hs (M.shp hs x d) (M.shp_el hs x d))) u ku ku
      (M.pos R hs x d ku (M.symm.pos R.symm hs (M.shp hs x d) (M.shp_el hs x d) ku y e)
        (M.symm.pos_el R.symm hs (M.shp hs x d) (M.shp_el hs x d) ku y e)) y := by
  have S' := M.shpAt R hs x d ku
  have T := ShAt.self D' hs (M.shp hs x d) (M.shp_el hs x d) ku
  have T' := M.symm.shpAt R.symm hs (M.shp hs x d) (M.shp_el hs x d) ku
  have q1 := (S'.pos_hrel (M.symm.pos R.symm hs (M.shp hs x d) (M.shp_el hs x d) ku y e)
      (M.symm.pos_el R.symm hs (M.shp hs x d) (M.shp_el hs x d) ku y e)).symm.trans
    (M.symm.pos_hrel R.symm hs (M.shp hs x d) (M.shp_el hs x d) ku y e).symm
  have q2 := V.back_fwd (K.trans ku hs) _ _ _ _ _ (T'.pos y e) (S'.I.symm.trans T.I) (S'.A.symm.trans T.A) q1
  exact ((M.pos_hrel R hs x d ku _ _).symm.trans q2).trans (T'.pos_hrel y e).symm

include V in
/-- **The image along the other direction of the image of a section of trees is related to every section the
section is related to.** -/
theorem mapS_round {t : K.P} {k : K.le t p} {z z₂ : Sec.{v, u₁} (WT D) t k}
    (r : Cd.rel (WU D).code (WU D).code t k k z z₂) :
    Cd.rel (WU D).code (WU D).code t k k (M.symm.mapS R.symm (M.mapS R z)) z₂ :=
  MapTree.SR_round (RA := Cd.WA (wShape D) (wShape D)) (RB := Cd.WB (wPos D) (wPos D))
    (fun s hs x d _ _ _ u ku _ ra => Cd.rel_trans _ _ _ (Cd.ok_refl _ (wShape_ok D) _ _)
      (Cd.ok_refl _ (wShape_ok D) _ _) (Cd.rel_mono _ _ s hs hs _ _ (M.shp_round R V hs x d) u ku) ra)
    (fun s hs x d _ hs₂ x₂ d₂ _ ku _ ku₂ w kw kw₂ y e _ ra rb =>
      (HRel.trans (a := wPosU D s hs x d)
        (b := wPosU D s hs (M.symm.shp hs (M.shp hs x d) (M.shp_el hs x d))
          (M.symm.shp_el hs (M.shp hs x d) (M.shp_el hs x d)))
        (c := wPosU D _ hs₂ x₂ d₂) ((M.pos_round R V hs x d ku y e).mono w kw)
        ⟨wPos_eq2 D hs _ _ hs₂ x₂ d₂ (K.trans kw ku) (K.trans kw₂ ku₂)
          (Cd.rel_trans _ _ _ (Cd.ok_refl _ (wShape_ok D) _ _) (Cd.ok_refl _ (wShape_ok D) _ _)
            (Cd.rel_mono _ _ s hs hs _ _ (M.shp_round R V hs x d) w (K.trans kw ku)) ra), rb⟩).2) r

end Elements

/-! ## The elements of the W-types -/

section ToAt

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u₁} K} {X' : Glue.Level.{v, u₂} K} {p : K.P}
  {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D' : WSig (glueCore X') p ℓI ℓA ℓB} (M : SigMap D D') (R : M.Rel M) (V : M.Inv)

/-- **The element of the W-type of `D'` of an element of the W-type of `D`**, at every index of `D'` that is
related to the image of the index: the element of the image of its tree. -/
def toAt {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) (i' : GEl (D'.I.code.res h))
    (ri : HRel (D'.I.code.res h).top (D'.I.code.res h).top q (K.refl q) (K.refl q) (M.iTo h i).val i'.val)
    (x : GEl ((gW lv D).fam h i).code) : GEl ((gW lv D').fam h i').code :=
  ofTr lv h i' (M.mapS R (tr x)) (M.mapS_el R (tr_el x))
    (M.mapS_wis R V ⟨i, Cd.el_rel _ i.raw_el, Cd.el_rel _ (M.iTo h i).raw_el⟩ (tr_wis x))
    ((M.iTo h i).raw_hrel.symm.trans ri).2

/-- The tree of the image of an element is related to the image of its tree. -/
theorem tr_toAt {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) (i' : GEl (D'.I.code.res h))
    (ri : HRel (D'.I.code.res h).top (D'.I.code.res h).top q (K.refl q) (K.refl q) (M.iTo h i).val i'.val)
    (x : GEl ((gW lv D).fam h i).code) :
    HRel (WU D') (WU D') q h h (tr (M.toAt lv R V h i i' ri x)) (M.mapS R (tr x)) :=
  tr_ofTr _ _ _ _

/-- **The image along the other direction of the image of an element is related to the element.** -/
theorem toAt_round {q : K.P} (h : K.le q p) (i : GEl (D.I.code.res h)) (i' : GEl (D'.I.code.res h))
    (ri : HRel (D'.I.code.res h).top (D'.I.code.res h).top q (K.refl q) (K.refl q) (M.iTo h i).val i'.val)
    (x : GEl ((gW lv D).fam h i).code) (i₂ : GEl (D.I.code.res h))
    (ri₂ : HRel (D.I.code.res h).top (D.I.code.res h).top q (K.refl q) (K.refl q) (M.symm.iTo h i').val i₂.val) :
    HRel ((gW lv D).fam h i₂).code.top ((gW lv D).fam h i).code.top q (K.refl q) (K.refl q)
      (M.symm.toAt lv R.symm V.symm h i' i₂ ri₂ (M.toAt lv R V h i i' ri x)).val x.val := by
  have rI : HRel (D.I.code.res h).top (D.I.code.res h).top q (K.refl q) (K.refl q) i₂.val i.val :=
    ri₂.symm.trans ((R.iInv h h (K.refl q) (K.refl q) _ _ ri).symm.trans (V.inv_to_i h i))
  have E₀ : Cd.eq ((gW lv D).fam h i₂).code.top.code ((gW lv D).fam h i).code.top.code q (K.refl q) (K.refl q) :=
    gW_fam_eq lv D h (K.refl q) i₂ i rI
  have a1 := M.symm.tr_toAt lv R.symm V.symm h i' i₂ ri₂ (M.toAt lv R V h i i' ri x)
  have a2 := (M.tr_toAt lv R V h i i' ri x).2
  have a3 : Cd.rel (WU D).code (WU D).code q h h
      (M.symm.mapS R.symm (tr (M.toAt lv R V h i i' ri x))) (M.symm.mapS R.symm (M.mapS R (tr x))) :=
    mapS_rel (WSig.along_refl D') (WSig.along_refl D) R.symm R.symm R.symm a2
  have a4 := M.mapS_round R V (Cd.el_rel _ (tr_el x))
  have o := Cd.ok_refl _ (WU D).ok q h
  have R'' : HRel (WU D) (WU D) q h h (tr (M.symm.toAt lv R.symm V.symm h i' i₂ ri₂ (M.toAt lv R V h i i' ri x)))
      (tr x) :=
    a1.trans (HRel.trans (a := WU D) (b := WU D) (c := WU D) ⟨o, a3⟩ ⟨o, a4⟩)
  exact hrel_of_tr _ _ (K.refl q) (K.refl q) E₀ R''

end ToAt

section ToAtRel

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u₁} K} {X' : Glue.Level.{v, u₂} K} {p q : K.P}
  {h : K.le q p} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig (glueCore X) p ℓI ℓA ℓB}
  {D' : WSig (glueCore X') p ℓI ℓA ℓB} {D₁ : WSig (glueCore X) q ℓI ℓA ℓB}
  {D₁' : WSig (glueCore X') q ℓI ℓA ℓB} {M : SigMap D D'} {M₁ : SigMap D₁ D₁'} (H : WSig.Along h D D₁)
  (H' : WSig.Along h D' D₁') (R : M.Rel M) (R₁ : M₁.Rel M₁) (R₀ : M.Rel M₁) (V : M.Inv) (V₁ : M₁.Inv)

include H H' R₀ in
/-- **Related elements of the W-types of two related signatures, at two stages, have related images** below both
stages, at related indices. -/
theorem toAt_hrel {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ q) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i : GEl (D.I.code.res hs)) (i' : GEl (D'.I.code.res hs))
    (ri : HRel (D'.I.code.res hs).top (D'.I.code.res hs).top s (K.refl s) (K.refl s) (M.iTo hs i).val i'.val)
    (x : GEl ((gW lv D).fam hs i).code) (i₁ : GEl (D₁.I.code.res hs₁)) (i₁' : GEl (D₁'.I.code.res hs₁))
    (ri₁ : HRel (D₁'.I.code.res hs₁).top (D₁'.I.code.res hs₁).top s₁ (K.refl s₁) (K.refl s₁) (M₁.iTo hs₁ i₁).val
      i₁'.val)
    (x₁ : GEl ((gW lv D₁).fam hs₁ i₁).code)
    (rI' : HRel (D'.I.code.res hs).top (D₁'.I.code.res hs₁).top t kt kt₁ (rs i'.val kt) (rs i₁'.val kt₁))
    (r : HRel ((gW lv D).fam hs i).code.top ((gW lv D₁).fam hs₁ i₁).code.top t kt kt₁ (rs x.val kt)
      (rs x₁.val kt₁)) :
    HRel ((gW lv D').fam hs i').code.top ((gW lv D₁').fam hs₁ i₁').code.top t kt kt₁
      (rs (M.toAt lv R V hs i i' ri x).val kt) (rs (M₁.toAt lv R₁ V₁ hs₁ i₁ i₁' ri₁ x₁).val kt₁) := by
  have E₀ : Cd.eq ((gW lv D').fam hs i').code.top.code ((gW lv D₁').fam hs₁ i₁').code.top.code t kt kt₁ :=
    Cd.eq_trans _ _ _ (gW_fam_eq lv D' hs kt i' (gResEl kt i') (gResEl_hrel kt i'))
      (Cd.eq_trans _ _ _
        (gW_along h lv H' (K.trans kt₁ hs₁) (gResEl kt i') (gResEl kt₁ i₁')
          (toRel ((gResEl_hrel kt i').symm.trans (rI'.trans (gResEl_hrel kt₁ i₁')))))
        (Cd.eq_symm _ _ (gW_fam_eq lv D₁' hs₁ kt₁ i₁' (gResEl kt₁ i₁') (gResEl_hrel kt₁ i₁'))))
  have eW : Cd.eq (WU D').code (WU D₁').code t (K.trans kt hs) (K.trans kt₁ hs₁) :=
    Cd.eq_mono _ _ q h (K.refl q) H'.w_eq t (K.trans kt₁ hs₁)
  have m : Cd.rel (WU D').code (WU D₁').code t (K.trans kt hs) (K.trans kt₁ hs₁) (M.mapS R (rs (tr x) kt))
      (M₁.mapS R₁ (rs (tr x₁) kt₁)) :=
    mapS_rel H H' R R₁ R₀ (tr_of_hrel x x₁ kt kt₁ r).2
  have R' : HRel (WU D') (WU D₁') t (K.trans kt hs) (K.trans kt₁ hs₁)
      (rs (tr (M.toAt lv R V hs i i' ri x)) kt) (rs (tr (M₁.toAt lv R₁ V₁ hs₁ i₁ i₁' ri₁ x₁)) kt₁) :=
    ((M.tr_toAt lv R V hs i i' ri x).mono t kt).trans
      (HRel.trans (a := WU D') (b := WU D₁') (c := WU D₁') ⟨eW, m⟩
        ((M₁.tr_toAt lv R₁ V₁ hs₁ i₁ i₁' ri₁ x₁).symm.mono t kt₁))
  exact hrel_of_tr _ _ kt kt₁ E₀ R'

end ToAtRel

end SigMap

end SheafModel
