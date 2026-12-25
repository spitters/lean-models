/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueStep
import SheafModel.StepCod
import SheafModel.GlueLiftW2

/-!
# The indexed W-types of two consecutive levels of the sheaf model are isomorphic

For the step `rawStep K Goal hG` between a level of the sheaf model and the level above:

* `StepBase.cup_span`, `StepBase.cdn_span`: the maps of the elements of a step preserve the relation of the
  restrictions of two elements at two stages to a stage below both;
* `sigMap Z`: the map of signatures (`SigMap`) from a signature `Z` of the level to the signature
  `(rawStep K Goal hG).sigB Z` of the level above, with its laws `sigMap_rel` and `sigMap_inv`;
* `wLift lv Z`: the isomorphism of families from the family of the level above of the W-type of `Z` to the W-type
  of the level above of the signature of the level above;
* `wLift_along`: the isomorphisms at two stages restrict to each other;
* `rawWHyp K Goal hG : (rawStep K Goal hG).WHyp`: the comparison of the indexed W-types of the step.

Both directions of `wLift` are the map of the raw trees of `SheafModel/GlueLiftW1.lean`, through
`SigMap.toAt` of `SheafModel/GlueLiftW2.lean`; no recursor of the W-types is used.
-/

set_option autoImplicit false

universe v u w

namespace SheafModel

open Sheaf Sheaf.Glue WModel

/-! ## The maps of the elements of a step, at two stages -/

section Span

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-- The elements of the model above of two elements with related restrictions have related restrictions. -/
theorem StepBase.cup_span {s s₁ t : K.P} (kt : K.le t s) (kt₁ : K.le t s₁) {ℓ : Nat} {A : (S.B.C.S s).U ℓ}
    {X : (S.T.C.S s).U ℓ} {A₁ : (S.B.C.S s₁).U ℓ} {X₁ : (S.T.C.S s₁).U ℓ} (e : (S.B.C.S s).CodeEq A (S.cod X))
    (e₁ : (S.B.C.S s₁).CodeEq A₁ (S.cod X₁)) (y : (S.T.C.S s).El X) (y₁ : (S.T.C.S s₁).El X₁)
    (r : Related (S.T.C.S t) (S.T.C.resEl kt y) (S.T.C.resEl kt₁ y₁)) :
    Related (S.B.C.S t) (S.B.C.resEl kt (S.cup e y)) (S.B.C.resEl kt₁ (S.cup e₁ y₁)) :=
  Related.trans
    (S.cup_res kt e (((S.B.C.S t).codeEq_equiv ℓ).trans (S.B.C.resU_congr kt e) (S.cod_res kt X)) y _
      (Related.refl _))
    (Related.trans ((S.cup_rel _ _ _ _).mpr r)
      (Related.symm (S.cup_res kt₁ e₁
        (((S.B.C.S t).codeEq_equiv ℓ).trans (S.B.C.resU_congr kt₁ e₁) (S.cod_res kt₁ X₁)) y₁ _ (Related.refl _))))

/-- The elements of the model below of two elements with related restrictions have related restrictions. -/
theorem StepBase.cdn_span {s s₁ t : K.P} (kt : K.le t s) (kt₁ : K.le t s₁) {ℓ : Nat} {A : (S.B.C.S s).U ℓ}
    {X : (S.T.C.S s).U ℓ} {A₁ : (S.B.C.S s₁).U ℓ} {X₁ : (S.T.C.S s₁).U ℓ} (e : (S.B.C.S s).CodeEq A (S.cod X))
    (e₁ : (S.B.C.S s₁).CodeEq A₁ (S.cod X₁)) (x : (S.B.C.S s).El A) (x₁ : (S.B.C.S s₁).El A₁)
    (r : Related (S.B.C.S t) (S.B.C.resEl kt x) (S.B.C.resEl kt₁ x₁)) :
    Related (S.T.C.S t) (S.T.C.resEl kt (S.cdn e x)) (S.T.C.resEl kt₁ (S.cdn e₁ x₁)) :=
  Related.trans
    (S.cdn_res kt e (((S.B.C.S t).codeEq_equiv ℓ).trans (S.B.C.resU_congr kt e) (S.cod_res kt X)) x _
      (Related.refl _))
    (Related.trans ((S.cdn_rel _ _ _ _).mpr r)
      (Related.symm (S.cdn_res kt₁ e₁
        (((S.B.C.S t).codeEq_equiv ℓ).trans (S.B.C.resU_congr kt₁ e₁) (S.cod_res kt₁ X₁)) x₁ _ (Related.refl _))))

end Span

namespace WLift

/-! ## The relation of two elements of one level at two stages -/

section Bridge

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K} {s s₁ t : K.P} {ℓ : Nat}

/-- Two elements at two stages that are related below both stages have related restrictions. -/
theorem spanTo (kt : K.le t s) (kt₁ : K.le t s₁) {A : GU X s ℓ} {A₁ : GU X s₁ ℓ} {x : GEl A.code}
    {x₁ : GEl A₁.code} (r : HRel A.code.top A₁.code.top t kt kt₁ (rs x.val kt) (rs x₁.val kt₁)) :
    Related (glueSetoid X t) (A := A.res kt) (B := A₁.res kt₁) (gResEl kt x) (gResEl kt₁ x₁) :=
  toRel ((gResEl_hrel kt x).symm.trans (r.trans (gResEl_hrel kt₁ x₁)))

/-- Two elements at two stages with related restrictions are related below both stages. -/
theorem spanOf (kt : K.le t s) (kt₁ : K.le t s₁) {A : GU X s ℓ} {A₁ : GU X s₁ ℓ} {x : GEl A.code}
    {x₁ : GEl A₁.code}
    (r : Related (glueSetoid X t) (A := A.res kt) (B := A₁.res kt₁) (gResEl kt x) (gResEl kt₁ x₁)) :
    HRel A.code.top A₁.code.top t kt kt₁ (rs x.val kt) (rs x₁.val kt₁) :=
  (gResEl_hrel kt x).trans ((ofRel r).trans (gResEl_hrel kt₁ x₁).symm)

end Bridge

/-! ## The map of signatures of the step -/

section Raw

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

set_option quotPrecheck false in
/-- The step between the level and the level above. -/
local notation "𝕊" => rawStep (XE := XE) K Goal hG

/-- The elements of the level above of two elements of the level, related below two stages, are related there. -/
theorem rawCup_hrel {s s₁ t : K.P} (kt : K.le t s) (kt₁ : K.le t s₁) {ℓ : Nat}
    {A : GU (nextLevel.{v, u} K) s ℓ} {Y : GU (modelLevelE.{v, u} K) s ℓ} {A₁ : GU (nextLevel.{v, u} K) s₁ ℓ}
    {Y₁ : GU (modelLevelE.{v, u} K) s₁ ℓ} (e : ((nextCore.{v, u} K).S s).CodeEq A ((𝕊).cod Y))
    (e₁ : ((nextCore.{v, u} K).S s₁).CodeEq A₁ ((𝕊).cod Y₁)) (y : GEl Y.code) (y₁ : GEl Y₁.code)
    (r : HRel Y.code.top Y₁.code.top t kt kt₁ (rs y.val kt) (rs y₁.val kt₁)) :
    HRel A.code.top A₁.code.top t kt kt₁ (rs ((𝕊).cup e y).val kt) (rs ((𝕊).cup e₁ y₁).val kt₁) :=
  spanOf kt kt₁ ((𝕊).cup_span kt kt₁ e e₁ y y₁ (spanTo kt kt₁ r))

/-- The elements of the level of two elements of the level above, related below two stages, are related there. -/
theorem rawCdn_hrel {s s₁ t : K.P} (kt : K.le t s) (kt₁ : K.le t s₁) {ℓ : Nat}
    {A : GU (nextLevel.{v, u} K) s ℓ} {Y : GU (modelLevelE.{v, u} K) s ℓ} {A₁ : GU (nextLevel.{v, u} K) s₁ ℓ}
    {Y₁ : GU (modelLevelE.{v, u} K) s₁ ℓ} (e : ((nextCore.{v, u} K).S s).CodeEq A ((𝕊).cod Y))
    (e₁ : ((nextCore.{v, u} K).S s₁).CodeEq A₁ ((𝕊).cod Y₁)) (x : GEl A.code) (x₁ : GEl A₁.code)
    (r : HRel A.code.top A₁.code.top t kt kt₁ (rs x.val kt) (rs x₁.val kt₁)) :
    HRel Y.code.top Y₁.code.top t kt kt₁ (rs ((𝕊).cdn e x).val kt) (rs ((𝕊).cdn e₁ x₁).val kt₁) :=
  spanOf kt kt₁ ((𝕊).cdn_span kt kt₁ e e₁ x x₁ (spanTo kt kt₁ r))

variable {p : K.P} {ℓI ℓA ℓB : Nat} (Z : WSig (modelCoreE.{v, u} K) p ℓI ℓA ℓB)

/-- The code of the shapes at the index of the level of the index of the level above of an index is the code of
the shapes at the index. -/
theorem sigMap_aEq {s : K.P} (hs : K.le s p) (i : GEl (Z.I.code.res hs)) :
    ((nextCore.{v, u} K).S s).CodeEq
      ((𝕊).cod (Z.A.fam hs ((𝕊).cdn ((𝕊).cod_res hs Z.I) ((𝕊).cup ((𝕊).cod_res hs Z.I) i))))
      ((𝕊).cod (Z.A.fam hs i)) :=
  ((𝕊).cod_eq _ _).mpr (Z.A.fam_related hs ((𝕊).cdn_cup (X := Z.I.res hs) _ _ i))

/-- The shape of the level of the shape of the level above of a shape is related to the shape. -/
theorem sigMap_aRel {s : K.P} (hs : K.le s p) (i : GEl (Z.I.code.res hs)) (a : GEl (Z.A.fam hs i).code) :
    Related ((modelCoreE.{v, u} K).S s)
      ((𝕊).fdn Z.A hs ((𝕊).cup ((𝕊).cod_res hs Z.I) i) ((𝕊).cup (sigMap_aEq Goal hG Z hs i) a)) a :=
  Related.trans (((𝕊).cdn_rel _ (sigMap_aEq Goal hG Z hs i) _ _).mpr (Related.refl _)) ((𝕊).cdn_cup _ _ a)

/-- The code of the positions at the images of an index and of a shape is the code of the positions. -/
theorem sigMap_bEq {s : K.P} (hs : K.le s p) (i : GEl (Z.I.code.res hs)) (a : GEl (Z.A.fam hs i).code) :
    ((nextCore.{v, u} K).S s).CodeEq
      (((𝕊).sigB Z).B hs ((𝕊).cup ((𝕊).cod_res hs Z.I) i) ((𝕊).cup (sigMap_aEq Goal hG Z hs i) a))
      ((𝕊).cod (Z.B hs i a)) :=
  ((𝕊).cod_eq _ _).mpr (Z.B_resp hs _ i _ a ((𝕊).cdn_cup (X := Z.I.res hs) _ _ i) (sigMap_aRel Goal hG Z hs i a))

/-- **The map of signatures of the step**, from a signature of the level to its signature of the level above. -/
def sigMap : SigMap (X := modelLevelE.{v, u} K) (X' := nextLevel.{v, u} K) Z ((𝕊).sigB Z) where
  iTo := fun {_} hs i => (𝕊).cup ((𝕊).cod_res hs Z.I) i
  iInv := fun {_} hs i' => (𝕊).cdn ((𝕊).cod_res hs Z.I) i'
  aTo := fun {_} hs i a => (𝕊).cup (sigMap_aEq Goal hG Z hs i) a
  aInv := fun {_} hs i' a' => (𝕊).fdn Z.A hs i' a'
  bBack := fun {_} hs i a b' => (𝕊).cdn (sigMap_bEq Goal hG Z hs i a) b'
  bFwd := fun {_} _ _ _ c => (𝕊).cup (((nextCore.{v, u} K).S _).codeEq_refl _) c

/-- **The maps of signatures of the step of two signatures preserve the relations.** -/
theorem sigMap_rel {p₁ : K.P} (Z₁ : WSig (modelCoreE.{v, u} K) p₁ ℓI ℓA ℓB) :
    (sigMap Goal hG Z).Rel (sigMap Goal hG Z₁) where
  iTo := fun hs hs₁ kt kt₁ i i₁ r =>
    rawCup_hrel Goal hG kt kt₁ (A := ((𝕊).sigB Z).I.res hs) (Y := Z.I.res hs) (A₁ := ((𝕊).sigB Z₁).I.res hs₁)
      (Y₁ := Z₁.I.res hs₁) ((𝕊).cod_res hs Z.I) ((𝕊).cod_res hs₁ Z₁.I) i i₁ r
  iInv := fun hs hs₁ kt kt₁ i' i₁' r =>
    rawCdn_hrel Goal hG kt kt₁ (A := ((𝕊).sigB Z).I.res hs) (Y := Z.I.res hs) (A₁ := ((𝕊).sigB Z₁).I.res hs₁)
      (Y₁ := Z₁.I.res hs₁) ((𝕊).cod_res hs Z.I) ((𝕊).cod_res hs₁ Z₁.I) i' i₁' r
  aTo := fun hs hs₁ kt kt₁ i i₁ a a₁ _ r =>
    rawCup_hrel Goal hG kt kt₁ (sigMap_aEq Goal hG Z hs i) (sigMap_aEq Goal hG Z₁ hs₁ i₁) a a₁ r
  aInv := fun hs hs₁ kt kt₁ i' i₁' a' a₁' _ r =>
    rawCdn_hrel Goal hG kt kt₁ (A := ((𝕊).sigB Z).A.fam hs i') (A₁ := ((𝕊).sigB Z₁).A.fam hs₁ i₁')
      (((nextCore.{v, u} K).S _).codeEq_refl _) (((nextCore.{v, u} K).S _).codeEq_refl _) a' a₁' r
  bBack := fun hs hs₁ kt kt₁ i i₁ a a₁ b' b₁' _ _ r =>
    rawCdn_hrel Goal hG kt kt₁ (sigMap_bEq Goal hG Z hs i a) (sigMap_bEq Goal hG Z₁ hs₁ i₁ a₁) b' b₁' r
  bFwd := fun hs hs₁ kt kt₁ i' i₁' a' a₁' c c₁ _ _ r =>
    rawCup_hrel Goal hG kt kt₁ (A := ((𝕊).sigB Z).B hs i' a') (A₁ := ((𝕊).sigB Z₁).B hs₁ i₁' a₁')
      (((nextCore.{v, u} K).S _).codeEq_refl _) (((nextCore.{v, u} K).S _).codeEq_refl _) c c₁ r

/-- **The two directions of the map of signatures of the step are inverse to each other.** -/
theorem sigMap_inv : (sigMap Goal hG Z).Inv where
  inv_to_i := fun hs i => ofRel ((𝕊).cdn_cup (X := Z.I.res hs) _ _ i)
  to_inv_i := fun hs i' => ofRel ((𝕊).cup_cdn (X := Z.I.res hs) ((𝕊).cod_res hs Z.I) ((𝕊).cod_res hs Z.I) i')
  inv_to_a := fun hs i a => ofRel (sigMap_aRel Goal hG Z hs i a)
  to_inv_a := fun hs i' a' => ofRel ((𝕊).cup_cdn (((nextCore.{v, u} K).S _).codeEq_refl _)
    (sigMap_aEq Goal hG Z hs ((𝕊).cdn ((𝕊).cod_res hs Z.I) i')) a')
  back_fwd := fun hs i a _ _ b' c _ _ r => ofRel (Related.trans
    (((𝕊).cdn_rel (sigMap_bEq Goal hG Z hs i a) (((nextCore.{v, u} K).S _).codeEq_refl _) b' _).mpr (toRel r))
    ((𝕊).cdn_cup _ _ c))
  fwd_back := fun hs i a _ _ b' c _ _ r => ofRel (Related.trans
    (((𝕊).cup_rel (((nextCore.{v, u} K).S _).codeEq_refl _) (sigMap_bEq Goal hG Z hs i a) c _).mpr (toRel r))
    ((𝕊).cup_cdn (sigMap_bEq Goal hG Z hs i a) (sigMap_bEq Goal hG Z hs i a) b'))
  src_to := fun hs i a b' => ofRel (((𝕊).cup_rel ((𝕊).cod_res hs Z.I) ((𝕊).cod_res hs Z.I) _ _).mpr
    (Z.src_resp hs _ _ _ _ _ _ (Related.symm ((𝕊).cdn_cup (X := Z.I.res hs) _ _ i))
      (Related.symm (sigMap_aRel Goal hG Z hs i a))
      (((𝕊).cdn_rel (sigMap_bEq Goal hG Z hs i a) (((nextCore.{v, u} K).S _).codeEq_refl _) b' b').mpr
        (Related.refl (S := (nextCore.{v, u} K).S _) b'))))
  src_inv := fun hs _ _ c => ofRel (Related.trans ((𝕊).cdn_cup (X := Z.I.res hs) _ _ _)
    (Z.src_resp hs _ _ _ _ _ _ (Related.refl _) (Related.refl _) ((𝕊).cdn_cup _ _ c)))

/-! ## The two maps of the elements of the W-types -/

variable {ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)

/-- **The element of the W-type of the level above of an element of the family of the level above of the W-type
of the level.** -/
def wTo {q : K.P} (h : K.le q p) (i : GEl (((𝕊).sigB Z).I.code.res h))
    (x : GEl (((𝕊).famB (gW lv Z)).fam h i).code) : GEl ((gW lv ((𝕊).sigB Z)).fam h i).code :=
  (sigMap Goal hG Z).toAt lv (sigMap_rel Goal hG Z Z) (sigMap_inv Goal hG Z) h ((𝕊).cdn ((𝕊).cod_res h Z.I) i) i
    (ofRel ((𝕊).cup_cdn (X := Z.I.res h) ((𝕊).cod_res h Z.I) ((𝕊).cod_res h Z.I) i))
    ((𝕊).cdn (((nextCore.{v, u} K).S _).codeEq_refl _) x)

/-- **The element of the family of the level above of the W-type of the level of an element of the W-type of the
level above.** -/
def wInv {q : K.P} (h : K.le q p) (i : GEl (((𝕊).sigB Z).I.code.res h))
    (y : GEl ((gW lv ((𝕊).sigB Z)).fam h i).code) : GEl (((𝕊).famB (gW lv Z)).fam h i).code :=
  (𝕊).cup (((nextCore.{v, u} K).S _).codeEq_refl _)
    ((sigMap Goal hG Z).symm.toAt lv (sigMap_rel Goal hG Z Z).symm (sigMap_inv Goal hG Z).symm h i
      ((𝕊).cdn ((𝕊).cod_res h Z.I) i)
      (ofRel (A := Z.I.res h) (B := Z.I.res h)
        (Related.refl (S := (modelCoreE.{v, u} K).S _) ((𝕊).cdn ((𝕊).cod_res h Z.I) i))) y)

variable {Z} {q : K.P} {h : K.le q p} {Z₁ : WSig (modelCoreE.{v, u} K) q ℓI ℓA ℓB} (c : WSig.Along h Z Z₁)

include c in
/-- Related elements at related indices, for two related signatures at two stages, have related images. -/
theorem wTo_hrel {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ q) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i : GEl (((𝕊).sigB Z).I.code.res hs)) (i₁ : GEl (((𝕊).sigB Z₁).I.code.res hs₁))
    (x : GEl (((𝕊).famB (gW lv Z)).fam hs i).code) (x₁ : GEl (((𝕊).famB (gW lv Z₁)).fam hs₁ i₁).code)
    (ri : HRel (((𝕊).sigB Z).I.code.res hs).top (((𝕊).sigB Z₁).I.code.res hs₁).top t kt kt₁ (rs i.val kt)
      (rs i₁.val kt₁))
    (rx : HRel (((𝕊).famB (gW lv Z)).fam hs i).code.top (((𝕊).famB (gW lv Z₁)).fam hs₁ i₁).code.top t kt kt₁
      (rs x.val kt) (rs x₁.val kt₁)) :
    HRel ((gW lv ((𝕊).sigB Z)).fam hs i).code.top ((gW lv ((𝕊).sigB Z₁)).fam hs₁ i₁).code.top t kt kt₁
      (rs (wTo Goal hG Z lv hs i x).val kt) (rs (wTo Goal hG Z₁ lv hs₁ i₁ x₁).val kt₁) :=
  SigMap.toAt_hrel lv c ((𝕊).sigB_along h c) (sigMap_rel Goal hG Z Z) (sigMap_rel Goal hG Z₁ Z₁)
    (sigMap_rel Goal hG Z Z₁) (sigMap_inv Goal hG Z) (sigMap_inv Goal hG Z₁) hs hs₁ kt kt₁ _ i _ _ _ i₁ _ _ ri
    (rawCdn_hrel Goal hG kt kt₁ (A := ((𝕊).famB (gW lv Z)).fam hs i) (A₁ := ((𝕊).famB (gW lv Z₁)).fam hs₁ i₁)
      (((nextCore.{v, u} K).S _).codeEq_refl _) (((nextCore.{v, u} K).S _).codeEq_refl _) x x₁ rx)

include c in
/-- Related elements at related indices, for two related signatures at two stages, have related images in the
other direction. -/
theorem wInv_hrel {s s₁ t : K.P} (hs : K.le s p) (hs₁ : K.le s₁ q) (kt : K.le t s) (kt₁ : K.le t s₁)
    (i : GEl (((𝕊).sigB Z).I.code.res hs)) (i₁ : GEl (((𝕊).sigB Z₁).I.code.res hs₁))
    (y : GEl ((gW lv ((𝕊).sigB Z)).fam hs i).code) (y₁ : GEl ((gW lv ((𝕊).sigB Z₁)).fam hs₁ i₁).code)
    (ri : HRel (((𝕊).sigB Z).I.code.res hs).top (((𝕊).sigB Z₁).I.code.res hs₁).top t kt kt₁ (rs i.val kt)
      (rs i₁.val kt₁))
    (ry : HRel ((gW lv ((𝕊).sigB Z)).fam hs i).code.top ((gW lv ((𝕊).sigB Z₁)).fam hs₁ i₁).code.top t kt kt₁
      (rs y.val kt) (rs y₁.val kt₁)) :
    HRel (((𝕊).famB (gW lv Z)).fam hs i).code.top (((𝕊).famB (gW lv Z₁)).fam hs₁ i₁).code.top t kt kt₁
      (rs (wInv Goal hG Z lv hs i y).val kt) (rs (wInv Goal hG Z₁ lv hs₁ i₁ y₁).val kt₁) :=
  rawCup_hrel Goal hG kt kt₁ (A := ((𝕊).famB (gW lv Z)).fam hs i) (A₁ := ((𝕊).famB (gW lv Z₁)).fam hs₁ i₁)
    (((nextCore.{v, u} K).S _).codeEq_refl _) (((nextCore.{v, u} K).S _).codeEq_refl _) _ _
    (SigMap.toAt_hrel lv ((𝕊).sigB_along h c) c (sigMap_rel Goal hG Z Z).symm (sigMap_rel Goal hG Z₁ Z₁).symm
      (sigMap_rel Goal hG Z Z₁).symm (sigMap_inv Goal hG Z).symm (sigMap_inv Goal hG Z₁).symm hs hs₁ kt kt₁ i _ _ y
      i₁ _ _ y₁
      (rawCdn_hrel Goal hG kt kt₁ (A := ((𝕊).sigB Z).I.res hs) (Y := Z.I.res hs) (A₁ := ((𝕊).sigB Z₁).I.res hs₁)
        (Y₁ := Z₁.I.res hs₁) ((𝕊).cod_res hs Z.I) ((𝕊).cod_res hs₁ Z₁.I) i i₁ ri) ry)

end Raw

end WLift

/-! ## The isomorphism of the W-types -/

section Main

open WLift

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

set_option quotPrecheck false in
/-- The step between the level and the level above. -/
local notation "𝕊" => rawStep (XE := XE) K Goal hG

/-- **The indexed W-types of two consecutive levels of the sheaf model are isomorphic**: the family of the level
above of the W-type of a signature of the level is isomorphic to the W-type of the level above of the signature of
the level above. Both maps are the map of the raw trees. -/
def wLift {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (Z : WSig (modelCoreE.{v, u} K) p ℓI ℓA ℓB) :
    FamIso (nextCore.{v, u} K) ((rawStep.{v, u} K Goal hG).famB ((glueFullW (modelLevelE.{v, u} K)).w lv Z))
      ((glueFullW (nextLevel.{v, u} K)).w lv ((rawStep.{v, u} K Goal hG).sigB Z)) where
  to := fun {_} h i x => wTo Goal hG Z lv h i x
  inv := fun {_} h i y => wInv Goal hG Z lv h i y
  to_res := fun {_ _} h h' i x i' x' ri rx => toAlong
    (wTo_hrel Goal hG lv (WSig.along_refl Z) h (K.trans h' h) h' (K.refl _) i i' x x' (ofAlong ri) (ofAlong rx))
  inv_res := fun {_ _} h h' i y i' y' ri ry => toAlong
    (wInv_hrel Goal hG lv (WSig.along_refl Z) h (K.trans h' h) h' (K.refl _) i i' y y' (ofAlong ri) (ofAlong ry))
  to_rel := fun {_} h i i' x x' ri rx => toRel
    (wTo_hrel Goal hG lv (WSig.along_refl Z) h h (K.refl _) (K.refl _) i i' x x' (ofRel ri) (ofRel rx))
  inv_rel := fun {_} h i i' y y' ri ry => toRel
    (wInv_hrel Goal hG lv (WSig.along_refl Z) h h (K.refl _) (K.refl _) i i' y y' (ofRel ri) (ofRel ry))
  inv_to := fun {_} h i x => Related.trans
    (((𝕊).cup_rel (((nextCore.{v, u} K).S _).codeEq_refl _) (((nextCore.{v, u} K).S _).codeEq_refl _) _ _).mpr
      (toRel (SigMap.toAt_round lv (sigMap Goal hG Z) (sigMap_rel Goal hG Z Z) (sigMap_inv Goal hG Z) h
        ((𝕊).cdn ((𝕊).cod_res h Z.I) i) i _ ((𝕊).cdn (((nextCore.{v, u} K).S _).codeEq_refl _) x)
        ((𝕊).cdn ((𝕊).cod_res h Z.I) i) _)))
    ((𝕊).cup_cdn (((nextCore.{v, u} K).S _).codeEq_refl _) (((nextCore.{v, u} K).S _).codeEq_refl _) x)
  to_inv := fun {q} h i y => by
    have ri : HRel (((𝕊).sigB Z).I.code.res h).top (((𝕊).sigB Z).I.code.res h).top q (K.refl q) (K.refl q)
        ((sigMap Goal hG Z).iTo h ((𝕊).cdn ((𝕊).cod_res h Z.I) i)).val i.val :=
      ofRel ((𝕊).cup_cdn (X := Z.I.res h) ((𝕊).cod_res h Z.I) ((𝕊).cod_res h Z.I) i)
    have rc : HRel (Z.I.code.res h).top (Z.I.code.res h).top q (K.refl q) (K.refl q)
        ((sigMap Goal hG Z).symm.iTo h i).val ((𝕊).cdn ((𝕊).cod_res h Z.I) i).val :=
      ofRel (A := Z.I.res h) (B := Z.I.res h)
        (Related.refl (S := (modelCoreE.{v, u} K).S _) ((𝕊).cdn ((𝕊).cod_res h Z.I) i))
    have a : HRel ((gW lv ((𝕊).sigB Z)).fam h i).code.top ((gW lv ((𝕊).sigB Z)).fam h i).code.top q (K.refl q)
        (K.refl q) (wTo Goal hG Z lv h i (wInv Goal hG Z lv h i y)).val
        ((sigMap Goal hG Z).toAt lv (sigMap_rel Goal hG Z Z) (sigMap_inv Goal hG Z) h
          ((𝕊).cdn ((𝕊).cod_res h Z.I) i) i ri
          ((sigMap Goal hG Z).symm.toAt lv (sigMap_rel Goal hG Z Z).symm (sigMap_inv Goal hG Z).symm h i
            ((𝕊).cdn ((𝕊).cod_res h Z.I) i) rc y)).val :=
      SigMap.toAt_hrel lv (WSig.along_refl Z) (WSig.along_refl ((𝕊).sigB Z)) (sigMap_rel Goal hG Z Z)
        (sigMap_rel Goal hG Z Z) (sigMap_rel Goal hG Z Z) (sigMap_inv Goal hG Z) (sigMap_inv Goal hG Z) h h
        (K.refl q) (K.refl q) ((𝕊).cdn ((𝕊).cod_res h Z.I) i) i ri _ ((𝕊).cdn ((𝕊).cod_res h Z.I) i) i ri
        ((sigMap Goal hG Z).symm.toAt lv (sigMap_rel Goal hG Z Z).symm (sigMap_inv Goal hG Z).symm h i
          ((𝕊).cdn ((𝕊).cod_res h Z.I) i) rc y)
        (ofRel (A := ((𝕊).sigB Z).I.res h) (B := ((𝕊).sigB Z).I.res h)
          (Related.refl (S := (nextCore.{v, u} K).S _) i))
        (ofRel ((𝕊).cdn_cup _ _ _))
    exact toRel (a.trans
      (SigMap.toAt_round lv (sigMap Goal hG Z).symm (sigMap_rel Goal hG Z Z).symm (sigMap_inv Goal hG Z).symm h i
        ((𝕊).cdn ((𝕊).cod_res h Z.I) i) rc y i ri))

/-- **The isomorphisms of the W-types of two related signatures at two stages restrict to each other.** -/
theorem wLift_along {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {Z : WSig (modelCoreE.{v, u} K) p ℓI ℓA ℓB} {Z₁ : WSig (modelCoreE.{v, u} K) q ℓI ℓA ℓB}
    (c : WSig.Along h Z Z₁) : FamIso.Along h (wLift Goal hG lv Z) (wLift Goal hG lv Z₁) where
  to := fun {_} h' i x i₁ x₁ ri rx => toRel
    (wTo_hrel Goal hG lv c (K.trans h' h) h' (K.refl _) (K.refl _) i i₁ x x₁ (ofRel ri) (ofRel rx))
  inv := fun {_} h' i y i₁ y₁ ri ry => toRel
    (wInv_hrel Goal hG lv c (K.trans h' h) h' (K.refl _) (K.refl _) i i₁ y y₁ (ofRel ri) (ofRel ry))

end Main

/-- **The comparison of the indexed W-types of the step between a level of the sheaf model and the level
above.** -/
def rawWHyp (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K] (Goal : Prop)
    (hG : ∀ p : K.P, Bot p → Goal) : (rawStep.{v, u} K Goal hG).WHyp where
  w := fun {_ _ _ _ _} lv Z => wLift Goal hG lv Z
  w_along := fun {_ _} h {_ _ _ _} lv {_ _} c => wLift_along Goal hG h lv c

end SheafModel
