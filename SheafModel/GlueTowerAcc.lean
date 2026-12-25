/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTower
import SheafModel.DecoAcc
import SheafModel.GlueAccLoc

/-!
# Accessibility in the models of the towers of the sheaf model

The core of the model of a tower `tw : SheafTower K Goal hG m` is the core of the named codes of the sheaf model of
the level `modelLevelE K`. Accessibility of the sheaf model of the level (`GlueAccLoc.lean`, `GlueAccProp.lean`) is
carried to the named codes (`DecoAcc.lean`):

* `SheafTower.accFamily`, `SheafTower.accRec`: the closure of stagewise accessibility under covers, a family with
  inversion, and its recursor into every level, for every topology;
* `SheafTower.accProp`: accessibility with introduction and induction into the propositions, for every topology;
* `SheafTower.accFormer`, `SheafTower.fullAcc`, `SheafTower.fullModel`: under the shift of the level, the family
  with the recursor has the introduction rule, and the model of the tower is a full model;
* `SheafTower.shift_of_former`, `SheafTower.shift_iff_former`: an introduction rule for the family
  `SheafTower.accFamily` gives the shift of the level, so the shift is equivalent to such a rule.

The shift quantifies over the codes of every level, and in a tower only the propositions and the codes of level
`m + 1` are known to have names. A code of a positive level is a section of codes, so a code of any level is also a
code of level `m + 1` with the same section (`GU.retag`), with the same elements at every stage by definition. A
relation on a code is a relation on the retagged code (`retagRel`), with the same stagewise accessible elements
(`kacc_retag_iff`).
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue

/-! ## A code of any level as a code of a positive level -/

section Retag

variable {K : BasePreorder.{v}} [Topology K] {X : Glue.Level.{v, u} K}

/-- **The code of level `n + 1` with the section of a code of any level.** -/
def GU.retag (n : Nat) {p : K.P} {ℓ : Nat} (A : GU X p ℓ) : GU X p (n + 1) :=
  ⟨A.code, fun e => Nat.noConfusion e⟩

/-- The section of the retagged code is the section of the code. -/
theorem GU.retag_code (n : Nat) {p : K.P} {ℓ : Nat} (A : GU X p ℓ) : (A.retag n).code = A.code :=
  rfl

/-- The elements of the restrictions of the retagged code are those of the restrictions of the code. -/
theorem GU.retag_el (n : Nat) {p : K.P} {ℓ : Nat} (A : GU X p ℓ) {q : K.P} (h : K.le q p) :
    ((glueCore X).S q).El ((glueCore X).resU h (A.retag n)) = ((glueCore X).S q).El ((glueCore X).resU h A) :=
  rfl

/-- **A relation on a code, as a relation on the retagged code**, with the same values. -/
def retagRel (n : Nat) {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) :
    KripkeRelation (glueCore X) (A.retag n) where
  rel := fun h x y => R.rel h x y
  coh := fun h h' x y x' y' r r' => R.coh h h' x y x' y' r r'

/-- An element that is stagewise accessible for the relation on the retagged code is so for the relation. -/
theorem kacc_of_retag (n : Nat) {p : K.P} {ℓ : Nat} {A : GU X p ℓ} {R : KripkeRelation (glueCore X) A} {q : K.P}
    {h : K.le q p} {x : ((glueCore X).S q).El ((glueCore X).resU h (A.retag n))}
    (a : KAcc (glueCore X) (retagRel n R) h x) : KAcc (glueCore X) R h x := by
  induction a with
  | intro h x _ ih => exact KAcc.intro (R := R) h x fun h' y r => ih h' y r

/-- An element that is stagewise accessible for a relation is so for the relation on the retagged code. -/
theorem kacc_retag (n : Nat) {p : K.P} {ℓ : Nat} {A : GU X p ℓ} {R : KripkeRelation (glueCore X) A} {q : K.P}
    {h : K.le q p} {x : ((glueCore X).S q).El ((glueCore X).resU h A)} (a : KAcc (glueCore X) R h x) :
    KAcc (glueCore X) (retagRel n R) h x := by
  induction a with
  | intro h x _ ih => exact KAcc.intro (R := retagRel n R) h x fun h' y r => ih h' y r

/-- **Stagewise accessibility for a relation and for the relation on the retagged code are the same.** -/
theorem kacc_retag_iff (n : Nat) {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A) {q : K.P}
    (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) :
    KAcc (glueCore X) (retagRel n R) h x ↔ KAcc (glueCore X) R h x :=
  ⟨kacc_of_retag n, kacc_retag n⟩

/-- **Accessibility on a cover for a relation and for the relation on the retagged code are the same.** -/
theorem locAcc_retag_iff (n : Nat) {p : K.P} {ℓ : Nat} {A : GU X p ℓ} (R : KripkeRelation (glueCore X) A)
    {q : K.P} (h : K.le q p) (x : ((glueCore X).S q).El ((glueCore X).resU h A)) :
    LocAcc (retagRel n R) h x ↔ LocAcc R h x :=
  ⟨fun H => Loc.mono (fun _ _ a => kacc_of_retag n a) H, fun H => Loc.mono (fun _ _ a => kacc_retag n a) H⟩

end Retag

/-! ## Accessibility in the model of a tower -/

namespace SheafTower

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {Goal : Prop}
  {hG : ∀ p : K.P, Bot p → Goal} {m : Nat} (tw : SheafTower.{v, u} K Goal hG m)

/-- The closure of stagewise accessibility under covers, a family with inversion on the model of a tower. -/
def accFamily : AccFamily tw.model.C :=
  tw.D.accFamily tw.nm0 (glueAccFamily (modelLevelE.{v, u} K))

/-- Its recursor into every level, for every topology. -/
noncomputable def accRec : AccRec tw.model.C tw.accFamily :=
  tw.D.accRec tw.nm0 (glueAccFamily (modelLevelE.{v, u} K)) (glueAccRec (modelLevelE.{v, u} K))

/-- Accessibility with introduction and induction into the propositions, for every topology. -/
def accProp : AccProp tw.model.C :=
  tw.D.accProp tw.nm0 (glueAccProp (modelLevelE.{v, u} K))

/-- Under the shift of the level, the family with the recursor has the introduction rule. -/
def accFormer (hS : Shift (modelLevelE.{v, u} K)) : AccFormer tw.model.C :=
  tw.D.accFormer tw.nm0 (glueAccFormer (modelLevelE.{v, u} K) hS)

/-- The underlying family of `tw.accFormer hS`. -/
theorem accFormer_toAccFamily (hS : Shift (modelLevelE.{v, u} K)) : (tw.accFormer hS).toAccFamily = tw.accFamily :=
  rfl

/-- Under the shift of the level, the model of a tower has accessibility with the recursor into every level. -/
noncomputable def fullAcc (hS : Shift (modelLevelE.{v, u} K)) : FullAcc tw.model.C :=
  FullAcc.ofRec (tw.accFormer hS) tw.accRec

/-- The underlying family of `tw.fullAcc hS`. -/
theorem fullAcc_toAccFamily (hS : Shift (modelLevelE.{v, u} K)) : (tw.fullAcc hS).toAccFamily = tw.accFamily :=
  rfl

/-- The recursor of `tw.fullAcc hS`. -/
theorem fullAcc_toAccRec (hS : Shift (modelLevelE.{v, u} K)) : (tw.fullAcc hS).toAccRec = tw.accRec :=
  rfl

/-- **The model of a tower is a full model under the shift of its level.** -/
noncomputable def fullModel (hS : Shift (modelLevelE.{v, u} K)) : FullModel.{v, max v u + 1} Goal K (m + 1) where
  toFullModelCore := tw.model
  acc := tw.fullAcc hS

/-- The model without accessibility of `tw.fullModel hS` is the model of the tower. -/
theorem fullModel_core (hS : Shift (modelLevelE.{v, u} K)) : (tw.fullModel hS).toFullModelCore = tw.model :=
  rfl

/-- **The introduction rule of the family with the recursor gives the shift**: an introduction rule, as an
operation, for the family `tw.accFamily` gives the shift of the level. A code of any level is retagged to the level
`m + 1`, where every code has a name. -/
theorem shift_of_former (G : AccFormer tw.model.C) (hG' : G.toAccFamily = tw.accFamily) :
    Shift (modelLevelE.{v, u} K) := by
  cases G with
  | mk G' intro =>
    cases hG'
    exact fun {_ _ A} R {_} h x H =>
      (locAcc_retag_iff m R h x).1
        (locAccOfEl (retagRel m R) h x
          (intro (A := ⟨A.retag m, tw.top (A.retag m)⟩) (tw.D.relOfFst tw.nm0 (retagRel m R)) h x
            fun h' y r => elOfLocAcc (retagRel m R) _ y ((locAcc_retag_iff m R _ y).2 (H h' y r))))

/-- **The shift of the level is the introduction rule of the family with the recursor** of the model of a tower. -/
theorem shift_iff_former :
    Shift (modelLevelE.{v, u} K) ↔ Nonempty { G : AccFormer tw.model.C // G.toAccFamily = tw.accFamily } :=
  ⟨fun hS => ⟨⟨tw.accFormer hS, rfl⟩⟩, fun H => H.elim fun G => tw.shift_of_former G.1 G.2⟩

end SheafTower

end SheafModel
