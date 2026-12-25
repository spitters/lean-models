/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf
import Accessibility
import FilterQuotient
import Realizability
import Sheaf
import Constructible
import Constructive
import SheafModel

/-!
# The axioms of the main theorems

The theorems of all sections but the last two do not use `Classical.choice`. Where a theorem on the constructible hierarchy
needs excluded middle or unique choice, they are hypotheses of the statement. The theorems on the hierarchy along the
ordinals of a universe have no such hypotheses and use `Classical.choice`; so do the structure of `Acc`, excluded middle in the
realizability model and the theorems that a model has no universes.
-/

/-! ## Models of Lean's type theory -/

/-- info: 'Cwf.Model.omegaEquiv' does not depend on any axioms -/
#guard_msgs in #print axioms Cwf.Model.omegaEquiv

/-- info: 'Cwf.CwF.prod' does not depend on any axioms -/
#guard_msgs in #print axioms Cwf.CwF.prod

/-- info: 'Cwf.Model.familyModel' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.Model.familyModel

/-- info: 'Cwf.SetCwF.cwf' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.SetCwF.cwf

/-- info: 'Cwf.GpdCwF.cwf' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.GpdCwF.cwf

/-- info: 'Cwf.ContF.cwf' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.ContF.cwf

/-- info: 'Cwf.intId_not_from_reflection' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.intId_not_from_reflection

/-! ## Gluing and the relational model -/

/-- info: 'Cwf.glueCwF' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.glueCwF

/-- info: 'Cwf.gluePi' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.gluePi

/-- info: 'Cwf.gsubTy_glueSigTy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cwf.gsubTy_glueSigTy

/-- info: 'Cwf.glueFst_gluePair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cwf.glueFst_gluePair

/-- info: 'Cwf.glueSnd_gluePair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cwf.glueSnd_gluePair

/-- info: 'Cwf.gluePair_fst_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cwf.gluePair_fst_snd

/-- info: 'Cwf.relCwF' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Cwf.relCwF

/-! ## Inductive families -/

/-- info: 'Cwf.CwF.dependentRec' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cwf.CwF.dependentRec

/-- info: 'Cwf.CwF.dependentRec_ι' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cwf.CwF.dependentRec_ι

/-- info: 'Cwf.Model.isSubsingleton_inductive' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cwf.Model.isSubsingleton_inductive

/-- info: 'Cwf.Model.accPropRec' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cwf.Model.accPropRec

/-! ## Filter quotients -/

/-- info: 'Cwf.Model.filterModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cwf.Model.filterModel

/-- info: 'Cwf.Model.quotientMapModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cwf.Model.quotientMapModel

/-- info: 'Cwf.CwF.filterInductive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cwf.CwF.filterInductive

/-! ## Realizability -/

/-- info: 'ApplicativeStructure.PCA.abs_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms ApplicativeStructure.PCA.abs_spec

/-- info: 'Realizability.assemblyModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Realizability.assemblyModel

/-- info: 'Realizability.inductiveF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Realizability.inductiveF

/-- info: 'ApplicativeStructure.PCA.fixpoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms ApplicativeStructure.PCA.fixpoint

/-- info: 'Realizability.no_omegaF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Realizability.no_omegaF

/-! ## Sheaves of setoids -/

/-- info: 'Sheaf.Ty.IsSheaf.pi' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Ty.IsSheaf.pi

/-- info: 'Sheaf.Ty.IsSheaf.sigma' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Ty.IsSheaf.sigma

/-- info: 'Sheaf.Ty.IsSheaf.id' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Ty.IsSheaf.id

/-- info: 'Sheaf.WInstances.W_not_sheaf' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.WInstances.W_not_sheaf

/-- info: 'Sheaf.Ty.IsSheaf.sheafify' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Ty.IsSheaf.sheafify

/-- info: 'Sheaf.Tm.sheafInd' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Tm.sheafInd

/-- info: 'Sheaf.Tm.sheafInd_eta' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Tm.sheafInd_eta

/-- info: 'Sheaf.Tm.sheafInd_unique' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Tm.sheafInd_unique

/-- info: 'Sheaf.Ty.IsSheaf.omegaClosed' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Ty.IsSheaf.omegaClosed

/-- info: 'Sheaf.ClosedPred.ofChar_char' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.ClosedPred.ofChar_char

/-- info: 'Sheaf.ClosedPred.char_ofChar' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.ClosedPred.char_ofChar

/-- info: 'Sheaf.Ty.IsSheaf.sheafUniverse' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Ty.IsSheaf.sheafUniverse

/-- info: 'Sheaf.glueCode_amalg' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.glueCode_amalg

/-- info: 'Sheaf.glueCode_unique' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.glueCode_unique

/-- info: 'Sheaf.ElSheaf.sigmaIso' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.ElSheaf.sigmaIso

/-- info: 'Sheaf.ElSheaf.idIso' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.ElSheaf.idIso

/-- info: 'Sheaf.ElSheaf.piIso' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.ElSheaf.piIso

/-- info: 'Sheaf.Ty.IsSheaf.omegaStable' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Ty.IsSheaf.omegaStable

/-- info: 'Sheaf.Tm.stable_dne' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Tm.stable_dne

/-- info: 'Sheaf.Tm.stable_em' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Tm.stable_em

/-- info: 'Sheaf.Tm.doubleNegElim_of_em' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.Tm.doubleNegElim_of_em

/-- info: 'Sheaf.dne_of_doubleNegElim' does not depend on any axioms -/
#guard_msgs in #print axioms Sheaf.dne_of_doubleNegElim

/-! ## The sheaf model with `propext` and double-negation elimination -/

/-- info: 'SheafModel.friedmanFragmentModel' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.friedmanFragmentModel

/-- info: 'SheafModel.friedmanFragmentModel_boolean' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.friedmanFragmentModel_boolean

/-- info: 'SheafModel.sheafTowerLift' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.sheafTowerLift

/-- info: 'SheafModel.soundness' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.soundness

/-- info: 'SheafModel.valid_propext_dne' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.valid_propext_dne

/-- info: 'SheafModel.sigma01_of_propext_dne' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.sigma01_of_propext_dne

/-- info: 'SheafModel.pi02_of_propext_dne' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.pi02_of_propext_dne

/-- info: 'SheafModel.consistent_propext_dne' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.consistent_propext_dne

/-! ## Full models: soundness, presheaves and sheaves with one to four universes -/

/-- info: 'SheafModel.Full.soundness_of_le' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.Full.soundness_of_le

/-- info: 'SheafModel.presheafFull' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.presheafFull

/-- info: 'SheafModel.presheafFull2' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.presheafFull2

/-- info: 'SheafModel.presheafFull3' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.presheafFull3

/-- info: 'SheafModel.presheafFull4' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.presheafFull4

/-- info: 'SheafModel.sheafFullCore' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.sheafFullCore

/-- info: 'SheafModel.SheafTower.step' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.SheafTower.step

/-- info: 'SheafModel.sheafModel2' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.sheafModel2

/-- info: 'SheafModel.sheafModel3' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.sheafModel3

/-- info: 'SheafModel.sheafModel4' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.sheafModel4

/-- info: 'SheafModel.SheafTower.accRec' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.SheafTower.accRec

/-- info: 'SheafModel.SheafTower.shift_iff_former' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.SheafTower.shift_iff_former

/-- info: 'SheafModel.shift_triv' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.shift_triv

/-- info: 'SheafModel.nnModel4_em' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.nnModel4_em

/-- info: 'SheafModel.friedmanModel4_em' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.friedmanModel4_em

/-- info: 'SheafModel.Full.four_lt_universes_of_false' does not depend on any axioms -/
#guard_msgs in #print axioms SheafModel.Full.four_lt_universes_of_false

/-! ## The type theory with `propext` and `choice` -/

/-- info: 'Constructive.pi02_of_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.pi02_of_choice

/-- info: 'Constructive.pi02_of_propext_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.pi02_of_propext_choice

/-- info: 'Constructive.consistent_propext_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.consistent_propext_choice

/-- info: 'TypeTheory.choice_top_not_derivable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TypeTheory.choice_top_not_derivable

/-- info: 'Constructive.conservative_of_usable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.conservative_of_usable

/-! ## The type theory with `propext` and `choice`: two and three universes -/

/-- info: 'Constructive.three_without_collection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.three_without_collection

/-- info: 'Constructive.two_without_collection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.two_without_collection

/-! ## Four universes and more, from Collection for sets -/

/-- info: 'Constructive.pi02_of_collection_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.pi02_of_collection_four

/-- info: 'Constructive.pi02_of_collection_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.pi02_of_collection_five

/-- info: 'Constructible.Modal.collection_of_choice' does not depend on any axioms -/
#guard_msgs in #print axioms Constructible.Modal.collection_of_choice

/-- info: 'Constructible.Modal.invariantCollection_iff_regular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Modal.invariantCollection_iff_regular

/-- info: 'Constructible.Modal.setCollection_iff_rankBound' does not depend on any axioms -/
#guard_msgs in #print axioms Constructible.Modal.setCollection_iff_rankBound

/-! ### The steps of the interpretation -/

/-- info: 'TypeTheory.Shape.shape_sort2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TypeTheory.Shape.shape_sort2

/-- info: 'Constructible.Modal.theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Modal.theta

/-- info: 'Constructible.Modal.powData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Modal.powData

/-- info: 'Constructive.cut_set_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.cut_set_core

/-- info: 'Constructive.TowerCore.chS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.TowerCore.chS

/-- info: 'Constructive.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructive.sound

/-! ## The constructible hierarchy, relative to a modality -/

/-- info: 'Constructible.UnivC.condensation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.UnivC.condensation

/-- info: 'Constructible.UnivC.condensation_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.UnivC.condensation_values

/-- info: 'Constructible.UnivC.exists_orderSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.UnivC.exists_orderSet

/-- info: 'Constructible.Univ.ordinal_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Univ.ordinal_cases

/-- info: 'Constructible.Modal.burali_forti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Modal.burali_forti

/-! ## The constructible hierarchy, with excluded middle and unique choice as hypotheses -/

/-- info: 'Constructible.Hierarchy.L.succEquivDef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.succEquivDef

/-- info: 'Constructible.Hierarchy.L.limit_eq_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.limit_eq_union

/-- info: 'Constructible.Hierarchy.L.condensation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.condensation

/-- info: 'Constructible.Hierarchy.L.condensation_iso_lex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.condensation_iso_lex

/-- info: 'Constructible.Hierarchy.L.exists_wellOrder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.exists_wellOrder

/-- info: 'Constructible.Hierarchy.L.isWellOrder_ltSetOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.isWellOrder_ltSetOn

/-- info: 'Constructible.Hierarchy.L.reflection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.reflection

/-- info: 'Constructible.Hierarchy.L.separation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.separation

/-- info: 'Constructible.Hierarchy.L.replacement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.replacement

/-- info: 'Constructible.Hierarchy.L.powerSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.powerSet

/-- info: 'Constructible.Hierarchy.L.cardSucc_le_power' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.cardSucc_le_power

/-- info: 'Constructible.Hierarchy.L.exists_closedAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.exists_closedAt

/-- info: 'Constructible.Hierarchy.L.stages_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.stages_one

/-- info: 'Constructible.Hierarchy.L.stages_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.stages_succ

/-! ## The hierarchy along the ordinals of a universe -/

/-- info: 'Constructible.Hierarchy.L.condensation_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.condensation_ordinal

/-- info: 'Constructible.Hierarchy.L.reflection_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.reflection_ordinal

/-- info: 'Constructible.Hierarchy.L.separation_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.separation_ordinal

/-- info: 'Constructible.Hierarchy.L.replacement_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.replacement_ordinal

/-- info: 'Constructible.Hierarchy.L.powerSet_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.powerSet_ordinal

/-- info: 'Constructible.Hierarchy.L.exists_wellOrder_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Constructible.Hierarchy.L.exists_wellOrder_ordinal

/--
info: 'Constructible.Hierarchy.L.cardSucc_le_power_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Constructible.Hierarchy.L.cardSucc_le_power_ordinal

/-! ## The predicate `Acc`, excluded middle in the realizability model, and models without universes -/

/-- info: 'Cwf.Model.Accessibility.ofTotalClassifier' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Cwf.Model.Accessibility.ofTotalClassifier

/-- info: 'Realizability.excludedMiddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Realizability.excludedMiddle

/-- info: 'Cwf.glue_univ_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cwf.glue_univ_false

/-- info: 'Realizability.no_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Realizability.no_model
