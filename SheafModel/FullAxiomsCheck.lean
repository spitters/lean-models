/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullSoundnessInstances
import SheafModel.FullWithinLemmas

/-!
# The lemmas of the interpretation in a full model are free of axioms

Each `#guard_msgs` fails the build if the named theorem depends on an axiom.
-/

/-- info: 'TypeTheory.Der.Within.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.Within.mono

/-- info: 'TypeTheory.Der.decWithin' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.decWithin

/-- info: 'SheafModel.Full.canon_coh' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.canon_coh

/-- info: 'SheafModel.Full.canon_res' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.canon_res

/-- info: 'SheafModel.Full.canon_ren' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.canon_ren

/-- info: 'SheafModel.Full.denotes_subst_both' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.denotes_subst_both

/-- info: 'SheafModel.Full.denotesTy_inst2' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.denotesTy_inst2

/-- info: 'SheafModel.Full.Interp.fun₁' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.Interp.fun₁

/-- info: 'SheafModel.Full.Interp.fam₁' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.Interp.fam₁

/-- info: 'SheafModel.Full.Interp.el_rel' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.Interp.el_rel

/-- info: 'SheafModel.Full.interp' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.interp

/-- info: 'SheafModel.Full.soundness' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.soundness

/-- info: 'SheafModel.Full.soundness_el' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.soundness_el

/-- info: 'SheafModel.Full.soundness_ty' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.soundness_ty

/-- info: 'SheafModel.Full.numerals_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.numerals_sound

/-- info: 'SheafModel.Full.eq_numerals_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.eq_numerals_sound

/-- info: 'SheafModel.Full.consistency' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.consistency

/-- info: 'SheafModel.Full.consistency_false' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.consistency_false

/-- info: 'SheafModel.Full.nat_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.nat_sound

/-- info: 'SheafModel.Full.presheafInterp' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.presheafInterp

/-- info: 'SheafModel.Full.presheaf_soundness' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.presheaf_soundness

/-- info: 'SheafModel.Full.presheaf_consistency' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.presheaf_consistency

/-- info: 'SheafModel.Full.presheaf_numerals' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.presheaf_numerals

/-- info: 'SheafModel.Full.setoidInterp' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.setoidInterp

/-- info: 'SheafModel.Full.presheaf_consistency_false' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.presheaf_consistency_false

/-- info: 'SheafModel.Full.consistency_ext' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.consistency_ext

/-- info: 'SheafModel.Full.consistency_false_ext' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.consistency_false_ext

/-- info: 'SheafModel.Full.consistency_one' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.consistency_one

/-- info: 'SheafModel.Full.consistency_false_one' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.consistency_false_one

/-- info: 'SheafModel.Full.numerals_one' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.numerals_one
