/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueTowerNamed
import SheafModel.GlueLiftW

/-!
# The sheaf model with two, three and four universes

Over a preorder `K` with a topology, for a proposition `Goal` that follows from a stage covered by the empty sieve:

* `SheafTower.step`: the step of a tower, from the comparison of the W-types of two levels (`rawWHyp`);
* `tower2`, `tower3`, `tower4` and their models `sheafModel2`, `sheafModel3`, `sheafModel4`, models of the theory
  with two, three and four universes over **the same preorder with the same topology and the same `Goal`**; only the
  universe of Lean grows (`max v u + 1` for the tower with two universes, one more for each further one);
* for each: soundness, consistency, numerals, excluded middle under `SheafSound.LocEM K`, and the `FullModel` under
  the shift of its level;
* the instances for the double-negation topology (`Goal := False`), Friedman's topology (`Goal := A`) and the
  trivial topology (presheaves over `K`; a `FullModel`).

One family of towers indexed by the number of universes cannot be stated: the universe of Lean of the tower grows
with the number, and a universe level cannot depend on a number. The step is one statement for every number
(`SheafTower.step`).
-/

set_option autoImplicit false

universe v u

namespace SheafModel

open Sheaf Sheaf.Glue TypeTheory Full

/-! ## The step -/

section Step

variable {K : BasePreorder.{v}} [Topology K] [XE : ExtraBase.{v, u} K] {Goal : Prop}
  {hG : ∀ p : K.P, Bot p → Goal} {m : Nat}

/-- **The step of a tower of universes in the sheaf model**: from `m + 1` universes to `m + 2`, over the same
preorder with the same topology, with the same `Goal`. -/
def SheafTower.step (tw : SheafTower.{v, u} K Goal hG m) :
    @SheafTower.{v, max v u + 1} K _ (nextExtra.{v, u} K) Goal hG (m + 1) :=
  tw.stepOf (rawWHyp.{v, u} K Goal hG)

end Step

/-! ## Two, three and four universes, for every topology -/

section General

variable (K : BasePreorder.{v}) [Topology K] (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal)

/-- The tower with two universes. -/
def tower2 : @SheafTower.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 :=
  tower2Of.{v, u} (@rawWHyp.{v, u} K _ (extra1.{v, u} K) Goal hG)

/-- The tower with three universes. -/
def tower3 : @SheafTower.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG 2 :=
  tower3Of.{v, u} (@rawWHyp.{v, u} K _ (extra1.{v, u} K) Goal hG)
    (@rawWHyp.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG)

/-- The tower with four universes. -/
def tower4 : @SheafTower.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K) Goal hG 3 :=
  tower4Of.{v, u} (@rawWHyp.{v, u} K _ (extra1.{v, u} K) Goal hG)
    (@rawWHyp.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG)
    (@rawWHyp.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG)

/-- **The sheaf model with two universes.** -/
def sheafModel2 : FullModelCore.{v, (max v u + 1) + 1} Goal K 2 :=
  @SheafTower.model.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2.{v, u} K Goal hG)

/-- **The sheaf model with three universes.** -/
def sheafModel3 : FullModelCore.{v, ((max v u + 1) + 1) + 1} Goal K 3 :=
  @SheafTower.model.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG 2 (tower3.{v, u} K Goal hG)

/-- **The sheaf model with four universes.** -/
def sheafModel4 : FullModelCore.{v, (((max v u + 1) + 1) + 1) + 1} Goal K 4 :=
  @SheafTower.model.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K) Goal hG 3 (tower4.{v, u} K Goal hG)

variable {K Goal hG}

include hG

/-! ### Soundness -/

/-- **Soundness of the theory with two universes in the sheaf model.** -/
theorem sheafModel2_soundness {k : Nat} {Γ : Ctx k} {e₁ e₂ t : Tm k} (d : Der Γ e₁ e₂ t) (hd : d.Within 2)
    (p : K.P) (ρ : Valuation (sheafModel2.{v, u} K Goal hG).C p k)
    (hρ : Valid (sheafModel2.{v, u} K Goal hG) Γ p ρ) :
    (∃ (ℓ : Nat) (T : ((sheafModel2.{v, u} K Goal hG).C.S p).U ℓ)
        (x₁ x₂ : ((sheafModel2.{v, u} K Goal hG).C.S p).El T),
      DenotesTy (sheafModel2.{v, u} K Goal hG) t p ρ ℓ T ∧ Denotes (sheafModel2.{v, u} K Goal hG) e₁ p ρ ℓ T x₁ ∧
      Denotes (sheafModel2.{v, u} K Goal hG) e₂ p ρ ℓ T x₂ ∧ ((sheafModel2.{v, u} K Goal hG).C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : ((sheafModel2.{v, u} K Goal hG).C.S p).U l), t = .sort l ∧
      DenotesTy (sheafModel2.{v, u} K Goal hG) e₁ p ρ l T₁ ∧ DenotesTy (sheafModel2.{v, u} K Goal hG) e₂ p ρ l T₂ ∧
      ((sheafModel2.{v, u} K Goal hG).C.S p).CodeEq T₁ T₂) :=
  soundness (sheafModel2.{v, u} K Goal hG) d hd p ρ hρ

/-- **Soundness of the theory with three universes in the sheaf model.** -/
theorem sheafModel3_soundness {k : Nat} {Γ : Ctx k} {e₁ e₂ t : Tm k} (d : Der Γ e₁ e₂ t) (hd : d.Within 3)
    (p : K.P) (ρ : Valuation (sheafModel3.{v, u} K Goal hG).C p k)
    (hρ : Valid (sheafModel3.{v, u} K Goal hG) Γ p ρ) :
    (∃ (ℓ : Nat) (T : ((sheafModel3.{v, u} K Goal hG).C.S p).U ℓ)
        (x₁ x₂ : ((sheafModel3.{v, u} K Goal hG).C.S p).El T),
      DenotesTy (sheafModel3.{v, u} K Goal hG) t p ρ ℓ T ∧ Denotes (sheafModel3.{v, u} K Goal hG) e₁ p ρ ℓ T x₁ ∧
      Denotes (sheafModel3.{v, u} K Goal hG) e₂ p ρ ℓ T x₂ ∧ ((sheafModel3.{v, u} K Goal hG).C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : ((sheafModel3.{v, u} K Goal hG).C.S p).U l), t = .sort l ∧
      DenotesTy (sheafModel3.{v, u} K Goal hG) e₁ p ρ l T₁ ∧ DenotesTy (sheafModel3.{v, u} K Goal hG) e₂ p ρ l T₂ ∧
      ((sheafModel3.{v, u} K Goal hG).C.S p).CodeEq T₁ T₂) :=
  soundness (sheafModel3.{v, u} K Goal hG) d hd p ρ hρ

/-- **Soundness of the theory with four universes in the sheaf model.** -/
theorem sheafModel4_soundness {k : Nat} {Γ : Ctx k} {e₁ e₂ t : Tm k} (d : Der Γ e₁ e₂ t) (hd : d.Within 4)
    (p : K.P) (ρ : Valuation (sheafModel4.{v, u} K Goal hG).C p k)
    (hρ : Valid (sheafModel4.{v, u} K Goal hG) Γ p ρ) :
    (∃ (ℓ : Nat) (T : ((sheafModel4.{v, u} K Goal hG).C.S p).U ℓ)
        (x₁ x₂ : ((sheafModel4.{v, u} K Goal hG).C.S p).El T),
      DenotesTy (sheafModel4.{v, u} K Goal hG) t p ρ ℓ T ∧ Denotes (sheafModel4.{v, u} K Goal hG) e₁ p ρ ℓ T x₁ ∧
      Denotes (sheafModel4.{v, u} K Goal hG) e₂ p ρ ℓ T x₂ ∧ ((sheafModel4.{v, u} K Goal hG).C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : ((sheafModel4.{v, u} K Goal hG).C.S p).U l), t = .sort l ∧
      DenotesTy (sheafModel4.{v, u} K Goal hG) e₁ p ρ l T₁ ∧ DenotesTy (sheafModel4.{v, u} K Goal hG) e₂ p ρ l T₂ ∧
      ((sheafModel4.{v, u} K Goal hG).C.S p).CodeEq T₁ T₂) :=
  soundness (sheafModel4.{v, u} K Goal hG) d hd p ρ hρ

/-! ### Consistency and numerals, up to `Goal` -/

/-- **Consistency of the theory with two universes, up to `Goal`**, over a preorder with a stage. -/
theorem sheafModel2_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 2) : Goal :=
  consistency (sheafModel2.{v, v} K Goal hG) p d hd

/-- **Consistency of the theory with three universes, up to `Goal`.** -/
theorem sheafModel3_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 3) : Goal :=
  consistency (sheafModel3.{v, v} K Goal hG) p d hd

/-- **Consistency of the theory with four universes, up to `Goal`.** -/
theorem sheafModel4_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 4) : Goal :=
  consistency (sheafModel4.{v, v} K Goal hG) p d hd

/-- **Derivably equal closed numerals are equal, up to `Goal`**, with two universes. -/
theorem sheafModel2_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 2) (hk : a = b → Goal) : Goal :=
  numerals_sound (sheafModel2.{v, v} K Goal hG) d hd p (emptyValuation p) (valid_nil p _) hk

/-- Derivably equal closed numerals are equal, up to `Goal`, with three universes. -/
theorem sheafModel3_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 3) (hk : a = b → Goal) : Goal :=
  numerals_sound (sheafModel3.{v, v} K Goal hG) d hd p (emptyValuation p) (valid_nil p _) hk

/-- Derivably equal closed numerals are equal, up to `Goal`, with four universes. -/
theorem sheafModel4_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 4) (hk : a = b → Goal) : Goal :=
  numerals_sound (sheafModel4.{v, v} K Goal hG) d hd p (emptyValuation p) (valid_nil p _) hk

/-! ### Excluded middle, for a topology in which every monotone property is decided on a cover -/

/-- **Excluded middle in the sheaf model with two universes**, under `LocEM`. -/
theorem sheafModel2_em (hEM : SheafSound.LocEM K) (p : K.P) :
    ∃ T : ((sheafModel2.{v, u} K Goal hG).C.S p).U 0,
      DenotesTy (sheafModel2.{v, u} K Goal hG) EM p (emptyValuation p) 0 T ∧
      Nonempty (((sheafModel2.{v, u} K Goal hG).C.S p).El T) :=
  @SheafTower.em.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2.{v, u} K Goal hG) hEM p

/-- **Excluded middle in the sheaf model with three universes**, under `LocEM`. -/
theorem sheafModel3_em (hEM : SheafSound.LocEM K) (p : K.P) :
    ∃ T : ((sheafModel3.{v, u} K Goal hG).C.S p).U 0,
      DenotesTy (sheafModel3.{v, u} K Goal hG) EM p (emptyValuation p) 0 T ∧
      Nonempty (((sheafModel3.{v, u} K Goal hG).C.S p).El T) :=
  @SheafTower.em.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG 2 (tower3.{v, u} K Goal hG) hEM p

/-- **Excluded middle in the sheaf model with four universes**, under `LocEM`. -/
theorem sheafModel4_em (hEM : SheafSound.LocEM K) (p : K.P) :
    ∃ T : ((sheafModel4.{v, u} K Goal hG).C.S p).U 0,
      DenotesTy (sheafModel4.{v, u} K Goal hG) EM p (emptyValuation p) 0 T ∧
      Nonempty (((sheafModel4.{v, u} K Goal hG).C.S p).El T) :=
  @SheafTower.em.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K) Goal hG 3 (tower4.{v, u} K Goal hG) hEM p

/-! ### Accessibility: the full model under the shift of the level -/

variable (K Goal hG)

/-- **The sheaf model with two universes is a full model under the shift of its level.** -/
noncomputable def sheafFull2 (hS : Shift (@modelLevelE.{v, max v u + 1} K _ (extra2.{v, u} K))) :
    FullModel.{v, (max v u + 1) + 1} Goal K 2 :=
  @SheafTower.fullModel.{v, max v u + 1} K _ (extra2.{v, u} K) Goal hG 1 (tower2.{v, u} K Goal hG) hS

/-- **The sheaf model with three universes is a full model under the shift of its level.** -/
noncomputable def sheafFull3 (hS : Shift (@modelLevelE.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K))) :
    FullModel.{v, ((max v u + 1) + 1) + 1} Goal K 3 :=
  @SheafTower.fullModel.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) Goal hG 2 (tower3.{v, u} K Goal hG) hS

/-- **The sheaf model with four universes is a full model under the shift of its level.** -/
noncomputable def sheafFull4 (hS : Shift (@modelLevelE.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K))) :
    FullModel.{v, (((max v u + 1) + 1) + 1) + 1} Goal K 4 :=
  @SheafTower.fullModel.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K) Goal hG 3 (tower4.{v, u} K Goal hG) hS

/-- The model without accessibility of `sheafFull2` is `sheafModel2`. -/
theorem sheafFull2_core (hS : Shift (@modelLevelE.{v, max v u + 1} K _ (extra2.{v, u} K))) :
    (sheafFull2.{v, u} K Goal hG hS).toFullModelCore = sheafModel2.{v, u} K Goal hG :=
  rfl

/-- The model without accessibility of `sheafFull3` is `sheafModel3`. -/
theorem sheafFull3_core (hS : Shift (@modelLevelE.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K))) :
    (sheafFull3.{v, u} K Goal hG hS).toFullModelCore = sheafModel3.{v, u} K Goal hG :=
  rfl

/-- The model without accessibility of `sheafFull4` is `sheafModel4`. -/
theorem sheafFull4_core (hS : Shift (@modelLevelE.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K))) :
    (sheafFull4.{v, u} K Goal hG hS).toFullModelCore = sheafModel4.{v, u} K Goal hG :=
  rfl

omit hG in
/-- **The shift of the fourth level gives the shift of the three levels below**: one hypothesis gives the four full
models. -/
theorem shift_levels (hS : Shift (@modelLevelE.{v, ((max v u + 1) + 1) + 1} K _ (extra4.{v, u} K))) :
    Shift (@modelLevelE.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K)) ∧
    Shift (@modelLevelE.{v, max v u + 1} K _ (extra2.{v, u} K)) ∧
    Shift (@modelLevelE.{v, u} K _ (extra1.{v, u} K)) :=
  have h3 := @shift_of_next.{v, (max v u + 1) + 1} K _ (extra3.{v, u} K) hS
  have h2 := @shift_of_next.{v, max v u + 1} K _ (extra2.{v, u} K) h3
  ⟨h3, h2, @shift_of_next.{v, u} K _ (extra1.{v, u} K) h2⟩

end General

/-! ## The double-negation topology -/

section NN

variable (K : BasePreorder.{v})

/-- **The sheaf model with two universes for the double-negation topology**, with `Goal := False`. -/
def nnModel2 : FullModelCore.{v, (max v u + 1) + 1} False K 2 :=
  @sheafModel2.{v, u} K Topology.nn False (nnGoal K)

/-- **The sheaf model with three universes for the double-negation topology.** -/
def nnModel3 : FullModelCore.{v, ((max v u + 1) + 1) + 1} False K 3 :=
  @sheafModel3.{v, u} K Topology.nn False (nnGoal K)

/-- **The sheaf model with four universes for the double-negation topology.** -/
def nnModel4 : FullModelCore.{v, (((max v u + 1) + 1) + 1) + 1} False K 4 :=
  @sheafModel4.{v, u} K Topology.nn False (nnGoal K)

variable {K}

/-- **Consistency of the theory with two universes**, from the sheaves for the double-negation topology over a
preorder with a stage. -/
theorem nnModel2_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 2) : False :=
  consistency (nnModel2.{v, v} K) p d hd

/-- **Consistency of the theory with three universes.** -/
theorem nnModel3_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 3) : False :=
  consistency (nnModel3.{v, v} K) p d hd

/-- **Consistency of the theory with four universes.** -/
theorem nnModel4_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 4) : False :=
  consistency (nnModel4.{v, v} K) p d hd

/-- **Derivably equal closed numerals are equal**, with two universes. -/
theorem nnModel2_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 2) : a = b :=
  match Nat.decEq a b with
  | isTrue h => h
  | isFalse h => (numerals_sound (nnModel2.{v, v} K) d hd p (emptyValuation p) (valid_nil p _) h).elim

/-- Derivably equal closed numerals are equal, with three universes. -/
theorem nnModel3_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 3) : a = b :=
  match Nat.decEq a b with
  | isTrue h => h
  | isFalse h => (numerals_sound (nnModel3.{v, v} K) d hd p (emptyValuation p) (valid_nil p _) h).elim

/-- Derivably equal closed numerals are equal, with four universes. -/
theorem nnModel4_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 4) : a = b :=
  match Nat.decEq a b with
  | isTrue h => h
  | isFalse h => (numerals_sound (nnModel4.{v, v} K) d hd p (emptyValuation p) (valid_nil p _) h).elim

/-- **Excluded middle holds in the sheaf model with two universes for the double-negation topology**: the closed
type `EM` denotes a proposition with an element, at every stage. -/
theorem nnModel2_em (p : K.P) :
    ∃ T : ((nnModel2.{v, u} K).C.S p).U 0, DenotesTy (nnModel2.{v, u} K) EM p (emptyValuation p) 0 T ∧
      Nonempty (((nnModel2.{v, u} K).C.S p).El T) :=
  @sheafModel2_em.{v, u} K Topology.nn False (nnGoal K) (SheafSound.locEM_nn K) p

/-- **Excluded middle holds in the sheaf model with three universes for the double-negation topology.** -/
theorem nnModel3_em (p : K.P) :
    ∃ T : ((nnModel3.{v, u} K).C.S p).U 0, DenotesTy (nnModel3.{v, u} K) EM p (emptyValuation p) 0 T ∧
      Nonempty (((nnModel3.{v, u} K).C.S p).El T) :=
  @sheafModel3_em.{v, u} K Topology.nn False (nnGoal K) (SheafSound.locEM_nn K) p

/-- **Excluded middle holds in the sheaf model with four universes for the double-negation topology.** -/
theorem nnModel4_em (p : K.P) :
    ∃ T : ((nnModel4.{v, u} K).C.S p).U 0, DenotesTy (nnModel4.{v, u} K) EM p (emptyValuation p) 0 T ∧
      Nonempty (((nnModel4.{v, u} K).C.S p).El T) :=
  @sheafModel4_em.{v, u} K Topology.nn False (nnGoal K) (SheafSound.locEM_nn K) p

end NN

/-! ## Friedman's topology -/

section Friedman

variable (K : BasePreorder.{v}) (A : Prop)

/-- **The sheaf model with two universes for Friedman's topology of `A`**, with `Goal := A`. -/
def friedmanModel2 : FullModelCore.{v, (max v u + 1) + 1} A K 2 :=
  @sheafModel2.{v, u} K (Topology.friedman A) A (friedmanGoal K A)

/-- **The sheaf model with three universes for Friedman's topology of `A`.** -/
def friedmanModel3 : FullModelCore.{v, ((max v u + 1) + 1) + 1} A K 3 :=
  @sheafModel3.{v, u} K (Topology.friedman A) A (friedmanGoal K A)

/-- **The sheaf model with four universes for Friedman's topology of `A`.** -/
def friedmanModel4 : FullModelCore.{v, (((max v u + 1) + 1) + 1) + 1} A K 4 :=
  @sheafModel4.{v, u} K (Topology.friedman A) A (friedmanGoal K A)

variable {K}

/-- **A closed term of `0 = 1` within two universes gives `A`.** -/
theorem friedmanModel2_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 2) : A :=
  consistency (friedmanModel2.{v, v} K A) p d hd

/-- **A closed term of `0 = 1` within three universes gives `A`.** -/
theorem friedmanModel3_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 3) : A :=
  consistency (friedmanModel3.{v, v} K A) p d hd

/-- **A closed term of `0 = 1` within four universes gives `A`.** -/
theorem friedmanModel4_consistency (p : K.P) {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Within 4) : A :=
  consistency (friedmanModel4.{v, v} K A) p d hd

/-- **Derivably equal closed numerals are equal, up to `A`**, with two universes. -/
theorem friedmanModel2_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 2) (hk : a = b → A) : A :=
  numerals_sound (friedmanModel2.{v, v} K A) d hd p (emptyValuation p) (valid_nil p _) hk

/-- Derivably equal closed numerals are equal, up to `A`, with three universes. -/
theorem friedmanModel3_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 3) (hk : a = b → A) : A :=
  numerals_sound (friedmanModel3.{v, v} K A) d hd p (emptyValuation p) (valid_nil p _) hk

/-- Derivably equal closed numerals are equal, up to `A`, with four universes. -/
theorem friedmanModel4_numerals (p : K.P) {a b : Nat} (d : Der Ctx.nil (numeral a) (numeral b) .nat)
    (hd : d.Within 4) (hk : a = b → A) : A :=
  numerals_sound (friedmanModel4.{v, v} K A) d hd p (emptyValuation p) (valid_nil p _) hk

/-- **Excluded middle holds in the sheaf model with two universes for Friedman's topology**, with the negation into
the false proposition of the model. -/
theorem friedmanModel2_em (p : K.P) :
    ∃ T : ((friedmanModel2.{v, u} K A).C.S p).U 0,
      DenotesTy (friedmanModel2.{v, u} K A) EM p (emptyValuation p) 0 T ∧
      Nonempty (((friedmanModel2.{v, u} K A).C.S p).El T) :=
  @sheafModel2_em.{v, u} K (Topology.friedman A) A (friedmanGoal K A) (SheafSound.locEM_friedman K A) p

/-- **Excluded middle holds in the sheaf model with three universes for Friedman's topology.** -/
theorem friedmanModel3_em (p : K.P) :
    ∃ T : ((friedmanModel3.{v, u} K A).C.S p).U 0,
      DenotesTy (friedmanModel3.{v, u} K A) EM p (emptyValuation p) 0 T ∧
      Nonempty (((friedmanModel3.{v, u} K A).C.S p).El T) :=
  @sheafModel3_em.{v, u} K (Topology.friedman A) A (friedmanGoal K A) (SheafSound.locEM_friedman K A) p

/-- **Excluded middle holds in the sheaf model with four universes for Friedman's topology.** -/
theorem friedmanModel4_em (p : K.P) :
    ∃ T : ((friedmanModel4.{v, u} K A).C.S p).U 0,
      DenotesTy (friedmanModel4.{v, u} K A) EM p (emptyValuation p) 0 T ∧
      Nonempty (((friedmanModel4.{v, u} K A).C.S p).El T) :=
  @sheafModel4_em.{v, u} K (Topology.friedman A) A (friedmanGoal K A) (SheafSound.locEM_friedman K A) p

end Friedman

/-! ## The trivial topology: presheaves over the preorder, as full models -/

section Triv

variable (K : BasePreorder.{v}) (Goal : Prop) (hG : ∀ p : K.P, @Bot K (Checks.triv K) p → Goal)

/-- **The sheaf model with two universes for the trivial topology is a full model.** -/
noncomputable def trivFull2 : FullModel.{v, (max v u + 1) + 1} Goal K 2 :=
  @sheafFull2.{v, u} K (Checks.triv K) Goal hG
    (@shift_triv K (@modelLevelE.{v, max v u + 1} K (Checks.triv K) (@extra2.{v, u} K (Checks.triv K))))

/-- **The sheaf model with three universes for the trivial topology is a full model.** -/
noncomputable def trivFull3 : FullModel.{v, ((max v u + 1) + 1) + 1} Goal K 3 :=
  @sheafFull3.{v, u} K (Checks.triv K) Goal hG
    (@shift_triv K (@modelLevelE.{v, (max v u + 1) + 1} K (Checks.triv K) (@extra3.{v, u} K (Checks.triv K))))

/-- **The sheaf model with four universes for the trivial topology is a full model.** -/
noncomputable def trivFull4 : FullModel.{v, (((max v u + 1) + 1) + 1) + 1} Goal K 4 :=
  @sheafFull4.{v, u} K (Checks.triv K) Goal hG
    (@shift_triv K (@modelLevelE.{v, ((max v u + 1) + 1) + 1} K (Checks.triv K) (@extra4.{v, u} K (Checks.triv K))))

end Triv

end SheafModel
