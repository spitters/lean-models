/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerStep
import SheafModel.FullSoundnessBounded
import SheafModel.FullUniverses

/-!
# Full models with two, three and four universes, and the corollaries of soundness

The iteration of `Tower.step` from the presheaf model, for the numerals `2`, `3` and `4`:

* `presheafFull2 K₀ : FullModel False (lift (lift K₀)) 2`, `presheafFull3`, `presheafFull4`, each one universe of Lean
  higher than the one before; `setoidFull2`, `setoidFull3`, `setoidFull4` are the case of the preorder with one stage.
  There is no definition `presheafFullN K₀ n` for a variable `n`: see `SheafModel/TowerStep.lean`.

Corollaries, from soundness in a full model with `n` universes (`SheafModel/FullSoundness.lean`):

* for every tower with a stage: `Tower.interp`, `Tower.soundness`, `Tower.consistency`, `Tower.consistency_false`,
  `Tower.numerals`, for the derivations within its `n` universes;
* `consistency_four`, `consistency_false_four`, `numerals_four`: within four universes, from `setoidFull4`, and the same
  for two and three; `consistency_bounded_five`: no closed term of `0 = 1` with levels bounded by `5`;
* **all derivations of `Der`**: `four_lt_universes_of_false`: a closed derivation of `0 = 1` needs at least five
  universes, and the same for `∀ P : Sort 0, P` and for the equality of two different numerals. That there is none at all
  is `consistency_of_models` (`SheafModel/FullUniverses.lean`), if for every `N` some full model with at least `N`
  universes has a stage. That hypothesis is about one universe of Lean and is **not proved**: the towers of this file
  give each `N` in a universe that grows with `N`. So the unconditional results are those for each numeral: two, three
  and four universes here.

The theory `Der` has no rule for W-types or accessibility, so these corollaries do not speak about the W-types and the
accessibility of the models; those are part of the models (`FullModel`) and are built by the step for every level.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf TypeTheory

/-! ## The towers and the models -/

/-- The tower with two universes over a preorder. -/
noncomputable def presheafTower2 (K₀ : BasePreorder.{u}) :
    Tower.{u + 1} (BasePreorder.lift (BasePreorder.lift K₀)) 2 :=
  (presheafTower K₀).step

/-- The tower with three universes over a preorder. -/
noncomputable def presheafTower3 (K₀ : BasePreorder.{u}) :
    Tower.{u + 2} (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K₀))) 3 :=
  (presheafTower2 K₀).step

/-- The tower with four universes over a preorder. -/
noncomputable def presheafTower4 (K₀ : BasePreorder.{u}) :
    Tower.{u + 3} (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K₀)))) 4 :=
  (presheafTower3 K₀).step

/-- **A full model with two universes over a preorder.** -/
noncomputable def presheafFull2 (K₀ : BasePreorder.{u}) :
    FullModel.{u + 2, u + 2} False (BasePreorder.lift (BasePreorder.lift K₀)) 2 :=
  (presheafTower2 K₀).model

/-- **A full model with three universes over a preorder.** -/
noncomputable def presheafFull3 (K₀ : BasePreorder.{u}) :
    FullModel.{u + 3, u + 3} False (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K₀))) 3 :=
  (presheafTower3 K₀).model

/-- **A full model with four universes over a preorder.** -/
noncomputable def presheafFull4 (K₀ : BasePreorder.{u}) :
    FullModel.{u + 4, u + 4} False
      (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift K₀)))) 4 :=
  (presheafTower4 K₀).model

/-- **The setoid model with two universes**: the case of the preorder with one stage. -/
noncomputable def setoidFull2 : FullModel.{u + 2, u + 2} False (BasePreorder.lift (BasePreorder.lift point.{u})) 2 :=
  presheafFull2 point

/-- The setoid model with three universes. -/
noncomputable def setoidFull3 :
    FullModel.{u + 3, u + 3} False (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift point.{u}))) 3 :=
  presheafFull3 point

/-- The setoid model with four universes. -/
noncomputable def setoidFull4 :
    FullModel.{u + 4, u + 4} False
      (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift point.{u})))) 4 :=
  presheafFull4 point

/-- The model of the tower with one universe is the presheaf model, up to its recursors: same formers. -/
theorem presheafTower_formers (K₀ : BasePreorder.{u}) :
    (presheafTower K₀).model.toFormers = (presheafFull K₀).toFormers :=
  rfl

/-! ## Corollaries for every tower -/

namespace Tower

open Full

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

/-- **The model of a tower validates the theory within its universes.** -/
noncomputable def interp (t : Tower K₁ n) {m : Nat} {Γ : Ctx m} {e₁ e₂ t' : Tm m} (d : Der Γ e₁ e₂ t')
    (hd : d.Within n) : Interp t.model.toFullModelCore Γ e₁ e₂ t' :=
  Full.interp t.model.toFullModelCore d hd

/-- **Soundness in the model of a tower**, at every stage and valid valuation. -/
theorem soundness (t : Tower K₁ n) {m : Nat} {Γ : Ctx m} {e₁ e₂ t' : Tm m} (d : Der Γ e₁ e₂ t')
    (hd : d.Within n) (p : K₁.P) (ρ : Valuation t.model.C p m) (hρ : Valid t.model.toFullModelCore Γ p ρ) :
    (∃ (ℓ : Nat) (X : (t.model.C.S p).U ℓ) (x₁ x₂ : (t.model.C.S p).El X),
      DenotesTy t.model.toFullModelCore t' p ρ ℓ X ∧ Denotes t.model.toFullModelCore e₁ p ρ ℓ X x₁ ∧
      Denotes t.model.toFullModelCore e₂ p ρ ℓ X x₂ ∧ (t.model.C.S p).Eqv X x₁ x₂) ∨
    (∃ (l : Nat) (X₁ X₂ : (t.model.C.S p).U l), t' = .sort l ∧
      DenotesTy t.model.toFullModelCore e₁ p ρ l X₁ ∧ DenotesTy t.model.toFullModelCore e₂ p ρ l X₂ ∧
      (t.model.C.S p).CodeEq X₁ X₂) :=
  Full.soundness t.model.toFullModelCore d hd p ρ hρ

/-- **Consistency from a tower with a stage**: no closed term of `0 = 1` within its universes. -/
theorem consistency (t : Tower K₁ n) (p : K₁.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within n) : False :=
  Full.consistency t.model.toFullModelCore p d hd

/-- No closed term of `∀ P : Sort 0, P` within the universes of a tower with a stage. -/
theorem consistency_false (t : Tower K₁ n) (p : K₁.P) {e : Tm 0}
    (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) (hd : d.Within n) : False :=
  Full.consistency_false t.model.toFullModelCore p d hd

/-- **Definitionally equal numerals within the universes of a tower with a stage are equal.** -/
theorem numerals (t : Tower K₁ n) (p : K₁.P) {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat)
    (hd : d.Within n) : k = k' :=
  match Nat.decEq k k' with
  | isTrue h => h
  | isFalse h =>
    (numerals_sound t.model.toFullModelCore d hd p (emptyValuation _) (valid_nil _ _) h).elim

end Tower

/-! ## Two, three and four universes -/

namespace Full

/-- The stage of the setoid model with two universes. -/
def here2 : (BasePreorder.lift (BasePreorder.lift point.{u})).P := ⟨⟨PUnit.unit⟩⟩

/-- The stage of the setoid model with three universes. -/
def here3 : (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift point.{u}))).P := ⟨⟨⟨PUnit.unit⟩⟩⟩

/-- The stage of the setoid model with four universes. -/
def here4 : (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift (BasePreorder.lift point.{u})))).P :=
  ⟨⟨⟨⟨PUnit.unit⟩⟩⟩⟩

/-- **Consistency of the theory with two universes.** -/
theorem consistency_two {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within 2) :
    False :=
  (presheafTower2 point.{0}).consistency here2 d hd

/-- **Consistency of the theory with three universes.** -/
theorem consistency_three {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within 3) :
    False :=
  (presheafTower3 point.{0}).consistency here3 d hd

/-- **Consistency of the theory with four universes.** -/
theorem consistency_four {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) (hd : d.Within 4) :
    False :=
  (presheafTower4 point.{0}).consistency here4 d hd

/-- No closed term of `∀ P : Sort 0, P` in the theory with four universes. -/
theorem consistency_false_four {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz)))
    (hd : d.Within 4) : False :=
  (presheafTower4 point.{0}).consistency_false here4 d hd

/-- **Definitionally equal numerals of the theory with two universes are equal.** -/
theorem numerals_two {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Within 2) : k = k' :=
  (presheafTower2 point.{0}).numerals here2 d hd

/-- **Definitionally equal numerals of the theory with three universes are equal.** -/
theorem numerals_three {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Within 3) : k = k' :=
  (presheafTower3 point.{0}).numerals here3 d hd

/-- **Definitionally equal numerals of the theory with four universes are equal.** -/
theorem numerals_four {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Within 4) : k = k' :=
  (presheafTower4 point.{0}).numerals here4 d hd

/-- **Consistency for the derivations with levels bounded by `5`**: no closed term of `0 = 1`. A derivation bounded
by `5` is within four universes. -/
theorem consistency_bounded_five {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero)))
    (hd : d.Bounded 5) : False :=
  consistency_bounded setoidFull4.{0}.toFullModelCore (N := 5) (Nat.le_refl 5) here4 d hd

/-- Definitionally equal numerals with levels bounded by `5` are equal. -/
theorem numerals_bounded_five {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hd : d.Bounded 5) :
    k = k' :=
  numerals_four d (within_of_bounded (n := 4) (Nat.le_refl 5) d hd)

/-! ## All derivations of `Der` -/

/-- **A closed derivation of `0 = 1` in `Der` needs at least five universes.** There is no condition on the derivation. -/
theorem four_lt_universes_of_false {e : Tm 0} (d : Der Ctx.nil e e (.eq 1 .nat .zero (.succ .zero))) :
    4 < d.universes :=
  lt_universes_of_false setoidFull4.{0}.toFullModelCore here4 d

/-- A closed derivation of `∀ P : Sort 0, P` in `Der` needs at least five universes. -/
theorem four_lt_universes_of_forall {e : Tm 0} (d : Der Ctx.nil e e (.pi 1 0 (.sort 0) (.var fz))) :
    4 < d.universes :=
  lt_universes_of_forall setoidFull4.{0}.toFullModelCore here4 d

/-- A derivation in `Der` of an equality of two different numerals needs at least five universes. -/
theorem four_lt_universes_of_numerals {k k' : Nat} (d : Der Ctx.nil (numeral k) (numeral k') .nat) (hk : k ≠ k') :
    4 < d.universes :=
  lt_universes_of_numerals setoidFull4.{0}.toFullModelCore here4 d hk

/-! ## Tests of values -/

/-- In the setoid model with two universes the numerals `0` and `1` are not related. -/
theorem setoidFull2_zero_ne_one :
    ¬ (setoidFull2.{u}.C.S here2).Eqv _ (setoidFull2.{u}.nat.num here2 0) (setoidFull2.{u}.nat.num here2 1) :=
  fun r => setoidFull2.{u}.nat.num_inj here2 0 1 r fun e => Nat.noConfusion e

/-- In the setoid model with four universes the numerals `2` and `5` are not related. -/
theorem setoidFull4_two_ne_five :
    ¬ (setoidFull4.{u}.C.S here4).Eqv _ (setoidFull4.{u}.nat.num here4 2) (setoidFull4.{u}.nat.num here4 5) :=
  fun r => setoidFull4.{u}.nat.num_inj here4 2 5 r fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))

/-- Both universes of the model with two universes decode their elements: `univOut (univIn A)` is `A`. -/
theorem setoidFull2_univOut_in {ℓ : Nat} (h : ℓ < 2) (A : (setoidFull2.{u}.C.S here2).U ℓ) :
    (setoidFull2.{u}.C.S here2).CodeEq (setoidFull2.{u}.univ.univOut h (setoidFull2.{u}.univ.univIn h A)) A :=
  setoidFull2.{u}.univ.univOut_in h A

/-- The natural numbers of the model with two universes are an element of its universe of level `1`, the new one. -/
noncomputable def setoidFull2_nat_in_univ :
    (setoidFull2.{u}.C.S here2).El (setoidFull2.{u}.univ.univ here2 1 (Nat.lt_succ_self 1)) :=
  setoidFull2.{u}.univ.univIn (Nat.lt_succ_self 1) (setoidFull2.{u}.nat.natC here2)

/-- The universe of level `0` is an element of the universe of level `1` in the model with two universes. -/
noncomputable def setoidFull2_univ_in_univ :
    (setoidFull2.{u}.C.S here2).El (setoidFull2.{u}.univ.univ here2 1 (Nat.lt_succ_self 1)) :=
  setoidFull2.{u}.univ.univIn (Nat.lt_succ_self 1) (setoidFull2.{u}.univ.univ here2 0 (Nat.succ_pos 1))

/-! ## Tests of the definitions of the step

The tests above hold in every full model with two universes and a stage. These are about the step itself: the
model with two universes over the model of setoids `S := (presheafTower point).F`. -/

/-- The code of the natural numbers of the model with two universes is the code of the step of the natural numbers of
the model of setoids: a presheaf of codes with a name of level `1`. -/
theorem setoidFull2_natC :
    setoidFull2.{u}.nat.natC here2 =
      Tower.ofCodeT (T := (presheafTower point.{u}).F) ((presheafTower point.{u}).F.nat.natC here2.down)
        (Nat.le_refl 1) :=
  rfl

/-- Its code of the model of setoids is the code of the natural numbers of that model. -/
theorem setoidFull2_codeT_natC :
    ((presheafTower point.{u}).F.C.S here2.down).CodeEq
      (Tower.codeT (presheafTower point.{u}).P (setoidFull2.{u}.nat.natC here2) (Nat.le_refl 1))
      ((presheafTower point.{u}).F.nat.natC here2.down) :=
  Tower.codeT_ofCodeT (presheafTower point.{u}).P _ (Nat.le_refl 1)

/-- The numeral `k` of the model with two universes is the element of the step of the numeral `k` of the model of
setoids. -/
theorem setoidFull2_num (k : Nat) :
    setoidFull2.{u}.nat.num here2 k =
      Tower.ofElT (presheafTower point.{u}).P (Nat.le_refl 1) ((presheafTower point.{u}).F.nat.num here2.down k) :=
  rfl

/-- Its element of the model of setoids is the numeral `k` of that model. -/
theorem setoidFull2_elT_num (k : Nat) :
    Related ((presheafTower point.{u}).F.C.S here2.down)
      (Tower.elT (presheafTower point.{u}).P _ (Nat.le_refl 1) (setoidFull2.{u}.nat.num here2 k))
      ((presheafTower point.{u}).F.nat.num here2.down k) :=
  Tower.elT_ofElT (presheafTower point.{u}).P (Nat.le_refl 1) _

/-- The universe of level `0` of the model with two universes is the code of the step of the universe of the model of
setoids. -/
theorem setoidFull2_univ_zero :
    setoidFull2.{u}.univ.univ here2 0 (Nat.succ_pos 1) =
      Tower.ofCodeT (T := (presheafTower point.{u}).F)
        ((presheafTower point.{u}).F.univ.univ here2.down 0 (Nat.lt_succ_self 0)) (Nat.lt_succ_self 0) :=
  Tower.towerUniv_lo (presheafTower point.{u}).F (presheafTower point.{u}).P here2 (Nat.succ_pos 1)
    (Nat.lt_succ_self 0)

/-- The elements of the universe of level `1` of the model with two universes, the new one, are the codes of level `1`
of the model of setoids. -/
theorem setoidFull2_univ_one_el :
    (setoidFull2.{u}.C.S here2).El (setoidFull2.{u}.univ.univ here2 1 (Nat.lt_succ_self 1)) =
      PresheafModel.El₁ (Tower.topU (presheafTower point.{u}).F.C 1 here2) :=
  Tower.towerUniv_top_el (presheafTower point.{u}).F (presheafTower point.{u}).P here2

end Full

end SheafModel
