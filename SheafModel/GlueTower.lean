/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.GlueStep
import SheafModel.StepInd
import SheafModel.StepUniv
import SheafModel.StepSmall
import SheafModel.StepSig
import SheafModel.StepCod

/-!
# Towers of universes in the sheaf model over a preorder with a topology

For a preorder `K` with a topology and a level `modelLevelE K` of the universe of sheaves:

* `SheafTower K Goal hG m`: a model with `m + 1` universes whose codes are codes of the level with names
  (`SheafModel.Deco`), such that every proposition and every code of level `m + 1` has a name, with the universes,
  `Π`, `Σ`, unit and equality on the named codes, and the natural numbers, sums, quotients and indexed W-types as
  formers on named codes that are isomorphic to those of the sheaf model of the level;
* `SheafTower.model : FullModelCore Goal K (m + 1)`: its model; the recursors of the inductive types are those of
  the sheaf model of the level, carried along the isomorphisms;
* `SheafTower.stepBase`: the data of the step from a tower on a level to the level above: the model below is the
  model of the tower, the model above is the sheaf model with one universe of sheaves on the level above, and the
  code of a named code `⟨A, _⟩` is `liftU A`;
* `SheafTower.stepCmp`, `SheafTower.stepWHyp`: the comparisons of that step, from the isomorphisms of the tower
  and the comparisons of the two levels on the codes without names (`(rawStep K Goal hG).Cmp`,
  `(rawStep K Goal hG).WHyp`).
-/

set_option autoImplicit false

universe v u w

namespace SheafModel

open Sheaf Sheaf.Glue

/-! ## Isomorphisms of families: composition -/

section FamIso

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-- The composite of two isomorphisms of families. -/
def FamIso.trans {p : K.P} {ℓ ℓ' : Nat} {I : (C.S p).U ℓ} {F F' F'' : KripkeFamily C I ℓ'} (f : FamIso C F F')
    (g : FamIso C F' F'') : FamIso C F F'' where
  to := fun {_} h i x => g.to h i (f.to h i x)
  inv := fun {_} h i z => f.inv h i (g.inv h i z)
  to_res := fun {_ _} h h' i x i' x' ri rx => g.to_res h h' i _ i' _ ri (f.to_res h h' i x i' x' ri rx)
  inv_res := fun {_ _} h h' i z i' z' ri rz => f.inv_res h h' i _ i' _ ri (g.inv_res h h' i z i' z' ri rz)
  to_rel := fun {_} h i i' x x' ri rx => g.to_rel h i i' _ _ ri (f.to_rel h i i' x x' ri rx)
  inv_rel := fun {_} h i i' z z' ri rz => f.inv_rel h i i' _ _ ri (g.inv_rel h i i' z z' ri rz)
  inv_to := fun {_} h i x => Related.trans (f.inv_rel h i i _ _ (Related.refl i) (g.inv_to h i (f.to h i x)))
    (f.inv_to h i x)
  to_inv := fun {_} h i z => Related.trans (g.to_rel h i i _ _ (Related.refl i) (f.to_inv h i (g.inv h i z)))
    (g.to_inv h i z)

theorem FamIso.Along.trans {p q : K.P} {h : K.le q p} {ℓ ℓ' : Nat} {I : (C.S p).U ℓ} {I₁ : (C.S q).U ℓ}
    {F F' F'' : KripkeFamily C I ℓ'} {F₁ F₁' F₁'' : KripkeFamily C I₁ ℓ'} {f : FamIso C F F'}
    {g : FamIso C F' F''} {f₁ : FamIso C F₁ F₁'} {g₁ : FamIso C F₁' F₁''} (a : FamIso.Along h f f₁)
    (b : FamIso.Along h g g₁) : FamIso.Along h (f.trans g) (f₁.trans g₁) :=
  ⟨fun {_} h' i x i₁ x₁ ri rx => b.to h' i _ i₁ _ ri (a.to h' i x i₁ x₁ ri rx),
    fun {_} h' i z i₁ z₁ ri rz => a.inv h' i _ i₁ _ ri (b.inv h' i z i₁ z₁ ri rz)⟩

end FamIso

variable (K : BasePreorder.{v}) [Topology K] [XE : ExtraBase.{v, u} K]

/-! ## Towers -/

/-- **A tower with `m + 1` universes on a level of the sheaf model.** -/
structure SheafTower (Goal : Prop) (hG : ∀ p : K.P, Bot p → Goal) (m : Nat) where
  /-- The names of the codes of the level. -/
  D : Deco (modelCoreE.{v, u} K)
  /-- Every proposition has a name. -/
  nm0 : ∀ {p : K.P} (A : ((modelCoreE.{v, u} K).S p).U 0), D.Nm p 0 A
  /-- Every code of the level above the universes has a name. -/
  top : ∀ {p : K.P} (A : ((modelCoreE.{v, u} K).S p).U (m + 1)), D.Nm p (m + 1) A
  univ : FullUniv D.core (m + 1)
  prop_ext : ∀ {p : K.P} {A B : (D.core.S p).U 0},
    (∀ {q : K.P} (h : K.le q p), (D.core.S q).El (D.core.resU h A) → (D.core.S q).El (D.core.resU h B)) →
    (∀ {q : K.P} (h : K.le q p), (D.core.S q).El (D.core.resU h B) → (D.core.S q).El (D.core.resU h A)) →
    (D.core.S p).CodeEq A B
  pi : FullPi D.core
  /-- A product into the propositions is the product of the sheaf model of the level. -/
  pi_fst : ∀ {p : K.P} {ℓ : Nat} (e : 0 = TypeTheory.imax ℓ 0) (A : (D.core.S p).U ℓ) (B : KripkeFamily D.core A 0),
    ((modelCoreE.{v, u} K).S p).CodeEq (pi.pi e A B).1 ((glueFullPi (modelLevelE.{v, u} K)).pi e A.1 (D.famFst B))
  sig : FullSig D.core
  unit : FullUnit D.core
  eq : FullEq D.core
  nat : NatCmp Goal (glueFullNatE.{v, u} K Goal hG) D
  sum : SumCmp (glueFullSum.{v, u} K) D
  quot : QuotCmp (glueFullQuot (modelLevelE.{v, u} K)) D
  w : WCmp (glueFullW (modelLevelE.{v, u} K)) D

namespace SheafTower

variable {K} {Goal : Prop} {hG : ∀ p : K.P, Bot p → Goal} {m : Nat}

/-- **The model of a tower**, with `m + 1` universes. -/
def model (tw : SheafTower.{v, u} K Goal hG m) : FullModelCore.{v, max v u + 1} Goal K (m + 1) where
  C := tw.D.core
  univ := tw.univ
  prop_ext := tw.prop_ext
  pi := tw.pi
  sig := tw.sig
  sum := tw.sum.full
  unit := tw.unit
  eq := tw.eq
  nat := tw.nat.full
  quot := tw.quot.full
  w := tw.w.full

/-- **The data of the step from a tower on a level to the level above.** -/
def stepBase (tw : SheafTower.{v, u} K Goal hG m) : StepBase.{v, max v u + 1} Goal K (m + 1) where
  T := tw.model
  B := sheafCoreE.{v, max v u + 1} (XE := nextExtra.{v, u} K) K Goal hG
  pos := Nat.succ_le_succ (Nat.zero_le m)
  fib := fun {_ _} X => liftU X.1
  fib_eq := fun {_ _} X Y => liftU_eq X.1 Y.1
  fib_res := fun {_ _} h {_} X => liftU_res h X.1
  toT := fun {_ _ _} x => liftDownEl x
  ofT := fun {_ _ _} y => liftUpEl y
  toT_rel := fun {_ _ _ _} x y => liftDownEl_rel x y
  toT_ofT := fun {_ _ _} y => liftDownEl_up y
  toT_res := fun {_ _} h {_ _} x => liftDownEl_res h x
  prp := fun {_} A => ⟨prpDown A, tw.nm0 _⟩
  prp' := fun {_} X => prpUp X.1
  prp_eq := fun {_} A A' => prpDown_eq A A'
  prp_res := fun {_ _} h A => prpDown_res h A
  prp_prp' := fun {_} X => prpDown_up X.1
  prpEl := fun {_ _} x => prpDownEl x
  prpEl' := fun {_ _} y => prpDownEl' y
  uni := fun p => uniU.{v, u} K (m + 1) p
  uniIn := fun {_} X => uniIn X.1
  uniOut := fun {_} x => ⟨uniOut x, tw.top _⟩
  uniOut_in := fun {_} X => uniOut_in X.1
  uni_eqv := fun {_} x y => uni_eqv x y
  uni_along := fun {_ _} h => uni_along h
  uniOut_along := fun {_ _} h a a₁ r => uniOut_along h a a₁ r

/-- **The comparisons of the step of a tower**: the isomorphism of the tower, carried to the level above, followed
by the comparison of the two levels. -/
def stepCmp (tw : SheafTower.{v, u} K Goal hG m) (c : (rawStep.{v, u} K Goal hG).Cmp) : tw.stepBase.Cmp where
  nat := fun p => ((rawStep.{v, u} K Goal hG).fibIso (tw.nat.iso p)).trans (c.nat p)
  nat_along := fun {_ _} h => KIso.Along.trans ((rawStep.{v, u} K Goal hG).fibIso_along h (tw.nat.iso_along h))
    (c.nat_along h)
  sum := fun {_ _} hℓ X Y => ((rawStep.{v, u} K Goal hG).fibIso (tw.sum.iso hℓ X Y)).trans (c.sum hℓ X.1 Y.1)
  sum_along := fun {_ _} h {_} hℓ {_ _ _ _} cX cY => KIso.Along.trans
    ((rawStep.{v, u} K Goal hG).fibIso_along h (tw.sum.iso_along h hℓ cX cY)) (c.sum_along h hℓ cX cY)
  quot := fun {_ _} X R => ((rawStep.{v, u} K Goal hG).fibIso (tw.quot.iso X R)).trans
    (c.quot X.1 (tw.D.relFst R))
  quot_along := fun {_ _} h {_ _ _ _ _} cX cR => KIso.Along.trans
    ((rawStep.{v, u} K Goal hG).fibIso_along h (tw.quot.iso_along h cX cR))
    (c.quot_along h cX (fun {_} h' x y x₁ y₁ rx ry => cR h' x y x₁ y₁ rx ry))

/-- The comparison of the indexed W-types of the step of a tower, at one signature. The code of the model above of
a code of the model below is defined by cases on the level, so the levels are analysed first; in every case the
isomorphism is the one of the tower, carried to the level above, followed by the comparison of the two levels. -/
def stepW (tw : SheafTower.{v, u} K Goal hG m) (cw : (rawStep.{v, u} K Goal hG).WHyp) {p : K.P}
    {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (Z : WSig tw.stepBase.T.C p ℓI ℓA ℓB) :
    FamIso tw.stepBase.B.C (tw.stepBase.famB (tw.stepBase.T.w.w lv Z))
      (tw.stepBase.B.w.w lv (tw.stepBase.sigB Z)) := by
  cases ℓI <;> cases ℓA <;> cases ℓB <;> cases ℓW <;>
    first
      | exact absurd lv.2.2.2 (Nat.not_succ_le_zero 0)
      | exact ((rawStep.{v, u} K Goal hG).famIsoB (tw.w.iso lv Z)).trans (cw.w lv (tw.D.wsigFst Z))

theorem stepW_along (tw : SheafTower.{v, u} K Goal hG m) (cw : (rawStep.{v, u} K Goal hG).WHyp) {p q : K.P}
    (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {Z : WSig tw.stepBase.T.C p ℓI ℓA ℓB}
    {Z₁ : WSig tw.stepBase.T.C q ℓI ℓA ℓB} (c : WSig.Along h Z Z₁) :
    FamIso.Along h (tw.stepW cw lv Z) (tw.stepW cw lv Z₁) := by
  cases ℓI <;> cases ℓA <;> cases ℓB <;> cases ℓW <;>
    first
      | exact absurd lv.2.2.2 (Nat.not_succ_le_zero 0)
      | exact FamIso.Along.trans ((rawStep.{v, u} K Goal hG).famIsoB_along h (tw.w.iso_along h lv c))
          (cw.w_along h lv (tw.D.wsigFst_along h c))

/-- **The comparison of the indexed W-types of the step of a tower.** -/
def stepWHyp (tw : SheafTower.{v, u} K Goal hG m) (cw : (rawStep.{v, u} K Goal hG).WHyp) :
    tw.stepBase.WHyp where
  w := fun {_ _ _ _ _} lv Z => tw.stepW cw lv Z
  w_along := fun {_ _} h {_ _ _ _} lv {_ _} c => tw.stepW_along cw h lv c

end SheafTower

end SheafModel
