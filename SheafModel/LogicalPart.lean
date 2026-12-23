/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.ModelParts
import SheafModel.Falsity

/-!
# The logical part of the sheaf model

The sheaf model has a logical part for every topology that is pointed for `A` and in which `A` makes the empty sieve dense
(`Topology.Collapses`). `Topology.friedman A` has both properties.

* `ConstantStructure`: a locally constant type in a level, with constants that are injective up to `A`; `sheafConstant`
  gives it for the natural numbers and the Booleans.
* `TowerData`: a sequence of levels of sheaves with the structures of the logical part, which it gives (`TowerData.toLogic`).
* `sheafLogicalPart`, `friedmanLogicalPart`: the sheaf model, and its case `Topology.friedman A`.
-/

set_option autoImplicit false

namespace SheafModel

universe u v w x₀

open Sheaf

/-! ## The empty sieve under a proposition -/

/-- **The empty sieve is dense under `A`.** -/
def _root_.Sheaf.Topology.Collapses (K : BasePreorder.{u}) [Topology K] (A : Prop) : Prop :=
  A → ∀ p : K.P, Sieve.Dense (K := K) (p := p) ⟨fun _ _ => False, fun _ _ _ _ x => x⟩

/-- The A-translation topology has `Collapses`. -/
theorem _root_.Sheaf.Topology.friedman_collapses {K : BasePreorder.{u}} (A : Prop) :
    @Topology.Collapses K (Topology.friedman A) A :=
  fun a _ => friedman_dense_of a _

/-! ## Locally constant types relative to `A` -/

section ConstA

variable {K : BasePreorder.{v}} [Topology K]

/-- **A locally constant type with values in `X`, relative to `A`**: a constant for every element of
`X`, injective up to `A`; every element is a constant at the members of a cover. -/
structure ConstantStructure (A : Prop) (X : Type) {Ty Tm : SetoidPresheaf.{v, w} K} (tp : SetoidPresheaf.Hom Tm Ty) where
  N : ∀ p : K.P, Ty.V p
  N_R : ∀ {p q : K.P} (h : K.le q p), Ty.R h (N p) (N q)
  num : ∀ (p : K.P), X → Tm.V p
  tp_num : ∀ (p : K.P) (k : X), Ty.R (K.refl p) (tp.map p (num p k)) (N p)
  num_R : ∀ {p q : K.P} (h : K.le q p) (k : X), Tm.R h (num p k) (num q k)
  num_inj : ∀ {p : K.P} {k k' : X}, Tm.R (K.refl p) (num p k) (num p k') → (k = k' → A) → A
  natCase : ∀ {p : K.P} (x : Tm.V p), Ty.R (K.refl p) (tp.map p x) (N p) →
    (C : Cover K p) × ((q : K.P) → (h : K.le q p) → C.C q h → {k : X // Tm.R h x (num q k)})

/-- A locally constant type relative to `A` in a larger universe. -/
def ConstantStructure.ulift {A : Prop} {X : Type} {Ty Tm : SetoidPresheaf.{v, w} K} {tp : SetoidPresheaf.Hom Tm Ty}
    (N : ConstantStructure A X tp) : ConstantStructure A X (SetoidPresheaf.Hom.ulift.{v, w, x₀} tp) where
  N p := ⟨N.N p⟩
  N_R h := N.N_R h
  num p k := ⟨N.num p k⟩
  tp_num p k := N.tp_num p k
  num_R h k := N.num_R h k
  num_inj e := N.num_inj e
  natCase x hx := ⟨(N.natCase x.down hx).1, fun q h m => (N.natCase x.down hx).2 q h m⟩

variable (L : Levels.{v, w} K)

/-- The relation of an element with a constant along an edge, as `Related` after restriction. -/
theorem _root_.SheafModel.Levels.num_related {A : Prop} {X : Type} (N : ConstantStructure A X (L.tp 1)) {p q : K.P} (h : K.le q p)
    (x : (L.kripkeCore.S p).El (N.N p)) (k : X)
    (e : (L.Tm 1).R h x.1 (N.num q k)) :
    Related (L.kripkeCore.S q) (L.kripkeCore.resEl h x)
      (⟨N.num q k, N.tp_num q k⟩ : (L.kripkeCore.S q).El (N.N q)) :=
  ⟨(L.Ty 1).R_func ((L.Ty 1).res_R h _) (N.N_R h), (L.Tm 1).R_func ((L.Tm 1).res_R h x.1) e⟩

variable {A : Prop}

/-- **Local natural numbers relative to `A` from natural numbers at level `1`.** -/
def _root_.SheafModel.Levels.localNat (N : ConstantStructure A Nat (L.tp 1)) : LocalNat A L.kripkeCore inferInstance where
  natC p := N.N p
  natIn {p} k := ⟨N.num p k, N.tp_num p k⟩
  res_nat h := (L.Ty 1).R_func ((L.Ty 1).res_R h _) (N.N_R h)
  res_natIn {p _} h k := L.num_related N h ⟨N.num p k, N.tp_num p k⟩ k (N.num_R h k)
  natIn_inj e := N.num_inj e
  natLoc {p} x := by
    refine Topology.mono (N.natCase x.1 x.2).1.sieve _ ?_ p (K.refl p) (N.natCase x.1 x.2).1.sieve_dense
    intro q h m
    exact m.elim fun m => ⟨((N.natCase x.1 x.2).2 q h m).1,
      L.num_related N h x _ ((N.natCase x.1 x.2).2 q h m).2⟩

/-- **The local case analysis of the natural numbers relative to `A`, with data.** -/
def _root_.SheafModel.Levels.natCase (N : ConstantStructure A Nat (L.tp 1)) {p : K.P}
    (x : (L.kripkeCore.S p).El ((L.localNat N).natC p)) :
    SheafModel.NatCase (coverSystem K) (L.localNat N) x where
  cov := (N.natCase x.1 x.2).1
  num q h m := ((N.natCase x.1 x.2).2 q h m).1
  num_spec q h m := L.num_related N h x _ ((N.natCase x.1 x.2).2 q h m).2

/-- **Local Booleans relative to `A` from locally constant Booleans at level `1`.** -/
def _root_.SheafModel.Levels.localBool (B : ConstantStructure A Bool (L.tp 1)) : LocalBool A L.kripkeCore inferInstance where
  boolC p := B.N p
  boolIn {p} b := ⟨B.num p b, B.tp_num p b⟩
  res_bool h := (L.Ty 1).R_func ((L.Ty 1).res_R h _) (B.N_R h)
  res_boolIn {p _} h b := L.num_related B h ⟨B.num p b, B.tp_num p b⟩ b (B.num_R h b)
  boolIn_inj e := B.num_inj e
  boolLoc {p} x := by
    refine Topology.mono (B.natCase x.1 x.2).1.sieve _ ?_ p (K.refl p) (B.natCase x.1 x.2).1.sieve_dense
    intro q h m
    exact m.elim fun m => ⟨((B.natCase x.1 x.2).2 q h m).1,
      L.num_related B h x _ ((B.natCase x.1 x.2).2 q h m).2⟩

/-- **The collapse under `A`**: when the empty sieve is dense under `A`, separation relates any
two elements of a code. -/
theorem _root_.SheafModel.Levels.collapse (hC : Topology.Collapses K A) (hTm : ∀ ℓ, (L.Tm ℓ).IsSheaf) {p : K.P} {ℓ : Nat}
    {X : (L.kripkeCore.S p).U ℓ} (x y : (L.kripkeCore.S p).El X) (a : A) : (L.kripkeCore.S p).Eqv X x y :=
  L.locallySeparated hTm ⟨fun _ _ => False, fun _ _ _ _ x => x⟩ (hC a p) x y fun _ _ f => f.elim

end ConstA

/-! ## The logical part from the levels -/

section Tower

variable {K : BasePreorder.{v}} [Topology K]

/-- **Levels of sheaves with the structures of the logical part**: universes, `Π` into the propositions, equality,
the closed sieves as propositions, natural numbers and Booleans relative to `A`, and unit types. -/
structure TowerData (A : Prop) (K : BasePreorder.{v}) [Topology K] (n : Nat) where
  L : Levels.{v, w} K
  tm_sheaf : ∀ ℓ, (L.Tm ℓ).IsSheaf
  ty_sheaf : ∀ ℓ, (L.Ty ℓ).IsSheaf
  univ : ∀ ℓ, ℓ < n → UniverseStructure (L.tp ℓ) (L.tp (ℓ + 1))
  piP : ∀ ℓ, PiStructure (L.tp ℓ) (L.tp 0) (L.tp 0)
  eq : ∀ ℓ, EqStructure (L.tp ℓ) (L.tp 0)
  prop : PropStructure (L.tp 0)
  nat : ConstantStructure A Nat (L.tp 1)
  bool : ConstantStructure A Bool (L.tp 1)
  unit : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → UnitStructure (L.tp ℓ)
  collapse : Topology.Collapses K A

namespace TowerData

variable {A : Prop} {n : Nat} (D : TowerData.{v, w} A K n)

/-- **The logical part of a model given by levels of sheaves.** -/
def toLogic : SheafModel.LogicalPart.{v, w} A K n where
  C := D.L.kripkeCore
  top := inferInstance
  prf_local := D.L.prf_local D.prop
  collapse x y a := D.L.collapse D.collapse D.tm_sheaf x y a
  nat := D.L.localNat D.nat
  bool := D.L.localBool D.bool
  cov := SheafModel.coverSystem K
  separated := D.L.locallySeparated D.tm_sheaf
  glue := D.L.coverGluing D.tm_sheaf D.ty_sheaf
  natCase x := D.L.natCase D.nat x
  univ := D.L.univ D.univ
  univIn := D.L.univIn D.univ
  univOut := D.L.univOut D.univ
  univOut_in := D.L.univOut_in D.univ
  univ_eqv := D.L.univ_eqv D.univ
  res_univ := D.L.res_univ D.univ
  res_univOut := D.L.res_univOut D.univ
  pi := D.L.pi D.piP
  lam := D.L.lam D.piP
  app := D.L.app D.piP
  pi_congr := D.L.pi_congr D.piP
  res_pi := D.L.res_pi D.piP
  eqC := D.L.eqC D.eq
  eq_intro := D.L.eq_intro D.eq
  eq_elim := D.L.eq_elim D.eq
  eq_congr := D.L.eq_congr D.eq
  res_eq := D.L.res_eq D.eq
  prop_ext := D.L.prop_ext D.prop
  unitCode := D.L.unitCode D.unit
  starEl := D.L.starEl D.unit
  unitCode_eqv := D.L.unitCode_eqv D.unit
  res_unitCode := D.L.res_unitCode D.unit

end TowerData

end Tower

/-! ## The sheaf model relative to `A` -/

section Sheaf

variable {K : BasePreorder.{0}} [Topology K] {A : Prop}

/-- **Related constants are equal up to the A-translation**, for an `A`-pointed topology. -/
theorem constantSection_inj {X : Type} (hA : Topology.Pointed K A) {p : K.P} {k k' : X}
    (e : (constSheaf K X).R (K.refl p) (constantSection p k) (constantSection p k')) : (k = k' → A) → A :=
  fun hne => by
    obtain ⟨T, hT, H⟩ := e
    exact hA p T hT fun t ht mt => by
      obtain ⟨T', hT', H'⟩ := H t ht mt ⟨.leaf, trivial⟩ ⟨.leaf, trivial⟩ ⟨⟩ trivial
      exact hA t T' hT' fun t' ht' mt' =>
        hne (H' t' ht' mt' ⟨.leaf, trivial⟩ ⟨.leaf, trivial⟩ ⟨⟩ trivial)

variable (X : Type) in
/-- **The locally constant `X`-valued functions of the sheaf model relative to `A`**,
at level `1`, for an `A`-pointed topology. -/
noncomputable def sheafConstant (hA : Topology.Pointed K A) :
    ConstantStructure A X (gluedLevel₁.{0} K).tp where
  N p := (constCode K X).V ⟨p⟩ ⟨⟩
  N_R h := (constCode K X).R (h := h) trivial
  num p k := ⟨(constCode K X).V ⟨p⟩ ⟨⟩,
    ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).inv ⟨p⟩ ⟨⟩ ⟨constantSection p k⟩⟩
  tp_num p _ := (Ty.sheafUniverse (unit (BasePreorder.lift K))).R_refl ⟨p⟩ ⟨⟩ _
  num_R h k := ⟨(constCode K X).R (h := h) trivial,
    ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).inv_R (h := h) trivial (constantSection_R h k)⟩
  num_inj {p k k'} e := by
    have e₁ := ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).to_R
      (h := (BasePreorder.lift K).refl ⟨p⟩) trivial e.snd
    have i₁ := ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).to_inv ⟨p⟩ ⟨⟩ ⟨constantSection p k⟩
    have i₂ := ((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).to_inv ⟨p⟩ ⟨⟩ ⟨constantSection p k'⟩
    have e₂ : (constSheaf K X).R (K.refl p) (constantSection p k) (constantSection p k') :=
      (constSheaf K X).R_trans (h := K.refl p) (h' := K.refl p) ((constSheaf K X).R_symm i₁)
        ((constSheaf K X).R_trans (h := K.refl p) (h' := K.refl p) e₁ i₂)
    exact constantSection_inj hA e₂
  natCase {p} x hx :=
    ⟨sheafCover (((constSheaf K X).gluedCodeIso (constSheaf_sheaf K X)).to ⟨p⟩ ⟨⟩
        (castU (X := constSheaf K X) (hX := constSheaf_sheaf K X) x hx)).down,
      fun q h m => ⟨(sheaf_mem _ q h m).a, constCase_spec x hx h (sheaf_mem _ q h m)⟩⟩

variable (K) in
/-- **The levels of the sheaf model with the structures of the logical part, relative to `A`**, for every topology that is
`A`-pointed and has `Collapses`. -/
noncomputable def sheafTowerData (hA : Topology.Pointed K A) (hC : Topology.Collapses K A) :
    TowerData.{0, 5} A K 5 where
  L := sheafLevels K
  tm_sheaf := sheafTmSheaf K
  ty_sheaf := sheafTySheaf K
  univ := sheafUnivs K
  piP := sheafPiPs K
  eq := sheafEqs K
  prop := sheafProp K
  nat := (sheafConstant Nat hA).ulift
  bool := (sheafConstant Bool hA).ulift
  unit := sheafUnits K
  collapse := hC

variable (K) in
/-- **The logical part of the sheaf model, relative to `A`**: the
universes `U_0 … U_4`, the impredicative `Π` and equality into `Ω_J`, `Nat` and `Bool` (separated
up to `A`), the unit type, covers, separation, gluing and the collapse under `A`. -/
noncomputable def sheafLogicalPart (hA : Topology.Pointed K A) (hC : Topology.Collapses K A) :
    SheafModel.LogicalPart.{0, 5} A K 5 :=
  (sheafTowerData K hA hC).toLogic

end Sheaf

/-- **The logical part of the sheaf model for `Topology.friedman A`.** -/
noncomputable def friedmanLogicalPart (K : BasePreorder.{0}) (A : Prop) :
    @SheafModel.LogicalPart.{0, 5} A K 5 :=
  @sheafLogicalPart K (Topology.friedman A) A (Topology.friedman_pointed A) (Topology.friedman_collapses A)

end SheafModel
