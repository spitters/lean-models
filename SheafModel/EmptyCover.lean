/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.LogicalPart
import SheafModel.GluedTransport

/-!
# Sums relative to a proposition

* `Topology.PointedCollapsing K A`: the topology is pointed for `A`, and `A` makes the empty sieve dense.
* `boolNum_ne`: a proof that `true` and `false` are related gives `A`.
* `Ty.IsSheaf.ofEmptyCover`: if `A` holds, every sheaf has an element at every stage, the amalgamation of the empty family.
* `SumStructure`: sums in a level; every element is locally an injection, and an equation between a left and a right
  injection gives `A`.
* `TowerData.sumOf`: sums in the levels give the sum part of the model.
-/

set_option autoImplicit false

namespace SheafModel

universe u v w x₀

open Sheaf

/-! ## The hypothesis on the topology -/

/-- **A topology for sums relative to `A`**: `A`-pointed (dense sieves are inhabited up to the
A-translation) and with the empty sieve dense under `A`. -/
structure _root_.Sheaf.Topology.PointedCollapsing (K : BasePreorder.{u}) [Topology K] (A : Prop) : Prop where
  pointed : Topology.Pointed K A
  collapse : Topology.Collapses K A

/-- The A-translation topology has `PointedCollapsing`. -/
theorem _root_.Sheaf.Topology.PointedCollapsing.friedman {K : BasePreorder.{u}} (A : Prop) : @Topology.PointedCollapsing K (Topology.friedman A) A :=
  @Topology.PointedCollapsing.mk K (Topology.friedman A) A (Topology.friedman_pointed A) (Topology.friedman_collapses A)

/-- `PointedCollapsing` passes to the lifted stages. -/
theorem _root_.Sheaf.Topology.PointedCollapsing.lift {K : BasePreorder.{u}} [Topology K] {A : Prop} (hA : Topology.PointedCollapsing K A) :
    Topology.PointedCollapsing (BasePreorder.lift K) A :=
  ⟨fun p S hS H => hA.pointed p.down (sieveDown S) hS fun t k m => H ⟨t⟩ k m,
    fun a p => hA.collapse a p.down⟩

/-! ## The Boolean constants up to `A` -/

section Bool

variable {K : BasePreorder.{u}} [Topology K] {A : Prop}

/-- Related Boolean constants are equal, up to the A-translation. -/
theorem boolNum_inj (hA : Topology.PointedCollapsing K A) {p : K.P} {k k' : Bool}
    (e : (setoidPresheafOf (boolTy K)).R (K.refl p) (boolNum K p k) (boolNum K p k')) : (k = k' → A) → A :=
  fun hne => by
    obtain ⟨T, hT, H⟩ := e
    exact hA.pointed p T hT fun t ht mt => by
      obtain ⟨T', hT', H'⟩ := H t ht mt ⟨.leaf, trivial⟩ ⟨.leaf, trivial⟩ ⟨⟩ trivial
      exact hA.pointed t T' hT' fun t' ht' mt' =>
        hne (congrArg ULift.down (H' t' ht' mt' ⟨.leaf, trivial⟩ ⟨.leaf, trivial⟩ ⟨⟩ trivial))

/-- **`true` and `false` are related only under `A`.** -/
theorem boolNum_ne (hA : Topology.PointedCollapsing K A) {p : K.P}
    (e : (setoidPresheafOf (boolTy K)).R (K.refl p) (boolNum K p true) (boolNum K p false)) : A :=
  boolNum_inj hA e fun h => Bool.noConfusion h

end Bool

/-! ## Sheaves under `A` -/

section SheafA

variable {K : BasePreorder.{u}} [Topology K] {A : Prop} {Γ : Ctx K} {T : Ty Γ}

/-- **Under `A` a sheaf has an element at every stage**: the amalgamation of the empty family over
the empty sieve. -/
def _root_.Sheaf.Ty.IsSheaf.ofEmptyCover (hT : T.IsSheaf) (hC : Topology.Collapses K A) (a : A) {p : K.P}
    (γ : Γ.V p) : T.V p γ :=
  hT.glueOfSieve γ ⟨fun _ _ => False, fun _ _ _ _ x => x⟩ (hC a p) (fun _ _ m => m.elim)
    (fun _ _ _ _ m => m.elim)

/-- **Under `A` any two elements of a sheaf are related along every edge.** -/
theorem _root_.Sheaf.Ty.IsSheaf.R_ofEmptyCover (hT : T.IsSheaf) (hC : Topology.Collapses K A) (a : A)
    {p q : K.P} {h : K.le q p} {γ : Γ.V p} {γ' : Γ.V q} (r : Γ.R h γ γ') (x : T.V p γ)
    (y : T.V q γ') : T.R r x y :=
  hT.separated.R_of r ⟨fun _ _ => False, fun _ _ _ _ x => x⟩ (hC a q) fun _ _ m => m.elim

end SheafA

/-! ## Sums relative to `A` in a level -/

section SumStrSec

variable {K : BasePreorder.{v}} [Topology K]

/-- **Sums in a level, relative to `Goal`**: two injections, injective, such that an equation between a left and a right
injection gives `Goal`, and every element is an injection at the members of a cover. -/
structure SumStructure (Goal : Prop) {Ty Tm : SetoidPresheaf.{v, w} K} (tp : SetoidPresheaf.Hom Tm Ty) where
  Sum : ∀ {p : K.P}, Ty.V p → Ty.V p → Ty.V p
  Sum_R : ∀ {p q : K.P} (h : K.le q p) {A B : Ty.V p} {A' B' : Ty.V q}, Ty.R h A A' →
    Ty.R h B B' → Ty.R h (Sum A B) (Sum A' B')
  inl : ∀ {p : K.P} (A _ : Ty.V p) (a : Tm.V p), Ty.R (K.refl p) (tp.map p a) A → Tm.V p
  inr : ∀ {p : K.P} (_ B : Ty.V p) (b : Tm.V p), Ty.R (K.refl p) (tp.map p b) B → Tm.V p
  tp_inl : ∀ {p : K.P} (A B : Ty.V p) (a : Tm.V p) (ha : Ty.R (K.refl p) (tp.map p a) A),
    Ty.R (K.refl p) (tp.map p (inl A B a ha)) (Sum A B)
  tp_inr : ∀ {p : K.P} (A B : Ty.V p) (b : Tm.V p) (hb : Ty.R (K.refl p) (tp.map p b) B),
    Ty.R (K.refl p) (tp.map p (inr A B b hb)) (Sum A B)
  inl_R : ∀ {p q : K.P} (h : K.le q p) {A B : Ty.V p} {A' B' : Ty.V q} {a : Tm.V p} {a' : Tm.V q}
    (ha : Ty.R (K.refl p) (tp.map p a) A) (ha' : Ty.R (K.refl q) (tp.map q a') A'),
    Ty.R h A A' → Ty.R h B B' → Tm.R h a a' → Tm.R h (inl A B a ha) (inl A' B' a' ha')
  inr_R : ∀ {p q : K.P} (h : K.le q p) {A B : Ty.V p} {A' B' : Ty.V q} {b : Tm.V p} {b' : Tm.V q}
    (hb : Ty.R (K.refl p) (tp.map p b) B) (hb' : Ty.R (K.refl q) (tp.map q b') B'),
    Ty.R h A A' → Ty.R h B B' → Tm.R h b b' → Tm.R h (inr A B b hb) (inr A' B' b' hb')
  inl_inj : ∀ {p : K.P} {A B A' B' : Ty.V p} {a a' : Tm.V p} (ha : Ty.R (K.refl p) (tp.map p a) A)
    (ha' : Ty.R (K.refl p) (tp.map p a') A'), Ty.R (K.refl p) A A' → Ty.R (K.refl p) B B' →
    Tm.R (K.refl p) (inl A B a ha) (inl A' B' a' ha') → Tm.R (K.refl p) a a'
  inr_inj : ∀ {p : K.P} {A B A' B' : Ty.V p} {b b' : Tm.V p} (hb : Ty.R (K.refl p) (tp.map p b) B)
    (hb' : Ty.R (K.refl p) (tp.map p b') B'), Ty.R (K.refl p) A A' → Ty.R (K.refl p) B B' →
    Tm.R (K.refl p) (inr A B b hb) (inr A' B' b' hb') → Tm.R (K.refl p) b b'
  inl_inr : ∀ {p : K.P} {A B A' B' : Ty.V p} {a b : Tm.V p} (ha : Ty.R (K.refl p) (tp.map p a) A)
    (hb : Ty.R (K.refl p) (tp.map p b) B'), Ty.R (K.refl p) A A' → Ty.R (K.refl p) B B' →
    Tm.R (K.refl p) (inl A B a ha) (inr A' B' b hb) → Goal
  /-- Every element over a sum is an injection at the members of a cover. -/
  case : ∀ {p : K.P} (A B : Ty.V p) (s : Tm.V p), Ty.R (K.refl p) (tp.map p s) (Sum A B) →
    (C : Cover K p) × ((q : K.P) → (h : K.le q p) → C.C q h →
      PSum {a : {a : Tm.V q // Ty.R (K.refl q) (tp.map q a) (Ty.res h A)} //
          Tm.R h s (inl (Ty.res h A) (Ty.res h B) a.1 a.2)}
        {b : {b : Tm.V q // Ty.R (K.refl q) (tp.map q b) (Ty.res h B)} //
          Tm.R h s (inr (Ty.res h A) (Ty.res h B) b.1 b.2)})

end SumStrSec

section Transfer

variable {K : BasePreorder.{v}} [Topology K] {Goal : Prop}

/-- **Sums relative to `A` over the lifted stages, over the stages.** -/
def SumStructure.unlift {Ty Tm : SetoidPresheaf.{v + 1, w} (BasePreorder.lift K)} {tp : SetoidPresheaf.Hom Tm Ty} (S : SumStructure Goal tp) :
    SumStructure Goal tp.unlift where
  Sum A B := S.Sum (p := ⟨_⟩) A B
  Sum_R h := fun eA eB => S.Sum_R (p := ⟨_⟩) (q := ⟨_⟩) h eA eB
  inl A B a ha := S.inl (p := ⟨_⟩) A B a ha
  inr A B b hb := S.inr (p := ⟨_⟩) A B b hb
  tp_inl A B a ha := S.tp_inl (p := ⟨_⟩) A B a ha
  tp_inr A B b hb := S.tp_inr (p := ⟨_⟩) A B b hb
  inl_R h := fun ha ha' eA eB ea => S.inl_R (p := ⟨_⟩) (q := ⟨_⟩) h ha ha' eA eB ea
  inr_R h := fun hb hb' eA eB eb => S.inr_R (p := ⟨_⟩) (q := ⟨_⟩) h hb hb' eA eB eb
  inl_inj ha ha' eA eB e := S.inl_inj (p := ⟨_⟩) ha ha' eA eB e
  inr_inj hb hb' eA eB e := S.inr_inj (p := ⟨_⟩) hb hb' eA eB e
  inl_inr ha hb eA eB := S.inl_inr (p := ⟨_⟩) ha hb eA eB
  case {p} A B s hs :=
    ⟨Cover.down (S.case (p := ⟨p⟩) A B s hs).1,
      fun q h m => (S.case (p := ⟨p⟩) A B s hs).2 ⟨q⟩ h ⟨Wit.lift m.1, m.2⟩⟩

/-- **Sums relative to `A` in a larger universe.** -/
def SumStructure.ulift {Ty Tm : SetoidPresheaf.{v, w} K} {tp : SetoidPresheaf.Hom Tm Ty} (S : SumStructure Goal tp) :
    SumStructure Goal (SetoidPresheaf.Hom.ulift.{v, w, x₀} tp) where
  Sum A B := ⟨S.Sum A.down B.down⟩
  Sum_R h := fun eA eB => S.Sum_R h eA eB
  inl A B a ha := ⟨S.inl A.down B.down a.down ha⟩
  inr A B b hb := ⟨S.inr A.down B.down b.down hb⟩
  tp_inl A B a ha := S.tp_inl A.down B.down a.down ha
  tp_inr A B b hb := S.tp_inr A.down B.down b.down hb
  inl_R h := fun ha ha' eA eB ea => S.inl_R h ha ha' eA eB ea
  inr_R h := fun hb hb' eA eB eb => S.inr_R h hb hb' eA eB eb
  inl_inj ha ha' eA eB e := S.inl_inj ha ha' eA eB e
  inr_inj hb hb' eA eB e := S.inr_inj hb hb' eA eB e
  inl_inr ha hb eA eB := S.inl_inr ha hb eA eB
  case A B s hs :=
    ⟨(S.case A.down B.down s.down hs).1, fun q h m =>
      PSum.casesOn (motive := fun _ => PSum {a : {a : (SetoidPresheaf.ulift.{v, w, x₀} Tm).V q //
            (SetoidPresheaf.ulift.{v, w, x₀} Ty).R (K.refl q) ((SetoidPresheaf.Hom.ulift.{v, w, x₀} tp).map q a)
              ((SetoidPresheaf.ulift.{v, w, x₀} Ty).res h A)} //
          (SetoidPresheaf.ulift.{v, w, x₀} Tm).R h s ⟨S.inl (Ty.res h A.down) (Ty.res h B.down) a.1.down a.2⟩}
        {b : {b : (SetoidPresheaf.ulift.{v, w, x₀} Tm).V q //
            (SetoidPresheaf.ulift.{v, w, x₀} Ty).R (K.refl q) ((SetoidPresheaf.Hom.ulift.{v, w, x₀} tp).map q b)
              ((SetoidPresheaf.ulift.{v, w, x₀} Ty).res h B)} //
          (SetoidPresheaf.ulift.{v, w, x₀} Tm).R h s ⟨S.inr (Ty.res h A.down) (Ty.res h B.down) b.1.down b.2⟩})
        ((S.case A.down B.down s.down hs).2 q h m)
        (fun a => PSum.inl ⟨⟨⟨a.1.1⟩, a.1.2⟩, a.2⟩)
        (fun b => PSum.inr ⟨⟨⟨b.1.1⟩, b.1.2⟩, b.2⟩)⟩

end Transfer

/-! ## The sum part from sums in the levels -/

section Levels

variable {K : BasePreorder.{v}} [Topology K]

section NatLevelsA

variable {Goal : Prop} (L : Levels.{v, w} K) {n : Nat}
  (S : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → SumStructure Goal (L.tp ℓ))

/-- **Sums.** -/
def _root_.SheafModel.Levels.sumCode {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) (A B : (L.kripkeCore.S p).U ℓ) :
    (L.kripkeCore.S p).U ℓ :=
  (S ℓ h₁ h).Sum A B

def _root_.SheafModel.Levels.inlEl {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (L.kripkeCore.S p).U ℓ}
    (x : (L.kripkeCore.S p).El A) : (L.kripkeCore.S p).El (L.sumCode S h₁ h A B) :=
  ⟨(S ℓ h₁ h).inl A B x.1 x.2, (S ℓ h₁ h).tp_inl A B x.1 x.2⟩

def _root_.SheafModel.Levels.inrEl {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (L.kripkeCore.S p).U ℓ}
    (y : (L.kripkeCore.S p).El B) : (L.kripkeCore.S p).El (L.sumCode S h₁ h A B) :=
  ⟨(S ℓ h₁ h).inr A B y.1 y.2, (S ℓ h₁ h).tp_inr A B y.1 y.2⟩

/-- **The local case analysis of a sum, with data.** -/
def _root_.SheafModel.Levels.sumCase {p : K.P} {ℓ : Nat} {h₁ : 1 ≤ ℓ} {h : ℓ ≤ n} {A B : (L.kripkeCore.S p).U ℓ}
    (s : (L.kripkeCore.S p).El (L.sumCode S h₁ h A B)) : (c : (coverSystem K).Cov p) ×'
      ∀ (q : K.P) (hq : K.le q p), (coverSystem K).mem c q hq →
        PSum {a : (L.kripkeCore.S q).El (L.kripkeCore.resU hq A) // Related (L.kripkeCore.S q) (L.kripkeCore.resEl hq s)
            (L.inlEl S (h₁ := h₁) (h := h) (B := L.kripkeCore.resU hq B) a)}
          {b : (L.kripkeCore.S q).El (L.kripkeCore.resU hq B) // Related (L.kripkeCore.S q) (L.kripkeCore.resEl hq s)
            (L.inrEl S (h₁ := h₁) (h := h) (A := L.kripkeCore.resU hq A) b)} :=
  ⟨((S ℓ h₁ h).case A B s.1 s.2).1, fun q hq m =>
    PSum.casesOn (motive := fun _ => PSum {a : (L.kripkeCore.S q).El (L.kripkeCore.resU hq A) //
          Related (L.kripkeCore.S q) (L.kripkeCore.resEl hq s)
            (L.inlEl S (h₁ := h₁) (h := h) (B := L.kripkeCore.resU hq B) a)}
        {b : (L.kripkeCore.S q).El (L.kripkeCore.resU hq B) // Related (L.kripkeCore.S q) (L.kripkeCore.resEl hq s)
            (L.inrEl S (h₁ := h₁) (h := h) (A := L.kripkeCore.resU hq A) b)})
      (((S ℓ h₁ h).case A B s.1 s.2).2 q hq m)
      (fun a => PSum.inl ⟨a.1, L.related_of_R ((L.Tm ℓ).R_func ((L.Tm ℓ).res_R hq s.1) a.2)⟩)
      (fun b => PSum.inr ⟨b.1, L.related_of_R ((L.Tm ℓ).R_func ((L.Tm ℓ).res_R hq s.1) b.2)⟩)⟩

theorem _root_.SheafModel.Levels.inlEl_inj {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (L.kripkeCore.S p).U ℓ}
    (cA : (L.kripkeCore.S p).CodeEq A A') (cB : (L.kripkeCore.S p).CodeEq B B') (a : (L.kripkeCore.S p).El A)
    (a' : (L.kripkeCore.S p).El A') :
    Related (L.kripkeCore.S p) (L.inlEl S (h₁ := h₁) (h := h) (B := B) a)
      (L.inlEl S (h₁ := h₁) (h := h) (B := B') a') → Related (L.kripkeCore.S p) a a' :=
  fun e => e.elim fun _ e => L.related_of_R ((S ℓ h₁ h).inl_inj a.2 a'.2 cA cB e)

theorem _root_.SheafModel.Levels.inrEl_inj {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (L.kripkeCore.S p).U ℓ}
    (cA : (L.kripkeCore.S p).CodeEq A A') (cB : (L.kripkeCore.S p).CodeEq B B') (b : (L.kripkeCore.S p).El B)
    (b' : (L.kripkeCore.S p).El B') :
    Related (L.kripkeCore.S p) (L.inrEl S (h₁ := h₁) (h := h) (A := A) b)
      (L.inrEl S (h₁ := h₁) (h := h) (A := A') b') → Related (L.kripkeCore.S p) b b' :=
  fun e => e.elim fun _ e => L.related_of_R ((S ℓ h₁ h).inr_inj b.2 b'.2 cA cB e)

theorem _root_.SheafModel.Levels.inlEl_inrEl {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (L.kripkeCore.S p).U ℓ}
    (cA : (L.kripkeCore.S p).CodeEq A A') (cB : (L.kripkeCore.S p).CodeEq B B') (a : (L.kripkeCore.S p).El A)
    (b : (L.kripkeCore.S p).El B') :
    Related (L.kripkeCore.S p) (L.inlEl S (h₁ := h₁) (h := h) (B := B) a)
      (L.inrEl S (h₁ := h₁) (h := h) (A := A') b) → Goal :=
  fun e => e.elim fun _ e => (S ℓ h₁ h).inl_inr a.2 b.2 cA cB e

theorem _root_.SheafModel.Levels.sumCode_congr {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (L.kripkeCore.S p).U ℓ}
    (cA : (L.kripkeCore.S p).CodeEq A A') (cB : (L.kripkeCore.S p).CodeEq B B') :
    (L.kripkeCore.S p).CodeEq (L.sumCode S h₁ h A B) (L.sumCode S h₁ h A' B') :=
  (S ℓ h₁ h).Sum_R (K.refl p) cA cB

theorem _root_.SheafModel.Levels.inlEl_related {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (L.kripkeCore.S p).U ℓ}
    (cB : (L.kripkeCore.S p).CodeEq B B') (a : (L.kripkeCore.S p).El A) (a' : (L.kripkeCore.S p).El A')
    (e : Related (L.kripkeCore.S p) a a') :
    Related (L.kripkeCore.S p) (L.inlEl S (h₁ := h₁) (h := h) (B := B) a)
      (L.inlEl S (h₁ := h₁) (h := h) (B := B') a') :=
  e.elim fun cA e => L.related_of_R ((S ℓ h₁ h).inl_R (K.refl p) a.2 a'.2 cA cB e)

theorem _root_.SheafModel.Levels.inrEl_related {p : K.P} {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n) {A A' B B' : (L.kripkeCore.S p).U ℓ}
    (cA : (L.kripkeCore.S p).CodeEq A A') (b : (L.kripkeCore.S p).El B) (b' : (L.kripkeCore.S p).El B')
    (e : Related (L.kripkeCore.S p) b b') :
    Related (L.kripkeCore.S p) (L.inrEl S (h₁ := h₁) (h := h) (A := A) b)
      (L.inrEl S (h₁ := h₁) (h := h) (A := A') b') :=
  e.elim fun cB e => L.related_of_R ((S ℓ h₁ h).inr_R (K.refl p) b.2 b'.2 cA cB e)

theorem _root_.SheafModel.Levels.res_sumCode {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n)
    {A B : (L.kripkeCore.S p).U ℓ} :
    (L.kripkeCore.S q).CodeEq (L.kripkeCore.resU hq (L.sumCode S h₁ h A B))
      (L.sumCode S h₁ h (L.kripkeCore.resU hq A) (L.kripkeCore.resU hq B)) :=
  (L.Ty ℓ).R_func ((L.Ty ℓ).res_R hq _)
    ((S ℓ h₁ h).Sum_R hq ((L.Ty ℓ).res_R hq A) ((L.Ty ℓ).res_R hq B))

theorem _root_.SheafModel.Levels.res_inlEl {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n)
    {A B : (L.kripkeCore.S p).U ℓ} (x : (L.kripkeCore.S p).El A) :
    (L.kripkeCore.S q).Eqv _ ((L.kripkeCore.S q).cast (L.res_sumCode S hq h₁ h)
      (L.kripkeCore.resEl hq (L.inlEl S (B := B) x))) (L.inlEl S (L.kripkeCore.resEl hq x)) :=
  (L.Tm ℓ).R_func ((L.Tm ℓ).res_R hq _) ((S ℓ h₁ h).inl_R hq x.2 (L.kripkeCore.resEl hq x).2
    ((L.Ty ℓ).res_R hq A) ((L.Ty ℓ).res_R hq B) ((L.Tm ℓ).res_R hq x.1))

theorem _root_.SheafModel.Levels.res_inrEl {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h₁ : 1 ≤ ℓ) (h : ℓ ≤ n)
    {A B : (L.kripkeCore.S p).U ℓ} (y : (L.kripkeCore.S p).El B) :
    (L.kripkeCore.S q).Eqv _ ((L.kripkeCore.S q).cast (L.res_sumCode S hq h₁ h)
      (L.kripkeCore.resEl hq (L.inrEl S (A := A) y))) (L.inrEl S (L.kripkeCore.resEl hq y)) :=
  (L.Tm ℓ).R_func ((L.Tm ℓ).res_R hq _) ((S ℓ h₁ h).inr_R hq y.2 (L.kripkeCore.resEl hq y).2
    ((L.Ty ℓ).res_R hq A) ((L.Ty ℓ).res_R hq B) ((L.Tm ℓ).res_R hq y.1))

end NatLevelsA

namespace TowerData

variable {Goal : Prop} {n : Nat} (D : TowerData.{v, w} Goal K n)
  (S : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → SumStructure Goal (D.L.tp ℓ))

/-- **The sum part given by sums in the levels.** -/
def sumOf : SheafModel.SumPart D.toLogic where
  sumCode := D.L.sumCode S
  inlEl := D.L.inlEl S
  inrEl := D.L.inrEl S
  sumCase := D.L.sumCase S
  inlEl_inj := D.L.inlEl_inj S
  inrEl_inj := D.L.inrEl_inj S
  inlEl_inrEl := D.L.inlEl_inrEl S
  sumCode_congr := D.L.sumCode_congr S
  inlEl_related := D.L.inlEl_related S
  inrEl_related := D.L.inrEl_related S
  res_sumCode := D.L.res_sumCode S
  res_inlEl := D.L.res_inlEl S
  res_inrEl := D.L.res_inrEl S

end TowerData

end Levels

end SheafModel
