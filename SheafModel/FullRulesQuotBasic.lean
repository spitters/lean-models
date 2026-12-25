/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullRulesPi

/-!
# What the terms of the relation of a quotient denote

In a full model with the universe of propositions (`h0 : 0 < n`):

* `denotesTy_relTy`: the type `Tm.relTy l A` (`A → A → Sort 0`) denotes the code `M.relCode h0 A₀` when `A` denotes `A₀`;
* `denotes_relApp`, `denotesTy_relApp`: the term `Tm.relApp l A r a b` (`r a b`) denotes the value of the relation
  `M.relOf h0 r₀` at the values of `a` and `b`, as an element of the universe of propositions and as a code.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-- A weakened type denotes the restriction of the code under a binder. -/
theorem denotesTy_wk_extendAt {m : Nat} {X : Tm m} {l l' : Nat} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {X₀ : (M.C.S p).U l'} (hX : DenotesTy M X p ρ l' X₀) {q : K.P} (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) : DenotesTy M X.wk q (extendAt ρ A₀ hq y) l' (M.C.resU hq X₀) :=
  (denotesTy_wk X _ _).mpr (denotesTy_res hq (valuationRel_refl _) hX)

/-- A weakened term denotes the restriction of the element under a binder. -/
theorem denotes_wk_extendAt {m : Nat} {x : Tm m} {l l' : Nat} {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {X₀ : (M.C.S p).U l'} {x₀ : (M.C.S p).El X₀} (hx : Denotes M x p ρ l' X₀ x₀) {q : K.P}
    (hq : K.le q p) (y : (M.C.S q).El (M.C.resU hq A₀)) :
    Denotes M x.wk q (extendAt ρ A₀ hq y) l' (M.C.resU hq X₀) (M.C.resEl hq x₀) :=
  (denotes_wk x _ _).mpr (denotes_res hq (valuationRel_refl _) hx)

/-- The type of the predicates on `A`, under a binder: `A.wk → Sort 0` denotes the code of the predicates on the
restriction. -/
theorem denotesTy_predTy {m : Nat} {l : Nat} {A : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} (hA : DenotesTy M A p ρ l A₀) (q : K.P) (hq : K.le q p)
    (y : (M.C.S q).El (M.C.resU hq A₀)) :
    DenotesTy M (.pi l 1 A.wk (.sort 0)) q (extendAt ρ A₀ hq y) (TypeTheory.imax l 1)
      ((M.relFam h0 A₀).fam hq y) :=
  denotesTy_pi (B₀ := M.propFam h0 (M.C.resU hq A₀)) (denotesTy_wk_extendAt hA hq y)
    (fun s _ _ => denotesTy_sort_intro h0 s _)

/-- **The type of the relations on `A` denotes the code of the relations.** -/
theorem denotesTy_relTy {m : Nat} {l : Nat} {A : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} (hA : DenotesTy M A p ρ l A₀) :
    DenotesTy M (Tm.relTy l A) p ρ (TypeTheory.imax l (TypeTheory.imax l 1)) (M.relCode h0 A₀) :=
  denotesTy_pi (B₀ := M.relFam h0 A₀) hA (denotesTy_predTy h0 hA)

/-- **The term `r a b` denotes the value of the relation**, an element of the universe of propositions. -/
theorem denotes_relApp {m : Nat} {l : Nat} {A r a b : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {a₀ b₀ : (M.C.S p).El A₀}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (ha : Denotes M a p ρ l A₀ a₀)
    (hb : Denotes M b p ρ l A₀ b₀) :
    Denotes M (Tm.relApp l A r a b) p ρ 1 (M.univ.univ p 0 h0)
      (M.relVal h0 r₀ (K.refl p) (atR M.C a₀) (atR M.C b₀)) :=
  denotes_app (A₀ := M.C.resU (K.refl p) A₀) (B₀ := M.propFam h0 (M.C.resU (K.refl p) A₀))
    (tyW_closed ((denotesTy_inst A.wk a ρ (v := ⟨l, A₀, a₀⟩) ha).mpr ((denotesTy_wk A ρ _).mpr hA))
      (((M.C.S p).codeEq_equiv l).symm (M.C.resU_refl A₀)))
    (fun s _ _ => denotesTy_sort_intro h0 s _)
    (denotes_app (B₀ := M.relFam h0 A₀) hA (denotesTy_predTy h0 hA) hr ha)
    (elW_closed hb (valueRel_iff.mpr (Related.cast _ _)))

/-- **The term `r a b` denotes the proposition of the relation.** -/
theorem denotesTy_relApp {m : Nat} {l : Nat} {A r a b : Tm m} (h0 : 0 < n) {p : K.P} {ρ : Valuation M.C p m}
    {A₀ : (M.C.S p).U l} {r₀ : (M.C.S p).El (M.relCode h0 A₀)} {a₀ b₀ : (M.C.S p).El A₀}
    (hA : DenotesTy M A p ρ l A₀) (hr : Denotes M r p ρ _ (M.relCode h0 A₀) r₀) (ha : Denotes M a p ρ l A₀ a₀)
    (hb : Denotes M b p ρ l A₀ b₀) :
    DenotesTy M (Tm.relApp l A r a b) p ρ 0 ((M.relOf h0 r₀).rel (K.refl p) (atR M.C a₀) (atR M.C b₀)) :=
  tyW_of_elW h0 (denotes_relApp h0 hA hr ha hb)

end Full

end SheafModel
