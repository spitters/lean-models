/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.StepFib
import SheafModel.StepPi
import SheafModel.StepNat
import SheafModel.StepSum
import SheafModel.StepQuot
import SheafModel.FullOfInvQuot

/-!
# Natural numbers, sums and quotients of the general step, from comparisons

For the data `S : StepBase Goal K n` of a step, `S.Cmp` is the comparison of the inductive types of the model below
`S.T` with those of the model above `S.B`: the code of the model above of the natural numbers, of a sum and of a
quotient of the model below is isomorphic to the natural numbers, the sum and the quotient of the model above,
naturally along restriction.

From a comparison `c : S.Cmp`:

* `stepNatCmp S c : NatCmp Goal S.B.nat S.deco`: the natural numbers of the step are the code of the step of the
  natural numbers of the model below (level `1`, which is a level from `1` to `n`);
* `stepSumCmp S c : SumCmp S.B.sum S.deco` and `stepQuotCmp S c : QuotCmp S.B.quot S.deco`, by the kind
  `Tower.lvl n ℓ` of the level:
  * at the level `0` and the levels above `n` (`StepInd.directSum`, `StepInd.directQuot`) the former is that of the
    model above on the first components, with the identity as isomorphism;
  * at the levels `1` to `n` (`StepInd.lowSum`, `StepInd.lowQuot`) the former is the code of the step of the former
    of the model below on the codes of the model below of the arguments, and the isomorphism is that of the
    comparison followed by the isomorphism of an equality of codes (`StepInd.sumEq`, `StepInd.quotEq`).

The recursors follow from `NatCmp.full`, `SumCmp.full` and `QuotCmp.full`.
-/

set_option autoImplicit false

universe v w

namespace SheafModel

open Sheaf

/-! ## Congruence of the sums and the quotients of a core -/

section Congr

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-- A code is the restriction along the identity of every code equal to it. -/
theorem CodeAlong.of_codeEq {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} (c : (C.S p).CodeEq A A') :
    CodeAlong C (K.refl p) A A' :=
  ((C.S p).codeEq_equiv ℓ).trans (C.resU_refl A) c

/-- The sums of equal codes are equal codes. -/
theorem FullSum.sum_codeEq (N : FullSum C) {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A A' B B' : (C.S p).U ℓ}
    (cA : (C.S p).CodeEq A A') (cB : (C.S p).CodeEq B B') :
    (C.S p).CodeEq (N.sum hℓ A B) (N.sum hℓ A' B') :=
  ((C.S p).codeEq_equiv ℓ).trans (((C.S p).codeEq_equiv ℓ).symm (C.resU_refl (N.sum hℓ A B)))
    (N.sum_along (K.refl p) hℓ (CodeAlong.of_codeEq cA) (CodeAlong.of_codeEq cB))

/-- The quotients of equal codes by relations that agree at related elements are equal codes. -/
theorem FullQuot.quot_codeEq (N : FullQuot C) {p : K.P} {ℓ : Nat} {A A' : (C.S p).U ℓ} {R : KripkeRelation C A}
    {R' : KripkeRelation C A'} (cA : (C.S p).CodeEq A A') (cR : RelationAlong C (K.refl p) R R') :
    (C.S p).CodeEq (N.quot A R) (N.quot A' R') :=
  ((C.S p).codeEq_equiv ℓ).trans (((C.S p).codeEq_equiv ℓ).symm (C.resU_refl (N.quot A R)))
    (N.quot_along (K.refl p) (CodeAlong.of_codeEq cA) cR)

end Congr

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} (S : StepBase.{v, w} Goal K n)

/-! ## The comparisons -/

/-- **The comparisons of a step**: the code of the model above of an inductive type of the model below is isomorphic
to the inductive type of the model above, naturally. -/
structure StepBase.Cmp (S : StepBase.{v, w} Goal K n) : Type (max v (w + 1)) where
  /-- The natural numbers. -/
  nat : (p : K.P) → KIso S.B.C (S.fib (ℓ := 0) (S.T.nat.natC p)) (S.B.nat.natC p)
  nat_along : ∀ {p q : K.P} (h : K.le q p), KIso.Along h (nat p) (nat q)
  /-- The sums. -/
  sum : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ + 1) (X Y : (S.T.C.S p).U (ℓ + 1)),
    KIso S.B.C (S.fib (S.T.sum.sum hℓ X Y)) (S.B.sum.sum hℓ (S.fib X) (S.fib Y))
  sum_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ + 1) {X Y : (S.T.C.S p).U (ℓ + 1)}
    {X₁ Y₁ : (S.T.C.S q).U (ℓ + 1)}, CodeAlong S.T.C h X X₁ → CodeAlong S.T.C h Y Y₁ →
    KIso.Along h (sum hℓ X Y) (sum hℓ X₁ Y₁)
  /-- The quotients. -/
  quot : ∀ {p : K.P} {ℓ : Nat} (X : (S.T.C.S p).U (ℓ + 1)) (R : KripkeRelation S.T.C X),
    KIso S.B.C (S.fib (S.T.quot.quot X R)) (S.B.quot.quot (S.fib X) (S.relB R))
  quot_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {X : (S.T.C.S p).U (ℓ + 1)} {X₁ : (S.T.C.S q).U (ℓ + 1)}
    {R : KripkeRelation S.T.C X} {R₁ : KripkeRelation S.T.C X₁}, CodeAlong S.T.C h X X₁ →
    RelationAlong S.T.C h R R₁ → KIso.Along h (quot X R) (quot X₁ R₁)

/-! ## The natural numbers -/

/-- **The natural numbers of the step**: the code of the step of the natural numbers of the model below, isomorphic
to the natural numbers of the model above by the comparison. -/
def stepNatCmp (c : S.Cmp) : NatCmp Goal S.B.nat S.deco where
  natC := fun p => S.ofCodeT (S.T.nat.natC p) S.pos
  nat_along := fun {p q} h => ((S.core.S q).codeEq_equiv 1).trans
    (S.ofCodeT_res h (S.T.nat.natC p) S.pos) (S.ofCodeT_congr S.pos (S.T.nat.nat_along h))
  iso := fun p => c.nat p
  iso_along := fun {_ _} h => c.nat_along h

namespace StepInd

/-! ## Sums -/

/-- The sum former of one level of the step, with its isomorphism with the sum of the model above. -/
structure SumAt (ℓ : Nat) : Type (max v (w + 1)) where
  sum : ∀ {p : K.P}, 1 ≤ ℓ → (S.core.S p).U ℓ → (S.core.S p).U ℓ → (S.core.S p).U ℓ
  sum_along : ∀ {p q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : (S.core.S p).U ℓ} {A₁ B₁ : (S.core.S q).U ℓ},
    CodeAlong S.core h A A₁ → CodeAlong S.core h B B₁ → CodeAlong S.core h (sum hℓ A B) (sum hℓ A₁ B₁)
  iso : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (A B : (S.core.S p).U ℓ), KIso S.B.C (sum hℓ A B).1 (S.B.sum.sum hℓ A.1 B.1)
  iso_along : ∀ {p q : K.P} (h : K.le q p) (hℓ : 1 ≤ ℓ) {A B : (S.core.S p).U ℓ} {A₁ B₁ : (S.core.S q).U ℓ},
    CodeAlong S.core h A A₁ → CodeAlong S.core h B B₁ → KIso.Along h (iso hℓ A B) (iso hℓ A₁ B₁)

/-- The sum at a level formed directly: that of the model above, with the identity. -/
def directSum {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ) : SumAt S ℓ where
  sum := fun {_} hℓ A B => StepBase.hiCode (S.B.sum.sum hℓ A.1 B.1) hd
  sum_along := fun {_ _} h hℓ {_ _ _ _} cA cB => S.B.sum.sum_along h hℓ cA cB
  iso := fun {_} hℓ A B => KIso.refl (S.B.sum.sum hℓ A.1 B.1)
  iso_along := fun {_ _} h _ {_ _ _ _} _ _ => KIso.Along.ofCodeEq h _ _

/-- The sum of the model above of the codes of the codes of the model below of two codes of a level from `1` to `n`
is the sum of the two codes. -/
theorem sumEq {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ + 1) (h₂ : ℓ + 1 ≤ n) (A B : (S.core.S p).U (ℓ + 1)) :
    (S.B.C.S p).CodeEq (S.B.sum.sum hℓ (S.fib (S.codeT A h₂)) (S.fib (S.codeT B h₂))) (S.B.sum.sum hℓ A.1 B.1) :=
  S.B.sum.sum_codeEq hℓ (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm (S.eq_fib A h₂))
    (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm (S.eq_fib B h₂))

/-- The sum at a level from `1` to `n`: the code of the step of the sum of the model below, with the isomorphism of
the comparison. -/
def lowSum (c : S.Cmp) {ℓ : Nat} (h₂ : ℓ + 1 ≤ n) : SumAt S (ℓ + 1) where
  sum := fun {_} hℓ A B => S.ofCodeT (S.T.sum.sum hℓ (S.codeT A h₂) (S.codeT B h₂)) h₂
  sum_along := fun {_ q} h hℓ {A B A₁ B₁} cA cB => ((S.core.S q).codeEq_equiv (ℓ + 1)).trans
    (S.ofCodeT_res h (S.T.sum.sum hℓ (S.codeT A h₂) (S.codeT B h₂)) h₂)
    (S.ofCodeT_congr h₂ (S.T.sum.sum_along h hℓ ((StepPi.codeAlong_iff S h A A₁ h₂).mp cA)
      ((StepPi.codeAlong_iff S h B B₁ h₂).mp cB)))
  iso := fun {_} hℓ A B => (c.sum hℓ (S.codeT A h₂) (S.codeT B h₂)).trans (KIso.ofCodeEq (sumEq S hℓ h₂ A B))
  iso_along := fun {_ _} h hℓ {A B A₁ B₁} cA cB => KIso.Along.trans
    (c.sum_along h hℓ ((StepPi.codeAlong_iff S h A A₁ h₂).mp cA) ((StepPi.codeAlong_iff S h B B₁ h₂).mp cB))
    (KIso.Along.ofCodeEq h (sumEq S hℓ h₂ A B) (sumEq S hℓ h₂ A₁ B₁))

/-- The sum of a level, by the kind of the level. -/
def sumAt (c : S.Cmp) : {ℓ : Nat} → Tower.Lvl n ℓ → SumAt S ℓ
  | _, .direct hd => directSum S hd
  | 0, .low h₁ _ => absurd h₁ (Nat.not_succ_le_zero 0)
  | _ + 1, .low _ h₂ => lowSum S c h₂

/-! ## Quotients -/

/-- The quotient former of one level of the step, with its isomorphism with the quotient of the model above. -/
structure QuotAt (ℓ : Nat) : Type (max v (w + 1)) where
  quot : ∀ {p : K.P} (A : (S.core.S p).U ℓ), KripkeRelation S.core A → (S.core.S p).U ℓ
  quot_along : ∀ {p q : K.P} (h : K.le q p) {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    {R : KripkeRelation S.core A} {R₁ : KripkeRelation S.core A₁}, CodeAlong S.core h A A₁ →
    RelationAlong S.core h R R₁ → CodeAlong S.core h (quot A R) (quot A₁ R₁)
  iso : ∀ {p : K.P} (A : (S.core.S p).U ℓ) (R : KripkeRelation S.core A),
    KIso S.B.C (quot A R).1 (S.B.quot.quot A.1 (S.deco.relFst R))
  iso_along : ∀ {p q : K.P} (h : K.le q p) {A : (S.core.S p).U ℓ} {A₁ : (S.core.S q).U ℓ}
    {R : KripkeRelation S.core A} {R₁ : KripkeRelation S.core A₁}, CodeAlong S.core h A A₁ →
    RelationAlong S.core h R R₁ → KIso.Along h (iso A R) (iso A₁ R₁)

/-- The quotient at a level formed directly: that of the model above, with the identity. -/
def directQuot {ℓ : Nat} (hd : ℓ = 0 ∨ n < ℓ) : QuotAt S ℓ where
  quot := fun {_} A R => StepBase.hiCode (S.B.quot.quot A.1 (S.deco.relFst R)) hd
  quot_along := fun {_ _} h {_ _ _ _} cA cR => S.B.quot.quot_along h cA (S.deco.relFst_along h cR)
  iso := fun {_} A R => KIso.refl (S.B.quot.quot A.1 (S.deco.relFst R))
  iso_along := fun {_ _} h {_ _ _ _} _ _ => KIso.Along.ofCodeEq h _ _

/-- The element of the step of the element of the model below of an element of the code of the code of the model
below is related to every element related to that element. -/
theorem elRes'_dn {p : K.P} {ℓ : Nat} (h₂ : ℓ + 1 ≤ n) (A : (S.core.S p).U (ℓ + 1)) {q : K.P} (h : K.le q p)
    (x : (S.B.C.S q).El (S.B.C.resU h (S.fib (S.codeT A h₂)))) (x₁ : (S.B.C.S q).El (S.B.C.resU h A.1))
    (r : Related (S.B.C.S q) x x₁) :
    Related (S.core.S q) (A := S.core.resU h A) (B := S.core.resU h A)
      (S.elRes' A h₂ h (S.dn (S.fib_res h (S.codeT A h₂)) x)) x₁ :=
  (S.elT_related_iff (A := S.core.resU h A) (B := S.core.resU h A) h₂ _ x₁).mpr
    (Related.trans (S.elT_elRes' A h₂ h (S.dn (S.fib_res h (S.codeT A h₂)) x))
      ((S.dn_rel (S.fib_res h (S.codeT A h₂)) (S.eq_fib (S.core.resU h A) h₂) x x₁).mpr r))

/-- The relation of the model above of the relation of the model below of a relation on a code of a level from `1`
to `n` agrees with the relation at related elements. -/
theorem relB_relT {p : K.P} {ℓ : Nat} (h₂ : ℓ + 1 ≤ n) (A : (S.core.S p).U (ℓ + 1))
    (R : KripkeRelation S.core A) :
    RelationAlong S.B.C (K.refl p) (S.relB (StepPi.relT S h₂ R)) (S.deco.relFst R) :=
  fun {s} h' x y x₁ y₁ rx ry => (S.prp_eq _ _).mpr (((S.T.C.S s).codeEq_equiv 0).trans (S.prp_prp' _)
    ((S.prp_eq _ _).mp (R.rel_related h' (elRes'_dn S h₂ A h' x x₁ rx) (elRes'_dn S h₂ A h' y y₁ ry))))

/-- The quotient of the model above of the code of the code of the model below of a code of a level from `1` to `n`
is the quotient of the code. -/
theorem quotEq {p : K.P} {ℓ : Nat} (h₂ : ℓ + 1 ≤ n) (A : (S.core.S p).U (ℓ + 1)) (R : KripkeRelation S.core A) :
    (S.B.C.S p).CodeEq (S.B.quot.quot (S.fib (S.codeT A h₂)) (S.relB (StepPi.relT S h₂ R)))
      (S.B.quot.quot A.1 (S.deco.relFst R)) :=
  S.B.quot.quot_codeEq (((S.B.C.S p).codeEq_equiv (ℓ + 1)).symm (S.eq_fib A h₂)) (relB_relT S h₂ A R)

/-- The quotient at a level from `1` to `n`: the code of the step of the quotient of the model below, with the
isomorphism of the comparison. -/
def lowQuot (c : S.Cmp) {ℓ : Nat} (h₂ : ℓ + 1 ≤ n) : QuotAt S (ℓ + 1) where
  quot := fun {_} A R => S.ofCodeT (S.T.quot.quot (S.codeT A h₂) (StepPi.relT S h₂ R)) h₂
  quot_along := fun {_ q} h {A A₁ R _} cA cR => ((S.core.S q).codeEq_equiv (ℓ + 1)).trans
    (S.ofCodeT_res h (S.T.quot.quot (S.codeT A h₂) (StepPi.relT S h₂ R)) h₂)
    (S.ofCodeT_congr h₂ (S.T.quot.quot_along h ((StepPi.codeAlong_iff S h A A₁ h₂).mp cA)
      (StepPi.relT_along S h h₂ cR)))
  iso := fun {_} A R => (c.quot (S.codeT A h₂) (StepPi.relT S h₂ R)).trans (KIso.ofCodeEq (quotEq S h₂ A R))
  iso_along := fun {_ _} h {A A₁ R R₁} cA cR => KIso.Along.trans
    (c.quot_along h ((StepPi.codeAlong_iff S h A A₁ h₂).mp cA) (StepPi.relT_along S h h₂ cR))
    (KIso.Along.ofCodeEq h (quotEq S h₂ A R) (quotEq S h₂ A₁ R₁))

/-- The quotient of a level, by the kind of the level. -/
def quotAt (c : S.Cmp) : {ℓ : Nat} → Tower.Lvl n ℓ → QuotAt S ℓ
  | _, .direct hd => directQuot S hd
  | 0, .low h₁ _ => absurd h₁ (Nat.not_succ_le_zero 0)
  | _ + 1, .low _ h₂ => lowQuot S c h₂

end StepInd

/-- **The sums of the step**, isomorphic to the sums of the model above. -/
def stepSumCmp (c : S.Cmp) : SumCmp S.B.sum S.deco where
  sum := fun {_ ℓ} hℓ A B => (StepInd.sumAt S c (Tower.lvl n ℓ)).sum hℓ A B
  sum_along := fun {_ _} h {ℓ} hℓ {_ _ _ _} cA cB => (StepInd.sumAt S c (Tower.lvl n ℓ)).sum_along h hℓ cA cB
  iso := fun {_ ℓ} hℓ A B => (StepInd.sumAt S c (Tower.lvl n ℓ)).iso hℓ A B
  iso_along := fun {_ _} h {ℓ} hℓ {_ _ _ _} cA cB => (StepInd.sumAt S c (Tower.lvl n ℓ)).iso_along h hℓ cA cB

/-- **The quotients of the step**, isomorphic to the quotients of the model above. -/
def stepQuotCmp (c : S.Cmp) : QuotCmp S.B.quot S.deco where
  quot := fun {_ ℓ} A R => (StepInd.quotAt S c (Tower.lvl n ℓ)).quot A R
  quot_along := fun {_ _} h {ℓ _ _ _ _} cA cR => (StepInd.quotAt S c (Tower.lvl n ℓ)).quot_along h cA cR
  iso := fun {_ ℓ} A R => (StepInd.quotAt S c (Tower.lvl n ℓ)).iso A R
  iso_along := fun {_ _} h {ℓ _ _ _ _} cA cR => (StepInd.quotAt S c (Tower.lvl n ℓ)).iso_along h cA cR

end SheafModel
