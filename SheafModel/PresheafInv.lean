/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFull
import SheafModel.FullFormers

/-!
# Inversions of the inductive formers of the presheaf model

The presheaf model over a preorder has the inversions of `SheafModel.FullFormers` for its natural numbers, sums and
quotients, and its propositions are the sieves:

* `presheafNatInvK`: the number of an element of the natural numbers is its value (`val`);
* `presheafSumInvK`: the injection that an element of a sum is, by cases on the underlying element (`sumCasesS`);
* `presheafQuotInvK`: the representative of an element of a quotient is the element itself, on the same carrier
  (`repS`); two elements with related classes are related by the closure of the relation (`eff_closure`), by
  induction on the chain of generating steps of the quotient code;
* `presheafPropSieveK`: the codes of level `0` are the sieves.

These are stated over `presheafCore K` for a preorder `K` in `Type (u + 1)`; `presheafNatInv`, `presheafSumInv`,
`presheafQuotInv` and `presheafPropSieve` are the instances at `presheafFull K₀`.

No definition or theorem of this file depends on an axiom.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code
open Sheaf.Setoid (CodedSetoid CodedSetoid.carrier CodedSetoid.code)

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-! ## Sums -/

/-- **The injection that an element of a sum is**: by cases on the underlying element. -/
def sumCasesS {p : K.P} {A B : CodePresheaf K p} : El₁ (sumCode A B) → El₁ A ⊕ El₁ B
  | ⟨⟨Sum.inl a, ha⟩⟩ => Sum.inl ⟨⟨a, ha⟩⟩
  | ⟨⟨Sum.inr b, hb⟩⟩ => Sum.inr ⟨⟨b, hb⟩⟩

/-- Related elements of sums of equal codes have related cases. -/
theorem sumCasesS_rel (n : Nat) {p : K.P} {A B A₁ B₁ : CodePresheaf K p} (eA : CodePresheaf.Rel (K.refl p) A A₁)
    (eB : CodePresheaf.Rel (K.refl p) B B₁) (x : El₁ (sumCode A B)) (x₁ : El₁ (sumCode A₁ B₁))
    (r : CodeRel ((sumCode A B).c p (K.refl p)) ((sumCode A₁ B₁).c p (K.refl p)) x.down.1 x₁.down.1) :
    SumRelated (stage K p) (ℓ := n + 1) (A := A) (B := B) (A₁ := A₁) (B₁ := B₁) (sumCasesS x) (sumCasesS x₁) := by
  obtain ⟨⟨a | b, ha⟩⟩ := x <;> obtain ⟨⟨a₁ | b₁, ha₁⟩⟩ := x₁
  · exact related_of_rel n (F := A) (G := A₁) ⟨⟨a, ha⟩⟩ ⟨⟨a₁, ha₁⟩⟩ eA r
  · exact False.elim r
  · exact False.elim r
  · exact related_of_rel n (F := B) (G := B₁) ⟨⟨b, ha⟩⟩ ⟨⟨b₁, ha₁⟩⟩ eB r

/-- An element of a sum is the injection of its case. -/
theorem sumCasesS_spec (n : Nat) {p : K.P} (A B : ((presheafCore K).S p).U (n + 1))
    (x : El₁ (sumCode A B)) :
    SumIs (presheafCore K) (presheafSum K).toFormer (Nat.succ_le_succ (Nat.zero_le n)) A B x (sumCasesS x) := by
  obtain ⟨⟨a | b, ha⟩⟩ := x
  · exact related_of_rel n (F := sumCode A B) (G := CodePresheaf.res (K.refl p) (sumCode A B))
      ⟨⟨Sum.inl a, ha⟩⟩ _ (CodePresheaf.Rel_refl _)
      (cast₁_rel (F := A) (G := CodePresheaf.res (K.refl p) A) (CodePresheaf.Rel_refl _) ⟨⟨a, ha⟩⟩)
  · exact related_of_rel n (F := sumCode A B) (G := CodePresheaf.res (K.refl p) (sumCode A B))
      ⟨⟨Sum.inr b, ha⟩⟩ _ (CodePresheaf.Rel_refl _)
      (cast₁_rel (F := B) (G := CodePresheaf.res (K.refl p) B) (CodePresheaf.Rel_refl _) ⟨⟨b, ha⟩⟩)

/-- The case of a left injection is that injection. -/
theorem sumCasesS_inl (n : Nat) {p : K.P} (A B : CodePresheaf K p) (a : El₁ A)
    (e : CodePresheaf.Rel (K.refl p) (CodePresheaf.res (K.refl p) (sumCode A B)) (sumCode A B)) :
    SumRelated (stage K p) (ℓ := n + 1) (A := A) (B := B) (A₁ := A) (B₁ := B)
      (sumCasesS (cast₁ e (inl₁ (F := CodePresheaf.res (K.refl p) A) (G := CodePresheaf.res (K.refl p) B)
        (atR (presheafCore K) (ℓ := n + 1) (A := A) a))))
      (Sum.inl a) :=
  sumCasesS_rel n (CodePresheaf.Rel_refl A) (CodePresheaf.Rel_refl B) _ (inl₁ (F := A) (G := B) a)
    ((rel_of_cast₁ e (x := inl₁ (F := CodePresheaf.res (K.refl p) A) (G := CodePresheaf.res (K.refl p) B)
        (atR (presheafCore K) (ℓ := n + 1) (A := A) a)) (y := inl₁ (F := A) (G := B) a)).mpr
      (rel_symm (A.c p (K.refl p)).2.2
        (cast₁_rel (F := A) (G := CodePresheaf.res (K.refl p) A) (CodePresheaf.Rel_refl _) a)))

/-- The case of a right injection is that injection. -/
theorem sumCasesS_inr (n : Nat) {p : K.P} (A B : CodePresheaf K p) (b : El₁ B)
    (e : CodePresheaf.Rel (K.refl p) (CodePresheaf.res (K.refl p) (sumCode A B)) (sumCode A B)) :
    SumRelated (stage K p) (ℓ := n + 1) (A := A) (B := B) (A₁ := A) (B₁ := B)
      (sumCasesS (cast₁ e (inr₁ (F := CodePresheaf.res (K.refl p) A) (G := CodePresheaf.res (K.refl p) B)
        (atR (presheafCore K) (ℓ := n + 1) (A := B) b))))
      (Sum.inr b) :=
  sumCasesS_rel n (CodePresheaf.Rel_refl A) (CodePresheaf.Rel_refl B) _ (inr₁ (F := A) (G := B) b)
    ((rel_of_cast₁ e (x := inr₁ (F := CodePresheaf.res (K.refl p) A) (G := CodePresheaf.res (K.refl p) B)
        (atR (presheafCore K) (ℓ := n + 1) (A := B) b)) (y := inr₁ (F := A) (G := B) b)).mpr
      (rel_symm (B.c p (K.refl p)).2.2
        (cast₁_rel (F := B) (G := CodePresheaf.res (K.refl p) B) (CodePresheaf.Rel_refl _) b)))

/-- The case of an element of a sum of codes of a positive level. -/
def sumCasesPU {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : PU K p ℓ) :
    El₁ (up (sumPU hℓ A B)) → El₁ (up A) ⊕ El₁ (up B) := by
  cases ℓ with
  | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
  | succ n => exact sumCasesS

/-! ## Quotients -/

section Quot

variable {n : Nat} {p : K.P} {A : CodePresheaf K p} (R : PRel n A)

/-- **The representative of an element of a quotient**: the element itself. -/
def repS (x : El₁ (quotPresheaf R)) : El₁ A := ⟨⟨x.down.1, quot_rel_left x.down.2⟩⟩

/-- A chain of generating steps of the quotient code at the stage is a chain of the closure of the relation. -/
theorem eff_closure {x z : (A.c p (K.refl p)).carrier}
    (c : Closure (qstep (CodeRel (A.c p (K.refl p)) (A.c p (K.refl p))) (Rq R (K.refl p))) x z) :
    ∀ (gx : CodeRel (A.c p (K.refl p)) (A.c p (K.refl p)) x x)
      (gz : CodeRel (A.c p (K.refl p)) (A.c p (K.refl p)) z z),
      QClosure (presheafCore K) (ℓ := n + 1) (A := A) R ⟨⟨x, gx⟩⟩ ⟨⟨z, gz⟩⟩ := by
  induction c with
  | base st =>
    intro gx gz
    obtain ⟨_, _, st⟩ := st
    cases st with
    | inl r => exact QClosure.eqv r
    | inr r =>
      obtain ⟨hx, hy, m⟩ := r
      refine QClosure.rel ?_
      have e := R.congr (presheafCore K) (K.refl p) (x := mkEl A (K.refl p) _ hx) (y := mkEl A (K.refl p) _ hy)
        (x' := atR (presheafCore K) (ℓ := n + 1) (A := A) ⟨⟨_, gx⟩⟩)
        (y' := atR (presheafCore K) (ℓ := n + 1) (A := A) ⟨⟨_, gz⟩⟩)
        (Related.cast (S := stage K p) (ℓ := n + 1) (A := A) _ ⟨⟨_, gx⟩⟩)
        (Related.cast (S := stage K p) (ℓ := n + 1) (A := A) _ ⟨⟨_, gz⟩⟩)
      exact sievePrf _ (((sieveCode_rel (K.refl p) _ _).mp e p (K.refl p)).mp m)
  | refl x =>
    intro gx _
    exact QClosure.eqv gx
  | symm _ ih =>
    intro gx gz
    exact QClosure.symm (ih gz gx)
  | trans c₁ _ ih₁ ih₂ =>
    intro gx gz
    have gy := closure_good_right c₁ gx
    exact QClosure.trans (ih₁ gx gy) (ih₂ gy gz)

/-- An element of a quotient is the class of its representative. -/
theorem repS_spec (x : El₁ (quotPresheaf R)) :
    Related (stage K p) (ℓ := n + 1) (A := quotPresheaf R) (B := CodePresheaf.res (K.refl p) (quotPresheaf R)) x
      ((clsS R).f (K.refl p) (atR (presheafCore K) (ℓ := n + 1) (A := A) (repS R x))) :=
  related_of_rel n (F := quotPresheaf R) (G := CodePresheaf.res (K.refl p) (quotPresheaf R)) x _
    (CodePresheaf.Rel_refl _)
    (quot_rel_of (A.c p (K.refl p)).2.2
      (cast₁_rel (F := A) (G := CodePresheaf.res (K.refl p) A) (CodePresheaf.Rel_refl _) (repS R x)))

/-- Two elements with related classes are related by the closure of the relation. -/
theorem repS_eff (a b : El₁ A)
    (r : Related (stage K p) (ℓ := n + 1) (A := CodePresheaf.res (K.refl p) (quotPresheaf R))
      (B := CodePresheaf.res (K.refl p) (quotPresheaf R))
      ((clsS R).f (K.refl p) (atR (presheafCore K) (ℓ := n + 1) (A := A) a))
      ((clsS R).f (K.refl p) (atR (presheafCore K) (ℓ := n + 1) (A := A) b))) :
    QClosure (presheafCore K) (ℓ := n + 1) (A := A) R a b := by
  have e := (A.c p (K.refl p)).2.2
  have ra : CodeRel (A.c p (K.refl p)) (A.c p (K.refl p)) a.down.1
      (atR (presheafCore K) (ℓ := n + 1) (A := A) a).down.1 :=
    cast₁_rel (F := A) (G := CodePresheaf.res (K.refl p) A) (CodePresheaf.Rel_refl _) a
  have rb : CodeRel (A.c p (K.refl p)) (A.c p (K.refl p)) b.down.1
      (atR (presheafCore K) (ℓ := n + 1) (A := A) b).down.1 :=
    cast₁_rel (F := A) (G := CodePresheaf.res (K.refl p) A) (CodePresheaf.Rel_refl _) b
  obtain ⟨_, ga, z, c, rz⟩ := (related_iff (ℓ := n + 1) (A := CodePresheaf.res (K.refl p) (quotPresheaf R))
    (B := CodePresheaf.res (K.refl p) (quotPresheaf R)) _ _).mp r
  have gz := closure_good_right c ga
  have h₁ : QClosure (presheafCore K) (ℓ := n + 1) (A := A) R a ⟨⟨_, ga⟩⟩ := QClosure.eqv ra
  have h₂ : QClosure (presheafCore K) (ℓ := n + 1) (A := A) R ⟨⟨_, ga⟩⟩ ⟨⟨z, gz⟩⟩ := eff_closure R c ga gz
  have h₃ : QClosure (presheafCore K) (ℓ := n + 1) (A := A) R ⟨⟨z, gz⟩⟩ b :=
    QClosure.eqv (rel_trans e e rz (rel_symm e rb))
  exact QClosure.trans h₁ (QClosure.trans h₂ h₃)

end Quot

/-- The representative of an element of a quotient, at every level. -/
def repPU {p : K.P} : {ℓ : Nat} → (A : PU K p ℓ) → (R : KripkeRelation (presheafCore K) (p := p) (ℓ := ℓ) A) →
    El₁ (up (quotPU A R)) → El₁ (up A)
  | 0, _, _ => fun x => x
  | _ + 1, _, R => repS R

end PresheafModel

open PresheafModel

/-! ## The inversions over a preorder in `Type (u + 1)` -/

/-- **The number of an element of the natural numbers of the presheaf model**: its value. -/
noncomputable def presheafNatInvK (Goal : Prop) (K : BasePreorder.{u + 1}) :
    NatInv (presheafCore K) (presheafNat Goal K).toFormer where
  toNat := fun {p} x => val (s := p) x
  spec := fun {p} x => (natRel_iff x.down.1 (ofNat p (val (s := p) x)).down.1).mpr rfl
  along := fun {_ q} _ _ x₁ r => (natRelated_iff (s := q) _ x₁).mp r

/-- **The injection that an element of a sum of the presheaf model is.** -/
noncomputable def presheafSumInvK (K : BasePreorder.{u + 1}) :
    SumInv (presheafCore K) (presheafSum K).toFormer where
  cases := fun {_ _} hℓ A B x => sumCasesPU hℓ A B x
  spec := fun {p ℓ} hℓ A B x => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n => exact sumCasesS_spec n A B x
  cases_inl := fun {p ℓ} hℓ A B a => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact sumCasesS_inl n A B a ((presheafCore K).resU_refl (ℓ := n + 1) (sumCode A B))
  cases_inr := fun {p ℓ} hℓ A B b => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact sumCasesS_inr n A B b ((presheafCore K).resU_refl (ℓ := n + 1) (sumCode A B))
  rel := fun {p ℓ} hℓ {A B A₁ B₁} eA eB x x₁ r => by
    cases ℓ with
    | zero => exact absurd hℓ (Nat.not_succ_le_zero 0)
    | succ n =>
      exact sumCasesS_rel n eA eB x x₁
        ((related_iff (ℓ := n + 1) (A := sumCode A B) (B := sumCode A₁ B₁) x x₁).mp r).2

/-- **A representative of an element of a quotient of the presheaf model.** -/
noncomputable def presheafQuotInvK (K : BasePreorder.{u + 1}) :
    QuotInv (presheafCore K) (presheafQuot K).toFormer where
  rep := fun {_ _} A R x => repPU A R x
  spec := fun {p ℓ} A R x => by
    cases ℓ with
    | zero => exact Related.cast (S := stage K p) (ℓ := 0) (A := A) (CodePresheaf.Rel_refl (sieveCode A)) x
    | succ n => exact repS_spec R x
  eff := fun {p ℓ} A R a b r => by
    cases ℓ with
    | zero => exact QClosure.eqv ((presheafCore K).prop_irrel a b)
    | succ n => exact repS_eff R a b r

/-- **The propositions of the presheaf model are the sieves.** -/
noncomputable def presheafPropSieveK (K : BasePreorder.{u + 1}) : PropSieve (presheafCore K) where
  out := fun {_} A ne => sieveEl (S := A) (ne.elim fun x => sieveEl_proof x)
  ofSieve := fun {_} S => S
  prf := fun {_} _ hS => sieveEl hS
  holds := fun {_} _ x => sieveEl_proof x
  res := fun {_ _} h S => CodePresheaf.Rel_refl (sieveCode (Sieve.res h S))

/-! ## The inversions of the presheaf model over a lifted preorder -/

/-- **The number of an element of the natural numbers** of `presheafFull`. -/
noncomputable def presheafNatInv (K₀ : BasePreorder.{u}) :
    NatInv (presheafFull K₀).C (presheafFull K₀).nat.toFormer :=
  presheafNatInvK False (BasePreorder.lift K₀)

/-- **The injection that an element of a sum is** in `presheafFull`. -/
noncomputable def presheafSumInv (K₀ : BasePreorder.{u}) :
    SumInv (presheafFull K₀).C (presheafFull K₀).sum.toFormer :=
  presheafSumInvK (BasePreorder.lift K₀)

/-- **A representative of an element of a quotient** of `presheafFull`. -/
noncomputable def presheafQuotInv (K₀ : BasePreorder.{u}) :
    QuotInv (presheafFull K₀).C (presheafFull K₀).quot.toFormer :=
  presheafQuotInvK (BasePreorder.lift K₀)

/-- **The propositions of `presheafFull` are the sieves.** -/
noncomputable def presheafPropSieve (K₀ : BasePreorder.{u}) : PropSieve (presheafFull K₀).C :=
  presheafPropSieveK (BasePreorder.lift K₀)

end SheafModel
