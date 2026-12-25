/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullFormers
import SheafModel.FullPull

/-!
# The case analysis of a sum from its inversion

`fullSumOf F I` is the `FullSum` of a former of sums `F` with an inversion `I`: the value of the case analysis at an
element of a sum is the branch at the argument of the injection that the element is (`I.cases`), transported along
the motive. The clauses follow from two facts: an element related to a left injection has the value of the left
branch (`sumF_inl`, and `sumF_inr` on the right), and every element is related to an injection (`sum_exh`).
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## The relation of two elements of sums -/

theorem SumRelated.symm {S : SetoidCore.{w}} {ℓ : Nat} {A B A₁ B₁ : S.U ℓ} {c : S.El A ⊕ S.El B}
    {c₁ : S.El A₁ ⊕ S.El B₁} (r : SumRelated S c c₁) : SumRelated S c₁ c := by
  cases c with
  | inl a =>
    cases c₁ with
    | inl a₁ => exact Related.symm r
    | inr b₁ => exact r
  | inr b =>
    cases c₁ with
    | inl a₁ => exact r
    | inr b₁ => exact Related.symm r

theorem SumRelated.trans {S : SetoidCore.{w}} {ℓ : Nat} {A B A₁ B₁ A₂ B₂ : S.U ℓ} {c : S.El A ⊕ S.El B}
    {c₁ : S.El A₁ ⊕ S.El B₁} {c₂ : S.El A₂ ⊕ S.El B₂} (r : SumRelated S c c₁) (r' : SumRelated S c₁ c₂) :
    SumRelated S c c₂ := by
  cases c with
  | inl a =>
    cases c₁ with
    | inl a₁ =>
      cases c₂ with
      | inl a₂ => exact Related.trans r r'
      | inr b₂ => exact r'
    | inr b₁ => exact False.elim r
  | inr b =>
    cases c₁ with
    | inl a₁ => exact False.elim r
    | inr b₁ =>
      cases c₂ with
      | inl a₂ => exact r'
      | inr b₂ => exact Related.trans r r'

/-- An element that is an injection has that injection as its case. -/
theorem SumInv.cases_of_is {F : SumFormer C} (I : SumInv C F) {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (A B : (C.S p).U ℓ) (x : (C.S p).El (F.sum hℓ A B)) (c : (C.S p).El A ⊕ (C.S p).El B)
    (s : SumIs C F hℓ A B x c) : SumRelated (C.S p) (I.cases hℓ A B x) c := by
  cases c with
  | inl a =>
    exact SumRelated.trans
      (I.rel hℓ ((C.S p).codeEq_refl A) ((C.S p).codeEq_refl B) x _ (Related.trans s (Related.cast _ _)))
      (I.cases_inl hℓ A B a)
  | inr b =>
    exact SumRelated.trans
      (I.rel hℓ ((C.S p).codeEq_refl A) ((C.S p).codeEq_refl B) x _ (Related.trans s (Related.cast _ _)))
      (I.cases_inr hℓ A B b)

/-! ## The case analysis -/

section Rec

variable (F : SumFormer C) (I : SumInv C F) {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ}

/-- An element of the restriction of a sum as an element of the sum of the restrictions. -/
def sumAt {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B))) :
    (C.S q).El (F.sum hℓ (C.resU h A) (C.resU h B)) :=
  (C.S q).cast (F.sum_along h hℓ ((C.S q).codeEq_refl _) ((C.S q).codeEq_refl _)) x

/-- The left injection at a later stage is the left injection of the sum of the restrictions. -/
theorem inl_at {q : K.P} (h : K.le q p) (a : (C.S q).El (C.resU h A)) :
    Related (C.S q) ((F.inl hℓ A B).f h a) ((F.inl hℓ (C.resU h A) (C.resU h B)).f (K.refl q) (atR C a)) :=
  F.inl_along h hℓ ((C.S q).codeEq_refl _) ((C.S q).codeEq_refl _) (K.refl q) a (atR C a) (Related.cast _ _)

/-- The right injection at a later stage is the right injection of the sum of the restrictions. -/
theorem inr_at {q : K.P} (h : K.le q p) (b : (C.S q).El (C.resU h B)) :
    Related (C.S q) ((F.inr hℓ A B).f h b) ((F.inr hℓ (C.resU h A) (C.resU h B)).f (K.refl q) (atR C b)) :=
  F.inr_along h hℓ ((C.S q).codeEq_refl _) ((C.S q).codeEq_refl _) (K.refl q) b (atR C b) (Related.cast _ _)

variable (M : KripkeFamily C (F.sum hℓ A B) ℓ')
  (l : KripkeSection C A (fun h a => M.fam h ((F.inl hℓ A B).f h a)))
  (r : KripkeSection C B (fun h b => M.fam h ((F.inr hℓ A B).f h b)))

/-- The value of the case analysis at an element that is a given injection. -/
def sumVal {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B))) :
    (c : (C.S q).El (C.resU h A) ⊕ (C.S q).El (C.resU h B)) →
    SumIs C F hℓ (C.resU h A) (C.resU h B) (sumAt F hℓ h x) c → (C.S q).El (M.fam h x)
  | .inl a, s => (C.S q).cast (M.resp h (Related.eqv (Related.trans (inl_at F hℓ h a)
      (Related.trans (Related.symm s) (Related.symm (Related.cast _ _)))))) (l.f h a)
  | .inr b, s => (C.S q).cast (M.resp h (Related.eqv (Related.trans (inr_at F hℓ h b)
      (Related.trans (Related.symm s) (Related.symm (Related.cast _ _)))))) (r.f h b)

/-- The value of the case analysis. -/
def sumCaseF {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B))) : (C.S q).El (M.fam h x) :=
  sumVal F hℓ M l r h x (I.cases hℓ _ _ (sumAt F hℓ h x)) (I.spec hℓ _ _ (sumAt F hℓ h x))

include I in
/-- Every element of a sum is related to an injection. -/
theorem sum_exh {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B))) :
    (∃ a : (C.S q).El (C.resU h A), Related (C.S q) x ((F.inl hℓ A B).f h a)) ∨
    (∃ b : (C.S q).El (C.resU h B), Related (C.S q) x ((F.inr hℓ A B).f h b)) := by
  have s := I.spec hℓ _ _ (sumAt F hℓ h x)
  revert s
  cases I.cases hℓ _ _ (sumAt F hℓ h x) with
  | inl a =>
    intro s
    exact Or.inl ⟨a, Related.trans (Related.cast _ _) (Related.trans s (Related.symm (inl_at F hℓ h a)))⟩
  | inr b =>
    intro s
    exact Or.inr ⟨b, Related.trans (Related.cast _ _) (Related.trans s (Related.symm (inr_at F hℓ h b)))⟩

include I in
theorem sumVal_inl {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B)))
    (c : (C.S q).El (C.resU h A) ⊕ (C.S q).El (C.resU h B))
    (s : SumIs C F hℓ (C.resU h A) (C.resU h B) (sumAt F hℓ h x) c) (a : (C.S q).El (C.resU h A))
    (rx : Related (C.S q) x ((F.inl hℓ A B).f h a)) :
    Related (C.S q) (sumVal F hℓ M l r h x c s) (l.f h a) := by
  have s' : SumIs C F hℓ (C.resU h A) (C.resU h B) (sumAt F hℓ h x) (.inl a) :=
    Related.trans (Related.symm (Related.cast _ _)) (Related.trans rx (inl_at F hℓ h a))
  have e : SumRelated (C.S q) c (.inl a : (C.S q).El (C.resU h A) ⊕ (C.S q).El (C.resU h B)) :=
    SumRelated.trans (SumRelated.symm (I.cases_of_is hℓ _ _ _ c s)) (I.cases_of_is hℓ _ _ _ _ s')
  cases c with
  | inl a' => exact Related.trans (Related.symm (Related.cast _ _)) (l.related h a' a e)
  | inr b' => exact False.elim e

include I in
theorem sumVal_inr {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B)))
    (c : (C.S q).El (C.resU h A) ⊕ (C.S q).El (C.resU h B))
    (s : SumIs C F hℓ (C.resU h A) (C.resU h B) (sumAt F hℓ h x) c) (b : (C.S q).El (C.resU h B))
    (rx : Related (C.S q) x ((F.inr hℓ A B).f h b)) :
    Related (C.S q) (sumVal F hℓ M l r h x c s) (r.f h b) := by
  have s' : SumIs C F hℓ (C.resU h A) (C.resU h B) (sumAt F hℓ h x) (.inr b) :=
    Related.trans (Related.symm (Related.cast _ _)) (Related.trans rx (inr_at F hℓ h b))
  have e : SumRelated (C.S q) c (.inr b : (C.S q).El (C.resU h A) ⊕ (C.S q).El (C.resU h B)) :=
    SumRelated.trans (SumRelated.symm (I.cases_of_is hℓ _ _ _ c s)) (I.cases_of_is hℓ _ _ _ _ s')
  cases c with
  | inl a' => exact False.elim e
  | inr b' => exact Related.trans (Related.symm (Related.cast _ _)) (r.related h b' b e)

/-- An element related to a left injection has the value of the left branch. -/
theorem sumF_inl {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B)))
    (a : (C.S q).El (C.resU h A)) (rx : Related (C.S q) x ((F.inl hℓ A B).f h a)) :
    Related (C.S q) (sumCaseF F I hℓ M l r h x) (l.f h a) :=
  sumVal_inl F I hℓ M l r h x _ _ a rx

/-- An element related to a right injection has the value of the right branch. -/
theorem sumF_inr {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (F.sum hℓ A B)))
    (b : (C.S q).El (C.resU h B)) (rx : Related (C.S q) x ((F.inr hℓ A B).f h b)) :
    Related (C.S q) (sumCaseF F I hℓ M l r h x) (r.f h b) :=
  sumVal_inr F I hℓ M l r h x _ _ b rx

/-- The case analysis respects the relation. -/
theorem sumF_related {q : K.P} (h : K.le q p) (y y' : (C.S q).El (C.resU h (F.sum hℓ A B)))
    (ry : Related (C.S q) y y') : Related (C.S q) (sumCaseF F I hℓ M l r h y) (sumCaseF F I hℓ M l r h y') :=
  (sum_exh F I hℓ h y).elim
    (fun ⟨a, ra⟩ => Related.trans (sumF_inl F I hℓ M l r h y a ra)
      (Related.symm (sumF_inl F I hℓ M l r h y' a (Related.trans (Related.symm ry) ra))))
    (fun ⟨b, rb⟩ => Related.trans (sumF_inr F I hℓ M l r h y b rb)
      (Related.symm (sumF_inr F I hℓ M l r h y' b (Related.trans (Related.symm ry) rb))))

/-- The case analysis is natural along restriction. -/
theorem sumF_nat {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : (C.S q).El (C.resU h (F.sum hℓ A B))) :
    Related (C.S s) (C.resEl h' (sumCaseF F I hℓ M l r h y))
      (sumCaseF F I hℓ M l r (K.trans h' h) (resR C h h' y)) :=
  (sum_exh F I hℓ h y).elim
    (fun ⟨a, ra⟩ => Related.trans (C.resEl_related h' (sumF_inl F I hℓ M l r h y a ra))
      (Related.trans (l.coh h h' a (resR C h h' a) (Related.cast _ _))
        (Related.symm (sumF_inl F I hℓ M l r (K.trans h' h) (resR C h h' y) (resR C h h' a)
          (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (C.resEl_related h' ra)
            ⟨_, (F.inl hℓ A B).nat h h' a⟩))))))
    (fun ⟨b, rb⟩ => Related.trans (C.resEl_related h' (sumF_inr F I hℓ M l r h y b rb))
      (Related.trans (r.coh h h' b (resR C h h' b) (Related.cast _ _))
        (Related.symm (sumF_inr F I hℓ M l r (K.trans h' h) (resR C h h' y) (resR C h h' b)
          (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (C.resEl_related h' rb)
            ⟨_, (F.inr hℓ A B).nat h h' b⟩))))))

/-- **The case analysis of a sum from its inversion.** -/
def sumRecOf : KripkeFunction C (F.sum hℓ A B) M where
  f := fun {_} h x => sumCaseF F I hℓ M l r h x
  resp := fun {_} h {y y'} e => Related.hEqv (sumF_related F I hℓ M l r h y y' (Related.of_eqv e)) _
  nat := fun {_ _} h h' y => Related.hEqv (sumF_nat F I hℓ M l r h h' y) _

end Rec

/-- The case analysis is natural along an arrow of stages. -/
theorem sumRecOf_along (F : SumFormer C) (I : SumInv C F) {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ)
    {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ}
    {M : KripkeFamily C (F.sum hℓ A B) ℓ'} {M₁ : KripkeFamily C (F.sum hℓ A₁ B₁) ℓ'}
    {l : KripkeSection C A (fun h a => M.fam h ((F.inl hℓ A B).f h a))}
    {r : KripkeSection C B (fun h b => M.fam h ((F.inr hℓ A B).f h b))}
    {l₁ : KripkeSection C A₁ (fun h a => M₁.fam h ((F.inl hℓ A₁ B₁).f h a))}
    {r₁ : KripkeSection C B₁ (fun h b => M₁.fam h ((F.inr hℓ A₁ B₁).f h b))}
    (cA : CodeAlong C h A A₁) (cB : CodeAlong C h B B₁) (hl : SectionAlong C h l l₁)
    (hr : SectionAlong C h r r₁) :
    FunctionAlong C h (sumRecOf F I hℓ M l r) (sumRecOf F I hℓ M₁ l₁ r₁) := by
  intro s h' y y₁ ry
  refine (sum_exh F I hℓ (K.trans h' h) y).elim (fun ⟨a, ra⟩ => ?_) (fun ⟨b, rb⟩ => ?_)
  · have ea : Related (C.S s) a ((C.S s).cast (((C.S s).codeEq_equiv _).symm (pullEq C h cA h')) a) :=
      Related.cast _ _
    exact Related.trans (sumF_inl F I hℓ M l r (K.trans h' h) y a ra)
      (Related.trans (hl h' a _ ea)
        (Related.symm (sumF_inl F I hℓ M₁ l₁ r₁ h' y₁ _
          (Related.trans (Related.symm ry) (Related.trans ra (F.inl_along h hℓ cA cB h' a _ ea))))))
  · have eb : Related (C.S s) b ((C.S s).cast (((C.S s).codeEq_equiv _).symm (pullEq C h cB h')) b) :=
      Related.cast _ _
    exact Related.trans (sumF_inr F I hℓ M l r (K.trans h' h) y b rb)
      (Related.trans (hr h' b _ eb)
        (Related.symm (sumF_inr F I hℓ M₁ l₁ r₁ h' y₁ _
          (Related.trans (Related.symm ry) (Related.trans rb (F.inr_along h hℓ cA cB h' b _ eb))))))

/-- **The sums of a former with an inversion**: the case analysis is by cases on the injection that an element
is. -/
noncomputable def fullSumOf {C : KripkeCore.{v, w} K} (F : SumFormer C) (I : SumInv C F) : FullSum C where
  sum := F.sum
  inl := F.inl
  inr := F.inr
  sum_along := F.sum_along
  inl_along := F.inl_along
  inr_along := F.inr_along
  sumRec := fun {_ _ _} hℓ {_ _} M l r => sumRecOf F I hℓ M l r
  sumRec_inl := fun {_ _ _} hℓ {_ _} M l r {_} h a =>
    Related.eqv (sumF_inl F I hℓ M l r h _ a (Related.refl _))
  sumRec_inr := fun {_ _ _} hℓ {_ _} M l r {_} h b =>
    Related.eqv (sumF_inr F I hℓ M l r h _ b (Related.refl _))
  sumRec_along := fun {_ _} h {_ _} hℓ {_ _ _ _ _ _ _ _ _ _} cA cB _ hl hr =>
    sumRecOf_along F I h hℓ cA cB hl hr

/-- The formers of `fullSumOf F I` are those of `F`. -/
theorem fullSumOf_toFormer {C : KripkeCore.{v, w} K} (F : SumFormer C) (I : SumInv C F) :
    (fullSumOf F I).toFormer = F :=
  rfl

end SheafModel
