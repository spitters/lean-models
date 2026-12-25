/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerSmall
import SheafModel.PresheafInv
import SheafModel.FullOfInvSum

/-!
# The inversion of the sums of the step from `n` universes to `n + 1`

* `SumInvAt`: the injection that an element of a sum is, for the sums of one level;
* `sumInvAt`: that of the sums of the step, by the kind of the level: that of the presheaf model at the levels formed
  directly, that of the model below at the levels `1` to `n`;
* `towerSumInv`: the inversion of the sums of the step.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf

namespace Tower

open PresheafModel

/-! ## The inversion of the sums of one level -/

/-- An element of a sum of one level is the injection of an element of a summand. -/
def SumIsAt {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) {ℓ : Nat} (S : SumAt C ℓ) {p : K.P} (hℓ : 1 ≤ ℓ)
    (A B : (C.S p).U ℓ) (x : (C.S p).El (S.sum hℓ A B)) : (C.S p).El A ⊕ (C.S p).El B → Prop
  | .inl a => Related (C.S p) x ((S.inl hℓ A B).f (K.refl p) (atR C a))
  | .inr b => Related (C.S p) x ((S.inr hℓ A B).f (K.refl p) (atR C b))

/-- The injection that an element of a sum is, for the sums of one level. -/
structure SumInvAt {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K) {ℓ : Nat} (S : SumAt C ℓ) : Type (max v w) where
  cases : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), (C.S p).El (S.sum hℓ A B) → (C.S p).El A ⊕ (C.S p).El B
  spec : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ) (x : (C.S p).El (S.sum hℓ A B)),
    SumIsAt C S hℓ A B x (cases hℓ A B x)
  cases_inl : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ) (a : (C.S p).El A),
    SumRelated (C.S p) (cases hℓ A B ((C.S p).cast (C.resU_refl _) ((S.inl hℓ A B).f (K.refl p) (atR C a))))
      (.inl a : (C.S p).El A ⊕ (C.S p).El B)
  cases_inr : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ) (b : (C.S p).El B),
    SumRelated (C.S p) (cases hℓ A B ((C.S p).cast (C.resU_refl _) ((S.inr hℓ A B).f (K.refl p) (atR C b))))
      (.inr b : (C.S p).El A ⊕ (C.S p).El B)
  rel : ∀ {p : K.P} (hℓ : 1 ≤ ℓ) {A B A₁ B₁ : (C.S p).U ℓ}, (C.S p).CodeEq A A₁ → (C.S p).CodeEq B B₁ →
    ∀ (x : (C.S p).El (S.sum hℓ A B)) (x₁ : (C.S p).El (S.sum hℓ A₁ B₁)), Related (C.S p) x x₁ →
    SumRelated (C.S p) (cases hℓ A B x) (cases hℓ A₁ B₁ x₁)

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

/-! ## The levels formed directly -/

/-- The relation of two elements of sums of the step is that of the presheaf model. -/
theorem sumRelated_of_fst {TC : KripkeCore.{u + 1, u + 1} K₁} {p : (BasePreorder.lift K₁).P} {ℓ : Nat}
    {A B A₁ B₁ : ((core TC n).S p).U ℓ} {c : ((core TC n).S p).El A ⊕ ((core TC n).S p).El B}
    {c₁ : ((core TC n).S p).El A₁ ⊕ ((core TC n).S p).El B₁}
    (r : SumRelated ((presheafCore (BasePreorder.lift K₁)).S p) (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1) c c₁) :
    SumRelated ((core TC n).S p) c c₁ := by
  cases c with
  | inl a =>
    cases c₁ with
    | inl a₁ => exact r
    | inr b₁ => exact r
  | inr b =>
    cases c₁ with
    | inl a₁ => exact r
    | inr b₁ => exact r

/-- An element of a sum of a level formed directly is the injection that it is in the presheaf model. -/
theorem sumIsAt_direct (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) {ℓ : Nat}
    (h : ℓ = 0 ∨ n < ℓ) {p : (BasePreorder.lift K₁).P} (hℓ : 1 ≤ ℓ) (A B : ((core T.C n).S p).U ℓ)
    (x : ((core T.C n).S p).El ((sumAt T P (.direct h)).sum hℓ A B))
    (c : ((core T.C n).S p).El A ⊕ ((core T.C n).S p).El B)
    (s : SumIs (presheafCore (BasePreorder.lift K₁)) (presheafSum (BasePreorder.lift K₁)).toFormer hℓ A.1 B.1 x c) :
    SumIsAt (core T.C n) (sumAt T P (.direct h)) hℓ A B x c := by
  cases c with
  | inl a => exact s
  | inr b => exact s

/-! ## The levels `1` to `n` -/

section Low

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-- The injection of the step of an injection of `T`. -/
noncomputable def lowMap {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A B : ((core T.C n).S p).U ℓ) (h₂ : ℓ ≤ n) :
    (T.C.S p.down).El (codeT P A h₂) ⊕ (T.C.S p.down).El (codeT P B h₂) →
      ((core T.C n).S p).El A ⊕ ((core T.C n).S p).El B
  | .inl a => .inl (elT' P A h₂ a)
  | .inr b => .inr (elT' P B h₂ b)

/-- Elements of `T` are related exactly when their elements of the step are. -/
theorem elT'_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A A₁ : ((core T.C n).S p).U ℓ} (h₂ : ℓ ≤ n)
    {a : (T.C.S p.down).El (codeT P A h₂)} {a₁ : (T.C.S p.down).El (codeT P A₁ h₂)}
    (r : Related (T.C.S p.down) a a₁) : Related ((core T.C n).S p) (elT' P A h₂ a) (elT' P A₁ h₂ a₁) :=
  (elT_related_iff P h₂ _ _).mpr
    (Related.trans (Related.of_eqv (elT_elT' P A h₂ a))
      (Related.trans r (Related.symm (Related.of_eqv (elT_elT' P A₁ h₂ a₁)))))

theorem lowMap_related {p : (BasePreorder.lift K₁).P} {ℓ : Nat} {A B A₁ B₁ : ((core T.C n).S p).U ℓ} (h₂ : ℓ ≤ n)
    {c : (T.C.S p.down).El (codeT P A h₂) ⊕ (T.C.S p.down).El (codeT P B h₂)}
    {c₁ : (T.C.S p.down).El (codeT P A₁ h₂) ⊕ (T.C.S p.down).El (codeT P B₁ h₂)}
    (r : SumRelated (T.C.S p.down) c c₁) :
    SumRelated ((core T.C n).S p) (lowMap P A B h₂ c) (lowMap P A₁ B₁ h₂ c₁) := by
  cases c with
  | inl a =>
    cases c₁ with
    | inl a₁ => exact elT'_related P h₂ r
    | inr b₁ => exact r
  | inr b =>
    cases c₁ with
    | inl a₁ => exact r
    | inr b₁ => exact elT'_related P h₂ r

/-- The element of `T` of an element of the step at the stage itself. -/
theorem elRes_atR {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (h₂ : ℓ ≤ n)
    (a : ((core T.C n).S p).El A) :
    Related (T.C.S p.down) (elRes P A h₂ ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a))
      (atR T.C (elT P A h₂ a)) :=
  Related.trans (elRes_related P A h₂ ((BasePreorder.lift K₁).refl p) (atR (core T.C n) a))
    (Related.trans
      ((elT_related_iff P h₂ (atR (core T.C n) a) a).mp (Related.symm (Related.cast _ a)))
      (Related.cast _ _))

/-- The element of `T` of the element of the step of an element of `T`, at the stage itself. -/
theorem elRes_atR' {p : (BasePreorder.lift K₁).P} {ℓ : Nat} (A : ((core T.C n).S p).U ℓ) (h₂ : ℓ ≤ n)
    (a : (T.C.S p.down).El (codeT P A h₂)) :
    Related (T.C.S p.down) (elRes P A h₂ ((BasePreorder.lift K₁).refl p) (atR (core T.C n) (elT' P A h₂ a)))
      (atR T.C a) :=
  Related.trans (elRes_atR P A h₂ (elT' P A h₂ a))
    (Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (Related.of_eqv (elT_elT' P A h₂ a)) (Related.cast _ _)))

/-- The element of `T` of a value of the function of the step of a function of `T` into a constant family. -/
theorem toElT_constFunC {p : (BasePreorder.lift K₁).P} {ℓ ℓ' : Nat} {A : ((core T.C n).S p).U ℓ} (hA : ℓ ≤ n)
    (hX : ℓ' ≤ n) {X : (T.C.S p.down).U ℓ'}
    (g : KripkeFunction T.C (codeT P A hA) (constFamily T.C (codeT P A hA) X))
    (y : ((core T.C n).S p).El ((core T.C n).resU ((BasePreorder.lift K₁).refl p) A))
    (y' : (T.C.S p.down).El (T.C.resU (K₁.refl p.down) (codeT P A hA)))
    (r : Related (T.C.S p.down) (elRes P A hA ((BasePreorder.lift K₁).refl p) y) y')
    {Z : ((core T.C n).S p).U ℓ'} (z : ((core T.C n).S p).El Z)
    (rz : Related ((core T.C n).S p) z ((constFunC P hA hX g).f ((BasePreorder.lift K₁).refl p) y)) :
    Related (T.C.S p.down) (elT P Z hX z) (g.f (K₁.refl p.down) y') :=
  Related.trans
    ((elT_related_iff P hX z (ofElT P hX (g.f (K₁.refl p.down) (elRes P A hA ((BasePreorder.lift K₁).refl p) y)))).mp
      (Related.trans rz (Related.symm (Related.cast ((((core T.C n).S p).codeEq_equiv ℓ').symm
        (ofCodeT_res P ((BasePreorder.lift K₁).refl p) X hX)) _))))
    (Related.trans (elT_ofElT P hX _) (fun_related g (K₁.refl p.down) r))

/-- An element of a sum of a level `1` to `n` is the injection of the step of the injection that its element of `T`
is. -/
theorem sumIsAt_low (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) {ℓ : Nat} (h₁ : 1 ≤ ℓ)
    (h₂ : ℓ ≤ n) {p : (BasePreorder.lift K₁).P} (hℓ : 1 ≤ ℓ) (A B : ((core T.C n).S p).U ℓ)
    (x : ((core T.C n).S p).El ((sumAt T P (.low h₁ h₂)).sum hℓ A B))
    (c : (T.C.S p.down).El (codeT P A h₂) ⊕ (T.C.S p.down).El (codeT P B h₂))
    (s : SumIs T.C T.sum hℓ (codeT P A h₂) (codeT P B h₂) (toElT P h₂ x) c) :
    SumIsAt (core T.C n) (sumAt T P (.low h₁ h₂)) hℓ A B x (lowMap P A B h₂ c) := by
  cases c with
  | inl a =>
    exact (elT_related_iff P h₂ _ _).mpr
      (Related.trans (Related.symm (toElT_related P h₂ x))
        (Related.trans s (Related.symm
          (toElT_constFunC P h₂ h₂ (T.sum.inl hℓ (codeT P A h₂) (codeT P B h₂)) _ _ (elRes_atR' P A h₂ a) _
            (Related.refl _)))))
  | inr b =>
    exact (elT_related_iff P h₂ _ _).mpr
      (Related.trans (Related.symm (toElT_related P h₂ x))
        (Related.trans s (Related.symm
          (toElT_constFunC P h₂ h₂ (T.sum.inr hℓ (codeT P A h₂) (codeT P B h₂)) _ _ (elRes_atR' P B h₂ b) _
            (Related.refl _)))))

end Low

/-! ## The inversion of the sums of the step -/

/-- The inversion of the sums of a level, by the kind of the level. -/
noncomputable def sumInvAt (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C)
    (I : SumInv T.C T.sum) {ℓ : Nat} : (d : Lvl n ℓ) → SumInvAt (core T.C n) (sumAt T P d)
  | .direct h =>
    { cases := fun {_} hℓ A B x => (presheafSumInvK.{u + 1} (BasePreorder.lift K₁)).cases hℓ A.1 B.1 x
      spec := fun {_} hℓ A B x => sumIsAt_direct T P h hℓ A B x _
        ((presheafSumInvK.{u + 1} (BasePreorder.lift K₁)).spec hℓ A.1 B.1 x)
      cases_inl := fun {_} hℓ A B a => sumRelated_of_fst
        ((presheafSumInvK.{u + 1} (BasePreorder.lift K₁)).cases_inl hℓ A.1 B.1 a)
      cases_inr := fun {_} hℓ A B b => sumRelated_of_fst
        ((presheafSumInvK.{u + 1} (BasePreorder.lift K₁)).cases_inr hℓ A.1 B.1 b)
      rel := fun {_} hℓ {A B A₁ B₁} eA eB x x₁ r => sumRelated_of_fst
        ((presheafSumInvK.{u + 1} (BasePreorder.lift K₁)).rel hℓ (A := A.1) (B := B.1) (A₁ := A₁.1) (B₁ := B₁.1)
          eA eB x x₁ r) }
  | .low h₁ h₂ =>
    { cases := fun {_} hℓ A B x => lowMap P A B h₂ (I.cases hℓ (codeT P A h₂) (codeT P B h₂) (toElT P h₂ x))
      spec := fun {_} hℓ A B x => sumIsAt_low T P h₁ h₂ hℓ A B x _
        (I.spec hℓ (codeT P A h₂) (codeT P B h₂) (toElT P h₂ x))
      cases_inl := fun {_} hℓ A B a => SumRelated.trans
        (lowMap_related P h₂ (I.cases_of_is hℓ (codeT P A h₂) (codeT P B h₂) _ (.inl (elT P A h₂ a))
          (Related.trans (toElT_related P h₂ _)
            (toElT_constFunC P h₂ h₂ (T.sum.inl hℓ (codeT P A h₂) (codeT P B h₂)) _ _ (elRes_atR P A h₂ a) _
              (Related.symm (Related.cast _ _))))))
        (Related.of_eqv (elT'_elT P A h₂ a))
      cases_inr := fun {_} hℓ A B b => SumRelated.trans
        (lowMap_related P h₂ (I.cases_of_is hℓ (codeT P A h₂) (codeT P B h₂) _ (.inr (elT P B h₂ b))
          (Related.trans (toElT_related P h₂ _)
            (toElT_constFunC P h₂ h₂ (T.sum.inr hℓ (codeT P A h₂) (codeT P B h₂)) _ _ (elRes_atR P B h₂ b) _
              (Related.symm (Related.cast _ _))))))
        (Related.of_eqv (elT'_elT P B h₂ b))
      rel := fun {_} hℓ {A B A₁ B₁} eA eB x x₁ r => lowMap_related P h₂
        (I.rel hℓ ((codeT_eq_iff P A A₁ h₂).mp eA) ((codeT_eq_iff P B B₁ h₂).mp eB) (toElT P h₂ x) (toElT P h₂ x₁)
          (Related.trans (toElT_related P h₂ x)
            (Related.trans ((elT_related_iff P h₂ x x₁).mp r) (Related.symm (toElT_related P h₂ x₁))))) }

/-- An element of a sum of the step is an injection when it is one for the sums of its level. -/
theorem sumIs_of_at (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C) {p : (BasePreorder.lift K₁).P}
    {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : ((core T.C n).S p).U ℓ)
    (x : ((core T.C n).S p).El ((towerSum T P).sum hℓ A B))
    (c : ((core T.C n).S p).El A ⊕ ((core T.C n).S p).El B)
    (s : SumIsAt (core T.C n) (sumAt T P (lvl n ℓ)) hℓ A B x c) : SumIs (core T.C n) (towerSum T P) hℓ A B x c := by
  cases c with
  | inl a => exact s
  | inr b => exact s

/-- **The inversion of the sums** of the step. -/
noncomputable def towerSumInv (T : FullFormers.{u + 1, u + 1} False K₁ n) (P : PropSieve T.C)
    (I : SumInv T.C T.sum) : SumInv (Tower.core T.C n) (towerSum T P) where
  cases := fun {_ ℓ} hℓ A B x => (sumInvAt T P I (lvl n ℓ)).cases hℓ A B x
  spec := fun {_ ℓ} hℓ A B x => sumIs_of_at T P hℓ A B x _ ((sumInvAt T P I (lvl n ℓ)).spec hℓ A B x)
  cases_inl := fun {_ ℓ} hℓ A B a => (sumInvAt T P I (lvl n ℓ)).cases_inl hℓ A B a
  cases_inr := fun {_ ℓ} hℓ A B b => (sumInvAt T P I (lvl n ℓ)).cases_inr hℓ A B b
  rel := fun {_ ℓ} hℓ {_ _ _ _} eA eB x x₁ r => (sumInvAt T P I (lvl n ℓ)).rel hℓ eA eB x x₁ r

end Tower

end SheafModel
