/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.TowerConv
import SheafModel.PresheafFull

/-!
# Dependent products of the step from `n` universes to `n + 1`

`towerPi T P : FullPi (Tower.core T.C n)`. By the kind `Tower.lvl n ℓ''` of the level `ℓ'' = imax ℓ ℓ'` of the product:

* at the level `0` and the levels above `n` (`Pi.piD`, `Pi.lamD`, `Pi.appD`) the product is that of the presheaf model
  on the first components, and all the clauses are those of the presheaf model;
* at the levels `1` to `n` (`Pi.piL`, `Pi.lamL`, `Pi.appL`) the levels of the domain and of the codomain are at most
  `n` too (`Pi.le_of_imax`), and the product is that of the model below, through `codeT`, `famT`, `funT`, `funC`,
  `ofCodeT`, `ofElT` and `toElT`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf

namespace Tower

variable {K₁ : BasePreorder.{u + 1}} {n : Nat}

namespace Pi

/-! ## The levels -/

/-- A conditional at a true condition. -/
theorem ite_pos {c : Prop} [d : Decidable c] {α : Type} (a b : α) (h : c) : (if c then a else b) = a :=
  match d with
  | isTrue _ => rfl
  | isFalse hc => absurd h hc

/-- A conditional at a false condition. -/
theorem ite_neg {c : Prop} [d : Decidable c] {α : Type} (a b : α) (h : ¬ c) : (if c then a else b) = b :=
  match d with
  | isTrue hc => absurd hc h
  | isFalse _ => rfl

/-- A product of a level from `1` to `n` has a domain and a codomain of levels at most `n`. -/
theorem le_of_imax {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') (h₁ : 1 ≤ ℓ'') (h₂ : ℓ'' ≤ n) :
    ℓ ≤ n ∧ ℓ' ≤ n := by
  cases ℓ' with
  | zero =>
    have e' : ℓ'' = 0 := e
    exact absurd (e' ▸ h₁ : 1 ≤ 0) (Nat.not_succ_le_zero 0)
  | succ k =>
    have e' : ℓ'' = (if ℓ ≤ k + 1 then k + 1 else ℓ) := e
    cases Nat.lt_or_ge (k + 1) ℓ with
    | inl hlt =>
      have e'' : ℓ'' = ℓ := e'.trans (ite_neg _ _ (Nat.not_le_of_lt hlt))
      exact ⟨e'' ▸ h₂, Nat.le_trans (Nat.le_of_lt hlt) (e'' ▸ h₂)⟩
    | inr hge =>
      have e'' : ℓ'' = k + 1 := e'.trans (ite_pos _ _ hge)
      exact ⟨Nat.le_trans hge (e'' ▸ h₂), e'' ▸ h₂⟩

/-! ## The direct path: the product of the presheaf model -/

section Direct

variable (TC : KripkeCore.{u + 1, u + 1} K₁) (n)

/-- The product at a level formed directly: that of the presheaf model. -/
noncomputable def piD {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') (A : ((core TC n).S p).U ℓ) (B : KripkeFamily (core TC n) A ℓ') :
    ((core TC n).S p).U ℓ'' :=
  hiCode ((presheafFull.{u + 1} K₁).pi.pi e A.1 (Deco.famFst _ B)) hd

noncomputable def lamD {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core TC n).S p).U ℓ} {B : KripkeFamily (core TC n) A ℓ'}
    (f : KripkeFunction (core TC n) A B) : ((core TC n).S p).El (piD n TC hd e A B) :=
  (presheafFull.{u + 1} K₁).pi.lam e (Deco.funFst _ f)

noncomputable def appD {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core TC n).S p).U ℓ} {B : KripkeFamily (core TC n) A ℓ'}
    (F : ((core TC n).S p).El (piD n TC hd e A B)) : KripkeFunction (core TC n) A B :=
  Deco.funOfFst _ ((presheafFull.{u + 1} K₁).pi.app e F)

theorem piD_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ ℓ' ℓ'' : Nat}
    (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core TC n).S p).U ℓ}
    {A₁ : ((core TC n).S q).U ℓ} {B : KripkeFamily (core TC n) A ℓ'} {B₁ : KripkeFamily (core TC n) A₁ ℓ'}
    (cA : CodeAlong (core TC n) h A A₁) (cB : FamilyAlong (core TC n) h B B₁) :
    CodeAlong (core TC n) h (piD n TC hd e A B) (piD n TC hd e A₁ B₁) :=
  (presheafFull.{u + 1} K₁).pi.pi_along h e (A := A.1) (A₁ := A₁.1) (B := Deco.famFst _ B)
    (B₁ := Deco.famFst _ B₁) cA (fun h' y y₁ r => cB h' y y₁ r)

theorem appD_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ ℓ' ℓ'' : Nat}
    (hd : ℓ'' = 0 ∨ n < ℓ'') (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core TC n).S p).U ℓ}
    {A₁ : ((core TC n).S q).U ℓ} {B : KripkeFamily (core TC n) A ℓ'} {B₁ : KripkeFamily (core TC n) A₁ ℓ'}
    (cA : CodeAlong (core TC n) h A A₁) (cB : FamilyAlong (core TC n) h B B₁)
    (F : ((core TC n).S p).El (piD n TC hd e A B)) (F₁ : ((core TC n).S q).El (piD n TC hd e A₁ B₁))
    (r : ElAlong (core TC n) h F F₁) : FunctionAlong (core TC n) h (appD n TC hd e F) (appD n TC hd e F₁) :=
  fun h' y y₁ ry => (presheafFull.{u + 1} K₁).pi.app_along h e (A := A.1) (A₁ := A₁.1) (B := Deco.famFst _ B)
    (B₁ := Deco.famFst _ B₁) cA (fun h' y y₁ r => cB h' y y₁ r) F F₁ r h' y y₁ ry

theorem appD_related {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A A₁ : ((core TC n).S p).U ℓ} {B : KripkeFamily (core TC n) A ℓ'}
    {B₁ : KripkeFamily (core TC n) A₁ ℓ'} (F : ((core TC n).S p).El (piD n TC hd e A B))
    (F₁ : ((core TC n).S p).El (piD n TC hd e A₁ B₁)) (cA : ((core TC n).S p).CodeEq A A₁)
    (r : Related ((core TC n).S p) F F₁) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (y : ((core TC n).S q).El ((core TC n).resU h A)) (y₁ : ((core TC n).S q).El ((core TC n).resU h A₁))
    (ry : Related ((core TC n).S q) y y₁) :
    Related ((core TC n).S q) ((appD n TC hd e F).f h y) ((appD n TC hd e F₁).f h y₁) :=
  (presheafFull.{u + 1} K₁).pi.app_related e (A := A.1) (A₁ := A₁.1) (B := Deco.famFst _ B)
    (B₁ := Deco.famFst _ B₁) F F₁ cA r h y y₁ ry

theorem betaD {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core TC n).S p).U ℓ} {B : KripkeFamily (core TC n) A ℓ'}
    (f : KripkeFunction (core TC n) A B) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (y : ((core TC n).S q).El ((core TC n).resU h A)) :
    ((core TC n).S q).Eqv _ ((appD n TC hd e (lamD n TC hd e f)).f h y) (f.f h y) :=
  (presheafFull.{u + 1} K₁).pi.beta e (A := A.1) (B := Deco.famFst _ B) (Deco.funFst _ f) h y

theorem extD {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hd : ℓ'' = 0 ∨ n < ℓ'')
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core TC n).S p).U ℓ} {B : KripkeFamily (core TC n) A ℓ'}
    (F G : ((core TC n).S p).El (piD n TC hd e A B))
    (H : ∀ {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
      (y : ((core TC n).S q).El ((core TC n).resU h A)),
      ((core TC n).S q).Eqv _ ((appD n TC hd e F).f h y) ((appD n TC hd e G).f h y)) :
    ((core TC n).S p).Eqv _ F G :=
  (presheafFull.{u + 1} K₁).pi.ext e (A := A.1) (B := Deco.famFst _ B) F G (fun h y => H h y)

end Direct

/-! ## The low path: the product of the model below -/

section Low

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-- The product at a level from `1` to `n`: that of the model below. -/
noncomputable def piL {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') (A : ((core T.C n).S p).U ℓ) (B : KripkeFamily (core T.C n) A ℓ') :
    ((core T.C n).S p).U ℓ'' :=
  ofCodeT (T.pi.pi e (codeT P A hA) (famT P hA hB B)) h₂

noncomputable def lamL {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core T.C n).S p).U ℓ} {B : KripkeFamily (core T.C n) A ℓ'}
    (f : KripkeFunction (core T.C n) A B) : ((core T.C n).S p).El (piL P hA hB h₂ e A B) :=
  ofElT P h₂ (T.pi.lam e (funT P hA hB f))

noncomputable def appL {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core T.C n).S p).U ℓ} {B : KripkeFamily (core T.C n) A ℓ'}
    (F : ((core T.C n).S p).El (piL P hA hB h₂ e A B)) : KripkeFunction (core T.C n) A B :=
  funC P hA hB (T.pi.app e (toElT P h₂ F))

theorem piL_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ ℓ' ℓ'' : Nat}
    (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n) (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core T.C n).S p).U ℓ}
    {A₁ : ((core T.C n).S q).U ℓ} {B : KripkeFamily (core T.C n) A ℓ'} {B₁ : KripkeFamily (core T.C n) A₁ ℓ'}
    (cA : CodeAlong (core T.C n) h A A₁) (cB : FamilyAlong (core T.C n) h B B₁) :
    CodeAlong (core T.C n) h (piL P hA hB h₂ e A B) (piL P hA hB h₂ e A₁ B₁) :=
  (((core T.C n).S q).codeEq_equiv ℓ'').trans (ofCodeT_res P h _ h₂)
    (ofCodeT_congr P h₂ (T.pi.pi_along h e ((codeAlong_iff P h A A₁ hA).mp cA) (famT_along P h hA hB cB)))

/-- The elements of `T` of functions that restrict to each other restrict to each other. -/
theorem toElT_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ : Nat}
    {X : (T.C.S p.down).U ℓ} {X₁ : (T.C.S q.down).U ℓ} (h₂ : ℓ ≤ n) (F : ((core T.C n).S p).El (ofCodeT X h₂))
    (F₁ : ((core T.C n).S q).El (ofCodeT X₁ h₂)) (r : ElAlong (core T.C n) h F F₁) :
    ElAlong T.C h (toElT P h₂ F) (toElT P h₂ F₁) :=
  Related.trans (T.C.resEl_related h (toElT_related P h₂ F))
    (Related.trans ((elAlong_iff P h h₂ F F₁).mp r) (Related.symm (toElT_related P h₂ F₁)))

theorem appL_along {p q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p) {ℓ ℓ' ℓ'' : Nat}
    (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n) (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core T.C n).S p).U ℓ}
    {A₁ : ((core T.C n).S q).U ℓ} {B : KripkeFamily (core T.C n) A ℓ'} {B₁ : KripkeFamily (core T.C n) A₁ ℓ'}
    (cA : CodeAlong (core T.C n) h A A₁) (cB : FamilyAlong (core T.C n) h B B₁)
    (F : ((core T.C n).S p).El (piL P hA hB h₂ e A B)) (F₁ : ((core T.C n).S q).El (piL P hA hB h₂ e A₁ B₁))
    (r : ElAlong (core T.C n) h F F₁) :
    FunctionAlong (core T.C n) h (appL P hA hB h₂ e F) (appL P hA hB h₂ e F₁) :=
  funC_along P h hA hB (T.pi.app_along h e ((codeAlong_iff P h A A₁ hA).mp cA) (famT_along P h hA hB cB)
    (toElT P h₂ F) (toElT P h₂ F₁) (toElT_along P h h₂ F F₁ r))

theorem appL_related {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A A₁ : ((core T.C n).S p).U ℓ} {B : KripkeFamily (core T.C n) A ℓ'}
    {B₁ : KripkeFamily (core T.C n) A₁ ℓ'} (F : ((core T.C n).S p).El (piL P hA hB h₂ e A B))
    (F₁ : ((core T.C n).S p).El (piL P hA hB h₂ e A₁ B₁)) (cA : ((core T.C n).S p).CodeEq A A₁)
    (r : Related ((core T.C n).S p) F F₁) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (y : ((core T.C n).S q).El ((core T.C n).resU h A)) (y₁ : ((core T.C n).S q).El ((core T.C n).resU h A₁))
    (ry : Related ((core T.C n).S q) y y₁) :
    Related ((core T.C n).S q) ((appL P hA hB h₂ e F).f h y) ((appL P hA hB h₂ e F₁).f h y₁) :=
  (elT_related_iff P hB _ _).mpr
    (Related.trans (elT_funC P hA hB (T.pi.app e (toElT P h₂ F)) h y)
      (Related.trans
        (T.pi.app_related e (toElT P h₂ F) (toElT P h₂ F₁) ((codeT_eq_iff P A A₁ hA).mp cA)
          (Related.trans (toElT_related P h₂ F)
            (Related.trans ((elT_related_iff P h₂ F F₁).mp r) (Related.symm (toElT_related P h₂ F₁))))
          h (elRes P A hA h y) (elRes P A₁ hA h y₁) ((elRes_related_iff P hA h h y y₁).mp ry))
        (Related.symm (elT_funC P hA hB (T.pi.app e (toElT P h₂ F₁)) h y₁))))

theorem betaL {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core T.C n).S p).U ℓ} {B : KripkeFamily (core T.C n) A ℓ'}
    (f : KripkeFunction (core T.C n) A B) {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
    (y : ((core T.C n).S q).El ((core T.C n).resU h A)) :
    ((core T.C n).S q).Eqv _ ((appL P hA hB h₂ e (lamL P hA hB h₂ e f)).f h y) (f.f h y) :=
  Related.eqv ((elT_related_iff P hB _ _).mpr
    (Related.trans (elT_funC P hA hB (T.pi.app e (toElT P h₂ (lamL P hA hB h₂ e f))) h y)
      (Related.trans
        (T.pi.app_related e (toElT P h₂ (lamL P hA hB h₂ e f)) (T.pi.lam e (funT P hA hB f))
          ((T.C.S p.down).codeEq_refl _) (Related.of_eqv (toElT_ofElT P h₂ _)) h (elRes P A hA h y)
          (elRes P A hA h y) (Related.refl _))
        (Related.trans (Related.of_eqv (T.pi.beta e (funT P hA hB f) h (elRes P A hA h y)))
          (funT_elRes P hA hB f h y)))))

theorem extL {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} (hA : ℓ ≤ n) (hB : ℓ' ≤ n) (h₂ : ℓ'' ≤ n)
    (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : ((core T.C n).S p).U ℓ} {B : KripkeFamily (core T.C n) A ℓ'}
    (F G : ((core T.C n).S p).El (piL P hA hB h₂ e A B))
    (H : ∀ {q : (BasePreorder.lift K₁).P} (h : (BasePreorder.lift K₁).le q p)
      (y : ((core T.C n).S q).El ((core T.C n).resU h A)),
      ((core T.C n).S q).Eqv _ ((appL P hA hB h₂ e F).f h y) ((appL P hA hB h₂ e G).f h y)) :
    ((core T.C n).S p).Eqv _ F G := by
  have key : (T.C.S p.down).Eqv _ (toElT P h₂ F) (toElT P h₂ G) := by
    refine T.pi.ext e _ _ ?_
    intro q h y
    have r1 : Related (T.C.S q) ((funT P hA hB (funC P hA hB (T.pi.app e (toElT P h₂ F)))).f h y)
        ((funT P hA hB (funC P hA hB (T.pi.app e (toElT P h₂ G)))).f h y) :=
      (elT_related_iff P hB _ _).mp (Related.of_eqv (H (q := ⟨q⟩) h (elRes' P A hA (q := ⟨q⟩) h y)))
    exact Related.eqv (Related.trans (Related.symm (Related.of_eqv (funT_funC P hA hB _ h y)))
      (Related.trans r1 (Related.of_eqv (funT_funC P hA hB _ h y))))
  exact Related.eqv ((elT_related_iff P h₂ F G).mpr (Related.trans (Related.symm (toElT_related P h₂ F))
    (Related.trans (Related.of_eqv key) (toElT_related P h₂ G))))

end Low

/-! ## The two paths together -/

section Both

variable {T : FullFormers.{u + 1, u + 1} False K₁ n} (P : PropSieve T.C)

/-- The product, by the kind of its level. -/
noncomputable def piK {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} :
    Lvl n ℓ'' → ℓ'' = TypeTheory.imax ℓ ℓ' → (A : ((core T.C n).S p).U ℓ) → KripkeFamily (core T.C n) A ℓ' →
      ((core T.C n).S p).U ℓ''
  | .direct hd, e, A, B => piD n T.C hd e A B
  | .low h₁ h₂, e, A, B => piL P (le_of_imax e h₁ h₂).1 (le_of_imax e h₁ h₂).2 h₂ e A B

noncomputable def lamK {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} :
    (d : Lvl n ℓ'') → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : ((core T.C n).S p).U ℓ} →
      {B : KripkeFamily (core T.C n) A ℓ'} → KripkeFunction (core T.C n) A B →
      ((core T.C n).S p).El (piK P d e A B)
  | .direct hd, e, _, _, f => lamD n T.C hd e f
  | .low h₁ h₂, e, _, _, f => lamL P (le_of_imax e h₁ h₂).1 (le_of_imax e h₁ h₂).2 h₂ e f

noncomputable def appK {p : (BasePreorder.lift K₁).P} {ℓ ℓ' ℓ'' : Nat} :
    (d : Lvl n ℓ'') → (e : ℓ'' = TypeTheory.imax ℓ ℓ') → {A : ((core T.C n).S p).U ℓ} →
      {B : KripkeFamily (core T.C n) A ℓ'} → ((core T.C n).S p).El (piK P d e A B) →
      KripkeFunction (core T.C n) A B
  | .direct hd, e, _, _, F => appD n T.C hd e F
  | .low h₁ h₂, e, _, _, F => appL P (le_of_imax e h₁ h₂).1 (le_of_imax e h₁ h₂).2 h₂ e F

end Both

end Pi

/-- **Dependent products of the step**: those of the presheaf model at the level `0` and the levels above `n`, those
of the model below at the levels `1` to `n`. -/
noncomputable def towerPi {K₁ : BasePreorder.{u + 1}} {n : Nat} (T : FullFormers.{u + 1, u + 1} False K₁ n)
    (P : PropSieve T.C) : FullPi (Tower.core T.C n) where
  pi := fun {_ _ _ ℓ''} e A B => Pi.piK P (lvl n ℓ'') e A B
  lam := fun {_ _ _ ℓ''} e {_ _} f => Pi.lamK P (lvl n ℓ'') e f
  app := fun {_ _ _ ℓ''} e {_ _} F => Pi.appK P (lvl n ℓ'') e F
  pi_along := fun {_ _} h {_ _ ℓ''} e {_ _ _ _} cA cB =>
    match lvl n ℓ'' with
    | .direct hd => Pi.piD_along n T.C h hd e cA cB
    | .low _ h₂ => Pi.piL_along P h _ _ h₂ e cA cB
  app_along := fun {_ _} h {_ _ ℓ''} e {_ _ _ _} cA cB =>
    match lvl n ℓ'' with
    | .direct hd => fun F F₁ r => Pi.appD_along n T.C h hd e cA cB F F₁ r
    | .low _ h₂ => fun F F₁ r => Pi.appL_along P h _ _ h₂ e cA cB F F₁ r
  app_related := fun {_ _ _ ℓ''} e {_ _ _ _} =>
    match lvl n ℓ'' with
    | .direct hd => fun F F₁ cA r {_} h y y₁ ry => Pi.appD_related n T.C hd e F F₁ cA r h y y₁ ry
    | .low _ h₂ => fun F F₁ cA r {_} h y y₁ ry => Pi.appL_related P _ _ h₂ e F F₁ cA r h y y₁ ry
  beta := fun {_ _ _ ℓ''} e {_ _} =>
    match lvl n ℓ'' with
    | .direct hd => fun f {_} h y => Pi.betaD n T.C hd e f h y
    | .low _ h₂ => fun f {_} h y => Pi.betaL P _ _ h₂ e f h y
  ext := fun {_ _ _ ℓ''} e {_ _} =>
    match lvl n ℓ'' with
    | .direct hd => fun F G H => Pi.extD n T.C hd e F G H
    | .low _ h₂ => fun F G H => Pi.extL P _ _ h₂ e F G H

end Tower

end SheafModel
