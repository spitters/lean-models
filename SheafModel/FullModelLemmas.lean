/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullModel

/-!
# Derived laws of the full models

Laws of the parts of a full model that are not fields and follow from the fields.

* `FullPi.pi_congr`, `FullSig.sig_congr`: the clause `…_along` at the identity is the congruence of the former.
* `FullPi.pi_res`, `FullSig.sig_res`: the restriction of a former is the former of the restrictions.
* `FullPi.lam_along`: congruence and naturality of the abstraction, from `app_along`, `beta` and `ext`.
* `FullPi.pi_eta`: `η`.
* `FullUniv.univIn_out`, `FullUniv.univIn_along`: the code of a code.
* `FullUnit.star_along`, `FullEq.eq_intro_along`: naturality of the element of the unit type and of the proof of
  an equality.
* `FullModelCore.appRelated_prop`: into the propositions the clause `FullPi.app_related` follows from the
  extensionality of propositions and proof irrelevance.
* `FullAcc.toAccProp`: the induction into the propositions from the recursor of accessibility and the inversion
  of accessibility.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}} {C : KripkeCore.{v, w} K}

/-! ## Families at related elements -/

/-- The restriction of a value of a Kripke family is its value at every element related to the restriction. -/
theorem KripkeFamily.res_related {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (B : KripkeFamily C A ℓ') {q s : K.P}
    (h : K.le q p) (h' : K.le s q) (x : (C.S q).El (C.resU h A)) (x' : (C.S s).El (C.resU (K.trans h' h) A))
    (r : Related (C.S s) (C.resEl h' x) x') : (C.S s).CodeEq (C.resU h' (B.fam h x)) (B.fam (K.trans h' h) x') :=
  ((C.S s).codeEq_equiv _).trans (B.nat h h' x)
    (B.resp_related _ _ (Related.trans (Related.symm (Related.cast _ _)) r))

/-! ## Dependent products -/

namespace FullPi

/-- **Congruence of `pi`**: equal domains and codomains equal at related elements give equal codes. -/
theorem pi_congr (P : FullPi C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A A₁ : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'} (cA : (C.S p).CodeEq A A₁)
    (cB : ∀ {s : K.P} (h' : K.le s p) (y : (C.S s).El (C.resU h' A)) (y₁ : (C.S s).El (C.resU h' A₁)),
      Related (C.S s) y y₁ → (C.S s).CodeEq (B.fam h' y) (B₁.fam h' y₁)) :
    (C.S p).CodeEq (P.pi e A B) (P.pi e A₁ B₁) :=
  ((C.S p).codeEq_equiv _).trans (((C.S p).codeEq_equiv _).symm (C.resU_refl _))
    (P.pi_along (K.refl p) e (((C.S p).codeEq_equiv _).trans (C.resU_refl A) cA)
      (fun h' y y₁ r => cB h' y y₁ r))

/-- **Naturality of `pi`**: the restriction of a `Π`-type is the `Π`-type of the restrictions. -/
theorem pi_res (P : FullPi C) {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    (A : (C.S p).U ℓ) (B : KripkeFamily C A ℓ') :
    (C.S q).CodeEq (C.resU h (P.pi e A B)) (P.pi e (C.resU h A) (B.res h)) :=
  P.pi_along h e ((C.S q).codeEq_refl _)
    (fun _ _ _ r => B.resp_related _ _ (Related.trans r (Related.cast _ _)))

/-- **Congruence and naturality of `lam`**: if the function `f₁` at `q` is the restriction of `f`, then `lam f₁`
is the restriction of `lam f`. -/
theorem lam_along (P : FullPi C) {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ')
    {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'}
    (cA : CodeAlong C h A A₁) (cB : FamilyAlong C h B B₁) (f : KripkeFunction C A B)
    (f₁ : KripkeFunction C A₁ B₁) (hf : FunctionAlong C h f f₁) : ElAlong C h (P.lam e f) (P.lam e f₁) := by
  have cP := P.pi_along h e cA cB
  show Related _ _ _
  refine ⟨cP, ?_⟩
  show (C.S q).Eqv _ ((C.S q).cast cP (C.resEl h (P.lam e f))) (P.lam e f₁)
  refine P.ext e _ _ ?_
  intro s h' y
  have cy : (C.S s).CodeEq (C.resU h' A₁) (C.resU (K.trans h' h) A) :=
    ((C.S s).codeEq_equiv _).trans (((C.S s).codeEq_equiv _).symm (C.resU_congr h' cA)) (C.resU_trans h h' A)
  have ry : Related (C.S s) ((C.S s).cast cy y) y := Related.symm (Related.cast cy y)
  have h1 := P.app_along h e cA cB (P.lam e f) ((C.S q).cast cP (C.resEl h (P.lam e f))) (Related.cast _ _) h'
    ((C.S s).cast cy y) y ry
  have h2 := Related.of_eqv (P.beta e f (K.trans h' h) ((C.S s).cast cy y))
  have h3 := hf h' ((C.S s).cast cy y) y ry
  have h4 := Related.of_eqv (P.beta e f₁ h' y)
  exact Related.eqv (Related.trans (Related.symm h1) (Related.trans h2 (Related.trans h3 (Related.symm h4))))

/-- **`η`**: the abstraction of the application of a function is the function. -/
theorem pi_eta (P : FullPi C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} (F : (C.S p).El (P.pi e A B)) : (C.S p).Eqv _ (P.lam e (P.app e F)) F :=
  P.ext e _ _ (fun h y => P.beta e (P.app e F) h y)

end FullPi

/-! ## Dependent sums -/

namespace FullSig

/-- **Congruence of `sig`**: equal first components and second components equal at related elements give equal
codes. -/
theorem sig_congr (S : FullSig C) {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A A₁ : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'} (cA : (C.S p).CodeEq A A₁)
    (cB : ∀ {s : K.P} (h' : K.le s p) (y : (C.S s).El (C.resU h' A)) (y₁ : (C.S s).El (C.resU h' A₁)),
      Related (C.S s) y y₁ → (C.S s).CodeEq (B.fam h' y) (B₁.fam h' y₁)) :
    (C.S p).CodeEq (S.sig e A B) (S.sig e A₁ B₁) :=
  ((C.S p).codeEq_equiv _).trans (((C.S p).codeEq_equiv _).symm (C.resU_refl _))
    (S.sig_along (K.refl p) e (((C.S p).codeEq_equiv _).trans (C.resU_refl A) cA)
      (fun h' y y₁ r => cB h' y y₁ r))

/-- **Naturality of `sig`**: the restriction of a `Σ`-type is the `Σ`-type of the restrictions. -/
theorem sig_res (S : FullSig C) {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ'))
    (A : (C.S p).U ℓ) (B : KripkeFamily C A ℓ') :
    (C.S q).CodeEq (C.resU h (S.sig e A B)) (S.sig e (C.resU h A) (B.res h)) :=
  S.sig_along h e ((C.S q).codeEq_refl _)
    (fun _ _ _ r => B.resp_related _ _ (Related.trans r (Related.cast _ _)))

end FullSig

/-! ## Universes -/

namespace FullUniv

/-- The code of the code that an element of a universe stands for is that element. -/
theorem univIn_out {n : Nat} (U : FullUniv C n) {p : K.P} {ℓ : Nat} (h : ℓ < n) (x : (C.S p).El (U.univ p ℓ h)) :
    (C.S p).Eqv _ (U.univIn h (U.univOut h x)) x :=
  (U.univ_eqv h _ _).mpr (U.univOut_in h _)

/-- **Congruence and naturality of `univIn`**: if the code `A₁` at `q` is the restriction of `A`, then its element
of the universe is the restriction of that of `A`. -/
theorem univIn_along {n : Nat} (U : FullUniv C n) {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ < n)
    {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} (cA : CodeAlong C hq A A₁) :
    ElAlong C hq (U.univIn h A) (U.univIn h A₁) := by
  have cU := U.univ_along hq h
  show Related _ _ _
  refine ⟨cU, ?_⟩
  show (C.S q).Eqv _ ((C.S q).cast cU (C.resEl hq (U.univIn h A))) (U.univIn h A₁)
  refine (U.univ_eqv h _ _).mpr ?_
  have h1 : (C.S q).CodeEq (C.resU hq (U.univOut h (U.univIn h A)))
      (U.univOut h ((C.S q).cast cU (C.resEl hq (U.univIn h A)))) :=
    U.univOut_along hq h (U.univIn h A) _ (Related.cast cU _)
  have h2 : (C.S q).CodeEq (C.resU hq (U.univOut h (U.univIn h A))) (C.resU hq A) :=
    C.resU_congr hq (U.univOut_in h A)
  have h3 : (C.S q).CodeEq A₁ (U.univOut h (U.univIn h A₁)) :=
    ((C.S q).codeEq_equiv _).symm (U.univOut_in h A₁)
  exact ((C.S q).codeEq_equiv _).trans (((C.S q).codeEq_equiv _).symm h1)
    (((C.S q).codeEq_equiv _).trans h2 (((C.S q).codeEq_equiv _).trans cA h3))

end FullUniv

/-! ## The unit type and equality -/

/-- **Naturality of `star`**: the restriction of the element of the unit type is the element of the unit type. -/
theorem FullUnit.star_along (U : FullUnit C) {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    ElAlong C h (U.star p hℓ) (U.star q hℓ) :=
  ⟨U.unit_along h hℓ, U.unit_eqv hℓ _ _⟩

/-- **Naturality of `eq_intro`**: the restriction of a proof of an equality is every proof of the equality of the
restrictions. -/
theorem FullEq.eq_intro_along (E : FullEq C) {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {x y : (C.S p).El A} {x₁ y₁ : (C.S q).El A₁} (rx : ElAlong C h x x₁)
    (ry : ElAlong C h y y₁) (r : (C.S p).Eqv A x y) (r₁ : (C.S q).Eqv A₁ x₁ y₁) :
    ElAlong C h (E.eq_intro r) (E.eq_intro r₁) :=
  ⟨E.eq_along h rx ry, C.prop_irrel _ _⟩

/-! ## Application into the propositions -/

/-- **Into the propositions the clause `FullPi.app_related` follows from the other clauses**: the values of two
functions into propositions are related, by the extensionality of propositions and proof irrelevance. The clause
is a new law only for a codomain of positive level. -/
theorem FullModelCore.appRelated_prop {Goal : Prop} {n : Nat} (M : FullModelCore.{v, w} Goal K n) {p : K.P}
    {ℓ ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ 0) {A A₁ : (M.C.S p).U ℓ} {B : KripkeFamily M.C A 0}
    {B₁ : KripkeFamily M.C A₁ 0} (F : (M.C.S p).El (M.pi.pi e A B)) (F₁ : (M.C.S p).El (M.pi.pi e A₁ B₁))
    {q : K.P} (h : K.le q p) (y : (M.C.S q).El (M.C.resU h A)) (y₁ : (M.C.S q).El (M.C.resU h A₁)) :
    Related (M.C.S q) ((M.pi.app e F).f h y) ((M.pi.app e F₁).f h y₁) :=
  ⟨M.prop_ext (fun h' _ => M.C.resEl h' ((M.pi.app e F₁).f h y₁))
    (fun h' _ => M.C.resEl h' ((M.pi.app e F).f h y)), M.C.prop_irrel _ _⟩

/-! ## Accessibility -/

namespace FullAcc

/-- A family of propositions over a code as a motive over accessibility, constant in the proof. -/
def propMotive (F : FullAcc C) {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (M : KripkeFamily C A 0) : KripkeMotive C (F.acc A R) 0 where
  M h i _ := M.fam h i
  coh h h' i _ i' _ r _ := M.res_related h h' i i' r

/-- The step of the recursor into a family of propositions, from a step of the induction: the induction
hypotheses of the recursor ask that the predecessor is accessible, which the inversion gives. -/
def propStep (F : FullAcc C) {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ}
    (R : KripkeRelation C A) (M : KripkeFamily C A 0)
    (H : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)),
      (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
        (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → (C.S s).El (M.fam (K.trans h' h) y)) →
      (C.S q).El (M.fam h x)) : AccStep C F.toAccFamily R (F.propMotive R M) where
  f h x ax ih := H h x (fun h' y r => ih.f h' y r (F.inv R h x ax h' y r))
  coh h h' x _ _ x' _ _ r _ := ⟨M.res_related h h' x x' r, C.prop_irrel _ _⟩

/-- **The induction into the propositions from the recursor of accessibility**: the recursor at a motive of level
`0` that does not depend on the proof. -/
def toAccProp (F : FullAcc C) : AccProp C where
  toAccFormer := F.toAccFormer
  accInd := by
    intro p ℓ A R M H q h x ax
    exact F.accRec R (F.propMotive R M) (F.propStep R M H) h x ax

end FullAcc

end SheafModel
