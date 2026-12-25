/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily

/-!
# Accessibility in the presheaf model

Accessibility for a relation on a code, at the stages of a preorder, with its recursor into every level.

The first part holds over every Kripke core.

* `KAcc C R h x`: the element `x` of the restriction of the code along `h` is accessible for the Kripke relation
  `R`: every element of a later stage that is related to the restriction of `x` is accessible. It is monotone along
  restriction (`KAcc.mono`), respects the relation of the elements (`KAcc.of_related`) and is the same for two
  relations related along an arrow of stages (`KAcc.along_mp`, `KAcc.along_mpr`).
* `RecGraph F g h x ax v`: the element `v` is a value of the recursor with step `g` at `x`: it is the step at
  induction hypotheses whose values are values of the recursor. The values at an element and at an element related
  to its restriction are related (`RecGraph.nat`), so the graph is functional and natural up to the relations.
* `recVal`: a value of the recursor, by recursion on the proof of accessibility. The induction hypotheses are
  coherent by `RecGraph.nat`.
* `accRecOf F toAcc`: an `AccFamily` whose proofs give `KAcc` has the recursor into every level (`AccRec`); the
  introduction rule is not used.
* `fullAccOf F toAcc`: an `AccFormer` whose proofs of accessibility give `KAcc` has the recursor into every level.

The second part is the presheaf model: the proposition `Acc R x` is the sieve of the stages where the restriction
of `x` is accessible (`accSieve`). `presheafAccFormer` is the resulting `AccFormer` and `presheafAcc` the `FullAcc`.
-/

set_option autoImplicit false

universe u v w

namespace SheafModel

open Sheaf Sheaf.Code

/-! ## Accessibility over a Kripke core -/

section Generic

variable {K : BasePreorder.{v}} (C : KripkeCore.{v, w} K)

/-- The restrictions of related elements are related. -/
theorem resR_congr {p p' q s : K.P} {h : K.le q p} {k : K.le q p'} (h' : K.le s q) {ℓ : Nat}
    {A : (C.S p).U ℓ} {A' : (C.S p').U ℓ} {x : (C.S q).El (C.resU h A)} {y : (C.S q).El (C.resU k A')}
    (r : Related (C.S q) x y) : Related (C.S s) (resR C h h' x) (resR C k h' y) :=
  Related.trans (Related.symm (Related.cast _ _)) (Related.trans (C.resEl_related h' r) (Related.cast _ _))

/-- The restriction of a restriction is the restriction along the composite. -/
theorem resEl_resR {p q s t : K.P} (h : K.le q p) (h' : K.le s q) (h'' : K.le t s) {ℓ : Nat}
    {A : (C.S p).U ℓ} (x : (C.S q).El (C.resU h A)) :
    Related (C.S t) (C.resEl h'' (resR C h h' x)) (resR C h (K.trans h'' h') x) :=
  Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _)))
    (Related.trans (C.resEl_trans_related h' h'' x) (Related.cast _ _))

/-- The restriction of a restriction is the restriction along the composite. -/
theorem resR_resR {p q s t : K.P} (h : K.le q p) (h' : K.le s q) (h'' : K.le t s) {ℓ : Nat}
    {A : (C.S p).U ℓ} (x : (C.S q).El (C.resU h A)) :
    Related (C.S t) (resR C (K.trans h' h) h'' (resR C h h' x)) (resR C h (K.trans h'' h') x) :=
  Related.trans (Related.symm (Related.cast _ _)) (resEl_resR C h h' h'' x)

/-- The restriction along the identity is related to the element. -/
theorem resR_refl {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} (x : (C.S q).El (C.resU h A)) :
    Related (C.S q) (resR C h (K.refl q) x) x :=
  Related.trans (Related.symm (Related.cast _ _)) (C.resEl_refl_related x)

/-- A Kripke relation has equal codes at related elements of one stage. -/
theorem KripkeRelation.congr {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P}
    (h : K.le q p) {x x' y y' : (C.S q).El (C.resU h A)} (rx : Related (C.S q) x x')
    (ry : Related (C.S q) y y') : (C.S q).CodeEq (R.rel h x y) (R.rel h x' y') :=
  (C.S q).codeEq_equiv 0 |>.trans
    ((C.S q).codeEq_equiv 0 |>.symm
      (R.coh h (K.refl q) x y x y (C.resEl_refl_related x) (C.resEl_refl_related y)))
    (R.coh h (K.refl q) x y x' y' (Related.trans (C.resEl_refl_related x) rx)
      (Related.trans (C.resEl_refl_related y) ry))

/-- **Accessibility at the stages**: `x` is accessible when every element of a later stage that is related to the
restriction of `x` is accessible. -/
inductive KAcc {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) :
    ∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → Prop where
  | intro {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)) :
      (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
        (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → KAcc R (K.trans h' h) y) → KAcc R h x

variable {C}

/-- Inversion: the predecessors of an accessible element are accessible. -/
theorem KAcc.inv {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {R : KripkeRelation C A} {q : K.P} {h : K.le q p}
    {x : (C.S q).El (C.resU h A)} (a : KAcc C R h x) {s : K.P} (h' : K.le s q)
    (y : (C.S s).El (C.resU (K.trans h' h) A)) (r : (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x))) :
    KAcc C R (K.trans h' h) y := by
  cases a with
  | intro _ _ H => exact H h' y r

/-- Accessibility is monotone along restriction. -/
theorem KAcc.mono {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {R : KripkeRelation C A} {q : K.P} {h : K.le q p}
    {x : (C.S q).El (C.resU h A)} (a : KAcc C R h x) {s : K.P} (h' : K.le s q)
    (x' : (C.S s).El (C.resU (K.trans h' h) A)) (rx : Related (C.S s) (C.resEl h' x) x') :
    KAcc C R (K.trans h' h) x' := by
  cases a with
  | intro _ _ H =>
    refine KAcc.intro _ _ fun {t} h'' y r => ?_
    refine H (K.trans h'' h') y ((C.S t).cast (R.congr C _ (Related.refl y) ?_) r)
    exact Related.trans (Related.symm (Related.cast _ _))
      (Related.trans (C.resEl_related h'' (Related.symm rx))
        (Related.trans (C.resEl_trans_related h' h'' x) (Related.cast _ _)))

/-- Accessibility respects the relation of the elements. -/
theorem KAcc.of_related {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {R : KripkeRelation C A} {q : K.P}
    {h : K.le q p} {x x' : (C.S q).El (C.resU h A)} (a : KAcc C R h x) (r : Related (C.S q) x x') :
    KAcc C R h x' :=
  a.mono (K.refl q) x' (Related.trans (C.resEl_refl_related x) r)

/-- The codes of two related codes at a later stage are equal. -/
theorem CodeAlong.at {p q : K.P} {h : K.le q p} {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (hA : CodeAlong C h A A₁) {s : K.P} (h' : K.le s q) :
    (C.S s).CodeEq (C.resU (K.trans h' h) A) (C.resU h' A₁) :=
  (C.S s).codeEq_equiv ℓ |>.trans ((C.S s).codeEq_equiv ℓ |>.symm (C.resU_trans h h' A)) (C.resU_congr h' hA)

/-- Accessibility for a relation gives accessibility for a relation related to it along an arrow of stages. -/
theorem KAcc.along_mp {p q : K.P} {h : K.le q p} {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁} (hA : CodeAlong C h A A₁)
    (hR : RelationAlong C h R R₁) {s : K.P} {k : K.le s p} {x : (C.S s).El (C.resU k A)}
    (a : KAcc C R k x) : ∀ (h' : K.le s q) (x₁ : (C.S s).El (C.resU h' A₁)), Related (C.S s) x x₁ →
      KAcc C R₁ h' x₁ := by
  induction a with
  | intro k x _ IH =>
    intro h' x₁ rx
    refine KAcc.intro _ _ fun {t} h'' y₁ r₁ => ?_
    have e := (C.S t).codeEq_equiv ℓ |>.symm (hA.at (K.trans h'' h'))
    have ry : Related (C.S t) ((C.S t).cast e y₁) y₁ := Related.symm (Related.cast e y₁)
    exact IH h'' ((C.S t).cast e y₁)
      ((C.S t).cast ((C.S t).codeEq_equiv 0 |>.symm
        (hR (K.trans h'' h') ((C.S t).cast e y₁) (resR C k h'' x) y₁ (resR C h' h'' x₁) ry
          (resR_congr C h'' rx))) r₁)
      (K.trans h'' h') y₁ ry

/-- Accessibility for a relation related to a relation along an arrow of stages gives accessibility for it. -/
theorem KAcc.along_mpr {p q : K.P} {h : K.le q p} {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁} (hA : CodeAlong C h A A₁)
    (hR : RelationAlong C h R R₁) {s : K.P} {h' : K.le s q} {x₁ : (C.S s).El (C.resU h' A₁)}
    (a : KAcc C R₁ h' x₁) : ∀ (x : (C.S s).El (C.resU (K.trans h' h) A)), Related (C.S s) x x₁ →
      KAcc C R (K.trans h' h) x := by
  induction a with
  | intro h' x₁ _ IH =>
    intro x rx
    refine KAcc.intro _ _ fun {t} h'' y r => ?_
    have e := hA.at (K.trans h'' h')
    have ry : Related (C.S t) y ((C.S t).cast e y) := Related.cast e y
    exact IH h'' ((C.S t).cast e y)
      ((C.S t).cast (hR (K.trans h'' h') y (resR C (K.trans h' h) h'' x) ((C.S t).cast e y)
        (resR C h' h'' x₁) ry (resR_congr C h'' rx)) r)
      y ry

/-! ## The recursor -/

section Recursor

variable (F : AccFamily C) {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {R : KripkeRelation C A}
  {M : KripkeMotive C (F.acc A R) ℓ'} (g : AccStep C F R M)

/-- **The graph of the recursor of accessibility**: a value at `x` is the step at induction hypotheses whose
values are values at the predecessors. -/
inductive RecGraph : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A))
    (ax : (C.S q).El ((F.acc A R).fam h x)), (C.S q).El (M.M h x ax) → Prop where
  | intro {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)) (ax : (C.S q).El ((F.acc A R).fam h x))
      (ih : AccHyps C F R M h x) :
      (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A))
        (r : (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)))
        (ay : (C.S s).El ((F.acc A R).fam (K.trans h' h) y)),
        RecGraph (K.trans h' h) y ay (ih.f h' y r ay)) → RecGraph h x ax (g.f h x ax ih)

variable {F g}

/-- The values of the recursor at an element and at an element related to its restriction are related. -/
theorem RecGraph.nat {q : K.P} {h : K.le q p} {x : (C.S q).El (C.resU h A)}
    {ax : (C.S q).El ((F.acc A R).fam h x)} {v : (C.S q).El (M.M h x ax)} (H : RecGraph F g h x ax v) :
    ∀ {s : K.P} (h' : K.le s q) (k : K.le s p) (x' : (C.S s).El (C.resU k A))
      (ax' : (C.S s).El ((F.acc A R).fam k x')) (v' : (C.S s).El (M.M k x' ax')), RecGraph F g k x' ax' v' →
      Related (C.S s) (C.resEl h' x) x' → Related (C.S s) (C.resEl h' v) v' := by
  induction H with
  | intro h x ax ih _ IH =>
    intro s h' k x' ax' v' H' rx
    cases H' with
    | intro _ _ _ ih' hih' =>
      exact g.coh h h' x ax ih x' ax' ih' rx (fun {t} h'' y r ay r' ay' =>
        Related.trans (Related.symm (C.resEl_refl_related _))
          (IH (K.trans h'' h') y r ay (K.refl t) _ y ay' _ (hih' h'' y r' ay') (C.resEl_refl_related y)))

/-- Two values of the recursor at one element are related. -/
theorem RecGraph.unique {q : K.P} {h : K.le q p} {x : (C.S q).El (C.resU h A)}
    {ax ax' : (C.S q).El ((F.acc A R).fam h x)} {v : (C.S q).El (M.M h x ax)} {v' : (C.S q).El (M.M h x ax')}
    (H : RecGraph F g h x ax v) (H' : RecGraph F g h x ax' v') : Related (C.S q) v v' :=
  Related.trans (Related.symm (C.resEl_refl_related v))
    (H.nat (K.refl q) h x ax' v' H' (C.resEl_refl_related x))

/-- A value of the recursor is related to the step at induction hypotheses that are related to the values of the
recursor. -/
theorem RecGraph.step {q : K.P} {h : K.le q p} {x : (C.S q).El (C.resU h A)}
    {ax : (C.S q).El ((F.acc A R).fam h x)} {v : (C.S q).El (M.M h x ax)} (H : RecGraph F g h x ax v)
    (ih : AccHyps C F R M h x)
    (hih : ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A))
      (r : (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)))
      (ay : (C.S s).El ((F.acc A R).fam (K.trans h' h) y)) (w : (C.S s).El (M.M (K.trans h' h) y ay)),
      RecGraph F g (K.trans h' h) y ay w → Related (C.S s) (ih.f h' y r ay) w) :
    Related (C.S q) v (g.f h x ax ih) := by
  cases H with
  | intro _ _ _ ih₀ hih₀ =>
    exact Related.trans (Related.symm (C.resEl_refl_related _))
      (g.coh h (K.refl q) x ax ih₀ x ax ih (C.resEl_refl_related x) (fun {t} h'' y r ay r' ay' =>
        Related.trans (RecGraph.unique (hih₀ h'' y r ay) (hih₀ h'' y r ay'))
          (Related.symm (hih h'' y r' ay' _ (hih₀ h'' y r ay')))))

/-- The values of the recursors with two steps related along an arrow of stages, at related elements, are
related. -/
theorem RecGraph.along {q : K.P} (h : K.le q p) {A₁ : (C.S q).U ℓ} {R₁ : KripkeRelation C A₁}
    {M₁ : KripkeMotive C (F.acc A₁ R₁) ℓ'} {g₁ : AccStep C F R₁ M₁} (hg : AccStepAlong C F h g g₁) {s : K.P}
    {k : K.le s p} {x : (C.S s).El (C.resU k A)} {ax : (C.S s).El ((F.acc A R).fam k x)}
    {v : (C.S s).El (M.M k x ax)} (H : RecGraph F g k x ax v) :
    ∀ (h' : K.le s q) (x₁ : (C.S s).El (C.resU h' A₁)) (ax₁ : (C.S s).El ((F.acc A₁ R₁).fam h' x₁))
      (v₁ : (C.S s).El (M₁.M h' x₁ ax₁)), RecGraph F g₁ h' x₁ ax₁ v₁ → Related (C.S s) x x₁ →
      Related (C.S s) v v₁ := by
  induction H with
  | intro k x ax ih _ IH =>
    intro h' x₁ ax₁ v₁ H₁ rx
    cases H₁ with
    | intro _ _ _ ih₁ hih₁ =>
      exact hg h' x ax ih x₁ ax₁ ih₁ rx (fun {t} h'' y r ay y₁ r₁ ay₁ ry =>
        IH h'' y r ay (K.trans h'' h') y₁ ay₁ _ (hih₁ h'' y₁ r₁ ay₁) ry)

variable (F g)

/-- The values of the recursor at an element: a function of the proofs of accessibility into the graph. -/
def RecVal {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)) : Type w :=
  {f : ∀ ax : (C.S q).El ((F.acc A R).fam h x), (C.S q).El (M.M h x ax) // ∀ ax, RecGraph F g h x ax (f ax)}

/-- The induction hypotheses from values of the recursor at the predecessors. -/
def hypsOf {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A))
    (IH : ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
      (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → RecVal F g (K.trans h' h) y) :
    AccHyps C F R M h x where
  f := fun h' y r ay => (IH h' y r).1 ay
  coh := fun h' h'' y r ay y' r' ay' ry =>
    ((IH h' y r).2 ay).nat h'' _ y' ay' _ ((IH (K.trans h'' h') y' r').2 ay') ry

/-- **The recursor of accessibility**, by recursion on the proof of accessibility. -/
noncomputable def recVal {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)) (a : KAcc C R h x) :
    RecVal F g h x :=
  KAcc.rec (motive := fun {_} h x _ => RecVal F g h x)
    (fun h x _ IH => ⟨fun ax => g.f h x ax (hypsOf F g h x IH),
      fun ax => RecGraph.intro h x ax (hypsOf F g h x IH) (fun h' y r ay => (IH h' y r).2 ay)⟩) a

end Recursor

/-- **The recursor of accessibility into every level**, for a family with the inversion of accessibility whose
proofs give accessibility at the stages. The introduction rule of the family is not used. -/
noncomputable def accRecOf (F : AccFamily C)
    (toAcc : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P} (h : K.le q p)
      (x : (C.S q).El (C.resU h A)), (C.S q).El ((F.acc A R).fam h x) → KAcc C R h x) : AccRec C F where
  accRec := fun {_ _ _ _} R _ g {_} h x ax => (recVal F g h x (toAcc R h x ax)).1 ax
  accRec_res := fun {_ _ _ _} R _ g {_ _} h h' x ax x' ax' rx =>
    ((recVal F g h x (toAcc R h x ax)).2 ax).nat h' _ x' ax' _
      ((recVal F g (K.trans h' h) x' (toAcc R (K.trans h' h) x' ax')).2 ax') rx
  accRec_step := fun {_ _ _ _} R _ g {_} h x ax ih hih =>
    Related.eqv (((recVal F g h x (toAcc R h x ax)).2 ax).step ih (fun h' y r ay _ hw =>
      Related.trans (Related.of_eqv (hih h' y r ay))
        (RecGraph.unique ((recVal F g (K.trans h' h) y (toAcc R (K.trans h' h) y ay)).2 ay) hw)))
  accRec_along := fun {_ _} h {_ _ _ _ R R₁ _ _ g g₁} _ _ _ hg {_} h' x ax x₁ ax₁ rx =>
    RecGraph.along h hg ((recVal F g (K.trans h' h) x (toAcc R (K.trans h' h) x ax)).2 ax) h' x₁ ax₁ _
      ((recVal F g₁ h' x₁ (toAcc R₁ h' x₁ ax₁)).2 ax₁) rx

/-- **The recursor of accessibility into every level**, for a former of accessibility whose proofs give
accessibility at the stages. -/
noncomputable def fullAccOf (F : AccFormer C)
    (toAcc : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P} (h : K.le q p)
      (x : (C.S q).El (C.resU h A)), (C.S q).El ((F.acc A R).fam h x) → KAcc C R h x) : FullAcc C :=
  FullAcc.ofRec F (accRecOf F.toAccFamily toAcc)

end Generic

/-! ## The presheaf model -/

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-- The element of the code of a sieve that contains its stage. -/
def sieveEl {p : K.P} {S : Sieve K p} (hS : S.1 p (K.refl p)) : El₁ (sieveCode S) :=
  ⟨⟨PUnit.unit, (propCode_rel _ _).mpr hS⟩⟩

/-- A sieve whose code has an element contains its stage. -/
theorem sieveEl_proof {p : K.P} {S : Sieve K p} (x : El₁ (sieveCode S)) : S.1 p (K.refl p) :=
  (propCode_rel _ _).mp x.down.2

section Acc

variable {p : K.P} {ℓ : Nat} {A : ((presheafCore K).S p).U ℓ} (R : KripkeRelation (presheafCore K) A)

/-- **The sieve of accessibility**: the stages where the restriction of the element is accessible. -/
def accSieve {q : K.P} (h : K.le q p) (x : ((presheafCore K).S q).El ((presheafCore K).resU h A)) :
    Sieve K q :=
  ⟨fun _ h' => KAcc (presheafCore K) R (K.trans h' h) (resR (presheafCore K) h h' x),
    fun _ _ h₁ h₂ a => a.mono h₂ _ (resEl_resR (presheafCore K) h h₁ h₂ x)⟩

/-- **The family of the propositions of accessibility.** -/
def accFam : KripkeFamily (presheafCore K) A 0 where
  fam := fun h x => accSieve R h x
  resp := fun {_} h {x y} r =>
    (sieveCode_rel (K.refl _) (accSieve R h x) (accSieve R h y)).mpr fun _ h' =>
      ⟨fun a => a.of_related (resR_congr (presheafCore K) h' (Related.of_eqv r)),
        fun a => a.of_related (resR_congr (presheafCore K) h' (Related.symm (Related.of_eqv r)))⟩
  nat := fun {_ s} h h' x =>
    (sieveCode_rel (K.refl s) (Sieve.res h' (accSieve R h x))
      (accSieve R (K.trans h' h) (resR (presheafCore K) h h' x))).mpr fun _ h'' =>
      ⟨fun a => a.of_related (Related.symm (resR_resR (presheafCore K) h h' h'' x)),
        fun a => a.of_related (resR_resR (presheafCore K) h h' h'' x)⟩

/-- An element of the proposition of accessibility gives accessibility. -/
theorem accOfEl {q : K.P} (h : K.le q p) (x : ((presheafCore K).S q).El ((presheafCore K).resU h A))
    (e : ((presheafCore K).S q).El ((accFam R).fam h x)) : KAcc (presheafCore K) R h x :=
  KAcc.of_related (sieveEl_proof (S := accSieve R h x) e) (resR_refl (presheafCore K) h x)

/-- Accessibility gives an element of the proposition of accessibility. -/
def elOfAcc {q : K.P} (h : K.le q p) (x : ((presheafCore K).S q).El ((presheafCore K).resU h A))
    (a : KAcc (presheafCore K) R h x) : ((presheafCore K).S q).El ((accFam R).fam h x) :=
  sieveEl (S := accSieve R h x) (a.mono (K.refl q) _ (Related.cast _ _))

end Acc

end PresheafModel

open PresheafModel

/-- **Accessibility as a proposition in the presheaf model**: the sieve of the stages where the restriction of the
element is accessible. -/
noncomputable def presheafAccFormer (K : BasePreorder.{u + 1}) : AccFormer (presheafCore K) where
  acc := fun _ R => accFam R
  intro := fun {_ _ _} R {_} h x H => elOfAcc R h x (KAcc.intro h x fun h' y r => accOfEl R _ y (H h' y r))
  inv := fun {_ _ _} R {_} h x e {_} h' y r => elOfAcc R _ y ((accOfEl R h x e).inv h' y r)
  acc_along := fun {_ _} h {_ _ _ R R₁} hA hR {s} h' y y₁ ry =>
    (sieveCode_rel (K.refl s) (accSieve R (K.trans h' h) y) (accSieve R₁ h' y₁)).mpr fun _ h'' =>
      ⟨fun a => KAcc.along_mp hA hR a (K.trans h'' h') _ (resR_congr (presheafCore K) h'' ry),
        fun a => KAcc.along_mpr hA hR a _ (resR_congr (presheafCore K) h'' ry)⟩

/-- **Accessibility of the presheaf model with the recursor into every level.** -/
noncomputable def presheafAcc (K : BasePreorder.{u + 1}) : FullAcc (presheafCore K) :=
  fullAccOf (presheafAccFormer K) (fun {_ _ _} R {_} h x e => accOfEl R h x e)

end SheafModel
