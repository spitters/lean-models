/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullModelLemmas

/-!
# Transport of Kripke data to a later stage, over a code equal to the restriction

For `h : q ≤ p`, a code `A` at `p` and a code `A₁` at `q` with `cA : CodeAlong C h A A₁` (the restriction of `A` is equal
to `A₁`), the data over `A` at `p` give data over `A₁` at `q`:

* `pullEl`: an element of a restriction of `A₁` as an element of the restriction of `A`;
* `KripkeFamily.pull` with `KripkeFamily.pull_along`, and `KripkeFamily.pull_at`;
* `KripkeFunction.pull` with `KripkeFunction.pull_along`;
* `KripkeSection.pull` with `KripkeSection.pull_along`;
* `StepSection.pull` with `StepSection.pull_along`.

`KripkeFamily.res` and `KripkeFunction.res` are the case `A₁ := C.resU h A`.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}}

section Pull

variable (C : KripkeCore.{v, w} K)

/-- The restriction of `A₁` to a later stage is the restriction of `A`. -/
theorem pullEq {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (cA : CodeAlong C h A A₁) {s : K.P} (h' : K.le s q) :
    (C.S s).CodeEq (C.resU h' A₁) (C.resU (K.trans h' h) A) :=
  ((C.S s).codeEq_equiv _).trans (((C.S s).codeEq_equiv _).symm (C.resU_congr h' cA)) (C.resU_trans h h' A)

/-- An element of a restriction of `A₁` as an element of the restriction of `A`. -/
def pullEl {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (cA : CodeAlong C h A A₁) {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU h' A₁)) :
    (C.S s).El (C.resU (K.trans h' h) A) :=
  (C.S s).cast (pullEq C h cA h') y

theorem pullEl_related {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (cA : CodeAlong C h A A₁) {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU h' A₁)) :
    Related (C.S s) y (pullEl C h cA h' y) :=
  Related.cast _ _

/-- The transported element of a restriction is the restriction of the transported element, up to the relation. -/
theorem pullEl_res {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (cA : CodeAlong C h A A₁) {s t : K.P} (h' : K.le s q) (h'' : K.le t s) (y : (C.S s).El (C.resU h' A₁))
    (y' : (C.S t).El (C.resU (K.trans h'' h') A₁)) (r : Related (C.S t) (C.resEl h'' y) y') :
    Related (C.S t) (C.resEl h'' (pullEl C h cA h' y)) (pullEl C h cA (K.trans h'' h') y') :=
  Related.trans (C.resEl_related h'' (Related.symm (pullEl_related C h cA h' y)))
    (Related.trans r (pullEl_related C h cA (K.trans h'' h') y'))

/-- The restriction of an element seen at its stage is the restricted element seen at the later stage. -/
theorem resR_atR_related {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (y : (C.S p).El A) (y₁ : (C.S q).El A₁) (r : Related (C.S q) (C.resEl h y) y₁) :
    Related (C.S q) (resR C (K.refl p) h (atR C y)) (atR C y₁) :=
  Related.trans (Related.symm (Related.cast _ _))
    (Related.trans (C.resEl_related h (Related.symm (Related.cast _ _))) (Related.trans r (Related.cast _ _)))

end Pull

variable {C : KripkeCore.{v, w} K}

/-! ## Families -/

/-- **The transport of a Kripke family** to a later stage, over a code equal to the restriction. -/
def KripkeFamily.pull {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} (B : KripkeFamily C A ℓ')
    (h : K.le q p) (cA : CodeAlong C h A A₁) : KripkeFamily C A₁ ℓ' where
  fam h' y := B.fam (K.trans h' h) (pullEl C h cA h' y)
  resp := fun {_} _ {_ _} r => B.resp _ ((C.S _).cast_eqv _ r)
  nat h' h'' y := by
    refine (C.S _).codeEq_equiv _ |>.trans (B.nat (K.trans h' h) h'' _) (B.resp_related _ _ ?_)
    exact Related.trans (Related.symm (Related.cast _ _))
      (pullEl_res C h cA h' h'' y _ (Related.cast _ _))

theorem KripkeFamily.pull_along {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (B : KripkeFamily C A ℓ') (h : K.le q p) (cA : CodeAlong C h A A₁) : FamilyAlong C h B (B.pull h cA) :=
  fun h' _ y₁ r => B.resp_related _ _ (Related.trans r (pullEl_related C h cA h' y₁))

/-- The restriction of the value of a family at an element is the value of the transported family at every element
related to the restriction. -/
theorem KripkeFamily.pull_at {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (B : KripkeFamily C A ℓ') (h : K.le q p) (cA : CodeAlong C h A A₁) (a : (C.S p).El A) (a₁ : (C.S q).El A₁)
    (r : Related (C.S q) (C.resEl h a) a₁) : (C.S q).CodeEq (C.resU h (B.at a)) ((B.pull h cA).at a₁) :=
  B.res_related (K.refl p) h (atR C a) (pullEl C h cA (K.refl q) (atR C a₁))
    (Related.trans (C.resEl_related h (Related.symm (Related.cast _ _)))
      (Related.trans r (Related.trans (Related.cast _ _) (pullEl_related C h cA (K.refl q) _))))

/-! ## Functions -/

/-- **The transport of a Kripke dependent function** to a later stage, over the transported family. -/
def KripkeFunction.pull {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'}
    (f : KripkeFunction C A B) (h : K.le q p) (cA : CodeAlong C h A A₁) : KripkeFunction C A₁ (B.pull h cA) where
  f := fun {_} h' y => f.f (K.trans h' h) (pullEl C h cA h' y)
  resp := fun {_} h' {_ _} r => f.resp (K.trans h' h) ((C.S _).cast_eqv _ r)
  nat := fun {_ _} h' h'' y => Related.hEqv (Related.trans ⟨_, f.nat (K.trans h' h) h'' _⟩ ⟨_, f.resp _
    (Related.eqv (Related.trans (Related.symm (Related.cast _ _))
      (pullEl_res C h cA h' h'' y _ (Related.cast _ _))))⟩) _

theorem KripkeFunction.pull_along {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {B : KripkeFamily C A ℓ'} (f : KripkeFunction C A B) (h : K.le q p) (cA : CodeAlong C h A A₁) :
    FunctionAlong C h f (f.pull h cA) :=
  fun h' _ y₁ r => ⟨_, f.resp _ (Related.eqv (Related.trans r (pullEl_related C h cA h' y₁)))⟩

/-! ## Sections -/

/-- A section has related values at related elements of one stage. -/
theorem KripkeSection.related {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ}
    {T : ∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).U ℓ'} (g : KripkeSection C A T) {q : K.P}
    (h : K.le q p) (y y' : (C.S q).El (C.resU h A)) (r : Related (C.S q) y y') :
    Related (C.S q) (g.f h y) (g.f h y') :=
  Related.trans (Related.symm (C.resEl_refl_related (g.f h y)))
    (g.coh h (K.refl q) y y' (Related.trans (C.resEl_refl_related y) r))

/-- **The transport of a section** to a later stage, into a family of codes equal to the transported one. -/
def KripkeSection.pull {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {T : ∀ {s : K.P} (h : K.le s p), (C.S s).El (C.resU h A) → (C.S s).U ℓ'}
    (g : KripkeSection C A T) (h : K.le q p) (cA : CodeAlong C h A A₁)
    (T₁ : ∀ {s : K.P} (h : K.le s q), (C.S s).El (C.resU h A₁) → (C.S s).U ℓ')
    (hT : ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU h' A₁)),
      (C.S s).CodeEq (T (K.trans h' h) (pullEl C h cA h' y)) (T₁ h' y)) : KripkeSection C A₁ T₁ where
  f := fun {_} h' y => (C.S _).cast (hT h' y) (g.f (K.trans h' h) (pullEl C h cA h' y))
  coh := fun {_ _} h' h'' y y' r =>
    Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _)))
      (Related.trans (g.coh (K.trans h' h) h'' (pullEl C h cA h' y) (pullEl C h cA (K.trans h'' h') y')
        (pullEl_res C h cA h' h'' y y' r)) (Related.cast _ _))

/-- The value of the transported section is the value of the section at the transported element. -/
theorem KripkeSection.pull_f_related {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {T : ∀ {s : K.P} (h : K.le s p), (C.S s).El (C.resU h A) → (C.S s).U ℓ'}
    (g : KripkeSection C A T) (h : K.le q p) (cA : CodeAlong C h A A₁)
    (T₁ : ∀ {s : K.P} (h : K.le s q), (C.S s).El (C.resU h A₁) → (C.S s).U ℓ')
    (hT : ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU h' A₁)),
      (C.S s).CodeEq (T (K.trans h' h) (pullEl C h cA h' y)) (T₁ h' y)) {s : K.P} (h' : K.le s q)
    (y : (C.S s).El (C.resU h' A₁)) :
    Related (C.S s) (g.f (K.trans h' h) (pullEl C h cA h' y)) ((g.pull h cA T₁ hT).f h' y) :=
  Related.cast _ _

theorem KripkeSection.pull_along {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {T : ∀ {s : K.P} (h : K.le s p), (C.S s).El (C.resU h A) → (C.S s).U ℓ'}
    (g : KripkeSection C A T) (h : K.le q p) (cA : CodeAlong C h A A₁)
    (T₁ : ∀ {s : K.P} (h : K.le s q), (C.S s).El (C.resU h A₁) → (C.S s).U ℓ')
    (hT : ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU h' A₁)),
      (C.S s).CodeEq (T (K.trans h' h) (pullEl C h cA h' y)) (T₁ h' y)) :
    SectionAlong C h g (g.pull h cA T₁ hT) :=
  fun h' y y₁ r => Related.trans
    (g.related (K.trans h' h) y (pullEl C h cA h' y₁) (Related.trans r (pullEl_related C h cA h' y₁)))
    (g.pull_f_related h cA T₁ hT h' y₁)

/-! ## Steps of a recursion -/

/-- A step has related values at related arguments of one stage. -/
theorem StepSection.related {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {M : KripkeFamily C A ℓ'}
    {suc : KripkeFunction C A (constFamily C A A)} (t : StepSection C M suc) {q : K.P} (h : K.le q p)
    (n n' : (C.S q).El (C.resU h A)) (m : (C.S q).El (M.fam h n)) (m' : (C.S q).El (M.fam h n'))
    (rn : Related (C.S q) n n') (rm : Related (C.S q) m m') : Related (C.S q) (t.f h n m) (t.f h n' m') :=
  Related.trans (Related.symm (C.resEl_refl_related (t.f h n m)))
    (t.coh h (K.refl q) n m n' m' (Related.trans (C.resEl_refl_related n) rn)
      (Related.trans (C.resEl_refl_related m) rm))

/-- The value of the transported motive at a successor. -/
theorem StepSection.pullEq {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (M : KripkeFamily C A ℓ') {suc : KripkeFunction C A (constFamily C A A)}
    (h : K.le q p) (cA : CodeAlong C h A A₁) {suc₁ : KripkeFunction C A₁ (constFamily C A₁ A₁)}
    (hs : FunctionAlong C h suc suc₁) {s : K.P} (h' : K.le s q) (k : (C.S s).El (C.resU h' A₁)) :
    (C.S s).CodeEq (M.fam (K.trans h' h) (suc.f (K.trans h' h) (pullEl C h cA h' k)))
      ((M.pull h cA).fam h' (suc₁.f h' k)) :=
  M.resp_related _ _ (Related.trans (hs h' (pullEl C h cA h' k) k (Related.symm (pullEl_related C h cA h' k)))
    (pullEl_related C h cA h' (suc₁.f h' k)))

/-- **The transport of the step of a recursion** to a later stage, over the transported motive and a successor
that is the restriction of the successor. -/
def StepSection.pull {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {M : KripkeFamily C A ℓ'} {suc : KripkeFunction C A (constFamily C A A)} (t : StepSection C M suc)
    (h : K.le q p) (cA : CodeAlong C h A A₁) (suc₁ : KripkeFunction C A₁ (constFamily C A₁ A₁))
    (hs : FunctionAlong C h suc suc₁) : StepSection C (M.pull h cA) suc₁ where
  f := fun {_} h' k y => (C.S _).cast (StepSection.pullEq M h cA hs h' k)
    (t.f (K.trans h' h) (pullEl C h cA h' k) y)
  coh := fun {_ _} h' h'' k y k' y' rk ry =>
    Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _)))
      (Related.trans (t.coh (K.trans h' h) h'' (pullEl C h cA h' k) y (pullEl C h cA (K.trans h'' h') k') y'
        (pullEl_res C h cA h' h'' k k' rk) ry) (Related.cast _ _))

/-- The value of the transported step is the value of the step at the transported element. -/
theorem StepSection.pull_f_related {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {M : KripkeFamily C A ℓ'} {suc : KripkeFunction C A (constFamily C A A)} (t : StepSection C M suc)
    (h : K.le q p) (cA : CodeAlong C h A A₁) (suc₁ : KripkeFunction C A₁ (constFamily C A₁ A₁))
    (hs : FunctionAlong C h suc suc₁) {s : K.P} (h' : K.le s q) (k : (C.S s).El (C.resU h' A₁))
    (y : (C.S s).El ((M.pull h cA).fam h' k)) :
    Related (C.S s) (t.f (K.trans h' h) (pullEl C h cA h' k) y) ((t.pull h cA suc₁ hs).f h' k y) :=
  Related.cast _ _

theorem StepSection.pull_along {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {M : KripkeFamily C A ℓ'} {suc : KripkeFunction C A (constFamily C A A)} (t : StepSection C M suc)
    (h : K.le q p) (cA : CodeAlong C h A A₁) (suc₁ : KripkeFunction C A₁ (constFamily C A₁ A₁))
    (hs : FunctionAlong C h suc suc₁) : StepAlong C h t (t.pull h cA suc₁ hs) :=
  fun h' k y k₁ y₁ rk ry => Related.trans
    (t.related (K.trans h' h) k (pullEl C h cA h' k₁) y y₁
      (Related.trans rk (pullEl_related C h cA h' k₁)) ry)
    (t.pull_f_related h cA suc₁ hs h' k₁ y₁)

end SheafModel
