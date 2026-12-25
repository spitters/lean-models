/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.KripkeFunction

/-!
# The class of full models

A *full model* over a preorder `K` is a `KripkeCore` (a setoid model at every stage, with restriction) that has every type
former of Lean: universes that are types, `Π` at all levels (impredicative into the propositions), `Σ`, sums, unit types,
equality, the natural numbers, quotients, indexed W-types and accessibility, each with its recursor into every level. Every
law is stated up to the relations of the core (`SetoidCore.Eqv`, `SetoidCore.CodeEq`, `Related`), never with `=`.

The statements follow one pattern.

* An operation is defined at a stage `p` on data at `p`. Data that binds a variable is given at every later stage: a
  `KripkeFamily` of codes, a `KripkeFunction`, or one of the records below (`KripkeSection`, `KripkeRelation`,
  `KripkeMotive`, `WSig`).
* Each operation has one clause `…_along`: for `h : q ≤ p`, if the arguments at `q` are the restrictions of the arguments at
  `p` up to the relations (`CodeAlong`, `ElAlong`, `FamilyAlong`, `FunctionAlong`, …), then so are the values. For `h` the
  identity this is the congruence of the operation, and for restricted arguments it is its naturality.
* The computation rules are stated with `Eqv` when both sides have one code, and with `Related` otherwise.
* The level of a former is given by an equation (`ℓ'' = imax ℓ ℓ'`), so that an instance can analyse the level.

`FullModelCore Goal K n` has `n` universes that are elements of the next level (`FullUniv`); the levels themselves are all
natural numbers. `FullModel` adds the elimination of accessibility into every level (`FullAcc`), which the models of
sheaves do not have. `Goal` is the proposition that related numerals of different value prove (`FullNat.num_inj`); for
`Goal := False` the model is not degenerate.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}}

/-! ## Relations along an arrow of stages -/

section Along

variable (C : KripkeCore.{v, w} K)

/-- The code `A₁` at `q` is the restriction of the code `A` at `p`, up to the equality of codes. -/
def CodeAlong {p q : K.P} (h : K.le q p) {ℓ : Nat} (A : (C.S p).U ℓ) (A₁ : (C.S q).U ℓ) : Prop :=
  (C.S q).CodeEq (C.resU h A) A₁

/-- The element `x₁` at `q` is the restriction of the element `x` at `p`, up to the relation. -/
def ElAlong {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (x : (C.S p).El A) (x₁ : (C.S q).El A₁) : Prop :=
  Related (C.S q) (C.resEl h x) x₁

/-- The family `B₁` at `q` is the restriction of the family `B` at `p`: equal codes at related elements. -/
def FamilyAlong {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (B : KripkeFamily C A ℓ') (B₁ : KripkeFamily C A₁ ℓ') : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)) (y₁ : (C.S s).El (C.resU h' A₁)),
    Related (C.S s) y y₁ → (C.S s).CodeEq (B.fam (K.trans h' h) y) (B₁.fam h' y₁)

/-- The function `f₁` at `q` is the restriction of the function `f` at `p`: related values at related elements. -/
def FunctionAlong {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'} (f : KripkeFunction C A B)
    (f₁ : KripkeFunction C A₁ B₁) : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)) (y₁ : (C.S s).El (C.resU h' A₁)),
    Related (C.S s) y y₁ → Related (C.S s) (f.f (K.trans h' h) y) (f₁.f h' y₁)

/-- **A section of a family of codes that need not be a `KripkeFamily`**: a value at every later stage, natural
along restriction up to the relation. The branches of the recursors are sections of this kind. -/
structure KripkeSection {p : K.P} {ℓ ℓ' : Nat} (A : (C.S p).U ℓ)
    (T : ∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).U ℓ') : Type (max v w) where
  f : ∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)), (C.S q).El (T h y)
  coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : (C.S q).El (C.resU h A))
    (y' : (C.S s).El (C.resU (K.trans h' h) A)), Related (C.S s) (C.resEl h' y) y' →
    Related (C.S s) (C.resEl h' (f h y)) (f (K.trans h' h) y')

/-- The section `f₁` at `q` is the restriction of the section `f` at `p`. -/
def SectionAlong {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {T : ∀ {s : K.P} (h : K.le s p), (C.S s).El (C.resU h A) → (C.S s).U ℓ'}
    {T₁ : ∀ {s : K.P} (h : K.le s q), (C.S s).El (C.resU h A₁) → (C.S s).U ℓ'}
    (f : KripkeSection C A T) (f₁ : KripkeSection C A₁ T₁) : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)) (y₁ : (C.S s).El (C.resU h' A₁)),
    Related (C.S s) y y₁ → Related (C.S s) (f.f (K.trans h' h) y) (f₁.f h' y₁)

/-- **A relation on a code with values in the propositions**, at every later stage. -/
structure KripkeRelation {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) : Type (max v w) where
  rel : ∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h A) → (C.S q).U 0
  coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (x y : (C.S q).El (C.resU h A))
    (x' y' : (C.S s).El (C.resU (K.trans h' h) A)), Related (C.S s) (C.resEl h' x) x' →
    Related (C.S s) (C.resEl h' y) y' → (C.S s).CodeEq (C.resU h' (rel h x y)) (rel (K.trans h' h) x' y')

/-- The relation `R₁` at `q` is the restriction of the relation `R` at `p`. -/
def RelationAlong {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    (R : KripkeRelation C A) (R₁ : KripkeRelation C A₁) : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (x y : (C.S s).El (C.resU (K.trans h' h) A))
    (x₁ y₁ : (C.S s).El (C.resU h' A₁)), Related (C.S s) x x₁ → Related (C.S s) y y₁ →
    (C.S s).CodeEq (R.rel (K.trans h' h) x y) (R₁.rel h' x₁ y₁)

/-- **A motive over a family**: a code for every element of the family at every later stage. -/
structure KripkeMotive {p : K.P} {ℓ ℓ₀ : Nat} {A : (C.S p).U ℓ} (F : KripkeFamily C A ℓ₀) (ℓ' : Nat) :
    Type (max v w) where
  M : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h A)), (C.S q).El (F.fam h i) → (C.S q).U ℓ'
  coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h A))
    (x : (C.S q).El (F.fam h i)) (i' : (C.S s).El (C.resU (K.trans h' h) A))
    (x' : (C.S s).El (F.fam (K.trans h' h) i')), Related (C.S s) (C.resEl h' i) i' →
    Related (C.S s) (C.resEl h' x) x' → (C.S s).CodeEq (C.resU h' (M h i x)) (M (K.trans h' h) i' x')

/-- The motive `M₁` at `q` is the restriction of the motive `M` at `p`. -/
def MotiveAlong {p q : K.P} (h : K.le q p) {ℓ ℓ₀ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {F : KripkeFamily C A ℓ₀} {F₁ : KripkeFamily C A₁ ℓ₀} (M : KripkeMotive C F ℓ')
    (M₁ : KripkeMotive C F₁ ℓ') : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (i : (C.S s).El (C.resU (K.trans h' h) A)) (x : (C.S s).El (F.fam (K.trans h' h) i))
    (i₁ : (C.S s).El (C.resU h' A₁)) (x₁ : (C.S s).El (F₁.fam h' i₁)), Related (C.S s) i i₁ →
    Related (C.S s) x x₁ → (C.S s).CodeEq (M.M (K.trans h' h) i x) (M₁.M h' i₁ x₁)

end Along

/-! ## Universes -/

/-- **`n` universes**: the level `ℓ < n` is a code of level `ℓ + 1` whose elements are the codes of level `ℓ`, with
the equality of codes as relation. -/
structure FullUniv (C : KripkeCore.{v, w} K) (n : Nat) : Type (max v w) where
  univ : (p : K.P) → (ℓ : Nat) → ℓ < n → (C.S p).U (ℓ + 1)
  univIn : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n), (C.S p).U ℓ → (C.S p).El (univ p ℓ h)
  univOut : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n), (C.S p).El (univ p ℓ h) → (C.S p).U ℓ
  univOut_in : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n) (A : (C.S p).U ℓ), (C.S p).CodeEq (univOut h (univIn h A)) A
  /-- The relation of the universe is the equality of codes. -/
  univ_eqv : ∀ {p : K.P} {ℓ : Nat} (h : ℓ < n) (x y : (C.S p).El (univ p ℓ h)),
    (C.S p).Eqv (univ p ℓ h) x y ↔ (C.S p).CodeEq (univOut h x) (univOut h y)
  univ_along : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ < n), CodeAlong C hq (univ p ℓ h) (univ q ℓ h)
  univOut_along : ∀ {p q : K.P} (hq : K.le q p) {ℓ : Nat} (h : ℓ < n) (a : (C.S p).El (univ p ℓ h))
    (a₁ : (C.S q).El (univ q ℓ h)), ElAlong C hq a a₁ → CodeAlong C hq (univOut h a) (univOut h a₁)

/-! ## Dependent products -/

/-- **`Π` from every level into every level**, of level `imax ℓ ℓ'`: into the propositions it is a proposition. -/
structure FullPi (C : KripkeCore.{v, w} K) : Type (max v w) where
  pi : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat}, ℓ'' = TypeTheory.imax ℓ ℓ' → (A : (C.S p).U ℓ) → KripkeFamily C A ℓ' →
    (C.S p).U ℓ''
  lam : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'},
    KripkeFunction C A B → (C.S p).El (pi e A B)
  app : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'},
    (C.S p).El (pi e A B) → KripkeFunction C A B
  pi_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ →
    FamilyAlong C h B B₁ → CodeAlong C h (pi e A B) (pi e A₁ B₁)
  app_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ →
    FamilyAlong C h B B₁ → ∀ (F : (C.S p).El (pi e A B)) (F₁ : (C.S q).El (pi e A₁ B₁)), ElAlong C h F F₁ →
    FunctionAlong C h (app e F) (app e F₁)
  /-- Related functions over equal domains have related values, with no hypothesis on the codomains. Two
  applications whose written codomains differ are compared by this clause. It does not follow from the other
  clauses when the codomain is not a proposition. -/
  app_related : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A A₁ : (C.S p).U ℓ}
    {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'} (F : (C.S p).El (pi e A B))
    (F₁ : (C.S p).El (pi e A₁ B₁)), (C.S p).CodeEq A A₁ → Related (C.S p) F F₁ →
    ∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)) (y₁ : (C.S q).El (C.resU h A₁)),
      Related (C.S q) y y₁ → Related (C.S q) ((app e F).f h y) ((app e F₁).f h y₁)
  /-- `β`. -/
  beta : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (f : KripkeFunction C A B) {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)),
    (C.S q).Eqv _ ((app e (lam e f)).f h y) (f.f h y)
  /-- Extensionality of functions; with `beta` it gives `η`. -/
  ext : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = TypeTheory.imax ℓ ℓ') {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (F G : (C.S p).El (pi e A B)),
    (∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)), (C.S q).Eqv _ ((app e F).f h y) ((app e G).f h y)) →
    (C.S p).Eqv _ F G

/-! ## Dependent sums -/

/-- **`Σ`** (Lean's `PSigma`), of level `max 1 (max ℓ ℓ')`, with `η`. -/
structure FullSig (C : KripkeCore.{v, w} K) : Type (max v w) where
  sig : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat}, ℓ'' = max 1 (max ℓ ℓ') → (A : (C.S p).U ℓ) → KripkeFamily C A ℓ' →
    (C.S p).U ℓ''
  pair : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (a : (C.S p).El A), (C.S p).El (B.at a) → (C.S p).El (sig e A B)
  fst : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'},
    (C.S p).El (sig e A B) → (C.S p).El A
  snd : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (x : (C.S p).El (sig e A B)), (C.S p).El (B.at (fst e x))
  sig_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ →
    FamilyAlong C h B B₁ → CodeAlong C h (sig e A B) (sig e A₁ B₁)
  pair_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ →
    FamilyAlong C h B B₁ → ∀ (a : (C.S p).El A) (b : (C.S p).El (B.at a)) (a₁ : (C.S q).El A₁)
      (b₁ : (C.S q).El (B₁.at a₁)), ElAlong C h a a₁ → ElAlong C h b b₁ →
    ElAlong C h (pair e a b) (pair e a₁ b₁)
  fst_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ →
    FamilyAlong C h B B₁ → ∀ (x : (C.S p).El (sig e A B)) (x₁ : (C.S q).El (sig e A₁ B₁)), ElAlong C h x x₁ →
    ElAlong C h (fst e x) (fst e x₁)
  snd_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {B : KripkeFamily C A ℓ'} {B₁ : KripkeFamily C A₁ ℓ'}, CodeAlong C h A A₁ →
    FamilyAlong C h B B₁ → ∀ (x : (C.S p).El (sig e A B)) (x₁ : (C.S q).El (sig e A₁ B₁)), ElAlong C h x x₁ →
    ElAlong C h (snd e x) (snd e x₁)
  fst_pair : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (a : (C.S p).El A) (b : (C.S p).El (B.at a)), (C.S p).Eqv A (fst e (pair e a b)) a
  snd_pair : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (a : (C.S p).El A) (b : (C.S p).El (B.at a)), Related (C.S p) (snd e (pair e a b)) b
  /-- `η`. -/
  pair_eta : ∀ {p : K.P} {ℓ ℓ' ℓ'' : Nat} (e : ℓ'' = max 1 (max ℓ ℓ')) {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (x : (C.S p).El (sig e A B)), (C.S p).Eqv _ (pair e (fst e x) (snd e x)) x

/-! ## Sums and unit types -/

/-- **Binary sums** in every positive level, with the case analysis into every level. The injections are given at
every later stage. -/
structure FullSum (C : KripkeCore.{v, w} K) : Type (max v w) where
  sum : ∀ {p : K.P} {ℓ : Nat}, 1 ≤ ℓ → (C.S p).U ℓ → (C.S p).U ℓ → (C.S p).U ℓ
  inl : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), KripkeFunction C A (constFamily C A (sum hℓ A B))
  inr : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), KripkeFunction C B (constFamily C B (sum hℓ A B))
  sum_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → CodeAlong C h (sum hℓ A B) (sum hℓ A₁ B₁)
  inl_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → FunctionAlong C h (inl hℓ A B) (inl hℓ A₁ B₁)
  inr_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → FunctionAlong C h (inr hℓ A B) (inr hℓ A₁ B₁)
  /-- The case analysis, with a motive over the sum. -/
  sumRec : ∀ {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} (M : KripkeFamily C (sum hℓ A B) ℓ'),
    KripkeSection C A (fun h a => M.fam h ((inl hℓ A B).f h a)) →
    KripkeSection C B (fun h b => M.fam h ((inr hℓ A B).f h b)) → KripkeFunction C (sum hℓ A B) M
  sumRec_inl : ∀ {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} (M : KripkeFamily C (sum hℓ A B) ℓ')
    (l : KripkeSection C A (fun h a => M.fam h ((inl hℓ A B).f h a)))
    (r : KripkeSection C B (fun h b => M.fam h ((inr hℓ A B).f h b))) {q : K.P} (h : K.le q p)
    (a : (C.S q).El (C.resU h A)),
    (C.S q).Eqv _ ((sumRec hℓ M l r).f h ((inl hℓ A B).f h a)) (l.f h a)
  sumRec_inr : ∀ {p : K.P} {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} (M : KripkeFamily C (sum hℓ A B) ℓ')
    (l : KripkeSection C A (fun h a => M.fam h ((inl hℓ A B).f h a)))
    (r : KripkeSection C B (fun h b => M.fam h ((inr hℓ A B).f h b))) {q : K.P} (h : K.le q p)
    (b : (C.S q).El (C.resU h B)),
    (C.S q).Eqv _ ((sumRec hℓ M l r).f h ((inr hℓ A B).f h b)) (r.f h b)
  sumRec_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ}
    {M : KripkeFamily C (sum hℓ A B) ℓ'} {M₁ : KripkeFamily C (sum hℓ A₁ B₁) ℓ'}
    {l : KripkeSection C A (fun h a => M.fam h ((inl hℓ A B).f h a))}
    {r : KripkeSection C B (fun h b => M.fam h ((inr hℓ A B).f h b))}
    {l₁ : KripkeSection C A₁ (fun h a => M₁.fam h ((inl hℓ A₁ B₁).f h a))}
    {r₁ : KripkeSection C B₁ (fun h b => M₁.fam h ((inr hℓ A₁ B₁).f h b))},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → FamilyAlong C h M M₁ → SectionAlong C h l l₁ →
    SectionAlong C h r r₁ → FunctionAlong C h (sumRec hℓ M l r) (sumRec hℓ M₁ l₁ r₁)

/-- **The unit type** in every positive level (Lean's `PUnit`), with `η`. -/
structure FullUnit (C : KripkeCore.{v, w} K) : Type (max v w) where
  unit : (p : K.P) → {ℓ : Nat} → 1 ≤ ℓ → (C.S p).U ℓ
  star : (p : K.P) → {ℓ : Nat} → (hℓ : 1 ≤ ℓ) → (C.S p).El (unit p hℓ)
  unit_eqv : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (x y : (C.S p).El (unit p hℓ)), (C.S p).Eqv _ x y
  unit_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ), CodeAlong C h (unit p hℓ) (unit q hℓ)

/-! ## Equality -/

/-- **Equality** of two elements of a code, a proposition; an element of it is a proof that the two elements are
related. The recursor of equality is the cast along the equal values of the motive. -/
structure FullEq (C : KripkeCore.{v, w} K) : Type (max v w) where
  eq : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), (C.S p).El A → (C.S p).El A → (C.S p).U 0
  eq_intro : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {x y : (C.S p).El A}, (C.S p).Eqv A x y →
    (C.S p).El (eq A x y)
  eq_elim : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} {x y : (C.S p).El A}, (C.S p).El (eq A x y) →
    (C.S p).Eqv A x y
  eq_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {x y : (C.S p).El A}
    {x₁ y₁ : (C.S q).El A₁}, ElAlong C h x x₁ → ElAlong C h y y₁ → CodeAlong C h (eq A x y) (eq A₁ x₁ y₁)

/-! ## The natural numbers -/

/-- **The step of a recursion** over a code with a successor: a value at the successor from a value, at every later
stage. -/
structure StepSection (C : KripkeCore.{v, w} K) {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ}
    (M : KripkeFamily C A ℓ') (suc : KripkeFunction C A (constFamily C A A)) : Type (max v w) where
  f : ∀ {q : K.P} (h : K.le q p) (n : (C.S q).El (C.resU h A)), (C.S q).El (M.fam h n) →
    (C.S q).El (M.fam h (suc.f h n))
  coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (n : (C.S q).El (C.resU h A)) (m : (C.S q).El (M.fam h n))
    (n' : (C.S s).El (C.resU (K.trans h' h) A)) (m' : (C.S s).El (M.fam (K.trans h' h) n')),
    Related (C.S s) (C.resEl h' n) n' → Related (C.S s) (C.resEl h' m) m' →
    Related (C.S s) (C.resEl h' (f h n m)) (f (K.trans h' h) n' m')

/-- The step `t₁` at `q` is the restriction of the step `t` at `p`. -/
def StepAlong (C : KripkeCore.{v, w} K) {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (C.S p).U ℓ}
    {A₁ : (C.S q).U ℓ} {M : KripkeFamily C A ℓ'} {M₁ : KripkeFamily C A₁ ℓ'}
    {suc : KripkeFunction C A (constFamily C A A)} {suc₁ : KripkeFunction C A₁ (constFamily C A₁ A₁)}
    (t : StepSection C M suc) (t₁ : StepSection C M₁ suc₁) : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (n : (C.S s).El (C.resU (K.trans h' h) A)) (m : (C.S s).El (M.fam (K.trans h' h) n))
    (n₁ : (C.S s).El (C.resU h' A₁)) (m₁ : (C.S s).El (M₁.fam h' n₁)), Related (C.S s) n n₁ →
    Related (C.S s) m m₁ → Related (C.S s) (t.f (K.trans h' h) n m) (t₁.f h' n₁ m₁)

/-- **The natural numbers**, in level `1`, with the recursor into every level. `Goal` follows from two related
numerals of different value. -/
structure FullNat (Goal : Prop) (C : KripkeCore.{v, w} K) : Type (max v w) where
  natC : (p : K.P) → (C.S p).U 1
  zero : (p : K.P) → (C.S p).El (natC p)
  succ : (p : K.P) → KripkeFunction C (natC p) (constFamily C (natC p) (natC p))
  nat_along : ∀ {p q : K.P} (h : K.le q p), CodeAlong C h (natC p) (natC q)
  zero_along : ∀ {p q : K.P} (h : K.le q p), ElAlong C h (zero p) (zero q)
  succ_along : ∀ {p q : K.P} (h : K.le q p), FunctionAlong C h (succ p) (succ q)
  natRec : ∀ {p : K.P} {ℓ' : Nat} (M : KripkeFamily C (natC p) ℓ'), (C.S p).El (M.at (zero p)) →
    StepSection C M (succ p) → KripkeFunction C (natC p) M
  natRec_zero : ∀ {p : K.P} {ℓ' : Nat} (M : KripkeFamily C (natC p) ℓ') (z : (C.S p).El (M.at (zero p)))
    (t : StepSection C M (succ p)) {q : K.P} (h : K.le q p),
    Related (C.S q) ((natRec M z t).f h (C.resEl h (zero p))) (C.resEl h z)
  natRec_succ : ∀ {p : K.P} {ℓ' : Nat} (M : KripkeFamily C (natC p) ℓ') (z : (C.S p).El (M.at (zero p)))
    (t : StepSection C M (succ p)) {q : K.P} (h : K.le q p) (n : (C.S q).El (C.resU h (natC p))),
    (C.S q).Eqv _ ((natRec M z t).f h ((succ p).f h n)) (t.f h n ((natRec M z t).f h n))
  natRec_along : ∀ {p q : K.P} (h : K.le q p) {ℓ' : Nat} {M : KripkeFamily C (natC p) ℓ'}
    {M₁ : KripkeFamily C (natC q) ℓ'} {z : (C.S p).El (M.at (zero p))} {z₁ : (C.S q).El (M₁.at (zero q))}
    {t : StepSection C M (succ p)} {t₁ : StepSection C M₁ (succ q)}, FamilyAlong C h M M₁ → ElAlong C h z z₁ →
    StepAlong C h t t₁ → FunctionAlong C h (natRec M z t) (natRec M₁ z₁ t₁)
  /-- The numerals. -/
  num : (p : K.P) → Nat → (C.S p).El (natC p)
  num_zero : ∀ (p : K.P), (C.S p).Eqv _ (num p 0) (zero p)
  num_succ : ∀ (p : K.P) (k : Nat), Related (C.S p) (num p (k + 1)) ((succ p).f (K.refl p) (atR C (num p k)))
  /-- Non-degeneracy: related numerals have equal values, up to `Goal`. -/
  num_inj : ∀ (p : K.P) (k k' : Nat), (C.S p).Eqv _ (num p k) (num p k') → (k = k' → Goal) → Goal

/-! ## Quotients -/

/-- **Quotients** of a code by a relation with values in the propositions, in the level of the code: the class map
at every later stage, `Quot.sound`, the lift of a function that respects the relation, and the induction principle
into the propositions. -/
structure FullQuot (C : KripkeCore.{v, w} K) : Type (max v w) where
  quot : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), KripkeRelation C A → (C.S p).U ℓ
  cls : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) (R : KripkeRelation C A),
    KripkeFunction C A (constFamily C A (quot A R))
  quot_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁}, CodeAlong C h A A₁ → RelationAlong C h R R₁ →
    CodeAlong C h (quot A R) (quot A₁ R₁)
  cls_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁}, CodeAlong C h A A₁ → RelationAlong C h R R₁ →
    FunctionAlong C h (cls A R) (cls A₁ R₁)
  /-- `Quot.sound`. -/
  sound : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P} (h : K.le q p)
    (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) → (C.S q).Eqv _ ((cls A R).f h a) ((cls A R).f h b)
  /-- `Quot.lift`. -/
  lift : ∀ {p : K.P} {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (B : (C.S p).U ℓ₂)
    (f : KripkeFunction C A (constFamily C A B)),
    (∀ {q : K.P} (h : K.le q p) (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) →
      (C.S q).Eqv _ (f.f h a) (f.f h b)) →
    KripkeFunction C (quot A R) (constFamily C (quot A R) B)
  lift_cls : ∀ {p : K.P} {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (B : (C.S p).U ℓ₂)
    (f : KripkeFunction C A (constFamily C A B))
    (hf : ∀ {q : K.P} (h : K.le q p) (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) →
      (C.S q).Eqv _ (f.f h a) (f.f h b)) {q : K.P} (h : K.le q p) (a : (C.S q).El (C.resU h A)),
    (C.S q).Eqv _ ((lift R B f hf).f h ((cls A R).f h a)) (f.f h a)
  lift_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ₂ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁} {B : (C.S p).U ℓ₂} {B₁ : (C.S q).U ℓ₂}
    {f : KripkeFunction C A (constFamily C A B)} {f₁ : KripkeFunction C A₁ (constFamily C A₁ B₁)}
    (hf : ∀ {s : K.P} (h : K.le s p) (a b : (C.S s).El (C.resU h A)), (C.S s).El (R.rel h a b) →
      (C.S s).Eqv _ (f.f h a) (f.f h b))
    (hf₁ : ∀ {s : K.P} (h : K.le s q) (a b : (C.S s).El (C.resU h A₁)), (C.S s).El (R₁.rel h a b) →
      (C.S s).Eqv _ (f₁.f h a) (f₁.f h b)),
    CodeAlong C h A A₁ → RelationAlong C h R R₁ → CodeAlong C h B B₁ → FunctionAlong C h f f₁ →
    FunctionAlong C h (lift R B f hf) (lift R₁ B₁ f₁ hf₁)
  /-- `Quot.ind`. -/
  ind : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (β : KripkeFamily C (quot A R) 0),
    (∀ {q : K.P} (h : K.le q p) (a : (C.S q).El (C.resU h A)), (C.S q).El (β.fam h ((cls A R).f h a))) →
    ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h (quot A R))), (C.S q).El (β.fam h x)

/-! ## Indexed W-types -/

/-- **The levels of an indexed W-type**: it lies in a positive level above those of its indices, shapes and
positions. -/
def WLevel (ℓI ℓA ℓB ℓW : Nat) : Prop := ℓI ≤ ℓW ∧ ℓA ≤ ℓW ∧ ℓB ≤ ℓW ∧ 1 ≤ ℓW

/-- **The signature of an indexed W-type** at a stage: a code `I` of indices, a family `A` of shapes over the
indices, the positions `B` of a shape, and the index `src` of the subtree at a position. -/
structure WSig (C : KripkeCore.{v, w} K) (p : K.P) (ℓI ℓA ℓB : Nat) : Type (max v w) where
  I : (C.S p).U ℓI
  A : KripkeFamily C I ℓA
  B : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)), (C.S q).El (A.fam h i) → (C.S q).U ℓB
  B_coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h I)) (a : (C.S q).El (A.fam h i))
    (i' : (C.S s).El (C.resU (K.trans h' h) I)) (a' : (C.S s).El (A.fam (K.trans h' h) i')),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' a) a' →
    (C.S s).CodeEq (C.resU h' (B h i a)) (B (K.trans h' h) i' a')
  src : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h I)) (a : (C.S q).El (A.fam h i)),
    (C.S q).El (B h i a) → (C.S q).El (C.resU h I)
  src_coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h I)) (a : (C.S q).El (A.fam h i))
    (b : (C.S q).El (B h i a)) (i' : (C.S s).El (C.resU (K.trans h' h) I))
    (a' : (C.S s).El (A.fam (K.trans h' h) i')) (b' : (C.S s).El (B (K.trans h' h) i' a')),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' a) a' → Related (C.S s) (C.resEl h' b) b' →
    Related (C.S s) (C.resEl h' (src h i a b)) (src (K.trans h' h) i' a' b')

namespace WSig

variable {C : KripkeCore.{v, w} K} {p : K.P} {ℓI ℓA ℓB : Nat}

/-- The restriction of a shape, a shape at the restricted index. -/
def resA (D : WSig C p ℓI ℓA ℓB) {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h D.I))
    (a : (C.S q).El (D.A.fam h i)) : (C.S s).El (D.A.fam (K.trans h' h) (resR C h h' i)) :=
  (C.S s).cast (D.A.nat h h' i) (C.resEl h' a)

/-- The signature `D₁` at `q` is the restriction of the signature `D` at `p`. -/
def Along {p q : K.P} (h : K.le q p) (D : WSig C p ℓI ℓA ℓB) (D₁ : WSig C q ℓI ℓA ℓB) : Prop :=
  CodeAlong C h D.I D₁.I ∧ FamilyAlong C h D.A D₁.A ∧
  (∀ {s : K.P} (h' : K.le s q) (i : (C.S s).El (C.resU (K.trans h' h) D.I))
    (a : (C.S s).El (D.A.fam (K.trans h' h) i)) (i₁ : (C.S s).El (C.resU h' D₁.I))
    (a₁ : (C.S s).El (D₁.A.fam h' i₁)), Related (C.S s) i i₁ → Related (C.S s) a a₁ →
    (C.S s).CodeEq (D.B (K.trans h' h) i a) (D₁.B h' i₁ a₁)) ∧
  (∀ {s : K.P} (h' : K.le s q) (i : (C.S s).El (C.resU (K.trans h' h) D.I))
    (a : (C.S s).El (D.A.fam (K.trans h' h) i)) (b : (C.S s).El (D.B (K.trans h' h) i a))
    (i₁ : (C.S s).El (C.resU h' D₁.I)) (a₁ : (C.S s).El (D₁.A.fam h' i₁)) (b₁ : (C.S s).El (D₁.B h' i₁ a₁)),
    Related (C.S s) i i₁ → Related (C.S s) a a₁ → Related (C.S s) b b₁ →
    Related (C.S s) (D.src (K.trans h' h) i a b) (D₁.src h' i₁ a₁ b₁))

end WSig

/-- **The subtrees of a node** with index `i` and shape `a` at a later stage `q`: for every position of the
restricted shape at a stage below `q`, an element of the family `W` at the index of that position. -/
structure WChildren (C : KripkeCore.{v, w} K) {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (D : WSig C p ℓI ℓA ℓB)
    (W : KripkeFamily C D.I ℓW) {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I))
    (a : (C.S q).El (D.A.fam h i)) : Type (max v w) where
  f : ∀ {s : K.P} (h' : K.le s q) (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))),
    (C.S s).El (W.fam (K.trans h' h) (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i a) b))
  coh : ∀ {s t : K.P} (h' : K.le s q) (h'' : K.le t s)
    (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a)))
    (b' : (C.S t).El (D.B (K.trans (K.trans h'' h') h) (resR C h (K.trans h'' h') i)
      (D.resA h (K.trans h'' h') i a))),
    Related (C.S t) (C.resEl h'' b) b' → Related (C.S t) (C.resEl h'' (f h' b)) (f (K.trans h'' h') b')

/-- **The former and the constructor of indexed W-types.** `w lv D` is the family of the trees over the indices. -/
structure WFormer (C : KripkeCore.{v, w} K) : Type (max v w) where
  w : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat}, WLevel ℓI ℓA ℓB ℓW → (D : WSig C p ℓI ℓA ℓB) → KripkeFamily C D.I ℓW
  /-- The node with a shape and its subtrees, at every later stage. -/
  sup : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i)),
    WChildren C D (w lv D) h i a → (C.S q).El ((w lv D).fam h i)
  w_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig C p ℓI ℓA ℓB}
    {D₁ : WSig C q ℓI ℓA ℓB}, WSig.Along h D D₁ → FamilyAlong C h (w lv D) (w lv D₁)
  /-- The restriction of a node is the node of the restricted shape and subtrees. -/
  sup_res : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q s : K.P}
    (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i))
    (c : WChildren C D (w lv D) h i a) (i' : (C.S s).El (C.resU (K.trans h' h) D.I))
    (a' : (C.S s).El (D.A.fam (K.trans h' h) i')) (c' : WChildren C D (w lv D) (K.trans h' h) i' a'),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' a) a' →
    (∀ {t : K.P} (h'' : K.le t s) (b : (C.S t).El (D.B (K.trans (K.trans h'' h') h)
        (resR C h (K.trans h'' h') i) (D.resA h (K.trans h'' h') i a)))
      (b' : (C.S t).El (D.B (K.trans h'' (K.trans h' h)) (resR C (K.trans h' h) h'' i')
        (D.resA (K.trans h' h) h'' i' a'))),
      Related (C.S t) b b' → Related (C.S t) (c.f (K.trans h'' h') b) (c'.f h'' b')) →
    Related (C.S s) (C.resEl h' (sup lv D h i a c)) (sup lv D (K.trans h' h) i' a' c')
  sup_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {D : WSig C p ℓI ℓA ℓB} {D₁ : WSig C q ℓI ℓA ℓB}, WSig.Along h D D₁ → ∀ {s : K.P} (h' : K.le s q)
    (i : (C.S s).El (C.resU (K.trans h' h) D.I)) (a : (C.S s).El (D.A.fam (K.trans h' h) i))
    (c : WChildren C D (w lv D) (K.trans h' h) i a) (i₁ : (C.S s).El (C.resU h' D₁.I))
    (a₁ : (C.S s).El (D₁.A.fam h' i₁)) (c₁ : WChildren C D₁ (w lv D₁) h' i₁ a₁),
    Related (C.S s) i i₁ → Related (C.S s) a a₁ →
    (∀ {t : K.P} (h'' : K.le t s) (b : (C.S t).El (D.B (K.trans h'' (K.trans h' h))
        (resR C (K.trans h' h) h'' i) (D.resA (K.trans h' h) h'' i a)))
      (b₁ : (C.S t).El (D₁.B (K.trans h'' h') (resR C h' h'' i₁) (D₁.resA h' h'' i₁ a₁))),
      Related (C.S t) b b₁ → Related (C.S t) (c.f h'' b) (c₁.f h'' b₁)) →
    Related (C.S s) (sup lv D (K.trans h' h) i a c) (sup lv D₁ h' i₁ a₁ c₁)

/-- **The induction hypotheses at a node**: a value of the motive at every subtree. -/
structure WHyps (C : KripkeCore.{v, w} K) (F : WFormer C) {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat}
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) (M : KripkeMotive C (F.w lv D) ℓ') {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i))
    (c : WChildren C D (F.w lv D) h i a) : Type (max v w) where
  f : ∀ {s : K.P} (h' : K.le s q) (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))),
    (C.S s).El (M.M (K.trans h' h) (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i a) b) (c.f h' b))
  coh : ∀ {s t : K.P} (h' : K.le s q) (h'' : K.le t s)
    (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a)))
    (b' : (C.S t).El (D.B (K.trans (K.trans h'' h') h) (resR C h (K.trans h'' h') i)
      (D.resA h (K.trans h'' h') i a))),
    Related (C.S t) (C.resEl h'' b) b' → Related (C.S t) (C.resEl h'' (f h' b)) (f (K.trans h'' h') b')

/-- **An algebra for a motive over the trees**: a value of the motive at every node, from the induction
hypotheses, natural along restriction. -/
structure WAlg (C : KripkeCore.{v, w} K) (F : WFormer C) {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat}
    (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) (M : KripkeMotive C (F.w lv D) ℓ') : Type (max v w) where
  f : ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i))
    (c : WChildren C D (F.w lv D) h i a), WHyps C F lv D M h i a c → (C.S q).El (M.M h i (F.sup lv D h i a c))
  coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h D.I))
    (a : (C.S q).El (D.A.fam h i)) (c : WChildren C D (F.w lv D) h i a) (ih : WHyps C F lv D M h i a c)
    (i' : (C.S s).El (C.resU (K.trans h' h) D.I)) (a' : (C.S s).El (D.A.fam (K.trans h' h) i'))
    (c' : WChildren C D (F.w lv D) (K.trans h' h) i' a') (ih' : WHyps C F lv D M (K.trans h' h) i' a' c'),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' a) a' →
    (∀ {t : K.P} (h'' : K.le t s) (b : (C.S t).El (D.B (K.trans (K.trans h'' h') h)
        (resR C h (K.trans h'' h') i) (D.resA h (K.trans h'' h') i a)))
      (b' : (C.S t).El (D.B (K.trans h'' (K.trans h' h)) (resR C (K.trans h' h) h'' i')
        (D.resA (K.trans h' h) h'' i' a'))),
      Related (C.S t) b b' → Related (C.S t) (c.f (K.trans h'' h') b) (c'.f h'' b') ∧
        Related (C.S t) (ih.f (K.trans h'' h') b) (ih'.f h'' b')) →
    Related (C.S s) (C.resEl h' (f h i a c ih)) (f (K.trans h' h) i' a' c' ih')

/-- The algebra `g₁` at `q` is the restriction of the algebra `g` at `p`. -/
def AlgAlong (C : KripkeCore.{v, w} K) (F : WFormer C) {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW ℓ' : Nat}
    (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig C p ℓI ℓA ℓB} {D₁ : WSig C q ℓI ℓA ℓB}
    {M : KripkeMotive C (F.w lv D) ℓ'} {M₁ : KripkeMotive C (F.w lv D₁) ℓ'} (g : WAlg C F lv D M)
    (g₁ : WAlg C F lv D₁ M₁) : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (i : (C.S s).El (C.resU (K.trans h' h) D.I))
    (a : (C.S s).El (D.A.fam (K.trans h' h) i)) (c : WChildren C D (F.w lv D) (K.trans h' h) i a)
    (ih : WHyps C F lv D M (K.trans h' h) i a c) (i₁ : (C.S s).El (C.resU h' D₁.I))
    (a₁ : (C.S s).El (D₁.A.fam h' i₁)) (c₁ : WChildren C D₁ (F.w lv D₁) h' i₁ a₁)
    (ih₁ : WHyps C F lv D₁ M₁ h' i₁ a₁ c₁), Related (C.S s) i i₁ → Related (C.S s) a a₁ →
    (∀ {t : K.P} (h'' : K.le t s) (b : (C.S t).El (D.B (K.trans h'' (K.trans h' h))
        (resR C (K.trans h' h) h'' i) (D.resA (K.trans h' h) h'' i a)))
      (b₁ : (C.S t).El (D₁.B (K.trans h'' h') (resR C h' h'' i₁) (D₁.resA h' h'' i₁ a₁))),
      Related (C.S t) b b₁ → Related (C.S t) (c.f h'' b) (c₁.f h'' b₁) ∧
        Related (C.S t) (ih.f h'' b) (ih₁.f h'' b₁)) →
    Related (C.S s) (g.f (K.trans h' h) i a c ih) (g₁.f h' i₁ a₁ c₁ ih₁)

/-- **Indexed W-types with the recursor into every level**, for a motive over the trees. -/
structure FullW (C : KripkeCore.{v, w} K) : Type (max v w) extends WFormer C where
  elim : ∀ {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB)
    (M : KripkeMotive C (w lv D) ℓ'), WAlg C toWFormer lv D M → ∀ {q : K.P} (h : K.le q p)
    (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((w lv D).fam h i)), (C.S q).El (M.M h i x)
  elim_res : ∀ {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB)
    (M : KripkeMotive C (w lv D) ℓ') (g : WAlg C toWFormer lv D M) {q s : K.P} (h : K.le q p) (h' : K.le s q)
    (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((w lv D).fam h i))
    (i' : (C.S s).El (C.resU (K.trans h' h) D.I)) (x' : (C.S s).El ((w lv D).fam (K.trans h' h) i')),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' x) x' →
    Related (C.S s) (C.resEl h' (elim lv D M g h i x)) (elim lv D M g (K.trans h' h) i' x')
  /-- The computation rule: at a node the recursor is the algebra at the recursive calls. -/
  elim_sup : ∀ {p : K.P} {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB)
    (M : KripkeMotive C (w lv D) ℓ') (g : WAlg C toWFormer lv D M) {q : K.P} (h : K.le q p)
    (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i)) (c : WChildren C D (w lv D) h i a)
    (ih : WHyps C toWFormer lv D M h i a c),
    (∀ {s : K.P} (h' : K.le s q) (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))),
      (C.S s).Eqv _ (ih.f h' b)
        (elim lv D M g (K.trans h' h) (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i a) b) (c.f h' b))) →
    (C.S q).Eqv _ (elim lv D M g h i (sup lv D h i a c)) (g.f h i a c ih)
  elim_along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW ℓ' : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    {D : WSig C p ℓI ℓA ℓB} {D₁ : WSig C q ℓI ℓA ℓB} {M : KripkeMotive C (w lv D) ℓ'}
    {M₁ : KripkeMotive C (w lv D₁) ℓ'} {g : WAlg C toWFormer lv D M} {g₁ : WAlg C toWFormer lv D₁ M₁},
    WSig.Along h D D₁ → MotiveAlong C h M M₁ → AlgAlong C toWFormer h lv g g₁ → ∀ {s : K.P} (h' : K.le s q)
    (i : (C.S s).El (C.resU (K.trans h' h) D.I)) (x : (C.S s).El ((w lv D).fam (K.trans h' h) i))
    (i₁ : (C.S s).El (C.resU h' D₁.I)) (x₁ : (C.S s).El ((w lv D₁).fam h' i₁)), Related (C.S s) i i₁ →
    Related (C.S s) x x₁ → Related (C.S s) (elim lv D M g (K.trans h' h) i x) (elim lv D₁ M₁ g₁ h' i₁ x₁)

/-! ## Accessibility -/

/-- **A family of propositions with the inversion of accessibility**: a family of propositions over the elements,
such that the predecessors of an element at which it holds satisfy it. The statement of the recursor of
accessibility (`AccHyps`, `AccStep`, `AccRec`) needs only this, not the introduction rule: in the sheaf model over a
general topology the closure of accessibility at the stages has the inversion and the recursor into every level,
and its introduction rule is a condition on the topology. -/
structure AccFamily (C : KripkeCore.{v, w} K) : Type (max v w) where
  acc : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), KripkeRelation C A → KripkeFamily C A 0
  /-- Inversion: the predecessors of an accessible element are accessible. The step of Lean's recursor takes this
  function as an argument, so the interpretation of the recursor needs it. -/
  inv : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h A)), (C.S q).El ((acc A R).fam h x) →
    ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
      (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → (C.S s).El ((acc A R).fam (K.trans h' h) y)
  acc_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁}, CodeAlong C h A A₁ → RelationAlong C h R R₁ →
    FamilyAlong C h (acc A R) (acc A₁ R₁)

/-- **Accessibility as a proposition**: the family of the propositions `Acc R x`, with its inversion and its
introduction rule. -/
structure AccFormer (C : KripkeCore.{v, w} K) : Type (max v w) extends AccFamily C where
  intro : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h A)),
    (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
      (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → (C.S s).El ((acc A R).fam (K.trans h' h) y)) →
    (C.S q).El ((acc A R).fam h x)

/-- **The induction hypotheses of the recursor of accessibility** at `x`: a value of the motive at every
predecessor, at every later stage. -/
structure AccHyps (C : KripkeCore.{v, w} K) (F : AccFamily C) {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ}
    (R : KripkeRelation C A) (M : KripkeMotive C (F.acc A R) ℓ') {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h A)) : Type (max v w) where
  f : ∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
    (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → (ay : (C.S s).El ((F.acc A R).fam (K.trans h' h) y)) →
    (C.S s).El (M.M (K.trans h' h) y ay)
  coh : ∀ {s t : K.P} (h' : K.le s q) (h'' : K.le t s) (y : (C.S s).El (C.resU (K.trans h' h) A))
    (r : (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)))
    (ay : (C.S s).El ((F.acc A R).fam (K.trans h' h) y))
    (y' : (C.S t).El (C.resU (K.trans (K.trans h'' h') h) A))
    (r' : (C.S t).El (R.rel (K.trans (K.trans h'' h') h) y' (resR C h (K.trans h'' h') x)))
    (ay' : (C.S t).El ((F.acc A R).fam (K.trans (K.trans h'' h') h) y')),
    Related (C.S t) (C.resEl h'' y) y' → Related (C.S t) (C.resEl h'' (f h' y r ay)) (f (K.trans h'' h') y' r' ay')

/-- **The step of the recursor of accessibility**: a value of the motive at `x` from the induction hypotheses. -/
structure AccStep (C : KripkeCore.{v, w} K) (F : AccFamily C) {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ}
    (R : KripkeRelation C A) (M : KripkeMotive C (F.acc A R) ℓ') : Type (max v w) where
  f : ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)) (ax : (C.S q).El ((F.acc A R).fam h x)),
    AccHyps C F R M h x → (C.S q).El (M.M h x ax)
  coh : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (x : (C.S q).El (C.resU h A))
    (ax : (C.S q).El ((F.acc A R).fam h x)) (ih : AccHyps C F R M h x)
    (x' : (C.S s).El (C.resU (K.trans h' h) A)) (ax' : (C.S s).El ((F.acc A R).fam (K.trans h' h) x'))
    (ih' : AccHyps C F R M (K.trans h' h) x'), Related (C.S s) (C.resEl h' x) x' →
    (∀ {t : K.P} (h'' : K.le t s) (y : (C.S t).El (C.resU (K.trans (K.trans h'' h') h) A))
      (r : (C.S t).El (R.rel (K.trans (K.trans h'' h') h) y (resR C h (K.trans h'' h') x)))
      (ay : (C.S t).El ((F.acc A R).fam (K.trans (K.trans h'' h') h) y))
      (r' : (C.S t).El (R.rel (K.trans h'' (K.trans h' h)) y (resR C (K.trans h' h) h'' x')))
      (ay' : (C.S t).El ((F.acc A R).fam (K.trans h'' (K.trans h' h)) y)),
      Related (C.S t) (ih.f (K.trans h'' h') y r ay) (ih'.f h'' y r' ay')) →
    Related (C.S s) (C.resEl h' (f h x ax ih)) (f (K.trans h' h) x' ax' ih')

/-- The step `g₁` at `q` is the restriction of the step `g` at `p`. -/
def AccStepAlong (C : KripkeCore.{v, w} K) (F : AccFamily C) {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat}
    {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ} {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁}
    {M : KripkeMotive C (F.acc A R) ℓ'} {M₁ : KripkeMotive C (F.acc A₁ R₁) ℓ'} (g : AccStep C F R M)
    (g₁ : AccStep C F R₁ M₁) : Prop :=
  ∀ {s : K.P} (h' : K.le s q) (x : (C.S s).El (C.resU (K.trans h' h) A))
    (ax : (C.S s).El ((F.acc A R).fam (K.trans h' h) x)) (ih : AccHyps C F R M (K.trans h' h) x)
    (x₁ : (C.S s).El (C.resU h' A₁)) (ax₁ : (C.S s).El ((F.acc A₁ R₁).fam h' x₁))
    (ih₁ : AccHyps C F R₁ M₁ h' x₁), Related (C.S s) x x₁ →
    (∀ {t : K.P} (h'' : K.le t s) (y : (C.S t).El (C.resU (K.trans h'' (K.trans h' h)) A))
      (r : (C.S t).El (R.rel (K.trans h'' (K.trans h' h)) y (resR C (K.trans h' h) h'' x)))
      (ay : (C.S t).El ((F.acc A R).fam (K.trans h'' (K.trans h' h)) y))
      (y₁ : (C.S t).El (C.resU (K.trans h'' h') A₁))
      (r₁ : (C.S t).El (R₁.rel (K.trans h'' h') y₁ (resR C h' h'' x₁)))
      (ay₁ : (C.S t).El ((F.acc A₁ R₁).fam (K.trans h'' h') y₁)), Related (C.S t) y y₁ →
      Related (C.S t) (ih.f h'' y r ay) (ih₁.f h'' y₁ r₁ ay₁)) →
    Related (C.S s) (g.f (K.trans h' h) x ax ih) (g₁.f h' x₁ ax₁ ih₁)

/-- **The recursor into every level for a family with the inversion of accessibility**, with its restriction, its
computation rule and its naturality. The introduction rule of the family is not part of it. -/
structure AccRec (C : KripkeCore.{v, w} K) (F : AccFamily C) : Type (max v w) where
  accRec : ∀ {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (M : KripkeMotive C (F.acc A R) ℓ'),
    AccStep C F R M → ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A))
    (ax : (C.S q).El ((F.acc A R).fam h x)), (C.S q).El (M.M h x ax)
  accRec_res : ∀ {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (M : KripkeMotive C (F.acc A R) ℓ') (g : AccStep C F R M) {q s : K.P} (h : K.le q p)
    (h' : K.le s q) (x : (C.S q).El (C.resU h A)) (ax : (C.S q).El ((F.acc A R).fam h x))
    (x' : (C.S s).El (C.resU (K.trans h' h) A)) (ax' : (C.S s).El ((F.acc A R).fam (K.trans h' h) x')),
    Related (C.S s) (C.resEl h' x) x' →
    Related (C.S s) (C.resEl h' (accRec R M g h x ax)) (accRec R M g (K.trans h' h) x' ax')
  /-- The computation rule: the recursor is the step at the recursive calls. -/
  accRec_step : ∀ {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (M : KripkeMotive C (F.acc A R) ℓ') (g : AccStep C F R M) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h A)) (ax : (C.S q).El ((F.acc A R).fam h x)) (ih : AccHyps C F R M h x),
    (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A))
      (r : (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)))
      (ay : (C.S s).El ((F.acc A R).fam (K.trans h' h) y)),
      (C.S s).Eqv _ (ih.f h' y r ay) (accRec R M g (K.trans h' h) y ay)) →
    (C.S q).Eqv _ (accRec R M g h x ax) (g.f h x ax ih)
  accRec_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁} {M : KripkeMotive C (F.acc A R) ℓ'}
    {M₁ : KripkeMotive C (F.acc A₁ R₁) ℓ'} {g : AccStep C F R M} {g₁ : AccStep C F R₁ M₁},
    CodeAlong C h A A₁ → RelationAlong C h R R₁ → MotiveAlong C h M M₁ → AccStepAlong C F h g g₁ →
    ∀ {s : K.P} (h' : K.le s q) (x : (C.S s).El (C.resU (K.trans h' h) A))
    (ax : (C.S s).El ((F.acc A R).fam (K.trans h' h) x)) (x₁ : (C.S s).El (C.resU h' A₁))
    (ax₁ : (C.S s).El ((F.acc A₁ R₁).fam h' x₁)), Related (C.S s) x x₁ →
    Related (C.S s) (accRec R M g (K.trans h' h) x ax) (accRec R₁ M₁ g₁ h' x₁ ax₁)

/-- **Accessibility with the recursor into every level.** The fields of the recursor are those of `AccRec` for the
underlying family (`FullAcc.toAccRec`, `FullAcc.ofRec`). -/
structure FullAcc (C : KripkeCore.{v, w} K) : Type (max v w) extends AccFormer C where
  accRec : ∀ {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (M : KripkeMotive C (acc A R) ℓ'),
    AccStep C toAccFamily R M → ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A))
    (ax : (C.S q).El ((acc A R).fam h x)), (C.S q).El (M.M h x ax)
  accRec_res : ∀ {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (M : KripkeMotive C (acc A R) ℓ') (g : AccStep C toAccFamily R M) {q s : K.P} (h : K.le q p)
    (h' : K.le s q) (x : (C.S q).El (C.resU h A)) (ax : (C.S q).El ((acc A R).fam h x))
    (x' : (C.S s).El (C.resU (K.trans h' h) A)) (ax' : (C.S s).El ((acc A R).fam (K.trans h' h) x')),
    Related (C.S s) (C.resEl h' x) x' →
    Related (C.S s) (C.resEl h' (accRec R M g h x ax)) (accRec R M g (K.trans h' h) x' ax')
  /-- The computation rule: the recursor is the step at the recursive calls. -/
  accRec_step : ∀ {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A)
    (M : KripkeMotive C (acc A R) ℓ') (g : AccStep C toAccFamily R M) {q : K.P} (h : K.le q p)
    (x : (C.S q).El (C.resU h A)) (ax : (C.S q).El ((acc A R).fam h x)) (ih : AccHyps C toAccFamily R M h x),
    (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A))
      (r : (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)))
      (ay : (C.S s).El ((acc A R).fam (K.trans h' h) y)),
      (C.S s).Eqv _ (ih.f h' y r ay) (accRec R M g (K.trans h' h) y ay)) →
    (C.S q).Eqv _ (accRec R M g h x ax) (g.f h x ax ih)
  accRec_along : ∀ {p q : K.P} (h : K.le q p) {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁} {M : KripkeMotive C (acc A R) ℓ'}
    {M₁ : KripkeMotive C (acc A₁ R₁) ℓ'} {g : AccStep C toAccFamily R M} {g₁ : AccStep C toAccFamily R₁ M₁},
    CodeAlong C h A A₁ → RelationAlong C h R R₁ → MotiveAlong C h M M₁ → AccStepAlong C toAccFamily h g g₁ →
    ∀ {s : K.P} (h' : K.le s q) (x : (C.S s).El (C.resU (K.trans h' h) A))
    (ax : (C.S s).El ((acc A R).fam (K.trans h' h) x)) (x₁ : (C.S s).El (C.resU h' A₁))
    (ax₁ : (C.S s).El ((acc A₁ R₁).fam h' x₁)), Related (C.S s) x x₁ →
    Related (C.S s) (accRec R M g (K.trans h' h) x ax) (accRec R₁ M₁ g₁ h' x₁ ax₁)

/-- The recursor of a `FullAcc`, as a recursor for its underlying family. -/
def FullAcc.toAccRec {C : KripkeCore.{v, w} K} (F : FullAcc C) : AccRec C F.toAccFamily where
  accRec := F.accRec
  accRec_res := F.accRec_res
  accRec_step := F.accRec_step
  accRec_along := F.accRec_along

/-- A former of accessibility with a recursor for its underlying family is a `FullAcc`. -/
def FullAcc.ofRec {C : KripkeCore.{v, w} K} (F : AccFormer C) (r : AccRec C F.toAccFamily) : FullAcc C where
  toAccFormer := F
  accRec := r.accRec
  accRec_res := r.accRec_res
  accRec_step := r.accRec_step
  accRec_along := r.accRec_along

/-- **Accessibility with the induction principle into the propositions only.** Every `FullAcc` gives one; a model
without the recursor into types can still have this. It is not a field of `FullModelCore`: from `Π` into the
propositions and the universe of propositions it can be defined by the impredicative encoding. -/
structure AccProp (C : KripkeCore.{v, w} K) : Type (max v w) extends AccFormer C where
  accInd : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) (M : KripkeFamily C A 0),
    (∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)),
      (∀ {s : K.P} (h' : K.le s q) (y : (C.S s).El (C.resU (K.trans h' h) A)),
        (C.S s).El (R.rel (K.trans h' h) y (resR C h h' x)) → (C.S s).El (M.fam (K.trans h' h) y)) →
      (C.S q).El (M.fam h x)) →
    ∀ {q : K.P} (h : K.le q p) (x : (C.S q).El (C.resU h A)), (C.S q).El ((acc A R).fam h x) →
      (C.S q).El (M.fam h x)

/-! ## The empty type -/

/-- **An empty code in every level**, with the elimination into every code. It is not a field of
`FullModelCore`: for a code of a level below the number of universes the elimination can be defined from the
recursor of the natural numbers into the universe. -/
structure FullEmpty (C : KripkeCore.{v, w} K) : Type (max v w) where
  empty : (p : K.P) → (ℓ : Nat) → (C.S p).U ℓ
  empty_along : ∀ {p q : K.P} (h : K.le q p) (ℓ : Nat), CodeAlong C h (empty p ℓ) (empty q ℓ)
  absurd : ∀ {p : K.P} {ℓ ℓ' : Nat} (T : (C.S p).U ℓ'), (C.S p).El (empty p ℓ) → (C.S p).El T
  absurd_eqv : ∀ {p : K.P} {ℓ ℓ' : Nat} (T : (C.S p).U ℓ') (x : (C.S p).El (empty p ℓ)) (t : (C.S p).El T),
    (C.S p).Eqv T (absurd T x) t

/-! ## Full models -/

/-- **A full model without the elimination of accessibility into types**: a Kripke core with `n` universes,
extensionality of propositions, `Π`, `Σ`, sums, unit types, equality, natural numbers, quotients and indexed
W-types. Two related numerals are equal unless `Goal` holds; if `Goal` holds or `K` is empty, such a model is degenerate. -/
structure FullModelCore (Goal : Prop) (K : BasePreorder.{v}) (n : Nat) : Type (max (v + 1) (w + 1)) where
  /-- The Kripke setoid core. -/
  C : KripkeCore.{v, w} K
  univ : FullUniv C n
  /-- Extensionality of propositions: two propositions that imply each other at every later stage are equal
  codes. -/
  prop_ext : ∀ {p : K.P} {A B : (C.S p).U 0},
    (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h B)) →
    (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h B) → (C.S q).El (C.resU h A)) → (C.S p).CodeEq A B
  pi : FullPi C
  sig : FullSig C
  sum : FullSum C
  unit : FullUnit C
  eq : FullEq C
  nat : FullNat Goal C
  quot : FullQuot C
  w : FullW C

/-- **A full model**: a `FullModelCore` with the elimination of accessibility into every level. -/
structure FullModel (Goal : Prop) (K : BasePreorder.{v}) (n : Nat) : Type (max (v + 1) (w + 1))
    extends FullModelCore.{v, w} Goal K n where
  acc : FullAcc C

end SheafModel
