/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullModel
import SheafModel.PresheafAccessible

/-!
# Formers without recursors, and inversions

A full model (`FullModel`) has, for the natural numbers, sums, quotients and indexed W-types, a recursor into every
level. In a model with several universes these recursors are not inherited from the model of the lower levels: a type
of a low level must eliminate into the types of the higher levels. They are built here from two things.

* The *formers*: the part of the class without recursors (`SumFormer`, `NatFormer`, `QuotFormer`, and `WFormer`,
  `AccFormer` of `SheafModel.FullModel`); `FullFormers` is the class with these in the place of the full parts.
* An *inversion* of each inductive former, a function of Lean on the elements: the number of an element of the
  natural numbers (`NatInv`), the injection that an element of a sum is (`SumInv`), a representative of an element of
  a quotient, where the relation of two classes is the closure of the given relation (`QuotInv`), and the shape and
  the subtrees of a tree, where every tree is well-founded (`WInv`, `WAcc`). `WAcc` is an inductive proposition with
  one constructor, so a recursion on it has values in types, as for `Acc`.

`FullInv F` collects the inversions of a `FullFormers`. The recursors are built in `SheafModel.FullOfInv*`.

`PropSieve C` says that the propositions of a core are the sieves: every sieve has a code of level `0`, with an
element exactly when the sieve contains the stage.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}}

/-! ## Formers -/

/-- **Binary sums without the case analysis**: the former and the injections. -/
structure SumFormer (C : KripkeCore.{v, w} K) : Type (max v w) where
  sum : ∀ {p : K.P} {ℓ : Nat}, 1 ≤ ℓ → (C.S p).U ℓ → (C.S p).U ℓ → (C.S p).U ℓ
  inl : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), KripkeFunction C A (constFamily C A (sum hℓ A B))
  inr : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), KripkeFunction C B (constFamily C B (sum hℓ A B))
  sum_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → CodeAlong C h (sum hℓ A B) (sum hℓ A₁ B₁)
  inl_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → FunctionAlong C h (inl hℓ A B) (inl hℓ A₁ B₁)
  inr_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B : (C.S p).U ℓ} {A₁ B₁ : (C.S q).U ℓ},
    CodeAlong C h A A₁ → CodeAlong C h B B₁ → FunctionAlong C h (inr hℓ A B) (inr hℓ A₁ B₁)

/-- **The natural numbers without the recursor**: the code, zero, successor and the numerals. -/
structure NatFormer (Goal : Prop) (C : KripkeCore.{v, w} K) : Type (max v w) where
  natC : (p : K.P) → (C.S p).U 1
  zero : (p : K.P) → (C.S p).El (natC p)
  succ : (p : K.P) → KripkeFunction C (natC p) (constFamily C (natC p) (natC p))
  nat_along : ∀ {p q : K.P} (h : K.le q p), CodeAlong C h (natC p) (natC q)
  zero_along : ∀ {p q : K.P} (h : K.le q p), ElAlong C h (zero p) (zero q)
  succ_along : ∀ {p q : K.P} (h : K.le q p), FunctionAlong C h (succ p) (succ q)
  num : (p : K.P) → Nat → (C.S p).El (natC p)
  num_zero : ∀ (p : K.P), (C.S p).Eqv _ (num p 0) (zero p)
  num_succ : ∀ (p : K.P) (k : Nat), Related (C.S p) (num p (k + 1)) ((succ p).f (K.refl p) (atR C (num p k)))
  num_inj : ∀ (p : K.P) (k k' : Nat), (C.S p).Eqv _ (num p k) (num p k') → (k = k' → Goal) → Goal

/-- **Quotients without the lift and the induction principle**: the former, the class map and `Quot.sound`. -/
structure QuotFormer (C : KripkeCore.{v, w} K) : Type (max v w) where
  quot : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ), KripkeRelation C A → (C.S p).U ℓ
  cls : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) (R : KripkeRelation C A),
    KripkeFunction C A (constFamily C A (quot A R))
  quot_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁}, CodeAlong C h A A₁ → RelationAlong C h R R₁ →
    CodeAlong C h (quot A R) (quot A₁ R₁)
  cls_along : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (C.S p).U ℓ} {A₁ : (C.S q).U ℓ}
    {R : KripkeRelation C A} {R₁ : KripkeRelation C A₁}, CodeAlong C h A A₁ → RelationAlong C h R R₁ →
    FunctionAlong C h (cls A R) (cls A₁ R₁)
  sound : ∀ {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) {q : K.P} (h : K.le q p)
    (a b : (C.S q).El (C.resU h A)), (C.S q).El (R.rel h a b) → (C.S q).Eqv _ ((cls A R).f h a) ((cls A R).f h b)

/-- The formers of a `FullSum`. -/
def FullSum.toFormer {C : KripkeCore.{v, w} K} (S : FullSum C) : SumFormer C where
  sum := S.sum
  inl := S.inl
  inr := S.inr
  sum_along := S.sum_along
  inl_along := S.inl_along
  inr_along := S.inr_along

/-- The formers of a `FullNat`. -/
def FullNat.toFormer {Goal : Prop} {C : KripkeCore.{v, w} K} (N : FullNat Goal C) : NatFormer Goal C where
  natC := N.natC
  zero := N.zero
  succ := N.succ
  nat_along := N.nat_along
  zero_along := N.zero_along
  succ_along := N.succ_along
  num := N.num
  num_zero := N.num_zero
  num_succ := N.num_succ
  num_inj := N.num_inj

/-- The formers of a `FullQuot`. -/
def FullQuot.toFormer {C : KripkeCore.{v, w} K} (Q : FullQuot C) : QuotFormer C where
  quot := Q.quot
  cls := Q.cls
  quot_along := Q.quot_along
  cls_along := Q.cls_along
  sound := Q.sound

/-- **The formers of a full model**: a Kripke core with `n` universes, extensionality of propositions, `Π`, `Σ`,
unit types and equality, and the formers of sums, natural numbers, quotients, indexed W-types and accessibility
without their recursors. -/
structure FullFormers (Goal : Prop) (K : BasePreorder.{v}) (n : Nat) : Type (max (v + 1) (w + 1)) where
  /-- The Kripke setoid core. -/
  C : KripkeCore.{v, w} K
  univ : FullUniv C n
  prop_ext : ∀ {p : K.P} {A B : (C.S p).U 0},
    (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).El (C.resU h B)) →
    (∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h B) → (C.S q).El (C.resU h A)) → (C.S p).CodeEq A B
  pi : FullPi C
  sig : FullSig C
  sum : SumFormer C
  unit : FullUnit C
  eq : FullEq C
  nat : NatFormer Goal C
  quot : QuotFormer C
  w : WFormer C
  acc : AccFormer C

/-- The formers of a full model. -/
def FullModel.toFormers {Goal : Prop} {n : Nat} (M : FullModel.{v, w} Goal K n) : FullFormers.{v, w} Goal K n where
  C := M.C
  univ := M.univ
  prop_ext := M.prop_ext
  pi := M.pi
  sig := M.sig
  sum := M.sum.toFormer
  unit := M.unit
  eq := M.eq
  nat := M.nat.toFormer
  quot := M.quot.toFormer
  w := M.w.toWFormer
  acc := M.acc.toAccFormer

/-! ## Inversions -/

section Inversions

variable (C : KripkeCore.{v, w} K)

/-- **The number of an element of the natural numbers.** Every element is related to the numeral of its number, and
an element and an element related to its restriction have the same number. -/
structure NatInv {Goal : Prop} (N : NatFormer Goal C) : Type (max v w) where
  toNat : ∀ {p : K.P}, (C.S p).El (N.natC p) → Nat
  spec : ∀ {p : K.P} (x : (C.S p).El (N.natC p)), (C.S p).Eqv _ x (N.num p (toNat x))
  along : ∀ {p q : K.P} (h : K.le q p) (x : (C.S p).El (N.natC p)) (x₁ : (C.S q).El (N.natC q)),
    ElAlong C h x x₁ → toNat x = toNat x₁

/-- Two elements of sums are injections of the same side with related arguments. -/
def SumRelated (S : SetoidCore.{w}) {ℓ : Nat} {A B A₁ B₁ : S.U ℓ} : S.El A ⊕ S.El B → S.El A₁ ⊕ S.El B₁ → Prop
  | .inl a, .inl a₁ => Related S a a₁
  | .inr b, .inr b₁ => Related S b b₁
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

/-- An element of a sum is the injection of an element of a summand. -/
def SumIs (F : SumFormer C) {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ)
    (x : (C.S p).El (F.sum hℓ A B)) : (C.S p).El A ⊕ (C.S p).El B → Prop
  | .inl a => Related (C.S p) x ((F.inl hℓ A B).f (K.refl p) (atR C a))
  | .inr b => Related (C.S p) x ((F.inr hℓ A B).f (K.refl p) (atR C b))

/-- **The injection that an element of a sum is.** The case of an injection is that injection, and related elements
of sums of equal codes have related cases. -/
structure SumInv (F : SumFormer C) : Type (max v w) where
  cases : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ), (C.S p).El (F.sum hℓ A B) →
    (C.S p).El A ⊕ (C.S p).El B
  spec : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ) (x : (C.S p).El (F.sum hℓ A B)),
    SumIs C F hℓ A B x (cases hℓ A B x)
  cases_inl : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ) (a : (C.S p).El A),
    SumRelated (C.S p) (cases hℓ A B ((C.S p).cast (C.resU_refl _) ((F.inl hℓ A B).f (K.refl p) (atR C a))))
      (.inl a : (C.S p).El A ⊕ (C.S p).El B)
  cases_inr : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A B : (C.S p).U ℓ) (b : (C.S p).El B),
    SumRelated (C.S p) (cases hℓ A B ((C.S p).cast (C.resU_refl _) ((F.inr hℓ A B).f (K.refl p) (atR C b))))
      (.inr b : (C.S p).El A ⊕ (C.S p).El B)
  rel : ∀ {p : K.P} {ℓ : Nat} (hℓ : 1 ≤ ℓ) {A B A₁ B₁ : (C.S p).U ℓ}, (C.S p).CodeEq A A₁ → (C.S p).CodeEq B B₁ →
    ∀ (x : (C.S p).El (F.sum hℓ A B)) (x₁ : (C.S p).El (F.sum hℓ A₁ B₁)), Related (C.S p) x x₁ →
    SumRelated (C.S p) (cases hℓ A B x) (cases hℓ A₁ B₁ x₁)

/-- **The closure of a relation at a stage**: the least equivalence relation on the elements of a code that contains
the relation of the code and the pairs for which the given relation has an element. -/
inductive QClosure {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (R : KripkeRelation C A) :
    (C.S p).El A → (C.S p).El A → Prop where
  | eqv {a b : (C.S p).El A} : (C.S p).Eqv A a b → QClosure R a b
  | rel {a b : (C.S p).El A} : (C.S p).El (R.rel (K.refl p) (atR C a) (atR C b)) → QClosure R a b
  | symm {a b : (C.S p).El A} : QClosure R a b → QClosure R b a
  | trans {a b c : (C.S p).El A} : QClosure R a b → QClosure R b c → QClosure R a c

/-- **A representative of an element of a quotient.** Every element is related to the class of its representative,
and two elements with related classes are related by the closure of the relation. -/
structure QuotInv (F : QuotFormer C) : Type (max v w) where
  rep : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) (R : KripkeRelation C A), (C.S p).El (F.quot A R) → (C.S p).El A
  spec : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) (R : KripkeRelation C A) (x : (C.S p).El (F.quot A R)),
    Related (C.S p) x ((F.cls A R).f (K.refl p) (atR C (rep A R x)))
  eff : ∀ {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) (R : KripkeRelation C A) (a b : (C.S p).El A),
    Related (C.S p) ((F.cls A R).f (K.refl p) (atR C a)) ((F.cls A R).f (K.refl p) (atR C b)) → QClosure C R a b

/-- **The shape and the subtrees of a tree**, as functions of Lean. -/
structure WInvData (F : WFormer C) : Type (max v w) where
  shape : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)), (C.S q).El ((F.w lv D).fam h i) → (C.S q).El (D.A.fam h i)
  children : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i)),
    WChildren C D (F.w lv D) h i (shape lv D h i x)

/-- **A tree is well-founded**: all its subtrees, at all later stages, are. -/
inductive WAcc {F : WFormer C} (I : WInvData C F) {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW)
    (D : WSig C p ℓI ℓA ℓB) :
    ∀ {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I)), (C.S q).El ((F.w lv D).fam h i) → Prop where
  | intro {q : K.P} (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i)) :
      (∀ {s : K.P} (h' : K.le s q)
        (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i (I.shape lv D h i x)))),
        WAcc I lv D (K.trans h' h) (D.src (K.trans h' h) (resR C h h' i) (D.resA h h' i (I.shape lv D h i x)) b)
          ((I.children lv D h i x).f h' b)) → WAcc I lv D h i x

/-- **The inversion of the trees.** A tree is related to the node of its shape and subtrees; the shape and the
subtrees of a node are those of the node; they are natural along restriction and along related signatures; and
every tree is well-founded. -/
structure WInv (F : WFormer C) : Type (max v w) extends WInvData C F where
  spec : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i)),
    (C.S q).Eqv _ x (F.sup lv D h i (shape lv D h i x) (children lv D h i x))
  shape_sup : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i))
    (c : WChildren C D (F.w lv D) h i a), (C.S q).Eqv _ (shape lv D h i (F.sup lv D h i a c)) a
  children_sup : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (a : (C.S q).El (D.A.fam h i))
    (c : WChildren C D (F.w lv D) h i a) {s : K.P} (h' : K.le s q)
    (b : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i (shape lv D h i (F.sup lv D h i a c)))))
    (b' : (C.S s).El (D.B (K.trans h' h) (resR C h h' i) (D.resA h h' i a))), Related (C.S s) b b' →
    Related (C.S s) ((children lv D h i (F.sup lv D h i a c)).f h' b) (c.f h' b')
  res : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q s : K.P}
    (h : K.le q p) (h' : K.le s q) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i))
    (i' : (C.S s).El (C.resU (K.trans h' h) D.I)) (x' : (C.S s).El ((F.w lv D).fam (K.trans h' h) i')),
    Related (C.S s) (C.resEl h' i) i' → Related (C.S s) (C.resEl h' x) x' →
    Related (C.S s) (C.resEl h' (shape lv D h i x)) (shape lv D (K.trans h' h) i' x') ∧
    ∀ {t : K.P} (h'' : K.le t s)
      (b : (C.S t).El (D.B (K.trans (K.trans h'' h') h) (resR C h (K.trans h'' h') i)
        (D.resA h (K.trans h'' h') i (shape lv D h i x))))
      (b' : (C.S t).El (D.B (K.trans h'' (K.trans h' h)) (resR C (K.trans h' h) h'' i')
        (D.resA (K.trans h' h) h'' i' (shape lv D (K.trans h' h) i' x')))),
      Related (C.S t) b b' →
      Related (C.S t) ((children lv D h i x).f (K.trans h'' h') b) ((children lv D (K.trans h' h) i' x').f h'' b')
  along : ∀ {p q : K.P} (h : K.le q p) {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) {D : WSig C p ℓI ℓA ℓB}
    {D₁ : WSig C q ℓI ℓA ℓB}, WSig.Along h D D₁ → ∀ {s : K.P} (h' : K.le s q)
    (i : (C.S s).El (C.resU (K.trans h' h) D.I)) (x : (C.S s).El ((F.w lv D).fam (K.trans h' h) i))
    (i₁ : (C.S s).El (C.resU h' D₁.I)) (x₁ : (C.S s).El ((F.w lv D₁).fam h' i₁)), Related (C.S s) i i₁ →
    Related (C.S s) x x₁ →
    Related (C.S s) (shape lv D (K.trans h' h) i x) (shape lv D₁ h' i₁ x₁) ∧
    ∀ {t : K.P} (h'' : K.le t s)
      (b : (C.S t).El (D.B (K.trans h'' (K.trans h' h)) (resR C (K.trans h' h) h'' i)
        (D.resA (K.trans h' h) h'' i (shape lv D (K.trans h' h) i x))))
      (b₁ : (C.S t).El (D₁.B (K.trans h'' h') (resR C h' h'' i₁) (D₁.resA h' h'' i₁ (shape lv D₁ h' i₁ x₁)))),
      Related (C.S t) b b₁ →
      Related (C.S t) ((children lv D (K.trans h' h) i x).f h'' b) ((children lv D₁ h' i₁ x₁).f h'' b₁)
  wf : ∀ {p : K.P} {ℓI ℓA ℓB ℓW : Nat} (lv : WLevel ℓI ℓA ℓB ℓW) (D : WSig C p ℓI ℓA ℓB) {q : K.P}
    (h : K.le q p) (i : (C.S q).El (C.resU h D.I)) (x : (C.S q).El ((F.w lv D).fam h i)),
    WAcc C toWInvData lv D h i x

end Inversions

/-- **The inversions of the formers of a full model**, and accessibility at the stages from an element of the
proposition of accessibility. -/
structure FullInv {Goal : Prop} {n : Nat} (F : FullFormers.{v, w} Goal K n) : Type (max v w) where
  nat : NatInv F.C F.nat
  sum : SumInv F.C F.sum
  quot : QuotInv F.C F.quot
  w : WInv F.C F.w
  acc : ∀ {p : K.P} {ℓ : Nat} {A : (F.C.S p).U ℓ} (R : KripkeRelation F.C A) {q : K.P} (h : K.le q p)
    (x : (F.C.S q).El (F.C.resU h A)), (F.C.S q).El ((F.acc.acc A R).fam h x) → KAcc F.C R h x

/-! ## Propositions are sieves -/

/-- **The propositions of a core are the sieves**: every sieve on a stage has a code of level `0` that has an
element exactly when the sieve contains the stage, and the code of a restricted sieve is the restriction of the
code. A code of level `0` that has an element has a chosen one (`out`): with it and extensionality of propositions,
every code of level `0` is the code of the sieve of the stages at which it has an element. -/
structure PropSieve (C : KripkeCore.{v, w} K) : Type (max v w) where
  out : ∀ {p : K.P} (A : (C.S p).U 0), Nonempty ((C.S p).El A) → (C.S p).El A
  ofSieve : ∀ {p : K.P}, Sieve K p → (C.S p).U 0
  prf : ∀ {p : K.P} (S : Sieve K p), S.1 p (K.refl p) → (C.S p).El (ofSieve S)
  holds : ∀ {p : K.P} (S : Sieve K p), (C.S p).El (ofSieve S) → S.1 p (K.refl p)
  res : ∀ {p q : K.P} (h : K.le q p) (S : Sieve K p), (C.S q).CodeEq (C.resU h (ofSieve S)) (ofSieve (Sieve.res h S))

end SheafModel
