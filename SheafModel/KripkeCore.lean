/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.SetoidCore
import SheafModel.Axioms
import Sheaf.Presheaf

/-!
# A setoid model at every stage of a preorder

* `Related`: elements of two codes of one level are related when the codes are equal and the elements are related along the
  cast.
* `KripkeCore K`: a `SetoidCore` at every stage of the preorder `K`, with restriction of codes and of elements along `q ≤ p`,
  functorial up to the relations, and proof irrelevance at level `0`.
* `KripkeFamily`: a family of codes over a code `A` at `p` gives a code at every later stage `q` for every element of the
  restriction of `A` to `q`. It respects the relation and is natural along restriction.

An element of a `Π`-type at a stage has a value at every later stage, as in the Kripke semantics of implication.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

/-! ## Heterogeneous relation in a setoid model -/

section Related

variable (S : SetoidCore.{w})

/-- Elements of two codes of one level are related: the codes are equal and the elements related
along the cast. -/
def Related {ℓ : Nat} {A B : S.U ℓ} (x : S.El A) (y : S.El B) : Prop := ∃ c : S.CodeEq A B, S.HEqv c x y

variable {S}

theorem Related.refl {ℓ : Nat} {A : S.U ℓ} (x : S.El A) : Related S x x :=
  ⟨S.codeEq_refl A, S.cast_refl _ x⟩

theorem Related.symm {ℓ : Nat} {A B : S.U ℓ} {x : S.El A} {y : S.El B} (h : Related S x y) : Related S y x :=
  h.elim fun c r => ⟨(S.codeEq_equiv ℓ).symm c, S.hEqv_symm c _ r⟩

theorem Related.trans {ℓ : Nat} {A B C : S.U ℓ} {x : S.El A} {y : S.El B} {z : S.El C}
    (h : Related S x y) (h' : Related S y z) : Related S x z :=
  h.elim fun c r => h'.elim fun c' r' =>
    ⟨(S.codeEq_equiv ℓ).trans c c', S.hEqv_trans c c' _ r r'⟩

theorem Related.cast {ℓ : Nat} {A B : S.U ℓ} (c : S.CodeEq A B) (x : S.El A) : Related S x (S.cast c x) :=
  ⟨c, S.eqv_refl _ _⟩

theorem Related.of_eqv {ℓ : Nat} {A : S.U ℓ} {x y : S.El A} (h : S.Eqv A x y) : Related S x y :=
  ⟨S.codeEq_refl A, S.eqv_trans (S.cast_refl _ x) h⟩

theorem Related.eqv {ℓ : Nat} {A : S.U ℓ} {x y : S.El A} (h : Related S x y) : S.Eqv A x y :=
  h.elim fun c r => (S.hEqv_refl_iff c x y).mp r

theorem Related.codeEq {ℓ : Nat} {A B : S.U ℓ} {x : S.El A} {y : S.El B} (h : Related S x y) :
    S.CodeEq A B :=
  h.elim fun c _ => c

theorem Related.hEqv {ℓ : Nat} {A B : S.U ℓ} {x : S.El A} {y : S.El B} (h : Related S x y)
    (c : S.CodeEq A B) : S.HEqv c x y :=
  h.elim fun _ r => r

end Related

/-! ## Codes and elements at every stage -/

/-- **Setoid models at the stages of a preorder, with restriction.** -/
structure KripkeCore (K : BasePreorder.{v}) : Type (max v (w + 1)) where
  /-- The setoid model at a stage. -/
  S : K.P → SetoidCore.{w}
  /-- Restriction of codes. -/
  resU : ∀ {p q : K.P}, K.le q p → ∀ {ℓ : Nat}, (S p).U ℓ → (S q).U ℓ
  /-- Restriction of elements. -/
  resEl : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A : (S p).U ℓ}, (S p).El A → (S q).El (resU h A)
  resU_congr : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A B : (S p).U ℓ},
    (S p).CodeEq A B → (S q).CodeEq (resU h A) (resU h B)
  resEl_hEqv : ∀ {p q : K.P} (h : K.le q p) {ℓ : Nat} {A B : (S p).U ℓ} (c : (S p).CodeEq A B)
    {x : (S p).El A} {y : (S p).El B}, (S p).HEqv c x y →
      (S q).HEqv (resU_congr h c) (resEl h x) (resEl h y)
  resU_refl : ∀ {p : K.P} {ℓ : Nat} (A : (S p).U ℓ), (S p).CodeEq (resU (K.refl p) A) A
  resEl_refl : ∀ {p : K.P} {ℓ : Nat} {A : (S p).U ℓ} (x : (S p).El A),
    (S p).HEqv (resU_refl A) (resEl (K.refl p) x) x
  resU_trans : ∀ {p q s : K.P} (h : K.le q p) (h' : K.le s q) {ℓ : Nat} (A : (S p).U ℓ),
    (S s).CodeEq (resU h' (resU h A)) (resU (K.trans h' h) A)
  resEl_trans : ∀ {p q s : K.P} (h : K.le q p) (h' : K.le s q) {ℓ : Nat} {A : (S p).U ℓ}
    (x : (S p).El A), (S s).HEqv (resU_trans h h' A) (resEl h' (resEl h x)) (resEl (K.trans h' h) x)
  /-- Proof irrelevance at level `0`, at every stage. -/
  prop_irrel : ∀ {p : K.P} {A : (S p).U 0} (x y : (S p).El A), (S p).Eqv A x y

variable {K : BasePreorder.{v}}

namespace KripkeCore

variable (C : KripkeCore.{v, w} K)

theorem resEl_related {p q : K.P} (h : K.le q p) {ℓ : Nat} {A B : (C.S p).U ℓ} {x : (C.S p).El A}
    {y : (C.S p).El B} (r : Related (C.S p) x y) : Related (C.S q) (C.resEl h x) (C.resEl h y) :=
  r.elim fun c r => ⟨_, C.resEl_hEqv h c r⟩

theorem resEl_refl_related {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (x : (C.S p).El A) :
    Related (C.S p) (C.resEl (K.refl p) x) x :=
  ⟨_, C.resEl_refl x⟩

theorem resEl_trans_related {p q s : K.P} (h : K.le q p) (h' : K.le s q) {ℓ : Nat} {A : (C.S p).U ℓ}
    (x : (C.S p).El A) : Related (C.S s) (C.resEl h' (C.resEl h x)) (C.resEl (K.trans h' h) x) :=
  ⟨_, C.resEl_trans h h' x⟩

end KripkeCore

/-- **A Kripke family of codes** of level `ℓ'` over a code `A` at stage `p`: a code at every later
stage `q` for every element of the restriction of `A` to `q`, respecting the relation and natural
along restriction. -/
structure KripkeFamily (C : KripkeCore.{v, w} K) {p : K.P} {ℓ : Nat} (A : (C.S p).U ℓ) (ℓ' : Nat) :
    Type (max v w) where
  fam : ∀ {q : K.P} (h : K.le q p), (C.S q).El (C.resU h A) → (C.S q).U ℓ'
  resp : ∀ {q : K.P} (h : K.le q p) {x y : (C.S q).El (C.resU h A)}, (C.S q).Eqv _ x y →
    (C.S q).CodeEq (fam h x) (fam h y)
  nat : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (x : (C.S q).El (C.resU h A)),
    (C.S s).CodeEq (C.resU h' (fam h x))
      (fam (K.trans h' h) ((C.S s).cast (C.resU_trans h h' A) (C.resEl h' x)))

namespace KripkeFamily

variable {C : KripkeCore.{v, w} K}

/-- The values of a Kripke family at related elements of possibly different restrictions are
equal codes. -/
theorem resp_related {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (B : KripkeFamily C A ℓ') {q : K.P}
    (h h' : K.le q p) {x : (C.S q).El (C.resU h A)} {y : (C.S q).El (C.resU h' A)}
    (r : Related (C.S q) x y) : (C.S q).CodeEq (B.fam h x) (B.fam h' y) :=
  B.resp h (Related.eqv r)

/-- **The restriction of a Kripke family** to a later stage. -/
def res {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (B : KripkeFamily C A ℓ') (h : K.le q p) :
    KripkeFamily C (C.resU h A) ℓ' where
  fam h' y := B.fam (K.trans h' h) ((C.S _).cast (C.resU_trans h h' A) y)
  resp := fun {_} _ {_ _} r => B.resp _ ((C.S _).cast_eqv _ r)
  nat h' h'' y := by
    refine (C.S _).codeEq_equiv _ |>.trans (B.nat (K.trans h' h) h'' _) (B.resp_related _ _ ?_)
    exact Related.trans (Related.symm (Related.cast _ _)) (Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _)))
      (Related.trans (Related.cast _ _) (Related.cast _ _)))

end KripkeFamily

end SheafModel
