/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.KripkeCore
import Sheaf.Topology

/-!
# Dependent functions over the stages

`KripkeFunction C A B` is the type of the dependent functions from a code `A` into a family `B` at a stage: a value at every
later stage and every element of `A` there, which respects the relation and is natural along restriction. `KripkeFamily.at`
is the value of a family at an element of the stage itself.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}}

/-! ## Kripke dependent functions -/

section KDefs

variable (C : KripkeCore.{v, w} K)

/-- An element at `p` seen at `p` as an element of the restriction along `K.refl p`. -/
def atR {p : K.P} {ℓ : Nat} {A : (C.S p).U ℓ} (y : (C.S p).El A) :
    (C.S p).El (C.resU (K.refl p) A) :=
  (C.S p).cast ((C.S p).codeEq_equiv ℓ |>.symm (C.resU_refl A)) y

/-- The restriction of an element of a restricted code, as an element of the restriction along
the composite. -/
def resR {p q s : K.P} (h : K.le q p) (h' : K.le s q) {ℓ : Nat} {A : (C.S p).U ℓ}
    (y : (C.S q).El (C.resU h A)) : (C.S s).El (C.resU (K.trans h' h) A) :=
  (C.S s).cast (C.resU_trans h h' A) (C.resEl h' y)

variable {C}

/-- The value of a Kripke family at an element of the stage itself. -/
def _root_.SheafModel.KripkeFamily.at {p : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} (B : KripkeFamily C A ℓ') (x : (C.S p).El A) :
    (C.S p).U ℓ' :=
  B.fam (K.refl p) (atR C x)

variable (C)

/-- **A Kripke dependent function** over a Kripke family: a value at every later stage and every
element of the restriction of the domain there, respecting the relation and natural along
restriction. -/
structure KripkeFunction {p : K.P} {ℓ ℓ' : Nat} (A : (C.S p).U ℓ) (B : KripkeFamily C A ℓ') : Type (max v w) where
  f : ∀ {q : K.P} (h : K.le q p) (y : (C.S q).El (C.resU h A)), (C.S q).El (B.fam h y)
  resp : ∀ {q : K.P} (h : K.le q p) {y y' : (C.S q).El (C.resU h A)} (r : (C.S q).Eqv _ y y'),
    (C.S q).HEqv (B.resp h r) (f h y) (f h y')
  nat : ∀ {q s : K.P} (h : K.le q p) (h' : K.le s q) (y : (C.S q).El (C.resU h A)),
    (C.S s).HEqv (B.nat h h' y) (C.resEl h' (f h y)) (f (K.trans h' h) (resR C h h' y))

variable {C}

end KDefs

end SheafModel
