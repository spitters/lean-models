/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.KripkeTopology

/-!
# Restriction of dependent functions

A Kripke dependent function restricts to every later stage (`KripkeFunction.res`); a code gives a constant family
(`constFamily`).
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}}


/-- **The restriction of a Kripke dependent function** to a later stage, over the restricted
family. -/
def KripkeFunction.res {C : KripkeCore.{v, w} K} {p q : K.P} {ℓ ℓ' : Nat} {A : (C.S p).U ℓ} {B : KripkeFamily C A ℓ'}
    (f : KripkeFunction C A B) (hq : K.le q p) : KripkeFunction C (C.resU hq A) (B.res hq) where
  f := fun {_} h' y => f.f (K.trans h' hq) ((C.S _).cast (C.resU_trans hq h' A) y)
  resp := fun {_} h' {_ _} r => f.resp (K.trans h' hq) ((C.S _).cast_eqv _ r)
  nat := fun {_ _} h' h'' _ => Related.hEqv (Related.trans ⟨_, f.nat (K.trans h' hq) h'' _⟩ ⟨_, f.resp _
    (Related.eqv (Related.trans (Related.symm (Related.cast _ _)) (Related.trans (C.resEl_related h'' (Related.symm (Related.cast _ _)))
      (Related.trans (Related.cast _ _) (Related.cast _ _)))))⟩) _

/-! ## Constant families -/

/-- The constant Kripke family of a code. -/
def constFamily (C : KripkeCore.{v, w} K) {p : K.P} {ℓ ℓ' : Nat} (A : (C.S p).U ℓ) (X : (C.S p).U ℓ') :
    KripkeFamily C A ℓ' where
  fam hq _ := C.resU hq X
  resp := fun {_} _ {_ _} _ => (C.S _).codeEq_refl _
  nat hq h' _ := C.resU_trans hq h' X

end SheafModel
