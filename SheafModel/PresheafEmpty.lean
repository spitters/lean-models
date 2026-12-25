/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.PresheafFamily

/-!
# The empty type of the presheaf model

The empty code at a stage is the sieve that contains no stage: at level `0` the sieve itself, at a positive level its
presheaf of codes. An element of it contains a proof of `False`, so the elimination into every code and its law hold
by the elimination of `False`. `presheafEmpty K` is the resulting `FullEmpty` structure on `presheafCore K`.
-/

set_option autoImplicit false

universe u

namespace SheafModel

open Sheaf Sheaf.Code

namespace PresheafModel

variable {K : BasePreorder.{u + 1}}

/-- The sieve on a stage that contains no stage. -/
def emptySieve (K : BasePreorder.{u + 1}) (p : K.P) : Sieve K p :=
  ⟨fun _ _ => False, fun _ _ _ _ f => f⟩

/-- **The empty code of every level**: the empty sieve at level `0`, its presheaf of codes at a positive level. -/
def emptyCode (K : BasePreorder.{u + 1}) (p : K.P) : (ℓ : Nat) → PU K p ℓ
  | 0 => emptySieve K p
  | _ + 1 => sieveCode (emptySieve K p)

/-- The presheaf of codes of the empty code is the one of the empty sieve, at every level. -/
theorem up_emptyCode (p : K.P) : ∀ ℓ : Nat, up (emptyCode K p ℓ) = sieveCode (emptySieve K p)
  | 0 => rfl
  | _ + 1 => rfl

/-- The empty code has no element. -/
theorem emptyCode_false {p : K.P} : ∀ {ℓ : Nat}, El₁ (up (emptyCode K p ℓ)) → False
  | 0, x => (propCode_rel (P := False) (Q := False) x.down.1 x.down.1).mp x.down.2
  | _ + 1, x => (propCode_rel (P := False) (Q := False) x.down.1 x.down.1).mp x.down.2

/-- The empty codes of two stages are related along an arrow of stages. -/
theorem emptyCode_along {p q : K.P} (h : K.le q p) :
    ∀ ℓ : Nat, CodeAlong (presheafCore K) h (emptyCode K p ℓ) (emptyCode K q ℓ)
  | 0 => (codeAlong_iff h (ℓ := 0) (emptyCode K p 0) (emptyCode K q 0)).mpr
      ((sieveCode_rel h (emptySieve K p) (emptySieve K q)).mpr fun _ _ => Iff.rfl)
  | ℓ + 1 => (codeAlong_iff h (ℓ := ℓ + 1) (emptyCode K p (ℓ + 1)) (emptyCode K q (ℓ + 1))).mpr
      ((sieveCode_rel h (emptySieve K p) (emptySieve K q)).mpr fun _ _ => Iff.rfl)

end PresheafModel

open PresheafModel

/-- **The empty type of the presheaf model**: the empty code of every level, with the elimination into every
code. -/
noncomputable def presheafEmpty (K : BasePreorder.{u + 1}) : FullEmpty (presheafCore K) where
  empty := fun p ℓ => emptyCode K p ℓ
  empty_along := fun h ℓ => emptyCode_along h ℓ
  absurd := fun _ x => (emptyCode_false x).elim
  absurd_eqv := fun _ x _ => (emptyCode_false x).elim

end SheafModel
