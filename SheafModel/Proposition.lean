/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.NaturalModel

/-!
# The level of propositions

The types of level `0` are the closed sieves, and a term of a closed sieve is a proof that it contains the stage itself
(`omegaTm`, `omegaTp`). Two proofs of a proposition are related (`omegaProp`). This is the generic subobject `1 → Ω_J` of the
sheaves (Mac Lane and Moerdijk, *Sheaves in Geometry and Logic*, V.2).
-/

set_option autoImplicit false

namespace SheafModel

universe v

open Sheaf

variable {K : BasePreorder.{v}} [Topology K]

/-- **The true closed sieves**: a closed sieve containing the stage, related along `h` when the
sieves are. -/
@[reducible] def omegaTm (K : BasePreorder.{v}) [Topology K] : SetoidPresheaf.{v, v} K where
  V p := {S : (SetoidPresheaf.omegaClosed K).V p // S.1.1 p (K.refl p)}
  R h S T := (SetoidPresheaf.omegaClosed K).R h S.1 T.1
  R_refl p S := (SetoidPresheaf.omegaClosed K).R_refl p S.1
  R_symm e := (SetoidPresheaf.omegaClosed K).R_symm e
  R_trans e e' := (SetoidPresheaf.omegaClosed K).R_trans e e'
  res h S := ⟨(SetoidPresheaf.omegaClosed K).res h S.1, S.1.1.2 _ _ (K.refl _) h S.2⟩
  res_R h S := (SetoidPresheaf.omegaClosed K).res_R h S.1
  R_func e e' := (SetoidPresheaf.omegaClosed K).R_func e e'

/-- The projection of a true closed sieve to the sieve. -/
def omegaTp (K : BasePreorder.{v}) [Topology K] : SetoidPresheaf.Hom (omegaTm K) (SetoidPresheaf.omegaClosed K) where
  map _ S := S.1
  rel e := e

/-- **`PropStructure` holds for `Ω_J`**. -/
def omegaProp : PropStructure (omegaTp K) where
  toΩ := SetoidPresheaf.Hom.id _
  ofΩ := SetoidPresheaf.Hom.id _
  to_of p S := (SetoidPresheaf.omegaClosed K).R_refl p S
  of_to p S := (SetoidPresheaf.omegaClosed K).R_refl p S
  inhab {p} A h := ⟨⟨A, h⟩, (SetoidPresheaf.omegaClosed K).R_refl p A⟩
  holds {p} _ a e := ((e p (K.refl p)).1 a.2)
  irrel a b _ := fun _ h' =>
    ⟨fun _ => b.1.1.2 _ _ (K.refl _) h' b.2, fun _ => a.1.1.2 _ _ (K.refl _) h' a.2⟩

end SheafModel
