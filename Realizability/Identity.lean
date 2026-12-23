/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.NaturalModel
import Cwf.Formers2

/-!
# Identity types of assemblies

`Id T a b` is the proposition that the sections `a` and `b` are equal, and every value realizes it. This
is the equalizer of two maps of assemblies (van Oosten, *Realizability*, §1.5). A term of the identity
type makes the two terms equal, so the model satisfies the reflection rule.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- **Identity types** in the natural model of assemblies. -/
def idF : (assemblyCwF P).ExtIdAll where
  Id _ a b := ⟨fun γ => nabla P (HEq (a.sec γ) (b.sec γ)), fun _ _ => ⟨_, rfl⟩⟩
  subTy_Id _ _ _ _ := rfl
  refl _ a := ⟨⟨fun γ => nabla P (HEq (a.sec γ) (a.sec γ)), fun _ _ => ⟨_, rfl⟩⟩,
    fun _ => ⟨⟨HEq.rfl⟩⟩, Tracked.toNablaLike (fun _ _ _ h => h) _⟩
  tp_refl _ _ _ := rfl
  eq_of_id T a b e ha hb he := by
    obtain ⟨Te, se, te⟩ := e
    cases he
    exact Tm.ext' (ha.trans hb.symm) fun γ => (se γ).down.down

end Realizability
