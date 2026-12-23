/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.NaturalModel
import Cwf.Formers2

/-!
# The empty proposition

The empty proposition is the assembly `nabla P False`. A context with a term of this type has no
elements, so the elimination into every type and its uniqueness hold.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- **The empty proposition** in the natural model of assemblies. -/
def emptyF : (assemblyCwF P).EmptyF where
  Empty _ := ⟨fun _ => nabla P False, fun _ _ => ⟨_, rfl⟩⟩
  subTy_Empty _ := rfl
  absurd T e he := ⟨T, fun γ => ((castCarrier he γ (e.sec γ)).down.down).elim,
    ⟨P.k, P.k_D, fun γ _ _ => ((castCarrier he γ (e.sec γ)).down.down).elim⟩⟩
  tp_absurd _ _ _ := rfl
  absurd_unique _ e he _ ht :=
    Tm.ext' ht fun γ => ((castCarrier he γ (e.sec γ)).down.down).elim

end Realizability
