/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.Sigma
import Realizability.Identity
import Realizability.Empty
import Realizability.Quotient
import Realizability.Proposition
import Realizability.Universe
import Realizability.Bool
import Cwf.Model
import Realizability.CombinatoryAlgebra
import Realizability.ApplicativeStructure
import Cwf.Formers

/-!
# The realizability model

`assemblyModel P` is the realizability model over a partial combinatory algebra `P`: the natural model of
families of assemblies with `Π`, `Σ`, identity types, `False`, quotients and a type of two elements,
where the types of level `0` satisfy proof irrelevance and propositional extensionality
(`RealizabilityModel`). It does not use `Classical.choice`.

The structure `RealizabilityModel` is `Cwf.Model` without universes and without the classifier of
subsingleton types. Neither can be added to this natural model:

* it has no universes, over any algebra (`no_model`);
* it has no classifier of all subsingleton types when the algebra has two distinct values
  (`no_omegaF`).

References: van Oosten, *Realizability: an introduction to its categorical side* (2008); Streicher,
*Semantics of type theory* (1991).
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u v w

/-- **The structure of the realizability model**: `Model` without the universe
tower and with `Ω` reduced to its equational laws. -/
structure RealizabilityModel (C : Cat.{u, v}) : Type (max u v (w + 1)) where
  /-- The natural model. -/
  toCwF : CwF.{u, v, w} C
  /-- `Π`-types. -/
  pi : toCwF.PiF Level.imax
  /-- `Σ`-types. -/
  sig : toCwF.SigF
  /-- Identity types. -/
  id : toCwF.ExtIdAll
  /-- The empty proposition. -/
  empty : toCwF.EmptyF
  /-- Quotients. -/
  quot : toCwF.QuotF
  /-- `Bool`: a type of two elements with elimination into every family. -/
  boolF : toCwF.BoolF
  /-- Proof irrelevance for the types of level `0`. -/
  prop_irrel : ∀ {Γ : C.Obj} (s t : toCwF.Tm 0 Γ), toCwF.tp s = toCwF.tp t → s = t
  /-- `propext` for the types of level `0`. -/
  prop_ext : ∀ {Γ : C.Obj} (P Q : toCwF.Ty 0 Γ) (f : toCwF.Tm 0 (toCwF.ext Γ P))
    (g : toCwF.Tm 0 (toCwF.ext Γ Q)), toCwF.tp f = toCwF.subTy (toCwF.p P) Q →
    toCwF.tp g = toCwF.subTy (toCwF.p Q) P → P = Q

/-- The part of a `Model` that a `RealizabilityModel` keeps. -/
def RealizabilityModel.ofModel {C : Cat.{u, v}} (M : Model.{u, v, w} C) : RealizabilityModel.{u, v, w} C where
  toCwF := M.toCwF
  pi := M.pi
  sig := M.sig
  id := M.id
  empty := M.empty
  quot := M.quot
  boolF := M.boolF
  prop_irrel := M.omega.prop_irrel
  prop_ext := M.omega.prop_ext

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- **The realizability model over the PCA `P`.** -/
def assemblyModel : RealizabilityModel (assemblyCat.{u, w} P) where
  toCwF := assemblyCwF P
  pi := pi P
  sig := sig P
  id := idF P
  empty := emptyF P
  quot := quot P
  boolF := boolF P
  prop_irrel := omega_prop_irrel P
  prop_ext := omega_prop_ext P

/-- **No `Model` extends the natural model of families of assemblies.** -/
theorem no_model (M : Model (assemblyCat.{u, w} P)) (h : M.toCwF = assemblyCwF P) : False :=
  univ_false P (h ▸ M.univ)

/-- **No `Ω` with the classifier of all subsingletons** over a PCA with two distinct values. -/
theorem no_omegaF {c₀ c₁ : A.V} (h₀ : P.D c₀) (h₁ : P.D c₁) (hne : c₀ ≠ c₁)
    (O : (assemblyCwF.{u, w} P).OmegaF) (hT : O.NoContentTotal) : False :=
  omegaF_false P c₀ c₁ h₀ h₁ hne O hT

end Realizability
