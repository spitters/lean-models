/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Cwf.Imports
import Cwf.Quot
import Cwf.Bool

/-!
# Models of Lean's type theory in a category

`Model C` collects the formers of Lean's type theory over one natural model in the category `C`: the
universe tower (`Univ`), the universe `Ω` of propositions (`OmegaF`: proof irrelevance, the
classifier of the subsingleton types without computational content, where the model says which types these are,
uniqueness of the classifying proposition), `Π` with the level rule
`Level.imax` (`PiF`), `Σ` (`SigF`), identity types with reflection (`ExtIdAll`), the empty
proposition with elimination into every type (`EmptyF`), quotients (`QuotF`) and a type of two
elements (`BoolF`).

The truth values of a model are its types of level `0` over the terminal object, that is, the global
elements of `Ω` (`omegaEquiv`). They need not form `Prop`: in a product of two models they are pairs
of propositions.

The interpretation of types over a context is that of Hofmann, *Syntax and semantics of dependent
types* (1997), with the representable maps `tp : Tm ℓ → Ty ℓ` of Awodey, *Natural models of homotopy
type theory* (MSCS 2018).
-/

namespace Cwf

universe u v w

/-- **A model of Lean's type theory internal to the category `C`.** -/
structure Model (C : Cat.{u, v}) : Type (max u v (w + 1)) where
  /-- The natural model: contexts, types, terms, context extension. -/
  toCwF : CwF.{u, v, w} C
  /-- The universe tower. -/
  univ : toCwF.Univ
  /-- `Ω`: propositions, proof irrelevance, the classifier of the subsingletons in `OmegaF.NoContent`. -/
  omega : toCwF.OmegaF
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
  /-- `Bool`: a type of two elements with elimination into every family (the constructor tags of
  inductive families with two constructors). -/
  boolF : toCwF.BoolF

namespace Model

variable {C : Cat.{u, v}} (M : Model.{u, v, w} C)

/-- `Ω` over a context: the universe of level `0`. -/
def omegaTy (Γ : C.Obj) : M.toCwF.Ty 1 Γ := M.univ.U 0 Γ

/-- The terms of `Ω` over `Γ`. -/
def OmegaTm (Γ : C.Obj) : Type w := {a : M.toCwF.Tm 1 Γ // M.toCwF.tp a = M.omegaTy Γ}

/-- **The terms of `Ω` are the propositions**: over every context, the terms of `Ω` correspond
to the types of level `0` (by the universe's decoding). Over the terminal object these are the
truth values of the model. -/
def omegaEquiv (Γ : C.Obj) : M.OmegaTm Γ ≃ M.toCwF.Ty 0 Γ where
  toFun a := M.univ.el a.1 a.2
  invFun P := ⟨M.univ.code P, M.univ.tp_code P⟩
  left_inv a := Subtype.ext (M.univ.code_el a.1 a.2)
  right_inv P := M.univ.el_code P _

end Model

end Cwf
