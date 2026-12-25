/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Bound.Core
import Constructive.Bound.Layers
import Constructive.Bound.Next
import Constructive.Bound.PowerSet
import Constructive.Choice.Instance
import Constructive.Choice.LimitStage
import Constructive.Choice.OfOrder
import Constructive.Choice.OrderSet
import Constructive.Conservativity.AnyNumber
import Constructive.Conservativity.Choice
import Constructive.Conservativity.Collection
import Constructive.Conservativity.Consistency
import Constructive.Conservativity.Levels
import Constructive.Conservativity.Propext
import Constructive.Conservativity.Relative
import Constructive.Conservativity.Replace
import Constructive.Conservativity.Usable
import Constructive.HornClauses.CodeTree
import Constructive.HornClauses.Complete
import Constructive.HornClauses.DerivableSet
import Constructive.HornClauses.Program
import Constructive.HornClauses.Rules
import Constructive.HornClauses.Sound
import Constructive.HornClauses.Tables
import Constructive.HornClauses.TreeSet
import Constructive.Interpretation.Arithmetic
import Constructive.Interpretation.Choice
import Constructive.Interpretation.Coherence
import Constructive.Interpretation.Interface
import Constructive.Interpretation.Irrelevance
import Constructive.Interpretation.LargeVariables
import Constructive.Interpretation.Nat
import Constructive.Interpretation.Occurrence
import Constructive.Interpretation.Pi
import Constructive.Interpretation.Quotient
import Constructive.Interpretation.Sigma
import Constructive.Interpretation.Soundness
import Constructive.Interpretation.Substitution
import Constructive.Interpretation.Sum
import Constructive.Majorant.BoundedStatement
import Constructive.Majorant.Bounds
import Constructive.Majorant.CodeSyntax
import Constructive.Majorant.EvaluationSet
import Constructive.Majorant.GroundOperations
import Constructive.Majorant.HeadReduction
import Constructive.Majorant.Leaves
import Constructive.Majorant.OperationFormulas
import Constructive.Majorant.OperationSets
import Constructive.Majorant.Separation
import Constructive.Majorant.Skeleton
import Constructive.Majorant.UniverseOperations
import Constructive.Majorant.UniverseSeparation
import Constructive.Majorant.UniverseTower
import Constructive.Majorant.Valuation
import Constructive.Model.Arithmetic
import Constructive.Model.Formers
import Constructive.Model.Graph
import Constructive.Model.GraphOperations
import Constructive.Model.Instance
import Constructive.Model.LeastElement
import Constructive.Model.Pi
import Constructive.Model.Quotient
import Constructive.Model.Recursion
import Constructive.Model.Separation
import Constructive.Model.Sets
import Constructive.Model.Sum
import Constructive.TypeTheory.Axioms
import Constructive.TypeTheory.LevelZero
import Constructive.TypeTheory.Shape
import Constructive.TypeTheory.ShapeConditions
import Constructive.TypeTheory.Syntax
import Constructive.Universes.Chain
import Constructive.Universes.ClosedStage
import Constructive.Universes.Instance
import Constructive.Universes.Interface
import Constructive.Universes.Layers
import Constructive.Universes.Limit
import Constructive.Universes.Model
import Constructive.Universes.Omega
import Constructive.Universes.Soundness
import Constructive.Universes.Validity

/-!
# A type theory with `propext` and `choice`

A type theory with annotated terms, its interpretation in the constructible hierarchy relative to a modality, and the theorems
on `Π⁰₂` statements and on consistency (`Constructive.Conservativity`).
-/
