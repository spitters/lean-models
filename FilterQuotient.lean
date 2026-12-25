/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import FilterQuotient.Bool
import FilterQuotient.Category
import FilterQuotient.Comparison
import FilterQuotient.InductiveFamily
import FilterQuotient.InductiveFamilyNatural
import FilterQuotient.Model
import FilterQuotient.NaturalModel
import FilterQuotient.Omega
import FilterQuotient.PartialValue
import FilterQuotient.Pi
import FilterQuotient.Presheaf
import FilterQuotient.Quotient
import FilterQuotient.QuotientAtIndex
import FilterQuotient.QuotientMap
import FilterQuotient.QuotientMapModel
import FilterQuotient.SetFilter
import FilterQuotient.Sigma
import FilterQuotient.Universe
import FilterQuotient.Weakening

/-!
# Filter quotients of models

The quotient of a family of models by a filter on the index type is a model with all formers and with inductive families, and
the map from the product of the family to the quotient is a strict morphism of models.
-/
