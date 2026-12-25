/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
module

public import Mathlib.SetTheory.Ordinal.Principal
public import Mathlib.Logic.Small.List

/-!
# The modules of Mathlib used by the hierarchy along the ordinals of a universe

Ordinals and small lists. Only `Constructible.OrdinalStages` imports this module; the other files of this library import
Mathlib through `Constructible.Imports`, and do not depend on the theory of ordinals.
-/
