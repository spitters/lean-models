/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.CodeCast

/-!
# Codes that name a setoid

`CodedSetoid` is the type of the codes that are equal to themselves, with their carriers.
-/

set_option autoImplicit false

universe u

namespace Sheaf.Setoid

open Sheaf.Code

/-- A code equal to itself, with its carrier. -/
abbrev CodedSetoid : Type (u + 1) := (A : Type u) × {a : Code A // a.eq a}

/-- The carrier of a code. -/
abbrev CodedSetoid.carrier (a : CodedSetoid.{u}) : Type u := a.1

/-- The code. -/
abbrev CodedSetoid.code (a : CodedSetoid.{u}) : Code a.carrier := a.2.1

end Sheaf.Setoid
