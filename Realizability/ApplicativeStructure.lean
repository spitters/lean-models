/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/

/-!
# Applicative structures

An applicative structure is a type of values with a partial application, given as a relation: `app f a v`
says that `f` applied to `a` returns `v`. In general the application need not be total or
deterministic; `Det` states that it is deterministic.
-/

universe u

/-- An applicative structure: values and a partial application, as a result relation. -/
structure ApplicativeStructure where
  /-- The values. -/
  V : Type u
  /-- `app f a v`: `f` applied to `a` returns `v`. -/
  app : V → V → V → Prop

namespace ApplicativeStructure

variable {A : ApplicativeStructure.{u}}

/-- Application is deterministic. -/
def Det (A : ApplicativeStructure.{u}) : Prop :=
  ∀ {f a v v' : A.V}, A.app f a v → A.app f a v' → v = v'

end ApplicativeStructure
