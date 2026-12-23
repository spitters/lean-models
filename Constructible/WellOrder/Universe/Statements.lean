/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.Codes

/-!
# The statements of `exists_addSet` and `exists_codeOrderSet` over a universe

The graph of addition (`NatStages.IsAddSet`) and the order of the codes of formulas (`NatStages.IsCodeOrderSet`),
relative to `[Truth]` and over a universe `M : Univ V S` with numerals `N : M.NatStages`, and the propositions that
these are sets (`NatStages.AddSetAt`, `NatStages.CodeOrderSetAt`). These propositions are the conclusions of
`NatStages.exists_addSet` (`Constructible.WellOrder.Universe.Addition`) and `NatStages.exists_codeOrderSet`
(`Constructible.WellOrder.Universe.CodeOrderSet`), the general forms of `L.exists_addSet` and
`L.exists_codeOrderSet`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form)
open Truth

variable [Truth] {V S : Type u} {M : Univ V S}

/-- `A` is the graph of addition on the numerals. -/
def IsAddSet (N : M.NatStages) (A : S) : Prop :=
  ∀ p, M.mem p A ↔ J (∃ a b q, M.IsPair q (N.numeral a) (N.numeral b) ∧ M.IsPair p q (N.numeral (a + b)))

/-- `E` is the order of the codes of formulas: the pairs `(c, d)` of codes of `φ`, `ψ` with `Rel.formLt φ ψ`. -/
def IsCodeOrderSet (N : M.NatStages) (E : S) : Prop :=
  ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ Rel.formLt φ ψ)

/-- The statement of `exists_addSet`: the graph of addition on the numerals is a set, in every stage
after `μ`. -/
def AddSetAt (N : M.NatStages) (μ : V) : Prop :=
  J (∃ A, N.IsAddSet A ∧ ∀ w', M.o.lt μ w' → M.stageLt w' A)

/-- The statement of `exists_codeOrderSet`: the order of the codes of formulas is a set, in every stage
after `μ`. -/
def CodeOrderSetAt (N : M.NatStages) (μ : V) : Prop :=
  J (∃ E, (∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ Rel.formLt φ ψ)) ∧
    ∀ w', M.o.lt μ w' → M.stageLt w' E)

end Constructible.Univ.NatStages
