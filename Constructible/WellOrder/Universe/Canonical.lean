/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.Main

/-!
# Canonical numerals, relative to `[Truth]`

The general form of `L.OmegaLeLimits`, `L.omegaLeLimits_of_canonical` (`Constructible.WellOrder.OrderFormula`) and
`L.exists_canonical` (`Constructible.WellOrder.Canonical`), relative to `[Truth]` and over a universe.
With unique choice and no last stage, if some nonzero limit stage exists, the numerals can be placed at the
finite stages below the first nonzero limit `ω₀`, with `ω` at `ω₀`, and then every nonzero limit stage lies at or
above the stage of `ω`. The construction is the one in the proof of `UnivC.condensation` (`Constructible.Condensation.Main`).
-/

set_option linter.concreteInstances false

universe u

open Truth

namespace Constructible.Univ.NatStages

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages)

/-- Every nonzero limit stage lies at or above the stage of `ω`. -/
def OmegaLeLimits : Prop := ∀ l : V, M.o.IsLimit l → (∃ v, M.o.lt v l) → M.o.le N.om l

/-- **`OmegaLeLimits` holds for canonical numerals**: with `ω₀` the first nonzero limit (the stages below it finite)
and `N.om ≤ ω₀`. -/
theorem omegaLeLimits_of_canonical {ω₀ : V} (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v) (hom : M.o.le N.om ω₀) :
    N.OmegaLeLimits := by
  intro l hl hne
  jcases M.o.tri l ω₀ with h | h | h
  · exact absurd' (hfirst l h l (M.o.le_refl l) ⟨hl, hne⟩)
  · rw [h]
    exact hom
  · exact M.o.le_of_lt (M.o.lt_of_le_of_lt hom h)

end Constructible.Univ.NatStages

namespace Constructible.UnivC

open Constructible.Univ

variable [Truth] {V S : Type u} (M : UnivC V S)

/-- **Canonical numerals**: when there is no last stage and some nonzero limit stage exists, some numerals satisfy
`OmegaLeLimits`. -/
theorem exists_canonical (noLast : ∀ v, J (∃ w, M.o.lt v w)) {δ : V} (hδ : M.o.IsLimit δ) (hne : ∃ v, M.o.lt v δ) :
    J (∃ N : M.toUniv.NatStages, N.OmegaLeLimits) := by
  jobtain ⟨ω₀, ⟨hω₀, hne₀⟩, hmin⟩ := Modal.exists_min M.o.lt M.o.wf
    (fun w => M.o.IsLimit w ∧ ∃ v, M.o.lt v w) (ret ⟨δ, hδ, hne⟩)
  have hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v := fun v hv w hw hl => hmin w hl (M.o.lt_of_le_of_lt hw hv)
  jobtain ⟨b₀, _, hb₀⟩ := Modal.exists_min M.o.lt M.o.wf (fun _ => True) (ret ⟨δ, trivial⟩)
  have hb₀ω : M.o.lt b₀ ω₀ := by
    obtain ⟨v, hv⟩ := hne₀
    exact M.o.lt_of_le_of_lt (le_of_not_lt (hb₀ v trivial)) hv
  letI := M.completeV
  let N : M.toUniv.NatStages := M.natStages (M.o.iota noLast b₀) (M.o.iota_mono noLast b₀) ω₀
    (M.o.iota_lt_limit noLast hω₀ hb₀ω)
  exact ret ⟨N, N.omegaLeLimits_of_canonical hfirst (M.o.le_refl ω₀)⟩

end Constructible.UnivC
