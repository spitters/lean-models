/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.Empty
import Realizability.Proposition

/-!
# Excluded middle in the realizability model

A type of level `0` is a family of assemblies in which every value realizes every element. So a proposition over `Γ` has a
proof as soon as it is inhabited at every element of `Γ` (`exists_tm_iff`), and excluded middle in Lean gives excluded middle
for the propositions of the model (`excludedMiddle`).

The model has no universes, so the statement does not quantify over the propositions inside the model. It is stated for every
proposition `Pp` over every context, with the elimination rule of the disjunction `Pp ∨ ¬ Pp` into every proposition `R` over
the same context. The proof has no computational content: every value realizes it. It does not decide `Pp` in a type of
positive level. Compare the double negation closed propositions in van Oosten, *Realizability: an introduction to its
categorical side* (2008), §1.5.
-/

namespace Realizability

open Cwf ApplicativeStructure

universe u w

variable {A : ApplicativeStructure.{u}} (P : A.PCA)

/-- A proposition over `Γ` has a proof when it is inhabited at every point. -/
theorem exists_tm_iff {Γ : Assembly.{u, w} P} (Q : (assemblyCwF P).Ty 0 Γ) :
    (∃ t : (assemblyCwF P).Tm 0 Γ, (assemblyCwF P).tp t = Q) ↔ ∀ γ, Nonempty (Q.1 γ).X := by
  constructor
  · rintro ⟨t, rfl⟩ γ
    exact ⟨t.sec γ⟩
  · intro h
    exact ⟨⟨Q, fun γ => nablaElem (Q.2 rfl γ) (h γ),
      Tracked.toNablaLike (fun γ _ _ ha => nabla_R (Q.2 rfl γ) _ _ ha) _⟩, rfl⟩

/-- The implication `X → Y` of propositions over `Γ`. -/
def arrowTy {Γ : Assembly.{u, w} P} (X Y : (assemblyCwF P).Ty 0 Γ) : (assemblyCwF P).Ty 0 Γ :=
  (pi P).Pi X ((assemblyCwF P).subTy ((assemblyCwF P).p X) Y)

theorem nonempty_arrowTy {Γ : Assembly.{u, w} P} (X Y : (assemblyCwF P).Ty 0 Γ) (γ : Γ.X) :
    Nonempty ((arrowTy P X Y).1 γ).X ↔ (Nonempty (X.1 γ).X → Nonempty (Y.1 γ).X) :=
  ⟨fun ⟨h⟩ ⟨x⟩ => h.down.down x, fun h => ⟨⟨⟨fun x => h ⟨x⟩⟩⟩⟩⟩

/-- **Excluded middle in the realizability model**: for propositions `Pp` and `R` over `Γ`, a proof of
`(Pp → R) → (¬ Pp → R) → R`. -/
theorem excludedMiddle {Γ : Assembly.{u, w} P} (Pp R : (assemblyCwF P).Ty 0 Γ) :
    ∃ t : (assemblyCwF P).Tm 0 Γ, (assemblyCwF P).tp t =
      arrowTy P (arrowTy P Pp R)
        (arrowTy P (arrowTy P (arrowTy P Pp ((emptyF P).Empty Γ)) R) R) := by
  refine (exists_tm_iff P _).mpr fun γ => ?_
  rw [nonempty_arrowTy, nonempty_arrowTy, nonempty_arrowTy, nonempty_arrowTy, nonempty_arrowTy]
  intro h₁ h₂
  by_cases hp : Nonempty (Pp.1 γ).X
  · exact h₁ hp
  · exact h₂ fun hx => (hp hx).elim

end Realizability
