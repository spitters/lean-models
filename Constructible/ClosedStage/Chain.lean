/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.ClosedStage.Existence

/-!
# One more universe gives one more closed stage

`Ω_i`, as a well-order in `Type (i+1)`, has an order type in `Ω_{i+1}`. So an embedding of `Ω_{i+1}`
as an initial segment of `Θ` restricts to one of `Ω_i` (`OmegaIn.down`), and one `L Θ` serves both.

* `L.stages_one`: **excluded middle and unique choice give one closed stage** below `Ω_i`;
* `L.stages_succ`: **the step from `N` closed stages to `N + 1`**: from the universe `i` to `i + 1`,
  with unique choice at `i`, `i + 1` and `i + 2`.

A universe level is not a term of Lean, so the two theorems give `N` closed stages for each numeral
`N`, and not a statement for all `N`.

Counterpart: the hierarchy of inaccessible cardinals in the set models of type theory with universes
(Werner, *Sets in types, types in sets*; Carneiro, *The type theory of Lean*).
-/

namespace Constructible.Hierarchy

universe i v

section Down

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type i, Subsingleton α → Nonempty α → α)
  {Θ : Type v} {o : WO Θ}

/-- `Ω_i` as a well-order in `Type (i+1)`. -/
def omegaType : WellOrderType.{i + 1} := ⟨Omega.{i}, Omega.wo em uc⟩

/-- **The embedding of `Ω_i` obtained from one of `Ω_{i+1}`**; its bound is the order type of
`Ω_i`. -/
def OmegaIn.down (E : OmegaIn.{i + 1} o) : OmegaIn.{i} o where
  e x := E.e (Omega.mk ((omegaType em uc).seg x))
  t := E.e (Omega.mk (omegaType em uc))
  lt_iff x y := by
    refine (E.lt_iff _ _).trans ⟨fun h => ?_, fun h => Omega.seg_mono (omegaType em uc) h⟩
    rcases Omega.lt_tri em uc x y with h1 | h1 | h1
    · exact h1
    · rw [h1] at h
      exact absurd h (Omega.irrefl _)
    · exact absurd (Omega.lt_trans h (Omega.seg_mono (omegaType em uc) h1)) (Omega.irrefl _)
  range θ := by
    constructor
    · intro h
      obtain ⟨y, rfl⟩ := (E.range θ).1 (o.trans h ((E.range _).2 ⟨_, rfl⟩))
      obtain ⟨a, rfl⟩ := (Omega.lt_mk_iff _ _).1 ((E.lt_iff _ _).1 h)
      exact ⟨a, rfl⟩
    · rintro ⟨x, rfl⟩
      exact (E.lt_iff _ _).2 (Omega.seg_lt _ _)

end Down

namespace L

variable {Θ : Type v} {o : WO Θ}

/-- A chain with one more member on top. -/
theorem ChainTo.snoc {t : Θ} {N : Nat} (h : ChainTo o t N) {r t' : Θ} (hr : o.lt t r)
    (hr' : o.le r t') (hc : ClosedAt o r) : ChainTo o t' (N + 1) := by
  obtain ⟨c, h1, h2⟩ := h
  have e1 : ∀ n, n < N → (if n < N then c n else r) = c n := fun n hn => ite_eq_left hn
  have e2 : (if N < N then c N else r) = r := ite_eq_right (Nat.lt_irrefl N)
  refine ⟨fun n => if n < N then c n else r, fun n hn => ?_, fun n hn => ?_⟩
  · show ClosedAt o (if n < N then c n else r) ∧ o.le (if n < N then c n else r) t'
    rcases Nat.lt_or_ge n N with h | h
    · rw [e1 n h]
      exact ⟨(h1 n h).1, o.le_of_lt (o.lt_of_le_of_lt (h1 n h).2 (o.lt_of_lt_of_le hr hr'))⟩
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hn) h
      rw [e2]
      exact ⟨hc, hr'⟩
  · show o.lt (if n < N then c n else r) (if n + 1 < N then c (n + 1) else r)
    have hnN : n < N := Nat.lt_of_succ_lt_succ hn
    rw [e1 n hnN]
    rcases Nat.lt_or_ge (n + 1) N with h | h
    · rw [e1 _ h]
      exact h2 n h
    · have h : n + 1 = N := Nat.le_antisymm hnN h
      rw [h, e2]
      exact o.lt_of_le_of_lt (h1 n hnN).2 hr

/-- **One universe gives one closed stage.** -/
theorem stages_one (em : ∀ p : Prop, p ∨ ¬ p)
    (uc₀ : ∀ α : Type i, Subsingleton α → Nonempty α → α)
    (uc₁ : ∀ α : Type (i + 1), Subsingleton α → Nonempty α → α) : Stages.{i, v} 1 := by
  intro ucv Θ o noLast E
  obtain ⟨r, _, h2, h3⟩ := exists_closedAt E em uc₀ uc₁ ucv noLast
    (Omega.mk ⟨PEmpty.{i + 1}, ⟨fun _ _ => False, ⟨fun x => x.elim⟩, fun h _ => h, fun x => x.elim⟩⟩)
  exact ⟨fun _ => r, fun _ _ => ⟨h3, h2⟩, fun n hn => absurd hn (by omega)⟩

/-- **One more universe gives one more closed stage.** -/
theorem stages_succ (em : ∀ p : Prop, p ∨ ¬ p)
    (uc₀ : ∀ α : Type i, Subsingleton α → Nonempty α → α)
    (uc₁ : ∀ α : Type (i + 1), Subsingleton α → Nonempty α → α)
    (uc₂ : ∀ α : Type (i + 2), Subsingleton α → Nonempty α → α) {N : Nat}
    (h : Stages.{i, v} N) : Stages.{i + 1, v} (N + 1) := by
  intro ucv Θ o noLast E
  obtain ⟨r, h1, h2, h3⟩ := exists_closedAt E em uc₁ uc₂ ucv noLast (Omega.mk (omegaType em uc₀))
  exact (h ucv noLast (E.down em uc₀)).snoc h1 h2 h3

end L

end Constructible.Hierarchy
