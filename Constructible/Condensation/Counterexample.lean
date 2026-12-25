/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.HullSize

/-!
# The counterexample to condensation without the bound `α < v`

`L.CondensationNoBound` (the statement of `L.Condensation` without `α < v`) fails for the stages
`ω · ω` (`lexWO` on `Nat × Nat`, lexicographic): the limit stages `(k + 1, 0)` are unbounded,
`α = (1, 0)` is infinite, `x = s = ∅ = ordL (0, 0)` lies in `L_α`, and for `v = (0, 0)` (the least
stage) the ordinal of `v` is empty, so no surjection from the nonempty ordinal of `α` onto it
exists; but `L_v` is empty and does not contain `s`. Excluded middle `em` is a hypothesis (the
membership `ordL (0, 0) ∈ ordL (1, 0)` uses it).

The argument is relative to `[Truth]` and over a universe `M : Univ V S` with unbounded limits, a least
stage and an infinite stage above it (`Univ.condensation_noBound_false`); the theorem for `ω · ω` is its instance.
-/

set_option linter.concreteInstances false

/-- **`CondensationNoBound` is false** in every universe with unbounded limit stages, a least stage `v₀` and an
infinite stage `α > v₀`. -/
theorem Constructible.Univ.condensation_noBound_false.{u} [Truth] {V S : Type u} (M : Univ V S)
    (hlim : ∀ d, Truth.J (∃ e, M.o.lt d e ∧ M.o.IsLimit e)) {v₀ α : V} (h₀ : ∀ v, M.o.lt v v₀ → Truth.J False)
    (hα : M.o.lt v₀ α) (hinf : M.InfStage α) : M.CondensationNoBound → Truth.J False := by
  intro h
  have hnv : ∀ f, M.Surj f (M.ordL α) (M.ordL v₀) → Truth.J False := by
    intro f hf
    jobtain ⟨b, hb⟩ := hf.1.2.1 (M.ordL v₀) ((M.ordL_mem_iff v₀ α).2 hα)
    jobtain ⟨p, hp, _⟩ := hb
    jobtain ⟨_, b', _, _, hb'⟩ := hf.1.1 p hp
    exact M.ordL_zero v₀ h₀ b' hb'
  have hs := h hlim α v₀ (M.ordL v₀) (M.ordL v₀) hinf (M.ordL_stage hα) (fun _ hz => hz) hnv
  jobtain ⟨n, _, hn⟩ := hs
  exact h₀ _ hn

namespace Constructible.Hierarchy

/-- The lexicographic order of `Nat × Nat` (order type `ω · ω`). -/
def lexLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lexLt_wf : WellFounded lexLt := by
  have key : ∀ n : Nat, ∀ m : Nat, Acc lexLt (n, m) := by
    intro n
    induction n using wfInduction Nat.lt_wfRel.wf with
    | _ n ihn =>
      intro m
      induction m using wfInduction Nat.lt_wfRel.wf with
      | _ m ihm =>
        constructor
        rintro ⟨a, b⟩ h
        rcases h with h | ⟨h1, h2⟩
        · exact ihn a h b
        · have h1' : a = n := h1
          subst h1'
          exact ihm b h2
  exact ⟨fun ⟨n, m⟩ => key n m⟩

/-- `ω · ω` as a `WO`. -/
def lexWO : WO (Nat × Nat) where
  lt := lexLt
  wf := lexLt_wf
  trans := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ h1 h2
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, Nat.lt_trans h1' h2'⟩
  tri := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    rcases Nat.lt_trichotomy a1 b1 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_trichotomy a2 b2 with h' | rfl | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem lexWO_limit (k : Nat) : lexWO.IsLimit (k + 1, 0) := by
  rintro ⟨a, b⟩ h
  refine ⟨(a, b + 1), Or.inr ⟨rfl, Nat.lt_succ_self b⟩, ?_⟩
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact absurd h2 (Nat.not_lt_zero _)

theorem lexWO_lim_unbounded : ∀ d : Nat × Nat, ∃ e, lexWO.lt d e ∧ lexWO.IsLimit e :=
  fun ⟨a, _⟩ => ⟨(a + 1, 0), Or.inl (Nat.lt_succ_self a), lexWO_limit a⟩

namespace L

theorem lexWO_not_lt_zero (v : Nat × Nat) : ¬ lexWO.lt v (0, 0) := by
  rintro (h | ⟨_, h⟩)
  · exact Nat.not_lt_zero _ h
  · exact Nat.not_lt_zero _ h

/-- **`L.CondensationNoBound` is false** (for the stages `ω · ω`). -/
theorem condensation_noBound_false (em : ∀ p : Prop, p ∨ ¬ p) : ¬ CondensationNoBound lexWO := by
  have h0 : lexWO.lt (0, 0) (1, 0) := Or.inl Nat.zero_lt_one
  have hinf : InfStage lexWO (1, 0) := ⟨(1, 0), Or.inr rfl, lexWO_limit 0, (0, 0), h0⟩
  recover em => (Univ.classic em lexWO).condensation_noBound_false lexWO_lim_unbounded (v₀ := (0, 0)) (α := (1, 0))
    lexWO_not_lt_zero h0 (by recover hinf)

end L

end Constructible.Hierarchy
