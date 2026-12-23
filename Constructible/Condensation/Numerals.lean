/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.StageSequence
import Constructible.Condensation.Counterexample

/-!
# A witness for the canonical numerals

The hypotheses of `L.condensation_iso_hull` can be satisfied: for the stages `ω · ω`
(`lexWO` on `ℕ × ℕ`) with the numerals at the stages `(0, k)` and `ω` at `(1, 0)`
(`lexStages`), the first nonzero limit is `(1, 0)`, the stages below it are finite, and the limit
stages `(n + 1, 0)` are unbounded (`lexWO_lim_unbounded`), so condensation for Skolem hulls holds in
the limit stages above `(1, 2)`.

* `lexStages`: the `NatStages` structure;
* `L.lexStages_canonical`: the canonical hypotheses;
* `L.condensation_iso_hull_lex`: the instance of `L.condensation_iso_hull`.

The module gives a witness for the hypotheses of `L.condensation_iso_canonical`.
-/

namespace Constructible.Hierarchy

/-- The numerals at the stages `(0, k)`, `ω` at `(1, 0)`. -/
def lexStages : NatStages lexWO where
  ι k := (0, k)
  mono k := Or.inr ⟨rfl, Nat.lt_succ_self k⟩
  om := (1, 0)
  lt_om _ := Or.inl Nat.zero_lt_one

namespace L

/-- **The canonical hypotheses hold for `lexStages`.** -/
theorem lexStages_canonical :
    lexWO.IsLimit (1, 0) ∧ (∀ v, lexWO.lt v (1, 0) → FinStage (o := lexWO) v) ∧
      (∀ k, stageLt lexWO (1, 0) (numeral lexStages k)) ∧ lexWO.le lexStages.om (1, 0) := by
  refine ⟨lexWO_limit 0, ?_, fun k => numeral_stage lexStages k (Or.inl Nat.zero_lt_one),
    Or.inr rfl⟩
  rintro ⟨a, b⟩ hv ⟨c, d⟩ hw ⟨hl, ⟨e, f⟩, hef⟩
  -- `a = 0`, and then `c = 0`
  have ha : a = 0 := by
    rcases hv with h | ⟨_, h⟩
    · exact Nat.lt_one_iff.1 h
    · exact absurd h (Nat.not_lt_zero _)
  subst ha
  have hc : c = 0 := by
    rcases hw with h | h
    · rcases h with h | ⟨h, _⟩
      · exact absurd h (Nat.not_lt_zero _)
      · exact h
    · exact congrArg Prod.fst h
  subst hc
  -- `(0, d)` has a predecessor `(0, d - 1)` with nothing in between
  have hd : 0 < d := by
    rcases hef with h | ⟨_, h⟩
    · exact absurd h (Nat.not_lt_zero _)
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  obtain ⟨⟨g, h⟩, h1, h2⟩ := hl (0, d - 1) (Or.inr ⟨rfl, Nat.sub_lt hd Nat.zero_lt_one⟩)
  rcases h1 with h1 | ⟨h1, h1'⟩
  · rcases h2 with h2 | ⟨h2, _⟩
    · exact absurd h2 (Nat.not_lt_zero _)
    · subst h2
      exact absurd h1 (Nat.lt_irrefl 0)
  · rcases h2 with h2 | ⟨_, h2'⟩
    · rw [← h1] at h2
      exact absurd h2 (Nat.lt_irrefl 0)
    · have : d - 1 < h := h1'
      omega

/-- **Condensation for Skolem hulls in `L (ω · ω)`** (`L.condensation_iso_hull` for `lexStages`);
the limit stages above any stage exist (`lexWO_lim_unbounded`). -/
theorem condensation_iso_hull_lex (em : ∀ p : Prop, p ∨ ¬ p)
    (uc : ∀ α : Type, Subsingleton α → Nonempty α → α) :
    ∃ c₁ K, lexWO.lt lexStages.om c₁ ∧ (∀ d, mem lexWO d K ↔ ∃ φ, IsCode lexStages d φ) ∧
      stageLt lexWO c₁ K ∧
      ∀ μ, lexWO.IsLimit μ → lexWO.lt c₁ μ → ∃ F, IsSeq0 (o := lexWO) c₁ F ∧ stageLt lexWO μ F ∧
        ∀ B : L lexWO → Prop, ∃ γ, lexWO.le γ μ ∧ IsoStage lexWO (Hull lexWO em uc μ
          (fun x => B x ∨ x = F ∨ x = K ∨ x = omega lexStages ∨ (∃ k, x = numeral lexStages k) ∨
            x = ordL lexWO c₁ ∨ x = stageSet lexWO c₁)) γ := by
  obtain ⟨h1, h2, h3, h4⟩ := lexStages_canonical
  exact condensation_iso_hull em (fun v => ⟨(v.1 + 1, 0), Or.inl (Nat.lt_succ_self _)⟩)
    lexStages uc h1 h2 h3 h4

end L

end Constructible.Hierarchy
