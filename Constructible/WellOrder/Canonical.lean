/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Enumeration

/-!
# The results without a given numeral structure

With unique choice (`uc`), the numerals can be placed at the finite stages below the first
nonzero limit `ω₀`, with `ω` at `ω₀` (as in `L.condensation`); this numeral structure satisfies
`L.OmegaLeLimits` (`L.exists_canonical`). Hence, with only `em`, `uc` and unbounded limit stages:

* `L.exists_exactLt_uc`: `<_L ∩ L_v²` is a set for every `v`;
* `L.exists_wellOrder`: every set has a well-order by `<_L` as an element of `L W`;
* `L.cardSucc_le_power`: `κ⁺ ≤ 2^κ` under the closure hypotheses `L.Collects`, `L.CollectsPow`.
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)
  (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)

include em noLast uc in
/-- **Canonical numerals**, when some nonzero limit stage exists: a numeral structure `S` and a limit
`ω₀` with no nonzero limit below it, such that the numerals lie in `L_{ω₀}` and the stage of `ω` is at
most `ω₀` (the hypotheses of `L.exists_fullSeq`). -/
theorem exists_canonical_full (hne : ∃ l : W, o.IsLimit l ∧ ∃ v, o.lt v l) :
    ∃ (S : NatStages o) (ω₀ : W), o.IsLimit ω₀ ∧ (∀ v, o.lt v ω₀ → FinStage (o := o) v) ∧
      (∀ k, stageLt o ω₀ (numeral S k)) ∧ o.le S.om ω₀ := by
  obtain ⟨ω₀, ⟨hω₀, hne₀⟩, hmin⟩ := exists_min em o.lt o.wf
    (fun w => o.IsLimit w ∧ ∃ v, o.lt v w) hne
  have hfirst : ∀ v, o.lt v ω₀ → FinStage (o := o) v := by
    intro v hv w hw hl
    exact hmin w hl (o.lt_of_le_of_lt hw hv)
  have hsuccU : ∀ w : W, Subsingleton {y // o.IsSucc w y} := fun w =>
    ⟨fun a b => Subtype.ext (by
      rcases o.tri a.1 b.1 with h | h | h
      · rcases b.2.2 a.1 h with h' | h'
        · exact absurd (o.trans a.2.1 h') (o.irrefl _)
        · exact absurd (h' ▸ a.2.1) (o.irrefl _)
      · exact h
      · rcases a.2.2 b.1 h with h' | h'
        · exact absurd (o.trans b.2.1 h') (o.irrefl _)
        · exact absurd (h' ▸ b.2.1) (o.irrefl _))⟩
  have hsuccN : ∀ w : W, Nonempty {y // o.IsSucc w y} := fun w => by
    obtain ⟨x, hx⟩ := noLast w
    obtain ⟨y, hy, _⟩ := exists_succ o em hx
    exact ⟨⟨y, hy⟩⟩
  let next : W → W := fun w => (uc _ (hsuccU w) (hsuccN w)).1
  have hnext : ∀ w, o.IsSucc w (next w) := fun w => (uc _ (hsuccU w) (hsuccN w)).2
  obtain ⟨b₀, _, hb₀⟩ := exists_min em o.lt o.wf (fun _ => True) ⟨ω₀, trivial⟩
  let ι : Nat → W := fun k => Nat.rec b₀ (fun _ w => next w) k
  have hι : ∀ k, o.lt (ι k) ω₀ := by
    intro k
    induction k with
    | zero =>
      show o.lt b₀ ω₀
      obtain ⟨v, hv⟩ := hne₀
      rcases o.tri b₀ v with h | h | h
      · exact o.trans h hv
      · exact h ▸ hv
      · exact absurd h (hb₀ v trivial)
    | succ k ih =>
      obtain ⟨v', h1, h2⟩ := hω₀ (ι k) ih
      have hs := hnext (ι k)
      show o.lt (next (ι k)) ω₀
      rcases o.tri (next (ι k)) v' with h | h | h
      · exact o.trans h h2
      · exact h ▸ h2
      · rcases hs.2 v' h with h' | h'
        · exact absurd (o.trans h1 h') (o.irrefl _)
        · exact absurd (h' ▸ h1) (o.irrefl _)
  let S : NatStages o :=
    { ι := ι, mono := fun k => (hnext (ι k)).1, om := ω₀, lt_om := hι }
  exact ⟨S, ω₀, hω₀, hfirst, fun k => numeral_stage S k (hι k), Or.inr rfl⟩

include em noLast uc in
/-- **A numeral structure with every nonzero limit at or above the stage of `ω`**, when some nonzero
limit stage exists. -/
theorem exists_canonical (hne : ∃ l : W, o.IsLimit l ∧ ∃ v, o.lt v l) :
    ∃ S : NatStages o, OmegaLeLimits S := by
  obtain ⟨S, ω₀, -, hfirst, -, hom⟩ := exists_canonical_full em noLast uc hne
  exact ⟨S, omegaLeLimits_of_canonical S hfirst hom⟩

include em noLast uc in
/-- **`<_L ∩ L_v²` is a set for every `v`**, when limit stages are unbounded (with `em`, `uc`). -/
theorem exists_exactLt_uc (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) (v : W) :
    ∃ R : L o, ExactLt v R := by
  obtain ⟨μ, hvμ, hμ⟩ := hlim v
  obtain ⟨S, hS⟩ := exists_canonical em noLast uc ⟨μ, hμ, v, hvμ⟩
  exact exists_exactLt_all em noLast S hS hlim v

include em noLast uc in
/-- **A well-order of each set as an element of `L W`**, when limit stages are unbounded (with
`em`, `uc`). -/
theorem exists_wellOrder (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) (x : L o) :
    ∃ R : L o, IsLtSetOn x R := by
  obtain ⟨v, -⟩ := exists_stage o noLast x
  obtain ⟨μ, hvμ, hμ⟩ := hlim v
  obtain ⟨S, hS⟩ := exists_canonical em noLast uc ⟨μ, hμ, v, hvμ⟩
  exact exists_isLtSetOn em noLast S hS hlim x

include em noLast uc in
/-- **`κ⁺ ≤ 2^κ`** under the closure hypotheses `L.Collects`, `L.CollectsPow` and unbounded limit
stages (with `em`, `uc`). -/
theorem cardSucc_le_power (hC : Collects o) (hCP : CollectsPow o)
    (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) {κ ρ : L o} (h : IsCardSucc κ ρ) :
    LePow o ρ κ := by
  obtain ⟨v, -⟩ := exists_stage o noLast κ
  obtain ⟨μ, hvμ, hμ⟩ := hlim v
  obtain ⟨S, hS⟩ := exists_canonical em noLast uc ⟨μ, hμ, v, hvμ⟩
  exact lePow_cardSucc em noLast uc S hC hCP hS hlim h

end L

end Constructible.Hierarchy
