/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.SkolemHull

/-!
# The case analysis over the ordinals of `L W`

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`.

The cases for a nonempty ordinal `ρ` of `L W` are: a successor, a singular limit, a regular limit that is
not a strong limit, and a regular strong limit. With the notions of `Constructible.Function` relativized
to the universe:

* `IsPowSet P μ`: `P = 𝒫(μ) ∩ L W` (the members of `P` are the subsets of `μ` in `L W`);
* `LePow ρ μ`: `ρ ≤ 2^μ`, that is, `𝒫(μ)` is a set of the universe and `ρ` has an injection into it;
* `IsStrongLimit ρ`: no `μ ∈ ρ` with `ρ ≤ 2^μ`; `IsSingular ρ`: a cofinal map from some `κ ∈ ρ`.

Main result `ordinal_cases`, when there is no last stage: every stage `w` is the least stage, a successor
stage (and then `ordL w = α ∪ {α}`), or a nonzero limit whose ordinal `ρ` is singular, or regular with a
surjection from some `𝒫(μ)`, `μ ∈ ρ`, onto `ρ`, or a regular strong limit. The surjection is given by
`exists_surj_of_inj`.

Counterpart: Kunen, *Set Theory*, I.10 (regular and singular cardinals, strong limits); Devlin,
*Constructibility*, I.6; Paulson, Isabelle/ZF `Cardinal_AC.thy`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Truth

variable [Truth] {V S : Type u} (M : Univ V S)

/-- `P = 𝒫(μ) ∩ L W`. -/
def IsPowSet (P μ : S) : Prop := ∀ y, M.mem y P ↔ M.Subset y μ

instance (P μ : S) : Closed (M.IsPowSet P μ) := inferInstanceAs (Closed (∀ y, M.mem y P ↔ M.Subset y μ))

/-- `ρ ≤ 2^μ`: the power set of `μ` is a set, and `ρ` has an injection into it. -/
def LePow (ρ μ : S) : Prop := J (∃ P g, M.IsPowSet P μ ∧ M.Inj g ρ P)

instance (ρ μ : S) : Closed (M.LePow ρ μ) := inferInstanceAs (Closed (J _))

/-- `ρ` is a strong limit: no `μ ∈ ρ` with `ρ ≤ 2^μ`. -/
def IsStrongLimit (ρ : S) : Prop := ∀ μ, M.mem μ ρ → M.LePow ρ μ → J False

/-- `ρ` is singular: a cofinal map from some `κ ∈ ρ`. -/
def IsSingular (ρ : S) : Prop := J (∃ κ f, M.mem κ ρ ∧ M.Cofinal f κ ρ)

theorem isRegular_iff_not_singular (ρ : S) : M.IsRegular ρ ↔ (M.IsSingular ρ → J False) := by
  constructor
  · intro h k
    jobtain ⟨κ, f, hκ, hf⟩ := k
    exact h κ hκ f hf
  · exact fun h κ hκ f hf => h (ret ⟨κ, f, hκ, hf⟩)

/-- A stage that is neither a limit nor the least stage is a successor. -/
theorem exists_pred {w : V} (h : M.o.IsLimit w → J False) : J (∃ v, M.o.IsSucc v w) := by
  jcases Truth.em (∃ v, M.o.lt v w ∧ ∀ v', M.o.lt v v' → M.o.lt v' w → J False) with ⟨v, hv, hmax⟩ | hn
  · refine ret ⟨v, hv, fun u hu => ?_⟩
    jcases M.o.tri u v with h | h | h
    · exact M.o.le_of_lt h
    · exact ret (Or.inr h)
    · exact absurd' (hmax u h hu)
  · refine absurd' (h fun v hv => ?_)
    jcases Truth.em (∃ v', M.o.lt v v' ∧ M.o.lt v' w) with h' | h'
    · exact ret h'
    · exact absurd' (hn ⟨v, hv, fun v' h1 h2 => h' ⟨v', h1, h2⟩⟩)

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- A set `ρ` with an element `e` that is not a strong limit is the image of some power set `𝒫(μ)`,
`μ ∈ ρ`. -/
theorem surj_of_not_strongLimit {ρ e : S} (he : M.mem e ρ) (h : M.IsStrongLimit ρ → J False) :
    J (∃ μ P f, M.mem μ ρ ∧ M.IsPowSet P μ ∧ M.Surj f P ρ) := by
  jcases Truth.em (∃ μ, M.mem μ ρ ∧ M.LePow ρ μ) with ⟨μ, hμ, hle⟩ | hn
  · jobtain ⟨P, g, hP, hg⟩ := hle
    exact map (fun ⟨f, hf⟩ => ⟨μ, P, f, hμ, hP, hf⟩) (M.exists_surj_of_inj noLast hg he)
  · exact absurd' (h fun μ hμ hle => hn ⟨μ, hμ, hle⟩)

/-- **The case analysis.** For every stage `w`, with `ρ = ordL w`: `w` is the
least stage (`ρ = ∅`); or `w` is the successor of `w'` and `ρ = ordL w' ∪ {ordL w'}`; or `w` is a
nonzero limit, and `ρ` is singular, or `ρ` is regular with a surjection from some `𝒫(μ)`, `μ ∈ ρ`,
onto `ρ`, or `ρ` is a regular strong limit. -/
theorem ordinal_cases (w : V) :
    J ((∀ v, M.o.lt v w → J False) ∨
    (∃ w', M.o.IsSucc w' w ∧ ∀ x, M.mem x (M.ordL w) ↔ J (M.mem x (M.ordL w') ∨ x = M.ordL w')) ∨
    (M.o.IsLimit w ∧ (∃ v, M.o.lt v w) ∧ M.IsSingular (M.ordL w)) ∨
    (M.o.IsLimit w ∧ (∃ v, M.o.lt v w) ∧ M.IsRegular (M.ordL w) ∧
      ∃ μ P f, M.mem μ (M.ordL w) ∧ M.IsPowSet P μ ∧ M.Surj f P (M.ordL w)) ∨
    (M.o.IsLimit w ∧ (∃ v, M.o.lt v w) ∧ M.IsRegular (M.ordL w) ∧ M.IsStrongLimit (M.ordL w))) := by
  jcases Truth.em (∃ v, M.o.lt v w) with ⟨v₀, hv₀⟩ | h0
  · jcases Truth.em (M.o.IsLimit w) with hl | hnl
    · jcases Truth.em (M.IsSingular (M.ordL w)) with hs | hs
      · exact ret (Or.inr (Or.inr (Or.inl ⟨hl, ⟨v₀, hv₀⟩, hs⟩)))
      · have hr := (M.isRegular_iff_not_singular _).2 hs
        jcases Truth.em (M.IsStrongLimit (M.ordL w)) with hsl | hsl
        · exact ret (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, ⟨v₀, hv₀⟩, hr, hsl⟩))))
        · exact map (fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, ⟨v₀, hv₀⟩, hr, h⟩))))
            (M.surj_of_not_strongLimit noLast ((M.ordL_mem_iff v₀ w).2 hv₀) hsl)
    · exact map (fun ⟨v, hs⟩ => Or.inr (Or.inl ⟨v, hs, M.ordL_succ hs⟩)) (M.exists_pred hnl)
  · exact ret (Or.inl fun v hv => h0 ⟨v, hv⟩)

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- `P = 𝒫(μ) ∩ L W`. -/
def IsPowSet (P μ : L o) : Prop := ∀ y, mem o y P ↔ Subset o y μ

/-- `ρ ≤ 2^μ`: the power set of `μ` is a set, and `ρ` has an injection into it. -/
def LePow (ρ μ : L o) : Prop := ∃ P g, IsPowSet o P μ ∧ Inj o g ρ P

/-- `ρ` is a strong limit: no `μ ∈ ρ` with `ρ ≤ 2^μ`. -/
def IsStrongLimit (ρ : L o) : Prop := ∀ μ, mem o μ ρ → ¬ LePow o ρ μ

/-- `ρ` is singular: a cofinal map from some `κ ∈ ρ`. -/
def IsSingular (ρ : L o) : Prop := ∃ κ f, mem o κ ρ ∧ Cofinal o f κ ρ

theorem isRegular_iff_not_singular (ρ : L o) : IsRegular o ρ ↔ ¬ IsSingular o ρ :=
  ⟨fun h ⟨κ, f, hκ, hf⟩ => h κ hκ f hf, fun h κ hκ f hf => h ⟨κ, f, hκ, hf⟩⟩

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em noLast

/-- A set `ρ` with an element `e` that is not a strong limit is the image of some power set `𝒫(μ)`,
`μ ∈ ρ`. -/
theorem surj_of_not_strongLimit {ρ e : L o} (he : mem o e ρ) (h : ¬ IsStrongLimit o ρ) :
    ∃ μ P f, mem o μ ρ ∧ IsPowSet o P μ ∧ Surj o f P ρ := by
  recover em => (Univ.classic em o).surj_of_not_strongLimit noLast (ρ := ρ) (e := e) he (by recover h)

/-- **The case analysis.** For every stage `w`, with `ρ = ordL w`: `w` is the
least stage (`ρ = ∅`); or `w` is the successor of `w'` and `ρ = ordL w' ∪ {ordL w'}`; or `w` is a
nonzero limit, and `ρ` is singular, or `ρ` is regular with a surjection from some `𝒫(μ)`, `μ ∈ ρ`,
onto `ρ`, or `ρ` is a regular strong limit. -/
theorem ordinal_cases (w : W) :
    (∀ v, ¬ o.lt v w) ∨
    (∃ w', o.IsSucc w' w ∧ ∀ x, mem o x (ordL o w) ↔ mem o x (ordL o w') ∨ x = ordL o w') ∨
    (o.IsLimit w ∧ (∃ v, o.lt v w) ∧ IsSingular o (ordL o w)) ∨
    (o.IsLimit w ∧ (∃ v, o.lt v w) ∧ IsRegular o (ordL o w) ∧
      ∃ μ P f, mem o μ (ordL o w) ∧ IsPowSet o P μ ∧ Surj o f P (ordL o w)) ∨
    (o.IsLimit w ∧ (∃ v, o.lt v w) ∧ IsRegular o (ordL o w) ∧ IsStrongLimit o (ordL o w)) := by
  recover em => (Univ.classic em o).ordinal_cases noLast w

end L

end Constructible.Hierarchy
