/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.OverStage
import Constructible.WellOrder.Universe.OrderFormula

/-!
# The order on a limit of limit stages is a set

The general form of `L.exists_codeSet_codeOrder_self` and `L.sat_ltF_self` (`Constructible.WellOrder.OverStage`):
relative to `[Truth]` and over a universe `M : Univ V S` with numerals `N : M.NatStages` such that every nonzero limit
stage lies at or above the stage of `ω` (`NatStages.OmegaLeLimits`). For a nonzero limit of limit stages `δ`
(`IsLimitOfLimits`: between any stage below `δ` and `δ` lies a limit stage):

* `NatStages.exists_codeSet_codeOrder_self`: the code set `K` and the code order `E` lie in `L_δ`;
* `NatStages.sat_ltF_self`: **`ltF` defines `M.lt` on all of `L_δ` over `L_δ`** (from `NatStages.sat_ltF`);
* `NatStages.exists_orderSet`, `UnivC.exists_orderSet`: **the order on `L_δ` is a set**, the set defined
  over the stage `δ` by the formula `ltSetF`: "`p` is a pair `(x, y)` and `ltF` holds at `x, y`". With unique
  choice the numerals are the canonical ones (`UnivC.exists_canonical`), so no hypothesis on numerals remains.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `ltF` at `[x, y, K, E, ω, 0 … 4]` under `[y, x, p, K, E, ω, 0 … 4]`. -/
def renSelf : Nat → Nat
  | 0 => 1 | 1 => 0 | j + 2 => j + 3

/-- Over `[p, K, E, ω, 0 … 4]`: `p` is a pair `(x, y)` with `x <_L y`. -/
def ltSetF : Form := .ex (.ex (.and (Form.fPair 2 1 0) (Form.rename renSelf ltF)))

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form ltF ltF_vlt renSelf ltSetF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- Between every stage below `δ` and `δ` lies a limit stage. -/
def IsLimitOfLimits (M : Univ V S) (δ : V) : Prop :=
  ∀ w, M.o.lt w δ → J (∃ l, M.o.IsLimit l ∧ M.o.lt w l ∧ M.o.lt l δ)

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **The code set and the code order lie in `L_δ`** for a nonzero limit of limit stages `δ`, when every nonzero
limit lies at or above the stage of `ω`. -/
theorem exists_codeSet_codeOrder_self (hom_lim : N.OmegaLeLimits) {δ : V} (hll : M.IsLimitOfLimits δ)
    (hne : ∃ w, M.o.lt w δ) :
    J (∃ K E : S, (∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) ∧
      (∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ)) ∧
      M.stageLt δ K ∧ M.stageLt δ E ∧ M.o.lt N.om δ) := by
  obtain ⟨w, hw⟩ := hne
  jobtain ⟨l₁, h1, hw1, h1δ⟩ := hll w hw
  jobtain ⟨l₂, h2, h12, h2δ⟩ := hll l₁ h1δ
  jobtain ⟨l₃, h3, h23, h3δ⟩ := hll l₂ h2δ
  jobtain ⟨K, E, hom₂, -, hK, hE, hKδ, hEδ⟩ :=
    N.chain_data noLast (hom_lim l₁ h1 ⟨w, hw1⟩) h2 h3 h12 h23 h3δ
  exact ret ⟨K, E, hK, hE, hKδ, hEδ, M.o.trans hom₂ h2δ⟩

/-- **`M.lt` on `L_δ` is defined by `ltF` over `L_δ`**, for a limit of limit stages `δ` with the code set `K` and the
code order `E` in `L_δ`, when every nonzero limit lies at or above the stage of `ω`. -/
theorem sat_ltF_self (hom_lim : N.OmegaLeLimits) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {E : S} (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    {δ : V} (hδ : M.o.IsLimit δ) (hll : M.IsLimitOfLimits δ) (hKδ : M.stageLt δ K) (hEδ : M.stageLt δ E)
    {x y : S} (hx : M.stageLt δ x) (hy : M.stageLt δ y) :
    M.Sat δ ltF (x :: y :: N.ltPars K E) ↔ M.lt x y := by
  jobtain ⟨w, hwδ, hxw, hyw⟩ := M.lim_stage2 hδ hx hy
  jobtain ⟨μ, hμ, hwμ, hμδ⟩ := hll w hwδ
  jobtain ⟨l₂, h2, hμ2, h2δ⟩ := hll μ hμδ
  jobtain ⟨l₃, h3, h23, h3δ⟩ := hll l₂ h2δ
  jobtain ⟨l₄, h4, h34, h4δ⟩ := hll l₃ h3δ
  exact N.sat_ltF noLast hom_lim hK hE hμ h2 h3 h4 hδ hμ2 h23 h34 h4δ hKδ hEδ
    (M.stageLt_mono (M.o.le_of_lt hwμ) hxw) (M.stageLt_mono (M.o.le_of_lt hwμ) hyw)

/-- **The order on `L_δ` is a set** for a nonzero limit of limit stages `δ`, when every nonzero limit stage lies at or
above the stage of `ω`. The proof defines it over `L_δ` by `ltSetF` with the parameters `ltPars`. -/
theorem exists_orderSet (hom_lim : N.OmegaLeLimits) {δ : V} (hδ : M.o.IsLimit δ) (hll : M.IsLimitOfLimits δ)
    (hne : ∃ w, M.o.lt w δ) : J (∃ R : S, M.ExactLt δ R) := by
  jobtain ⟨K, E, hK, hE, hKδ, hEδ, hom⟩ := N.exists_codeSet_codeOrder_self noLast hom_lim hll hne
  have hpars := N.ltPars_stage hom hKδ hEδ
  jobtain ⟨R, hR, -⟩ := M.exists_defines δ ltSetF (N.ltPars K E) hpars
  have inner : ∀ p x y, M.stageLt δ p → M.stageLt δ x → M.stageLt δ y →
      (M.Sat δ (.and (Form.fPair 2 1 0) (Form.rename renSelf ltF)) (y :: x :: p :: N.ltPars K E) ↔
        M.IsPair p x y ∧ M.lt x y) := by
    intro p x y hp hx hy
    have hv := cons_stage hy (cons_stage hx (cons_stage hp hpars))
    exact and_congr (sat_fPair_domain noLast hv rfl rfl rfl)
      ((SatR_rename_lt ltF 10 renSelf (x :: y :: N.ltPars K E) _ ltF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl)).trans
      (N.sat_ltF_self noLast hom_lim hK hE hδ hll hKδ hEδ hx hy))
  refine ret ⟨R, fun p => ?_⟩
  rw [hR.2 p]
  constructor
  · rintro ⟨hp, h⟩
    jobtain ⟨x, hx, h⟩ := h
    jobtain ⟨y, hy, h⟩ := h
    obtain ⟨hpair, hlt⟩ := (inner p x y hp hx hy).1 h
    exact ret ⟨x, y, hx, hy, hpair, hlt⟩
  · intro h
    jobtain ⟨x, y, hx, hy, hpair, hlt⟩ := h
    jobtain ⟨p', hpair', hp'δ⟩ := M.lim_pair hδ hx hy
    have e : p' = p := M.pair_unique hpair' hpair
    subst e
    exact ⟨hp'δ, ret ⟨x, hx, ret ⟨y, hy, (inner p' x y hp'δ hx hy).2 ⟨hpair, hlt⟩⟩⟩⟩

end NatStages

end Constructible.Univ

namespace Constructible.UnivC

open Constructible.Univ Truth

variable [Truth] {V S : Type u} (M : UnivC V S)

/-- **The order on `L_δ` is a set** for a nonzero limit of limit stages `δ`, with unique choice and no last stage. -/
theorem exists_orderSet (noLast : ∀ v, J (∃ w, M.o.lt v w)) {δ : V} (hδ : M.o.IsLimit δ)
    (hll : M.toUniv.IsLimitOfLimits δ) (hne : ∃ w, M.o.lt w δ) :
    J (∃ R : S, M.toUniv.ExactLt δ R) := by
  jobtain ⟨N, hN⟩ := M.exists_canonical noLast hδ hne
  exact N.exists_orderSet noLast hN hδ hll hne

/-- The statement of `exists_orderSet` with `ExactLt` unfolded. -/
theorem exists_orderSet' (noLast : ∀ v, J (∃ w, M.o.lt v w)) {δ : V} (hδ : M.o.IsLimit δ)
    (hll : M.toUniv.IsLimitOfLimits δ) (hne : ∃ w, M.o.lt w δ) :
    J (∃ R : S, ∀ p, M.mem p R ↔
      J (∃ x y, M.stageLt δ x ∧ M.stageLt δ y ∧ M.IsPair p x y ∧ M.toUniv.lt x y)) :=
  M.exists_orderSet noLast hδ hll hne

end Constructible.UnivC
