/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.OrderFormula
import Constructible.WellOrder.Universe.RecursionExists
import Constructible.WellOrder.Universe.Canonical

/-!
# The order at every stage, and `M.lt` as a formula over a later limit stage

The general form of `Constructible.WellOrder.OrderFormula`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. The existence statements and `NatStages.sat_ltF` have the
hypothesis `N.OmegaLeLimits` that every nonzero limit stage lies at or above the stage of `ω`.

* `NatStages.exists_exactLt_all`: the order on `L_v` is a set for every `v`, when limit stages are unbounded;
* `NatStages.exists_stageOrderSeq_all`, `isStageOrderSeq_unique`: the sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩`
  exists when limit stages are unbounded, and is unique;
* `NatStages.sat_ltF`: **`M.lt` restricted to a limit stage `L_μ` is defined by the formula `ltF` of
  `Constructible.WellOrder.OrderFormula` over every limit stage `L_δ` with three limit stages between `μ` and `δ`**
  that holds the code set and the code order.

`OmegaLeLimits` and `omegaLeLimits_of_canonical` are in `Constructible.WellOrder.Universe.Canonical`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form ltF renLtF ltSeqF ltSeqF_vlt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- Four limit stages above `v` and a fifth above them, when limit stages are unbounded. -/
theorem exists_chain (hlim : ∀ v : V, J (∃ μ, M.o.lt v μ ∧ M.o.IsLimit μ)) (v : V) :
    J (∃ l₁ l₂ l₃ l₄ μ : V, M.o.IsLimit l₁ ∧ M.o.IsLimit l₂ ∧ M.o.IsLimit l₃ ∧ M.o.IsLimit l₄ ∧
      M.o.IsLimit μ ∧ M.o.lt v l₁ ∧ M.o.lt l₁ l₂ ∧ M.o.lt l₂ l₃ ∧ M.o.lt l₃ l₄ ∧ M.o.lt l₄ μ) := by
  jobtain ⟨l₁, h1, hl₁⟩ := hlim v
  jobtain ⟨l₂, h2, hl₂⟩ := hlim l₁
  jobtain ⟨l₃, h3, hl₃⟩ := hlim l₂
  jobtain ⟨l₄, h4, hl₄⟩ := hlim l₃
  jobtain ⟨μ, h5, hμ⟩ := hlim l₄
  exact ret ⟨l₁, l₂, l₃, l₄, μ, hl₁, hl₂, hl₃, hl₄, hμ, h1, h2, h3, h4, h5⟩

/-- **The sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩` is unique.** -/
theorem isStageOrderSeq_unique (noLast : ∀ v, J (∃ w, M.o.lt v w)) {v : V} {H H' : S} (h : M.IsStageOrderSeq v H)
    (h' : M.IsStageOrderSeq v H') : H = H' := by
  have half : ∀ {H H' : S}, M.IsStageOrderSeq v H → M.IsStageOrderSeq v H' → ∀ q, M.mem q H → M.mem q H' := by
    intro H H' h h' q hq
    jobtain ⟨w, z, R, hw, hR, hz, hq⟩ := h.1 q hq
    jobtain ⟨z', hrel'⟩ := h'.2 w hw
    jobtain ⟨w', R', -, hR', he, hz'⟩ := rel_isStageOrderSeq noLast h' hrel'
    jobtain ⟨q', hq', hpair'⟩ := hrel'
    have e := M.ordL_injective he
    subst e
    have e : R = R' := exactLt_unique hR hR'
    subst e
    have e : z = z' := M.pair_unique hz hz'
    subst e
    have e : q = q' := M.pair_unique hq hpair'
    subst e
    exact hq'
  exact M.ext H H' fun q => ⟨half h h' q, half h' h q⟩

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **The order on `L_v` is a set for every `v`**, when limit stages are unbounded and every nonzero limit stage lies
at or above the stage of `ω`. -/
theorem exists_exactLt_all (hom_lim : N.OmegaLeLimits) (hlim : ∀ v : V, J (∃ μ, M.o.lt v μ ∧ M.o.IsLimit μ))
    (v : V) : J (∃ R : S, M.ExactLt v R) := by
  jobtain ⟨l₁, l₂, l₃, l₄, μ, h1, h2, h3, h4, hμ, a, b, c, d, e⟩ := exists_chain hlim v
  jobtain ⟨-, R, -, hR, -, -⟩ := N.exists_stageOrderSeq noLast hom_lim v l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ a b c d e
  exact ret ⟨R, hR⟩

include noLast in
/-- **The sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩` exists** for every `v`, under the hypotheses of
`exists_exactLt_all`. -/
theorem exists_stageOrderSeq_all (hom_lim : N.OmegaLeLimits) (hlim : ∀ v : V, J (∃ μ, M.o.lt v μ ∧ M.o.IsLimit μ))
    (v : V) : J (∃ H : S, M.IsStageOrderSeq v H) := by
  jobtain ⟨l₁, l₂, l₃, l₄, μ, h1, h2, h3, h4, hμ, a, b, c, d, e⟩ := exists_chain hlim v
  jobtain ⟨H, -, hH, -, -, -⟩ := N.exists_stageOrderSeq noLast hom_lim v l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ a b c d e
  exact ret ⟨H, hH⟩

section Formula

variable {δ : V} {K E x y : S} (hctx : ∀ z ∈ x :: y :: N.ltPars K E, M.stageLt δ z)

include noLast hctx in
theorem sat_ltF_iff :
    M.Sat δ ltF (x :: y :: N.ltPars K E) ↔
      J (∃ H, M.stageLt δ H ∧ ∃ b, M.stageLt δ b ∧ ∃ γ, M.stageLt δ γ ∧ ∃ z, M.stageLt δ z ∧
        ∃ A, M.stageLt δ A ∧ ∃ R, M.stageLt δ R ∧ ∃ p, M.stageLt δ p ∧
          N.SeqSem (M.stageLt δ) K E H b ∧ M.Rel H γ z ∧ M.IsPair z A R ∧ M.mem p R ∧
            M.IsPair p x y) := by
  refine jex_congr_of_modal fun H h1 => jex_congr_of_modal fun b h2 => jex_congr_of_modal fun γ h3 =>
    jex_congr_of_modal fun z h4 => jex_congr_of_modal fun A h5 => jex_congr_of_modal fun R h6 =>
    jex_congr fun p h7 => ?_
  have hv := cons_stage h7 (cons_stage h6 (cons_stage h5 (cons_stage h4 (cons_stage h3
    (cons_stage h2 (cons_stage h1 hctx))))))
  have hHb : ∀ z ∈ H :: b :: N.ltPars K E, M.stageLt δ z :=
    cons_stage h1 (cons_stage h2 fun z hz => hctx z (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hz)))
  exact and_congr
    ((SatR_rename_lt ltSeqF 10 renLtF (H :: b :: N.ltPars K E) _ ltSeqF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl)).trans (N.sat_ltSeqF noLast hHb))
    (and_congr (sat_fRel_domain noLast hv rfl rfl rfl) (and_congr (sat_fPair_domain noLast hv rfl rfl rfl)
      (and_congr (SatR_mem_at rfl rfl) (sat_fPair_domain noLast hv rfl rfl rfl))))

end Formula

include noLast in
/-- **`M.lt` on a limit stage `L_μ` as a formula over a later limit stage**: for limit stages
`μ < l₂ < l₃ < l₄ < δ`, with `K` the code set and `E` the code order in `L_δ`, and every nonzero limit stage at
or above the stage of `ω`, `ltF` holds in `L_δ` of `x, y ∈ L_μ` iff `M.lt x y`. -/
theorem sat_ltF (hom_lim : N.OmegaLeLimits) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {E : S} (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    {μ l₂ l₃ l₄ δ : V} (hμ : M.o.IsLimit μ) (h2 : M.o.IsLimit l₂) (h3 : M.o.IsLimit l₃)
    (h4 : M.o.IsLimit l₄) (hδ : M.o.IsLimit δ) (hμ2 : M.o.lt μ l₂) (h23 : M.o.lt l₂ l₃)
    (h34 : M.o.lt l₃ l₄) (h4δ : M.o.lt l₄ δ) (hKδ : M.stageLt δ K) (hEδ : M.stageLt δ E)
    {x y : S} (hx : M.stageLt μ x) (hy : M.stageLt μ y) :
    M.Sat δ ltF (x :: y :: N.ltPars K E) ↔ M.lt x y := by
  have hμδ : M.o.lt μ δ := M.o.trans hμ2 (M.o.trans h23 (M.o.trans h34 h4δ))
  have hne : J (∃ v, M.o.lt v μ) := map (fun ⟨n, _, hn⟩ => ⟨_, hn⟩) hx
  jobtain ⟨v₀, hv₀⟩ := hne
  have hom₂ : M.o.lt N.om l₂ := M.o.lt_of_le_of_lt (hom_lim μ hμ ⟨v₀, hv₀⟩) hμ2
  have hom : M.o.lt N.om δ := M.o.trans hom₂ (M.o.trans h23 (M.o.trans h34 h4δ))
  have hxδ : M.stageLt δ x := M.stageLt_mono (M.o.le_of_lt hμδ) hx
  have hyδ : M.stageLt δ y := M.stageLt_mono (M.o.le_of_lt hμδ) hy
  have hctx := cons_stage hxδ (cons_stage hyδ (N.ltPars_stage hom hKδ hEδ))
  refine (N.sat_ltF_iff noLast hctx).trans ⟨fun h => ?_, fun hlt => ?_⟩
  · jobtain ⟨H, hH, b, hb, γ, hγ, z, hz, A, hA, R, hR, p, -, hS, hrel, hpair, hpR, hpxy⟩ := h
    have hγb := (hS.2.2 γ hγ z hz A hA R hR hrel hpair).1
    jobtain ⟨w, -, rfl⟩ := (M.ordAt δ).2 γ (IsOrd.of_mem hS.1 hγb) hγ
    obtain ⟨-, hRw⟩ := N.seqSem_sound noLast hK hE hδ hom hKδ hEδ hH hb hS w hγb z A R hrel hpair
    jobtain ⟨x', y', -, -, hpxy', hlt⟩ := (hRw p).1 hpR
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpxy hpxy'
    subst e1 e2
    exact hlt
  · jobtain ⟨w, hwμ, hxw, hyw⟩ := M.lim_stage2 hμ hx hy
    jobtain ⟨w₁, hs₁, hw₁μ⟩ := lim_succ hμ hwμ
    jobtain ⟨H, -, hH, -, hHδ, -⟩ :=
      N.exists_stageOrderSeq noLast hom_lim w₁ μ l₂ l₃ l₄ δ hμ h2 h3 h4 hδ hw₁μ hμ2 h23 h34 h4δ
    have hS := N.seqSem_complete noLast hom₂ (N.code_stage h2 hom₂) hK hE hδ
      (M.o.trans h23 (M.o.trans h34 h4δ)) hKδ hEδ (M.o.trans hw₁μ hμδ) hH hHδ
    jobtain ⟨z, hrel⟩ := hH.2 w hs₁.1
    jobtain ⟨w', R, -, hR, he, hpair⟩ := rel_isStageOrderSeq noLast hH hrel
    have e := M.ordL_injective he
    subst e
    have hzδ := (rel_stageLt noLast hHδ hrel).2
    have hRδ := (pair_stageLt noLast hzδ hpair).2
    jobtain ⟨p, hp, -⟩ := M.lim_pair hδ hxδ hyδ
    have hpR : M.mem p R := (hR p).2 (ret ⟨x, y, hxw, hyw, hp, hlt⟩)
    have hwδ : M.o.lt w δ := M.o.trans hwμ hμδ
    exact ret ⟨H, hHδ, M.ordL w₁, M.ordL_stage (M.o.trans hw₁μ hμδ), M.ordL w, M.ordL_stage hwδ, z, hzδ,
      M.stageSet w, M.defineAt_stage hwδ _, R, hRδ, p, M.trans_stage hRδ hpR, hS, hrel, hpair, hpR, hp⟩

end NatStages

end Constructible.Univ
