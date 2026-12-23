/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionExists
import Constructible.WellOrder.Universe.RecursionLimit

/-!
# The sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩` as a set of the universe

The general form of `Constructible.WellOrder.RecursionExists`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.

`NatStages.exists_stageOrderSeq`: if every nonzero limit stage lies at or above the stage `N.om` of `ω`, then for
every `v` and every chain `l₁ < l₂ < l₃ < l₄ < μ` of limit stages above `v`, the function
`γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals below `v` (`IsStageOrderSeq v`) and a set exactly the order on `L_v` lie in
`L_μ`. The proof is an induction along the stages (`stage_cases`); at a limit `v` the function below `v` is
defined over `L_{l₄}` by `seqMemF` and the order on `L_v` by `seqUnionF` (`seqSem_sound`, `seqSem_complete`);
the code set and the code order are built in `L_{l₄}` from `l₂` and `l₃` (`NatStages.chain_data`, with
`exists_addSet` and `exists_codeOrderSet`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form seqMemF seqUnionF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

theorem ltPars_stage {δ : V} (hom : M.o.lt N.om δ) {K E : S} (hK : M.stageLt δ K)
    (hE : M.stageLt δ E) : ∀ x ∈ N.ltPars K E, M.stageLt δ x := by
  intro x hx
  simp only [ltPars, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hK
  · exact hE
  · exact N.omega_stage hom
  all_goals exact N.numeral_stage_om hom _

include noLast in
/-- **The parameters of the recursion from a chain of stages**: for `l₁ < l₂ < l₃ < l₄` with `l₂` and `l₃` limits and
`l₁` at or above the stage of `ω`, the codes of formulas lie in `L_{l₂}`, and the code set `K` and the code order `E`
lie in `L_{l₄}`. -/
theorem chain_data {l₁ l₂ l₃ l₄ : V} (hom₁ : M.o.le N.om l₁) (h2 : M.o.IsLimit l₂)
    (h3 : M.o.IsLimit l₃) (h12 : M.o.lt l₁ l₂) (h23 : M.o.lt l₂ l₃) (h34 : M.o.lt l₃ l₄) :
    J (∃ K E : S, M.o.lt N.om l₂ ∧ (∀ ψ d, N.IsCode d ψ → M.stageLt l₂ d) ∧
      (∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) ∧
      (∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ)) ∧
      M.stageLt l₄ K ∧ M.stageLt l₄ E) := by
  have hom₂ : M.o.lt N.om l₂ := M.o.lt_of_le_of_lt hom₁ h12
  jobtain ⟨K, hK, hKst⟩ := N.exists_codeSet noLast h2 hom₂
  jobtain ⟨A, hA, hAst⟩ := N.exists_addSet noLast h2 hom₂
  jobtain ⟨E, hE, hEst⟩ := N.exists_codeOrderSet noLast h3 (M.o.trans hom₂ h23) hA (hAst l₃ h23)
  exact ret ⟨K, E, hom₂, N.code_stage h2 hom₂, hK, hE, hKst l₄ (M.o.trans h23 h34), hEst l₄ h34⟩

include noLast in
/-- **The sequence of `(L_γ, <_L ∩ L_γ²)` below `v`, and the order on `L_v`, as sets**: if every nonzero limit
stage lies at or above the stage of `ω`, then for every `v` and all limit stages `l₁ < l₂ < l₃ < l₄ < μ` above `v`,
some `H ∈ L_μ` is the function `γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals below `v`, and some `R ∈ L_μ` is exactly the
order on `L_v`. -/
theorem exists_stageOrderSeq (hom_lim : ∀ l : V, M.o.IsLimit l → (∃ v, M.o.lt v l) → M.o.le N.om l) :
    ∀ v l₁ l₂ l₃ l₄ μ : V, M.o.IsLimit l₁ → M.o.IsLimit l₂ → M.o.IsLimit l₃ → M.o.IsLimit l₄ →
      M.o.IsLimit μ → M.o.lt v l₁ → M.o.lt l₁ l₂ → M.o.lt l₂ l₃ → M.o.lt l₃ l₄ → M.o.lt l₄ μ →
      J (∃ H R : S, M.IsStageOrderSeq v H ∧ M.ExactLt v R ∧ M.stageLt μ H ∧ M.stageLt μ R) := by
  intro v
  -- the predicate of the induction is closed: its conclusion is under the modality
  refine M.o.wf.apply v (fun v => ∀ l₁ l₂ l₃ l₄ μ : V, M.o.IsLimit l₁ → M.o.IsLimit l₂ → M.o.IsLimit l₃ →
    M.o.IsLimit l₄ → M.o.IsLimit μ → M.o.lt v l₁ → M.o.lt l₁ l₂ → M.o.lt l₂ l₃ → M.o.lt l₃ l₄ →
    M.o.lt l₄ μ → J (∃ H R : S, M.IsStageOrderSeq v H ∧ M.ExactLt v R ∧ M.stageLt μ H ∧ M.stageLt μ R))
    (fun v => ⟨fun k l₁ l₂ l₃ l₄ μ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
      bind k fun f => f l₁ l₂ l₃ l₄ μ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10⟩) fun v ih => ?_
  intro l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ hv1 h12 h23 h34 h4μ
  jobtain ⟨K, E, hom₂, hKc, hK, hE, hK4, hE4⟩ :=
    N.chain_data noLast (hom_lim l₁ h1 ⟨v, hv1⟩) h2 h3 h12 h23 h34
  have hvμ : M.o.lt v μ := M.o.trans hv1 (M.o.trans h12 (M.o.trans h23 (M.o.trans h34 h4μ)))
  have h2μ : M.o.lt l₂ μ := M.o.trans h23 (M.o.trans h34 h4μ)
  have hKμ := M.stageLt_mono (M.o.le_of_lt h4μ) hK4
  have hEμ := M.stageLt_mono (M.o.le_of_lt h4μ) hE4
  jcases M.stage_cases v with hmin | ⟨v', hs⟩ | ⟨hl, -⟩
  · -- the least stage: both sets are empty
    have hnone : ∀ x, M.stageLt v x → J False := fun x h => bind h fun ⟨n, _, hn⟩ => hmin _ hn
    exact ret ⟨M.stageSet v, M.stageSet v,
      ⟨fun q hq => absurd' (hnone q ((M.mem_stageSet v q).1 hq)), fun w hw => absurd' (hmin w hw)⟩,
      exactLt_least hmin, M.defineAt_stage hvμ _, M.defineAt_stage hvμ _⟩
  · -- a successor stage: insert the pair at `v'`, and the successor step
    have hv'μ : M.o.lt v' μ := M.o.trans hs.1 hvμ
    jobtain ⟨H', R', hH', hR', hH'μ, hR'μ⟩ :=
      ih v' hs.1 l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ (M.o.trans hs.1 hv1) h12 h23 h34 h4μ
    have hA'μ : M.stageLt μ (M.stageSet v') := M.defineAt_stage hv'μ _
    jobtain ⟨z₀, hz₀, hz₀μ⟩ := M.lim_pair hμ hA'μ hR'μ
    jobtain ⟨q₀, hq₀, hq₀μ⟩ := M.lim_pair hμ (M.ordL_stage hv'μ) hz₀μ
    jobtain ⟨H, hH, hHμ⟩ := M.lim_insert hμ hH'μ hq₀μ
    jobtain ⟨R, hR, hRμ⟩ :=
      N.exists_exactLt_succ_lim noLast hom₂ hKc hK hE hμ hs hvμ h2μ hKμ hEμ hR' hR'μ
    refine ret ⟨H, R, ⟨fun q hq => ?_, fun w hw => ?_⟩, hR, hHμ, hRμ⟩
    · jcases (hH q).1 hq with hq | rfl
      · jobtain ⟨w, z, R₁, hw, hR₁, hz, hqw⟩ := hH'.1 q hq
        exact ret ⟨w, z, R₁, M.o.trans hw hs.1, hR₁, hz, hqw⟩
      · exact ret ⟨v', z₀, R', hs.1, hR', hz₀, hq₀⟩
    · jcases hs.2 w hw with hw' | rfl
      · jobtain ⟨z, hrel⟩ := hH'.2 w hw'
        jobtain ⟨p, hp, hpair⟩ := hrel
        exact ret ⟨z, ret ⟨p, (hH p).2 (ret (Or.inl hp)), hpair⟩⟩
      · exact ret ⟨z₀, ret ⟨q₀, (hH q₀).2 (ret (Or.inr rfl)), hq₀⟩⟩
  · -- a limit stage: collect the values over `L_{l₄}`
    have hv4 : M.o.lt v l₄ := M.o.trans hv1 (M.o.trans h12 (M.o.trans h23 h34))
    have h24 : M.o.lt l₂ l₄ := M.o.trans h23 h34
    have hom₄ : M.o.lt N.om l₄ := M.o.trans hom₂ h24
    have hbv : M.stageLt l₄ (M.ordL v) := M.ordL_stage hv4
    have hpars := N.ltPars_stage hom₄ hK4 hE4
    have hctx : ∀ q, M.stageLt l₄ q → ∀ x ∈ q :: M.ordL v :: N.ltPars K E, M.stageLt l₄ x :=
      fun q hq => cons_stage hq (cons_stage hbv hpars)
    -- the values below `v`, from the induction hypothesis at the successors
    have vals : ∀ w, M.o.lt w v → J (∃ w₁ H' z R, M.o.lt w₁ v ∧ M.IsStageOrderSeq w₁ H' ∧ M.stageLt l₄ H' ∧
        M.Rel H' (M.ordL w) z ∧ M.IsPair z (M.stageSet w) R ∧ M.ExactLt w R ∧
        N.SeqSem (M.stageLt l₄) K E H' (M.ordL w₁) ∧ M.o.lt w w₁) := by
      intro w hw
      jobtain ⟨w₁, hs₁, hw₁v⟩ := lim_succ hl hw
      jobtain ⟨H', -, hH', -, hH'4, -⟩ :=
        ih w₁ hw₁v v l₁ l₂ l₃ l₄ hl h1 h2 h3 h4 hw₁v hv1 h12 h23 h34
      jobtain ⟨z, hrel⟩ := hH'.2 w hs₁.1
      jobtain ⟨w', R, -, hR, he, hpair⟩ := rel_isStageOrderSeq noLast hH' hrel
      have e := M.ordL_injective he
      subst e
      exact ret ⟨w₁, H', z, R, hw₁v, hH', hH'4, hrel, hpair, hR,
        N.seqSem_complete noLast hom₂ hKc hK hE h4 h24 hK4 hE4 (M.o.trans hw₁v hv4) hH' hH'4, hs₁.1⟩
    -- soundness of a value collected over `L_{l₄}`
    have sound : ∀ H b γ z A R, M.stageLt l₄ H → M.stageLt l₄ b →
        N.SeqSem (M.stageLt l₄) K E H b → M.stageLt l₄ γ → M.stageLt l₄ z →
        M.stageLt l₄ A → M.stageLt l₄ R → M.mem γ (M.ordL v) → M.Rel H γ z →
        M.IsPair z A R → J (∃ w, M.o.lt w v ∧ γ = M.ordL w ∧ A = M.stageSet w ∧ M.ExactLt w R) := by
      intro H b γ z A R hH hb hS hγ hz hA hR hγv hrel hpair
      jobtain ⟨w, hw, rfl⟩ := M.exists_of_mem_ordL hγv
      have hγb := (hS.2.2 _ hγ z hz A hA R hR hrel hpair).1
      obtain ⟨h1', h2'⟩ := N.seqSem_sound noLast hK hE h4 hom₄ hK4 hE4 hH hb hS w hγb z A R hrel hpair
      exact ret ⟨w, hw, rfl, h1', h2'⟩
    jobtain ⟨G, hG, hGst⟩ := M.exists_defines l₄ seqMemF (M.ordL v :: N.ltPars K E)
      (cons_stage hbv hpars)
    jobtain ⟨U, hU, hUst⟩ := M.exists_defines l₄ seqUnionF (M.ordL v :: N.ltPars K E)
      (cons_stage hbv hpars)
    refine ret ⟨G, U, ⟨fun q hq => ?_, fun w hw => ?_⟩, fun p => ⟨fun hp => ?_, fun h => ?_⟩,
      hGst μ h4μ, hUst μ h4μ⟩
    · obtain ⟨hq4, hsat⟩ := (hG.2 q).1 hq
      jobtain ⟨H, hH, b, hb, γ, hγ, z, hz, A, hA, R, hR, hS, hγv, hqγz, hrel, hpair⟩ :=
        (N.sat_seqMemF noLast (hctx q hq4)).1 hsat
      jobtain ⟨w, hw, rfl, rfl, hRw⟩ := sound H b γ z A R hH hb hS hγ hz hA hR hγv hrel hpair
      exact ret ⟨w, z, R, hw, hRw, hpair, hqγz⟩
    · jobtain ⟨w₁, H', z, R, hw₁v, -, hH'4, hrel, hpair, -, hS', hww₁⟩ := vals w hw
      have hz4 := (rel_stageLt noLast hH'4 hrel).2
      have hR4 := (pair_stageLt noLast hz4 hpair).2
      have hw4 : M.o.lt w l₄ := M.o.trans hw hv4
      jobtain ⟨q, hq, hq4⟩ := M.lim_pair h4 (M.ordL_stage hw4) hz4
      exact ret ⟨z, ret ⟨q, (hG.2 q).2 ⟨hq4, (N.sat_seqMemF noLast (hctx q hq4)).2
        (ret ⟨H', hH'4, M.ordL w₁, M.ordL_stage (M.o.trans hw₁v hv4), M.ordL w, M.ordL_stage hw4, z,
          hz4, M.stageSet w, M.defineAt_stage hw4 _, R, hR4, hS', (M.ordL_mem_iff w v).2 hw,
          hq, hrel, hpair⟩)⟩, hq⟩⟩
    · obtain ⟨hp4, hsat⟩ := (hU.2 p).1 hp
      jobtain ⟨H, hH, b, hb, γ, hγ, z, hz, A, hA, R, hR, hS, hγv, hrel, hpair, hpR⟩ :=
        (N.sat_seqUnionF noLast (hctx p hp4)).1 hsat
      jobtain ⟨w, hw, -, -, hRw⟩ := sound H b γ z A R hH hb hS hγ hz hA hR hγv hrel hpair
      jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hRw p).1 hpR
      exact ret ⟨x, y, M.stageLt_mono (M.o.le_of_lt hw) hx, M.stageLt_mono (M.o.le_of_lt hw) hy, hpxy,
        hlt⟩
    · jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := h
      jobtain ⟨w, hw, hxw, hyw⟩ := M.lim_stage2 hl hx hy
      jobtain ⟨w₁, H', z, R, hw₁v, -, hH'4, hrel, hpair, hRw, hS', -⟩ := vals w hw
      have hz4 := (rel_stageLt noLast hH'4 hrel).2
      have hR4 := (pair_stageLt noLast hz4 hpair).2
      have hw4 : M.o.lt w l₄ := M.o.trans hw hv4
      have hpR : M.mem p R := (hRw p).2 (ret ⟨x, y, hxw, hyw, hpxy, hlt⟩)
      have hp4 := M.trans_stage hR4 hpR
      exact (hU.2 p).2 ⟨hp4, (N.sat_seqUnionF noLast (hctx p hp4)).2
        (ret ⟨H', hH'4, M.ordL w₁, M.ordL_stage (M.o.trans hw₁v hv4), M.ordL w, M.ordL_stage hw4, z,
          hz4, M.stageSet w, M.defineAt_stage hw4 _, R, hR4, hS', (M.ordL_mem_iff w v).2 hw,
          hrel, hpair, hpR⟩)⟩

end Constructible.Univ.NatStages
