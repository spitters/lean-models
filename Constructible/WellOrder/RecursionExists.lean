/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionLimit

/-!
# The sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩` as a set

`L.exists_stageOrderSeq`: if every nonzero limit stage lies at or above the stage `S.om` of `ω`, then for
every `v` and every chain `l₁ < l₂ < l₃ < l₄ < μ` of limit stages above `v`, the function
`γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals below `v` (`L.IsStageOrderSeq v`) and a set exactly `<_L` on
`L_v` lie in `L_μ`. The proof is an induction along `W`; at a limit `v` the function below `v`
is defined over `L_{l₄}` by `seqMemF` and `<_L ∩ L_v²` by `seqUnionF`, from the recursion
formula `ltSeqF` (`L.seqSem_sound`, `L.seqSem_complete`); the code set and the code order are
built in `L_{l₄}` from `l₂` and `l₃`.

The proof uses the four limits between `v` and `μ` as follows. The addition graph is defined over
`L_{l₂}` and the code order over `L_{l₃}` (`L.exists_codeOrderSet`), so both lie in `L_{l₄}`. For a
limit `v` and `w < v`, the induction hypothesis for the chain `v < l₁ < l₂ < l₃ < l₄` places the
function on the ordinals below `w` in `L_{l₄}`; the function below `v` is defined over `L_{l₄}`.

Counterpart: Devlin, *Constructibility*, II.3 (`⟨<_α | α < λ⟩` is `Σ₁`-definable over `L_λ`
for limit `λ`); Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

theorem ltPars_stage {δ : W} (hom : o.lt S.om δ) {K E : L o} (hK : stageLt o δ K)
    (hE : stageLt o δ E) : ∀ x ∈ ltPars S K E, stageLt o δ x := by
  intro x hx
  simp only [ltPars, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hK
  · exact hE
  · exact ⟨_, rfl, hom⟩
  all_goals exact numeral_lt hom _

include em noLast in
/-- **The parameters of the recursion from a chain of stages**: for `l₁ < l₂ < l₃ < l₄` with `l₂`
and `l₃` limits and `l₁` at or above the stage of `ω`, the codes of formulas lie in `L_{l₂}`, and
the code set `K` and the code order `E` lie in `L_{l₄}`. -/
theorem chain_data {l₁ l₂ l₃ l₄ : W} (hom₁ : o.le S.om l₁) (h2 : o.IsLimit l₂)
    (h3 : o.IsLimit l₃) (h12 : o.lt l₁ l₂) (h23 : o.lt l₂ l₃) (h34 : o.lt l₃ l₄) :
    ∃ K E : L o, o.lt S.om l₂ ∧ (∀ ψ d, IsCode S d ψ → stageLt o l₂ d) ∧
      (∀ d, mem o d K ↔ ∃ φ, IsCode S d φ) ∧
      (∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
        Form.lt φ ψ) ∧ stageLt o l₄ K ∧ stageLt o l₄ E := by
  have hom₂ : o.lt S.om l₂ := o.lt_of_le_of_lt hom₁ h12
  obtain ⟨K, hK, hKst⟩ := exists_codeSet em noLast S h2 hom₂
  obtain ⟨A, hA, hAst⟩ := exists_addSet em noLast S h2 hom₂
  obtain ⟨E, hE, hEst⟩ := exists_codeOrderSet em noLast S h3 (o.trans hom₂ h23) (A := A) hA
    (hAst l₃ h23)
  exact ⟨K, E, hom₂, code_stage em S h2 hom₂, hK, hE, hKst l₄ (o.trans h23 h34), hEst l₄ h34⟩

include em noLast in
/-- **The sequence of `(L_γ, <_L ∩ L_γ²)` below `v`, and `<_L ∩ L_v²`, as sets**: if every
nonzero limit stage lies at or above the stage of `ω`, then for every `v` and all limit stages
`l₁ < l₂ < l₃ < l₄ < μ` above `v`, some `H ∈ L_μ` is the function `γ ↦ (L_γ, <_L ∩ L_γ²)` on the
ordinals below `v`, and some `R ∈ L_μ` is exactly `<_L` on `L_v`. -/
theorem exists_stageOrderSeq (hom_lim : ∀ l : W, o.IsLimit l → (∃ v, o.lt v l) → o.le S.om l) :
    ∀ v l₁ l₂ l₃ l₄ μ : W, o.IsLimit l₁ → o.IsLimit l₂ → o.IsLimit l₃ → o.IsLimit l₄ →
      o.IsLimit μ → o.lt v l₁ → o.lt l₁ l₂ → o.lt l₂ l₃ → o.lt l₃ l₄ → o.lt l₄ μ →
      ∃ H R : L o, IsStageOrderSeq v H ∧ ExactLt v R ∧ stageLt o μ H ∧ stageLt o μ R := by
  intro v
  induction v using wfInduction o.wf with
  | _ v ih =>
    intro l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ hv1 h12 h23 h34 h4μ
    obtain ⟨K, E, hom₂, hKc, hK, hE, hK4, hE4⟩ :=
      chain_data em noLast S (hom_lim l₁ h1 ⟨v, hv1⟩) h2 h3 h12 h23 h34
    have hvμ : o.lt v μ := o.trans hv1 (o.trans h12 (o.trans h23 (o.trans h34 h4μ)))
    have h2μ : o.lt l₂ μ := o.trans h23 (o.trans h34 h4μ)
    have hKμ := stageLt_mono o (o.le_of_lt h4μ) hK4
    have hEμ := stageLt_mono o (o.le_of_lt h4μ) hE4
    rcases stage_cases em v with hmin | ⟨v', hs⟩ | ⟨hl, -⟩
    · -- the least stage: both sets are empty
      have hnone : ∀ x, ¬ stageLt o v x := fun x ⟨n, _, hn⟩ => hmin _ hn
      exact ⟨stageSet o v, stageSet o v,
        ⟨fun q hq => absurd ((mem_stageSet o v q).1 hq) (hnone q), fun w hw => absurd hw (hmin w)⟩,
        exactLt_least hmin, stageSet_stage o hvμ, stageSet_stage o hvμ⟩
    · -- a successor stage: insert the pair at `v'`, and the successor step
      have hv'μ : o.lt v' μ := o.trans hs.1 hvμ
      obtain ⟨H', R', hH', hR', hH'μ, hR'μ⟩ :=
        ih v' hs.1 l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ (o.trans hs.1 hv1) h12 h23 h34 h4μ
      obtain ⟨z₀, hz₀, hz₀μ⟩ := lim_pair o em hμ (stageSet_stage o hv'μ) hR'μ
      obtain ⟨q₀, hq₀, hq₀μ⟩ := lim_pair o em hμ (ordL_stage o hv'μ) hz₀μ
      obtain ⟨H, hH, hHμ⟩ := lim_insert o em hμ hH'μ hq₀μ
      obtain ⟨R, hR, hRμ⟩ :=
        exists_exactLt_succ_lim em noLast S hom₂ hKc hK hE hμ hs hvμ h2μ hKμ hEμ hR' hR'μ
      refine ⟨H, R, ⟨fun q hq => ?_, fun w hw => ?_⟩, hR, hHμ, hRμ⟩
      · rcases (hH q).1 hq with hq | rfl
        · obtain ⟨w, z, R₁, hw, hR₁, hz, hqw⟩ := hH'.1 q hq
          exact ⟨w, z, R₁, o.trans hw hs.1, hR₁, hz, hqw⟩
        · exact ⟨v', z₀, R', hs.1, hR', hz₀, hq₀⟩
      · rcases hs.2 w hw with hw' | rfl
        · obtain ⟨z, p, hp, hpair⟩ := hH'.2 w hw'
          exact ⟨z, p, (hH p).2 (Or.inl hp), hpair⟩
        · exact ⟨z₀, q₀, (hH q₀).2 (Or.inr rfl), hq₀⟩
    · -- a limit stage: collect the values over `L_{l₄}`
      have hv4 : o.lt v l₄ := o.trans hv1 (o.trans h12 (o.trans h23 h34))
      have h24 : o.lt l₂ l₄ := o.trans h23 h34
      have hom₄ : o.lt S.om l₄ := o.trans hom₂ h24
      have hbv : stageLt o l₄ (ordL o v) := ordL_stage o hv4
      have hpars := ltPars_stage S hom₄ hK4 hE4
      have hctx : ∀ q, stageLt o l₄ q → ∀ x ∈ q :: ordL o v :: ltPars S K E, stageLt o l₄ x :=
        fun q hq => cons_stage hq (cons_stage hbv hpars)
      -- the values below `v`, from the induction hypothesis at the successors
      have vals : ∀ w, o.lt w v → ∃ w₁ H' z R, o.lt w₁ v ∧ IsStageOrderSeq w₁ H' ∧ stageLt o l₄ H' ∧
          Rel o H' (ordL o w) z ∧ IsPair o z (stageSet o w) R ∧ ExactLt w R ∧
          SeqSem S (stageLt o l₄) K E H' (ordL o w₁) ∧ o.lt w w₁ := by
        intro w hw
        obtain ⟨w₁, hs₁, hw₁v⟩ := lim_succ em hl hw
        obtain ⟨H', -, hH', -, hH'4, -⟩ :=
          ih w₁ hw₁v v l₁ l₂ l₃ l₄ hl h1 h2 h3 h4 hw₁v hv1 h12 h23 h34
        obtain ⟨z, hrel⟩ := hH'.2 w hs₁.1
        obtain ⟨w', R, -, hR, he, hpair⟩ := rel_isStageOrderSeq em noLast hH' hrel
        obtain rfl := ordL_injective o em he
        exact ⟨w₁, H', z, R, hw₁v, hH', hH'4, hrel, hpair, hR,
          seqSem_complete em noLast S hom₂ hKc hK hE h4 h24 hK4 hE4 (o.trans hw₁v hv4) hH' hH'4,
          hs₁.1⟩
      -- soundness of a value collected over `L_{l₄}`
      have sound : ∀ H b γ z M R, stageLt o l₄ H → stageLt o l₄ b →
          SeqSem S (stageLt o l₄) K E H b → stageLt o l₄ γ → stageLt o l₄ z →
          stageLt o l₄ M → stageLt o l₄ R → mem o γ (ordL o v) → Rel o H γ z →
          IsPair o z M R → ∃ w, o.lt w v ∧ γ = ordL o w ∧ M = stageSet o w ∧ ExactLt w R := by
        intro H b γ z M R hH hb hS hγ hz hM hR hγv hrel hpair
        obtain ⟨w, hw, rfl⟩ := exists_of_mem_ordL em hγv
        have hγb := (hS.2.2 _ hγ z hz M hM R hR hrel hpair).1
        obtain ⟨h1', h2'⟩ := seqSem_sound em noLast S hK hE h4 hom₄ hK4 hE4 hH hb hS w hγb z M R
          hrel hpair
        exact ⟨w, hw, rfl, h1', h2'⟩
      obtain ⟨G, ⟨_, hG⟩, hGst⟩ := exists_defines o l₄ seqMemF (ordL o v :: ltPars S K E)
        (cons_stage hbv hpars)
      obtain ⟨U, ⟨_, hU⟩, hUst⟩ := exists_defines o l₄ seqUnionF (ordL o v :: ltPars S K E)
        (cons_stage hbv hpars)
      refine ⟨G, U, ⟨fun q hq => ?_, fun w hw => ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩,
        hGst μ h4μ, hUst μ h4μ⟩
      · obtain ⟨hq4, hsat⟩ := (hG q).1 hq
        obtain ⟨H, hH, b, hb, γ, hγ, z, hz, M, hM, R, hR, hS, hγv, hqγz, hrel, hpair⟩ :=
          (sat_seqMemF em noLast S (hctx q hq4)).1 hsat
        obtain ⟨w, hw, rfl, rfl, hRw⟩ := sound H b γ z M R hH hb hS hγ hz hM hR hγv hrel hpair
        exact ⟨w, z, R, hw, hRw, hpair, hqγz⟩
      · obtain ⟨w₁, H', z, R, hw₁v, -, hH'4, hrel, hpair, -, hS', hww₁⟩ := vals w hw
        have hz4 := (rel_stage em noLast hH'4 hrel).2
        have hR4 := (pair_stage em noLast hz4 hpair).2
        have hw4 : o.lt w l₄ := o.trans hw hv4
        obtain ⟨q, hq, hq4⟩ := lim_pair o em h4 (ordL_stage o hw4) hz4
        refine ⟨z, q, (hG q).2 ⟨hq4, (sat_seqMemF em noLast S (hctx q hq4)).2
          ⟨H', hH'4, ordL o w₁, ordL_stage o (o.trans hw₁v hv4), ordL o w, ordL_stage o hw4, z,
            hz4, stageSet o w, stageSet_stage o hw4, R, hR4, hS', (ordL_mem_iff o em w v).2 hw,
            hq, hrel, hpair⟩⟩, hq⟩
      · obtain ⟨hp4, hsat⟩ := (hU p).1 hp
        obtain ⟨H, hH, b, hb, γ, hγ, z, hz, M, hM, R, hR, hS, hγv, hrel, hpair, hpR⟩ :=
          (sat_seqUnionF em noLast S (hctx p hp4)).1 hsat
        obtain ⟨w, hw, -, -, hRw⟩ := sound H b γ z M R hH hb hS hγ hz hM hR hγv hrel hpair
        obtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hRw p).1 hpR
        exact ⟨x, y, stageLt_mono o (o.le_of_lt hw) hx, stageLt_mono o (o.le_of_lt hw) hy, hpxy,
          hlt⟩
      · rintro ⟨x, y, hx, hy, hpxy, hlt⟩
        obtain ⟨w, hw, hxw, hyw⟩ := lim_stage2 o hl hx hy
        obtain ⟨w₁, H', z, R, hw₁v, -, hH'4, hrel, hpair, hRw, hS', -⟩ := vals w hw
        have hz4 := (rel_stage em noLast hH'4 hrel).2
        have hR4 := (pair_stage em noLast hz4 hpair).2
        have hw4 : o.lt w l₄ := o.trans hw hv4
        have hpR : mem o p R := (hRw p).2 ⟨x, y, hxw, hyw, hpxy, hlt⟩
        have hp4 := trans_stage o hR4 hpR
        exact (hU p).2 ⟨hp4, (sat_seqUnionF em noLast S (hctx p hp4)).2
          ⟨H', hH'4, ordL o w₁, ordL_stage o (o.trans hw₁v hv4), ordL o w, ordL_stage o hw4, z,
            hz4, stageSet o w, stageSet_stage o hw4, R, hR4, hS', (ordL_mem_iff o em w v).2 hw,
            hrel, hpair, hpR⟩⟩

end L

end Constructible.Hierarchy
