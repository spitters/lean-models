/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionExists
import Constructible.Condensation.Numerals

/-!
# `<_L` at every stage, and `L.lt` as a formula over a later limit stage

Consequences of `L.exists_stageOrderSeq`, under the hypothesis that every nonzero limit stage lies at or
above the stage `S.om` of `ω` (`L.omegaLeLimits_of_canonical`: it holds for canonical numerals) and that
limit stages are unbounded:

* `L.exists_exactLt_all`: **`<_L ∩ L_v²` is a set for every `v`**;
* `L.exists_stageOrderSeq_all`, `L.isStageOrderSeq_unique`: the sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩` exists
  and is unique;
* `ltF`, `L.sat_ltF`: **`L.lt` restricted to a limit stage `L_μ` is defined by `ltF` over every
  limit stage `L_δ` with three limit stages between `μ` and `δ`**, with the parameters the code
  set, the code order, `ω` and the numerals `0 … 4`;
* `L.omegaLeLimits_lex`, `L.exists_exactLt_lex`: the hypotheses hold for the witness `lexStages`.

Counterpart: Devlin, *Constructibility*, II.3 (`<_L ∩ L_α²` is definable over `L_α` uniformly);
Jech, *Set Theory*, Theorem 13.18; Kunen, *Set Theory*, VI.4.
-/

namespace Constructible.Hierarchy

universe u

/-- `ltSeqF` at `[H, b, K, E, ω, 0 … 4]` under `[p, R, M, z, γ, b, H, x, y, K, E, ω, 0 … 4]`. -/
def renLtF : Nat → Nat
  | 0 => 6 | 1 => 5 | j + 2 => j + 9

/-- **`x <_L y` as a formula** over `[x, y, K, E, ω, 0 … 4]`: some `(H, b)` satisfies `ltSeqF`,
with a value `(M, R)` at some `γ` and `(x, y) ∈ R`. -/
def ltF : Form :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.and (Form.rename renLtF ltSeqF) (.and (L.fRel 6 4 3)
    (.and (Form.fPair 3 2 1) (.and (.mem 0 1) (Form.fPair 0 7 8)))))))))))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- Every nonzero limit stage lies at or above the stage of `ω`. -/
def OmegaLeLimits (S : NatStages o) : Prop := ∀ l : W, o.IsLimit l → (∃ v, o.lt v l) → o.le S.om l

/-- **The hypothesis `L.OmegaLeLimits` holds for canonical numerals**: if no nonzero limit lies below `ω₀` and
`S.om ≤ ω₀`, every nonzero limit lies at or above `S.om`. -/
theorem omegaLeLimits_of_canonical {ω₀ : W} (hfirst : ∀ v, o.lt v ω₀ → FinStage (o := o) v)
    (hom : o.le S.om ω₀) : OmegaLeLimits S := by
  intro l hl hne
  rcases o.tri l ω₀ with h | rfl | h
  · exact absurd ⟨hl, hne⟩ (hfirst l h l (Or.inr rfl))
  · exact hom
  · exact le_trans_W o hom (o.le_of_lt h)

/-- Four limit stages above `v` and a fifth above them, when limit stages are unbounded. -/
theorem exists_chain (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) (v : W) :
    ∃ l₁ l₂ l₃ l₄ μ : W, o.IsLimit l₁ ∧ o.IsLimit l₂ ∧ o.IsLimit l₃ ∧ o.IsLimit l₄ ∧
      o.IsLimit μ ∧ o.lt v l₁ ∧ o.lt l₁ l₂ ∧ o.lt l₂ l₃ ∧ o.lt l₃ l₄ ∧ o.lt l₄ μ := by
  obtain ⟨l₁, h1, hl₁⟩ := hlim v
  obtain ⟨l₂, h2, hl₂⟩ := hlim l₁
  obtain ⟨l₃, h3, hl₃⟩ := hlim l₂
  obtain ⟨l₄, h4, hl₄⟩ := hlim l₃
  obtain ⟨μ, h5, hμ⟩ := hlim l₄
  exact ⟨l₁, l₂, l₃, l₄, μ, hl₁, hl₂, hl₃, hl₄, hμ, h1, h2, h3, h4, h5⟩

include em noLast in
/-- **`<_L ∩ L_v²` is a set for every `v`**, when limit stages are unbounded and the nonzero ones lie
at or above the stage of `ω`. -/
theorem exists_exactLt_all (hom_lim : OmegaLeLimits S) (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ)
    (v : W) : ∃ R : L o, ExactLt v R := by
  obtain ⟨l₁, l₂, l₃, l₄, μ, h1, h2, h3, h4, hμ, a, b, c, d, e⟩ := exists_chain hlim v
  obtain ⟨-, R, -, hR, -, -⟩ := exists_stageOrderSeq em noLast S hom_lim v l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ a b c d e
  exact ⟨R, hR⟩

include em noLast in
/-- **The sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩` exists** for every `v`, under the hypotheses of
`L.exists_exactLt_all`. -/
theorem exists_stageOrderSeq_all (hom_lim : OmegaLeLimits S) (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ)
    (v : W) : ∃ H : L o, IsStageOrderSeq v H := by
  obtain ⟨l₁, l₂, l₃, l₄, μ, h1, h2, h3, h4, hμ, a, b, c, d, e⟩ := exists_chain hlim v
  obtain ⟨H, -, hH, -, -, -⟩ := exists_stageOrderSeq em noLast S hom_lim v l₁ l₂ l₃ l₄ μ h1 h2 h3 h4 hμ a b c d e
  exact ⟨H, hH⟩

include em noLast in
/-- **The sequence `⟨(L_γ, <_L ∩ L_γ²) | γ < v⟩` is unique.** -/
theorem isStageOrderSeq_unique {v : W} {H H' : L o} (h : IsStageOrderSeq v H) (h' : IsStageOrderSeq v H') :
    H = H' := by
  have half : ∀ {H H' : L o}, IsStageOrderSeq v H → IsStageOrderSeq v H' → ∀ q, mem o q H → mem o q H' := by
    intro H H' h h' q hq
    obtain ⟨w, z, R, hw, hR, hz, hq⟩ := h.1 q hq
    obtain ⟨z', q', hq', hpair'⟩ := h'.2 w hw
    obtain ⟨w', R', -, hR', he, hz'⟩ := rel_isStageOrderSeq em noLast h' ⟨q', hq', hpair'⟩
    obtain rfl := ordL_injective o em he
    obtain rfl : R = R' := exactLt_unique hR hR'
    obtain rfl : z = z' := pair_unique hz hz'
    obtain rfl : q = q' := pair_unique hq hpair'
    exact hq'
  exact ext o H H' fun q => ⟨half h h' q, half h' h q⟩

section Formula

variable {δ : W} {K E x y : L o} (hctx : ∀ z ∈ x :: y :: ltPars S K E, stageLt o δ z)

include em noLast hctx in
theorem sat_ltF_iff :
    SatR (stageLt o δ) (mem o) Eq ltF (x :: y :: ltPars S K E) ↔
      ∃ H, stageLt o δ H ∧ ∃ b, stageLt o δ b ∧ ∃ γ, stageLt o δ γ ∧ ∃ z, stageLt o δ z ∧
        ∃ M, stageLt o δ M ∧ ∃ R, stageLt o δ R ∧ ∃ p, stageLt o δ p ∧
          SeqSem S (stageLt o δ) K E H b ∧ Rel o H γ z ∧ IsPair o z M R ∧ mem o p R ∧
            IsPair o p x y := by
  simp only [ltF, SatR_ex]
  refine exists_congr fun H => and_congr_right fun h1 => exists_congr fun b =>
    and_congr_right fun h2 => exists_congr fun γ => and_congr_right fun h3 => exists_congr
      fun z => and_congr_right fun h4 => exists_congr fun M => and_congr_right fun h5 =>
        exists_congr fun R => and_congr_right fun h6 => exists_congr fun p =>
          and_congr_right fun h7 => ?_
  have hv := cons_stage h7 (cons_stage h6 (cons_stage h5 (cons_stage h4 (cons_stage h3
    (cons_stage h2 (cons_stage h1 hctx))))))
  have hHb : ∀ z ∈ H :: b :: ltPars S K E, stageLt o δ z :=
    cons_stage h1 (cons_stage h2 fun z hz => hctx z (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hz)))
  rw [SatR_and, SatR_rename_lt ltSeqF 10 renLtF (H :: b :: ltPars S K E) _ ltSeqF_vlt
      (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl),
    sat_ltSeqF em noLast S hHb, SatR_and, sat_fRel_domain em noLast hv rfl rfl rfl, SatR_and,
    sat_fPair_domain em noLast hv rfl rfl rfl, SatR_and, SatR_mem_at rfl rfl,
    sat_fPair_domain em noLast hv rfl rfl rfl]

end Formula

include em noLast in
/-- **`L.lt` on a limit stage `L_μ` as a formula over a later limit stage**: for limit stages
`μ < l₂ < l₃ < l₄ < δ`, with `K` the code set and `E` the code order in `L_δ`, and every nonzero
limit stage at or above the stage of `ω`, `ltF` holds in `L_δ` of `x, y ∈ L_μ` iff `x <_L y`. -/
theorem sat_ltF (hom_lim : OmegaLeLimits S) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {μ l₂ l₃ l₄ δ : W} (hμ : o.IsLimit μ) (h2 : o.IsLimit l₂) (h3 : o.IsLimit l₃)
    (h4 : o.IsLimit l₄) (hδ : o.IsLimit δ) (hμ2 : o.lt μ l₂) (h23 : o.lt l₂ l₃)
    (h34 : o.lt l₃ l₄) (h4δ : o.lt l₄ δ) (hKδ : stageLt o δ K) (hEδ : stageLt o δ E)
    {x y : L o} (hx : stageLt o μ x) (hy : stageLt o μ y) :
    SatR (stageLt o δ) (mem o) Eq ltF (x :: y :: ltPars S K E) ↔ lt o x y := by
  have hμδ : o.lt μ δ := o.trans hμ2 (o.trans h23 (o.trans h34 h4δ))
  have hne : ∃ v, o.lt v μ := by
    obtain ⟨n, -, hn⟩ := hx
    exact ⟨_, hn⟩
  have hom₂ : o.lt S.om l₂ := o.lt_of_le_of_lt (hom_lim μ hμ hne) hμ2
  have hom : o.lt S.om δ := o.trans hom₂ (o.trans h23 (o.trans h34 h4δ))
  have hxδ : stageLt o δ x := stageLt_mono o (o.le_of_lt hμδ) hx
  have hyδ : stageLt o δ y := stageLt_mono o (o.le_of_lt hμδ) hy
  have hctx := cons_stage hxδ (cons_stage hyδ (ltPars_stage S hom hKδ hEδ))
  rw [sat_ltF_iff em noLast S hctx]
  constructor
  · rintro ⟨H, hH, b, hb, γ, hγ, z, hz, M, hM, R, hR, p, -, hS, hrel, hpair, hpR, hpxy⟩
    have hγb := (hS.2.2 γ hγ z hz M hM R hR hrel hpair).1
    obtain ⟨w, -, rfl⟩ := (ordAt o em δ).2 γ (IsOrd.of_mem o hS.1 hγb) hγ
    obtain ⟨-, hRw⟩ := seqSem_sound em noLast S hK hE hδ hom hKδ hEδ hH hb hS w hγb z M R hrel hpair
    obtain ⟨x', y', -, -, hpxy', hlt⟩ := (hRw p).1 hpR
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpxy hpxy'
    exact hlt
  · intro hlt
    obtain ⟨w, hwμ, hxw, hyw⟩ := lim_stage2 o hμ hx hy
    obtain ⟨w₁, hs₁, hw₁μ⟩ := lim_succ em hμ hwμ
    obtain ⟨H, -, hH, -, hHδ, -⟩ :=
      exists_stageOrderSeq em noLast S hom_lim w₁ μ l₂ l₃ l₄ δ hμ h2 h3 h4 hδ hw₁μ hμ2 h23 h34 h4δ
    have hS := seqSem_complete em noLast S hom₂ (code_stage em S h2 hom₂) hK hE hδ
      (o.trans h23 (o.trans h34 h4δ)) hKδ hEδ (o.trans hw₁μ hμδ) hH hHδ
    obtain ⟨z, hrel⟩ := hH.2 w hs₁.1
    obtain ⟨w', R, -, hR, he, hpair⟩ := rel_isStageOrderSeq em noLast hH hrel
    obtain rfl := ordL_injective o em he
    have hzδ := (rel_stage em noLast hHδ hrel).2
    have hRδ := (pair_stage em noLast hzδ hpair).2
    obtain ⟨p, hp, -⟩ := lim_pair o em hδ hxδ hyδ
    have hpR : mem o p R := (hR p).2 ⟨x, y, hxw, hyw, hp, hlt⟩
    have hwδ : o.lt w δ := o.trans hwμ hμδ
    exact ⟨H, hHδ, ordL o w₁, ordL_stage o (o.trans hw₁μ hμδ), ordL o w, ordL_stage o hwδ, z, hzδ,
      stageSet o w, stageSet_stage o hwδ, R, hRδ, p, trans_stage o hRδ hpR, hS, hrel, hpair, hpR,
      hp⟩

/-- **The hypotheses hold for the witness `lexStages`** (the stages `ω · ω`). -/
theorem omegaLeLimits_lex : OmegaLeLimits lexStages := by
  obtain ⟨-, hfirst, -, hom⟩ := lexStages_canonical
  exact omegaLeLimits_of_canonical lexStages hfirst hom

include em in
/-- **Instance**: for the stages `ω · ω`, `<_L ∩ L_v²` is a set for every `v`. -/
theorem exists_exactLt_lex (v : Nat × Nat) : ∃ R : L lexWO, ExactLt v R :=
  exists_exactLt_all em (fun v => ⟨(v.1 + 1, 0), Or.inl (Nat.lt_succ_self _)⟩) lexStages omegaLeLimits_lex
    lexWO_lim_unbounded v

end L

end Constructible.Hierarchy
