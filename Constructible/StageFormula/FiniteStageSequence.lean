/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.FiniteStage
import Constructible.StageFormula.FromStageComplete

/-!
# `y = L_n` at the finite stages, without codes

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; `L.FinStage` is
the classical definition.

Below the first nonzero limit each successor stage is the full power set of the stage before it
(`stageSet_succ_fin`), so `y = L_n` needs no satisfaction relation:
`M.FinStageEqSem D y b` says that `b` is an ordinal all of whose members and itself are `∅` or
successors, and some `f ∈ D` on `b ∪ {b}` has `f(∅) = ∅`, `f(γ + 1) = 𝒫(f(γ))` (relative to `D`)
and `f(b) = y`.

* `finStageEq_sound`: **soundness** in a stage `L_μ` above `u`: `FinStageEqSem` at `(y, ordL u)` gives
  `y = L_u`;
* `exists_finSeq`: for a stage `u` with no nonzero limit at or below it, the function
  `⟨L_w | w ≤ u⟩` lies in every limit stage above `u`;
* `finStageEq_complete`: **completeness** in limit stages.

Counterpart: Devlin, *Constructibility*, II.1 (`L_n = V_n`); Jech, *Set Theory*, Lemma 13.2.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- `γ` is empty or a successor set. -/
abbrev IsEmptyOrSucc (γ : S) : Prop := J ((∀ x, M.mem x γ → J False) ∨ ∃ γ', M.mem γ' γ ∧ M.IsSuccSet γ' γ)

/-- The conditions of `M.FinStageEqSem` at `(γ, z)`. -/
abbrev FinStageClauses (D : S → Prop) (f b' γ z : S) : Prop :=
  ((∀ x, M.mem x γ → J False) → ∀ x, M.mem x z → J False) ∧
    ∀ γ' z', M.mem γ' b' → M.IsSuccSet γ' γ → M.Rel f γ' z' →
      ∀ t, D t → (M.mem t z ↔ ∀ x, M.mem x t → M.mem x z')

instance finStageClauses_closed (D : S → Prop) (f b' γ z : S) : Closed (M.FinStageClauses D f b' γ z) :=
  ⟨fun h => ⟨fun h0 x hx => bind h fun h => h.1 h0 x hx,
    fun γ' z' h1 h2 h3 t ht => Closed.out (map (fun h => h.2 γ' z' h1 h2 h3 t ht) h)⟩⟩

/-- `y = L_b` at a finite `b`, with the quantifiers of the power set over `D`. -/
def FinStageEqSem (D : S → Prop) (y b : S) : Prop :=
  M.IsOrd b ∧ J (∃ b', D b' ∧ ∃ f, D f ∧ M.IsSuccSet b b' ∧ (∀ γ, M.mem γ b' → M.IsEmptyOrSucc γ) ∧
    (∀ γ, M.mem γ b' → J (∃ z, M.Rel f γ z)) ∧
    (∀ γ z, M.mem γ b' → M.Rel f γ z → M.FinStageClauses D f b' γ z) ∧ M.Rel f b y)

instance (D : S → Prop) (y b : S) : Closed (M.FinStageEqSem D y b) := inferInstanceAs (Closed (_ ∧ J _))

variable {M}

/-- The ordinal of a nonzero limit stage is neither empty nor a successor set. -/
theorem ordL_limit_not {v : V} (hl : M.o.IsLimit v) {v₀ : V} (hv₀ : M.o.lt v₀ v) (h : M.IsEmptyOrSucc (M.ordL v)) :
    J False := by
  jcases h with h | ⟨γ', hγ', hs⟩
  · exact h _ ((M.ordL_mem_iff v₀ v).2 hv₀)
  · jobtain ⟨v', hv'v, rfl⟩ := M.exists_of_mem_ordL hγ'
    have hsucc := M.isSucc_of_succSet hs
    jobtain ⟨v'', h1, h2⟩ := hl v' hv'v
    exact M.not_lt_of_le (hsucc.2 v'' h2) h1

/-- A stage whose ordinal and all smaller ones are empty or successor sets is finite. -/
theorem finStage_of_isEmptyOrSucc {u : V} {b' : S} (hsucc : M.IsSuccSet (M.ordL u) b')
    (h : ∀ γ, M.mem γ b' → M.IsEmptyOrSucc γ) :
    M.FinStage u := fun _ hw ⟨hwl, _, hw₀⟩ => ordL_limit_not hwl hw₀ (h _ (M.mem_succSet_of_le hsucc hw))

/-- **`⟨L_w | w ≤ u⟩` lies in every limit stage above a finite stage `u`.** -/
theorem exists_finSeq (u : V) : M.FinStage u → ∀ μ, M.o.IsLimit μ → M.o.lt u μ →
    J (∃ F, M.IsSeqOn (fun w => M.o.le w u) F ∧ M.stageLt μ F) := by
  refine M.o.wf.induction (C := fun u => M.FinStage u → ∀ μ, M.o.IsLimit μ → M.o.lt u μ →
    J (∃ F, M.IsSeqOn (fun w => M.o.le w u) F ∧ M.stageLt μ F)) u fun u ih hfin μ hμ huμ => ?_
  jcases M.stage_cases u with hmin | ⟨u', hu'⟩ | hlim
  · refine seq_insert hμ huμ (seqOn_empty (M.ordL_zero u hmin)) (M.ordL_stage huμ) fun w =>
      ⟨fun h => ?_, map ?_⟩
    · jobtain h := h
      jcases h with h | rfl
      · exact absurd' (hmin w h)
      · exact ret (Or.inr rfl)
    · rintro (h | rfl)
      · exact h.elim
      · exact M.o.le_refl w
  · jobtain ⟨G, hG, hGμ⟩ := ih u' hu'.1 (hfin.mono (M.o.le_of_lt hu'.1)) μ hμ (M.o.trans hu'.1 huμ)
    refine seq_insert hμ huμ hG hGμ fun w => ⟨fun h => ?_, map ?_⟩
    · jobtain h := h
      exact map (Or.imp (fun h => hu'.2 w h) id) h
    · rintro (h | rfl)
      · exact M.o.le_of_lt (M.o.lt_of_le_of_lt h hu'.1)
      · exact M.o.le_refl w
  · exact absurd' (hfin u (M.o.le_refl u) hlim)

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **Soundness of `y = L_n` at the finite stages**, in a stage `L_μ` above `u`. -/
theorem finStageEq_sound {μ u : V} (huμ : M.o.lt u μ) {y : S}
    (h : M.FinStageEqSem (M.stageLt μ) y (M.ordL u)) : y = M.stageSet u := by
  have := M.eqS_closed
  obtain ⟨_, h⟩ := h
  jobtain ⟨b', _, f, hfD, hsucc, hfin, htot, hstep, hfy⟩ := h
  have hfinu : M.FinStage u := finStage_of_isEmptyOrSucc hsucc hfin
  have memb' : ∀ v, M.o.le v u → M.mem (M.ordL v) b' := fun v => M.mem_succSet_of_le hsucc
  have claim : ∀ v, M.o.le v u → ∀ z, M.Rel f (M.ordL v) z → z = M.stageSet v := by
    intro v
    refine M.o.wf.induction (C := fun v => M.o.le v u → ∀ z, M.Rel f (M.ordL v) z → z = M.stageSet v) v
      fun v ih hvu z hz => ?_
    obtain ⟨h0, hS⟩ := hstep (M.ordL v) z (memb' v hvu) hz
    have hvμ : M.o.lt v μ := M.o.lt_of_le_of_lt hvu huμ
    jcases M.stage_cases v with hmin | ⟨v', hv'⟩ | hlim
    · exact M.ext _ _ fun x => ⟨fun hx => absurd' (h0 (fun x hx => M.ordL_zero v hmin x hx) x hx),
        fun hx => absurd' (M.stageSet_least hmin x hx)⟩
    · have hv'u : M.o.le v' u := M.o.le_of_lt (M.o.lt_of_lt_of_le hv'.1 hvu)
      jobtain ⟨z', hz'⟩ := htot (M.ordL v') (memb' v' hv'u)
      obtain rfl := ih v' hv'.1 hv'u z' hz'
      have hP := hS (M.ordL v') (M.stageSet v') (memb' v' hv'u) (M.ordL_succ hv') hz'
      have hpow := stageSet_succ_fin hv' (hfinu.mono hv'u)
      -- `z ∈ L_μ`
      have hzμ : M.stageLt μ z := by
        jobtain ⟨p, hp, u', hu', hzu', _⟩ := (M.rel_iff_chain noLast).1 hz
        exact M.trans_stage (M.trans_stage (M.trans_stage hfD hp) hu') hzu'
      refine M.ext _ _ fun x => ⟨fun hx => (hpow x).2 ((hP x (M.trans_stage hzμ hx)).1 hx), fun hx => ?_⟩
      exact (hP x (M.stageLt_mono (M.o.le_of_lt hvμ) ((M.mem_stageSet v x).1 hx))).2 ((hpow x).1 hx)
    · exact absurd' (hfinu v hvu hlim)
  exact claim u (M.o.le_refl u) y hfy

/-- **Completeness of `y = L_n` at the finite stages**, in every limit stage above. -/
theorem finStageEq_complete {u μ : V} (hfin : M.FinStage u) (hμ : M.o.IsLimit μ)
    (huμ : M.o.lt u μ) : M.FinStageEqSem (M.stageLt μ) (M.stageSet u) (M.ordL u) := by
  jobtain ⟨F, hF, hFμ⟩ := exists_finSeq u hfin μ hμ huμ
  have hR := rel_seqOn noLast hF
  jobtain ⟨u₁, hu₁, hu₁μ⟩ := M.exists_succ_lt hμ huμ
  refine ⟨M.isOrd_ordL u, ret ⟨M.ordL u₁, M.ordL_stage hu₁μ, F, hFμ, M.ordL_succ hu₁,
    fun γ hγ => ?_, fun γ hγ => ?_, fun γ z _ hrel => ?_, (hR _ _).2 (ret ⟨u, M.o.le_refl u, rfl, rfl⟩)⟩⟩
  · jobtain ⟨w, hw, rfl⟩ := M.exists_of_mem_ordL hγ
    jcases M.stage_cases w with hmin | ⟨w', hw'⟩ | hlim
    · exact ret (Or.inl (M.ordL_zero w hmin))
    · exact ret (Or.inr ⟨M.ordL w', (M.ordL_mem_iff w' w).2 hw'.1, M.ordL_succ hw'⟩)
    · exact absurd' (hfin w (hu₁.2 w hw) hlim)
  · jobtain ⟨w, hw, rfl⟩ := M.exists_of_mem_ordL hγ
    exact ret ⟨_, (hR _ _).2 (ret ⟨w, hu₁.2 w hw, rfl, rfl⟩)⟩
  · refine ⟨fun h0 => ?_, fun γ' z' _ hsucc hrel' t _ => ?_⟩
    · jobtain ⟨w, _, rfl, rfl⟩ := (hR _ _).1 hrel
      exact M.stageSet_least fun v hv => h0 _ ((M.ordL_mem_iff v w).2 hv)
    jobtain ⟨w, hw, rfl, rfl⟩ := (hR _ _).1 hrel
    jobtain ⟨w', hw', rfl, rfl⟩ := (hR _ _).1 hrel'
    exact stageSet_succ_fin (M.isSucc_of_succSet hsucc) (hfin.mono hw') t

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

/-- No nonzero limit at or below `w`. -/
def FinStage {W : Type u} {o : WO W} (w : W) : Prop := ∀ v, o.le v w → ¬ (o.IsLimit v ∧ ∃ v', o.lt v' v)

end Constructible.Hierarchy.L
