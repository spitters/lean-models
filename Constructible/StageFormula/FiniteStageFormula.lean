/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.FiniteStageSequence
import Constructible.StageFormula.FromStage

/-!
# The formula of `y = L_n` at the finite stages

The statements are relative to `[Truth]` and over a universe `M : Univ V S`.

`finStageEqF` over `[y, b]` expresses `M.FinStageEqSem` (the power-set recursion, no codes);
`sat_finStageEqF`: **in a stage `L_δ`, `finStageEqF` means `M.FinStageEqSem (stageLt δ)`**. With
`finStageEq_sound` and `finStageEq_complete`: in a limit stage `L_μ`, for `y, b ∈ L_μ`,
`L_μ ⊨ finStageEqF[y, b]` iff `b = ordL u` and `y = L_u` for a finite stage `u < μ`
(`sat_finStageEqF_iff`), and `⟨L_w | w ≤ ω₀⟩` (`ω₀` the first nonzero limit) lies in every
later limit stage (`exists_seq_firstLimit`, defined over `L_{ω₀}` by `finSeqF`).

Counterpart: Devlin, *Constructibility*, II.1–II.2; Jech, *Set Theory*, Lemma 13.2.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- Context `[f, b', y, b]`: every `γ ∈ b'` is empty or a successor set. -/
def finF : Form := Form.ball 1 (.or (Form.ball 0 (.neg (.eq 0 0))) (Form.bex 0 (Form.fSuccF 0 1)))

/-- Context `[z', u', p', γ', z, u, p, γ, f, b', y, b]`: `z = 𝒫(z')` (relative to the domain). -/
def powF : Form := .all (.iff (.mem 0 5) (Form.ball 0 (.mem 0 2)))

/-- Context `[z, u, p, γ, f, b', y, b]`: if `γ = γ' ∪ {γ'}`, `γ' ∈ b'`, `(γ', z') ∈ f`, then
`z = 𝒫(z')`. -/
def succFinF : Form :=
  Form.ball 5 (.imp (Form.fSuccF 0 4) (Form.ball 5 (Form.ball 0 (Form.ball 0
    (.imp (Form.fPair 2 3 0) powF)))))

/-- Context `[f, b', y, b]`: every `(γ, z) ∈ f` with `γ ∈ b'` satisfies the conditions. -/
def stepFinF : Form :=
  Form.ball 1 (Form.ball 1 (Form.ball 0 (Form.ball 0
    (.imp (Form.fPair 2 3 0) (.and zeroF succFinF)))))

/-- **The formula of `y = L_n` at the finite stages** over `[y, b]`. -/
def finStageEqF : Form :=
  .and (Form.rename ren1 fOrd)
    (.ex (.ex (.and (Form.fSuccF 3 1) (.and finF (.and totF (.and stepFinF (L.fRel 0 3 2)))))))

/-- Over `[p]`: `p = (γ, y)` with `y = L_γ` at a finite stage. -/
def finSeqF : Form := .ex (.ex (.and (Form.fPair 2 1 0) finStageEqF))

theorem finStageEqF_vlt : Form.vlt 2 finStageEqF = true := by decide

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form fOrd zeroF totF ren1 finF powF succFinF stepFinF finStageEqF finSeqF finStageEqF_vlt)
open Hierarchy.L (fRel delta0_fRel)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

section Formula

variable {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z)

include htr

/-- "Empty or a successor set", for a formula at the head of the valuation. -/
theorem satD_isEmptyOrSucc {γ : S} {l : List S} (hv : ∀ x ∈ γ :: l, D x) :
    SatR D M.mem Eq (.or (Form.ball 0 (.neg (.eq 0 0))) (Form.bex 0 (Form.fSuccF 0 1))) (γ :: l) ↔
      M.IsEmptyOrSucc γ := by
  have := M.eqS_closed
  refine satD_or (satD_J (satD_ball htr hv rfl fun x _ => ?_)) (satD_bex htr hv rfl fun γ' h' =>
    satD_J (satD_of htr h' (Form.delta0_fSuccF 0 1) (M.sat_fSuccF rfl rfl)))
  exact ⟨fun h => h ((SatR_eq_at (a := x) (b := x) rfl rfl).2 rfl), fun h _ => h⟩

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

theorem sat_stepFinF {f b' : S} {l : List S} (hv : ∀ x ∈ f :: b' :: l, D x) :
    SatR D M.mem Eq stepFinF (f :: b' :: l) ↔ ∀ γ z, M.mem γ b' → M.Rel f γ z → M.FinStageClauses D f b' γ z := by
  have cond : ∀ z u p γ, (∀ x ∈ z :: u :: p :: γ :: f :: b' :: l, D x) →
      (SatR D M.mem Eq (.and zeroF succFinF) (z :: u :: p :: γ :: f :: b' :: l) ↔ M.FinStageClauses D f b' γ z) := by
    intro z u p γ hz
    refine and_congr (M.sat_zeroF htr hz) ?_
    have e : SatR D M.mem Eq succFinF (z :: u :: p :: γ :: f :: b' :: l) ↔ ∀ γ', M.mem γ' b' → M.IsSuccSet γ' γ →
        ∀ z', M.Rel f γ' z' → ∀ t, D t → (M.mem t z ↔ ∀ x, M.mem x t → M.mem x z') :=
      satD_ball htr hz rfl fun γ' h' => satD_imp (satD_of htr h' (Form.delta0_fSuccF 0 4) (M.sat_fSuccF rfl rfl))
        (M.satD_rball noLast htr h' rfl fun z' _ _ h'' => satD_all h'' fun t ht => satD_iff (satD_mem rfl rfl)
          (satD_ball htr ht rfl fun x _ => satD_mem rfl rfl))
    exact e.trans ⟨fun h γ' z' h1 h2 h3 => h γ' h1 h2 z' h3, fun h γ' h1 h2 z' h3 => h γ' z' h1 h2 h3⟩
  have e : SatR D M.mem Eq stepFinF (f :: b' :: l) ↔
      ∀ γ, M.mem γ b' → ∀ z, M.Rel f γ z → M.FinStageClauses D f b' γ z :=
    satD_ball htr hv rfl fun γ hγ => M.satD_rball noLast htr hγ rfl fun z u p hz => cond z u p γ hz
  exact e.trans ⟨fun h γ z h1 h2 => h γ h1 z h2, fun h γ h1 z h2 => h γ z h1 h2⟩

end Formula

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **The formula of `y = L_n` at the finite stages means `FinStageEqSem`** in a stage `L_δ`. -/
theorem sat_finStageEqF {δ : V} {y b : S} (hy : M.stageLt δ y) (hb : M.stageLt δ b) :
    M.Sat δ finStageEqF [y, b] ↔ M.FinStageEqSem (M.stageLt δ) y b := by
  have htr := stage_trans (M := M) δ
  have hv : ∀ x ∈ [y, b], M.stageLt δ x := forall_cons hy (forall_cons hb fun _ h => absurd h List.not_mem_nil)
  refine and_congr (M.sat_ord1 hb) (satD_ex hv fun b' hb' => satD_ex hb' fun f hf => satD_J ?_)
  refine and_congr (satD_of htr hf (Form.delta0_fSuccF 3 1) (M.sat_fSuccF rfl rfl)) ?_
  refine and_congr (satD_ball htr hf rfl fun γ hγ => satD_isEmptyOrSucc htr hγ) ?_
  refine and_congr (satD_ball htr hf rfl fun γ hγ => M.satD_dom noLast htr hγ rfl) ?_
  exact and_congr (sat_stepFinF htr noLast hf) (satD_of htr hf (delta0_fRel 0 3 2) (M.sat_fRel noLast rfl rfl rfl))

/-- **`y = L_n` is defined by `finStageEqF` in every limit stage**: `L_μ ⊨ finStageEqF[y, b]` iff
`b = ordL u`, `y = L_u` for a finite stage `u < μ`. -/
theorem sat_finStageEqF_iff {μ : V} (hμ : M.o.IsLimit μ) {y b : S} (hy : M.stageLt μ y)
    (hb : M.stageLt μ b) :
    M.Sat μ finStageEqF [y, b] ↔ J (∃ u, M.FinStage u ∧ M.o.lt u μ ∧ b = M.ordL u ∧ y = M.stageSet u) := by
  refine (sat_finStageEqF noLast hy hb).trans ⟨fun h => ?_, fun h => ?_⟩
  · jobtain ⟨u, huμ, rfl⟩ := (M.ordAt μ).2 b h.1 hb
    exact map (fun ⟨b', _, f, _, hsucc, hfin, _⟩ => ⟨u, finStage_of_isEmptyOrSucc hsucc hfin, huμ, rfl,
      finStageEq_sound noLast huμ h⟩) h.2
  · jobtain ⟨u, hfin, huμ, rfl, rfl⟩ := h
    exact finStageEq_complete noLast hfin hμ huμ

/-- The same with further values at the end of the valuation. -/
theorem sat_finStageEqF_app {μ : V} (hμ : M.o.IsLimit μ) {y b : S} (l : List S) (hy : M.stageLt μ y)
    (hb : M.stageLt μ b) :
    M.Sat μ finStageEqF (y :: b :: l) ↔
      J (∃ u, M.FinStage u ∧ M.o.lt u μ ∧ b = M.ordL u ∧ y = M.stageSet u) :=
  (SatR_append finStageEqF 2 [y, b] l finStageEqF_vlt (Nat.le_refl _)).trans (sat_finStageEqF_iff noLast hμ hy hb)

/-- **`⟨L_w | w ≤ ω₀⟩` lies in every limit stage above `ω₀`**, for a limit `ω₀` with no nonzero limit
below it: its part below `ω₀` is defined over `L_{ω₀}` by `finSeqF`. -/
theorem exists_seq_firstLimit {ω₀ : V} (hω₀ : M.o.IsLimit ω₀)
    (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v) {μ : V} (hμ : M.o.IsLimit μ) (hω₀μ : M.o.lt ω₀ μ) :
    J (∃ F, M.IsSeqOn (fun w => M.o.le w ω₀) F ∧ M.stageLt μ F) := by
  have htr := stage_trans (M := M) ω₀
  jobtain ⟨G, ⟨_, hG⟩, hGst⟩ := M.exists_defines ω₀ finSeqF [] (fun _ h => absurd h List.not_mem_nil)
  have sem : ∀ p, M.stageLt ω₀ p → (M.Sat ω₀ finSeqF [p] ↔ J (∃ γ, M.stageLt ω₀ γ ∧ ∃ y, M.stageLt ω₀ y ∧
      M.IsPair p γ y ∧ J (∃ u, M.FinStage u ∧ M.o.lt u ω₀ ∧ γ = M.ordL u ∧ y = M.stageSet u))) := fun p hp =>
    satD_ex (forall_cons hp fun _ h => absurd h List.not_mem_nil) fun γ hγ => satD_ex hγ fun y hy =>
      satD_J (and_congr (satD_of htr hy (Form.delta0_fPair 2 1 0) (M.sat_fPair noLast rfl rfl rfl))
        (sat_finStageEqF_app noLast hω₀ [p] (hy y List.mem_cons_self) (hγ γ List.mem_cons_self)))
  have hG' : M.IsSeqOn (fun w => M.o.lt w ω₀) G := by
    refine fun p => (hG p).trans ⟨fun ⟨hp, hsat⟩ => ?_, fun h => ?_⟩
    · jobtain ⟨γ, _, y, _, hpair, h⟩ := (sem p hp).1 hsat
      jobtain ⟨w, _, hw, rfl, rfl⟩ := h
      exact ret ⟨w, hw, hpair⟩
    · jobtain ⟨w, hw, hpair⟩ := h
      jobtain ⟨q, hq, hqω⟩ := M.lim_pair hω₀ (M.ordL_stage hw) (M.stageSet_stage hw)
      have hp : M.stageLt ω₀ p := M.pair_unique hq hpair ▸ hqω
      exact ⟨hp, (sem p hp).2 (ret ⟨M.ordL w, M.ordL_stage hw, M.stageSet w, M.stageSet_stage hw, hpair,
        ret ⟨w, hfirst w hw, hw, rfl, rfl⟩⟩)⟩
  refine seq_insert hμ hω₀μ hG' (hGst μ hω₀μ) fun w => ⟨fun h => bind h id, map ?_⟩
  rintro (h | rfl)
  · exact M.o.le_of_lt h
  · exact M.o.le_refl w

end Constructible.Univ
