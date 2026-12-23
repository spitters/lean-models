/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionComplete
import Constructible.WellOrder.Universe.RecursionSound

/-!
# Completeness of the recursion formula of the order, inside a universe

The general form of `Constructible.WellOrder.RecursionComplete`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.

`IsStageOrderSeq v H`: `H` is the function `γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals `γ < v`.
`NatStages.seqSem_complete`: let `c` lie above `ω`, with the codes of formulas in `L_c`. In a limit stage `L_δ` above
`v` and `c`, holding `H`, the code set `K` and the code order `E`, such an `H` satisfies `SeqSem` with `b = ordL v`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- `H` is the function `γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals below `v`. -/
def IsStageOrderSeq (M : Univ V S) (v : V) (H : S) : Prop :=
  (∀ q, M.mem q H → J (∃ w z R, M.o.lt w v ∧ M.ExactLt w R ∧ M.IsPair z (M.stageSet w) R ∧
    M.IsPair q (M.ordL w) z)) ∧
  ∀ w, M.o.lt w v → J (∃ z, M.Rel H (M.ordL w) z)

theorem rel_isStageOrderSeq (noLast : ∀ v, J (∃ w, M.o.lt v w)) {v : V} {H : S} (hH : M.IsStageOrderSeq v H) {γ z : S}
    (h : M.Rel H γ z) :
    J (∃ w R, M.o.lt w v ∧ M.ExactLt w R ∧ γ = M.ordL w ∧ M.IsPair z (M.stageSet w) R) := by
  jobtain ⟨q, hq, hpair⟩ := h
  jobtain ⟨w, z', R, hw, hR, hz', hq'⟩ := hH.1 q hq
  obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair hq'
  subst e1 e2
  exact ret ⟨w, R, hw, hR, rfl, hz'⟩

/-- Below a stage that is no successor, two elements of it lie in an earlier stage. -/
theorem nonsucc_stage2 {w : V} (hns : (∃ w', M.o.IsSucc w' w) → J False) {x y : S} (hx : M.stageLt w x)
    (hy : M.stageLt w y) : J (∃ v, M.o.lt v w ∧ M.stageLt v x ∧ M.stageLt v y) := by
  jcases M.stage_cases w with hmin | hsucc | ⟨hl, -⟩
  · jobtain ⟨n, _, hn⟩ := hx
    exact absurd' (hmin _ hn)
  · exact absurd' (hns hsucc)
  · exact M.lim_stage2 hl hx hy

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **Completeness of the recursion of the order**: in a limit stage `L_δ` above `v` and above the stage `c` of
the codes of formulas (`c` above `ω`), holding `H`, the code set `K` and the code order `E`, the function
`γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals below `v` satisfies `SeqSem` with `b = ordL v`. -/
theorem seqSem_complete {c : V} (hcom : M.o.lt N.om c)
    (hKc : ∀ ψ d, N.IsCode d ψ → M.stageLt c d) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {E : S} (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    {δ : V} (hδ : M.o.IsLimit δ) (hcδ : M.o.lt c δ) (hKδ : M.stageLt δ K) (hEδ : M.stageLt δ E)
    {v : V} (hvδ : M.o.lt v δ) {H : S} (hH : M.IsStageOrderSeq v H) (hHδ : M.stageLt δ H) :
    N.SeqSem (M.stageLt δ) K E H (M.ordL v) := by
  have val : ∀ {w : V}, M.o.lt w v → J (∃ z R, M.stageLt δ z ∧ M.stageLt δ R ∧ M.ExactLt w R ∧
      M.Rel H (M.ordL w) z ∧ M.IsPair z (M.stageSet w) R) := by
    intro w hw
    jobtain ⟨z, hrel⟩ := hH.2 w hw
    jobtain ⟨w', R, -, hR, he, hpair⟩ := rel_isStageOrderSeq noLast hH hrel
    have e := M.ordL_injective he
    subst e
    have hzδ := (rel_stageLt noLast hHδ hrel).2
    exact ret ⟨z, R, hzδ, (pair_stageLt noLast hzδ hpair).2, hR, hrel, hpair⟩
  refine ⟨M.isOrd_ordL v, fun γ _ hγ => ?_, fun γ _ z hzδ A hAδ R hRδ hrel hpair => ?_⟩
  · jobtain ⟨w, hw, rfl⟩ := M.exists_of_mem_ordL hγ
    jobtain ⟨z, R, hzδ, hRδ, -, hrel, hpair⟩ := val hw
    exact ret ⟨z, hzδ, _, M.defineAt_stage (M.o.trans hw hvδ) _, R, hRδ, hrel, hpair⟩
  -- the value at `γ`; the goal is split first, since its second part is closed only after its introductions
  have info := rel_isStageOrderSeq noLast hH hrel
  refine ⟨?_, ?_, fun hns => ?_⟩
  · jobtain ⟨w, R₀, hwv, hR₀, rfl, hpair₀⟩ := info
    exact (M.ordL_mem_iff w v).2 hwv
  · intro γ' _ z' _ A' hA'δ R' hR'δ hγ' hss hrel' hpair'
    jobtain ⟨w, R₀, hwv, hR₀, rfl, hpair₀⟩ := info
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair hpair₀
    subst e1 e2
    have hwδ : M.o.lt w δ := M.o.trans hwv hvδ
    jobtain ⟨w', R₁, -, hR₁, rfl, hpair₁⟩ := rel_isStageOrderSeq noLast hH hrel'
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair' hpair₁
    subst e1 e2
    have hs := M.isSucc_of_succSet hss
    exact (N.sat_ltStepF noLast hcom hKc hK hE hδ hs hwδ hcδ hKδ hEδ hR₁ hR'δ hRδ hAδ).2 ⟨rfl, hR₀⟩
  · jobtain ⟨w, R₀, hwv, hR₀, rfl, hpair₀⟩ := info
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair hpair₀
    subst e1 e2
    have hwδ : M.o.lt w δ := M.o.trans hwv hvδ
    have hnw : (∃ w', M.o.IsSucc w' w) → J False := by
      rintro ⟨w', hw'⟩
      exact hns (ret ⟨M.ordL w', M.ordL_stage (M.o.trans hw'.1 hwδ),
        (M.ordL_mem_iff w' w).2 hw'.1, fun x => M.ordL_succ hw' x⟩)
    refine ⟨fun x _ => ⟨fun hx => ?_, fun h => ?_⟩, fun p _ => ⟨fun hp => ?_, fun h => ?_⟩⟩
    · have hxw := (M.mem_stageSet w x).1 hx
      jobtain ⟨v', hv'w, hxv', -⟩ := nonsucc_stage2 hnw hxw hxw
      jobtain ⟨z', R', hz'δ, hR'δ, -, hrel', hpair'⟩ := val (M.o.trans hv'w hwv)
      exact ret ⟨M.ordL v', M.ordL_stage (M.o.trans hv'w hwδ), z', hz'δ, _,
        M.defineAt_stage (M.o.trans hv'w hwδ) _, R', hR'δ, (M.ordL_mem_iff v' w).2 hv'w, hrel',
        hpair', (M.mem_stageSet v' x).2 hxv'⟩
    · jobtain ⟨γ', -, z', -, A', -, R', -, hγ', hrel', hpair', hxM'⟩ := h
      jobtain ⟨w', R₁, -, -, rfl, hpair₁⟩ := rel_isStageOrderSeq noLast hH hrel'
      obtain ⟨e, -⟩ := M.pair_inj noLast hpair' hpair₁
      subst e
      exact M.stageSet_mono (M.o.le_of_lt ((M.ordL_mem_iff w' w).1 hγ')) hxM'
    · jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR₀ p).1 hp
      jobtain ⟨v', hv'w, hxv', hyv'⟩ := nonsucc_stage2 hnw hx hy
      jobtain ⟨z', R', hz'δ, hR'δ, hR', hrel', hpair'⟩ := val (M.o.trans hv'w hwv)
      exact ret ⟨M.ordL v', M.ordL_stage (M.o.trans hv'w hwδ), z', hz'δ, _,
        M.defineAt_stage (M.o.trans hv'w hwδ) _, R', hR'δ, (M.ordL_mem_iff v' w).2 hv'w, hrel',
        hpair', (hR' p).2 (ret ⟨x, y, hxv', hyv', hpxy, hlt⟩)⟩
    · jobtain ⟨γ', -, z', -, A', -, R', -, hγ', hrel', hpair', hpR'⟩ := h
      jobtain ⟨w', R₁, -, hR₁, rfl, hpair₁⟩ := rel_isStageOrderSeq noLast hH hrel'
      obtain ⟨-, e⟩ := M.pair_inj noLast hpair' hpair₁
      subst e
      have hw'w := (M.ordL_mem_iff w' w).1 hγ'
      jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR₁ p).1 hpR'
      exact (hR₀ p).2 (ret ⟨x, y, M.stageLt_mono (M.o.le_of_lt hw'w) hx,
        M.stageLt_mono (M.o.le_of_lt hw'w) hy, hpxy, hlt⟩)

end NatStages

end Constructible.Univ
