/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionSound

/-!
# Completeness of the recursion formula of `<_L`

`L.IsStageOrderSeq v H`: `H` is the function `γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals `γ < v`.
`L.seqSem_complete`: let `c` lie above `ω`, with the codes of formulas in `L_c`. In a limit stage
`L_δ` above `v` and `c`, holding `H`, the code set `K` and the code order `E`, such an `H` satisfies
`L.SeqSem` with `b = ordL v`.

Counterpart: Devlin, *Constructibility*, II.3; Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `H` is the function `γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals below `v`. -/
def IsStageOrderSeq (v : W) (H : L o) : Prop :=
  (∀ q, mem o q H → ∃ w z R, o.lt w v ∧ ExactLt w R ∧ IsPair o z (stageSet o w) R ∧
    IsPair o q (ordL o w) z) ∧
  ∀ w, o.lt w v → ∃ z, Rel o H (ordL o w) z

include em noLast in
theorem rel_isStageOrderSeq {v : W} {H : L o} (hH : IsStageOrderSeq v H) {γ z : L o} (h : Rel o H γ z) :
    ∃ w R, o.lt w v ∧ ExactLt w R ∧ γ = ordL o w ∧ IsPair o z (stageSet o w) R := by
  obtain ⟨q, hq, hpair⟩ := h
  obtain ⟨w, z', R, hw, hR, hz', hq'⟩ := hH.1 q hq
  obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hq'
  exact ⟨w, R, hw, hR, rfl, hz'⟩

include em in
/-- Below a stage that is no successor, two elements of it lie in an earlier stage. -/
theorem nonsucc_stage2 {w : W} (hns : ¬ ∃ w', o.IsSucc w' w) {x y : L o} (hx : stageLt o w x)
    (hy : stageLt o w y) : ∃ v, o.lt v w ∧ stageLt o v x ∧ stageLt o v y := by
  rcases stage_cases em w with hmin | hsucc | ⟨hl, -⟩
  · obtain ⟨n, _, hn⟩ := hx
    exact absurd hn (hmin _)
  · exact absurd hsucc hns
  · exact lim_stage2 o hl hx hy

include em noLast in
/-- **Completeness of the recursion of `<_L`**: in a limit stage `L_δ` above `v` and above the
stage `c` of the codes of formulas (`c` above `ω`), holding `H`, the code set `K` and the code
order `E`, the function `γ ↦ (L_γ, <_L ∩ L_γ²)` on the ordinals below `v` satisfies
`L.SeqSem` with `b = ordL v`. -/
theorem seqSem_complete {c : W} (hcom : o.lt S.om c)
    (hKc : ∀ ψ d, IsCode S d ψ → stageLt o c d) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {δ : W} (hδ : o.IsLimit δ) (hcδ : o.lt c δ) (hKδ : stageLt o δ K) (hEδ : stageLt o δ E)
    {v : W} (hvδ : o.lt v δ) {H : L o} (hH : IsStageOrderSeq v H) (hHδ : stageLt o δ H) :
    SeqSem S (stageLt o δ) K E H (ordL o v) := by
  have val : ∀ {w : W}, o.lt w v → ∃ z R, stageLt o δ z ∧ stageLt o δ R ∧ ExactLt w R ∧
      Rel o H (ordL o w) z ∧ IsPair o z (stageSet o w) R := by
    intro w hw
    obtain ⟨z, hrel⟩ := hH.2 w hw
    obtain ⟨w', R, -, hR, he, hpair⟩ := rel_isStageOrderSeq em noLast hH hrel
    obtain rfl := ordL_injective o em he
    have hzδ := (rel_stage em noLast hHδ hrel).2
    exact ⟨z, R, hzδ, (pair_stage em noLast hzδ hpair).2, hR, hrel, hpair⟩
  refine ⟨isOrd_ordL o em v, fun γ _ hγ => ?_, fun γ _ z hzδ M hMδ R hRδ hrel hpair => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := exists_of_mem_ordL em hγ
    obtain ⟨z, R, hzδ, hRδ, -, hrel, hpair⟩ := val hw
    exact ⟨z, hzδ, _, stageSet_stage o (o.trans hw hvδ), R, hRδ, hrel, hpair⟩
  obtain ⟨w, R₀, hwv, hR₀, rfl, hpair₀⟩ := rel_isStageOrderSeq em noLast hH hrel
  obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair₀
  have hwδ : o.lt w δ := o.trans hwv hvδ
  refine ⟨(ordL_mem_iff o em w v).2 hwv, ?_, fun hns => ?_⟩
  · intro γ' _ z' _ M' hM'δ R' hR'δ hγ' hss hrel' hpair'
    obtain ⟨w', R₁, -, hR₁, rfl, hpair₁⟩ := rel_isStageOrderSeq em noLast hH hrel'
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair' hpair₁
    have hs := isSucc_of_succSet em hss
    exact (sat_ltStepF em noLast S hcom hKc hK hE hδ hs hwδ hcδ hKδ hEδ hR₁ hR'δ hRδ hMδ).2
      ⟨rfl, hR₀⟩
  · have hnw : ¬ ∃ w', o.IsSucc w' w := by
      rintro ⟨w', hw'⟩
      exact hns ⟨ordL o w', ordL_stage o (o.trans hw'.1 hwδ),
        (ordL_mem_iff o em w' w).2 hw'.1, fun x => ordL_succ o em hw' x⟩
    refine ⟨fun x _ => ⟨fun hx => ?_, ?_⟩, fun p _ => ⟨fun hp => ?_, ?_⟩⟩
    · have hxw := (mem_stageSet o w x).1 hx
      obtain ⟨v', hv'w, hxv', -⟩ := nonsucc_stage2 em hnw hxw hxw
      obtain ⟨z', R', hz'δ, hR'δ, -, hrel', hpair'⟩ := val (o.trans hv'w hwv)
      exact ⟨ordL o v', ordL_stage o (o.trans hv'w hwδ), z', hz'δ, _,
        stageSet_stage o (o.trans hv'w hwδ), R', hR'δ, (ordL_mem_iff o em v' w).2 hv'w, hrel',
        hpair', (mem_stageSet o v' x).2 hxv'⟩
    · rintro ⟨γ', -, z', -, M', -, R', -, hγ', hrel', hpair', hxM'⟩
      obtain ⟨w', R₁, -, -, rfl, hpair₁⟩ := rel_isStageOrderSeq em noLast hH hrel'
      obtain ⟨rfl, -⟩ := pair_inj o em noLast hpair' hpair₁
      exact stageSet_mono (o.le_of_lt ((ordL_mem_iff o em w' w).1 hγ')) hxM'
    · obtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR₀ p).1 hp
      obtain ⟨v', hv'w, hxv', hyv'⟩ := nonsucc_stage2 em hnw hx hy
      obtain ⟨z', R', hz'δ, hR'δ, hR', hrel', hpair'⟩ := val (o.trans hv'w hwv)
      exact ⟨ordL o v', ordL_stage o (o.trans hv'w hwδ), z', hz'δ, _,
        stageSet_stage o (o.trans hv'w hwδ), R', hR'δ, (ordL_mem_iff o em v' w).2 hv'w, hrel',
        hpair', (hR' p).2 ⟨x, y, hxv', hyv', hpxy, hlt⟩⟩
    · rintro ⟨γ', -, z', -, M', -, R', -, hγ', hrel', hpair', hpR'⟩
      obtain ⟨w', R₁, -, hR₁, rfl, hpair₁⟩ := rel_isStageOrderSeq em noLast hH hrel'
      obtain ⟨-, rfl⟩ := pair_inj o em noLast hpair' hpair₁
      have hw'w := (ordL_mem_iff o em w' w).1 hγ'
      obtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR₁ p).1 hpR'
      exact (hR₀ p).2 ⟨x, y, stageLt_mono o (o.le_of_lt hw'w) hx,
        stageLt_mono o (o.le_of_lt hw'w) hy, hpxy, hlt⟩

end L

end Constructible.Hierarchy
