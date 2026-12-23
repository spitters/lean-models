/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.RecursionSound
import Constructible.WellOrder.Universe.Recursion

/-!
# Soundness of the recursion formula of the order, inside a universe

The general form of `Constructible.WellOrder.RecursionSound`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.

`NatStages.seqSem_sound`: in a limit stage `L_δ` above `ω` holding the code set `K` and the code order `E`, if
`SeqSem` holds of `H, b ∈ L_δ` then every value `(A, R)` of `H` at an ordinal `ordL w ∈ b` is `(L_w, <_L ∩ L_w²)`.
The proof is an induction along the stages: the zero clause at the least stage,
`ltStepF_sound` at successors, the union clause at limits (`stage_cases`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- If `ordL w` lies in `L_δ`, then `w < δ`. -/
theorem lt_of_ordL_stage {w δ : V} (h : M.stageLt δ (M.ordL w)) : M.o.lt w δ := by
  jobtain ⟨v, hv, he⟩ := (M.ordAt δ).2 _ (M.isOrd_ordL w) h
  rw [M.ordL_injective he]
  exact hv

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **Soundness of the recursion of the order**: in a limit stage `L_δ` above `ω` holding `K`, `E`, `H` and `b`,
with `K` the code set and `E` the code order, `SeqSem` of `(H, b)` gives, for every `ordL w ∈ b` and every value
`(A, R)` of `H` at `ordL w`, `A = L_w` and `R` exactly the order on `L_w`. -/
theorem seqSem_sound {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {E : S} (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    {δ : V} (hδ : M.o.IsLimit δ) (hom : M.o.lt N.om δ) (hKδ : M.stageLt δ K) (hEδ : M.stageLt δ E)
    {H b : S} (hHδ : M.stageLt δ H) (hbδ : M.stageLt δ b) (hS : N.SeqSem (M.stageLt δ) K E H b) :
    ∀ w, M.mem (M.ordL w) b → ∀ z A R, M.Rel H (M.ordL w) z → M.IsPair z A R →
      A = M.stageSet w ∧ M.ExactLt w R := by
  have := M.eqS_closed
  obtain ⟨hord, htot, hstep⟩ := hS
  intro w
  refine M.o.wf.induction (C := fun w => M.mem (M.ordL w) b → ∀ z A R, M.Rel H (M.ordL w) z →
    M.IsPair z A R → A = M.stageSet w ∧ M.ExactLt w R) w fun w ih => ?_
  intro hwb z A R hrel hpair
  have hγδ : M.stageLt δ (M.ordL w) := M.trans_stage hbδ hwb
  have hwδ : M.o.lt w δ := lt_of_ordL_stage hγδ
  have hzδ : M.stageLt δ z := (rel_stageLt noLast hHδ hrel).2
  obtain ⟨hAδ, hRδ⟩ := pair_stageLt noLast hzδ hpair
  obtain ⟨-, hsucc, hlim⟩ := hstep (M.ordL w) hγδ z hzδ A hAδ R hRδ hrel hpair
  have hsub : ∀ v, M.o.lt v w → M.mem (M.ordL v) b :=
    fun v hv => hord.1 (M.ordL w) (M.ordL v) ((M.ordL_mem_iff v w).2 hv) hwb
  -- the earlier values, by the induction hypothesis
  have key : ∀ γ' z' A' R', M.mem γ' (M.ordL w) → M.Rel H γ' z' → M.IsPair z' A' R' →
      J (∃ v, M.o.lt v w ∧ γ' = M.ordL v ∧ A' = M.stageSet v ∧ M.ExactLt v R') := by
    intro γ' z' A' R' hγ' hrel' hpair'
    jobtain ⟨v, hv, rfl⟩ := M.exists_of_mem_ordL hγ'
    obtain ⟨h1, h2⟩ := ih v hv (hsub v hv) z' A' R' hrel' hpair'
    exact ret ⟨v, hv, rfl, h1, h2⟩
  have cover : ∀ v, M.o.lt v w → J (∃ z', M.stageLt δ z' ∧ ∃ A', M.stageLt δ A' ∧
      ∃ R', M.stageLt δ R' ∧ M.Rel H (M.ordL v) z' ∧ M.IsPair z' A' R') :=
    fun v hv => htot (M.ordL v) (M.ordL_stage (M.o.trans hv hwδ)) (hsub v hv)
  jcases M.stage_cases w with hmin | ⟨w', hw'⟩ | ⟨hl, -⟩
  · -- the least stage
    have hnone : ∀ x, M.mem x (M.ordL w) → J False := M.ordL_zero w hmin
    obtain ⟨hM', hR'⟩ := hlim fun h => bind h fun ⟨γ', _, h, _⟩ => hnone γ' h
    have hempty : ∀ x, M.stageLt w x → J False := fun x h => bind h fun ⟨n, _, hn⟩ => hmin _ hn
    refine ⟨M.ext _ _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · jobtain ⟨γ', -, -, -, -, -, -, -, hγ', -⟩ := (hM' x (M.trans_stage hAδ hx)).1 hx
      exact absurd' (hnone γ' hγ')
    · exact absurd' (hempty x ((M.mem_stageSet w x).1 hx))
    · jobtain ⟨γ', -, -, -, -, -, -, -, hγ', -⟩ := (hR' p (M.trans_stage hRδ hp)).1 hp
      exact absurd' (hnone γ' hγ')
    · jobtain ⟨x, -, hx, -⟩ := hp
      exact absurd' (hempty x hx)
  · -- a successor stage
    have hss : M.IsSuccSet (M.ordL w') (M.ordL w) := fun x => M.ordL_succ hw' x
    jobtain ⟨z', hz', A', hA'δ, R', hR'δ, hrel', hpair'⟩ := cover w' hw'.1
    obtain ⟨e, hR'⟩ := ih w' hw'.1 (hsub w' hw'.1) z' A' R' hrel' hpair'
    subst e
    have hF := hsucc (M.ordL w') (M.ordL_stage (M.o.trans hw'.1 hwδ)) z' hz' (M.stageSet w') hA'δ
      R' hR'δ ((M.ordL_mem_iff w' w).2 hw'.1) hss hrel' hpair'
    exact N.ltStepF_sound noLast hK hE hδ hom hw' hwδ hKδ hEδ hR' hR'δ hRδ hAδ hF
  · -- a limit stage
    have hns : J (∃ γ', M.stageLt δ γ' ∧ M.mem γ' (M.ordL w) ∧ M.IsSuccSet γ' (M.ordL w)) → J False := by
      intro h
      jobtain ⟨γ', -, hγ', hss⟩ := h
      jobtain ⟨v, hv, rfl⟩ := M.exists_of_mem_ordL hγ'
      have hs := M.isSucc_of_succSet hss
      jobtain ⟨v', hvv', hv'w⟩ := hl v hv
      jcases hs.2 v' hv'w with h1 | h1
      · exact M.o.irrefl _ (M.o.trans hvv' h1)
      · subst h1
        exact M.o.irrefl _ hvv'
    obtain ⟨hM', hR'⟩ := hlim hns
    have up : ∀ {v : V} {x : S}, M.o.lt v w → M.stageLt v x → M.stageLt w x :=
      fun hv hx => M.stageLt_mono (M.o.le_of_lt hv) hx
    refine ⟨M.ext _ _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · jobtain ⟨γ', -, z', -, A', -, R', -, hγ', hrel', hpair', hxM'⟩ :=
        (hM' x (M.trans_stage hAδ hx)).1 hx
      jobtain ⟨v, hv, -, rfl, -⟩ := key γ' z' A' R' hγ' hrel' hpair'
      exact M.stageSet_mono (M.o.le_of_lt hv) hxM'
    · jobtain ⟨v, hv, hxv⟩ := (M.stageSet_limit hl x).1 hx
      jobtain ⟨z', hz', A', hA'δ, R', hR'δ, hrel', hpair'⟩ := cover v hv
      jobtain ⟨v', -, he, rfl, -⟩ := key (M.ordL v) z' A' R' ((M.ordL_mem_iff v w).2 hv) hrel' hpair'
      have e := M.ordL_injective he
      subst e
      exact (hM' x (M.trans_stage (M.defineAt_stage hwδ _) hx)).2
        (ret ⟨M.ordL v, M.ordL_stage (M.o.trans hv hwδ), z', hz', _, hA'δ, R', hR'δ,
          (M.ordL_mem_iff v w).2 hv, hrel', hpair', hxv⟩)
    · jobtain ⟨γ', -, z', -, A', -, R', -, hγ', hrel', hpair', hpR'⟩ :=
        (hR' p (M.trans_stage hRδ hp)).1 hp
      jobtain ⟨v, hv, -, -, hR'v⟩ := key γ' z' A' R' hγ' hrel' hpair'
      jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR'v p).1 hpR'
      exact ret ⟨x, y, up hv hx, up hv hy, hpxy, hlt⟩
    · jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := hp
      jobtain ⟨v, hv, hxv, hyv⟩ := M.lim_stage2 hl hx hy
      jobtain ⟨z', hz', A', hA'δ, R', hR'δ, hrel', hpair'⟩ := cover v hv
      jobtain ⟨v', -, he, -, hR'v⟩ := key (M.ordL v) z' A' R' ((M.ordL_mem_iff v w).2 hv) hrel' hpair'
      have e := M.ordL_injective he
      subst e
      have hpR' : M.mem p R' := (hR'v p).2 (ret ⟨x, y, hxv, hyv, hpxy, hlt⟩)
      exact (hR' p (M.trans_stage hR'δ hpR')).2
        (ret ⟨M.ordL v, M.ordL_stage (M.o.trans hv hwδ), z', hz', A', hA'δ, R', hR'δ,
          (M.ordL_mem_iff v w).2 hv, hrel', hpair', hpR'⟩)

end NatStages

end Constructible.Univ
