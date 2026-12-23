/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.SuccessorStep
import Constructible.WellOrder.Universe.SuccessorFormula
import Constructible.WellOrder.Universe.CodeOrderSet

/-!
# The successor step of the order, assembled, inside a universe

The general form of `Constructible.WellOrder.SuccessorStep`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.

A set that is exactly the order `M.lt` on `L_w` yields a set that is exactly the order on `L_{w+1}`
(`NatStages.exists_exactLt_succ`). The proof uses the triple set (`NatStages.exists_defTripleSet`), the graph of
addition (`NatStages.exists_addSet`), the code order (`NatStages.exists_codeOrderSet`) and the satisfaction,
valuation, code and definable-subset sets of `L_w`, built in limit stages above `w + 1` and `ω` (hypothesis `hlim`:
limits are unbounded). With the first stage (`exactLt_least`), every stage below the first nonzero limit has such a
set (`NatStages.exists_exactLt_fin`). Such a set for a stage restricts to the earlier stages (`exists_exactLt_le`).
At a limit `μ`, a set of pairs `(L_v ∩ Ord, R_v)`, `v < μ`, yields one (`exists_exactLt_seq`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form restrF unionSeqF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- A limit stage above finitely many given stages, when limits are unbounded. -/
theorem exists_limit_above (hlim : ∀ v : V, J (∃ μ, M.o.lt v μ ∧ M.o.IsLimit μ)) (a : V) (l : List V) :
    J (∃ μ, M.o.IsLimit μ ∧ M.o.lt a μ ∧ ∀ v ∈ l, M.o.lt v μ) := by
  have hm : J (∃ m, M.o.le a m ∧ ∀ v ∈ l, M.o.le v m) := by
    induction l with
    | nil => exact ret ⟨a, M.o.le_refl a, by simp⟩
    | cons b l ih =>
      jobtain ⟨m, ham, hl⟩ := ih
      jobtain ⟨c, hmc, hbc, -⟩ := M.o.exists_max m b
      refine ret ⟨c, Modal.Name.le_trans' M.o ham hmc, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hbc
      · exact Modal.Name.le_trans' M.o (hl v hv) hmc
  jobtain ⟨m, ham, hl⟩ := hm
  jobtain ⟨μ, hmμ, hμ⟩ := hlim m
  exact ret ⟨μ, hμ, M.o.lt_of_le_of_lt ham hmμ, fun v hv => M.o.lt_of_le_of_lt (hl v hv) hmμ⟩

/-- **A set exactly the order on `L_w` is unique.** -/
theorem exactLt_unique {w : V} {R R' : S} (h : M.ExactLt w R) (h' : M.ExactLt w R') : R = R' :=
  M.ext R R' fun p => (h p).trans (h' p).symm

/-- **The first stage**: at a least `w`, `L_w` is empty and `stageSet w` is exactly the order on it. -/
theorem exactLt_least {w : V} (hw : ∀ v, M.o.lt v w → J False) : M.ExactLt w (M.stageSet w) := by
  have hnone : ∀ z : S, M.stageLt w z → J False := by
    intro z hz
    jobtain ⟨n, _, hn⟩ := hz
    exact hw _ hn
  intro p
  constructor
  · intro hp
    exact absurd' (hnone p ((M.mem_stageSet w p).1 hp))
  · intro h
    jobtain ⟨x, -, hx, -⟩ := h
    exact absurd' (hnone x hx)

/-- **Coherence**: exact order sets grow with the stage. -/
theorem exactLt_mono {w w' : V} (hww' : M.o.le w w') {R R' : S} (h : M.ExactLt w R)
    (h' : M.ExactLt w' R') (p : S) (hp : M.mem p R) : M.mem p R' := by
  jobtain ⟨x, y, hx, hy, hpair, hlt⟩ := (h p).1 hp
  exact (h' p).2 (ret ⟨x, y, M.stageLt_mono hww' hx, M.stageLt_mono hww' hy, hpair, hlt⟩)

section

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **Restriction**: a set exactly the order on `L_{w'}` yields one exactly the order on `L_w` for
`w ≤ w'` (separation of the pairs of `L_w`). -/
theorem exists_exactLt_le {w w' : V} (hww' : M.o.le w w') {R' : S} (h : M.ExactLt w' R') :
    J (∃ R : S, M.ExactLt w R) := by
  jobtain ⟨u, hu⟩ := M.exists_stage noLast R'
  jobtain ⟨c, hwc, huc, -⟩ := M.o.exists_max w u
  jobtain ⟨δ, hcδ⟩ := noLast c
  have hwδ : M.o.lt w δ := M.o.lt_of_le_of_lt hwc hcδ
  have hR'δ : M.stageLt δ R' := M.stageLt_mono (M.o.le_of_lt (M.o.lt_of_le_of_lt huc hcδ)) hu
  have hMδ : M.stageLt δ (M.stageSet w) := M.defineAt_stage hwδ _
  have hps : ∀ z ∈ [R', M.stageSet w], M.stageLt δ z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hR'δ
    · exact hMδ
  jobtain ⟨R, ⟨_, hR⟩, -⟩ := M.exists_defines δ restrF [R', M.stageSet w] hps
  have em1 : ∀ p, SatR (M.stageLt δ) M.mem Eq (.mem 0 1) [p, R', M.stageSet w] ↔ M.mem p R' :=
    fun p => SatR_mem_at rfl rfl
  have inner : ∀ p x y, M.stageLt δ p → M.stageLt δ x → M.stageLt δ y →
      (SatR (M.stageLt δ) M.mem Eq (.and (.mem 1 4) (.and (.mem 0 4) (Form.fPair 2 1 0)))
        [y, x, p, R', M.stageSet w] ↔ (M.stageLt w x ∧ M.stageLt w y ∧ M.IsPair p x y)) := by
    intro p x y hp hx hy
    have h5 := cons_stageLt y _ hy (cons_stageLt x _ hx (cons_stageLt p _ hp hps))
    exact and_congr ((SatR_mem_at rfl rfl).trans (M.mem_stageSet w x))
      (and_congr ((SatR_mem_at rfl rfl).trans (M.mem_stageSet w y))
        (sat_fPair_stage noLast _ 2 1 0 p x y h5 rfl rfl rfl))
  refine ret ⟨R, fun p => ?_⟩
  rw [hR p]
  unfold restrF
  constructor
  · rintro ⟨hpδ, hpR', hex⟩
    have hpR' := (em1 p).1 hpR'
    jobtain ⟨x, hxδ, hex⟩ := hex
    jobtain ⟨y, hyδ, hsat⟩ := hex
    obtain ⟨hxw, hyw, hpair⟩ := (inner p x y hpδ hxδ hyδ).1 hsat
    jobtain ⟨x0, y0, -, -, hpair0, hlt⟩ := (h p).1 hpR'
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair hpair0
    subst e1 e2
    exact ret ⟨x, y, hxw, hyw, hpair, hlt⟩
  · intro hh
    jobtain ⟨x, y, hxw, hyw, hpair, hlt⟩ := hh
    have hpR' : M.mem p R' :=
      (h p).2 (ret ⟨x, y, M.stageLt_mono hww' hxw, M.stageLt_mono hww' hyw, hpair, hlt⟩)
    have hxδ : M.stageLt δ x := M.trans_stage hMδ ((M.mem_stageSet w x).2 hxw)
    have hyδ : M.stageLt δ y := M.trans_stage hMδ ((M.mem_stageSet w y).2 hyw)
    have hpδ := M.trans_stage hR'δ hpR'
    exact ⟨hpδ, (em1 p).2 hpR', ret ⟨x, hxδ, ret ⟨y, hyδ, (inner p x y hpδ hxδ hyδ).2 ⟨hxw, hyw, hpair⟩⟩⟩⟩

/-- **The limit step from a sequence**: for a limit `μ` and a set `F` of pairs `(L_v ∩ Ord, R_v)`
with `v < μ` and `R_v` exactly the order on `L_v`, defined at every `v < μ`, some set is exactly
the order on `L_μ` (the union of the values). -/
theorem exists_exactLt_seq {μ : V} (hμ : M.o.IsLimit μ) {F : S}
    (hF : ∀ q, M.mem q F → J (∃ v R, M.o.lt v μ ∧ M.IsPair q (M.ordL v) R ∧ M.ExactLt v R))
    (hcov : ∀ v, M.o.lt v μ → J (∃ R, M.Rel F (M.ordL v) R)) : J (∃ U : S, M.ExactLt μ U) := by
  jobtain ⟨δ, hδ⟩ := M.exists_stage noLast F
  have up : ∀ {v : V} {z : S}, M.o.lt v μ → M.stageLt v z → M.stageLt μ z :=
    fun hvμ h => M.stageLt_mono (M.o.le_of_lt hvμ) h
  jobtain ⟨U, ⟨_, hU⟩, -⟩ := M.exists_defines δ unionSeqF [F] (by simpa using hδ)
  -- the meaning of the formula
  have key : ∀ p, M.stageLt δ p → (SatR (M.stageLt δ) M.mem Eq unionSeqF [p, F] ↔
      J (∃ q a R, M.mem q F ∧ M.IsPair q a R ∧ M.mem p R)) := by
    intro p hp
    have hpF : ∀ z ∈ [p, F], M.stageLt δ z := cons_stageLt p _ hp (by simpa using hδ)
    have emq : ∀ q, SatR (M.stageLt δ) M.mem Eq (.mem 0 2) [q, p, F] ↔ M.mem q F := fun q => SatR_mem_at rfl rfl
    have inner : ∀ q a R, M.stageLt δ q → M.stageLt δ a → M.stageLt δ R →
        (SatR (M.stageLt δ) M.mem Eq (.and (Form.fPair 2 1 0) (.mem 3 0)) [R, a, q, p, F] ↔
          (M.IsPair q a R ∧ M.mem p R)) := by
      intro q a R hq ha hR
      have h5 := cons_stageLt R _ hR (cons_stageLt a _ ha (cons_stageLt q _ hq hpF))
      exact and_congr (sat_fPair_stage noLast _ 2 1 0 q a R h5 rfl rfl rfl) (SatR_mem_at rfl rfl)
    unfold unionSeqF
    constructor
    · intro h
      jobtain ⟨q, hq, hqF, h⟩ := h
      jobtain ⟨a, ha, h⟩ := h
      jobtain ⟨R, hR, h⟩ := h
      exact ret ⟨q, a, R, (emq q).1 hqF, (inner q a R hq ha hR).1 h⟩
    · intro h
      jobtain ⟨q, a, R, hqF, hpair, hpR⟩ := h
      have hq := M.trans_stage hδ hqF
      obtain ⟨ha, hR⟩ := pair_stageLt noLast hq hpair
      exact ret ⟨q, hq, (emq q).2 hqF, ret ⟨a, ha, ret ⟨R, hR, (inner q a R hq ha hR).2 ⟨hpair, hpR⟩⟩⟩⟩
  refine ret ⟨U, fun p => ?_⟩
  rw [hU p]
  constructor
  · rintro ⟨hp, hsat⟩
    jobtain ⟨q, a, R, hqF, hpair, hpR⟩ := (key p hp).1 hsat
    jobtain ⟨v, R', hvμ, hpair', hR'⟩ := hF q hqF
    obtain ⟨-, e⟩ := M.pair_inj noLast hpair hpair'
    subst e
    jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR' p).1 hpR
    exact ret ⟨x, y, up hvμ hx, up hvμ hy, hpxy, hlt⟩
  · intro hh
    jobtain ⟨x, y, hx, hy, hpxy, hlt⟩ := hh
    jobtain ⟨v, hvμ, hxv, hyv⟩ := M.lim_stage2 hμ hx hy
    jobtain ⟨R, hrel⟩ := hcov v hvμ
    jobtain ⟨q, hqF, hpair⟩ := hrel
    jobtain ⟨v', R', -, hpair', hR'⟩ := hF q hqF
    obtain ⟨hvv', e⟩ := M.pair_inj noLast hpair hpair'
    subst e
    have e := M.ordL_injective hvv'
    subst e
    have hpR : M.mem p R := (hR' p).2 (ret ⟨x, y, hxv, hyv, hpxy, hlt⟩)
    have hq := M.trans_stage hδ hqF
    have hRδ := (pair_stageLt noLast hq hpair).2
    have hp := M.trans_stage hRδ hpR
    exact ⟨hp, (key p hp).2 (ret ⟨q, _, R, hqF, hpair, hpR⟩)⟩

/-- **Reduction to the limit stages**: if limits are unbounded and every limit stage has a set
exactly the order on it, every stage has one. -/
theorem exists_exactLt_of_limits (hlim : ∀ v : V, J (∃ μ, M.o.lt v μ ∧ M.o.IsLimit μ))
    (hL : ∀ μ : V, M.o.IsLimit μ → J (∃ R : S, M.ExactLt μ R)) (w : V) : J (∃ R : S, M.ExactLt w R) := by
  jobtain ⟨μ, hwμ, hμ⟩ := hlim w
  jobtain ⟨R, hR⟩ := hL μ hμ
  exact exists_exactLt_le noLast (M.o.le_of_lt hwμ) hR

end

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include N noLast

/-- **The successor step of the order**: if limits are unbounded, a set that is exactly the order on
`L_w` yields a set that is exactly the order on `L_{w+1}`. -/
theorem exists_exactLt_succ (hlim : ∀ v : V, J (∃ μ, M.o.lt v μ ∧ M.o.IsLimit μ))
    {w w' : V} (hs : M.o.IsSucc w w') {R : S} (hR : M.ExactLt w R) : J (∃ R' : S, M.ExactLt w' R') := by
  have hww' : M.o.lt w w' := hs.1
  jobtain ⟨μ0, hμ0, hw'0, h0⟩ := exists_limit_above hlim w' [N.om]
  have hom0 : M.o.lt N.om μ0 := h0 _ (by simp)
  jobtain ⟨A, hA, hAst⟩ := N.exists_addSet noLast hμ0 hom0
  jobtain ⟨μ1, hμ1, h01, -⟩ := exists_limit_above hlim μ0 []
  have hom1 : M.o.lt N.om μ1 := M.o.trans hom0 h01
  jobtain ⟨E, hE, hEst⟩ := N.exists_codeOrderSet noLast hμ1 hom1 hA (hAst μ1 h01)
  have hwμ1 : M.o.lt w μ1 := M.o.trans hww' (M.o.trans hw'0 h01)
  have hM : M.stageLt μ1 (M.stageSet w) := M.defineAt_stage hwμ1 _
  jobtain ⟨μ2, hμ2, h12, -⟩ := exists_limit_above hlim μ1 []
  jobtain ⟨μ3, h23⟩ := noLast μ2
  jobtain ⟨T, hT, -⟩ := N.exists_satSet_rel noLast hμ1 hμ2 h12 hom1 hM
  jobtain ⟨X, hX, -⟩ := N.exists_valSet noLast hμ1 hom1 hM
  jobtain ⟨K, hK, -⟩ := N.exists_codeSet noLast hμ1 hom1
  jobtain ⟨-, -, -, D, hD, -⟩ := N.exists_defSet noLast hμ1 hμ2 h12 h23 hom1 hM
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet w)) → J (∃ s, N.IsValCode s v) :=
    N.valCode_of_stage hμ1 hom1 hM
  jobtain ⟨DT, hDT⟩ := N.exists_defTripleSet noLast hT hX hcode hK hD
  jobtain ⟨vD, hvD⟩ := M.exists_stage noLast DT
  jobtain ⟨vR, hvR⟩ := M.exists_stage noLast R
  jobtain ⟨δ, hδ, h1δ, hl⟩ := exists_limit_above hlim μ1 [w', N.om, vD, vR]
  exact N.exists_succLtSet noLast hs hδ (hl _ (by simp)) (hl _ (by simp)) hDT hcode hE
    (fun x y hx hy => exactLt_rel noLast hR hx hy)
    (M.stageLt_mono (M.o.le_of_lt (hl _ (by simp))) hvD) (hEst δ h1δ)
    (M.stageLt_mono (M.o.le_of_lt (hl _ (by simp))) hvR)

/-- **The order on the finite stages is a set**: if limits are unbounded, below the first nonzero
limit every stage `L_w` has a set that is exactly the order on it (induction along the stages:
`exactLt_least`, `exists_exactLt_succ`). -/
theorem exists_exactLt_fin (hlim : ∀ v : V, J (∃ μ, M.o.lt v μ ∧ M.o.IsLimit μ)) :
    ∀ w : V, (∀ v, M.o.le v w → (M.o.IsLimit v ∧ ∃ v', M.o.lt v' v) → J False) →
      J (∃ R : S, M.ExactLt w R) := by
  intro w
  refine M.o.wf.induction (C := fun w => (∀ v, M.o.le v w → (M.o.IsLimit v ∧ ∃ v', M.o.lt v' v) → J False) →
    J (∃ R : S, M.ExactLt w R)) w ?_
  intro w ih hnl
  jcases M.stage_cases w with hmin | ⟨w', hw'⟩ | ⟨hl, v₀, hv₀⟩
  · exact ret ⟨_, exactLt_least hmin⟩
  · jobtain ⟨R, hR⟩ := ih w' hw'.1 fun v hv => hnl v (M.o.le_of_lt (M.o.lt_of_le_of_lt hv hw'.1))
    exact N.exists_exactLt_succ noLast hlim hw' hR
  · exact absurd' (hnl w (M.o.le_refl w) ⟨hl, v₀, hv₀⟩)

end NatStages

end Constructible.Univ
