/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.StepData
import Constructible.WellOrder.Universe.ExactSatisfaction

/-!
# The data of the successor step of the order inside every limit stage of a universe

The general form of `Constructible.WellOrder.StepData`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. In the last two items `c` lies above `ω` and the codes of formulas lie
in `L_c`.

* `lim_succ`: a limit stage contains the successor of each of its stages;
* `sep_lim`: `Δ₀` separation inside a limit stage;
* `NatStages.satExact_rel`: the exact satisfaction set is a satisfaction relation;
* `NatStages.exists_satExact_lim`, `NatStages.exists_isDefTripleSet_lim`: the valuation set, the exact satisfaction set
  and the exact triple set of `L_u` in every limit stage above `u` and `c` that holds the code set;
* `NatStages.exists_exactLt_succ_lim`: the successor step of the order inside every limit stage above `u` and `c`
  that holds the code set and the code order.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form sepF renSkip1 defTripleF delta0_defTripleF pairKVF succSetF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- **A limit stage contains the successor of each of its stages.** -/
theorem lim_succ {δ v : V} (hδ : M.o.IsLimit δ) (hv : M.o.lt v δ) :
    J (∃ v₁, M.o.IsSucc v v₁ ∧ M.o.lt v₁ δ) := by
  jobtain ⟨v', hvv', hv'δ⟩ := hδ v hv
  jobtain ⟨v₁, hs, hle⟩ := M.exists_isSucc hvv'
  exact ret ⟨v₁, hs, M.o.lt_of_le_of_lt hle hv'δ⟩

/-- **`Δ₀` separation inside a limit stage**: for `x` and parameters `a` in a limit stage `L_δ`, the members of
`x` satisfying a `Δ₀` formula form a set of `L_δ`. -/
theorem sep_lim {δ : V} (hδ : M.o.IsLimit δ) (φ : Form) (hφ : Form.Delta0 φ) (x : S) (a : List S)
    (hx : M.stageLt δ x) (ha : ∀ p ∈ a, M.stageLt δ p) :
    J (∃ y, (∀ z, M.mem z y ↔ M.mem z x ∧ M.SatU φ (z :: a)) ∧ M.stageLt δ y) := by
  have hxa : ∀ p ∈ x :: a, M.stageLt δ p := cons_stageLt x a hx ha
  jobtain ⟨v, hvδ, hps⟩ := M.lim_stage_list hδ (x :: a) hxa (map (fun ⟨n, _, hn⟩ => ⟨_, hn⟩) hx)
  have hxv : M.stageLt v x := hps x List.mem_cons_self
  have hav : ∀ p ∈ a, M.stageLt v p := fun p hp => hps p (List.mem_cons_of_mem _ hp)
  jobtain ⟨y, hy, hyst⟩ := M.exists_defines v (sepF φ) (x :: a) hps
  jobtain ⟨v₁, hv₁, hv₁δ⟩ := lim_succ hδ hvδ
  refine ret ⟨y, fun z => ?_, hyst δ (M.o.trans hv₁.1 hv₁δ)⟩
  have e : M.Sat v (sepF φ) (z :: x :: a) ↔ M.mem z x ∧ M.Sat v φ (z :: a) :=
    and_congr (SatR_mem_at rfl rfl) (SatR_rename (f := renSkip1) φ (z :: a) (z :: x :: a) (fun i => by
      match i with
      | 0 => rfl
      | j + 1 => rfl))
  rw [hy.2 z, e]
  constructor
  · rintro ⟨hz, hzx, hsat⟩
    exact ⟨hzx, (M.reflects_delta0 hφ v _ (cons_stageLt z a hz hav)).1 hsat⟩
  · rintro ⟨hzx, hsat⟩
    have hz := M.trans_stage hxv hzx
    exact ⟨hz, hzx, (M.reflects_delta0 hφ v _ (cons_stageLt z a hz hav)).2 hsat⟩

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **The exact satisfaction set is a satisfaction relation**: `Rel T ⌜ψ⌝ s` iff `(A, ∈) ⊨ ψ[v]` for `s` the
code of `v` over `A`. -/
theorem satExact_rel {A T : S} (hT : N.SatExact A T) :
    ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v) := by
  intro ψ d s v hψ hsv hvA
  constructor
  · intro h
    jobtain ⟨p, hp, hpair⟩ := h
    jobtain ⟨ψ', d', s', v', hψ', hsv', -, hpair', hsat⟩ := (hT p).1 hp
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair hpair'
    subst e1 e2
    jobtain e := N.code_inj noLast ψ ψ' d hψ hψ'
    subst e
    jobtain e := N.valCode_inj noLast hsv hsv'
    subst e
    exact hsat
  · intro hsat
    jobtain ⟨p, hp⟩ := M.exists_pair noLast d s
    exact ret ⟨p, (hT p).2 (ret ⟨ψ, d, s, v, hψ, hsv, hvA, hp, hsat⟩), hp⟩

/-- **The valuation set and the exact satisfaction set of `L_u` lie in every limit stage above `u`** that is above `c`
and holds the code set, when `c` is above `ω` and the codes of formulas lie in `L_c`. -/
theorem exists_satExact_lim {c : V} (hcom : M.o.lt N.om c)
    (hKc : ∀ ψ d, N.IsCode d ψ → M.stageLt c d) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {δ u : V} (hδ : M.o.IsLimit δ) (huδ : M.o.lt u δ) (hcδ : M.o.lt c δ) (hKδ : M.stageLt δ K) :
    J (∃ T X, N.SatExact (M.stageSet u) T ∧
      (∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x (M.stageSet u)) ∧ N.IsValCode s v)) ∧
      M.stageLt δ T ∧ M.stageLt δ X) := by
  jobtain ⟨m, hum, hcm, hm⟩ := M.o.exists_max u c
  have hmδ : M.o.lt m δ := by rcases hm with rfl | rfl <;> assumption
  jobtain ⟨v₀, h₀, h₀δ⟩ := lim_succ hδ hmδ
  jobtain ⟨v₁, h₁, h₁δ⟩ := lim_succ hδ h₀δ
  jobtain ⟨v₂, h₂, h₂δ⟩ := lim_succ hδ h₁δ
  jobtain ⟨v₃, h₃, h₃δ⟩ := lim_succ hδ h₂δ
  jobtain ⟨v₄, h₄, h₄δ⟩ := lim_succ hδ h₃δ
  jobtain ⟨v₅, h₅, h₅δ⟩ := lim_succ hδ h₄δ
  jobtain ⟨v₆, h₆, h₆δ⟩ := lim_succ hδ h₅δ
  jobtain ⟨v₇, h₇, h₇δ⟩ := lim_succ hδ h₆δ
  have hcv₀ : M.o.le c v₀ := M.o.le_of_lt (M.o.lt_of_le_of_lt hcm h₀.1)
  have hom : M.o.lt N.om v₀ := M.o.lt_of_lt_of_le hcom hcv₀
  have hA : M.stageLt v₀ (M.stageSet u) := M.defineAt_stage (M.o.lt_of_le_of_lt hum h₀.1) _
  jobtain ⟨T, hT, hTst⟩ := N.exists_satSet_fin noLast h₁ h₂ h₃ h₄ h₅ h₆ h₇ hom hA
    (fun ψ d hd => M.stageLt_mono hcv₀ (hKc ψ d hd))
  jobtain ⟨X, hX, hXst⟩ := N.valSet_succ4 noLast h₁ h₂ h₃ h₄ hom hA
  have hTδ : M.stageLt δ T := M.stageLt_mono (M.o.le_of_lt h₇δ) hTst
  have hXδ : M.stageLt δ X := M.stageLt_mono (M.o.le_of_lt h₄δ) hXst
  jobtain ⟨T', hT', hT'δ⟩ := sep_lim hδ pairKVF
    (Form.delta0_bex (Form.delta0_bex (Form.delta0_fPair 2 1 0))) T [K, X] hTδ
    (cons_stageLt _ _ hKδ (cons_stageLt _ _ hXδ fun _ h => nomatch h))
  refine ret ⟨T', X, fun p => ?_, hX, hT'δ, hXδ⟩
  rw [hT' p]
  constructor
  · rintro ⟨hpT, h⟩
    jobtain ⟨d, hdK, s, hsX, hpair⟩ := (sat_pairKVF noLast p K X).1 h
    jobtain ⟨ψ, hψ⟩ := (hK d).1 hdK
    jobtain ⟨v, hvA, hsv⟩ := (hX s).1 hsX
    exact ret ⟨ψ, d, s, v, hψ, hsv, hvA, hpair, (hT ψ d s v hψ hsv hvA).1 (ret ⟨p, hpT, hpair⟩)⟩
  · intro h
    have h2 : M.SatU pairKVF [p, K, X] := by
      jobtain ⟨ψ, d, s, v, hψ, hsv, hvA, hpair, -⟩ := h
      exact (sat_pairKVF noLast p K X).2 (ret ⟨d, (hK d).2 (ret ⟨ψ, hψ⟩), s, (hX s).2 (ret ⟨v, hvA, hsv⟩), hpair⟩)
    refine ⟨?_, h2⟩
    jobtain ⟨ψ, d, s, v, hψ, hsv, hvA, hpair, hsat⟩ := h
    jobtain ⟨p', hp'T, hpair'⟩ := (hT ψ d s v hψ hsv hvA).2 hsat
    exact M.pair_unique hpair' hpair ▸ hp'T

/-- **The exact triple set of `L_u` lies in every limit stage above `u`**, under the hypotheses of
`exists_satExact_lim`. -/
theorem exists_isDefTripleSet_lim {c : V} (hcom : M.o.lt N.om c)
    (hKc : ∀ ψ d, N.IsCode d ψ → M.stageLt c d) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {δ u u' : V} (hδ : M.o.IsLimit δ) (hs : M.o.IsSucc u u') (hu'δ : M.o.lt u' δ) (hcδ : M.o.lt c δ)
    (hKδ : M.stageLt δ K) :
    J (∃ T X DT, N.SatExact (M.stageSet u) T ∧
      (∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x (M.stageSet u)) ∧ N.IsValCode s v)) ∧
      N.IsDefTripleSet (M.stageSet u) DT ∧ M.stageLt δ T ∧ M.stageLt δ X ∧ M.stageLt δ DT) := by
  have huδ : M.o.lt u δ := M.o.trans hs.1 hu'δ
  have hom : M.o.lt N.om δ := M.o.trans hcom hcδ
  jobtain ⟨T, X, hT, hX, hTδ, hXδ⟩ := N.exists_satExact_lim noLast hcom hKc hK hδ huδ hcδ hKδ
  have hAδ : M.stageLt δ (M.stageSet u) := M.defineAt_stage huδ _
  have hDδ : M.stageLt δ (M.stageSet u') := M.defineAt_stage hu'δ _
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet u)) → J (∃ s, N.IsValCode s v) := fun v hv =>
    map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (N.exists_valCode hδ hom v (fun x hx => M.trans_stage hAδ (hv x hx)))
  have hD : ∀ y, M.mem y (M.stageSet u') ↔ M.DefMem (M.stageSet u) y := M.stageSet_succ hs
  have hTr := N.satExact_rel noLast hT
  -- a stage below `δ` holding `D`, `K`, `X`, and four successors of it
  jobtain ⟨v, hvδ, hv⟩ := M.lim_stage_list hδ [M.stageSet u', K, X]
    (cons_stageLt _ _ hDδ (cons_stageLt _ _ hKδ (cons_stageLt _ _ hXδ fun _ h => nomatch h))) (ret ⟨u, huδ⟩)
  have hDv := hv (M.stageSet u') List.mem_cons_self
  have hKv := hv K (by simp)
  have hXv := hv X (by simp)
  jobtain ⟨v₁, hs₁, h₁δ⟩ := lim_succ hδ hvδ
  jobtain ⟨v₂, hs₂, h₂δ⟩ := lim_succ hδ h₁δ
  jobtain ⟨v₃, hs₃, h₃δ⟩ := lim_succ hδ h₂δ
  jobtain ⟨v₄, hs₄, h₄δ⟩ := lim_succ hδ h₃δ
  jobtain ⟨DT, hDT, hDTδ⟩ := sep_lim hδ defTripleF delta0_defTripleF (M.stageSet v₄)
    [M.stageSet u', M.stageSet u, T, X, K, N.omega, N.numeral 0] (M.defineAt_stage h₄δ _) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hDδ
      · exact hAδ
      · exact hTδ
      · exact hXδ
      · exact hKδ
      · exact N.omega_stage hom
      · exact N.numeral_stage_om hom 0)
  refine ret ⟨T, X, DT, hT, hX, fun p => ?_, hTδ, hXδ, hDTδ⟩
  rw [hDT p, N.sat_defTripleF_iff noLast hTr hX hcode hK hD p]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jobtain ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩ := h
  have hxD : M.mem x (M.stageSet u') := (hD x).2 (ret ⟨φ, av, hav, hx⟩)
  have hcK : M.mem c K := (hK c).2 (ret ⟨φ, hφ⟩)
  have haX : M.mem a X := (hX a).2 (ret ⟨av, hav, ha⟩)
  have hxv := M.trans_stage hDv hxD
  have hcv := M.trans_stage hKv hcK
  have hav' := M.trans_stage hXv haX
  jobtain ⟨q', hq', hq'v⟩ := M.pair_succ2 hs₁ hs₂ hxv hcv
  have hqv : M.stageLt v₂ q := M.pair_unique hq' hq ▸ hq'v
  have hav₂ : M.stageLt v₂ a := M.stageLt_mono (M.o.le_of_lt (M.o.trans hs₁.1 hs₂.1)) hav'
  jobtain ⟨p', hp', hp'v⟩ := M.pair_succ2 hs₃ hs₄ hqv hav₂
  have hpv : M.stageLt v₄ p := M.pair_unique hp' hp ▸ hp'v
  exact (M.mem_stageSet v₄ p).2 hpv

/-- **The successor step of the order inside every limit stage**: with the codes of formulas in `L_c`, `c`
above `ω`, and the code set `K` and the code order `E` in a limit stage `L_δ` above `u + 1` and `c`, a set
exactly the order on `L_u` in `L_δ` yields a set exactly the order on `L_{u+1}` in `L_δ`. -/
theorem exists_exactLt_succ_lim {c : V} (hcom : M.o.lt N.om c)
    (hKc : ∀ ψ d, N.IsCode d ψ → M.stageLt c d) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {E : S} (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    {δ u u' : V} (hδ : M.o.IsLimit δ) (hs : M.o.IsSucc u u') (hu'δ : M.o.lt u' δ) (hcδ : M.o.lt c δ)
    (hKδ : M.stageLt δ K) (hEδ : M.stageLt δ E) {R : S} (hR : M.ExactLt u R) (hRδ : M.stageLt δ R) :
    J (∃ R', M.ExactLt u' R' ∧ M.stageLt δ R') := by
  jobtain ⟨T, X, DT, hT, hX, hDT, hTδ, hXδ, hDTδ⟩ :=
    N.exists_isDefTripleSet_lim noLast hcom hKc hK hδ hs hu'δ hcδ hKδ
  have huδ : M.o.lt u δ := M.o.trans hs.1 hu'δ
  have homδ : M.o.lt N.om δ := M.o.trans hcom hcδ
  have hAδ : M.stageLt δ (M.stageSet u) := M.defineAt_stage huδ _
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet u)) → J (∃ s, N.IsValCode s v) := fun v hv =>
    map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (N.exists_valCode hδ homδ v (fun x hx => M.trans_stage hAδ (hv x hx)))
  have hRr : ∀ x y, M.stageLt u x → M.stageLt u y → (M.Rel R x y ↔ M.lt x y) :=
    fun x y hx hy => exactLt_rel noLast hR hx hy
  jobtain ⟨u₂, hs₂, h₂δ⟩ := lim_succ hδ hu'δ
  jobtain ⟨u₃, hs₃, h₃δ⟩ := lim_succ hδ h₂δ
  jobtain ⟨v₀, hv₀δ, hv₀⟩ := M.lim_stage_list hδ [DT, E, R]
    (cons_stageLt _ _ hDTδ (cons_stageLt _ _ hEδ (cons_stageLt _ _ hRδ fun _ h => nomatch h))) (ret ⟨u, huδ⟩)
  jobtain ⟨v₁, hv₀v₁, hu₃v₁, hv₁⟩ := M.o.exists_max v₀ u₃
  have hv₁δ : M.o.lt v₁ δ := by rcases hv₁ with rfl | rfl <;> assumption
  jobtain ⟨v, hv₁v, hcv, hv⟩ := M.o.exists_max v₁ c
  have hvδ : M.o.lt v δ := by rcases hv with rfl | rfl <;> assumption
  have letr : ∀ {a b : V}, M.o.le a b → M.o.le b v → M.o.le a v := fun h1 h2 =>
    Truth.elim h1 fun h1 => h1.elim (fun h1 => M.o.le_of_lt (M.o.lt_of_lt_of_le h1 h2)) (fun e => e ▸ h2)
  have hv₀v : M.o.le v₀ v := letr hv₀v₁ hv₁v
  have hu₃v : M.o.le u₃ v := letr hu₃v₁ hv₁v
  have hDTv := M.stageLt_mono hv₀v (hv₀ DT (by simp))
  have hEv := M.stageLt_mono hv₀v (hv₀ E (by simp))
  have hRv := M.stageLt_mono hv₀v (hv₀ R (by simp))
  have hu'v : M.o.lt u' v := M.o.lt_of_lt_of_le (M.o.trans hs₂.1 hs₃.1) hu₃v
  have homv : M.o.lt N.om v := M.o.lt_of_lt_of_le hcom hcv
  have key := N.sat_succSetF noLast hs homv hu'v hDT hcode hE hRr hDTv hEv hRv
  have hps : ∀ z ∈ [M.stageSet u', M.stageSet u, DT, E, R], M.stageLt v z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact M.defineAt_stage hu'v _
    · exact M.defineAt_stage (M.o.trans hs.1 hu'v) _
    · exact hDTv
    · exact hEv
    · exact hRv
  jobtain ⟨R', hR', hR'st⟩ := M.exists_defines v succSetF _ hps
  refine ret ⟨R', fun p => ?_, hR'st δ hvδ⟩
  rw [hR'.2 p]
  constructor
  · rintro ⟨hpv, hsat⟩
    exact (key p hpv).1 hsat
  · intro h
    have hpv : M.stageLt v p := by
      jobtain ⟨x, y, hx, hy, hpair, -⟩ := h
      jobtain ⟨p', hpair', hp'⟩ := M.pair_succ2 hs₂ hs₃ hx hy
      exact M.pair_unique hpair' hpair ▸ M.stageLt_mono hu₃v hp'
    exact ⟨hpv, (key p hpv).2 h⟩

end NatStages

end Constructible.Univ
