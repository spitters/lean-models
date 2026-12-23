/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.ExactSatisfaction
import Constructible.Coding.SatisfactionStage

/-!
# The data of the successor step of `<_L` inside every limit stage

The successor step of `<_L` (`L.exists_exactLt_succ`) uses the satisfaction set, the valuation
codes and the defining triples of `L_u`. For the recursion of `<_L` along the stages as one
formula, these data must lie in every limit stage `L_δ` above `u` (not only above the next limit
or two, as `L.exists_satExact`, `L.exists_isDefTripleSet` give). With the codes of formulas in a stage
`L_c`, `c` above `ω`, the finite stage bounds of `Constructible.StageFormula.Bounds` and
`Constructible.Coding.SatisfactionStage` place them at finitely many successor stages above `u` and
`c`, so below every limit above `u` and `c`.

* `L.lim_succ`: a limit stage contains the successor of each of its stages;
* `L.sep_lim`: `Δ₀` separation inside a limit stage;
* `L.exists_satExact_lim`, `L.exists_isDefTripleSet_lim`: the valuation set, the exact satisfaction set
  and the exact triple set of `L_u` in every limit stage above `u` and `c` that holds the code set;
* `L.exists_exactLt_succ_lim`: the successor step of `<_L` inside every limit stage above `u` and
  `c` that holds the code set and the code order.

Counterpart: Devlin, *Constructibility*, II.2 (the levels `L_α` are closed under the
satisfaction relation at finitely many levels up); Jech, *Set Theory*, Lemma 13.14.
-/

namespace Constructible.Hierarchy

universe u

/-- `[z, x] ++ a ↦ [z] ++ a` with `x` skipped: `0 ↦ 0`, `j + 1 ↦ j + 2`. -/
def renSkip1 : Nat → Nat
  | 0 => 0 | j + 1 => j + 2

/-- Over `[z, x] ++ a`: `z ∈ x` and `φ` at `[z] ++ a`. -/
def sepF (φ : Form) : Form := .and (.mem 0 1) (Form.rename renSkip1 φ)

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em in
/-- **A limit stage contains the successor of each of its stages.** -/
theorem lim_succ {δ v : W} (hδ : o.IsLimit δ) (hv : o.lt v δ) :
    ∃ v₁, o.IsSucc v v₁ ∧ o.lt v₁ δ := by
  obtain ⟨v', hvv', hv'δ⟩ := hδ v hv
  obtain ⟨v₁, hs, hle⟩ := exists_succ o em hvv'
  exact ⟨v₁, hs, o.lt_of_le_of_lt hle hv'δ⟩

/-- Renaming by `renSkip1` reads `[z] ++ a` from `[z, x] ++ a`. -/
theorem SatR_renSkip1 {α : Type u} {D : α → Prop} {m e : α → α → Prop} (φ : Form) (z x : α)
    (a : List α) :
    SatR D m e (Form.rename renSkip1 φ) (z :: x :: a) ↔ SatR D m e φ (z :: a) :=
  SatR_rename (f := renSkip1) φ (z :: a) (z :: x :: a) (fun i => by
    match i with
    | 0 => rfl
    | j + 1 => rfl)

include em in
/-- **`Δ₀` separation inside a limit stage**: for `x` and parameters `a` in a limit stage `L_δ`,
the members of `x` satisfying a `Δ₀` formula form a set of `L_δ`. -/
theorem sep_lim {δ : W} (hδ : o.IsLimit δ) (φ : Form) (hφ : Form.Delta0 φ) (x : L o)
    (a : List (L o)) (hx : stageLt o δ x) (ha : ∀ p ∈ a, stageLt o δ p) :
    ∃ y, (∀ z, mem o z y ↔ mem o z x ∧ SatR (fun _ => True) (mem o) Eq φ (z :: a)) ∧
      stageLt o δ y := by
  have hxa : ∀ p ∈ x :: a, stageLt o δ p := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hx
    · exact ha p hp
  obtain ⟨v, hvδ, hps⟩ := lim_stage_list hδ (x :: a) hxa (by
    obtain ⟨n, -, hn⟩ := hx
    exact ⟨_, hn⟩)
  have hxv : stageLt o v x := hps x List.mem_cons_self
  have hav : ∀ p ∈ a, stageLt o v p := fun p hp => hps p (List.mem_cons_of_mem _ hp)
  obtain ⟨y, ⟨_, hy⟩, hyst⟩ := exists_defines o v (sepF φ) (x :: a) hps
  obtain ⟨v₁, hv₁, hv₁δ⟩ := lim_succ em hδ hvδ
  refine ⟨y, fun z => ?_, hyst δ (o.trans hv₁.1 hv₁δ)⟩
  have htr : ∀ y z, stageLt o v y → mem o z y → stageLt o v z := fun _ _ h1 h2 => trans_stage o h1 h2
  rw [hy z, sepF, SatR_and, SatR_mem_at rfl rfl, SatR_renSkip1]
  constructor
  · rintro ⟨hz, hzx, hsat⟩
    have hza : ∀ p ∈ z :: a, stageLt o v p := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hz
      · exact hav p hp
    exact ⟨hzx, (SatR_delta0_absolute _ (mem o) htr hφ _ hza).1 hsat⟩
  · rintro ⟨hzx, hsat⟩
    have hz := htr x z hxv hzx
    have hza : ∀ p ∈ z :: a, stageLt o v p := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hz
      · exact hav p hp
    exact ⟨hz, hzx, (SatR_delta0_absolute _ (mem o) htr hφ _ hza).2 hsat⟩

include em noLast in
/-- **The exact satisfaction set is a satisfaction relation**: `Rel T ⌜ψ⌝ s` iff
`(M, ∈) ⊨ ψ[v]` for `s` the code of `v` over `M`. -/
theorem satExact_rel {M T : L o} (hT : SatExact S M T) :
    ∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v) := by
  intro ψ d s v hψ hsv hvM
  constructor
  · rintro ⟨p, hp, hpair⟩
    obtain ⟨ψ', d', s', v', hψ', hsv', -, hpair', hsat⟩ := (hT p).1 hp
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair'
    obtain rfl := code_inj S em noLast ψ ψ' d hψ hψ'
    obtain rfl := valCode_inj em noLast S hsv hsv'
    exact hsat
  · intro hsat
    obtain ⟨p, hp⟩ := exists_pair o em noLast d s
    exact ⟨p, (hT p).2 ⟨ψ, d, s, v, hψ, hsv, hvM, hp, hsat⟩, hp⟩

include em noLast in
/-- The meaning of `pairKVF`: `p = (d, s)` with `d ∈ K` and `s ∈ V`. -/
theorem sat_pairKVF (p K V : L o) :
    SatR (fun _ => True) (mem o) Eq pairKVF [p, K, V] ↔
      ∃ d, mem o d K ∧ ∃ s, mem o s V ∧ IsPair o p d s := by
  rw [pairKVF, SatR_bex (y := K) rfl]
  refine exists_congr fun d => ?_
  simp only [true_and]
  refine and_congr Iff.rfl ?_
  rw [SatR_bex (y := V) rfl]
  refine exists_congr fun s => ?_
  simp only [true_and]
  exact and_congr Iff.rfl (sat_fPair o em noLast rfl rfl rfl)

include em noLast in
/-- **The valuation set and the exact satisfaction set of `L_u` lie in every limit stage above
`u`** that is above `c` and holds the code set, when `c` is above `ω` and the codes of formulas lie
in `L_c`. -/
theorem exists_satExact_lim {c : W} (hcom : o.lt S.om c)
    (hKc : ∀ ψ d, IsCode S d ψ → stageLt o c d) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {δ u : W} (hδ : o.IsLimit δ) (huδ : o.lt u δ) (hcδ : o.lt c δ) (hKδ : stageLt o δ K) :
    ∃ T V, SatExact S (stageSet o u) T ∧
      (∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x (stageSet o u)) ∧ IsValCode S s v) ∧
      stageLt o δ T ∧ stageLt o δ V := by
  obtain ⟨m, hum, hcm, hm⟩ := o.exists_max u c
  have hmδ : o.lt m δ := by rcases hm with rfl | rfl <;> assumption
  obtain ⟨v₀, h₀, h₀δ⟩ := lim_succ em hδ hmδ
  obtain ⟨v₁, h₁, h₁δ⟩ := lim_succ em hδ h₀δ
  obtain ⟨v₂, h₂, h₂δ⟩ := lim_succ em hδ h₁δ
  obtain ⟨v₃, h₃, h₃δ⟩ := lim_succ em hδ h₂δ
  obtain ⟨v₄, h₄, h₄δ⟩ := lim_succ em hδ h₃δ
  obtain ⟨v₅, h₅, h₅δ⟩ := lim_succ em hδ h₄δ
  obtain ⟨v₆, h₆, h₆δ⟩ := lim_succ em hδ h₅δ
  obtain ⟨v₇, h₇, h₇δ⟩ := lim_succ em hδ h₆δ
  have hcv₀ : o.le c v₀ := o.le_of_lt (o.lt_of_le_of_lt hcm h₀.1)
  have hom : o.lt S.om v₀ := o.lt_of_lt_of_le hcom hcv₀
  have hM : stageLt o v₀ (stageSet o u) := stageSet_stage o (o.lt_of_le_of_lt hum h₀.1)
  obtain ⟨T, hT, hTst⟩ := exists_satSet_fin em noLast S h₁ h₂ h₃ h₄ h₅ h₆ h₇ hom hM
    (fun ψ d hd => stageLt_mono o hcv₀ (hKc ψ d hd))
  obtain ⟨V, hV, hVst⟩ := valSet_succ4 em noLast S h₁ h₂ h₃ h₄ hom hM
  have hTδ : stageLt o δ T := stageLt_mono o (o.le_of_lt h₇δ) hTst
  have hVδ : stageLt o δ V := stageLt_mono o (o.le_of_lt h₄δ) hVst
  obtain ⟨T', hT', hT'δ⟩ := sep_lim em hδ pairKVF
    (Form.delta0_bex (Form.delta0_bex (Form.delta0_fPair 2 1 0))) T [K, V] hTδ (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hKδ
      · exact hVδ)
  refine ⟨T', V, fun p => ?_, hV, hT'δ, hVδ⟩
  rw [hT' p, sat_pairKVF em noLast]
  constructor
  · rintro ⟨hpT, d, hdK, s, hsV, hpair⟩
    obtain ⟨ψ, hψ⟩ := (hK d).1 hdK
    obtain ⟨v, hvM, hsv⟩ := (hV s).1 hsV
    exact ⟨ψ, d, s, v, hψ, hsv, hvM, hpair, (hT ψ d s v hψ hsv hvM).1 ⟨p, hpT, hpair⟩⟩
  · rintro ⟨ψ, d, s, v, hψ, hsv, hvM, hpair, hsat⟩
    obtain ⟨p', hp'T, hpair'⟩ := (hT ψ d s v hψ hsv hvM).2 hsat
    obtain rfl : p = p' := pair_unique hpair hpair'
    exact ⟨hp'T, d, (hK d).2 ⟨ψ, hψ⟩, s, (hV s).2 ⟨v, hvM, hsv⟩, hpair⟩

include em noLast in
/-- **The exact triple set of `L_u` lies in every limit stage above `u`**, under the hypotheses
of `L.exists_satExact_lim`. -/
theorem exists_isDefTripleSet_lim {c : W} (hcom : o.lt S.om c)
    (hKc : ∀ ψ d, IsCode S d ψ → stageLt o c d) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {δ u u' : W} (hδ : o.IsLimit δ) (hs : o.IsSucc u u') (hu'δ : o.lt u' δ) (hcδ : o.lt c δ)
    (hKδ : stageLt o δ K) :
    ∃ T V DT, SatExact S (stageSet o u) T ∧
      (∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x (stageSet o u)) ∧ IsValCode S s v) ∧
      IsDefTripleSet S (stageSet o u) DT ∧ stageLt o δ T ∧ stageLt o δ V ∧ stageLt o δ DT := by
  have huδ : o.lt u δ := o.trans hs.1 hu'δ
  have hom : o.lt S.om δ := o.trans hcom hcδ
  obtain ⟨T, V, hT, hV, hTδ, hVδ⟩ := exists_satExact_lim em noLast S hcom hKc hK hδ huδ hcδ hKδ
  have hMδ : stageLt o δ (stageSet o u) := stageSet_stage o huδ
  have hDδ : stageLt o δ (stageSet o u') := stageSet_stage o hu'δ
  have hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o u)) → ∃ s, IsValCode S s v := by
    intro v hv
    obtain ⟨s, hs, _⟩ := exists_valCode em S hδ hom v (fun x hx => trans_stage o hMδ (hv x hx))
    exact ⟨s, hs⟩
  have hD : ∀ y, mem o y (stageSet o u') ↔ DefMem (stageSet o u) y := stageSet_succ o hs
  have hTr := satExact_rel em noLast S hT
  -- a stage below `δ` holding `D`, `K`, `V`, and four successors of it
  obtain ⟨v, hvδ, hv⟩ := lim_stage_list hδ [stageSet o u', K, V] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hDδ
    · exact hKδ
    · exact hVδ) ⟨u, huδ⟩
  have hDv := hv (stageSet o u') List.mem_cons_self
  have hKv := hv K (by simp)
  have hVv := hv V (by simp)
  obtain ⟨v₁, hs₁, h₁δ⟩ := lim_succ em hδ hvδ
  obtain ⟨v₂, hs₂, h₂δ⟩ := lim_succ em hδ h₁δ
  obtain ⟨v₃, hs₃, h₃δ⟩ := lim_succ em hδ h₂δ
  obtain ⟨v₄, hs₄, h₄δ⟩ := lim_succ em hδ h₃δ
  obtain ⟨DT, hDT, hDTδ⟩ := sep_lim em hδ defTripleF delta0_defTripleF (stageSet o v₄)
    [stageSet o u', stageSet o u, T, V, K, omega S, numeral S 0] (stageSet_stage o h₄δ) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hDδ
      · exact hMδ
      · exact hTδ
      · exact hVδ
      · exact hKδ
      · exact ⟨_, rfl, hom⟩
      · exact numeral_lt hom 0)
  refine ⟨T, V, DT, hT, hV, fun p => ?_, hTδ, hVδ, hDTδ⟩
  rw [hDT p, sat_defTripleF_iff em noLast S hTr hV hcode hK hD p]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩ := h
  have hxD : mem o x (stageSet o u') := (hD x).2 ⟨φ, av, hav, hx⟩
  have hcK : mem o c K := (hK c).2 ⟨φ, hφ⟩
  have haV : mem o a V := (hV a).2 ⟨av, hav, ha⟩
  have hxv := trans_stage o hDv hxD
  have hcv := trans_stage o hKv hcK
  have hav' := trans_stage o hVv haV
  obtain ⟨q', hq', hq'v⟩ := pair_succ2 o em hs₁ hs₂ hxv hcv
  have hqv : stageLt o v₂ q := pair_unique hq' hq ▸ hq'v
  have hav₂ : stageLt o v₂ a := stageLt_mono o (o.le_of_lt (o.trans hs₁.1 hs₂.1)) hav'
  obtain ⟨p', hp', hp'v⟩ := pair_succ2 o em hs₃ hs₄ hqv hav₂
  have hpv : stageLt o v₄ p := pair_unique hp' hp ▸ hp'v
  exact (mem_stageSet o v₄ p).2 hpv

include em noLast in
/-- **The successor step of `<_L` inside every limit stage**: with the codes of formulas in
`L_c`, `c` above `ω`, and the code set `K` and the code order `E` in a limit stage `L_δ` above
`u + 1` and `c`, a set exactly `<_L` on `L_u` in `L_δ` yields a set exactly `<_L` on
`L_{u+1}` in `L_δ`. -/
theorem exists_exactLt_succ_lim {c : W} (hcom : o.lt S.om c)
    (hKc : ∀ ψ d, IsCode S d ψ → stageLt o c d) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {δ u u' : W} (hδ : o.IsLimit δ) (hs : o.IsSucc u u') (hu'δ : o.lt u' δ) (hcδ : o.lt c δ)
    (hKδ : stageLt o δ K) (hEδ : stageLt o δ E) {R : L o} (hR : ExactLt u R)
    (hRδ : stageLt o δ R) : ∃ R', ExactLt u' R' ∧ stageLt o δ R' := by
  obtain ⟨T, V, DT, hT, hV, hDT, hTδ, hVδ, hDTδ⟩ :=
    exists_isDefTripleSet_lim em noLast S hcom hKc hK hδ hs hu'δ hcδ hKδ
  have huδ : o.lt u δ := o.trans hs.1 hu'δ
  have homδ : o.lt S.om δ := o.trans hcom hcδ
  have hMδ : stageLt o δ (stageSet o u) := stageSet_stage o huδ
  have hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o u)) → ∃ s, IsValCode S s v := by
    intro v hv
    obtain ⟨s, hs, _⟩ := exists_valCode em S hδ homδ v (fun x hx => trans_stage o hMδ (hv x hx))
    exact ⟨s, hs⟩
  have hRr : ∀ x y, stageLt o u x → stageLt o u y → (Rel o R x y ↔ lt o x y) :=
    fun x y hx hy => exactLt_rel em noLast hR hx hy
  obtain ⟨u₂, hs₂, h₂δ⟩ := lim_succ em hδ hu'δ
  obtain ⟨u₃, hs₃, h₃δ⟩ := lim_succ em hδ h₂δ
  obtain ⟨v₀, hv₀δ, hv₀⟩ := lim_stage_list hδ [DT, E, R] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hDTδ
    · exact hEδ
    · exact hRδ) ⟨u, huδ⟩
  obtain ⟨v₁, hv₀v₁, hu₃v₁, hv₁⟩ := o.exists_max v₀ u₃
  have hv₁δ : o.lt v₁ δ := by rcases hv₁ with rfl | rfl <;> assumption
  obtain ⟨v, hv₁v, hcv, hv⟩ := o.exists_max v₁ c
  have hvδ : o.lt v δ := by rcases hv with rfl | rfl <;> assumption
  have hv₀v : o.le v₀ v := le_trans_W o hv₀v₁ hv₁v
  have hu₃v : o.le u₃ v := le_trans_W o hu₃v₁ hv₁v
  have hDTv := stageLt_mono o hv₀v (hv₀ DT (by simp))
  have hEv := stageLt_mono o hv₀v (hv₀ E (by simp))
  have hRv := stageLt_mono o hv₀v (hv₀ R (by simp))
  have hu'v : o.lt u' v := o.lt_of_lt_of_le (o.trans hs₂.1 hs₃.1) hu₃v
  have homv : o.lt S.om v := o.lt_of_lt_of_le hcom hcv
  have key := sat_succSetF em noLast S hs homv hu'v hDT hcode hE hRr hDTv hEv hRv
  let ps : List (L o) := [stageSet o u', stageSet o u, DT, E, R]
  have hps : ∀ z ∈ ps, stageLt o v z := by
    intro z hz
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact stageSet_stage o hu'v
    · exact stageSet_stage o (o.trans hs.1 hu'v)
    · exact hDTv
    · exact hEv
    · exact hRv
  obtain ⟨R', ⟨_, hR'⟩, hR'st⟩ := exists_defines o v succSetF ps hps
  refine ⟨R', fun p => ?_, hR'st δ hvδ⟩
  rw [hR' p]
  constructor
  · rintro ⟨hpv, hsat⟩
    exact (key p hpv).1 hsat
  · rintro ⟨x, y, hx, hy, hpair, hlt⟩
    obtain ⟨p', hpair', hp'⟩ := pair_succ2 o em hs₂ hs₃ hx hy
    obtain rfl : p = p' := pair_unique hpair hpair'
    have hpv : stageLt o v p := stageLt_mono o hu₃v hp'
    exact ⟨hpv, (key p hpv).2 ⟨x, y, hx, hy, hpair, hlt⟩⟩

end L

end Constructible.Hierarchy
