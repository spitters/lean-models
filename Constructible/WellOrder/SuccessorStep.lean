/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.SuccessorFormula
import Constructible.StageFormula.FiniteStage

/-!
# The successor step of `<_L`, assembled

A set that is exactly `<_L` on `L_w` yields a set that is exactly `<_L` on `L_{w+1}`
(`L.exists_exactLt_succ`). The proof uses the triple set (`L.exists_defTripleSet`), the code order
(`L.exists_codeOrderSet`) and the satisfaction, valuation, code and definable-subset sets of
`L_w`, built in limit stages above `w + 1` and `ω` (hypothesis `hlim`: limits are unbounded).
With the first stage (`L.exactLt_least`), every stage below the first nonzero limit has such a set
(`L.exists_exactLt_fin`). Such a set for a stage restricts to the earlier stages
(`L.exists_exactLt_le`). At a limit `μ`, a set of pairs `(L_v ∩ Ord, R_v)`, `v < μ`, yields one
(`L.exists_exactLt_seq`).

Counterpart: Devlin, *Constructibility*, II.3 (the definability of `<_{α+1}` over `L_α`);
Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- Over `[p, R, M]`: `p ∈ R` and `p = (x, y)` with `x, y ∈ M`. -/
def restrF : Form :=
  .and (.mem 0 1) (.ex (.ex (.and (.mem 1 4) (.and (.mem 0 4) (Form.fPair 2 1 0)))))

/-- Over `[p, F]`: `p ∈ R` for some pair `(a, R) ∈ F`. -/
def unionSeqF : Form :=
  .ex (.and (.mem 0 2) (.ex (.ex (.and (Form.fPair 2 1 0) (.mem 3 0)))))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- A limit stage above finitely many given stages, when limits are unbounded. -/
theorem exists_limit_above (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) (a : W) (l : List W) :
    ∃ μ, o.IsLimit μ ∧ o.lt a μ ∧ ∀ v ∈ l, o.lt v μ := by
  have hm : ∃ m, o.le a m ∧ ∀ v ∈ l, o.le v m := by
    induction l with
    | nil => exact ⟨a, o.le_refl a, by simp⟩
    | cons b l ih =>
      obtain ⟨m, ham, hl⟩ := ih
      obtain ⟨c, hmc, hbc, -⟩ := o.exists_max m b
      refine ⟨c, le_trans_W o ham hmc, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hbc
      · exact le_trans_W o (hl v hv) hmc
  obtain ⟨m, ham, hl⟩ := hm
  obtain ⟨μ, hmμ, hμ⟩ := hlim m
  exact ⟨μ, hμ, o.lt_of_le_of_lt ham hmμ, fun v hv => o.lt_of_le_of_lt (hl v hv) hmμ⟩

include em noLast S in
/-- **The successor step of `<_L`**: if limits are unbounded, a set that is exactly `<_L` on
`L_w` yields a set that is exactly `<_L` on `L_{w+1}`. -/
theorem exists_exactLt_succ (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) {w w' : W}
    (hs : o.IsSucc w w') {R : L o} (hR : ExactLt w R) : ∃ R' : L o, ExactLt w' R' := by
  have hww' : o.lt w w' := hs.1
  obtain ⟨μ0, hμ0, hw'0, h0⟩ := exists_limit_above hlim w' [S.om]
  have hom0 : o.lt S.om μ0 := h0 _ (by simp)
  obtain ⟨A, hA, hAst⟩ := exists_addSet em noLast S hμ0 hom0
  obtain ⟨μ1, hμ1, h01, -⟩ := exists_limit_above hlim μ0 []
  have hom1 : o.lt S.om μ1 := o.trans hom0 h01
  obtain ⟨E, hE, hEst⟩ := exists_codeOrderSet em noLast S hμ1 hom1 (A := A) hA (hAst μ1 h01)
  have hwμ1 : o.lt w μ1 := o.trans hww' (o.trans hw'0 h01)
  have hM : stageLt o μ1 (stageSet o w) := ⟨_, rfl, hwμ1⟩
  obtain ⟨μ2, hμ2, h12, -⟩ := exists_limit_above hlim μ1 []
  obtain ⟨μ3, h23⟩ := noLast μ2
  obtain ⟨T, hT, -⟩ := exists_satSet_rel em noLast S hμ1 hμ2 h12 hom1 hM
  obtain ⟨V, hV, -⟩ := exists_valSet em noLast S hμ1 hom1 hM
  obtain ⟨K, hK, -⟩ := exists_codeSet em noLast S hμ1 hom1
  obtain ⟨-, -, -, D, hD, -⟩ := exists_defSet em noLast S hμ1 hμ2 h12 h23 hom1 hM
  have hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o w)) → ∃ s, IsValCode S s v := by
    intro v hv
    obtain ⟨s, hs, _⟩ := exists_valCode em S hμ1 hom1 v (fun x hx => trans_stage o hM (hv x hx))
    exact ⟨s, hs⟩
  obtain ⟨DT, hDT⟩ := exists_defTripleSet em noLast S hT hV hcode hK hD
  obtain ⟨vD, hvD⟩ := exists_stage o noLast DT
  obtain ⟨vR, hvR⟩ := exists_stage o noLast R
  obtain ⟨δ, hδ, h1δ, hl⟩ := exists_limit_above hlim μ1 [w', S.om, vD, vR]
  exact exists_succLtSet em noLast S hs hδ (hl _ (by simp)) (hl _ (by simp)) hDT hcode hE
    (fun x y hx hy => exactLt_rel em noLast hR hx hy)
    (stageLt_mono o (o.le_of_lt (hl _ (by simp))) hvD) (hEst δ h1δ)
    (stageLt_mono o (o.le_of_lt (hl _ (by simp))) hvR)

/-- **A set exactly `<_L` on `L_w` is unique.** -/
theorem exactLt_unique {w : W} {R R' : L o} (h : ExactLt w R) (h' : ExactLt w R') : R = R' :=
  ext o R R' fun p => (h p).trans (h' p).symm

/-- **The first stage**: at a least `w`, `L_w` is empty and `stageSet o w` is exactly `<_L` on
it. -/
theorem exactLt_least {w : W} (hw : ∀ v, ¬ o.lt v w) : ExactLt w (stageSet o w) := by
  have hnone : ∀ z : L o, ¬ stageLt o w z := fun z ⟨n, _, hn⟩ => hw _ hn
  intro p
  constructor
  · intro hp
    exact absurd ((mem_stageSet o w p).1 hp) (hnone p)
  · rintro ⟨x, -, hx, -⟩
    exact absurd hx (hnone x)

include em noLast S in
/-- **`<_L` on the finite stages is a set**: if limits are unbounded, below the first nonzero
limit every stage `L_w` has a set that is exactly `<_L` on it (induction along `W`:
`L.exactLt_least`, `L.exists_exactLt_succ`). -/
theorem exists_exactLt_fin (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) :
    ∀ w : W, (∀ v, o.le v w → ¬ (o.IsLimit v ∧ ∃ v', o.lt v' v)) → ∃ R : L o, ExactLt w R := by
  intro w
  induction w using wfInduction o.wf with
  | _ w ih =>
    intro hnl
    rcases stage_cases em w with hmin | ⟨w', hw'⟩ | ⟨hl, v₀, hv₀⟩
    · exact ⟨_, exactLt_least hmin⟩
    · obtain ⟨R, hR⟩ := ih w' hw'.1 fun v hv => hnl v (o.le_of_lt (o.lt_of_le_of_lt hv hw'.1))
      exact exists_exactLt_succ em noLast S hlim hw' hR
    · exact absurd ⟨hl, v₀, hv₀⟩ (hnl w (Or.inr rfl))

include em noLast in
/-- **Restriction**: a set exactly `<_L` on `L_{w'}` yields one exactly `<_L` on `L_w` for
`w ≤ w'` (separation of the pairs of `L_w`). -/
theorem exists_exactLt_le {w w' : W} (hww' : o.le w w') {R' : L o} (h : ExactLt w' R') :
    ∃ R : L o, ExactLt w R := by
  obtain ⟨u, hu⟩ := exists_stage o noLast R'
  obtain ⟨c, hwc, huc, -⟩ := o.exists_max w u
  obtain ⟨δ, hcδ⟩ := noLast c
  have hwδ : o.lt w δ := o.lt_of_le_of_lt hwc hcδ
  have hR'δ : stageLt o δ R' := stageLt_mono o (o.le_of_lt (o.lt_of_le_of_lt huc hcδ)) hu
  have hMδ : stageLt o δ (stageSet o w) := ⟨_, rfl, hwδ⟩
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hps : ∀ z ∈ [R', stageSet o w], stageLt o δ z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hR'δ
    · exact hMδ
  obtain ⟨R, ⟨_, hR⟩, -⟩ := exists_defines o δ restrF [R', stageSet o w] hps
  have up : ∀ {z : L o}, stageLt o w z → stageLt o w' z :=
    fun ⟨n, hn, hlt⟩ => ⟨n, hn, o.lt_of_lt_of_le hlt hww'⟩
  refine ⟨R, fun p => ?_⟩
  rw [hR p, restrF, SatR_and, SatR_mem_at rfl rfl, SatR_ex]
  constructor
  · rintro ⟨_, hpR', x, hxδ, hsat⟩
    rw [SatR_ex] at hsat
    obtain ⟨y, hyδ, hsat⟩ := hsat
    have h5 : ∀ z ∈ [y, x, p, R', stageSet o w], stageLt o δ z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hyδ
      · exact hxδ
      · exact htr _ _ hR'δ hpR'
      · exact hR'δ
      · exact hMδ
    rw [SatR_and, SatR_and, SatR_mem_at rfl rfl, SatR_mem_at rfl rfl,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h5,
      sat_fPair o em noLast rfl rfl rfl, mem_stageSet, mem_stageSet] at hsat
    obtain ⟨hxw, hyw, hpair⟩ := hsat
    obtain ⟨x0, y0, -, -, hpair0, hlt⟩ := (h p).1 hpR'
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair0
    exact ⟨x, y, hxw, hyw, hpair, hlt⟩
  · rintro ⟨x, y, hxw, hyw, hpair, hlt⟩
    have hpR' : mem o p R' := (h p).2 ⟨x, y, up hxw, up hyw, hpair, hlt⟩
    have hxδ : stageLt o δ x := htr _ _ hMδ ((mem_stageSet o w x).2 hxw)
    have hyδ : stageLt o δ y := htr _ _ hMδ ((mem_stageSet o w y).2 hyw)
    refine ⟨htr _ _ hR'δ hpR', hpR', x, hxδ, ?_⟩
    rw [SatR_ex]
    refine ⟨y, hyδ, ?_⟩
    have h5 : ∀ z ∈ [y, x, p, R', stageSet o w], stageLt o δ z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hyδ
      · exact hxδ
      · exact htr _ _ hR'δ hpR'
      · exact hR'δ
      · exact hMδ
    rw [SatR_and, SatR_and, SatR_mem_at rfl rfl, SatR_mem_at rfl rfl,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h5,
      sat_fPair o em noLast rfl rfl rfl, mem_stageSet, mem_stageSet]
    exact ⟨hxw, hyw, hpair⟩

include em noLast in
/-- **The limit step from a sequence**: for a limit `μ` and a set `F` of pairs `(L_v ∩ Ord, R_v)`
with `v < μ` and `R_v` exactly `<_L` on `L_v`, defined at every `v < μ`, some set is exactly
`<_L` on `L_μ` (the union of the values). -/
theorem exists_exactLt_seq {μ : W} (hμ : o.IsLimit μ) {F : L o}
    (hF : ∀ q, mem o q F → ∃ v R, o.lt v μ ∧ IsPair o q (ordL o v) R ∧ ExactLt v R)
    (hcov : ∀ v, o.lt v μ → ∃ R, Rel o F (ordL o v) R) : ∃ U : L o, ExactLt μ U := by
  obtain ⟨δ, hδ⟩ := exists_stage o noLast F
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have pairD : ∀ {p a b : L o}, stageLt o δ p → IsPair o p a b → stageLt o δ a ∧ stageLt o δ b := by
    intro p a b hp hpair
    obtain ⟨sg, hsg⟩ := exists_single o em noLast a
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg a (htr p sg hp hsp) ((hsg a).2 rfl), htr u b (htr p u hp hu) hbu⟩
  have up : ∀ {v : W} {z : L o}, o.lt v μ → stageLt o v z → stageLt o μ z :=
    fun hvμ ⟨n, hn, hlt⟩ => ⟨n, hn, o.trans hlt hvμ⟩
  obtain ⟨U, ⟨_, hU⟩, -⟩ := exists_defines o δ unionSeqF [F] (by simpa using hδ)
  -- the meaning of the formula
  have key : ∀ p, stageLt o δ p → (SatR (stageLt o δ) (mem o) Eq unionSeqF [p, F] ↔
      ∃ q a R, mem o q F ∧ IsPair o q a R ∧ mem o p R) := by
    intro p hp
    rw [unionSeqF, SatR_ex]
    constructor
    · rintro ⟨q, hq, h⟩
      rw [SatR_and, SatR_mem_at rfl rfl, SatR_ex] at h
      obtain ⟨hqF, a, ha, h⟩ := h
      rw [SatR_ex] at h
      obtain ⟨R, hR, h⟩ := h
      have h5 : ∀ z ∈ [R, a, q, p, F], stageLt o δ z := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hR
        · exact ha
        · exact hq
        · exact hp
        · exact hδ
      rw [SatR_and, SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h5,
        sat_fPair o em noLast rfl rfl rfl, SatR_mem_at rfl rfl] at h
      exact ⟨q, a, R, hqF, h.1, h.2⟩
    · rintro ⟨q, a, R, hqF, hpair, hpR⟩
      have hq := htr F q hδ hqF
      obtain ⟨ha, hR⟩ := pairD hq hpair
      refine ⟨q, hq, ?_⟩
      rw [SatR_and, SatR_mem_at rfl rfl, SatR_ex]
      refine ⟨hqF, a, ha, ?_⟩
      rw [SatR_ex]
      refine ⟨R, hR, ?_⟩
      have h5 : ∀ z ∈ [R, a, q, p, F], stageLt o δ z := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hR
        · exact ha
        · exact hq
        · exact hp
        · exact hδ
      rw [SatR_and, SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h5,
        sat_fPair o em noLast rfl rfl rfl, SatR_mem_at rfl rfl]
      exact ⟨hpair, hpR⟩
  refine ⟨U, fun p => ?_⟩
  rw [hU p]
  constructor
  · rintro ⟨hp, hsat⟩
    obtain ⟨q, a, R, hqF, hpair, hpR⟩ := (key p hp).1 hsat
    obtain ⟨v, R', hvμ, hpair', hR'⟩ := hF q hqF
    obtain ⟨-, rfl⟩ := pair_inj o em noLast hpair hpair'
    obtain ⟨x, y, hx, hy, hpxy, hlt⟩ := (hR' p).1 hpR
    exact ⟨x, y, up hvμ hx, up hvμ hy, hpxy, hlt⟩
  · rintro ⟨x, y, hx, hy, hpxy, hlt⟩
    obtain ⟨v, hvμ, hxv, hyv⟩ := lim_stage2 o hμ hx hy
    obtain ⟨R, q, hqF, hpair⟩ := hcov v hvμ
    obtain ⟨v', R', -, hpair', hR'⟩ := hF q hqF
    obtain ⟨hvv', rfl⟩ := pair_inj o em noLast hpair hpair'
    obtain rfl := ordL_injective o em hvv'
    have hpR : mem o p R := (hR' p).2 ⟨x, y, hxv, hyv, hpxy, hlt⟩
    have hq := htr F q hδ hqF
    have hRδ := (pairD hq hpair).2
    have hp := htr R p hRδ hpR
    exact ⟨hp, (key p hp).2 ⟨q, _, R, hqF, hpair, hpR⟩⟩

/-- **Coherence**: exact `<_L` sets grow with the stage. -/
theorem exactLt_mono {w w' : W} (hww' : o.le w w') {R R' : L o} (h : ExactLt w R)
    (h' : ExactLt w' R') (p : L o) (hp : mem o p R) : mem o p R' := by
  obtain ⟨x, y, hx, hy, hpair, hlt⟩ := (h p).1 hp
  have up : ∀ {z : L o}, stageLt o w z → stageLt o w' z :=
    fun ⟨n, hn, hlt⟩ => ⟨n, hn, o.lt_of_lt_of_le hlt hww'⟩
  exact (h' p).2 ⟨x, y, up hx, up hy, hpair, hlt⟩

include em noLast in
/-- **Reduction to the limit stages**: if limits are unbounded and every limit stage has a set
exactly `<_L` on it, every stage has one. -/
theorem exists_exactLt_of_limits (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ)
    (hL : ∀ μ : W, o.IsLimit μ → ∃ R : L o, ExactLt μ R) (w : W) : ∃ R : L o, ExactLt w R := by
  obtain ⟨μ, hwμ, hμ⟩ := hlim w
  obtain ⟨R, hR⟩ := hL μ hμ
  exact exists_exactLt_le em noLast (o.le_of_lt hwμ) hR

end L

end Constructible.Hierarchy
