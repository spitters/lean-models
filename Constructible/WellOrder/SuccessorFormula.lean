/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.TripleFormula

/-!
# The formula of the successor step of `<_L`

The formula `succLtF` over `[x, y, M, DT, E, R]` means, in a stage holding the parameters, the
successor step `L.SuccLt` of `<_L` (`L.succLt_iff`) with the stage `L_w` given as the set `M`
(`L.sat_succLtF`, `L.succLtR_iff`). By separation in a limit stage holding the parameters, the
successor step is a set: a set agreeing with `L.lt` on `L_w` yields one agreeing with `L.lt` on
`L_{w+1}` (`L.exists_succLtSet`). At a limit, the union of such sets for cofinally many earlier
stages is such a set (`L.exactLt_union`). The hypothesis `hcode` says that every finite list of
elements of `L_w` has a valuation code.

Counterpart: Devlin, *Constructibility*, II.3 (the definability of `<_{α+1}` over `L_α`);
Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- `leastCodeTripleF` at `[x, c, a, DT, E, R]` under `[a', c', a, c, x, y, M, DT, E, R]`. -/
def renSA : Nat → Nat
  | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 7 | 4 => 8 | 5 => 9 | j + 6 => j + 10

/-- `leastCodeTripleF` at `[y, c', a', DT, E, R]` under `[a', c', a, c, x, y, M, DT, E, R]`. -/
def renSB : Nat → Nat
  | 0 => 5 | 1 => 1 | 2 => 0 | 3 => 7 | 4 => 8 | 5 => 9 | j + 6 => j + 10

/-- `codeTripleLtF` at `[c, a, c', a', E, R]` under `[a', c', a, c, x, y, M, DT, E, R]`. -/
def renSC : Nat → Nat
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 8 | 5 => 9 | j + 6 => j + 10

/-- Over `[x, y, M, DT, E, R]`: `L.SuccLt` with `L_w` given as `M`. -/
def succLtF : Form :=
  .or (.and (.mem 0 2) (.and (.mem 1 2) (L.fRel 5 0 1)))
    (.or (.and (.mem 0 2) (.neg (.mem 1 2)))
      (.and (.neg (.mem 0 2)) (.and (.neg (.mem 1 2)) (.ex (.ex (.ex (.ex
        (.and (Form.rename renSA leastCodeTripleF) (.and (Form.rename renSB leastCodeTripleF)
          (Form.rename renSC codeTripleLtF))))))))))

theorem leastCodeTripleF_vlt : Form.vlt 6 leastCodeTripleF = true := by decide

/-- `succLtF` at `[x, y, M, DT, E, R]` under `[y, x, p, M', M, DT, E, R]`. -/
def renSS : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | j + 6 => j + 8

/-- Over `[p, M', M, DT, E, R]`: `p = (x, y)` with `x, y ∈ M'` in the order `succLtF`. -/
def succSetF : Form :=
  .ex (.ex (.and (.mem 1 3) (.and (.mem 0 3) (.and (Form.fPair 2 1 0)
    (Form.rename renSS succLtF)))))

theorem succLtF_vlt : Form.vlt 6 succLtF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `L.SuccLt` with `L_w` given as `M` and the least triples and their order computed inside
`L_δ`. -/
def SuccLtR (δ : W) (M DT E R x y : L o) : Prop :=
  (mem o x M ∧ mem o y M ∧ Rel o R x y) ∨ (mem o x M ∧ ¬ mem o y M) ∨
    (¬ mem o x M ∧ ¬ mem o y M ∧ ∃ c, stageLt o δ c ∧ ∃ a, stageLt o δ a ∧ ∃ c', stageLt o δ c' ∧
      ∃ a', stageLt o δ a' ∧ (IsLeastCodeTripleIn δ DT E R x c a ∧ IsLeastCodeTripleIn δ DT E R y c' a' ∧
        CodeTripleLtR δ E R c a c' a'))

include em noLast in
/-- **The formula of the successor step**: in a stage holding the parameters, `succLtF` means
`L.SuccLtR`. -/
theorem sat_succLtF {δ : W} (x y M DT E R : L o)
    (hctx : ∀ z ∈ [x, y, M, DT, E, R], stageLt o δ z) :
    SatR (stageLt o δ) (mem o) Eq succLtF [x, y, M, DT, E, R] ↔ SuccLtR δ M DT E R x y := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o δ x → (∀ y ∈ l, stageLt o δ y) →
      ∀ y ∈ x :: l, stageLt o δ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  unfold SuccLtR
  rw [succLtF, SatR_or em, SatR_or em, SatR_and, SatR_and, SatR_and, SatR_and, SatR_and,
    SatR_mem_at (a := x) rfl rfl, SatR_mem_at (a := y) rfl rfl,
    SatR_delta0_absolute _ (mem o) htr (L.delta0_fRel 5 0 1) _ hctx, sat_fRel o em noLast rfl rfl rfl]
  have e0 : SatR (stageLt o δ) (mem o) Eq (.neg (.mem 0 2)) [x, y, M, DT, E, R] ↔ ¬ mem o x M :=
    not_congr (SatR_mem_at rfl rfl)
  have e1 : SatR (stageLt o δ) (mem o) Eq (.neg (.mem 1 2)) [x, y, M, DT, E, R] ↔ ¬ mem o y M :=
    not_congr (SatR_mem_at rfl rfl)
  simp only [e0, e1]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  simp only [SatR_ex]
  refine exists_congr fun c => and_congr_right fun hc => exists_congr fun a =>
    and_congr_right fun ha => exists_congr fun c' => and_congr_right fun hc' =>
      exists_congr fun a' => and_congr_right fun ha' => ?_
  have h10 := cons_ok a' _ ha' (cons_ok c' _ hc' (cons_ok a _ ha (cons_ok c _ hc hctx)))
  have hD : ∀ z ∈ [x, y, M, DT, E, R], stageLt o δ z := hctx
  rw [SatR_and, SatR_and,
    SatR_rename_lt leastCodeTripleF 6 renSA [x, c, a, DT, E, R] _ leastCodeTripleF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
    SatR_rename_lt leastCodeTripleF 6 renSB [y, c', a', DT, E, R] _ leastCodeTripleF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
    SatR_rename_lt codeTripleLtF 6 renSC [c, a, c', a', E, R] _ codeTripleLtF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
    sat_leastCodeTripleF em noLast x c a DT E R (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hD _ (by simp)
      · exact hc
      · exact ha
      all_goals exact hD _ (by simp)),
    sat_leastCodeTripleF em noLast y c' a' DT E R (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hD _ (by simp)
      · exact hc'
      · exact ha'
      all_goals exact hD _ (by simp)),
    sat_codeTripleLtF em noLast c a c' a' E R (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hc
      · exact ha
      · exact hc'
      · exact ha'
      all_goals exact hD _ (by simp))]

include em noLast in
/-- **Inside a stage holding `DT` and the numerals, `L.SuccLtR` over `M = L_w` is `L.SuccLt`**,
when the third entries of the triples in `DT` are valuation codes. With `L.succLt_iff` and
`L.sat_succLtF`, the formula `succLtF` defines `L.lt` on `L_{w+1}`. -/
theorem succLtR_iff {δ w : W} (hN : ∀ k, stageLt o δ (numeral S k)) {DT E R x y : L o}
    (hDT : stageLt o δ DT) (hv : ∀ x c a, InTripleSet DT x c a → ∃ av, IsValCode S a av) :
    SuccLtR δ (stageSet o w) DT E R x y ↔ SuccLt w DT E R x y := by
  unfold SuccLtR SuccLt
  simp only [mem_stageSet]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun _ => and_congr_right fun _ => ?_))
  constructor
  · rintro ⟨c, _, a, haδ, c', _, a', ha'δ, h1, h2, h3⟩
    obtain ⟨av, ha⟩ := hv x c a h1.1
    obtain ⟨av', ha'⟩ := hv y c' a' h2.1
    exact ⟨c, a, c', a', (isLeastCodeTripleIn_iff em noLast S hN hDT hv).1 h1,
      (isLeastCodeTripleIn_iff em noLast S hN hDT hv).1 h2,
      (codeTripleLtR_iff em noLast S hN ha ha' haδ ha'δ).1 h3⟩
  · rintro ⟨c, a, c', a', h1, h2, h3⟩
    obtain ⟨av, ha⟩ := hv x c a h1.1
    obtain ⟨av', ha'⟩ := hv y c' a' h2.1
    obtain ⟨-, hcδ, haδ⟩ := inTripleSet_stage em noLast hDT h1.1
    obtain ⟨-, hc'δ, ha'δ⟩ := inTripleSet_stage em noLast hDT h2.1
    exact ⟨c, hcδ, a, haδ, c', hc'δ, a', ha'δ, (isLeastCodeTripleIn_iff em noLast S hN hDT hv).2 h1,
      (isLeastCodeTripleIn_iff em noLast S hN hDT hv).2 h2,
      (codeTripleLtR_iff em noLast S hN ha ha' haδ ha'δ).2 h3⟩

/-- `R` is exactly `<_L` on `L_w`: its elements are the pairs `(x, y)` of `L_w` with `x <_L y`. -/
def ExactLt (w : W) (R : L o) : Prop :=
  ∀ p, mem o p R ↔ ∃ x y, stageLt o w x ∧ stageLt o w y ∧ IsPair o p x y ∧ lt o x y

include em noLast in
/-- A set that is exactly `<_L` on `L_w` agrees with `L.lt` on `L_w`. -/
theorem exactLt_rel {w : W} {R : L o} (h : ExactLt w R) {x y : L o} (hx : stageLt o w x)
    (hy : stageLt o w y) : Rel o R x y ↔ lt o x y := by
  constructor
  · rintro ⟨p, hp, hpair⟩
    obtain ⟨x0, y0, -, -, hpair0, hlt⟩ := (h p).1 hp
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair0
    exact hlt
  · intro hlt
    obtain ⟨p, hp⟩ := exists_pair o em noLast x y
    exact ⟨p, (h p).2 ⟨x, y, hx, hy, hp, hlt⟩, hp⟩

include em noLast in
/-- **The meaning of `succSetF`**: in a stage `L_δ` above `ω` and `w + 1` that holds the
triple set `DT` over `L_w`, the code order `E` and a set `R` agreeing with `L.lt` on `L_w`,
`succSetF` holds of `p` iff `p` is a pair `(x, y)` of `L_{w+1}` with `x <_L y`. -/
theorem sat_succSetF {w w' δ : W} (hs : o.IsSucc w w')
    (hom : o.lt S.om δ) (hwδ : o.lt w' δ) {DT E R : L o}
    (hDT : ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y (stageSet o w)) ∧
        ∀ z, mem o z x ↔ mem o z (stageSet o w) ∧ SatIn o (stageSet o w) φ (z :: av))
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o w)) → ∃ s, IsValCode S s v)
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hR : ∀ x y, stageLt o w x → stageLt o w y → (Rel o R x y ↔ lt o x y))
    (hDTδ : stageLt o δ DT) (hEδ : stageLt o δ E) (hRδ : stageLt o δ R) :
    ∀ p, stageLt o δ p → (SatR (stageLt o δ) (mem o) Eq succSetF
      (p :: [stageSet o w', stageSet o w, DT, E, R]) ↔
      ∃ x y, stageLt o w' x ∧ stageLt o w' y ∧ IsPair o p x y ∧ lt o x y) := by
  have hww' : o.lt w w' := hs.1
  have hN : ∀ k, stageLt o δ (numeral S k) := numeral_lt hom
  have up : ∀ {z : L o}, stageLt o w' z → stageLt o δ z := fun ⟨n, hn, hlt⟩ => ⟨n, hn, o.trans hlt hwδ⟩
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hv : ∀ x c a, InTripleSet DT x c a → ∃ av, IsValCode S a av := by
    rintro x c a ⟨q, p, hq, hp, hpm⟩
    obtain ⟨x0, c0, a0, q0, φ0, av0, hq0, hp0, -, ha0, -, -⟩ := (hDT p).1 hpm
    obtain ⟨-, rfl⟩ := pair_inj o em noLast hp hp0
    exact ⟨av0, ha0⟩
  let ps : List (L o) := [stageSet o w', stageSet o w, DT, E, R]
  have hps : ∀ z ∈ ps, stageLt o δ z := by
    intro z hz
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, hwδ⟩
    · exact ⟨_, rfl, o.trans hww' hwδ⟩
    · exact hDTδ
    · exact hEδ
    · exact hRδ
  show ∀ p, stageLt o δ p → (SatR (stageLt o δ) (mem o) Eq succSetF (p :: ps) ↔ _)
  intro p hp
  have h6 := fun z (hz : z ∈ p :: ps) => (List.mem_cons.1 hz).elim (fun h => h ▸ hp) (hps z)
  rw [succSetF, SatR_ex]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [SatR_ex] at h
    obtain ⟨y, hy, h⟩ := h
    have h8 : ∀ z ∈ y :: x :: p :: ps, stageLt o δ z := fun z hz =>
      (List.mem_cons.1 hz).elim (fun h => h ▸ hy) (fun hz =>
        (List.mem_cons.1 hz).elim (fun h => h ▸ hx) (h6 z))
    rw [SatR_and, SatR_and, SatR_and, SatR_mem_at rfl rfl, SatR_mem_at rfl rfl,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h8,
      sat_fPair o em noLast rfl rfl rfl,
      SatR_rename_lt succLtF 6 renSS [x, y, stageSet o w, DT, E, R] _ succLtF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
      sat_succLtF em noLast x y (stageSet o w) DT E R (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hx
        · exact hy
        all_goals exact hps _ (by simp [ps])),
      succLtR_iff em noLast S hN hDTδ hv, mem_stageSet, mem_stageSet] at h
    obtain ⟨hxw, hyw, hpair, hlt⟩ := h
    exact ⟨x, y, hxw, hyw, hpair,
      (succLt_iff em noLast S hs hDT hcode hE hR hxw hyw).1 hlt⟩
  · rintro ⟨x, y, hxw, hyw, hpair, hlt⟩
    refine ⟨x, up hxw, ?_⟩
    rw [SatR_ex]
    refine ⟨y, up hyw, ?_⟩
    have h8 : ∀ z ∈ y :: x :: p :: ps, stageLt o δ z := fun z hz =>
      (List.mem_cons.1 hz).elim (fun h => h ▸ up hyw) (fun hz =>
        (List.mem_cons.1 hz).elim (fun h => h ▸ up hxw) (h6 z))
    rw [SatR_and, SatR_and, SatR_and, SatR_mem_at rfl rfl, SatR_mem_at rfl rfl,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h8,
      sat_fPair o em noLast rfl rfl rfl,
      SatR_rename_lt succLtF 6 renSS [x, y, stageSet o w, DT, E, R] _ succLtF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
      sat_succLtF em noLast x y (stageSet o w) DT E R (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact up hxw
        · exact up hyw
        all_goals exact hps _ (by simp [ps])),
      succLtR_iff em noLast S hN hDTδ hv, mem_stageSet, mem_stageSet]
    exact ⟨hxw, hyw, hpair, (succLt_iff em noLast S hs hDT hcode hE hR hxw hyw).2 hlt⟩

include em noLast in
/-- **The successor step of `<_L` is a set**: in a limit stage `L_δ` above `ω` and `w + 1` that
holds the triple set `DT` over `L_w`, the code order `E` and a set `R` agreeing with `L.lt` on
`L_w`, some set `R'` is exactly `<_L` on `L_{w+1}` (`L.ExactLt`). -/
theorem exists_succLtSet {w w' δ : W} (hs : o.IsSucc w w') (hδ : o.IsLimit δ)
    (hom : o.lt S.om δ) (hwδ : o.lt w' δ) {DT E R : L o}
    (hDT : ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y (stageSet o w)) ∧
        ∀ z, mem o z x ↔ mem o z (stageSet o w) ∧ SatIn o (stageSet o w) φ (z :: av))
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o w)) → ∃ s, IsValCode S s v)
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hR : ∀ x y, stageLt o w x → stageLt o w y → (Rel o R x y ↔ lt o x y))
    (hDTδ : stageLt o δ DT) (hEδ : stageLt o δ E) (hRδ : stageLt o δ R) :
    ∃ R' : L o, ExactLt w' R' := by
  have hww' : o.lt w w' := hs.1
  have up : ∀ {z : L o}, stageLt o w' z → stageLt o δ z := fun ⟨n, hn, hlt⟩ => ⟨n, hn, o.trans hlt hwδ⟩
  let ps : List (L o) := [stageSet o w', stageSet o w, DT, E, R]
  have hps : ∀ z ∈ ps, stageLt o δ z := by
    intro z hz
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, rfl, hwδ⟩
    · exact ⟨_, rfl, o.trans hww' hwδ⟩
    · exact hDTδ
    · exact hEδ
    · exact hRδ
  obtain ⟨Rs, ⟨_, hRs⟩, -⟩ := exists_defines o δ succSetF ps hps
  have key := sat_succSetF em noLast S hs hom hwδ hDT hcode hE hR hDTδ hEδ hRδ
  refine ⟨Rs, fun p => ?_⟩
  rw [hRs p]
  constructor
  · rintro ⟨hpδ, hsat⟩
    exact (key p hpδ).1 hsat
  · rintro ⟨x, y, hx, hy, hpair, hlt⟩
    obtain ⟨p', hpair', hp'δ⟩ := lim_pair o em hδ (up hx) (up hy)
    obtain rfl : p = p' := ext o p p' fun z => (hpair z).trans (hpair' z).symm
    exact ⟨hp'δ, (key p hp'δ).2 ⟨x, y, hx, hy, hpair, hlt⟩⟩

/-- **The limit step of `<_L`**: for a limit `μ`, the union `U` of a set `Q` of sets, each exactly
`<_L` on some `L_w` with `w < μ` and cofinal below `μ`, is exactly `<_L` on `L_μ`. -/
theorem exactLt_union {μ : W} (hμ : o.IsLimit μ) {Q U : L o}
    (hQ : ∀ R, mem o R Q → ∃ w, o.lt w μ ∧ ExactLt w R)
    (hcov : ∀ v, o.lt v μ → ∃ R w, mem o R Q ∧ o.le v w ∧ ExactLt w R)
    (hU : ∀ p, mem o p U ↔ ∃ R, mem o R Q ∧ mem o p R) : ExactLt μ U := by
  have up : ∀ {v v' : W} {z : L o}, o.le v v' → stageLt o v z → stageLt o v' z :=
    fun hvv' ⟨n, hn, hlt⟩ => ⟨n, hn, o.lt_of_lt_of_le hlt hvv'⟩
  intro p
  rw [hU p]
  constructor
  · rintro ⟨R, hRQ, hp⟩
    obtain ⟨w, hwμ, hR⟩ := hQ R hRQ
    obtain ⟨x, y, hx, hy, hpair, hlt⟩ := (hR p).1 hp
    exact ⟨x, y, up (o.le_of_lt hwμ) hx, up (o.le_of_lt hwμ) hy, hpair, hlt⟩
  · rintro ⟨x, y, hx, hy, hpair, hlt⟩
    obtain ⟨v, hvμ, hxv, hyv⟩ := lim_stage2 o hμ hx hy
    obtain ⟨R, w, hRQ, hvw, hR⟩ := hcov v hvμ
    exact ⟨R, hRQ, (hR p).2 ⟨x, y, up hvw hxv, up hvw hyv, hpair, hlt⟩⟩

end L

end Constructible.Hierarchy
