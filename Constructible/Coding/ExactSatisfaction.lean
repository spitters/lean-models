/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.SuccessorStep

/-!
# Exact satisfaction sets

The recursion of `<_L` along the stages is expressed by one formula. For this, the data of the
successor step (`L.exists_exactLt_succ`) must be unique, so that replacement collects them.

The satisfaction set of `M` with no other members (`L.SatExact`) is unique (`L.satExact_unique`)
and exists for `M` in a limit stage above `ω` (`L.exists_satExact`, by separation from the set of
`L.exists_satSet_rel`). Likewise the set of defining triples is unique (`L.isDefTripleSet_unique`), and it
exists when the limit stages are unbounded (`L.exists_isDefTripleSet`).

The following are formulas:

* "`R'` is the successor step of `R`": `succStepF`, `L.sat_succStepF`;
* "`DT` is the triple set of `M`": `defTripleStepF`, `L.sat_defTripleStepF`;
* "`V` is the set of valuation codes over `M`": `valStepF`, `L.sat_valStepF`;
* "`D = Def(M)`": `defStepF`, `L.exists_defStepF`; for any satisfaction data, `L.sat_defStepF`;
* "`T` is the satisfaction set of `M`": `satStepF`, `L.sat_satStepF`;
* "`K` is the set of formula codes": `codeStepF`, `L.sat_codeStepF`.

Counterpart: Devlin, *Constructibility*, I.9 and II.2 (the satisfaction relation of `L_α` as a
set); Jech, *Set Theory*, Lemma 13.14.
-/

namespace Constructible.Hierarchy

universe u

/-- Over `[p, T, K, V]`: `p ∈ T` and `p = (d, s)` with `d ∈ K` and `s ∈ V`. -/
def satExF : Form :=
  .and (.mem 0 1) (.ex (.ex (.and (.mem 1 4) (.and (.mem 0 5) (Form.fPair 2 1 0)))))

/-- `succSetF` at `[p, M', M, DT, E, R]` under `[p, R', M', M, DT, E, R]`. -/
def renSt : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | j + 6 => j + 7

/-- Over `[R', M', M, DT, E, R]`: the members of `R'` are those of `succSetF`, so `R'` is the
successor step of `R`. -/
def succStepF : Form := .all (.iff (.mem 0 1) (Form.rename renSt succSetF))

theorem succSetF_vlt : Form.vlt 6 succSetF = true := by decide

/-- `defTripleF` at `[p, D, M, T, V, K, ω, 0]` under `[p, DT, D, M, T, V, K, ω, 0]`. -/
def renDS : Nat → Nat
  | 0 => 0 | j + 1 => j + 2

/-- Over `[DT, D, M, T, V, K, ω, 0]`: the members of `DT` are those of `defTripleF`. -/
def defTripleStepF : Form := .all (.iff (.mem 0 1) (Form.rename renDS defTripleF))

theorem defTripleF_vlt : Form.vlt 8 defTripleF = true := by decide

/-- `valF` at `[s, ω, M]` under `[s, V, ω, M]`. -/
def renVS : Nat → Nat
  | 0 => 0 | j + 1 => j + 2

/-- Over `[V, ω, M]`: the members of `V` are the valuation codes over `M`. -/
def valStepF : Form := .all (.iff (.mem 0 1) (Form.rename renVS L.valF))

theorem valF_vlt : Form.vlt 3 L.valF = true := by decide

/-- `defF` at `[y, M, T, V, K, ω, 0]` under `[y, D, M, T, V, K, ω, 0]`. -/
def renDF : Nat → Nat
  | 0 => 0 | j + 1 => j + 2

/-- Over `[D, M, T, V, K, ω, 0]`: the members of `D` are those of `defF`. -/
def defStepF : Form := .all (.iff (.mem 0 1) (Form.rename renDF L.defF))

/-- `satT` at `[p, V, M, ω, 0 … 4]` under `[p, T, K, V, M, ω, 0 … 4]`. -/
def renTS : Nat → Nat
  | 0 => 0 | k + 1 => k + 3

/-- `[p, K, V]` under `[p, T, K, V, M, ω, 0 … 4]`. -/
def renKV : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 3 | j + 3 => j + 11

/-- Over `[p, K, V]`: `p = (d, s)` with `d ∈ K` and `s ∈ V`. -/
def pairKVF : Form := Form.bex 1 (Form.bex 3 (Form.fPair 2 1 0))

/-- Over `[T, K, V, M, ω, 0 … 4]`: the members of `T` are the pairs `(d, s)`, `d ∈ K`, `s ∈ V`,
of some correct relation (`satT`). -/
def satStepF : Form :=
  .all (.iff (.mem 0 1) (.and (Form.rename renTS L.satT) (Form.rename renKV pairKVF)))

theorem satT_vlt : Form.vlt 9 L.satT = true := by decide
theorem pairKVF_vlt : Form.vlt 3 pairKVF = true := by decide

/-- `codeF` at `[c, ω, 0 … 4]` under `[c, K, ω, 0 … 4]`. -/
def renCK : Nat → Nat
  | 0 => 0 | j + 1 => j + 2

/-- Over `[K, ω, 0 … 4]`: the members of `K` are the formula codes. -/
def codeStepF : Form := .all (.iff (.mem 0 1) (Form.rename renCK L.codeF))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `T` is exactly the satisfaction set of `(M, ∈)`: its members are the pairs `(⌜ψ⌝, s)` of a
formula code and a valuation code over `M` with `(M, ∈) ⊨ ψ[s]`. -/
def SatExact (M T : L o) : Prop :=
  ∀ p, mem o p T ↔ ∃ ψ d s v, IsCode S d ψ ∧ IsValCode S s v ∧ (∀ x ∈ v, mem o x M) ∧
    IsPair o p d s ∧ SatIn o M ψ v

/-- **The exact satisfaction set is unique.** -/
theorem satExact_unique {M T T' : L o} (h : SatExact S M T) (h' : SatExact S M T') : T = T' :=
  ext o T T' fun p => (h p).trans (h' p).symm

include em noLast in
/-- **The exact satisfaction set exists** for `M` in a limit stage above `ω`. -/
theorem exists_satExact {w w₂ : W} (hw : o.IsLimit w) (hw₂ : o.IsLimit w₂) (hww₂ : o.lt w w₂)
    (hom : o.lt S.om w) {M : L o} (hM : stageLt o w M) : ∃ T : L o, SatExact S M T := by
  obtain ⟨T, hT, hTst⟩ := exists_satSet_rel em noLast S hw hw₂ hww₂ hom hM
  obtain ⟨V, hV, hVst⟩ := exists_valSet em noLast S hw hom hM
  obtain ⟨K, hK, hKst⟩ := exists_codeSet em noLast S hw hom
  obtain ⟨δ, h2δ⟩ := noLast w₂
  have hTδ := hTst δ h2δ
  have hVδ := hVst δ (o.trans hww₂ h2δ)
  have hKδ := hKst δ (o.trans hww₂ h2δ)
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hps : ∀ z ∈ [T, K, V], stageLt o δ z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hTδ
    · exact hKδ
    · exact hVδ
  obtain ⟨T', ⟨_, hT'⟩, -⟩ := exists_defines o δ satExF [T, K, V] hps
  have pairD : ∀ {p a b : L o}, stageLt o δ p → IsPair o p a b → stageLt o δ a ∧ stageLt o δ b := by
    intro p a b hp hpair
    obtain ⟨sg, hsg⟩ := exists_single o em noLast a
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg a (htr p sg hp hsp) ((hsg a).2 rfl), htr u b (htr p u hp hu) hbu⟩
  refine ⟨T', fun p => ?_⟩
  rw [hT' p, satExF, SatR_and, SatR_mem_at rfl rfl, SatR_ex]
  constructor
  · rintro ⟨hpδ, hpT, d, hdδ, h⟩
    rw [SatR_ex] at h
    obtain ⟨s, hsδ, h⟩ := h
    have h6 : ∀ z ∈ [s, d, p, T, K, V], stageLt o δ z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsδ
      · exact hdδ
      · exact hpδ
      · exact hTδ
      · exact hKδ
      · exact hVδ
    rw [SatR_and, SatR_and, SatR_mem_at rfl rfl, SatR_mem_at rfl rfl,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h6,
      sat_fPair o em noLast rfl rfl rfl] at h
    obtain ⟨hdK, hsV, hpair⟩ := h
    obtain ⟨ψ, hψ⟩ := (hK d).1 hdK
    obtain ⟨v, hvM, hsv⟩ := (hV s).1 hsV
    exact ⟨ψ, d, s, v, hψ, hsv, hvM, hpair, (hT ψ d s v hψ hsv hvM).1 ⟨p, hpT, hpair⟩⟩
  · rintro ⟨ψ, d, s, v, hψ, hsv, hvM, hpair, hsat⟩
    obtain ⟨p', hp'T, hpair'⟩ := (hT ψ d s v hψ hsv hvM).2 hsat
    obtain rfl : p = p' := ext o p p' fun z => (hpair z).trans (hpair' z).symm
    have hpδ := htr T p hTδ hp'T
    obtain ⟨hdδ, hsδ⟩ := pairD hpδ hpair
    refine ⟨hpδ, hp'T, d, hdδ, ?_⟩
    rw [SatR_ex]
    refine ⟨s, hsδ, ?_⟩
    have h6 : ∀ z ∈ [s, d, p, T, K, V], stageLt o δ z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsδ
      · exact hdδ
      · exact hpδ
      · exact hTδ
      · exact hKδ
      · exact hVδ
    rw [SatR_and, SatR_and, SatR_mem_at rfl rfl, SatR_mem_at rfl rfl,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 2 1 0) _ h6,
      sat_fPair o em noLast rfl rfl rfl]
    exact ⟨(hK d).2 ⟨ψ, hψ⟩, (hV s).2 ⟨v, hvM, hsv⟩, hpair⟩

/-- The defining triples of `Def(M)` (the members of `L.exists_defTripleSet`). -/
def IsDefTripleSet (M DT : L o) : Prop :=
  ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
    IsValCode S a av ∧ (∀ y ∈ av, mem o y M) ∧
      ∀ z, mem o z x ↔ mem o z M ∧ SatIn o M φ (z :: av)

/-- **The triple set is unique.** -/
theorem isDefTripleSet_unique {M DT DT' : L o} (h : IsDefTripleSet S M DT) (h' : IsDefTripleSet S M DT') : DT = DT' :=
  ext o DT DT' fun p => (h p).trans (h' p).symm

include em noLast in
/-- **The triple set exists** for `M` in a limit stage above `ω`, when limits are unbounded. -/
theorem exists_isDefTripleSet (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) {w : W} (hw : o.IsLimit w)
    (hom : o.lt S.om w) {M : L o} (hM : stageLt o w M) : ∃ DT : L o, IsDefTripleSet S M DT := by
  obtain ⟨w₂, hw₂, h12, -⟩ := exists_limit_above hlim w []
  obtain ⟨w₃, h23⟩ := noLast w₂
  obtain ⟨T, hT, -⟩ := exists_satSet_rel em noLast S hw hw₂ h12 hom hM
  obtain ⟨V, hV, -⟩ := exists_valSet em noLast S hw hom hM
  obtain ⟨K, hK, -⟩ := exists_codeSet em noLast S hw hom
  obtain ⟨-, -, -, D, hD, -⟩ := exists_defSet em noLast S hw hw₂ h12 h23 hom hM
  have hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v := by
    intro v hv
    obtain ⟨s, hs, _⟩ := exists_valCode em S hw hom v (fun x hx => trans_stage o hM (hv x hx))
    exact ⟨s, hs⟩
  exact exists_defTripleSet em noLast S hT hV hcode hK hD

include em noLast in
/-- **"`R'` is the successor step of `R`" as a formula**: in a limit stage `L_δ` above `ω` and
`w + 1` holding the data, `succStepF` holds of `R'` iff `R'` is exactly `<_L` on `L_{w+1}`. -/
theorem sat_succStepF {w w' δ : W} (hs : o.IsSucc w w') (hδ : o.IsLimit δ)
    (hom : o.lt S.om δ) (hwδ : o.lt w' δ) {DT E R R' : L o}
    (hDT : ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y (stageSet o w)) ∧
        ∀ z, mem o z x ↔ mem o z (stageSet o w) ∧ SatIn o (stageSet o w) φ (z :: av))
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o w)) → ∃ s, IsValCode S s v)
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hR : ∀ x y, stageLt o w x → stageLt o w y → (Rel o R x y ↔ lt o x y))
    (hDTδ : stageLt o δ DT) (hEδ : stageLt o δ E) (hRδ : stageLt o δ R)
    (hR'δ : stageLt o δ R') :
    SatR (stageLt o δ) (mem o) Eq succStepF [R', stageSet o w', stageSet o w, DT, E, R] ↔
      ExactLt w' R' := by
  have key := sat_succSetF em noLast S hs hom hwδ hDT hcode hE hR hDTδ hEδ hRδ
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have up : ∀ {z : L o}, stageLt o w' z → stageLt o δ z := fun ⟨n, hn, hlt⟩ => ⟨n, hn, o.trans hlt hwδ⟩
  have step : ∀ p, stageLt o δ p → (SatR (stageLt o δ) (mem o) Eq
      (.iff (.mem 0 1) (Form.rename renSt succSetF))
      (p :: [R', stageSet o w', stageSet o w, DT, E, R]) ↔
      (mem o p R' ↔ ∃ x y, stageLt o w' x ∧ stageLt o w' y ∧ IsPair o p x y ∧ lt o x y)) := by
    intro p hp
    rw [SatR_iff em, SatR_mem_at rfl rfl,
      SatR_rename_lt succSetF 6 renSt [p, stageSet o w', stageSet o w, DT, E, R] _ succSetF_vlt
        (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
      key p hp]
  rw [succStepF, SatR_all em]
  constructor
  · intro h p
    constructor
    · intro hp
      have hpδ := htr R' p hR'δ hp
      exact ((step p hpδ).1 (h p hpδ)).1 hp
    · rintro ⟨x, y, hx, hy, hpair, hlt⟩
      obtain ⟨p', hpair', hp'δ⟩ := lim_pair o em hδ (up hx) (up hy)
      obtain rfl : p = p' := ext o p p' fun z => (hpair z).trans (hpair' z).symm
      exact ((step p hp'δ).1 (h p hp'δ)).2 ⟨x, y, hx, hy, hpair, hlt⟩
  · intro hex p hpδ
    exact (step p hpδ).2 (hex p)

include em noLast in
/-- **"`DT` is the triple set of `M`" as a formula**: in a limit stage holding the parameters,
with the satisfaction relation `T`, the valuations `V`, the codes `K` and `D = Def(M)`,
`defTripleStepF` holds of `DT` iff `DT` is the exact triple set of `M` (`L.IsDefTripleSet`). -/
theorem sat_defTripleStepF {δ : W} (hδ : o.IsLimit δ) {M T V K D DT : L o}
    (hT : ∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v))
    (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v)
    (hK : ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ) (hD : ∀ y, mem o y D ↔ DefMem M y)
    (hctx : ∀ z ∈ [DT, D, M, T, V, K, omega S, numeral S 0], stageLt o δ z) :
    SatR (stageLt o δ) (mem o) Eq defTripleStepF [DT, D, M, T, V, K, omega S, numeral S 0] ↔
      IsDefTripleSet S M DT := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have step : ∀ p, stageLt o δ p → (SatR (stageLt o δ) (mem o) Eq
      (.iff (.mem 0 1) (Form.rename renDS defTripleF)) (p :: [DT, D, M, T, V, K, omega S, numeral S 0]) ↔
      (mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
        IsValCode S a av ∧ (∀ y ∈ av, mem o y M) ∧
          ∀ z, mem o z x ↔ mem o z M ∧ SatIn o M φ (z :: av))) := by
    intro p hp
    have h8 : ∀ z ∈ [p, D, M, T, V, K, omega S, numeral S 0], stageLt o δ z := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hp
      · exact hctx z (List.mem_cons_of_mem _ hz)
    rw [SatR_iff em, SatR_mem_at rfl rfl,
      SatR_rename_lt defTripleF 8 renDS [p, D, M, T, V, K, omega S, numeral S 0] _ defTripleF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl),
      SatR_delta0_absolute _ (mem o) htr delta0_defTripleF _ h8, sat_defTripleF_iff em noLast S hT hV hcode hK hD p]
  have hDTδ : stageLt o δ DT := hctx DT (by simp)
  have hDδ : stageLt o δ D := hctx D (by simp)
  have hKδ : stageLt o δ K := hctx K (by simp)
  have hVδ : stageLt o δ V := hctx V (by simp)
  rw [defTripleStepF, SatR_all em]
  constructor
  · intro h p
    rcases em (stageLt o δ p) with hpδ | hpδ
    · exact (step p hpδ).1 (h p hpδ)
    · constructor
      · intro hp
        exact absurd (htr DT p hDTδ hp) hpδ
      · rintro ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩
        have hxδ := htr D x hDδ ((hD x).2 ⟨φ, av, hav, hx⟩)
        have hcδ := htr K c hKδ ((hK c).2 ⟨φ, hφ⟩)
        have haδ := htr V a hVδ ((hV a).2 ⟨av, hav, ha⟩)
        obtain ⟨q', hq', hq'δ⟩ := lim_pair o em hδ hxδ hcδ
        obtain rfl : q = q' := ext o q q' fun z => (hq z).trans (hq' z).symm
        obtain ⟨p', hp', hp'δ⟩ := lim_pair o em hδ hq'δ haδ
        obtain rfl : p = p' := ext o p p' fun z => (hp z).trans (hp' z).symm
        exact absurd hp'δ hpδ
  · intro hex p hpδ
    exact (step p hpδ).2 (hex p)

include em noLast in
/-- The meaning of `valF`: the valuation codes of lists over `A`. -/
theorem sat_valF_iff (s A : L o) :
    SatR (fun _ => True) (mem o) Eq valF [s, omega S, A] ↔
      ∃ v : List (L o), (∀ x ∈ v, mem o x A) ∧ IsValCode S s v := by
  have sem : SatR (fun _ => True) (mem o) Eq valF [s, omega S, A] ↔
      ∃ k, IsFun o s (numeral S k) A := by
    rw [valF, SatR_bex (y := omega S) rfl]
    constructor
    · rintro ⟨n, _, hn, h⟩
      rw [SatR_rename Form.fFun valRen [s, n, A] (n :: [s, omega S, A]) (fun j => by
        match j with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => rfl), sat_fFun o em noLast] at h
      obtain ⟨k, rfl⟩ := (mem_omega S em n).1 hn
      exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      refine ⟨numeral S k, trivial, (mem_omega S em _).2 ⟨k, rfl⟩, ?_⟩
      rw [SatR_rename Form.fFun valRen [s, numeral S k, A] (numeral S k :: [s, omega S, A]) (fun j => by
        match j with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => rfl), sat_fFun o em noLast]
      exact h
  rw [sem]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨v, _, hvA, hcode⟩ := isFun_valCode em noLast S hk
    exact ⟨v, hvA, hcode⟩
  · rintro ⟨v, hvA, hcode⟩
    exact ⟨v.length, valCode_isFun em noLast S hcode hvA⟩

include em noLast in
/-- **"`V` is the set of valuation codes over `M`" as a formula**, in a limit stage above `ω`
holding `V` and `M`. -/
theorem sat_valStepF {δ : W} (hδ : o.IsLimit δ) (hom : o.lt S.om δ) {V M : L o}
    (hVδ : stageLt o δ V) (hMδ : stageLt o δ M) :
    SatR (stageLt o δ) (mem o) Eq valStepF [V, omega S, M] ↔
      ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hωδ : stageLt o δ (omega S) := ⟨_, rfl, hom⟩
  have step : ∀ s, stageLt o δ s → (SatR (stageLt o δ) (mem o) Eq
      (.iff (.mem 0 1) (Form.rename renVS valF)) (s :: [V, omega S, M]) ↔
      (mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)) := by
    intro s hs
    have h3 : ∀ z ∈ [s, omega S, M], stageLt o δ z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hs
      · exact hωδ
      · exact hMδ
    rw [SatR_iff em, SatR_mem_at rfl rfl,
      SatR_rename_lt valF 3 renVS [s, omega S, M] _ valF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl),
      SatR_delta0_absolute _ (mem o) htr delta0_valF _ h3, sat_valF_iff em noLast S]
  rw [valStepF, SatR_all em]
  constructor
  · intro h s
    rcases em (stageLt o δ s) with hsδ | hsδ
    · exact (step s hsδ).1 (h s hsδ)
    · constructor
      · intro hs
        exact absurd (htr V s hVδ hs) hsδ
      · rintro ⟨v, hvM, hcode⟩
        obtain ⟨s₀, hs₀, hs₀δ⟩ := exists_valCode em S hδ hom v
          (fun x hx => htr M x hMδ (hvM x hx))
        exact absurd ((valCode_unique S hs₀ hcode) ▸ hs₀δ) hsδ
  · intro hex s hsδ
    exact (step s hsδ).2 (hex s)

include em noLast in
/-- **"`D = Def(M)`" as a formula**: for `M` in a limit stage above `ω`, there are parameters
`T`, `V`, `K` such that in every stage `L_δ` holding them, `M`, `D` and the members of `Def(M)`,
`defStepF` holds of `D` iff `D = Def(M)`. -/
theorem exists_defStepF {w w₂ w₃ : W} (hw : o.IsLimit w) (hw₂ : o.IsLimit w₂) (hww₂ : o.lt w w₂)
    (hw₂₃ : o.lt w₂ w₃) (hom : o.lt S.om w) {M : L o} (hM : stageLt o w M) :
    ∃ T V K : L o, ∀ (δ : W) (D : L o),
      (∀ z ∈ [D, M, T, V, K, omega S, numeral S 0], stageLt o δ z) →
      (∀ y, DefMem M y → stageLt o δ y) →
      (SatR (stageLt o δ) (mem o) Eq defStepF [D, M, T, V, K, omega S, numeral S 0] ↔
        ∀ y, mem o y D ↔ DefMem M y) := by
  obtain ⟨T, V, K, -, -, habs⟩ := exists_defSet em noLast S hw hw₂ hww₂ hw₂₃ hom hM
  refine ⟨T, V, K, fun δ D hctx hdef => ?_⟩
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have g : ∀ z, z ∈ [D, M, T, V, K, omega S, numeral S 0] → stageLt o δ z := hctx
  have step : ∀ y, stageLt o δ y → (SatR (stageLt o δ) (mem o) Eq
      (.iff (.mem 0 1) (Form.rename renDF L.defF)) (y :: [D, M, T, V, K, omega S, numeral S 0]) ↔
      (mem o y D ↔ DefMem M y)) := by
    intro y hy
    rw [SatR_iff em, SatR_mem_at rfl rfl,
      SatR_rename_lt L.defF 7 renDF [y, M, T, V, K, omega S, numeral S 0] _ defF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl),
      habs (stageLt o δ) htr (g M (by simp)) (g T (by simp)) (g V (by simp)) (g K (by simp))
        (g _ (by simp)) (g _ (by simp)) y hy]
  have hDδ : stageLt o δ D := g D (by simp)
  rw [defStepF, SatR_all em]
  constructor
  · intro h y
    rcases em (stageLt o δ y) with hyδ | hyδ
    · exact (step y hyδ).1 (h y hyδ)
    · exact ⟨fun hy => absurd (htr D y hDδ hy) hyδ, fun hy => absurd (hdef y hy) hyδ⟩
  · intro hex y hyδ
    exact (step y hyδ).2 (hex y)

include em noLast in
/-- **"`T` is the satisfaction set of `M`" as a formula**: in a limit stage `L_δ` above `ω`
holding `T`, `K` (the formula codes), `V` (the valuation codes over `M`) and `M`, `satStepF`
holds of `T` iff `T` is the exact satisfaction set of `M` (`L.SatExact`). -/
theorem sat_satStepF {δ : W} (hδ : o.IsLimit δ) (hom : o.lt S.om δ) {T K V M : L o}
    (hK : ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ)
    (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (hTδ : stageLt o δ T) (hKδ : stageLt o δ K) (hVδ : stageLt o δ V) (hMδ : stageLt o δ M) :
    SatR (stageLt o δ) (mem o) Eq satStepF [T, K, V, M, omega S, numeral S 0, numeral S 1, numeral S 2,
      numeral S 3, numeral S 4] ↔ SatExact S M T := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hωδ : stageLt o δ (omega S) := ⟨_, rfl, hom⟩
  have hN := numeral_lt (S := S) hom
  have hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v := by
    intro v hv
    obtain ⟨s, hs, _⟩ := exists_valCode em S hδ hom v (fun x hx => htr M x hMδ (hv x hx))
    exact ⟨s, hs⟩
  let ps : List (L o) := [V, M, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4]
  have hps : ∀ x ∈ ps, stageLt o δ x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hVδ
    · exact hMδ
    · exact hωδ
    all_goals exact hN _
  have hR := reflects_delta0 o delta0_satG δ
  -- the meaning of the matrix at `p`
  have mat : ∀ p, stageLt o δ p → (SatR (stageLt o δ) (mem o) Eq
      (.and (Form.rename renTS L.satT) (Form.rename renKV pairKVF))
      (p :: [T, K, V, M, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4]) ↔
      ∃ ψ d s v, IsCode S d ψ ∧ IsValCode S s v ∧ (∀ x ∈ v, mem o x M) ∧ IsPair o p d s ∧
        SatIn o M ψ v) := by
    intro p hp
    have hp3 : ∀ z ∈ [p, K, V], stageLt o δ z := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hp
      · exact hKδ
      · exact hVδ
    rw [SatR_and,
      SatR_rename_lt L.satT 9 renTS (p :: ps) _ satT_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl),
      SatR_rename_lt pairKVF 3 renKV [p, K, V] _ pairKVF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl),
      SatR_delta0_absolute _ (mem o) htr (φ := pairKVF)
        (Form.delta0_bex (Form.delta0_bex (Form.delta0_fPair 2 1 0))) _ hp3]
    have hkv : SatR (fun _ => True) (mem o) Eq pairKVF [p, K, V] ↔
        ∃ d, mem o d K ∧ ∃ s, mem o s V ∧ IsPair o p d s := by
      rw [pairKVF, SatR_bex (y := K) rfl]
      refine exists_congr fun d => ?_
      simp only [true_and]
      refine and_congr Iff.rfl ?_
      rw [SatR_bex (y := V) rfl]
      refine exists_congr fun s => ?_
      simp only [true_and]
      exact and_congr Iff.rfl (sat_fPair o em noLast rfl rfl rfl)
    have hsatT : SatR (stageLt o δ) (mem o) Eq L.satT (p :: ps) ↔
        ∃ C, stageLt o δ C ∧ ∃ t, stageLt o δ t ∧
          CorrectSem t C V M (omega S) (numeral S 0) (numeral S 1) (numeral S 2) (numeral S 3) (numeral S 4) ∧
            ∃ d, mem o d C ∧ ∃ s, mem o s V ∧ IsPair o p d s ∧ Rel o t d s := by
      simp only [L.satT, SatR_ex]
      refine exists_congr fun C => and_congr_right fun hC => exists_congr fun t =>
        and_congr_right fun ht => ?_
      have hval : ∀ x ∈ t :: C :: p :: ps, stageLt o δ x := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact ht
        · exact hC
        · exact hp
        · exact hps x hx
      rw [hR _ hval]
      exact sat_satG em noLast S t C p V M
    rw [hsatT, hkv]
    constructor
    · rintro ⟨⟨C, _, t, _, hc, d', hd'C, s', _, hpds', hrel⟩, d, hdK, s, hsV, hpds⟩
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpds hpds'
      obtain ⟨ψ, hψ⟩ := (hK d).1 hdK
      obtain ⟨v, hvM, hsv⟩ := (hV s).1 hsV
      exact ⟨ψ, d, s, v, hψ, hsv, hvM, hpds,
        (correct_sound em noLast S hV hcode hc ψ d hψ hd'C s v hsv hvM).1 hrel⟩
    · rintro ⟨ψ, d, s, v, hψ, hsv, hvM, hpds, hsat⟩
      obtain ⟨t, C, hinv, htδ, hCδ, hdC⟩ :=
        exists_exact em noLast S hV hcode hδ hom hMδ hVδ ψ d hψ
      have hc := isExactOn_correct em noLast S hV hcode hinv
      have hrel := (correct_sound em noLast S hV hcode hc ψ d hψ hdC s v hsv hvM).2 hsat
      have hsV : mem o s V := (hV s).2 ⟨v, hvM, hsv⟩
      exact ⟨⟨C, hCδ, t, htδ, hc, d, hdC, s, hsV, hpds, hrel⟩, d, (hK d).2 ⟨ψ, hψ⟩, s, hsV,
        hpds⟩
  rw [satStepF, SatR_all em]
  constructor
  · intro h p
    rcases em (stageLt o δ p) with hpδ | hpδ
    · exact (SatR_iff em _ _ _).1 (h p hpδ) |>.trans (mat p hpδ) |> fun e => by
        rw [SatR_mem_at rfl rfl] at e
        exact e
    · constructor
      · intro hp
        exact absurd (htr T p hTδ hp) hpδ
      · rintro ⟨ψ, d, s, v, hψ, hsv, hvM, hpds, -⟩
        have hdδ := htr K d hKδ ((hK d).2 ⟨ψ, hψ⟩)
        have hsδ := htr V s hVδ ((hV s).2 ⟨v, hvM, hsv⟩)
        obtain ⟨p', hp', hp'δ⟩ := lim_pair o em hδ hdδ hsδ
        obtain rfl : p = p' := ext o p p' fun z => (hpds z).trans (hp' z).symm
        exact absurd hp'δ hpδ
  · intro hex p hpδ
    rw [SatR_iff em, SatR_mem_at rfl rfl, mat p hpδ]
    exact hex p

include em noLast in
/-- **"`D = Def(M)`" as a formula, for any `T`, `V`, `K`** with the properties of the
satisfaction relation, the valuations and the codes of `M` (so `L.sat_satStepF`,
`L.sat_valStepF` can supply them): in a stage holding the parameters and the members of `Def(M)`,
`defStepF` holds of `D` iff `D = Def(M)`. -/
theorem sat_defStepF {δ : W} {M T V K D : L o}
    (hT : ∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v))
    (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v)
    (hK : ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ)
    (hctx : ∀ z ∈ [D, M, T, V, K, omega S, numeral S 0], stageLt o δ z)
    (hdef : ∀ y, DefMem M y → stageLt o δ y) :
    SatR (stageLt o δ) (mem o) Eq defStepF [D, M, T, V, K, omega S, numeral S 0] ↔
      ∀ y, mem o y D ↔ DefMem M y := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have step : ∀ y, stageLt o δ y → (SatR (stageLt o δ) (mem o) Eq
      (.iff (.mem 0 1) (Form.rename renDF L.defF)) (y :: [D, M, T, V, K, omega S, numeral S 0]) ↔
      (mem o y D ↔ DefMem M y)) := by
    intro y hy
    have h7 : ∀ z ∈ [y, M, T, V, K, omega S, numeral S 0], stageLt o δ z := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact hctx z (List.mem_cons_of_mem _ hz)
    rw [SatR_iff em, SatR_mem_at rfl rfl,
      SatR_rename_lt L.defF 7 renDF [y, M, T, V, K, omega S, numeral S 0] _ defF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl),
      SatR_delta0_absolute _ (mem o) htr delta0_defF _ h7, sat_defF em noLast,
      defSem_iff em noLast S hT hV hcode hK y]
  have hDδ : stageLt o δ D := hctx D (by simp)
  rw [defStepF, SatR_all em]
  constructor
  · intro h y
    rcases em (stageLt o δ y) with hyδ | hyδ
    · exact (step y hyδ).1 (h y hyδ)
    · exact ⟨fun hy => absurd (htr D y hDδ hy) hyδ, fun hy => absurd (hdef y hy) hyδ⟩
  · intro hex y hyδ
    exact (step y hyδ).2 (hex y)

include em noLast in
/-- **"`K` is the set of formula codes" as a formula**, in a limit stage above `ω` holding `K`. -/
theorem sat_codeStepF {δ : W} (hδ : o.IsLimit δ) (hom : o.lt S.om δ) {K : L o}
    (hKδ : stageLt o δ K) :
    SatR (stageLt o δ) (mem o) Eq codeStepF
      [K, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4] ↔
      ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hN := numeral_lt (S := S) hom
  have hω : stageLt o δ (omega S) := ⟨_, rfl, hom⟩
  have step : ∀ c, stageLt o δ c → (SatR (stageLt o δ) (mem o) Eq
      (.iff (.mem 0 1) (Form.rename renCK L.codeF))
      (c :: [K, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4]) ↔
      (mem o c K ↔ ∃ φ, IsCode S c φ)) := by
    intro c hc
    rw [SatR_iff em, SatR_mem_at rfl rfl,
      SatR_rename_lt L.codeF 7 renCK (c :: [omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3,
        numeral S 4]) _ codeF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | 6, _ => rfl),
      sat_codeF_stage em S noLast hδ hN hω c hc]
  rw [codeStepF, SatR_all em]
  constructor
  · intro h c
    rcases em (stageLt o δ c) with hcδ | hcδ
    · exact (step c hcδ).1 (h c hcδ)
    · exact ⟨fun hc => absurd (htr K c hKδ hc) hcδ,
        fun ⟨φ, hφ⟩ => absurd (code_stage em S hδ hom φ c hφ) hcδ⟩
  · intro hex c hcδ
    exact (step c hcδ).2 (hex c)

/-- **The code set is unique.** -/
theorem codeSet_unique {K K' : L o} (h : ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ)
    (h' : ∀ c, mem o c K' ↔ ∃ φ, IsCode S c φ) : K = K' :=
  ext o K K' fun c => (h c).trans (h' c).symm

/-- **The code order set is unique.** -/
theorem codeOrderSet_unique {E E' : L o}
    (h : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧ Form.lt φ ψ)
    (h' : ∀ p, mem o p E' ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ) : E = E' :=
  ext o E E' fun p => (h p).trans (h' p).symm

/-- **The valuation set is unique.** -/
theorem valSet_unique {M V V' : L o}
    (h : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (h' : ∀ s, mem o s V' ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v) : V = V' :=
  ext o V V' fun s => (h s).trans (h' s).symm

/-- `F` is the sequence of the exact `<_L` sets below `μ`: its members are pairs
`(L_v ∩ Ord, R_v)` with `v < μ` and `R_v` exactly `<_L` on `L_v`, one for every `v < μ`. -/
def IsLtSeq (μ : W) (F : L o) : Prop :=
  (∀ q, mem o q F → ∃ v R, o.lt v μ ∧ IsPair o q (ordL o v) R ∧ ExactLt v R) ∧
    ∀ v, o.lt v μ → ∃ R, Rel o F (ordL o v) R

include em noLast in
/-- **The sequence of the exact `<_L` sets is unique.** -/
theorem isLtSeq_unique {μ : W} {F F' : L o} (h : IsLtSeq μ F) (h' : IsLtSeq μ F') : F = F' := by
  have half : ∀ {F F' : L o}, IsLtSeq μ F → IsLtSeq μ F' → ∀ q, mem o q F → mem o q F' := by
    intro F F' h h' q hq
    obtain ⟨v, R, hvμ, hpair, hR⟩ := h.1 q hq
    obtain ⟨R', q', hq'F, hpair'⟩ := h'.2 v hvμ
    obtain ⟨v', R'', -, hpair'', hR''⟩ := h'.1 q' hq'F
    obtain ⟨hvv, rfl⟩ := pair_inj o em noLast hpair' hpair''
    obtain rfl := ordL_injective o em hvv
    obtain rfl : R = R' := exactLt_unique hR hR''
    obtain rfl : q = q' := ext o q q' fun z => (hpair z).trans (hpair' z).symm
    exact hq'F
  exact ext o F F' fun q => ⟨half h h' q, half h' h q⟩

include em noLast in
/-- **The limit step from the sequence**: at a limit `μ`, the sequence of the exact `<_L` sets
below `μ` yields one at `μ` (`L.exists_exactLt_seq`). -/
theorem exists_exactLt_of_isLtSeq {μ : W} (hμ : o.IsLimit μ) {F : L o} (h : IsLtSeq μ F) :
    ∃ U : L o, ExactLt μ U :=
  exists_exactLt_seq em noLast hμ h.1 h.2

end L

end Constructible.Hierarchy
