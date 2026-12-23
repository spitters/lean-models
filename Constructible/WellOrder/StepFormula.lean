/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.StepData

/-!
# The successor step of `<_L` as one formula

`ltStepF` over `[R', M', M, R, K, E, ω, 0 … 4]` says: there are `T`, `V`, `DT` such that `T` is
the satisfaction set of `M` (`satStepF`), `V` its set of valuation codes (`valStepF`),
`M' = Def(M)` (`defStepF`), `DT` the set of defining triples of `Def(M)` (`defTripleStepF`), and `R'` is
the successor step of `R` with these data (`succStepF`). In a limit stage `L_δ` above `u + 1` and
above a stage `c > ω` with the codes of formulas in `L_c`, with `M = L_u`, `R` exactly `<_L` on
`L_u`, and `R`, the code set `K` and the code order `E` in `L_δ`, `ltStepF` holds of `(R', M')` iff
`M' = L_{u+1}` and `R'` is exactly `<_L` on `L_{u+1}` (`L.sat_ltStepF`). One direction needs only
`δ > ω` in place of `c` (`L.ltStepF_sound`).

Counterpart: Devlin, *Constructibility*, II.3 (the map `<_α ↦ <_{α+1}` is definable over
limit levels); Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- `satStepF` at `[T, K, V, M, ω, 0 … 4]` under `[DT, V, T, R', M', M, R, K, E, ω, 0 … 4]`. -/
def renLT : Nat → Nat
  | 0 => 2 | 1 => 7 | 2 => 1 | 3 => 5 | j + 4 => j + 9

/-- `valStepF` at `[V, ω, M]` under the same context. -/
def renLV : Nat → Nat
  | 0 => 1 | 1 => 9 | 2 => 5 | j + 3 => j + 15

/-- `defStepF` at `[M', M, T, V, K, ω, 0]` under the same context. -/
def renLD : Nat → Nat
  | 0 => 4 | 1 => 5 | 2 => 2 | 3 => 1 | 4 => 7 | 5 => 9 | 6 => 10 | j + 7 => j + 15

/-- `defTripleStepF` at `[DT, M', M, T, V, K, ω, 0]` under the same context. -/
def renLDT : Nat → Nat
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 2 | 4 => 1 | 5 => 7 | 6 => 9 | 7 => 10 | j + 8 => j + 15

/-- `succStepF` at `[R', M', M, DT, E, R]` under the same context. -/
def renLS : Nat → Nat
  | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 8 | 5 => 6 | j + 6 => j + 15

/-- **The successor step of `<_L` as one formula**, over `[R', M', M, R, K, E, ω, 0 … 4]`. -/
def ltStepF : Form :=
  .ex (.ex (.ex (.and (Form.rename renLT satStepF) (.and (Form.rename renLV valStepF)
    (.and (Form.rename renLD defStepF) (.and (Form.rename renLDT defTripleStepF)
      (Form.rename renLS succStepF)))))))

theorem satStepF_vlt : Form.vlt 10 satStepF = true := by decide
theorem valStepF_vlt : Form.vlt 3 valStepF = true := by decide
theorem defStepF_vlt : Form.vlt 7 defStepF = true := by decide
theorem defTripleStepF_vlt : Form.vlt 8 defTripleStepF = true := by decide
theorem succStepF_vlt : Form.vlt 6 succStepF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- The parameters `[K, E, ω, 0 … 4]` of the recursion of `<_L`. -/
def ltPars (K E : L o) : List (L o) :=
  [K, E, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4]

/-- The meaning of `ltStepF` as a conjunction of the five step formulas. -/
theorem sat_ltStepF_split {D : L o → Prop} (R' M' M R K E : L o) :
    SatR D (mem o) Eq ltStepF ([R', M', M, R] ++ ltPars S K E) ↔
      ∃ T, D T ∧ ∃ V, D V ∧ ∃ DT, D DT ∧
        SatR D (mem o) Eq satStepF [T, K, V, M, omega S, numeral S 0, numeral S 1, numeral S 2,
          numeral S 3, numeral S 4] ∧
        SatR D (mem o) Eq valStepF [V, omega S, M] ∧
        SatR D (mem o) Eq defStepF [M', M, T, V, K, omega S, numeral S 0] ∧
        SatR D (mem o) Eq defTripleStepF [DT, M', M, T, V, K, omega S, numeral S 0] ∧
        SatR D (mem o) Eq succStepF [R', M', M, DT, E, R] := by
  simp only [ltStepF, ltPars, SatR_ex, SatR_and, List.cons_append, List.nil_append]
  refine exists_congr fun T => and_congr Iff.rfl (exists_congr fun V => and_congr Iff.rfl
    (exists_congr fun DT => and_congr Iff.rfl ?_))
  rw [SatR_rename_lt satStepF 10 renLT [T, K, V, M, omega S, numeral S 0, numeral S 1, numeral S 2,
      numeral S 3, numeral S 4]
      (DT :: V :: T :: R' :: M' :: M :: R :: K :: E :: omega S :: numeral S 0 :: numeral S 1 ::
        numeral S 2 :: numeral S 3 :: numeral S 4 :: [])
      satStepF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl),
    SatR_rename_lt valStepF 3 renLV [V, omega S, M]
      (DT :: V :: T :: R' :: M' :: M :: R :: K :: E :: omega S :: numeral S 0 :: numeral S 1 ::
        numeral S 2 :: numeral S 3 :: numeral S 4 :: [])
      valStepF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl),
    SatR_rename_lt defStepF 7 renLD [M', M, T, V, K, omega S, numeral S 0]
      (DT :: V :: T :: R' :: M' :: M :: R :: K :: E :: omega S :: numeral S 0 :: numeral S 1 ::
        numeral S 2 :: numeral S 3 :: numeral S 4 :: [])
      defStepF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl),
    SatR_rename_lt defTripleStepF 8 renLDT [DT, M', M, T, V, K, omega S, numeral S 0]
      (DT :: V :: T :: R' :: M' :: M :: R :: K :: E :: omega S :: numeral S 0 :: numeral S 1 ::
        numeral S 2 :: numeral S 3 :: numeral S 4 :: [])
      defTripleStepF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl),
    SatR_rename_lt succStepF 6 renLS [R', M', M, DT, E, R]
      (DT :: V :: T :: R' :: M' :: M :: R :: K :: E :: omega S :: numeral S 0 :: numeral S 1 ::
        numeral S 2 :: numeral S 3 :: numeral S 4 :: [])
      succStepF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)]

include em noLast in
/-- **The successor step of `<_L` as one formula**: in a limit stage `L_δ` above `u + 1`, with
the codes of formulas in `L_c`, `c < δ`, `c` above `ω`, the code set `K` and the code order `E`
in `L_δ`, and `R ∈ L_δ` exactly `<_L` on `L_u`, `ltStepF` holds of `(R', M')` in `L_δ` iff
`M' = L_{u+1}` and `R'` is exactly `<_L` on `L_{u+1}`. -/
theorem sat_ltStepF {c : W} (hcom : o.lt S.om c)
    (hKc : ∀ ψ d, IsCode S d ψ → stageLt o c d) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {δ u u' : W} (hδ : o.IsLimit δ) (hs : o.IsSucc u u') (hu'δ : o.lt u' δ) (hcδ : o.lt c δ)
    (hKδ : stageLt o δ K) (hEδ : stageLt o δ E) {R : L o} (hR : ExactLt u R)
    (hRδ : stageLt o δ R) {R' M' : L o} (hR'δ : stageLt o δ R') (hM'δ : stageLt o δ M') :
    SatR (stageLt o δ) (mem o) Eq ltStepF ([R', M', stageSet o u, R] ++ ltPars S K E) ↔
      M' = stageSet o u' ∧ ExactLt u' R' := by
  have huδ : o.lt u δ := o.trans hs.1 hu'δ
  have hom : o.lt S.om δ := o.trans hcom hcδ
  have hMδ : stageLt o δ (stageSet o u) := stageSet_stage o huδ
  have hωδ : stageLt o δ (omega S) := ⟨_, rfl, hom⟩
  have hN := numeral_lt (S := S) hom
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o u)) → ∃ s, IsValCode S s v := by
    intro v hv
    obtain ⟨s, hs, _⟩ := exists_valCode em S hδ hom v (fun x hx => trans_stage o hMδ (hv x hx))
    exact ⟨s, hs⟩
  have hRr : ∀ x y, stageLt o u x → stageLt o u y → (Rel o R x y ↔ lt o x y) :=
    fun x y hx hy => exactLt_rel em noLast hR hx hy
  have hDu : ∀ y, mem o y (stageSet o u') ↔ DefMem (stageSet o u) y := stageSet_succ o hs
  have hdef : ∀ y, DefMem (stageSet o u) y → stageLt o δ y :=
    fun y hy => htr _ y (stageSet_stage o hu'δ) ((hDu y).2 hy)
  rw [sat_ltStepF_split]
  constructor
  · rintro ⟨T, hTδ, V, hVδ, DT, hDTδ, hsT, hsV, hsD, hsDT, hsS⟩
    have hV := (sat_valStepF em noLast S hδ hom hVδ hMδ).1 hsV
    have hT := (sat_satStepF em noLast S hδ hom hK hV hTδ hKδ hVδ hMδ).1 hsT
    have hTr := satExact_rel em noLast S hT
    have hD := (sat_defStepF em noLast S hTr hV hcode hK (D := M') (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hM'δ
      · exact hMδ
      · exact hTδ
      · exact hVδ
      · exact hKδ
      · exact hωδ
      · exact hN 0) hdef).1 hsD
    obtain rfl : M' = stageSet o u' := ext o _ _ fun y => (hD y).trans (hDu y).symm
    have hDT := (sat_defTripleStepF em noLast S hδ hTr hV hcode hK hD (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hDTδ
      · exact hM'δ
      · exact hMδ
      · exact hTδ
      · exact hVδ
      · exact hKδ
      · exact hωδ
      · exact hN 0)).1 hsDT
    exact ⟨rfl, (sat_succStepF em noLast S hs hδ hom hu'δ hDT hcode hE hRr hDTδ hEδ hRδ hR'δ).1 hsS⟩
  · rintro ⟨rfl, hR'⟩
    obtain ⟨T, V, DT, hT, hV, hDT, hTδ, hVδ, hDTδ⟩ :=
      exists_isDefTripleSet_lim em noLast S hcom hKc hK hδ hs hu'δ hcδ hKδ
    have hTr := satExact_rel em noLast S hT
    refine ⟨T, hTδ, V, hVδ, DT, hDTδ,
      (sat_satStepF em noLast S hδ hom hK hV hTδ hKδ hVδ hMδ).2 hT,
      (sat_valStepF em noLast S hδ hom hVδ hMδ).2 hV,
      (sat_defStepF em noLast S hTr hV hcode hK (D := stageSet o u') (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hM'δ
        · exact hMδ
        · exact hTδ
        · exact hVδ
        · exact hKδ
        · exact hωδ
        · exact hN 0) hdef).2 hDu,
      (sat_defTripleStepF em noLast S hδ hTr hV hcode hK hDu (by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hDTδ
        · exact hM'δ
        · exact hMδ
        · exact hTδ
        · exact hVδ
        · exact hKδ
        · exact hωδ
        · exact hN 0)).2 hDT,
      (sat_succStepF em noLast S hs hδ hom hu'δ hDT hcode hE hRr hDTδ hEδ hRδ hR'δ).2 hR'⟩

include em noLast in
/-- **Soundness of `ltStepF`**: in a limit stage `L_δ` above `ω` and `u + 1` holding the
parameters, with `K` the code set, `E` the code order and `R` exactly `<_L` on `L_u`, if
`ltStepF` holds of `(R', M')` then `M' = L_{u+1}` and `R'` is exactly `<_L` on `L_{u+1}`. -/
theorem ltStepF_sound {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {δ u u' : W} (hδ : o.IsLimit δ) (hom : o.lt S.om δ) (hs : o.IsSucc u u') (hu'δ : o.lt u' δ)
    (hKδ : stageLt o δ K) (hEδ : stageLt o δ E) {R : L o} (hR : ExactLt u R)
    (hRδ : stageLt o δ R) {R' M' : L o} (hR'δ : stageLt o δ R') (hM'δ : stageLt o δ M')
    (h : SatR (stageLt o δ) (mem o) Eq ltStepF ([R', M', stageSet o u, R] ++ ltPars S K E)) :
    M' = stageSet o u' ∧ ExactLt u' R' := by
  have huδ : o.lt u δ := o.trans hs.1 hu'δ
  have hMδ : stageLt o δ (stageSet o u) := stageSet_stage o huδ
  have hωδ : stageLt o δ (omega S) := ⟨_, rfl, hom⟩
  have hN := numeral_lt (S := S) hom
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o u)) → ∃ s, IsValCode S s v := by
    intro v hv
    obtain ⟨s, hs, _⟩ := exists_valCode em S hδ hom v (fun x hx => trans_stage o hMδ (hv x hx))
    exact ⟨s, hs⟩
  have hRr : ∀ x y, stageLt o u x → stageLt o u y → (Rel o R x y ↔ lt o x y) :=
    fun x y hx hy => exactLt_rel em noLast hR hx hy
  have hDu : ∀ y, mem o y (stageSet o u') ↔ DefMem (stageSet o u) y := stageSet_succ o hs
  have hdef : ∀ y, DefMem (stageSet o u) y → stageLt o δ y :=
    fun y hy => htr _ y (stageSet_stage o hu'δ) ((hDu y).2 hy)
  rw [sat_ltStepF_split] at h
  obtain ⟨T, hTδ, V, hVδ, DT, hDTδ, hsT, hsV, hsD, hsDT, hsS⟩ := h
  have hV := (sat_valStepF em noLast S hδ hom hVδ hMδ).1 hsV
  have hT := (sat_satStepF em noLast S hδ hom hK hV hTδ hKδ hVδ hMδ).1 hsT
  have hTr := satExact_rel em noLast S hT
  have hD := (sat_defStepF em noLast S hTr hV hcode hK (D := M') (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hM'δ
    · exact hMδ
    · exact hTδ
    · exact hVδ
    · exact hKδ
    · exact hωδ
    · exact hN 0) hdef).1 hsD
  obtain rfl : M' = stageSet o u' := ext o _ _ fun y => (hD y).trans (hDu y).symm
  have hDT := (sat_defTripleStepF em noLast S hδ hTr hV hcode hK hD (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDTδ
    · exact hM'δ
    · exact hMδ
    · exact hTδ
    · exact hVδ
    · exact hKδ
    · exact hωδ
    · exact hN 0)).1 hsDT
  exact ⟨rfl, (sat_succStepF em noLast S hs hδ hom hu'δ hDT hcode hE hRr hDTδ hEδ hRδ hR'δ).1 hsS⟩

end L

end Constructible.Hierarchy
