/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.StepFormula
import Constructible.WellOrder.Universe.StepData

/-!
# The successor step of the order as one formula, inside a universe

The general form of `Constructible.WellOrder.StepFormula`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. In a limit stage `L_δ` above `u + 1` and above a stage `c > ω` with
the codes of formulas in `L_c`, with `A = L_u`, `R` exactly the order on `L_u`, and `R`, the code set `K` and the code
order `E` in `L_δ`, the formula `ltStepF` of `Constructible.WellOrder.StepFormula` holds of `(R', M')` iff
`M' = L_{u+1}` and `R'` is exactly the order on `L_{u+1}` (`NatStages.sat_ltStepF`). One direction needs only `δ > ω`
in place of `c` (`NatStages.ltStepF_sound`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form ltStepF renLT renLV renLD renLDT renLS satStepF valStepF defStepF defTripleStepF succStepF
  satStepF_vlt valStepF_vlt defStepF_vlt defTripleStepF_vlt succStepF_vlt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages)

/-- The parameters `[K, E, ω, 0 … 4]` of the recursion of the order. -/
def ltPars (K E : S) : List S :=
  [K, E, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]

/-- The meaning of `ltStepF` as a conjunction of the five step formulas. -/
theorem sat_ltStepF_split {D : S → Prop} (R' M' A R K E : S) :
    SatR D M.mem Eq ltStepF ([R', M', A, R] ++ N.ltPars K E) ↔
      J (∃ T, D T ∧ ∃ X, D X ∧ ∃ DT, D DT ∧
        SatR D M.mem Eq satStepF
          [T, K, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ∧
        SatR D M.mem Eq valStepF [X, N.omega, A] ∧
        SatR D M.mem Eq defStepF [M', A, T, X, K, N.omega, N.numeral 0] ∧
        SatR D M.mem Eq defTripleStepF [DT, M', A, T, X, K, N.omega, N.numeral 0] ∧
        SatR D M.mem Eq succStepF [R', M', A, DT, E, R]) := by
  have inner : ∀ T X DT : S,
      SatR D M.mem Eq (.and (Form.rename renLT satStepF) (.and (Form.rename renLV valStepF)
        (.and (Form.rename renLD defStepF) (.and (Form.rename renLDT defTripleStepF)
          (Form.rename renLS succStepF)))))
        (DT :: X :: T :: R' :: M' :: A :: R :: K :: E :: N.omega :: N.numeral 0 :: N.numeral 1 :: N.numeral 2 ::
          N.numeral 3 :: N.numeral 4 :: []) ↔
      (SatR D M.mem Eq satStepF
          [T, K, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ∧
        SatR D M.mem Eq valStepF [X, N.omega, A] ∧
        SatR D M.mem Eq defStepF [M', A, T, X, K, N.omega, N.numeral 0] ∧
        SatR D M.mem Eq defTripleStepF [DT, M', A, T, X, K, N.omega, N.numeral 0] ∧
        SatR D M.mem Eq succStepF [R', M', A, DT, E, R]) := fun T X DT =>
    and_congr
      (SatR_rename_lt satStepF 10 renLT
        [T, K, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] _
        satStepF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
          | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl))
      (and_congr
        (SatR_rename_lt valStepF 3 renLV [X, N.omega, A] _ valStepF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl))
        (and_congr
          (SatR_rename_lt defStepF 7 renLD [M', A, T, X, K, N.omega, N.numeral 0] _ defStepF_vlt (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
            | 6, _ => rfl))
          (and_congr
            (SatR_rename_lt defTripleStepF 8 renLDT [DT, M', A, T, X, K, N.omega, N.numeral 0] _ defTripleStepF_vlt
              (fun i hi => by
                match i, hi with
                | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
                | 6, _ => rfl | 7, _ => rfl))
            (SatR_rename_lt succStepF 6 renLS [R', M', A, DT, E, R] _ succStepF_vlt (fun i hi => by
              match i, hi with
              | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)))))
  constructor
  · intro h
    jobtain ⟨T, hT, h⟩ := h
    jobtain ⟨X, hX, h⟩ := h
    jobtain ⟨DT, hDT, h⟩ := h
    exact ret ⟨T, hT, X, hX, DT, hDT, (inner T X DT).1 h⟩
  · intro h
    jobtain ⟨T, hT, X, hX, DT, hDT, h⟩ := h
    exact ret ⟨T, hT, ret ⟨X, hX, ret ⟨DT, hDT, (inner T X DT).2 h⟩⟩⟩

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **Soundness of `ltStepF`**: in a limit stage `L_δ` above `ω` and `u + 1` holding the parameters, with `K`
the code set, `E` the code order and `R` exactly the order on `L_u`, if `ltStepF` holds of `(R', M')` then
`M' = L_{u+1}` and `R'` is exactly the order on `L_{u+1}`. -/
theorem ltStepF_sound {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {E : S} (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    {δ u u' : V} (hδ : M.o.IsLimit δ) (hom : M.o.lt N.om δ) (hs : M.o.IsSucc u u') (hu'δ : M.o.lt u' δ)
    (hKδ : M.stageLt δ K) (hEδ : M.stageLt δ E) {R : S} (hR : M.ExactLt u R)
    (hRδ : M.stageLt δ R) {R' M' : S} (hR'δ : M.stageLt δ R') (hM'δ : M.stageLt δ M')
    (h : M.Sat δ ltStepF ([R', M', M.stageSet u, R] ++ N.ltPars K E)) :
    M' = M.stageSet u' ∧ M.ExactLt u' R' := by
  have := M.eqS_closed
  have huδ : M.o.lt u δ := M.o.trans hs.1 hu'δ
  have hAδ : M.stageLt δ (M.stageSet u) := M.defineAt_stage huδ _
  have hωδ : M.stageLt δ N.omega := N.omega_stage hom
  have hN := N.numeral_stage_om hom
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet u)) → J (∃ s, N.IsValCode s v) := fun v hv =>
    map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (N.exists_valCode hδ hom v (fun x hx => M.trans_stage hAδ (hv x hx)))
  have hRr : ∀ x y, M.stageLt u x → M.stageLt u y → (M.Rel R x y ↔ M.lt x y) :=
    fun x y hx hy => exactLt_rel noLast hR hx hy
  have hDu : ∀ y, M.mem y (M.stageSet u') ↔ M.DefMem (M.stageSet u) y := M.stageSet_succ hs
  have hdef : ∀ y, M.DefMem (M.stageSet u) y → M.stageLt δ y :=
    fun y hy => M.trans_stage (M.defineAt_stage hu'δ _) ((hDu y).2 hy)
  jobtain ⟨T, hTδ, X, hXδ, DT, hDTδ, hsT, hsV, hsD, hsDT, hsS⟩ := (N.sat_ltStepF_split _ _ _ _ _ _).1 h
  have hX := (N.sat_valStepF noLast hδ hom hXδ hAδ).1 hsV
  have hT := (N.sat_satStepF noLast hδ hom hK hX hTδ hKδ hXδ hAδ).1 hsT
  have hTr := N.satExact_rel noLast hT
  have hD := (N.sat_defStepF noLast hTr hX hcode hK (D := M') (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hM'δ
    · exact hAδ
    · exact hTδ
    · exact hXδ
    · exact hKδ
    · exact hωδ
    · exact hN 0) hdef).1 hsD
  have e : M' = M.stageSet u' := M.ext _ _ fun y => (hD y).trans (hDu y).symm
  subst e
  have hDT := (N.sat_defTripleStepF noLast hδ hTr hX hcode hK hD (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDTδ
    · exact hM'δ
    · exact hAδ
    · exact hTδ
    · exact hXδ
    · exact hKδ
    · exact hωδ
    · exact hN 0)).1 hsDT
  exact ⟨rfl, (N.sat_succStepF noLast hs hδ hom hu'δ hDT hcode hE hRr hDTδ hEδ hRδ hR'δ).1 hsS⟩

/-- **The successor step of the order as one formula**: in a limit stage `L_δ` above `u + 1`, with the codes of
formulas in `L_c`, `c < δ`, `c` above `ω`, the code set `K` and the code order `E` in `L_δ`, and `R ∈ L_δ`
exactly the order on `L_u`, `ltStepF` holds of `(R', M')` in `L_δ` iff `M' = L_{u+1}` and `R'` is exactly the
order on `L_{u+1}`. -/
theorem sat_ltStepF {c : V} (hcom : M.o.lt N.om c)
    (hKc : ∀ ψ d, N.IsCode d ψ → M.stageLt c d) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ))
    {E : S} (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    {δ u u' : V} (hδ : M.o.IsLimit δ) (hs : M.o.IsSucc u u') (hu'δ : M.o.lt u' δ) (hcδ : M.o.lt c δ)
    (hKδ : M.stageLt δ K) (hEδ : M.stageLt δ E) {R : S} (hR : M.ExactLt u R)
    (hRδ : M.stageLt δ R) {R' M' : S} (hR'δ : M.stageLt δ R') (hM'δ : M.stageLt δ M') :
    M.Sat δ ltStepF ([R', M', M.stageSet u, R] ++ N.ltPars K E) ↔
      M' = M.stageSet u' ∧ M.ExactLt u' R' := by
  have hom : M.o.lt N.om δ := M.o.trans hcom hcδ
  refine ⟨N.ltStepF_sound noLast hK hE hδ hom hs hu'δ hKδ hEδ hR hRδ hR'δ hM'δ, ?_⟩
  rintro ⟨rfl, hR'⟩
  have huδ : M.o.lt u δ := M.o.trans hs.1 hu'δ
  have hAδ : M.stageLt δ (M.stageSet u) := M.defineAt_stage huδ _
  have hωδ : M.stageLt δ N.omega := N.omega_stage hom
  have hN := N.numeral_stage_om hom
  have hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet u)) → J (∃ s, N.IsValCode s v) := fun v hv =>
    map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (N.exists_valCode hδ hom v (fun x hx => M.trans_stage hAδ (hv x hx)))
  have hRr : ∀ x y, M.stageLt u x → M.stageLt u y → (M.Rel R x y ↔ M.lt x y) :=
    fun x y hx hy => exactLt_rel noLast hR hx hy
  have hDu : ∀ y, M.mem y (M.stageSet u') ↔ M.DefMem (M.stageSet u) y := M.stageSet_succ hs
  have hdef : ∀ y, M.DefMem (M.stageSet u) y → M.stageLt δ y :=
    fun y hy => M.trans_stage (M.defineAt_stage hu'δ _) ((hDu y).2 hy)
  jobtain ⟨T, X, DT, hT, hX, hDT, hTδ, hXδ, hDTδ⟩ :=
    N.exists_isDefTripleSet_lim noLast hcom hKc hK hδ hs hu'δ hcδ hKδ
  have hTr := N.satExact_rel noLast hT
  refine (N.sat_ltStepF_split _ _ _ _ _ _).2 (ret ⟨T, hTδ, X, hXδ, DT, hDTδ,
    (N.sat_satStepF noLast hδ hom hK hX hTδ hKδ hXδ hAδ).2 hT,
    (N.sat_valStepF noLast hδ hom hXδ hAδ).2 hX,
    (N.sat_defStepF noLast hTr hX hcode hK (D := M.stageSet u') (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hM'δ
      · exact hAδ
      · exact hTδ
      · exact hXδ
      · exact hKδ
      · exact hωδ
      · exact hN 0) hdef).2 hDu,
    (N.sat_defTripleStepF noLast hδ hTr hX hcode hK hDu (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hDTδ
      · exact hM'δ
      · exact hAδ
      · exact hTδ
      · exact hXδ
      · exact hKδ
      · exact hωδ
      · exact hN 0)).2 hDT,
    (N.sat_succStepF noLast hs hδ hom hu'δ hDT hcode hE hRr hDTδ hEδ hRδ hR'δ).2 hR'⟩)

end Constructible.Univ.NatStages
