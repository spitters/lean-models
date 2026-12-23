/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.AboveStage

/-!
# Condensation with the sequence of stages as a parameter

The statements are relative to `[Truth]` and over a universe `M : Univ V S`.

`UnivC.condensation_iso_base` assumes `L_c ⊆ X`. Here `X` contains instead the following elements: the
sequence `F = ⟨L_w | w ≤ c⟩` (as a set of pairs `(ordL w, L_w)`), the set `K` of the codes of formulas,
`ω`, the numerals, `ordL c` and `L_c`. The stage of an element of `X ∩ L_c` is found in `X` by elementarity applied to
`newInSeqF` (the element is new at a successor stage listed in `F`); above `c` as in
`Constructible.Condensation.AboveStage`.

* `stageClosed_of_elem_seq`: such an `X` is stage-closed;
* `condensation_iso_seq`: **condensation** for such `X`: `X` is isomorphic to a stage `L_γ`,
  `γ ≤ μ`.

The existence of `F` in `L_μ` is a hypothesis (through `F ∈ X`).

Counterpart: Devlin, *Constructibility*, II.5, Lemma 5.2; Jech, *Set Theory*, Lemma 13.17.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- Over `[y', b', y, b, x, F]`: `F(b) = y`, `F(b') = y'`, `b' = b ∪ {b}`, `x ∈ y'`, `x ∉ y`. -/
def newInSeqMatrix : Form :=
  .and (L.fRel 5 3 2) (.and (L.fRel 5 1 0) (.and (Form.fSuccF 3 1) (.and (.mem 4 0) (.neg (.mem 4 2)))))

/-- Over `[x, F]`: `x` is new at a successor stage listed in `F`. -/
def newInSeqF : Form := .ex (.ex (.ex (.ex newInSeqMatrix)))

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form newInSeqMatrix)
open Hierarchy.L (delta0_fRel)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

theorem sat_newInSeqMatrix {μ : V} {y' b' y b x F : S} (hv : ∀ z ∈ [y', b', y, b, x, F], M.stageLt μ z) :
    M.Sat μ newInSeqMatrix [y', b', y, b, x, F] ↔
      M.Rel F b y ∧ M.Rel F b' y' ∧ M.IsSuccSet b b' ∧ M.mem x y' ∧ (M.mem x y → J False) :=
  have htr := stage_trans (M := M) μ
  and_congr (satD_of htr hv (delta0_fRel 5 3 2) (M.sat_fRel noLast rfl rfl rfl))
    (and_congr (satD_of htr hv (delta0_fRel 5 1 0) (M.sat_fRel noLast rfl rfl rfl))
      (and_congr (satD_of htr hv (Form.delta0_fSuccF 3 1) (M.sat_fSuccF rfl rfl))
        (and_congr (satD_mem rfl rfl) (satD_neg (satD_mem rfl rfl)))))

variable {X : S → Prop}

/-- **Elementary substructures of `L_μ` containing `⟨L_w | w ≤ c⟩`, the codes, `ω`, the
numerals, `ordL c` and `L_c` are stage-closed.** -/
theorem NatStages.stageClosed_of_elem_seq (N : M.NatStages) {c μ : V} (hcom : M.o.lt N.om c) {K F : S}
    (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) (hKc : M.stageLt c K)
    (hF : M.IsSeqOn (fun w => M.o.le w c) F) (hμ : M.o.IsLimit μ) (hcμ : M.o.lt c μ) (hX : M.Elem X μ)
    (hFX : X F) (hKX : X K) (hωX : X N.omega) (hNX : ∀ k, X (N.numeral k)) (hbcX : X (M.ordL c))
    (hLcX : X (M.stageSet c)) : M.StageClosed X := by
  have hRF := rel_seqOn noLast hF
  intro x hxX
  jobtain ⟨u₁, u₂, hs, hu₂μ, hx₂, hx₁⟩ := exists_stage_step hμ (hX.1 x hxX)
  show M.StageAt X x
  jcases M.lt_or_le u₁ c with hu₁c | hu₁c
  · -- below `c`: the stages are listed in `F`
    have hu₁μ : M.o.lt u₁ μ := M.o.trans hs.1 hu₂μ
    have hu₂c : M.o.le u₂ c := le_of_not_lt fun h => M.not_lt_of_le (hs.2 c h) hu₁c
    have hpsX : ∀ z ∈ [x, F], X z :=
      forall_cons hxX (forall_cons hFX fun _ h => absurd h List.not_mem_nil)
    jobtain ⟨b, y, b', y', hall, hM⟩ := elem_ex4 (φ := newInSeqMatrix) hX hpsX
      (M.ordL_stage hu₁μ) (M.stageSet_stage hu₁μ) (M.ordL_stage hu₂μ) (M.stageSet_stage hu₂μ)
      ((sat_newInSeqMatrix noLast (forall_cons (M.stageSet_stage hu₂μ) (forall_cons (M.ordL_stage hu₂μ)
        (forall_cons (M.stageSet_stage hu₁μ) (forall_cons (M.ordL_stage hu₁μ) fun z hz => hX.1 z (hpsX z hz)))))).2
        ⟨(hRF _ _).2 (ret ⟨u₁, M.o.le_of_lt hu₁c, rfl, rfl⟩), (hRF _ _).2 (ret ⟨u₂, hu₂c, rfl, rfl⟩),
          M.ordL_succ hs, (M.mem_stageSet u₂ x).2 hx₂, fun h => hx₁ ((M.mem_stageSet u₁ x).1 h)⟩)
    obtain ⟨hr, hr', hsucc, hxy', hxy⟩ := (sat_newInSeqMatrix noLast fun z hz => hX.1 z (hall z hz)).1 hM
    jobtain ⟨w₁, _, rfl, rfl⟩ := (hRF _ _).1 hr
    jobtain ⟨w₂, _, rfl, rfl⟩ := (hRF _ _).1 hr'
    exact stageAt_of_succSet (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      hsucc hxy' hxy
  · exact N.high_stage_in_elem noLast hcom hKc hK hμ hcμ hX (N.params_in hKX hωX hNX hbcX hLcX) hxX hs hu₂μ hx₂ hx₁
      hu₁c

end Constructible.Univ

namespace Constructible.UnivC

open Truth Constructible.Univ

variable [Truth] {V S : Type u} {M : UnivC V S} {X : S → Prop}

/-- **Condensation with the sequence of stages as a parameter**: an elementary substructure `X` of a limit
stage `L_μ`, `μ > c`, containing `⟨L_w | w ≤ c⟩`, the codes `K`, `ω`, the numerals, `ordL c` and
`L_c`, is isomorphic to a stage `L_γ`, `γ ≤ μ`. -/
theorem condensation_iso_seq (N : M.toUniv.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {c μ : V}
    (hcom : M.o.lt N.om c) {K F : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) (hKc : M.stageLt c K)
    (hF : M.IsSeqOn (fun w => M.o.le w c) F) (hμ : M.o.IsLimit μ) (hcμ : M.o.lt c μ) (hX : M.Elem X μ)
    (hFX : X F) (hKX : X K) (hωX : X N.omega) (hNX : ∀ k, X (N.numeral k)) (hbcX : X (M.ordL c))
    (hLcX : X (M.stageSet c)) : J (∃ γ, M.o.le γ μ ∧ M.IsoStage X γ) :=
  condensation_iso_stageClosed hX
    (N.stageClosed_of_elem_seq noLast hcom hK hKc hF hμ hcμ hX hFX hKX hωX hNX hbcX hLcX)

end Constructible.UnivC
