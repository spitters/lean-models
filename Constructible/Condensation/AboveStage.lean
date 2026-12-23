/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.FromStageSequence
import Constructible.Condensation.StageClosed

/-!
# Condensation for elementary substructures containing `L_c`

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical
`L.defines_of_succ` is recovered.

Fix a stage `c` above `ω` such that the set `K` of the codes of formulas is an element of `L_c`, and
a limit stage `μ > c`.

* `exists_stage_step`: every `x ∈ L_μ` has a stage `u₁` with `x ∉ L_{u₁}`, `x ∈ L_{u₁+1}`,
  `u₁ + 1 < μ`;
* `M.StageAt X x`: `x` is defined over a stage in `X` and is not in that stage;
* `newAtStageF`: the formula over `[x, K, ω, 0 … 4, ordL c, L_c]` saying that some `y = L_b`,
  `y' = L_{b+1}` (by `stageEqFromF`) have `x ∈ y' \ y`;
* `high_stage_in_elem`: the stage of an element of `X` at or above `c` is found in `X` by
  elementarity applied to `newAtStageF` (`sat_stageEqFromF_iff`);
* `stageClosed_of_elem`: **an elementary substructure `X` of `L_μ` with `L_c ⊆ X`,
  `ordL c ∈ X` and `L_c ∈ X` is stage-closed**;
* `condensation_iso_base`: **condensation** for these substructures: `X` is isomorphic, by its
  collapse, to a stage `L_γ`, `γ ≤ μ`.

Counterpart: Devlin, *Constructibility*, II.5, Lemma 5.2 (condensation, via the `Σ₁`-definability
of `β ↦ L_β`); Jech, *Set Theory*, Lemma 13.17; Gödel 1940.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `0 ↦ 0`, `1 ↦ 1`, `j + 2 ↦ j + 5`: `stageEqFromF` at `(y, b)` under `[y, b, y', b', x, K, …]`. -/
def renTA : Nat → Nat
  | 0 => 0
  | 1 => 1
  | j + 2 => j + 5

/-- `0 ↦ 2`, `1 ↦ 3`, `j + 2 ↦ j + 5`: `stageEqFromF` at `(y', b')` under `[y, b, y', b', x, K, …]`. -/
def renTB : Nat → Nat
  | 0 => 2
  | 1 => 3
  | j + 2 => j + 5

/-- Over `[y, b, y', b', x, K, ω, 0 … 4, bc, Lc]`: `y = L_b`, `y' = L_{b'}`, `b' = b ∪ {b}`,
`x ∈ y'`, `x ∉ y`. -/
def newAtStageMatrix : Form :=
  .and (Form.rename renTA stageEqFromF) (.and (Form.rename renTB stageEqFromF)
    (.and (Form.fSuccF 1 3) (.and (.mem 4 2) (.neg (.mem 4 0)))))

/-- Over `[x, K, ω, 0 … 4, bc, Lc]`: `x` is new at a successor stage. -/
def newAtStageF : Form := .ex (.ex (.ex (.ex newAtStageMatrix)))

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form stageEqFromF stageEqFromF_vlt renTA renTB newAtStageMatrix newAtStageF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

theorem lt_or_le (a b : V) : J (M.o.lt a b ∨ M.o.le b a) := by
  jcases M.o.tri a b with h | h | h
  · exact ret (Or.inl h)
  · exact ret (Or.inr (ret (Or.inr h.symm)))
  · exact ret (Or.inr (M.o.le_of_lt h))

variable {M}

theorem stage_le_trans {a b c : V} (h₁ : M.o.le a b) (h₂ : M.o.le b c) : M.o.le a c := by
  jcases h₂ with h₂ | rfl
  · exact M.o.le_of_lt (M.o.lt_of_le_of_lt h₁ h₂)
  · exact h₁

/-- Every element of a limit stage `L_μ` is new at a successor stage below `μ`. -/
theorem exists_stage_step {μ : V} (hμ : M.o.IsLimit μ) {x : S} (hx : M.stageLt μ x) :
    J (∃ u₁ u₂, M.o.IsSucc u₁ u₂ ∧ M.o.lt u₂ μ ∧ M.stageLt u₂ x ∧ (M.stageLt u₁ x → J False)) := by
  jobtain ⟨w, hw, hwmin⟩ := Modal.exists_min M.o.lt M.o.wf (fun w => M.stageLt w x) (ret ⟨μ, hx⟩)
  have hwμ : M.o.le w μ := le_of_not_lt (hwmin μ hx)
  jcases M.stage_cases w with hmin | ⟨u₁, hu₁⟩ | ⟨hlim, _⟩
  · jobtain ⟨n, _, hn⟩ := hw
    exact absurd' (hmin _ hn)
  · refine ret ⟨u₁, w, hu₁, ?_, hw, fun h => hwmin u₁ h hu₁.1⟩
    jcases hwμ with h1 | rfl
    · exact h1
    · jobtain ⟨v', h1, h2⟩ := hμ u₁ hu₁.1
      exact absurd' (M.not_lt_of_le (hu₁.2 v' h2) h1)
  · jobtain ⟨v, hv, hxv⟩ := (M.stageSet_limit hlim x).1 ((M.mem_stageSet w x).2 hw)
    exact absurd' (hwmin v ((M.mem_stageSet v x).1 hxv) hv)

/-- An element of `L_{u+1}` is defined over `L_u`. -/
theorem defines_of_succ {u₁ u₂ : V} (hs : M.o.IsSucc u₁ u₂) {x : S} (hx : M.stageLt u₂ x) :
    J (∃ φ a, M.Defines u₁ φ a x) :=
  (M.defMem_stageSet_iff u₁ x).1 ((M.stageSet_succ hs x).1 ((M.mem_stageSet u₂ x).2 hx))

variable (M)

/-- `x` is defined over a stage in `X` and is not in that stage: the condition of `M.StageClosed` at `x`. -/
def StageAt (X : S → Prop) (x : S) : Prop :=
  J (∃ u φ a, X (M.stageSet u) ∧ M.Defines u φ a x ∧ (M.stageLt u x → J False))

instance (X : S → Prop) (x : S) : Closed (M.StageAt X x) := inferInstanceAs (Closed (J _))

variable {M} {X : S → Prop}

theorem stageAt_of_isSucc {u₁ u₂ : V} (hX : X (M.stageSet u₁)) (hs : M.o.IsSucc u₁ u₂) {x : S}
    (h₂ : M.stageLt u₂ x) (h₁ : M.stageLt u₁ x → J False) : M.StageAt X x :=
  map (fun ⟨φ, a, hd⟩ => ⟨u₁, φ, a, hX, hd, h₁⟩) (defines_of_succ hs h₂)

/-- If `L_{u₁} ∈ X`, `ordL u₂ = ordL u₁ ∪ {ordL u₁}`, `x ∈ L_{u₂}` and `x ∉ L_{u₁}`, then
`M.StageAt X x`. -/
theorem stageAt_of_succSet {u₁ u₂ : V} (hX : X (M.stageSet u₁)) (hs : M.IsSuccSet (M.ordL u₁) (M.ordL u₂)) {x : S}
    (h₂ : M.mem x (M.stageSet u₂)) (h₁ : M.mem x (M.stageSet u₁) → J False) : M.StageAt X x :=
  stageAt_of_isSucc hX (M.isSucc_of_succSet hs) ((M.mem_stageSet u₂ x).1 h₂) fun h =>
    h₁ ((M.mem_stageSet u₁ x).2 h)

/-- An existential statement true in `L_μ` with parameters in `X` has a witness in `X`. -/
theorem elem_ex {μ : V} (hX : M.Elem X μ) {φ : Form} {ps : List S} (hps : ∀ z ∈ ps, X z)
    (h : M.Sat μ (.ex φ) ps) : J (∃ a, (∀ z ∈ a :: ps, X z) ∧ M.Sat μ φ (a :: ps)) :=
  map (fun ⟨a, ha, hs⟩ => ⟨a, forall_cons ha hps, (hX.2 φ (a :: ps) (forall_cons ha hps)).1 hs⟩)
    ((hX.2 (.ex φ) ps hps).2 h)

/-- The same for four existential quantifiers. -/
theorem elem_ex4 {μ : V} (hX : M.Elem X μ) {φ : Form} {ps : List S} (hps : ∀ z ∈ ps, X z) {a b c d : S}
    (ha : M.stageLt μ a) (hb : M.stageLt μ b) (hc : M.stageLt μ c) (hd : M.stageLt μ d)
    (h : M.Sat μ φ (d :: c :: b :: a :: ps)) :
    J (∃ a b c d, (∀ z ∈ d :: c :: b :: a :: ps, X z) ∧ M.Sat μ φ (d :: c :: b :: a :: ps)) := by
  jobtain ⟨a, hpa, h⟩ := elem_ex (φ := .ex (.ex (.ex φ))) hX hps
    (ret ⟨a, ha, ret ⟨b, hb, ret ⟨c, hc, ret ⟨d, hd, h⟩⟩⟩⟩)
  jobtain ⟨b, hpb, h⟩ := elem_ex (φ := .ex (.ex φ)) hX hpa h
  jobtain ⟨c, hpc, h⟩ := elem_ex (φ := .ex φ) hX hpb h
  jobtain ⟨d, hpd, h⟩ := elem_ex hX hpc h
  exact ret ⟨a, b, c, d, hpd, h⟩

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {c μ : V} (hcom : M.o.lt N.om c) {K : S}
  (hKc : M.stageLt c K) (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) (hμ : M.o.IsLimit μ) (hcμ : M.o.lt c μ)

/-- The parameters of `newAtStageF` are in `X` when each of them is. -/
theorem params_in {c : V} {K : S} (hKX : X K) (hωX : X N.omega) (hNX : ∀ k, X (N.numeral k)) (hbcX : X (M.ordL c))
    (hLcX : X (M.stageSet c)) : ∀ z ∈ N.stageEqPar K ++ [M.ordL c, M.stageSet c], X z := by
  intro z hz
  simp only [NatStages.stageEqPar, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hKX
  · exact hωX
  all_goals first | exact hNX _ | exact hbcX | exact hLcX

include noLast hcom hKc hK hμ hcμ

/-- The meaning of `newAtStageMatrix` in a limit stage `L_μ` above `c`. -/
theorem sat_newAtStageMatrix {y b y' b' x : S}
    (hv : ∀ z ∈ y :: b :: y' :: b' :: x :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c]), M.stageLt μ z) :
    M.Sat μ newAtStageMatrix (y :: b :: y' :: b' :: x :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) ↔
    J (∃ u, M.o.le c u ∧ M.o.lt u μ ∧ b = M.ordL u ∧ y = M.stageSet u) ∧
    J (∃ u, M.o.le c u ∧ M.o.lt u μ ∧ b' = M.ordL u ∧ y' = M.stageSet u) ∧
    M.IsSuccSet b b' ∧ M.mem x y' ∧ (M.mem x y → J False) := by
  have htr := stage_trans (M := M) μ
  refine and_congr (satD_rename_lt 11 (y :: b :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) stageEqFromF_vlt
    (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl)
    (N.sat_stageEqFromF_iff noLast hcom hKc hK hμ hcμ (hv y (by simp)) (hv b (by simp)))) ?_
  refine and_congr (satD_rename_lt 11 (y' :: b' :: (N.stageEqPar K ++ [M.ordL c, M.stageSet c])) stageEqFromF_vlt
    (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
      | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl)
    (N.sat_stageEqFromF_iff noLast hcom hKc hK hμ hcμ (hv y' (by simp)) (hv b' (by simp)))) ?_
  exact and_congr (satD_of htr hv (Form.delta0_fSuccF 1 3) (M.sat_fSuccF rfl rfl))
    (and_congr (satD_mem rfl rfl) (satD_neg (satD_mem rfl rfl)))

/-- **The stage of an element of `X` at or above `c` is in `X`**, for `X` elementary in `L_μ` with the parameters
of `newAtStageF`. -/
theorem high_stage_in_elem (hX : M.Elem X μ) (hps : ∀ z ∈ N.stageEqPar K ++ [M.ordL c, M.stageSet c], X z) {x : S}
    (hxX : X x) {u₁ u₂ : V} (hs : M.o.IsSucc u₁ u₂) (hu₂μ : M.o.lt u₂ μ) (hx₂ : M.stageLt u₂ x)
    (hx₁ : M.stageLt u₁ x → J False) (hcu₁ : M.o.le c u₁) : M.StageAt X x := by
  have hu₁μ : M.o.lt u₁ μ := M.o.trans hs.1 hu₂μ
  have hpsx := forall_cons hxX hps
  jobtain ⟨b', y', b, y, hall, hM⟩ := elem_ex4 (φ := newAtStageMatrix) hX hpsx
    (M.ordL_stage hu₂μ) (M.stageSet_stage hu₂μ) (M.ordL_stage hu₁μ) (M.stageSet_stage hu₁μ)
    ((N.sat_newAtStageMatrix noLast hcom hKc hK hμ hcμ (forall_cons (M.stageSet_stage hu₁μ)
      (forall_cons (M.ordL_stage hu₁μ) (forall_cons (M.stageSet_stage hu₂μ) (forall_cons (M.ordL_stage hu₂μ)
        fun z hz => hX.1 z (hpsx z hz)))))).2
      ⟨ret ⟨u₁, hcu₁, hu₁μ, rfl, rfl⟩,
        ret ⟨u₂, M.o.le_of_lt (M.o.lt_of_le_of_lt hcu₁ hs.1), hu₂μ, rfl, rfl⟩, M.ordL_succ hs,
        (M.mem_stageSet u₂ x).2 hx₂, fun h => hx₁ ((M.mem_stageSet u₁ x).1 h)⟩)
  obtain ⟨h₁, h₂, hsucc, hxy', hxy⟩ :=
    (N.sat_newAtStageMatrix noLast hcom hKc hK hμ hcμ fun z hz => hX.1 z (hall z hz)).1 hM
  jobtain ⟨w₁, _, _, rfl, rfl⟩ := h₁
  jobtain ⟨w₂, _, _, rfl, rfl⟩ := h₂
  exact stageAt_of_succSet (hall _ List.mem_cons_self) hsucc hxy' hxy

/-! ## Stage-closure and condensation -/

/-- **Elementary substructures of `L_μ` containing `L_c`, `ordL c` and `L_c` as an element are
stage-closed.** -/
theorem stageClosed_of_elem (hX : M.Elem X μ) (hLc : ∀ z, M.stageLt c z → X z) (hbcX : X (M.ordL c))
    (hLcX : X (M.stageSet c)) : M.StageClosed X := by
  intro x hxX
  jobtain ⟨u₁, u₂, hs, hu₂μ, hx₂, hx₁⟩ := exists_stage_step hμ (hX.1 x hxX)
  show M.StageAt X x
  jcases M.lt_or_le u₁ c with hu₁c | hu₁c
  · exact stageAt_of_isSucc (hLc _ (M.stageSet_stage hu₁c)) hs hx₂ hx₁
  · exact N.high_stage_in_elem noLast hcom hKc hK hμ hcμ hX (N.params_in (hLc _ hKc) (hLc _ (N.omega_stage hcom))
      (fun k => hLc _ (N.numeral_stage_om hcom k)) hbcX hLcX) hxX hs hu₂μ hx₂ hx₁ hu₁c

end NatStages

end Constructible.Univ

namespace Constructible.UnivC

open Truth Constructible.Univ

variable [Truth] {V S : Type u} {M : UnivC V S} {X : S → Prop}

/-- **Condensation for elementary substructures containing `L_c`**: an elementary substructure `X`
of a limit stage `L_μ`, `μ > c`, with `L_c ⊆ X`, `ordL c ∈ X` and `L_c ∈ X`, is isomorphic to a
stage `L_γ`, `γ ≤ μ`. -/
theorem condensation_iso_base (N : M.toUniv.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {c μ : V}
    (hcom : M.o.lt N.om c) {K : S} (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) (hKc : M.stageLt c K)
    (hμ : M.o.IsLimit μ) (hcμ : M.o.lt c μ) (hX : M.Elem X μ) (hLc : ∀ z, M.stageLt c z → X z)
    (hbcX : X (M.ordL c)) (hLcX : X (M.stageSet c)) : J (∃ γ, M.o.le γ μ ∧ M.IsoStage X γ) :=
  condensation_iso_stageClosed hX (N.stageClosed_of_elem noLast hcom hKc hK hμ hcμ hX hLc hbcX hLcX)

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

/-- An element of `L_{u+1}` is defined over `L_u`. -/
theorem defines_of_succ {W : Type u} {o : WO W} {u₁ u₂ : W} (hs : o.IsSucc u₁ u₂) {x : L o} (hx : stageLt o u₂ x) :
    ∃ φ a, Defines o u₁ φ a x := by
  obtain ⟨φ, a, ha, hxa⟩ := (stageSet_succ o hs x).1 ((mem_stageSet o u₂ x).2 hx)
  refine ⟨φ, a, fun p hp => (mem_stageSet o u₁ p).1 (ha p hp), fun z => ?_⟩
  rw [hxa z, mem_stageSet, satIn_stageSet]

end Constructible.Hierarchy.L
