/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.DefinableElement
import Constructible.Condensation.Numerals
import Constructible.Condensation.IteratedSuccessor

/-!
# Condensation for every elementary substructure (canonical numerals)

**Condensation is proved relative to `[Truth]` with unique choice** (`UnivC.condensation`), over a
universe `M : UnivC V S`; the instance at `UnivC.values o` is condensation for the constructible universe `U o` over
any `Truth` with `HasUC`, and the classical `L.condensation` is recovered at `UnivC.classic em uc o`.

With the numerals below the first nonzero limit `ω₀` and `ω ∈ L_{ω₀+1}`, every elementary
substructure `X` of a limit stage `L_μ`, `μ > ω₀`, is stage-closed, hence isomorphic to a stage:
the stages of its elements are found in `X` by elementarity, through formulas without parameters
or with parameters already shown to be in `X`:

* finite stages: `newAtFinStageF` (by `finStageEqF`, no parameters), `finStage_in_elem`;
* `L_{ω₀}`: the union of the finite stages (`unionFinF`), `elem_stage_firstLimit`;
* `ordL ω₀ = ω` (`ordL_firstLimit`);
* the successor stages (`defEqF`), `elem_stage_succ`;
* above `ω₀ + 2`: `newAtStageF` with the parameters `K`, `ω`, the numerals, `ordL (ω₀ + 2)` and
  `L_{ω₀+2}`, all in `X` (`high_stage_in_elem`, `Constructible.Condensation.AboveStage`);
* `condensation_iso_canonical`: **every elementary substructure of a limit stage above `ω₀`
  is isomorphic to a stage**; `L.condensation_iso_lex`: the instance for the stages `ω · ω`;
* `condensation`: **`CondensationIso` holds** (with no last stage), with
  the numerals placed at the finite stages. Their sequence is `WO.iota` (`Constructible.Condensation.IteratedSuccessor`).

An elementary substructure is replaced by its closure under the modality (`elem_J`, `isoStage_of_J`).

Counterpart: Devlin, *Constructibility*, II.5, Lemma 5.2 (condensation); Jech, *Set Theory*,
Lemma 13.17.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `0 ↦ 2`, `1 ↦ 3`: `finStageEqF` at `(y, b)` under `[y', b', y, b, x]`. -/
def renFA : Nat → Nat
  | 0 => 2
  | 1 => 3
  | j + 2 => j + 2

/-- Over `[y', b', y, b, x]`: `y = L_b`, `y' = L_{b'}` (finite), `b' = b ∪ {b}`, `x ∈ y' \ y`. -/
def newAtFinStageMatrix : Form :=
  .and finStageEqF (.and (Form.rename renFA finStageEqF)
    (.and (Form.fSuccF 3 1) (.and (.mem 4 0) (.neg (.mem 4 2)))))

/-- Over `[x]`: `x` is new at a finite successor stage. -/
def newAtFinStageF : Form := .ex (.ex (.ex (.ex newAtFinStageMatrix)))

/-- Over `[y]`: `y` is the union of the finite stages. -/
def unionFinF : Form := .all (.iff (.mem 0 1) (.ex (.ex (.and finStageEqF (.mem 2 0)))))

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form finStageEqF finStageEqF_vlt defEqF renFA newAtFinStageMatrix unionFinF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- An isomorphism of the closure of `X` under the modality with a stage is one of `X`. -/
theorem isoStage_of_J {X : S → Prop} {γ : V} (h : M.IsoStage (fun x => J (X x)) γ) : M.IsoStage X γ := by
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨f, fun x hx => h₁ x (ret hx), fun y hy => bind (h₂ y hy) fun ⟨x, hx, hf⟩ => map (fun hx => ⟨x, hx, hf⟩) hx,
    h₃, h₄, fun x x' y y' hx hx' => h₅ x x' y y' (ret hx) (ret hx')⟩

section FinStages

variable (noLast : ∀ v, J (∃ w, M.o.lt v w)) {μ : V} (hμ : M.o.IsLimit μ)

include noLast hμ

theorem sat_newAtFinStageMatrix {y' b' y b x : S} (hv : ∀ z ∈ [y', b', y, b, x], M.stageLt μ z) :
    M.Sat μ newAtFinStageMatrix [y', b', y, b, x] ↔
      J (∃ u, M.FinStage u ∧ M.o.lt u μ ∧ b' = M.ordL u ∧ y' = M.stageSet u) ∧
      J (∃ u, M.FinStage u ∧ M.o.lt u μ ∧ b = M.ordL u ∧ y = M.stageSet u) ∧
      M.IsSuccSet b b' ∧ M.mem x y' ∧ (M.mem x y → J False) := by
  refine and_congr (sat_finStageEqF_app noLast hμ [y, b, x] (hv y' (by simp)) (hv b' (by simp))) ?_
  refine and_congr (satD_rename_lt 2 [y, b] finStageEqF_vlt (fun i hi => by
    match i, hi with
    | 0, _ => rfl | 1, _ => rfl) (sat_finStageEqF_iff noLast hμ (hv y (by simp)) (hv b (by simp)))) ?_
  exact and_congr (satD_of (stage_trans μ) hv (Form.delta0_fSuccF 3 1) (M.sat_fSuccF rfl rfl))
    (and_congr (satD_mem rfl rfl) (satD_neg (satD_mem rfl rfl)))

/-- **The finite stage of an element of `X` is in `X`.** -/
theorem finStage_in_elem {X : S → Prop} (hX : M.Elem X μ) {x : S} (hxX : X x) {u₁ u₂ : V}
    (hs : M.o.IsSucc u₁ u₂) (hu₂μ : M.o.lt u₂ μ) (hfin : M.FinStage u₂) (hx₂ : M.stageLt u₂ x)
    (hx₁ : M.stageLt u₁ x → J False) : M.StageAt X x := by
  have hu₁μ : M.o.lt u₁ μ := M.o.trans hs.1 hu₂μ
  have hpsX : ∀ z ∈ [x], X z := forall_cons hxX forall_nil
  jobtain ⟨b, y, b', y', hall, hM⟩ := elem_ex4 (φ := newAtFinStageMatrix) hX hpsX
    (M.ordL_stage hu₁μ) (M.stageSet_stage hu₁μ) (M.ordL_stage hu₂μ) (M.stageSet_stage hu₂μ)
    ((sat_newAtFinStageMatrix noLast hμ (forall_cons (M.stageSet_stage hu₂μ) (forall_cons (M.ordL_stage hu₂μ)
      (forall_cons (M.stageSet_stage hu₁μ) (forall_cons (M.ordL_stage hu₁μ) fun z hz => hX.1 z (hpsX z hz)))))).2
      ⟨ret ⟨u₂, hfin, hu₂μ, rfl, rfl⟩, ret ⟨u₁, hfin.mono (M.o.le_of_lt hs.1), hu₁μ, rfl, rfl⟩, M.ordL_succ hs,
        (M.mem_stageSet u₂ x).2 hx₂, fun h => hx₁ ((M.mem_stageSet u₁ x).1 h)⟩)
  obtain ⟨h₂, h₁, hsucc, hxy', hxy⟩ := (sat_newAtFinStageMatrix noLast hμ fun z hz => hX.1 z (hall z hz)).1 hM
  jobtain ⟨w₂, _, _, rfl, rfl⟩ := h₂
  jobtain ⟨w₁, _, _, rfl, rfl⟩ := h₁
  exact stageAt_of_succSet (hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    hsucc hxy' hxy

/-- `unionFinF` in a limit stage: `y` has as members the elements of `L_μ` lying in a finite
stage. -/
theorem sat_unionFinF {y : S} (hy : M.stageLt μ y) :
    M.Sat μ unionFinF [y] ↔
      ∀ z, M.stageLt μ z → (M.mem z y ↔ J (∃ u, M.FinStage u ∧ M.o.lt u μ ∧ M.mem z (M.stageSet u))) := by
  have e : ∀ z, (∀ x ∈ [z, y], M.stageLt μ x) → (M.Sat μ (.ex (.ex (.and finStageEqF (.mem 2 0)))) [z, y] ↔
      J (∃ n, M.stageLt μ n ∧ ∃ y', M.stageLt μ y' ∧
        J (∃ u, M.FinStage u ∧ M.o.lt u μ ∧ n = M.ordL u ∧ y' = M.stageSet u) ∧ M.mem z y')) := fun z hz =>
    satD_ex hz fun n hn => satD_ex hn fun y' hy' => satD_J (φ := .and finStageEqF (.mem 2 0)) (and_congr
      (sat_finStageEqF_app noLast hμ [z, y] (hy' y' List.mem_cons_self) (hn n List.mem_cons_self)) (satD_mem rfl rfl))
  refine satD_all (forall_cons hy forall_nil) fun z hz => satD_iff (satD_mem rfl rfl) ((e z hz).trans ⟨?_, ?_⟩)
  · intro h
    jobtain ⟨n, _, y', _, h, hmem⟩ := h
    jobtain ⟨u, hfin, huμ, rfl, rfl⟩ := h
    exact ret ⟨u, hfin, huμ, hmem⟩
  · exact map fun ⟨u, hfin, huμ, hzu⟩ => ⟨M.ordL u, M.ordL_stage huμ, M.stageSet u, M.stageSet_stage huμ,
      ret ⟨u, hfin, huμ, rfl, rfl⟩, hzu⟩

omit noLast hμ in
/-- Below the first nonzero limit, the stages are finite, and every finite stage is below it. -/
theorem finStage_iff_lt {ω₀ : V} (hω₀ : M.o.IsLimit ω₀) (hne : ∃ v, M.o.lt v ω₀)
    (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v) (u : V) : M.FinStage u ↔ M.o.lt u ω₀ := by
  refine ⟨fun hfin => ?_, hfirst u⟩
  jcases M.lt_or_le u ω₀ with h | h
  · exact h
  · exact absurd' (hfin ω₀ h ⟨hω₀, hne⟩)

variable {X : S → Prop} [∀ x, Closed (X x)]

/-- **Every closed elementary substructure of a limit stage above `ω₀` contains `L_{ω₀}`**, for `ω₀` the
first nonzero limit. -/
theorem elem_stage_firstLimit {ω₀ : V} (hω₀ : M.o.IsLimit ω₀) (hne : ∃ v, M.o.lt v ω₀)
    (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v) (hω₀μ : M.o.lt ω₀ μ)
    (hX : M.Elem X μ) : X (M.stageSet ω₀) := by
  have key : ∀ z, J (∃ u, M.FinStage u ∧ M.o.lt u μ ∧ M.mem z (M.stageSet u)) ↔ M.mem z (M.stageSet ω₀) :=
    fun z => ⟨fun h => (M.stageSet_limit hω₀ z).2 (map (fun ⟨u, hfin, _, hz⟩ =>
        ⟨u, (finStage_iff_lt hω₀ hne hfirst u).1 hfin, hz⟩) h),
      fun h => map (fun ⟨u, hu, hz⟩ => ⟨u, hfirst u hu, M.o.trans hu hω₀μ, hz⟩) ((M.stageSet_limit hω₀ z).1 h)⟩
  refine elem_mem_of_unique (φ := unionFinF) hX forall_nil (M.stageSet_stage hω₀μ) fun y hv => ?_
  have hy : M.stageLt μ y := hv y List.mem_cons_self
  refine (sat_unionFinF noLast hμ hy).trans ⟨fun h => ?_, ?_⟩
  · exact M.ext _ _ fun z => ⟨fun hz => (key z).1 ((h z (M.trans_stage hy hz)).1 hz),
      fun hz => (h z (M.trans_stage (M.stageSet_stage hω₀μ) hz)).2 ((key z).2 hz)⟩
  · rintro rfl
    exact fun z _ => (key z).symm

/-- **Successor stages of stages in `X` are in `X`**, above `ω` and the codes of formulas: `L_w`
is the unique `z` with `L_μ ⊨ defEqF[z, L_{w'}, K, ω, 0 … 4]`. -/
theorem elem_stage_succ (N : M.NatStages) {w' w : V} (hX : M.Elem X μ) (hs : M.o.IsSucc w' w) (hwμ : M.o.lt w μ)
    (hom : M.o.le N.om w') (hcodes : ∀ ψ d, N.IsCode d ψ → M.stageLt w d) {K : S}
    (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) (hKμ : M.stageLt μ K) (hM : X (M.stageSet w')) :
    X (M.stageSet w) := by
  have hw'μ : M.o.lt w' μ := M.o.trans hs.1 hwμ
  have homw : M.o.lt N.om w := M.o.lt_of_le_of_lt hom hs.1
  have homμ : M.o.lt N.om μ := M.o.trans homw hwμ
  -- the witnesses `Y`, `T` of `Def(L_{w'})`, at most eight stages above `w'`
  jobtain ⟨s₂, h₂, l₂⟩ := M.exists_succ_lt hμ hwμ
  jobtain ⟨s₃, h₃, l₃⟩ := M.exists_succ_lt hμ l₂
  jobtain ⟨s₄, h₄, l₄⟩ := M.exists_succ_lt hμ l₃
  jobtain ⟨s₅, h₅, l₅⟩ := M.exists_succ_lt hμ l₄
  jobtain ⟨s₆, h₆, l₆⟩ := M.exists_succ_lt hμ l₅
  jobtain ⟨s₇, h₇, l₇⟩ := M.exists_succ_lt hμ l₆
  jobtain ⟨s₈, h₈, l₈⟩ := M.exists_succ_lt hμ l₇
  have hMw : M.stageLt w (M.stageSet w') := M.stageSet_stage hs.1
  jobtain ⟨Y, hY, hYst⟩ := N.valSet_succ4 noLast h₂ h₃ h₄ h₅ homw hMw
  jobtain ⟨T, hT, hTst⟩ := N.exists_satSet_fin noLast h₂ h₃ h₄ h₅ h₆ h₇ h₈ homw hMw hcodes
  have hcodeD : ∀ l : List S, (∀ x ∈ l, M.mem x (M.stageSet w')) → J (∃ s, N.IsValCode s l ∧ M.stageLt μ s) :=
    fun l hl => N.exists_valCode hμ homμ l fun x hx => M.trans_stage (M.stageSet_stage hw'μ) (hl x hx)
  have hpsX : ∀ p ∈ M.stageSet w' :: N.stageEqPar K, X p := by
    intro p hp
    simp only [NatStages.stageEqPar, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hM
    · exact N.elem_codeSet hX homμ noLast hμ hK hKμ
    · exact N.elem_omega hX homμ
    all_goals exact N.elem_numeral hX homμ _
  refine elem_mem_of_unique (φ := defEqF) hX hpsX (M.stageSet_stage hwμ) fun z hv => ?_
  refine (N.sat_defEqF noLast (stage_trans μ) hv).trans ((N.defEqSem_iff noLast hK hY hT hcodeD
    (M.stageLt_mono (M.o.le_of_lt l₅) hYst) (M.stageLt_mono (M.o.le_of_lt l₈) hTst)).trans ⟨fun h => ?_, ?_⟩)
  · exact M.ext _ _ fun y => (h y).trans (M.stageSet_succ hs y).symm
  · rintro rfl
    exact M.stageSet_succ hs

omit noLast hμ in
/-- **Successor sets of elements of `X` are in `X`.** -/
theorem elem_succSet (hX : M.Elem X μ) {b b' : S} (hbX : X b) (hs : M.IsSuccSet b b')
    (hb'μ : M.stageLt μ b') : X b' :=
  elem_mem_of_unique hX (forall_cons hbX forall_nil) hb'μ fun _ hv =>
    (satD_of (stage_trans μ) hv (Form.delta0_fSuccF 1 0) (M.sat_fSuccF rfl rfl)).trans
      ⟨fun h => M.ext _ _ fun t => (h t).trans (hs t).symm, fun h => h ▸ hs⟩

end FinStages

/-- The ordinal of a finite stage is a natural number. -/
theorem isNatS_ordL (w : V) (hfin : M.FinStage w) : M.IsNatS (M.ordL w) := by
  have tz : ∀ w : V, M.FinStage w → M.IsTransEmptyOrSucc (M.ordL w) := by
    intro w hfin
    refine ⟨fun z hz t ht => (M.isOrd_ordL w).1 z t ht hz, ?_⟩
    jcases M.stage_cases w with hmin | ⟨w', hw'⟩ | hlim
    · exact ret (Or.inl (M.ordL_zero w hmin))
    · exact ret (Or.inr ⟨M.ordL w', (M.ordL_mem_iff w' w).2 hw'.1, M.ordL_succ hw'⟩)
    · exact absurd' (hfin w (M.o.le_refl w) hlim)
  refine ⟨tz w hfin, fun z hz => ?_⟩
  jobtain ⟨w'', hw'', rfl⟩ := M.exists_of_mem_ordL hz
  exact tz w'' (hfin.mono (M.o.le_of_lt hw''))

/-- The numerals are von Neumann ordinals. -/
theorem NatStages.isOrd_numeral (N : M.NatStages) (k : Nat) : M.IsOrd (N.numeral k) := by
  refine ⟨fun a b hb ha => ?_, fun a b c _ _ hc hab hbc => ?_, fun a b ha hb => ?_⟩
  · jobtain ⟨i, hi, rfl⟩ := (N.mem_numeral k a).1 ha
    jobtain ⟨j, hj, rfl⟩ := (N.mem_numeral i b).1 hb
    exact (N.mem_numeral k _).2 (ret ⟨j, Nat.lt_trans hj hi, rfl⟩)
  · jobtain ⟨j, hj, rfl⟩ := (N.mem_numeral k c).1 hc
    jobtain ⟨i, hi, rfl⟩ := (N.mem_numeral j b).1 hbc
    jobtain ⟨i', hi', rfl⟩ := (N.mem_numeral i a).1 hab
    exact (N.mem_numeral j _).2 (ret ⟨i', Nat.lt_trans hi' hi, rfl⟩)
  · jobtain ⟨i, _, rfl⟩ := (N.mem_numeral k a).1 ha
    jobtain ⟨j, _, rfl⟩ := (N.mem_numeral k b).1 hb
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact ret (Or.inl ((N.mem_numeral j _).2 (ret ⟨i, h, rfl⟩)))
    · exact ret (Or.inr (Or.inl rfl))
    · exact ret (Or.inr (Or.inr ((N.mem_numeral i _).2 (ret ⟨j, h, rfl⟩))))

/-- **`ordL ω₀ = ω`** for canonical numerals. -/
theorem NatStages.ordL_firstLimit (N : M.NatStages) {ω₀ : V} (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v)
    (hnum : ∀ k, M.stageLt ω₀ (N.numeral k)) : M.ordL ω₀ = N.omega := by
  refine M.ext _ _ fun z => ⟨fun hz => (N.mem_omega z).2 ?_, fun hz => ?_⟩
  · jobtain ⟨w, hw, rfl⟩ := M.exists_of_mem_ordL hz
    exact (N.isNatS_iff _).1 (isNatS_ordL w (hfirst w hw))
  · jobtain ⟨k, rfl⟩ := (N.mem_omega z).1 hz
    exact (M.mem_ordL ω₀ _).2 ⟨hnum k, N.isOrd_numeral k⟩

/-- **Every closed elementary substructure of a limit stage above the first nonzero limit is stage-closed**
(canonical numerals). -/
theorem NatStages.stageClosed_canonical (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {ω₀ μ : V}
    (hω₀ : M.o.IsLimit ω₀) (hne : ∃ v, M.o.lt v ω₀) (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v)
    (hnum : ∀ k, M.stageLt ω₀ (N.numeral k)) (hom : M.o.le N.om ω₀) (hμ : M.o.IsLimit μ) (hω₀μ : M.o.lt ω₀ μ)
    {X : S → Prop} [∀ x, Closed (X x)] (hX : M.Elem X μ) : M.StageClosed X := by
  intro x hxX
  show M.StageAt X x
  jobtain ⟨w₁, hs₁, l₁⟩ := M.exists_succ_lt hμ hω₀μ
  jobtain ⟨w₂, hs₂, l₂⟩ := M.exists_succ_lt hμ l₁
  have hcodes₀ := N.code_stage_num hω₀ hnum
  jobtain ⟨K, hK, hKst⟩ := N.exists_codeSet_num noLast hω₀ hnum (M.o.le_of_lt hs₁.1)
    (N.omega_stage (M.o.lt_of_le_of_lt hom hs₁.1))
  have hKc : M.stageLt w₂ K := hKst w₂ hs₂.1
  have hKμ : M.stageLt μ K := M.stageLt_mono (M.o.le_of_lt l₂) hKc
  have homμ : M.o.lt N.om μ := M.o.lt_of_le_of_lt hom hω₀μ
  have hcom : M.o.lt N.om w₂ := M.o.lt_of_le_of_lt hom (M.o.trans hs₁.1 hs₂.1)
  -- the stages `L_{ω₀}`, `L_{ω₀+1}`, `L_{ω₀+2}` and the ordinals are in `X`
  have hL₀ : X (M.stageSet ω₀) := elem_stage_firstLimit noLast hμ hω₀ hne hfirst hω₀μ hX
  have hL₁ : X (M.stageSet w₁) := elem_stage_succ noLast hμ N hX hs₁ l₁ hom
    (fun ψ d hd => M.stageLt_mono (M.o.le_of_lt hs₁.1) (hcodes₀ ψ d hd)) hK hKμ hL₀
  have hL₂ : X (M.stageSet w₂) := elem_stage_succ noLast hμ N hX hs₂ l₂
    (M.o.le_of_lt (M.o.lt_of_le_of_lt hom hs₁.1))
    (fun ψ d hd => M.stageLt_mono (M.o.le_of_lt (M.o.trans hs₁.1 hs₂.1)) (hcodes₀ ψ d hd)) hK hKμ hL₁
  have hO₀ : X (M.ordL ω₀) := N.ordL_firstLimit hfirst hnum ▸ N.elem_omega hX homμ
  have hO₁ : X (M.ordL w₁) := elem_succSet hX hO₀ (M.ordL_succ hs₁) (M.ordL_stage l₁)
  have hO₂ : X (M.ordL w₂) := elem_succSet hX hO₁ (M.ordL_succ hs₂) (M.ordL_stage l₂)
  -- the stage of `x`
  jobtain ⟨u₁, u₂, hs, hu₂μ, hx₂, hx₁⟩ := exists_stage_step hμ (hX.1 x hxX)
  jcases M.lt_or_le u₂ ω₀ with hfin | hω₀u₂
  · exact finStage_in_elem noLast hμ hX hxX hs hu₂μ (hfirst u₂ hfin) hx₂ hx₁
  · jcases hω₀u₂ with hω₀u₂ | rfl
    · have hω₀u₁ : M.o.le ω₀ u₁ := hs.2 ω₀ hω₀u₂
      jcases M.lt_or_le u₁ w₂ with hu₁w₂ | hu₁w₂
      · -- `u₁` is `ω₀` or `ω₀ + 1`
        jcases hs₂.2 u₁ hu₁w₂ with h | rfl
        · jcases hs₁.2 u₁ h with h' | rfl
          · exact absurd' (M.not_lt_of_le hω₀u₁ h')
          · exact stageAt_of_isSucc hL₀ hs hx₂ hx₁
        · exact stageAt_of_isSucc hL₁ hs hx₂ hx₁
      · exact N.high_stage_in_elem noLast hcom hKc hK hμ l₂ hX (N.params_in (N.elem_codeSet hX homμ noLast hμ hK hKμ)
          (N.elem_omega hX homμ) (N.elem_numeral hX homμ) hO₂ hL₂) hxX hs hu₂μ hx₂ hx₁ hu₁w₂
    · exact absurd' (not_limit_of_succ hs hω₀)

end Constructible.Univ

namespace Constructible.UnivC

open Truth Constructible.Univ

variable [Truth] {V S : Type u} (M : UnivC V S)

/-- **Condensation for every elementary substructure** (canonical numerals): with the numerals
below the first nonzero limit `ω₀` and `ω ∈ L_{ω₀+1}`, every elementary substructure `X` of a
limit stage `L_μ`, `μ > ω₀`, is isomorphic to a stage `L_γ`, `γ ≤ μ`. -/
theorem condensation_iso_canonical (N : M.toUniv.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {ω₀ μ : V}
    (hω₀ : M.o.IsLimit ω₀) (hne : ∃ v, M.o.lt v ω₀) (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v)
    (hnum : ∀ k, M.stageLt ω₀ (N.numeral k)) (hom : M.o.le N.om ω₀) (hμ : M.o.IsLimit μ) (hω₀μ : M.o.lt ω₀ μ)
    {X : S → Prop} (hX : M.Elem X μ) : J (∃ γ, M.o.le γ μ ∧ M.IsoStage X γ) :=
  map (fun ⟨γ, hγ, h⟩ => ⟨γ, hγ, isoStage_of_J h⟩) (condensation_iso_stageClosed (elem_J hX)
    (N.stageClosed_canonical noLast hω₀ hne hfirst hnum hom hμ hω₀μ (elem_J hX)))

/-- **The condensation lemma**: relative to `[Truth]`, with unique choice and no last stage, every elementary
substructure of a limit stage `L_δ` is isomorphic to a stage `L_γ`, `γ ≤ δ`. The numerals are placed at the finite
stages (`WO.iota`, `ω` at the first nonzero limit `ω₀`); for `δ = ω₀` all elements have finite stages, above `ω₀` this
is `condensation_iso_canonical`. -/
theorem condensation (noLast : ∀ v, J (∃ w, M.o.lt v w)) : M.CondensationIso := by
  intro X δ hδ hX
  -- the least nonzero limit at or below `δ`, if any
  jcases em (∃ v, M.o.lt v δ) with hne | hne
  · jobtain ⟨ω₀, ⟨hω₀, hne₀⟩, hmin⟩ := Modal.exists_min M.o.lt M.o.wf
      (fun w => M.o.IsLimit w ∧ ∃ v, M.o.lt v w) (ret ⟨δ, hδ, hne⟩)
    have hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v := fun v hv w hw hl => hmin w hl (M.o.lt_of_le_of_lt hw hv)
    have hω₀δ : M.o.le ω₀ δ := le_of_not_lt (hmin δ ⟨hδ, hne⟩)
    jcases hω₀δ with hω₀δ | rfl
    · -- the numerals at the finite stages
      jobtain ⟨b₀, _, hb₀⟩ := Modal.exists_min M.o.lt M.o.wf (fun _ => True) (ret ⟨δ, trivial⟩)
      have hb₀ω : M.o.lt b₀ ω₀ := by
        obtain ⟨v, hv⟩ := hne₀
        exact M.o.lt_of_le_of_lt (le_of_not_lt (hb₀ v trivial)) hv
      letI := M.completeV
      let N : M.toUniv.NatStages := M.natStages (M.o.iota noLast b₀) (M.o.iota_mono noLast b₀) ω₀
        (M.o.iota_lt_limit noLast hω₀ hb₀ω)
      exact M.condensation_iso_canonical N noLast hω₀ hne₀ hfirst
        (fun k => N.numeral_stage k (N.lt_om k)) (M.o.le_refl ω₀) hδ hω₀δ hX
    · -- `δ = ω₀`: every element has a finite stage
      have hSC : M.StageClosed X := by
        intro x hxX
        show M.StageAt X x
        jobtain ⟨u₁, u₂, hs, hu₂μ, hx₂, hx₁⟩ := exists_stage_step hδ (hX.1 x hxX)
        exact finStage_in_elem noLast hδ hX hxX hs hu₂μ (hfirst u₂ hu₂μ) hx₂ hx₁
      exact condensation_iso_stageClosed hX hSC
  · -- `L_δ` is empty
    have hSC : M.StageClosed X := by
      intro x hxX
      show M.StageAt X x
      jobtain ⟨n, _, hn⟩ := hX.1 x hxX
      exact absurd' (hne ⟨_, hn⟩)
    exact condensation_iso_stageClosed hX hSC

/-- **Condensation for the constructible universe `U o` over any `Truth` with unique choice for the values.** -/
theorem condensation_values [HasUC.{u}] {W : Type u} (o : Modal.WO W) (noLast : ∀ w : W, J (∃ x, o.lt w x)) :
    (UnivC.values o).CondensationIso :=
  (UnivC.values o).condensation (Modal.val_noLast o noLast)

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

variable {W : Type u} {o : WO W} (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em in
/-- The numerals are von Neumann ordinals. -/
theorem isOrd_numeral (S : NatStages o) (k : Nat) : IsOrd o (numeral S k) := by
  recover em => (S.toUniv em).isOrd_numeral k

include em noLast in
/-- **Condensation for every elementary substructure** (canonical numerals): with the numerals
below the first nonzero limit `ω₀` and `ω ∈ L_{ω₀+1}`, every elementary substructure `X` of a
limit stage `L_μ`, `μ > ω₀`, is isomorphic to a stage `L_γ`, `γ ≤ μ`. -/
theorem condensation_iso_canonical (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)
    (S : NatStages o) {ω₀ μ : W} (hω₀ : o.IsLimit ω₀) (hne : ∃ v, o.lt v ω₀)
    (hfirst : ∀ v, o.lt v ω₀ → FinStage (o := o) v) (hnum : ∀ k, stageLt o ω₀ (numeral S k))
    (hom : o.le S.om ω₀) (hμ : o.IsLimit μ) (hω₀μ : o.lt ω₀ μ) {X : L o → Prop} (hX : Elem o X μ) :
    ∃ γ, o.le γ μ ∧ IsoStage o X γ := by
  recover em => (UnivC.classic em uc o).condensation_iso_canonical (S.toUniv em) noLast (ω₀ := ω₀) (μ := μ)
    hω₀ hne (by recover hfirst) hnum hom hμ hω₀μ (X := X) (by recover hX)

include em noLast in
/-- **The condensation lemma**: under `em` and `uc`, with no last stage,
every elementary substructure of a limit stage `L_δ` is isomorphic to a stage `L_γ`, `γ ≤ δ`. -/
theorem condensation (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) :
    CondensationIso o := by
  recover em => (UnivC.classic em uc o).condensation noLast

/-- **`L.CondensationIso` for the stages `ω · ω` above `ω`**: every elementary substructure of a
limit stage `L_μ` of `L (ω · ω)`, `μ > ω`, is isomorphic to a stage. -/
theorem condensation_iso_lex (em : ∀ p : Prop, p ∨ ¬ p)
    (uc : ∀ α : Type, Subsingleton α → Nonempty α → α) (X : L lexWO → Prop) (μ : Nat × Nat)
    (hμ : lexWO.IsLimit μ) (h1μ : lexWO.lt (1, 0) μ) (hX : Elem lexWO X μ) :
    ∃ γ, lexWO.le γ μ ∧ IsoStage lexWO X γ := by
  obtain ⟨h1, h2, h3, h4⟩ := lexStages_canonical
  exact condensation_iso_canonical em (fun v => ⟨(v.1 + 1, 0), Or.inl (Nat.lt_succ_self _)⟩) uc
    lexStages h1 ⟨(0, 0), Or.inl Nat.zero_lt_one⟩ h2 h3 h4 hμ h1μ hX

end Constructible.Hierarchy.L
