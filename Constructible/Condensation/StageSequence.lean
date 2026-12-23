/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.SequenceParameter
import Constructible.StageFormula.FiniteStageFormula

/-!
# The whole sequence `⟨L_w | w ≤ v⟩` and condensation for Skolem hulls

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical
statements are recovered at `Univ.classic em o`.

The numerals are *canonical* when they lie in `L_{ω₀}`, `ω₀` the first nonzero limit, and
`ω ∈ L_{ω₀ + 1}`.

* `N.exists_codes_canonical`: for canonical numerals, the set `K` of the codes of formulas lies in the
  second stage `c₁` above `ω₀`. The codes lie in every limit stage containing the numerals
  (`N.code_stage_num`), and `K` is defined over the stage `ω₀ + 1`, which contains `ω`
  (`N.exists_codeSet_num`);
* `extend_seq`: the sequence extends through successor stages;
* `exists_fullSeq`: **for canonical numerals, `⟨L_w | w ≤ v⟩` lies in every limit stage above
  `v`** (finite stages by `exists_seq_firstLimit`, two successor steps to the stage `c₁` of
  `K`, then `exists_fSeq` from `c₁`);
* `condensation_iso_hull`: **condensation for Skolem hulls**: for every `B`, the Skolem hull of
  `B` together with `⟨L_w | w ≤ c₁⟩`, `K`, `ω`, the numerals, `ordL c₁` and `L_{c₁}` in a limit
  stage `L_μ` is isomorphic to a stage `L_γ`, `γ ≤ μ`.

Counterpart: Devlin, *Constructibility*, II.2 and II.5, Lemma 5.2; Jech, *Set Theory*,
Lemma 13.17.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- A successor stage is not a limit. -/
theorem not_limit_of_succ {x y : V} (hs : M.o.IsSucc x y) (hl : M.o.IsLimit y) : J False := by
  jobtain ⟨v', h1, h2⟩ := hl x hs.1
  exact M.not_lt_of_le (hs.2 v' h2) h1

/-- **The sequence extends through successor stages**: from `⟨L_w | w ≤ a⟩` in every limit stage
above `a` to `⟨L_w | w ≤ v⟩` for `v ≥ a` with no limit in `(a, v]`. -/
theorem extend_seq {a : V}
    (hbase : ∀ μ, M.o.IsLimit μ → M.o.lt a μ → J (∃ F, M.IsSeqOn (fun w => M.o.le w a) F ∧ M.stageLt μ F)) (v : V) :
    M.o.le a v → (∀ w, M.o.lt a w → M.o.le w v → M.o.IsLimit w → J False) →
      ∀ μ, M.o.IsLimit μ → M.o.lt v μ → J (∃ F, M.IsSeqOn (fun w => M.o.le w v) F ∧ M.stageLt μ F) := by
  refine M.o.wf.induction (C := fun v => M.o.le a v → (∀ w, M.o.lt a w → M.o.le w v → M.o.IsLimit w → J False) →
      ∀ μ, M.o.IsLimit μ → M.o.lt v μ → J (∃ F, M.IsSeqOn (fun w => M.o.le w v) F ∧ M.stageLt μ F)) v
    fun v ih hav hnl μ hμ hvμ => ?_
  jcases hav with hav | rfl
  · jcases M.stage_cases v with hmin | ⟨v', hv'⟩ | ⟨hlim, _⟩
    · exact absurd' (hmin a hav)
    · jobtain ⟨G, hG, hGμ⟩ := ih v' hv'.1 (hv'.2 a hav) (fun w h1 h2 =>
        hnl w h1 (M.o.le_of_lt (M.o.lt_of_le_of_lt h2 hv'.1))) μ hμ (M.o.trans hv'.1 hvμ)
      refine seq_insert hμ hvμ hG hGμ fun w => ⟨fun h => ?_, map ?_⟩
      · jobtain h := h
        exact map (Or.imp (fun h => hv'.2 w h) id) h
      · rintro (h | rfl)
        · exact M.o.le_of_lt (M.o.lt_of_le_of_lt h hv'.1)
        · exact M.o.le_refl w
    · exact absurd' (hnl v hav (M.o.le_refl v) hlim)
  · exact hbase μ hμ hvμ

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {ω₀ : V} (hω₀ : M.o.IsLimit ω₀)
  (hnum : ∀ k, M.stageLt ω₀ (N.numeral k)) (hom : M.o.le N.om ω₀)

include noLast hω₀ hnum hom

/-- **For canonical numerals, the codes form a set at the second stage above `ω₀`**, and there is
no limit between `ω₀` and that stage. -/
theorem exists_codes_canonical :
    J (∃ c₁ K, M.o.lt N.om c₁ ∧ M.o.lt ω₀ c₁ ∧ (∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) ∧ M.stageLt c₁ K ∧
      ∀ w, M.o.lt ω₀ w → M.o.le w c₁ → M.o.IsLimit w → J False) := by
  jobtain ⟨x₁, hx₁⟩ := noLast ω₀
  jobtain ⟨w₁, hs₁, _⟩ := M.exists_isSucc hx₁
  jobtain ⟨x₂, hx₂⟩ := noLast w₁
  jobtain ⟨w₂, hs₂, _⟩ := M.exists_isSucc hx₂
  jobtain ⟨K, hK, hKst⟩ := N.exists_codeSet_num noLast hω₀ hnum (M.o.le_of_lt hs₁.1)
    (N.omega_stage (M.o.lt_of_le_of_lt hom hs₁.1))
  refine ret ⟨w₂, K, M.o.lt_of_le_of_lt hom (M.o.trans hs₁.1 hs₂.1), M.o.trans hs₁.1 hs₂.1, hK,
    hKst w₂ hs₂.1, fun w hw hw₂ hl => ?_⟩
  jcases hw₂ with hw₂ | rfl
  · jcases hs₂.2 w hw₂ with h | rfl
    · exact M.not_lt_of_le (hs₁.2 w h) hw
    · exact not_limit_of_succ hs₁ hl
  · exact not_limit_of_succ hs₂ hl

/-- **For canonical numerals, `⟨L_w | w ≤ v⟩` lies in every limit stage above `v`.** -/
theorem exists_fullSeq (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v) (v μ : V) (hμ : M.o.IsLimit μ)
    (hvμ : M.o.lt v μ) : J (∃ F, M.IsSeqOn (fun w => M.o.le w v) F ∧ M.stageLt μ F) := by
  jobtain ⟨c₁, K, hcom, hω₀c, hK, hKc, hnl⟩ := N.exists_codes_canonical noLast hω₀ hnum hom
  have hbase := fun μ hμ hμ' => exists_seq_firstLimit noLast hω₀ hfirst (μ := μ) hμ hμ'
  jcases M.lt_or_le v ω₀ with hv | hω₀v
  · exact exists_finSeq v (hfirst v hv) μ hμ hvμ
  · jcases M.lt_or_le c₁ v with hcv | hvc
    · -- above `c₁`: the sequence up to `c₁` and the one from `c₁`
      jobtain ⟨F₁, hF₁, hF₁μ⟩ := extend_seq hbase c₁ (M.o.le_of_lt hω₀c) hnl μ hμ (M.o.trans hcv hvμ)
      jobtain ⟨F₂, hF₂, hF₂μ⟩ := N.exists_fSeq noLast hcom hKc hK v (M.o.le_of_lt hcv) μ hμ hvμ
      jobtain ⟨F, hF, hFμ⟩ := M.lim_union hμ hF₁μ hF₂μ
      refine ret ⟨F, fun p => (hF p).trans ⟨fun h => ?_, fun h => ?_⟩, hFμ⟩
      · jcases h with h | h
        · exact map (fun ⟨w, hw, hp⟩ => ⟨w, M.o.le_of_lt (M.o.lt_of_le_of_lt hw hcv), hp⟩) ((hF₁ p).1 h)
        · exact map (fun ⟨w, hw, hp⟩ => ⟨w, hw.2, hp⟩) ((hF₂ p).1 h)
      · jobtain ⟨w, hw, hp⟩ := h
        jcases M.lt_or_le w c₁ with h | h
        · exact ret (Or.inl ((hF₁ p).2 (ret ⟨w, M.o.le_of_lt h, hp⟩)))
        · exact ret (Or.inr ((hF₂ p).2 (ret ⟨w, ⟨h, hw⟩, hp⟩)))
    · exact extend_seq hbase v hω₀v (fun w h1 h2 => hnl w h1 (stage_le_trans h2 hvc)) μ hμ hvμ

end NatStages

end Constructible.Univ

/-! ## Condensation for Skolem hulls -/

namespace Constructible.UnivC

open Truth Constructible.Univ

variable [Truth] {V S : Type u} {M : UnivC V S}

/-- **Condensation for Skolem hulls** (canonical numerals): there is a stage `c₁` above `ω` with the
set `K` of the codes of formulas as an element of `L_{c₁}` such that, for every limit stage `L_μ` above
`c₁` and every `B`, the Skolem hull in `L_μ` of `B` together with `⟨L_w | w ≤ c₁⟩`, `K`, `ω`, the
numerals, `ordL c₁` and `L_{c₁}` is isomorphic to a stage `L_γ`, `γ ≤ μ`. -/
theorem condensation_iso_hull (N : M.toUniv.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {ω₀ : V}
    (hω₀ : M.o.IsLimit ω₀) (hfirst : ∀ v, M.o.lt v ω₀ → M.FinStage v)
    (hnum : ∀ k, M.stageLt ω₀ (N.numeral k)) (hom : M.o.le N.om ω₀) :
    J (∃ c₁ K, M.o.lt N.om c₁ ∧ (∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) ∧ M.stageLt c₁ K ∧
      ∀ μ, M.o.IsLimit μ → M.o.lt c₁ μ → J (∃ F, M.IsSeqOn (fun w => M.o.le w c₁) F ∧ M.stageLt μ F ∧
        ∀ B : S → Prop, J (∃ γ, M.o.le γ μ ∧ M.IsoStage (M.Hull μ (fun x => B x ∨ x = F ∨
          x = K ∨ x = N.omega ∨ (∃ k, x = N.numeral k) ∨ x = M.ordL c₁ ∨ x = M.stageSet c₁)) γ))) := by
  jobtain ⟨c₁, K, hcom, _, hK, hKc, _⟩ := N.exists_codes_canonical noLast hω₀ hnum hom
  refine ret ⟨c₁, K, hcom, hK, hKc, fun μ hμ hcμ => ?_⟩
  refine map (fun ⟨F, hF, hFμ⟩ => ⟨F, hF, hFμ, fun B => ?_⟩) (N.exists_fullSeq noLast hω₀ hnum hom hfirst c₁ μ hμ hcμ)
  have homμ : M.o.lt N.om μ := M.o.trans hcom hcμ
  exact condensation_iso_seq N noLast hcom hK hKc hF hμ hcμ (M.hull_elem μ _)
    (.base (Or.inr (Or.inl rfl)) hFμ)
    (.base (Or.inr (Or.inr (Or.inl rfl))) (M.stageLt_mono (M.o.le_of_lt hcμ) hKc))
    (.base (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (N.omega_stage homμ))
    (fun k => .base (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))) (N.numeral_stage_om homμ k))
    (.base (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (M.ordL_stage hcμ))
    (.base (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (M.stageSet_stage hcμ))

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

variable {W : Type u} {o : WO W} (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `F` is the function `⟨L_w | w ≤ v⟩`. -/
def IsSeq0 (v : W) (F : L o) : Prop :=
  ∀ p, mem o p F ↔ ∃ w, o.le w v ∧ IsPair o p (ordL o w) (stageSet o w)

/-- A successor stage is not a limit. -/
theorem not_limit_of_succ {x y : W} (hs : o.IsSucc x y) : ¬ o.IsLimit y := by
  intro hl
  obtain ⟨v', h1, h2⟩ := hl x hs.1
  rcases hs.2 v' h2 with h3 | h3
  · exact o.irrefl _ (o.trans h1 h3)
  · subst h3
    exact o.irrefl _ h1

include em noLast in
/-- **For canonical numerals, the codes form a set at the second stage above `ω₀`**, and there is
no limit between `ω₀` and that stage. -/
theorem exists_codes_canonical {ω₀ : W} (hω₀ : o.IsLimit ω₀)
    (hnum : ∀ k, stageLt o ω₀ (numeral S k)) (hom : o.le S.om ω₀) :
    ∃ c₁ K, o.lt S.om c₁ ∧ o.lt ω₀ c₁ ∧ (∀ d, mem o d K ↔ ∃ φ, IsCode S d φ) ∧ stageLt o c₁ K ∧
      ∀ w, o.lt ω₀ w → o.le w c₁ → ¬ o.IsLimit w := by
  recover em => (S.toUniv em).exists_codes_canonical noLast (ω₀ := ω₀) hω₀ hnum hom

include em noLast in
/-- **For canonical numerals, `⟨L_w | w ≤ v⟩` lies in every limit stage above `v`.** -/
theorem exists_fullSeq {ω₀ : W} (hω₀ : o.IsLimit ω₀)
    (hfirst : ∀ v, o.lt v ω₀ → FinStage (o := o) v)
    (hnum : ∀ k, stageLt o ω₀ (numeral S k)) (hom : o.le S.om ω₀) :
    ∀ v μ, o.IsLimit μ → o.lt v μ → ∃ F, IsSeq0 (o := o) v F ∧ stageLt o μ F := by
  recover em => (S.toUniv em).exists_fullSeq noLast (ω₀ := ω₀) hω₀ hnum hom (by recover hfirst)

include em noLast in
/-- **Condensation for Skolem hulls** (canonical numerals): there is a stage `c₁` above `ω` with the
set `K` of the codes of formulas as an element of `L_{c₁}` such that, for every limit stage `L_μ` above
`c₁` and every `B`, the Skolem hull in `L_μ` of `B` together with `⟨L_w | w ≤ c₁⟩`, `K`, `ω`, the
numerals, `ordL c₁` and `L_{c₁}` is isomorphic to a stage `L_γ`, `γ ≤ μ`. -/
theorem condensation_iso_hull (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) {ω₀ : W}
    (hω₀ : o.IsLimit ω₀) (hfirst : ∀ v, o.lt v ω₀ → FinStage (o := o) v)
    (hnum : ∀ k, stageLt o ω₀ (numeral S k)) (hom : o.le S.om ω₀) :
    ∃ c₁ K, o.lt S.om c₁ ∧ (∀ d, mem o d K ↔ ∃ φ, IsCode S d φ) ∧ stageLt o c₁ K ∧
      ∀ μ, o.IsLimit μ → o.lt c₁ μ → ∃ F, IsSeq0 (o := o) c₁ F ∧ stageLt o μ F ∧
        ∀ B : L o → Prop, ∃ γ, o.le γ μ ∧ IsoStage o (Hull o em uc μ (fun x => B x ∨ x = F ∨
          x = K ∨ x = omega S ∨ (∃ k, x = numeral S k) ∨ x = ordL o c₁ ∨ x = stageSet o c₁)) γ := by
  obtain ⟨c₁, K, hcom, _, hK, hKc, _⟩ := exists_codes_canonical em noLast S hω₀ hnum hom
  refine ⟨c₁, K, hcom, hK, hKc, fun μ hμ hcμ => ?_⟩
  obtain ⟨F, hF, hFμ⟩ := exists_fullSeq em noLast S hω₀ hfirst hnum hom c₁ μ hμ hcμ
  refine ⟨F, hF, hFμ, fun B => ?_⟩
  have homμ : o.lt S.om μ := o.trans hcom hcμ
  generalize hH : Hull o em uc μ (fun x => B x ∨ x = F ∨ x = K ∨ x = omega S ∨
    (∃ k, x = numeral S k) ∨ x = ordL o c₁ ∨ x = stageSet o c₁) = X
  have hX : Elem o X μ := hH ▸ hull_elem o em uc μ _
  have base : ∀ {x : L o}, (B x ∨ x = F ∨ x = K ∨ x = omega S ∨ (∃ k, x = numeral S k) ∨ x = ordL o c₁ ∨
      x = stageSet o c₁) → stageLt o μ x → X x := fun h h' => hH ▸ hull_base o em uc h h'
  have h₁ : X F := base (Or.inr (Or.inl rfl)) hFμ
  have h₂ : X K := base (Or.inr (Or.inr (Or.inl rfl))) (stageLt_mono o (o.le_of_lt hcμ) hKc)
  have h₃ : X (omega S) := base (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ⟨_, rfl, homμ⟩
  have h₄ : ∀ k, X (numeral S k) := fun k =>
    base (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))) (numeral_lt homμ k)
  have h₅ : X (ordL o c₁) := base (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (ordL_stage o hcμ)
  have h₆ : X (stageSet o c₁) :=
    base (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (stageSet_stage o hcμ)
  recover em => UnivC.condensation_iso_seq (M := UnivC.classic em uc o) (S.toUniv em) noLast (c := c₁) (μ := μ) hcom
    (K := K) (F := F) (by recover hK) hKc hF hμ hcμ (X := X) (by recover hX) h₁ h₂ h₃ h₄ h₅ h₆

end Constructible.Hierarchy.L
