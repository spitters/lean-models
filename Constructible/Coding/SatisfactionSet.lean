/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.TarskiSound

/-!
# The satisfaction relation of a set is a set

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`.

For a set `A` in a limit stage `w` above `ω`, and a later limit stage `w₂`:

* `exists_exact`: for every formula `ψ` with code `d`, some code-closed `C ∋ d` and a relation
  `t` exact on `C` (the satisfaction relation of `(A, ∈)` at the codes in `C`) lie in `L_{w₂}`. They
  are built by induction on `ψ`, adding to the union of the relations of the immediate subformulas
  the layer `{(d, s) | s ∈ X, Tarski's clauses at (d, s)}` (separation over a stage with
  `clauseF`).
* `exists_satSet_rel`: **the satisfaction relation of `(A, ∈)` is a set `T`**: for every
  code `d` of a formula `ψ` and every code `s` of a list `v` over `A`, `(d, s) ∈ T` iff
  `(A, ∈) ⊨ ψ[v]`. `T` is defined over `L_{w₂}` by "some correct relation on a code-closed set
  contains the pair" (`L.satT`, from `correctF`), and `correct_sound` makes every correct relation agree with
  satisfaction.

The clauses are the `Δ₀` formula `clauseF`; the internal valuations are functions from numerals. The
internal `Def` is in `Constructible.Coding.DefinablePowerSet`, the formula `y = L_β` in
`Constructible.StageFormula.FromStageSequence`.

Counterpart: Devlin, *Constructibility*, I.9 (`Sat` is `Δ₁^{ZF⁻}`); Paulson, Isabelle/ZF
`Satisfies_absolute.thy` and `DPow_absolute.thy`; Jech, *Set Theory*, Lemma 13.14.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy.L

/-- `0 ↦ 2`, `1 ↦ 0`, `k + 2 ↦ k + 3`: `clauseF` read over `s :: p :: [d, t, C, V, M, ω, 0 … 4]`. -/
def layRen : Nat → Nat
  | 0 => 2
  | 1 => 0
  | k + 2 => k + 3

/-- Over `p :: [d, t, C, V, M, ω, 0 … 4]`: `p = (d, s)` for some `s ∈ V` satisfying the clauses. -/
def layF : Form := Form.bex 4 (.and (Form.fPair 1 2 0) (Form.rename layRen clauseF))

theorem delta0_layF : Form.Delta0 layF :=
  Form.delta0_bex (.and (Form.delta0_fPair _ _ _) (Form.delta0_rename delta0_clauseF _))

/-- `0 ↦ 0`, `1 ↦ 1`, `k + 2 ↦ k + 3`: `correctF` read over `[t, C, p, V, M, ω, 0 … 4]`. -/
def tRen : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => k + 3

/-- Over `[t, C, p, V, M, ω, 0 … 4]`: `t` is correct on `C`, and `p = (d, s) ∈ t` with `d ∈ C`,
`s ∈ V`. -/
def satG : Form :=
  .and (Form.rename tRen correctF) (Form.bex 1 (Form.bex 4 (.and (Form.fPair 4 1 0) (fRel 2 1 0))))

theorem delta0_satG : Form.Delta0 satG :=
  .and (Form.delta0_rename delta0_correctF _)
    (Form.delta0_bex (Form.delta0_bex (.and (Form.delta0_fPair _ _ _) (delta0_fRel _ _ _))))

/-- Over `p :: [V, M, ω, 0 … 4]`: some `C` and `t` satisfy `satG`. -/
def satT : Form := .ex (.ex satG)

end Constructible.Hierarchy.L

namespace Constructible.Univ

open Hierarchy (Form clauseF correctF)
open Hierarchy.L (IsImmSub layRen layF delta0_layF tRen satG delta0_satG satT)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-! ## Limit stages -/

/-- **Limit stages are closed under binary unions.** -/
theorem lim_union {w : V} (hw : M.o.IsLimit w) {a b : S} (ha : M.stageLt w a) (hb : M.stageLt w b) :
    J (∃ c, (∀ z, M.mem z c ↔ J (M.mem z a ∨ M.mem z b)) ∧ M.stageLt w c) := by
  jobtain ⟨v, hvw, hav, hbv⟩ := M.lim_stage2 hw ha hb
  jobtain ⟨c, hd, hc⟩ := M.exists_defines v (.or (.mem 0 1) (.mem 0 2)) [a, b] (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hav
    · exact hbv)
  refine ret ⟨c, fun z => ?_, hc w hvw⟩
  rw [hd.2 z, Sat, SatR_or, SatR_mem01, SatR_mem02]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jcases h with h | h
  · exact M.trans_stage hav h
  · exact M.trans_stage hbv h

/-- The sets of a list in a nonzero limit stage lie in a common earlier stage. -/
theorem lim_stage_list {w : V} (hw : M.o.IsLimit w) :
    ∀ l : List S, (∀ x ∈ l, M.stageLt w x) → J (∃ v, M.o.lt v w) →
      J (∃ v, M.o.lt v w ∧ ∀ x ∈ l, M.stageLt v x) := by
  intro l
  induction l with
  | nil => exact fun _ h => map (fun ⟨v, hv⟩ => ⟨v, hv, fun _ h => (List.not_mem_nil h).elim⟩) h
  | cons x l ih =>
    intro hl hne
    jobtain ⟨v, hvw, hv⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hne
    jobtain ⟨n, hn, hnw⟩ := hl x List.mem_cons_self
    jobtain ⟨c, hc, hnc, hvc⟩ := M.o.exists_max_lt hnw hvw
    jobtain ⟨v', hcv', hv'w⟩ := hw c hc
    refine ret ⟨v', hv'w, fun y hy => ?_⟩
    cases hy with
    | head => exact ret ⟨n, hn, M.o.lt_of_le_of_lt hnc hcv'⟩
    | tail _ hy => exact M.stageLt_mono (M.o.le_of_lt (M.o.lt_of_le_of_lt hvc hcv')) (hv y hy)

variable {M}

/-- If `t = t₁ ∪ t₂`, then `t` relates `d` and `s` iff `t₁` or `t₂` does. -/
theorem rel_union {t t₁ t₂ : S} (ht : ∀ z, M.mem z t ↔ J (M.mem z t₁ ∨ M.mem z t₂)) (d s : S) :
    M.Rel t d s ↔ J (M.Rel t₁ d s ∨ M.Rel t₂ d s) := by
  constructor
  · intro h
    jobtain ⟨p, hp, hpds⟩ := h
    jcases (ht p).1 hp with hp | hp
    · exact ret (Or.inl (ret ⟨p, hp, hpds⟩))
    · exact ret (Or.inr (ret ⟨p, hp, hpds⟩))
  · intro h
    jcases h with h | h
    · exact map (fun ⟨p, hp, hpds⟩ => ⟨p, (ht p).2 (ret (Or.inl hp)), hpds⟩) h
    · exact map (fun ⟨p, hp, hpds⟩ => ⟨p, (ht p).2 (ret (Or.inr hp)), hpds⟩) h

namespace NatStages

variable (N : M.NatStages)

/-- The closedness clause of one element. -/
def ClosedAt (C d : S) : Prop := J (
    (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ i, M.mem i N.omega ∧ ∃ j, M.mem j N.omega ∧ M.IsPair d (N.numeral 0) q ∧
      M.IsPair q i j) ∨
    (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ i, M.mem i N.omega ∧ ∃ j, M.mem j N.omega ∧ M.IsPair d (N.numeral 1) q ∧
      M.IsPair q i j) ∨
    (∃ d', M.mem d' C ∧ M.IsPair d (N.numeral 2) d') ∨
    (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ d₁, M.mem d₁ C ∧ ∃ d₂, M.mem d₂ C ∧ M.IsPair d (N.numeral 3) q ∧
      M.IsPair q d₁ d₂) ∨
    (∃ d', M.mem d' C ∧ M.IsPair d (N.numeral 4) d'))

instance (C d : S) : Closed (N.ClosedAt C d) := inferInstanceAs (Closed (J _))

theorem closedS_iff {C : S} : N.ClosedS C ↔ ∀ d, M.mem d C → N.ClosedAt C d := Iff.rfl

/-- The invariant of the construction: `C` code-closed, all its members codes, `t ⊆ C × X`, and
`t` the satisfaction relation at the codes in `C`. -/
def IsExactOn (A X t C : S) : Prop :=
  N.ClosedS C ∧ (∀ d, M.mem d C → J (∃ ψ, N.IsCode d ψ)) ∧
    (∀ p, M.mem p t → J (∃ d s, M.mem d C ∧ M.mem s X ∧ M.IsPair p d s)) ∧
    ∀ d ψ, M.mem d C → N.IsCode d ψ → ∀ s v, N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel t d s ↔ M.SatIn A ψ v)

instance (A X t C : S) : Closed (N.IsExactOn A X t C) := inferInstanceAs (Closed (_ ∧ _ ∧ _ ∧ _))

/-- One element's closedness clause transfers to a larger set. -/
theorem closed_elem_mono {C C' d : S} (hCC' : ∀ z, M.mem z C → M.mem z C') :
    N.ClosedAt C d → N.ClosedAt C' d :=
  map (Or.imp id (Or.imp id (Or.imp (fun ⟨d', hd', h⟩ => ⟨d', hCC' d' hd', h⟩)
    (Or.imp (fun ⟨u, hu, q, hq, d₁, hd₁, d₂, hd₂, h⟩ => ⟨u, hu, q, hq, d₁, hCC' d₁ hd₁, d₂, hCC' d₂ hd₂, h⟩)
      fun ⟨d', hd', h⟩ => ⟨d', hCC' d' hd', h⟩))))

/-- The empty set is code-closed. -/
theorem closed_zero : N.ClosedS (N.numeral 0) := fun d hd => absurd' (N.numeral_zero d hd)

/-- The union of two code-closed sets is code-closed. -/
theorem closed_union {C C₁ C₂ : S} (hC : ∀ z, M.mem z C ↔ J (M.mem z C₁ ∨ M.mem z C₂)) (h₁ : N.ClosedS C₁)
    (h₂ : N.ClosedS C₂) : N.ClosedS C := by
  refine N.closedS_iff.2 fun d hd => ?_
  jcases (hC d).1 hd with hd | hd
  · exact N.closed_elem_mono (fun z hz => (hC z).2 (ret (Or.inl hz))) (h₁ d hd)
  · exact N.closed_elem_mono (fun z hz => (hC z).2 (ret (Or.inr hz))) (h₂ d hd)

/-- The parameters `ω, 0 … 4` lie in every stage above `om`. -/
theorem params_stage {w : V} (hom : M.o.lt N.om w) :
    ∀ x ∈ [N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4], M.stageLt w x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact N.omega_stage hom
  all_goals exact N.numeral_stage_om hom _

/-- Codes of formulas lie in every limit stage containing the numerals. -/
theorem code_stage_num {w : V} (hw : M.o.IsLimit w) (nuw : ∀ k, M.stageLt w (N.numeral k)) :
    ∀ ψ d, N.IsCode d ψ → M.stageLt w d := by
  have pairw : ∀ {p x y : S}, M.IsPair p x y → M.stageLt w x → M.stageLt w y → M.stageLt w p := by
    intro p x y hp hx hy
    jobtain ⟨p', hp', hp'w⟩ := M.lim_pair hw hx hy
    exact (M.pair_unique hp hp') ▸ hp'w
  intro ψ
  induction ψ with
  | mem i j =>
    intro d hd
    jobtain ⟨q, hdq, hq⟩ := hd
    exact pairw hdq (nuw 0) (pairw hq (nuw i) (nuw j))
  | eq i j =>
    intro d hd
    jobtain ⟨q, hdq, hq⟩ := hd
    exact pairw hdq (nuw 1) (pairw hq (nuw i) (nuw j))
  | neg φ ih =>
    intro d hd
    jobtain ⟨d', hdd', hd'⟩ := hd
    exact pairw hdd' (nuw 2) (ih d' hd')
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro d hd
    jobtain ⟨q, d₁, d₂, hdq, hq, hd₁, hd₂⟩ := hd
    exact pairw hdq (nuw 3) (pairw hq (ih₁ d₁ hd₁) (ih₂ d₂ hd₂))
  | ex φ ih =>
    intro d hd
    jobtain ⟨d', hdd', hd'⟩ := hd
    exact pairw hdd' (nuw 4) (ih d' hd')

/-- Codes of formulas lie in every limit stage above `ω`. -/
theorem code_stage {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) :
    ∀ ψ d, N.IsCode d ψ → M.stageLt w d := N.code_stage_num hw (N.numeral_stage_om hom)

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- The closedness clause of a code whose immediate subcodes are in `C`. -/
theorem closed_of_code {C d : S} (ψ : Form) (hd : N.IsCode d ψ)
    (hsub : ∀ χ d', N.IsCode d' χ → IsImmSub χ ψ → M.mem d' C) : N.ClosedAt C d := by
  have hω := N.numeral_omega
  cases ψ with
  | mem i j =>
    jobtain ⟨q, hdq, hq⟩ := hd
    jobtain ⟨u, hu, hqu⟩ := double_mem_pair noLast hdq
    exact ret (Or.inl ⟨u, hu, q, hqu, _, hω i, _, hω j, hdq, hq⟩)
  | eq i j =>
    jobtain ⟨q, hdq, hq⟩ := hd
    jobtain ⟨u, hu, hqu⟩ := double_mem_pair noLast hdq
    exact ret (Or.inr (Or.inl ⟨u, hu, q, hqu, _, hω i, _, hω j, hdq, hq⟩))
  | neg φ =>
    jobtain ⟨d', hdd', hd'⟩ := hd
    exact ret (Or.inr (Or.inr (Or.inl ⟨d', hsub φ d' hd' rfl, hdd'⟩)))
  | and φ₁ φ₂ =>
    jobtain ⟨q, d₁, d₂, hdq, hq, hd₁, hd₂⟩ := hd
    jobtain ⟨u, hu, hqu⟩ := double_mem_pair noLast hdq
    exact ret (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, q, hqu, d₁, hsub φ₁ d₁ hd₁ (Or.inl rfl), d₂,
      hsub φ₂ d₂ hd₂ (Or.inr rfl), hdq, hq⟩))))
  | ex φ =>
    jobtain ⟨d', hdd', hd'⟩ := hd
    exact ret (Or.inr (Or.inr (Or.inr (Or.inr ⟨d', hsub φ d' hd' rfl, hdd'⟩))))

omit noLast in
/-- **Induction along codes**: a property of codes that passes from the immediate subcodes to the code holds at
every code. -/
theorem code_induction {P : S → Prop} (h : ∀ ψ d, N.IsCode d ψ → (∀ χ d', N.IsCode d' χ → IsImmSub χ ψ → P d') → P d) :
    ∀ ψ d, N.IsCode d ψ → P d := by
  intro ψ
  induction ψ with
  | mem i j => exact fun d hd => h _ d hd fun _ _ _ h => absurd h id
  | eq i j => exact fun d hd => h _ d hd fun _ _ _ h => absurd h id
  | neg φ ih => exact fun d hd => h _ d hd fun χ d' hd' hχ => ih d' (by subst hχ; exact hd')
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine fun d hd => h _ d hd fun χ d' hd' hχ => ?_
    rcases hχ with rfl | rfl
    · exact ih₁ d' hd'
    · exact ih₂ d' hd'
  | ex φ ih => exact fun d hd => h _ d hd fun χ d' hd' hχ => ih d' (by subst hχ; exact hd')

section Exact

variable {A X : S} (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
  (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))

include hX hcode in
/-- The invariant gives a correct relation. -/
theorem isExactOn_correct {t C : S} (h : N.IsExactOn A X t C) :
    M.CorrectSem t C X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4) := by
  obtain ⟨hC, hcodes, _, hex⟩ := h
  refine ⟨hC, fun d hd s hs => ?_⟩
  jobtain ⟨ψ, hψ⟩ := hcodes d hd
  jobtain ⟨v, hv, hsv⟩ := (hX s).1 hs
  refine (hex d ψ hd hψ s v hsv hv).trans
    (N.clause_iff noLast hX hcode ψ d hψ (fun χ d' hd' hχ => ?_) s v hsv hv).symm
  have hd'C := N.closed_sub noLast hC hd ψ hψ χ d' hd' hχ
  exact ⟨hd'C, fun s' v' hs' hv' => hex d' χ hd'C hd' s' v' hs' hv'⟩

/-! ## The layers -/

/-- **The layer of a code** `d` over `t` and `C`, as a set of a limit stage. -/
theorem exists_layer {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) (hAw : M.stageLt w A)
    (hXw : M.stageLt w X) {d t C : S} (hd : M.stageLt w d) (ht : M.stageLt w t) (hC : M.stageLt w C) :
    J (∃ Y, (∀ p, M.mem p Y ↔ J (∃ s, M.mem s X ∧ M.IsPair p d s ∧ N.ClauseS A X d s t C)) ∧
      M.stageLt w Y) := by
  let ps : List S := [d, t, C, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]
  have hps : ∀ x ∈ ps, M.stageLt w x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | hx
    · exact hd
    · exact ht
    · exact hC
    · exact hXw
    · exact hAw
    · exact N.params_stage hom x (by simpa using hx)
  jobtain ⟨v₀, hv₀w, hv₀⟩ := M.lim_stage_list hw ps hps (ret ⟨N.om, hom⟩)
  jobtain ⟨v₁, hv₀₁, hv₁w⟩ := hw v₀ hv₀w
  jobtain ⟨v, hv₁v, hvw⟩ := hw v₁ hv₁w
  have hv0v : M.o.lt v₀ v := M.o.trans hv₀₁ hv₁v
  jobtain ⟨Y, hY, hYw⟩ := M.exists_defines v layF ps
    (fun x hx => M.stageLt_mono (M.o.le_of_lt hv0v) (hv₀ x hx))
  have hR := M.reflects_delta0 delta0_layF v
  have sem : ∀ p, M.SatU layF (p :: ps) ↔
      J (∃ s, M.mem s X ∧ M.IsPair p d s ∧ N.ClauseS A X d s t C) := fun p =>
    satJ_bex rfl fun s => satJ_and (satJ_of (M.sat_fPair noLast rfl rfl rfl))
      (satJ_of (satU_rename
        [d, s, t, C, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] (fun j => by
        match j with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl) (M.sat_clauseF noLast ..)))
  refine ret ⟨Y, fun p => ?_, hYw w hvw⟩
  have hval : M.stageLt v p → ∀ x ∈ p :: ps, M.stageLt v x := by
    intro hp x hx
    cases hx with
    | head => exact hp
    | tail _ hx => exact M.stageLt_mono (M.o.le_of_lt hv0v) (hv₀ x hx)
  rw [hY.2 p]
  constructor
  · rintro ⟨hp, h⟩
    exact (sem p).1 ((hR _ (hval hp)).1 h)
  · intro h
    have hpv : M.stageLt v p := by
      jobtain ⟨s, hs, hp, _⟩ := h
      have hsv : M.stageLt v₀ s := M.trans_stage (hv₀ X (by simp [ps])) hs
      jobtain ⟨p', hp', hp'v⟩ := M.exists_pair_at hv₀₁ (hv₀ d (by simp [ps])) hsv
      exact (M.pair_unique hp hp') ▸ hp'v v hv₁v
    exact ⟨hpv, (hR _ (hval hpv)).2 ((sem p).2 h)⟩

/-! ## The construction by induction on formulas -/

/-- A pair of `t` has its first component in `C`. -/
theorem isExactOn_dom {t C d s : S} (h : N.IsExactOn A X t C) (hr : M.Rel t d s) : M.mem d C := by
  jobtain ⟨p, hp, hpds⟩ := hr
  jobtain ⟨d', s', hd', _, h⟩ := h.2.2.1 p hp
  obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpds h
  exact hd'

omit noLast in
/-- The empty relation is exact on the empty set. -/
theorem isExactOn_zero : N.IsExactOn A X (N.numeral 0) (N.numeral 0) :=
  ⟨N.closed_zero, fun d hd => absurd' (N.numeral_zero d hd), fun p hp => absurd' (N.numeral_zero p hp),
    fun d _ hd => absurd' (N.numeral_zero d hd)⟩

/-- **Merging two exact relations.** -/
theorem isExactOn_merge {w : V} (hw : M.o.IsLimit w) {t₁ C₁ t₂ C₂ : S}
    (h₁ : N.IsExactOn A X t₁ C₁) (h₂ : N.IsExactOn A X t₂ C₂)
    (ht₁ : M.stageLt w t₁) (hC₁ : M.stageLt w C₁) (ht₂ : M.stageLt w t₂) (hC₂ : M.stageLt w C₂) :
    J (∃ t C, N.IsExactOn A X t C ∧ M.stageLt w t ∧ M.stageLt w C ∧
      (∀ z, M.mem z C ↔ J (M.mem z C₁ ∨ M.mem z C₂))) := by
  jobtain ⟨t, ht, htw⟩ := M.lim_union hw ht₁ ht₂
  jobtain ⟨C, hC, hCw⟩ := M.lim_union hw hC₁ hC₂
  refine ret ⟨t, C, ⟨N.closed_union hC h₁.1 h₂.1, ?_, ?_, ?_⟩, htw, hCw, hC⟩
  · intro d hd
    jcases (hC d).1 hd with hd | hd
    · exact h₁.2.1 d hd
    · exact h₂.2.1 d hd
  · intro p hp
    jcases (ht p).1 hp with hp | hp
    · exact map (fun ⟨d, s, hd, hs, h⟩ => ⟨d, s, (hC d).2 (ret (Or.inl hd)), hs, h⟩) (h₁.2.2.1 p hp)
    · exact map (fun ⟨d, s, hd, hs, h⟩ => ⟨d, s, (hC d).2 (ret (Or.inr hd)), hs, h⟩) (h₂.2.2.1 p hp)
  · intro d ψ hd hψ s v hs hv
    rw [rel_union ht]
    constructor
    · intro h
      jcases h with h | h
      · exact (h₁.2.2.2 d ψ (N.isExactOn_dom noLast h₁ h) hψ s v hs hv).1 h
      · exact (h₂.2.2.2 d ψ (N.isExactOn_dom noLast h₂ h) hψ s v hs hv).1 h
    · intro hsat
      jcases (hC d).1 hd with hd | hd
      · exact ret (Or.inl ((h₁.2.2.2 d ψ hd hψ s v hs hv).2 hsat))
      · exact ret (Or.inr ((h₂.2.2.2 d ψ hd hψ s v hs hv).2 hsat))

include hX hcode in
/-- **Extending an exact relation by one code** whose immediate subcodes are in `C₀`. -/
theorem isExactOn_extend {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) (hAw : M.stageLt w A)
    (hXw : M.stageLt w X) {t₀ C₀ d : S} (h₀ : N.IsExactOn A X t₀ C₀)
    (ht₀ : M.stageLt w t₀) (hC₀ : M.stageLt w C₀) (hdw : M.stageLt w d) (ψ : Form)
    (hd : N.IsCode d ψ) (hsub : ∀ χ d', N.IsCode d' χ → IsImmSub χ ψ → M.mem d' C₀) :
    J (∃ t C, N.IsExactOn A X t C ∧ M.stageLt w t ∧ M.stageLt w C ∧ M.mem d C) := by
  have := M.eqS_closed
  jobtain ⟨C, hC, hCw⟩ := M.lim_insert hw hC₀ hdw
  jobtain ⟨Y, hY, hYw⟩ := N.exists_layer noLast hw hom hAw hXw hdw ht₀ hCw
  jobtain ⟨t, ht, htw⟩ := M.lim_union hw ht₀ hYw
  have hC₀C : ∀ z, M.mem z C₀ → M.mem z C := fun z hz => (hC z).2 (ret (Or.inl hz))
  have hdC : M.mem d C := (hC d).2 (ret (Or.inr rfl))
  -- the clauses at `d` over `t₀` mean satisfaction
  have hcl : ∀ s v, N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (N.ClauseS A X d s t₀ C ↔ M.SatIn A ψ v) := by
    intro s v hs hv
    refine N.clause_iff noLast hX hcode ψ d hd (fun χ d' hd' hχ => ?_) s v hs hv
    have hd'C₀ := hsub χ d' hd' hχ
    exact ⟨hC₀C d' hd'C₀, fun s' v' hs' hv' => h₀.2.2.2 d' χ hd'C₀ hd' s' v' hs' hv'⟩
  refine ret ⟨t, C, ⟨N.closedS_iff.2 ?_, ?_, ?_, ?_⟩, htw, hCw, hdC⟩
  · intro z hz
    jcases (hC z).1 hz with hz | rfl
    · exact N.closed_elem_mono hC₀C (h₀.1 z hz)
    · exact N.closed_of_code noLast ψ hd (fun χ d' hd' hχ => hC₀C d' (hsub χ d' hd' hχ))
  · intro z hz
    jcases (hC z).1 hz with hz | rfl
    · exact h₀.2.1 z hz
    · exact ret ⟨ψ, hd⟩
  · intro p hp
    jcases (ht p).1 hp with hp | hp
    · exact map (fun ⟨e, s, he, hs, h⟩ => ⟨e, s, hC₀C e he, hs, h⟩) (h₀.2.2.1 p hp)
    · exact map (fun ⟨s, hs, h, _⟩ => ⟨d, s, hdC, hs, h⟩) ((hY p).1 hp)
  · intro e χ he hχ s v hs hv
    have hsX : M.mem s X := (hX s).2 (ret ⟨v, hv, hs⟩)
    have rel_Y : M.Rel Y e s ↔ e = d ∧ N.ClauseS A X d s t₀ C := by
      constructor
      · intro h
        jobtain ⟨p, hp, hpes⟩ := h
        jobtain ⟨s', _, hpds', hcl'⟩ := (hY p).1 hp
        obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpes hpds'
        exact ⟨rfl, hcl'⟩
      · rintro ⟨rfl, hcl'⟩
        exact map (fun ⟨p, hp⟩ => ⟨p, (hY p).2 (ret ⟨s, hsX, hp, hcl'⟩), hp⟩) (M.exists_pair noLast e s)
    rw [rel_union ht, rel_Y]
    constructor
    · intro h
      jcases h with h | ⟨rfl, h⟩
      · exact (h₀.2.2.2 e χ (N.isExactOn_dom noLast h₀ h) hχ s v hs hv).1 h
      · jobtain rfl := N.code_inj noLast χ ψ e hχ hd
        exact (hcl s v hs hv).1 h
    · intro hsat
      jcases (hC e).1 he with he | rfl
      · exact ret (Or.inl ((h₀.2.2.2 e χ he hχ s v hs hv).2 hsat))
      · jobtain rfl := N.code_inj noLast χ ψ e hχ hd
        exact ret (Or.inr ⟨rfl, (hcl s v hs hv).2 hsat⟩)

include hX hcode in
/-- **Exact relations exist** for every formula, in a limit stage above `ω`, `A` and `X`. -/
theorem exists_exact {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) (hAw : M.stageLt w A)
    (hXw : M.stageLt w X) :
    ∀ ψ d, N.IsCode d ψ →
      J (∃ t C, N.IsExactOn A X t C ∧ M.stageLt w t ∧ M.stageLt w C ∧ M.mem d C) := by
  have hcw := N.code_stage hw hom
  have hEw := N.numeral_stage_om hom 0
  intro ψ
  induction ψ with
  | mem i j =>
    exact fun d hd => N.isExactOn_extend noLast hX hcode hw hom hAw hXw N.isExactOn_zero hEw hEw (hcw _ d hd) _ hd
      (fun _ _ _ h => absurd h id)
  | eq i j =>
    exact fun d hd => N.isExactOn_extend noLast hX hcode hw hom hAw hXw N.isExactOn_zero hEw hEw (hcw _ d hd) _ hd
      (fun _ _ _ h => absurd h id)
  | neg φ ih =>
    intro d hd
    have hd₀ := hd
    jobtain ⟨d', hdd', hd'⟩ := hd₀
    jobtain ⟨t₁, C₁, h₁, ht₁, hC₁, hd'C₁⟩ := ih d' hd'
    exact N.isExactOn_extend noLast hX hcode hw hom hAw hXw h₁ ht₁ hC₁ (hcw _ d hd) _ hd (fun χ d'' hd'' hχ => by
        subst hχ
        rw [N.code_unique χ d'' d' hd'' hd']
        exact hd'C₁)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro d hd
    have hd₀ := hd
    jobtain ⟨q, d₁, d₂, hdq, hq, hd₁, hd₂⟩ := hd₀
    jobtain ⟨t₁, C₁, h₁, ht₁, hC₁, hd₁C₁⟩ := ih₁ d₁ hd₁
    jobtain ⟨t₂, C₂, h₂, ht₂, hC₂, hd₂C₂⟩ := ih₂ d₂ hd₂
    jobtain ⟨t₀, C₀, h₀, ht₀, hC₀, hC₀iff⟩ := N.isExactOn_merge noLast hw h₁ h₂ ht₁ hC₁ ht₂ hC₂
    exact N.isExactOn_extend noLast hX hcode hw hom hAw hXw h₀ ht₀ hC₀ (hcw _ d hd) _ hd (fun χ d'' hd'' hχ => by
        rcases hχ with rfl | rfl
        · rw [N.code_unique χ d'' d₁ hd'' hd₁]
          exact (hC₀iff d₁).2 (ret (Or.inl hd₁C₁))
        · rw [N.code_unique χ d'' d₂ hd'' hd₂]
          exact (hC₀iff d₂).2 (ret (Or.inr hd₂C₂)))
  | ex φ ih =>
    intro d hd
    have hd₀ := hd
    jobtain ⟨d', hdd', hd'⟩ := hd₀
    jobtain ⟨t₁, C₁, h₁, ht₁, hC₁, hd'C₁⟩ := ih d' hd'
    exact N.isExactOn_extend noLast hX hcode hw hom hAw hXw h₁ ht₁ hC₁ (hcw _ d hd) _ hd (fun χ d'' hd'' hχ => by
        subst hχ
        rw [N.code_unique χ d'' d' hd'' hd']
        exact hd'C₁)

end Exact

/-! ## The satisfaction set -/

theorem sat_satG (t C p X A : S) :
    M.SatU satG [t, C, p, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
      M.CorrectSem t C X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4) ∧
        J (∃ d, M.mem d C ∧ ∃ s, M.mem s X ∧ M.IsPair p d s ∧ M.Rel t d s) :=
  and_congr (satU_rename [t, C, X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]
    (fun j => by
      match j with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl) (M.sat_correctF noLast ..))
    (satJ_bex rfl fun d => satJ_bex rfl fun s =>
      satJ_and (satJ_of (M.sat_fPair noLast rfl rfl rfl)) (satJ_of (M.sat_fRel noLast rfl rfl rfl)))

omit noLast in
/-- The lists over a set of a limit stage above `ω` have codes. -/
theorem valCode_of_stage {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) {A : S} (hA : M.stageLt w A) :
    ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v) := fun v hv =>
  map (fun ⟨s, hs, _⟩ => ⟨s, hs⟩) (N.exists_valCode hw hom v fun x hx => M.trans_stage hA (hv x hx))

/-- The satisfaction relation of `(A, ∈)` is defined over a stage in which every code is in the domain of an exact
relation. -/
theorem exists_satSet_of {A X : S} (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v)) {w₂ : V} (hom₂ : M.o.lt N.om w₂)
    (hAw : M.stageLt w₂ A) (hXw : M.stageLt w₂ X)
    (hex : ∀ ψ d, N.IsCode d ψ → J (∃ t C, N.IsExactOn A X t C ∧ M.stageLt w₂ t ∧ M.stageLt w₂ C ∧ M.mem d C)) :
    J (∃ T, (∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v)) ∧ ∀ w', M.o.lt w₂ w' → M.stageLt w' T) := by
  let ps : List S := [X, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]
  have hps : ∀ x ∈ ps, M.stageLt w₂ x := by
    intro x hx
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx
    · exact hXw
    · exact hAw
    · exact N.params_stage hom₂ x (by simpa using hx)
  jobtain ⟨T, hT, hTst⟩ := M.exists_defines w₂ satT ps hps
  have hR := M.reflects_delta0 delta0_satG w₂
  have key : ∀ p, M.mem p T ↔ M.stageLt w₂ p ∧ J (∃ C, M.stageLt w₂ C ∧ J (∃ t, M.stageLt w₂ t ∧
      M.CorrectSem t C X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4) ∧
        J (∃ d, M.mem d C ∧ ∃ s, M.mem s X ∧ M.IsPair p d s ∧ M.Rel t d s))) := by
    intro p
    rw [hT.2 p]
    refine and_congr_right fun hp => J_congr (exists_congr fun C => and_congr_right fun hC =>
      J_congr (exists_congr fun t => and_congr_right fun ht => ?_))
    have hval : ∀ x ∈ t :: C :: p :: ps, M.stageLt w₂ x := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact ht
      · exact hC
      · exact hp
      · exact hps x hx
    exact (hR _ hval).trans (N.sat_satG noLast t C p X A)
  refine ret ⟨T, fun ψ d s v hd hs hv => ?_, hTst⟩
  constructor
  · intro h
    jobtain ⟨p, hp, hpds⟩ := h
    jobtain ⟨C, _, h⟩ := ((key p).1 hp).2
    jobtain ⟨t, _, hc, h⟩ := h
    jobtain ⟨d', hd'C, s', _, hpds', hrel⟩ := h
    obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpds hpds'
    exact (N.correct_sound noLast hX hcode hc ψ d hd hd'C s v hs hv).1 hrel
  · intro hsat
    jobtain ⟨t, C, hinv, htw, hCw, hdC⟩ := hex ψ d hd
    have hc := N.isExactOn_correct noLast hX hcode hinv
    have hrel := (N.correct_sound noLast hX hcode hc ψ d hd hdC s v hs hv).2 hsat
    refine map (fun ⟨p, hp, hpds⟩ => ⟨p, (key p).2 ⟨M.trans_stage htw hp, ret ⟨C, hCw, ret ⟨t, htw, hc,
      ret ⟨d, hdC, s, (hX s).2 (ret ⟨v, hv, hs⟩), hpds, hrel⟩⟩⟩⟩, hpds⟩) hrel

/-- **The satisfaction relation of `(A, ∈)` is a set**: for `A` in a limit stage `w`
above `ω` and a later limit stage `w₂`, some `T` contains the pair `(d, s)` of the code `d` of a
formula `ψ` and the code `s` of a list `v` over `A` exactly when `(A, ∈) ⊨ ψ[v]`. -/
theorem exists_satSet_rel {w w₂ : V} (hw : M.o.IsLimit w) (hw₂ : M.o.IsLimit w₂) (hww₂ : M.o.lt w w₂)
    (hom : M.o.lt N.om w) {A : S} (hA : M.stageLt w A) :
    J (∃ T, (∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v)) ∧ ∀ w', M.o.lt w₂ w' → M.stageLt w' T) := by
  jobtain ⟨X, hX, hXst⟩ := N.exists_valSet noLast hw hom hA
  have hcode := N.valCode_of_stage hw hom hA
  have hom₂ : M.o.lt N.om w₂ := M.o.trans hom hww₂
  have hAw : M.stageLt w₂ A := M.stageLt_mono (M.o.le_of_lt hww₂) hA
  exact N.exists_satSet_of noLast hX hcode hom₂ hAw (hXst w₂ hww₂)
    (N.exists_exact noLast hX hcode hw₂ hom₂ hAw (hXst w₂ hww₂))

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} {o : WO W}

namespace L

/-- The invariant of the construction: `C` code-closed, all its members codes, `t ⊆ C × V`, and
`t` the satisfaction relation at the codes in `C`. -/
def IsExactOn (S : NatStages o) {M V : L o} (t C : L o) : Prop :=
  ClosedSem C (omega S) (numeral S 0) (numeral S 1) (numeral S 2) (numeral S 3) (numeral S 4) ∧
    (∀ d, mem o d C → ∃ ψ, IsCode S d ψ) ∧
    (∀ p, mem o p t → ∃ d s, mem o d C ∧ mem o s V ∧ IsPair o p d s) ∧
    ∀ d ψ, mem o d C → IsCode S d ψ → ∀ s v, IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o t d s ↔ SatIn o M ψ v)

theorem numeral_lt {S : NatStages o} {w : W} (hom : o.lt S.om w) (k : Nat) : stageLt o w (numeral S k) :=
  numeral_stage S k (o.trans (S.lt_om k) hom)

/-- The sets of a list in a nonzero limit stage lie in a common earlier stage. -/
theorem lim_stage_list {w : W} (hw : o.IsLimit w) :
    ∀ l : List (L o), (∀ x ∈ l, stageLt o w x) → (∃ v, o.lt v w) →
      ∃ v, o.lt v w ∧ ∀ x ∈ l, stageLt o v x := by
  intro l
  induction l with
  | nil => exact fun _ ⟨v, hv⟩ => ⟨v, hv, fun _ h => (List.not_mem_nil h).elim⟩
  | cons x l ih =>
    intro hl hne
    obtain ⟨v, hvw, hv⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hne
    obtain ⟨n, hn, hnw⟩ := hl x List.mem_cons_self
    obtain ⟨c, hc, hnc, hvc⟩ := o.exists_max_lt hnw hvw
    obtain ⟨v', hcv', hv'w⟩ := hw c hc
    refine ⟨v', hv'w, fun y hy => ?_⟩
    cases hy with
    | head => exact ⟨n, hn, o.lt_of_le_of_lt hnc hcv'⟩
    | tail _ hy => exact stageLt_mono o (o.le_of_lt (o.lt_of_le_of_lt hvc hcv')) (hv y hy)

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em in
/-- **Limit stages are closed under binary unions.** -/
theorem lim_union {w : W} (hw : o.IsLimit w) {a b : L o} (ha : stageLt o w a)
    (hb : stageLt o w b) : ∃ c, (∀ z, mem o z c ↔ mem o z a ∨ mem o z b) ∧ stageLt o w c := by
  recover em => (Univ.classic em o).lim_union (w := w) hw (a := a) (b := b) ha hb

include em in
/-- Codes of formulas lie in every limit stage above `ω`. -/
theorem code_stage {w : W} (hw : o.IsLimit w) (hom : o.lt S.om w) :
    ∀ ψ d, IsCode S d ψ → stageLt o w d := by
  recover em => (S.toUniv em).code_stage (w := w) hw hom

include em noLast in
theorem sat_satG (t C p V M : L o) :
    SatR (fun _ => True) (mem o) Eq satG
      [t, C, p, V, M, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4] ↔
      CorrectSem t C V M (omega S) (numeral S 0) (numeral S 1) (numeral S 2) (numeral S 3) (numeral S 4) ∧
        ∃ d, mem o d C ∧ ∃ s, mem o s V ∧ IsPair o p d s ∧ Rel o t d s := by
  recover em => (S.toUniv em).sat_satG noLast t C p V M

section

variable {M V : L o}
  (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
  (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v)

include em noLast hV hcode

/-- The invariant gives a correct relation. -/
theorem isExactOn_correct {t C : L o} (h : IsExactOn S (M := M) (V := V) t C) :
    CorrectSem t C V M (omega S) (numeral S 0) (numeral S 1) (numeral S 2) (numeral S 3) (numeral S 4) := by
  recover em => (S.toUniv em).isExactOn_correct noLast (A := M) (X := V) (by recover hV) (by recover hcode)
    (t := t) (C := C) (by recover h)

/-- **Exact relations exist** for every formula, in a limit stage above `ω`, `M` and `V`. -/
theorem exists_exact {w : W} (hw : o.IsLimit w) (hom : o.lt S.om w) (hMw : stageLt o w M)
    (hVw : stageLt o w V) :
    ∀ ψ d, IsCode S d ψ →
      ∃ t C, IsExactOn S (M := M) (V := V) t C ∧ stageLt o w t ∧ stageLt o w C ∧ mem o d C := by
  recover em => (S.toUniv em).exists_exact noLast (A := M) (X := V) (by recover hV) (by recover hcode)
    (w := w) hw hom hMw hVw

end

include em noLast in
/-- **The satisfaction relation of `(M, ∈)` is a set of `L W`**: for `M` in a limit stage `w`
above `ω` and a later limit stage `w₂`, some `T` contains the pair `(d, s)` of the code `d` of a
formula `ψ` and the code `s` of a list `v` over `M` exactly when `(M, ∈) ⊨ ψ[v]`. -/
theorem exists_satSet_rel {w w₂ : W} (hw : o.IsLimit w) (hw₂ : o.IsLimit w₂) (hww₂ : o.lt w w₂)
    (hom : o.lt S.om w) {M : L o} (hM : stageLt o w M) :
    ∃ T, (∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v)) ∧ ∀ w', o.lt w₂ w' → stageLt o w' T := by
  recover em => (S.toUniv em).exists_satSet_rel noLast (w := w) (w₂ := w₂) hw hw₂ hww₂ hom (A := M) hM

end L

end Constructible.Hierarchy
