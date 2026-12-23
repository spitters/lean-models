/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.StageSequence

/-!
# Definable elements of elementary substructures

The statements are relative to `[Truth]` and over a universe `M : Univ V S`, for elementary
substructures `X` that are closed predicates; the classical `L.sat_codeF_stage` is recovered.

An elementary substructure contains every element that a formula defines uniquely from parameters it
contains.

* `elem_mem_of_unique`: **elementary substructures contain the uniquely definable elements**;
* `natF k`: the `Δ₀` formula "`x` is the `k`-th von Neumann natural"; `sat_natF`: it defines the
  numeral `numeral k`;
* `elem_numeral`: every elementary substructure of a stage above `ω` contains the numerals;
* `isNatS_iff`: the natural numbers of the universe (transitive, empty or successor, hereditarily)
  are the numerals; `omegaF` defines `ω` (`sat_omegaF`); `elem_omega`.

The formulas are read in a transitive domain `D`, with the lemmas `satD_…` of `Constructible.StageFormula.DefinableStep`.

Counterpart: Devlin, *Constructibility*, I.9 (definable elements and elementary substructures);
Jech, *Set Theory*, Lemma 12.10.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `x` (variable `0`) is the `k`-th von Neumann natural. -/
def natF : Nat → Form
  | 0 => Form.ball 0 (.neg (.eq 0 0))
  | k + 1 => Form.bex 0 (.and (natF k) (Form.fSuccF 0 1))

theorem delta0_natF : ∀ k, Form.Delta0 (natF k)
  | 0 => Form.delta0_ball (.neg (.eq _ _))
  | k + 1 => Form.delta0_bex (.and (delta0_natF k) (Form.delta0_fSuccF _ _))

/-- `v_i` is transitive. -/
def transF (i : Nat) : Form := Form.ball i (Form.ball 0 (.mem 0 (i + 2)))

/-- `v_i` is empty or a successor set. -/
def emptyOrSuccF (i : Nat) : Form :=
  .or (Form.ball i (.neg (.eq 0 0))) (Form.bex i (Form.fSuccF 0 (i + 1)))

/-- `v₀` is a natural number: transitive, empty or a successor, and so are its members. -/
def isNatF : Form := .and (transF 0) (.and (emptyOrSuccF 0) (Form.ball 0 (.and (transF 0) (emptyOrSuccF 0))))

/-- `v₀ = ω`: its members are natural numbers, `∅ ∈ v₀`, and `v₀` is closed under successor. -/
def omegaF : Form :=
  .and (Form.ball 0 isNatF) (.and (Form.bex 0 (Form.ball 0 (.neg (.eq 0 0))))
    (Form.ball 0 (Form.bex 1 (Form.fSuccF 1 0))))

theorem delta0_transF (i : Nat) : Form.Delta0 (transF i) :=
  Form.delta0_ball (Form.delta0_ball (.mem _ _))

theorem delta0_emptyOrSuccF (i : Nat) : Form.Delta0 (emptyOrSuccF i) :=
  Form.delta0_or (Form.delta0_ball (.neg (.eq _ _))) (Form.delta0_bex (Form.delta0_fSuccF _ _))

theorem delta0_omegaF : Form.Delta0 omegaF :=
  .and (Form.delta0_ball (.and (delta0_transF 0) (.and (delta0_emptyOrSuccF 0)
    (Form.delta0_ball (.and (delta0_transF 0) (delta0_emptyOrSuccF 0))))))
    (.and (Form.delta0_bex (Form.delta0_ball (.neg (.eq _ _))))
      (Form.delta0_ball (Form.delta0_bex (Form.delta0_fSuccF _ _))))

/-- `0 ↦ 0`, `j + 1 ↦ j + 2`: `codeF` read under `[c, x, ω, 0 … 4]`. -/
def renK : Nat → Nat
  | 0 => 0
  | j + 1 => j + 2

/-- Over `[x, ω, 0 … 4]`: `x` is the set of the codes of formulas. -/
def codeSetF : Form := .all (.iff (.mem 0 1) (Form.rename renK L.codeF))

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form natF transF emptyOrSuccF isNatF omegaF renK codeSetF)
open Hierarchy.L (codeF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

omit [Truth] in
theorem forall_nil {D : S → Prop} : ∀ y ∈ ([] : List S), D y := fun _ h => absurd h List.not_mem_nil

/-- **Elementary substructures contain the uniquely definable elements**: if `φ` with parameters in `X` holds in
`L_μ` at `x₀` and at no other element, then `x₀ ∈ X`. -/
theorem elem_mem_of_unique {X : S → Prop} [∀ x, Closed (X x)] {μ : V} (hX : M.Elem X μ) {φ : Form} {ps : List S}
    (hps : ∀ p ∈ ps, X p) {x₀ : S} (hx₀ : M.stageLt μ x₀)
    (h : ∀ x, (∀ y ∈ x :: ps, M.stageLt μ y) → (M.Sat μ φ (x :: ps) ↔ x = x₀)) : X x₀ := by
  have hpμ : ∀ p ∈ ps, M.stageLt μ p := fun p hp => hX.1 p (hps p hp)
  jobtain ⟨x, hall, hs⟩ := elem_ex hX hps (ret ⟨x₀, hx₀, (h x₀ (forall_cons hx₀ hpμ)).2 rfl⟩)
  have e : x = x₀ := (h x fun y hy => hX.1 y (hall y hy)).1 hs
  exact e ▸ hall x List.mem_cons_self

variable (M)

/-- Transitive, and empty or a successor set. -/
abbrev IsTransEmptyOrSucc (y : S) : Prop := (∀ z, M.mem z y → ∀ t, M.mem t z → M.mem t y) ∧ M.IsEmptyOrSucc y

/-- A natural number. -/
def IsNatS (y : S) : Prop := M.IsTransEmptyOrSucc y ∧ ∀ z, M.mem z y → M.IsTransEmptyOrSucc z

instance (y : S) : Closed (M.IsNatS y) := inferInstanceAs (Closed (_ ∧ _))

variable {M}

section Domain

variable {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z) {y : S} {l : List S} (hv : ∀ x ∈ y :: l, D x)

include htr hv

theorem satD_empty : SatR D M.mem Eq (Form.ball 0 (.neg (.eq 0 0))) (y :: l) ↔ ∀ x, M.mem x y → J False := by
  have := M.eqS_closed
  exact satD_ball htr hv rfl fun x _ =>
    ⟨fun h => h ((SatR_eq_at (a := x) (b := x) rfl rfl).2 rfl), fun h _ => h⟩

theorem satD_isTransEmptyOrSucc :
    SatR D M.mem Eq (.and (transF 0) (emptyOrSuccF 0)) (y :: l) ↔ M.IsTransEmptyOrSucc y :=
  and_congr (satD_ball htr hv rfl fun _ hz => satD_ball htr hz rfl fun _ _ => satD_mem rfl rfl)
    (satD_isEmptyOrSucc htr hv)

theorem satD_isNatF : SatR D M.mem Eq isNatF (y :: l) ↔ M.IsNatS y :=
  (and_assoc.symm.trans (and_congr (satD_isTransEmptyOrSucc htr hv)
    (satD_ball htr hv rfl fun _ hz => satD_isTransEmptyOrSucc htr hz)))

end Domain

namespace NatStages

variable (N : M.NatStages)

theorem eq_numeral_zero_iff {x : S} : (∀ t, M.mem t x → J False) ↔ x = N.numeral 0 :=
  ⟨fun h => M.ext _ _ fun t => ⟨fun ht => absurd' (h t ht), fun ht => absurd' (N.numeral_zero t ht)⟩,
    fun h => h ▸ N.numeral_zero⟩

theorem eq_numeral_succ {k : Nat} {x : S} (h : M.IsSuccSet (N.numeral k) x) : x = N.numeral (k + 1) :=
  M.ext _ _ fun t => (h t).trans (N.numeral_succ k t).symm

section Domain

variable {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z)

include htr

/-- `natF k` defines the numeral `numeral k`. -/
theorem sat_natF : ∀ (k : Nat) (x : S) (l : List S), (∀ y ∈ x :: l, D y) →
    (SatR D M.mem Eq (natF k) (x :: l) ↔ x = N.numeral k) := by
  have := M.eqS_closed
  intro k
  induction k with
  | zero => exact fun x l hv => (satD_empty htr hv).trans N.eq_numeral_zero_iff
  | succ k ih =>
    intro x l hv
    refine (satD_bex (P := fun y => y = N.numeral k ∧ M.IsSuccSet y x) htr hv rfl fun y hy =>
      satD_J (φ := .and (natF k) (Form.fSuccF 0 1)) (and_congr (ih y (x :: l) hy) (satD_of htr hy (Form.delta0_fSuccF 0 1) (M.sat_fSuccF rfl rfl)))).trans ⟨?_, ?_⟩
    · intro h
      jobtain ⟨y, _, rfl, hs⟩ := h
      exact N.eq_numeral_succ hs
    · rintro rfl
      exact ret ⟨N.numeral k, (N.numeral_succ k _).2 (ret (Or.inr rfl)), rfl, N.numeral_succ k⟩

end Domain

/-- **The natural numbers of the universe are the numerals.** -/
theorem isNatS_iff (y : S) : M.IsNatS y ↔ J (∃ k, y = N.numeral k) := by
  have := M.eqS_closed
  constructor
  · refine M.mem_wf.induction (C := fun y => M.IsNatS y → J (∃ k, y = N.numeral k)) y fun y ih => ?_
    rintro ⟨⟨htr, hzs⟩, hall⟩
    jcases hzs with h0 | ⟨z, hz, hs⟩
    · exact ret ⟨0, N.eq_numeral_zero_iff.1 h0⟩
    · jobtain ⟨k, rfl⟩ := ih z hz ⟨hall z hz, fun t ht => hall t (htr z hz t ht)⟩
      exact ret ⟨k + 1, N.eq_numeral_succ hs⟩
  · intro h
    jobtain ⟨k, rfl⟩ := h
    have num : ∀ j, M.IsTransEmptyOrSucc (N.numeral j) := by
      intro j
      refine ⟨fun z hz t ht => ?_, ?_⟩
      · jobtain ⟨i, hi, rfl⟩ := (N.mem_numeral j z).1 hz
        jobtain ⟨i', hi', rfl⟩ := (N.mem_numeral i t).1 ht
        exact (N.mem_numeral j _).2 (ret ⟨i', Nat.lt_trans hi' hi, rfl⟩)
      · cases j with
        | zero => exact ret (Or.inl N.numeral_zero)
        | succ j => exact ret (Or.inr ⟨N.numeral j, (N.numeral_succ j _).2 (ret (Or.inr rfl)), N.numeral_succ j⟩)
    refine ⟨num k, fun z hz => ?_⟩
    jobtain ⟨i, _, rfl⟩ := (N.mem_numeral k z).1 hz
    exact num i

/-- `omegaF` defines `ω`. -/
theorem sat_omegaF {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z) {x : S} {l : List S}
    (hv : ∀ y ∈ x :: l, D y) : SatR D M.mem Eq omegaF (x :: l) ↔ x = N.omega := by
  have := M.eqS_closed
  have e : SatR D M.mem Eq omegaF (x :: l) ↔ (∀ y, M.mem y x → J (∃ k, y = N.numeral k)) ∧
      J (∃ z, M.mem z x ∧ z = N.numeral 0) ∧ ∀ y, M.mem y x → J (∃ z, M.mem z x ∧ M.IsSuccSet y z) :=
    and_congr (satD_ball htr hv rfl fun y hy => (satD_isNatF htr hy).trans (N.isNatS_iff y))
      (and_congr (satD_bex htr hv rfl fun z hz => satD_J ((satD_empty htr hz).trans N.eq_numeral_zero_iff))
        (satD_ball htr hv rfl fun y hy => satD_bex htr hy rfl fun z hz =>
          satD_J (satD_of htr hz (Form.delta0_fSuccF 1 0) (M.sat_fSuccF rfl rfl))))
  refine e.trans ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩
  · -- every numeral is in `x`
    have hall : ∀ k, M.mem (N.numeral k) x := by
      intro k
      induction k with
      | zero =>
        jobtain ⟨z, hz, rfl⟩ := h2
        exact hz
      | succ k ih =>
        jobtain ⟨z', hz', hs⟩ := h3 _ ih
        exact N.eq_numeral_succ hs ▸ hz'
    refine M.ext _ _ fun y => ⟨fun hy => (N.mem_omega y).2 (h1 y hy), fun hy => ?_⟩
    jobtain ⟨k, rfl⟩ := (N.mem_omega y).1 hy
    exact hall k
  · rintro rfl
    refine ⟨fun y hy => (N.mem_omega y).1 hy, ret ⟨N.numeral 0, (N.mem_omega _).2 (ret ⟨0, rfl⟩), rfl⟩, fun y hy => ?_⟩
    jobtain ⟨k, rfl⟩ := (N.mem_omega y).1 hy
    exact ret ⟨N.numeral (k + 1), (N.mem_omega _).2 (ret ⟨k + 1, rfl⟩), N.numeral_succ k⟩

/-! ## Elements of an elementary substructure -/

variable {X : S → Prop} [∀ x, Closed (X x)] {μ : V} (hX : M.Elem X μ) (hom : M.o.lt N.om μ)

include hX hom

/-- **Every elementary substructure of a stage above `ω` contains the numerals.** -/
theorem elem_numeral (k : Nat) : X (N.numeral k) :=
  elem_mem_of_unique hX forall_nil (N.numeral_stage_om hom k) (N.sat_natF (stage_trans μ) k · [])

/-- **Every elementary substructure of a stage above `ω` contains `ω`.** -/
theorem elem_omega : X N.omega :=
  elem_mem_of_unique hX forall_nil (N.omega_stage hom) fun _ hv => N.sat_omegaF (stage_trans μ) hv

/-- **Every elementary substructure of a limit stage `L_μ` above `ω` contains the set `K` of the codes of
formulas**, if `K ∈ L_μ`. The formula `codeSetF` defines `K` from `ω` and the numerals `0 … 4`. -/
theorem elem_codeSet (noLast : ∀ v, J (∃ w, M.o.lt v w)) (hμ : M.o.IsLimit μ) {K : S}
    (hK : ∀ d, M.mem d K ↔ J (∃ φ, N.IsCode d φ)) (hKμ : M.stageLt μ K) : X K := by
  have hpsX : ∀ p ∈ [N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4], X p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact N.elem_omega hX hom
    all_goals exact N.elem_numeral hX hom _
  refine elem_mem_of_unique (φ := codeSetF) hX hpsX hKμ fun x hv => ?_
  have hx : M.stageLt μ x := hv x List.mem_cons_self
  refine (satD_all (P := fun c => M.mem c x ↔ J (∃ φ, N.IsCode c φ)) hv fun c hc => satD_iff (satD_mem rfl rfl)
    ((SatR_rename codeF renK
        (c :: [N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4]) _ (fun j => by
      match j with
      | 0 => rfl
      | _ + 1 => rfl)).trans
      (N.sat_codeF_num noLast hμ (N.numeral_stage_om hom) (M.o.le_refl μ) (N.omega_stage hom)
        (hc c List.mem_cons_self)))).trans
    ⟨fun h => ?_, ?_⟩
  · exact M.ext _ _ fun c => ⟨fun hc => (hK c).2 ((h c (M.trans_stage hx hc)).1 hc),
      fun hc => (h c (M.trans_stage hKμ hc)).2 ((hK c).1 hc)⟩
  · rintro rfl
    exact fun c _ => hK c

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

/-- `codeF` means "is a code" in a limit stage containing the numerals and `ω`. -/
theorem sat_codeF_stage {W : Type u} {o : WO W} (em : ∀ p : Prop, p ∨ ¬ p) (S : NatStages o)
    (noLast : ∀ v : W, ∃ w, o.lt v w) {μ : W} (hμ : o.IsLimit μ)
    (hnum : ∀ k, stageLt o μ (numeral S k)) (hω : stageLt o μ (omega S)) (c : L o)
    (hc : stageLt o μ c) :
    SatR (stageLt o μ) (mem o) Eq codeF
      (c :: [omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4]) ↔ ∃ φ, IsCode S c φ := by
  recover em => (S.toUniv em).sat_codeF_num noLast (w₀ := μ) (w := μ) hμ hnum ((Univ.classic em o).o.le_refl μ) hω
    (c := c) hc

end Constructible.Hierarchy.L
