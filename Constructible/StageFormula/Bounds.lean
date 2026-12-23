/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.Recursion

/-!
# Finite stage bounds

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`.

The witnesses of the internal satisfaction relation lie a fixed number of successor stages above
the structure. For successive stages `v < v₁ < v₂ < v₃ < v₄`
(`IsSucc`):

* `Univ.exists_isSucc` (`Constructible.Delta0`): below any `w > v` there is a successor `v₁` of `v`, `v₁ ≤ w`;
* `finset_succ`: a finite list of sets of `L_v` is the member list of a set of `L_{v₁}`
  (`Form.listF`);
* `pair_succ2`: the pair of two sets of `L_v` lies in `L_{v₂}`;
* `valCode_succ3`: for `v` above the stage of `ω`, a list over `L_v` has a valuation code in `L_{v₃}`;
* `valSet_succ4`: for `v` above the stage of `ω` and `A ∈ L_v`, the set `A^{<ω}` of valuation codes
  lies in `L_{v₄}`.

Counterpart: Devlin, *Constructibility*, II.2 (closure of `L_{α+n}` under pairs and finite sets);
Paulson, Isabelle/ZF `L_axioms.thy` (`Lset` stage bounds).
-/

set_option linter.concreteInstances false

universe u

/-- `v₀ ∈ {v₁, …, v_n}`. -/
def Constructible.Hierarchy.Form.listF : Nat → Constructible.Hierarchy.Form
  | 0 => .neg (.eq 0 0)
  | n + 1 => .or (.eq 0 (n + 1)) (Constructible.Hierarchy.Form.listF n)

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (valF delta0_valF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

theorem sat_listF_aux (D : S → Prop) (z : S) (a : List S) :
    ∀ n, n ≤ a.length →
      (SatR D M.mem Eq (Form.listF n) (z :: a) ↔ J (∃ i, i < n ∧ a[i]? = some z)) := by
  have := M.eqS_closed
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Form.listF, SatR_neg]
    constructor
    · intro h
      exact absurd' (h ((SatR_eq_at rfl rfl).2 rfl))
    · intro h _
      exact map (fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)) h
  | succ n ih =>
    intro hn
    have hget : a[n]? = some (a[n]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [Form.listF, SatR_or, ih (by omega),
      SatR_eq_at (a := z) (b := a[n]'(by omega)) rfl (by simp [hget])]
    constructor
    · intro h
      jcases h with h | h
      · exact ret ⟨n, Nat.lt_succ_self n, h ▸ hget⟩
      · exact map (fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_succ_of_lt hi, h⟩) h
    · intro h
      jobtain ⟨i, hi, hz⟩ := h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ret (Or.inr (ret ⟨i, hi, hz⟩))
      · rw [hget] at hz
        exact ret (Or.inl (Option.some.inj hz).symm)

theorem sat_listF (D : S → Prop) (z : S) (a : List S) :
    SatR D M.mem Eq (Form.listF a.length) (z :: a) ↔ J (z ∈ a) := by
  rw [M.sat_listF_aux D z a a.length (Nat.le_refl _), List.mem_iff_getElem?]
  exact J_congr ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, (List.getElem?_eq_some_iff.1 h).1, h⟩⟩

/-- **Finite sets of `L_v` are in `L_{v₁}`.** -/
theorem finset_succ {v v₁ : V} (hs : M.o.IsSucc v v₁) (a : List S)
    (ha : ∀ x ∈ a, M.stageLt v x) : J (∃ z, (∀ y, M.mem y z ↔ J (y ∈ a)) ∧ M.stageLt v₁ z) := by
  refine map (fun ⟨z, hz, hzst⟩ => ⟨z, fun y => ?_, hzst v₁ hs.1⟩) (M.exists_defines v (Form.listF a.length) a ha)
  rw [hz.2 y, Sat, M.sat_listF]
  exact ⟨fun h => h.2, fun h => ⟨elim h (ha y), h⟩⟩

/-- **Pairs of sets of `L_v` are in `L_{v₂}`.** -/
theorem pair_succ2 {v v₁ v₂ : V} (hs₁ : M.o.IsSucc v v₁) (hs₂ : M.o.IsSucc v₁ v₂) {x y : S}
    (hx : M.stageLt v x) (hy : M.stageLt v y) : J (∃ p, M.IsPair p x y ∧ M.stageLt v₂ p) :=
  map (fun ⟨p, hp, hpst⟩ => ⟨p, hp, hpst v₂ hs₂.1⟩) (M.exists_pair_at hs₁.1 hx hy)

namespace NatStages

variable {M} (N : M.NatStages)

/-- The pairs `(k + i, l[i])` of a list over `L_v` lie in `L_{v₂}`, for `v` above the stage of `ω`. -/
theorem exists_pairs {v v₁ v₂ : V} (hs₁ : M.o.IsSucc v v₁) (hs₂ : M.o.IsSucc v₁ v₂)
    (hom : M.o.lt N.om v) :
    ∀ (l : List S) (k : Nat), (∀ x ∈ l, M.stageLt v x) →
      J (∃ ps : List S, (∀ p ∈ ps, M.stageLt v₂ p) ∧
        ∀ p, J (p ∈ ps) ↔ J (∃ i x, l[i]? = some x ∧ M.IsPair p (N.numeral (k + i)) x)) := by
  intro l
  induction l with
  | nil =>
    exact fun _ _ => ret ⟨[], fun _ h => absurd h List.not_mem_nil, fun p => J_congr
      ⟨fun h => absurd h List.not_mem_nil, fun ⟨i, x, h, _⟩ => absurd h (by simp)⟩⟩
  | cons x l ih =>
    intro k hl
    jobtain ⟨ps, hps, hiff⟩ := ih (k + 1) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    jobtain ⟨p, hp, hpst⟩ := M.pair_succ2 hs₁ hs₂ (N.numeral_stage_om hom k) (hl x List.mem_cons_self)
    refine ret ⟨p :: ps, fun q hq => ?_, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases hq with
      | head => exact hpst
      | tail _ hq => exact hps q hq
    · jobtain h := h
      cases h with
      | head => exact ret ⟨0, x, rfl, hp⟩
      | tail _ h =>
        exact map (fun ⟨i, y, hy, hq⟩ => ⟨i + 1, y, by simpa using hy, by
          rw [show k + (i + 1) = k + 1 + i by omega]; exact hq⟩) ((hiff q).1 (ret h))
    · jobtain ⟨i, y, hy, hq⟩ := h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy
        rw [M.pair_unique hq hp]
        exact ret List.mem_cons_self
      | succ i =>
        rw [show k + (i + 1) = k + 1 + i by omega] at hq
        exact map (List.mem_cons_of_mem _) ((hiff q).2 (ret ⟨i, y, by simpa using hy, hq⟩))

/-- **Valuation codes of lists over `L_v` are in `L_{v₃}`**, for `v` above the stage of `ω`. -/
theorem valCode_succ3 {v v₁ v₂ v₃ : V} (hs₁ : M.o.IsSucc v v₁) (hs₂ : M.o.IsSucc v₁ v₂)
    (hs₃ : M.o.IsSucc v₂ v₃) (hom : M.o.lt N.om v) (l : List S) (hl : ∀ x ∈ l, M.stageLt v x) :
    J (∃ s, N.IsValCode s l ∧ M.stageLt v₃ s) := by
  jobtain ⟨ps, hps, hiff⟩ := N.exists_pairs hs₁ hs₂ hom l 0 hl
  refine map (fun ⟨s, hs, hsst⟩ => ⟨s, fun p => (hs p).trans ((hiff p).trans ?_), hsst⟩) (M.finset_succ hs₃ ps hps)
  simp only [Nat.zero_add]

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **`A^{<ω}` is in `L_{v₄}`** for `A ∈ L_v` and `v` above the stage of `ω`. -/
theorem valSet_succ4 {v v₁ v₂ v₃ v₄ : V} (hs₁ : M.o.IsSucc v v₁) (hs₂ : M.o.IsSucc v₁ v₂)
    (hs₃ : M.o.IsSucc v₂ v₃) (hs₄ : M.o.IsSucc v₃ v₄) (hom : M.o.lt N.om v) {A : S}
    (hA : M.stageLt v A) :
    J (∃ X, (∀ s, M.mem s X ↔ J (∃ l : List S, (∀ x ∈ l, M.mem x A) ∧ N.IsValCode s l)) ∧
      M.stageLt v₄ X) := by
  have hvv₃ : M.o.le v v₃ := M.o.le_of_lt (M.o.trans (M.o.trans hs₁.1 hs₂.1) hs₃.1)
  have hpar : ∀ q ∈ [N.omega, A], M.stageLt v₃ q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact M.stageLt_mono hvv₃ (N.omega_stage hom)
    · exact M.stageLt_mono hvv₃ hA
  jobtain ⟨X, hX, hXst⟩ := M.exists_defines v₃ valF [N.omega, A] hpar
  have hR := M.reflects_delta0 delta0_valF v₃
  refine ret ⟨X, fun s => ?_, hXst v₄ hs₄.1⟩
  have hval : M.stageLt v₃ s → ∀ q ∈ [s, N.omega, A], M.stageLt v₃ q := by
    intro hs q hq
    cases hq with
    | head => exact hs
    | tail _ hq => exact hpar q hq
  rw [hX.2 s]
  constructor
  · rintro ⟨hs, h⟩
    jobtain ⟨k, hk⟩ := (N.sat_valF noLast s A).1 ((hR _ (hval hs)).1 h)
    exact map (fun ⟨l, _, hlA, hcode⟩ => ⟨l, hlA, hcode⟩) (N.isFun_valCode noLast hk)
  · intro h
    jobtain ⟨l, hlA, hcode⟩ := h
    jobtain ⟨s₀, hs₀, hs₀st⟩ := N.valCode_succ3 hs₁ hs₂ hs₃ hom l (fun x hx => M.trans_stage hA (hlA x hx))
    have hs : M.stageLt v₃ s := (N.valCode_unique hs₀ hcode) ▸ hs₀st
    exact ⟨hs, (hR _ (hval hs)).2 ((N.sat_valF noLast s A).2 (ret ⟨l.length, N.valCode_isFun noLast hcode hlA⟩))⟩

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em in
/-- **A successor below a larger stage.** -/
theorem exists_succ {v w : W} (h : o.lt v w) : ∃ v₁, o.IsSucc v v₁ ∧ o.le v₁ w := by
  recover em => (Univ.classic em o).exists_isSucc (v := v) (v' := w) h

include em in
/-- **Pairs of sets of `L_v` are in `L_{v₂}`.** -/
theorem pair_succ2 {v v₁ v₂ : W} (hs₁ : o.IsSucc v v₁) (hs₂ : o.IsSucc v₁ v₂) {x y : L o}
    (hx : stageLt o v x) (hy : stageLt o v y) : ∃ p, IsPair o p x y ∧ stageLt o v₂ p := by
  obtain ⟨p, hp, hpst⟩ := exists_pair_at o em hs₁.1 hx hy
  exact ⟨p, hp, hpst v₂ hs₂.1⟩

variable {o} (S : NatStages o)

include em noLast in
/-- **`A^{<ω}` is in `L_{v₄}`** for `A ∈ L_v` and `v` above the stage of `ω`. -/
theorem valSet_succ4 {v v₁ v₂ v₃ v₄ : W} (hs₁ : o.IsSucc v v₁) (hs₂ : o.IsSucc v₁ v₂)
    (hs₃ : o.IsSucc v₂ v₃) (hs₄ : o.IsSucc v₃ v₄) (hom : o.lt S.om v) {A : L o}
    (hA : stageLt o v A) :
    ∃ V, (∀ s, mem o s V ↔ ∃ l : List (L o), (∀ x ∈ l, mem o x A) ∧ IsValCode S s l) ∧
      stageLt o v₄ V := by
  recover em => (S.toUniv em).valSet_succ4 noLast (v := v) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) (v₄ := v₄)
    hs₁ hs₂ hs₃ hs₄ hom (A := A) hA

end L

end Constructible.Hierarchy
