/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.OrdinalCases

/-!
# Parameters of definitions reflect into elementary substructures

The statements are relative to `[Truth]` and over a universe `M : Univ V S`.

For an elementary substructure `X` of `L_δ` containing the stage set `L_u` (`stageSet u`,
`u < δ`), a set `x ∈ X` defined over `L_u` by `φ` has defining parameters in `X`
(`param_reflect`). The formula is fixed (`φ` is a meta-level formula), so no internal coding of
formulas is needed: the statement "some parameters in `L_u` define `x` by `φ` over `L_u`" is one
formula of `L_δ` (`Form.exN`, `Form.memAll`, `Form.defsF`: bounded by the variable holding `L_u`,
with `φ` relativized to it), and elementarity transfers it to `X`.

This is the first step of the collapse in the proof of condensation (Devlin, *Constructibility*,
II.5, proof of Lemma 5.2: the elements of the hull of a stage are defined over the hull's stages
with parameters in the hull).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-! ## Blocks of existential quantifiers, and membership of a block -/

namespace Form

/-- `∃ p₀ … p_{k-1}, ψ`: the block's variables come first in the valuation. -/
def exN : Nat → Form → Form
  | 0, ψ => ψ
  | k + 1, ψ => exN k (.ex ψ)

/-- `v_i ∈ v_s` for all `i < k` (with a trivially true conjunct `v_s = v_s`). -/
def memAll : Nat → Nat → Form
  | 0, s => .eq s s
  | k + 1, s => .and (memAll k s) (.mem k s)

/-- The renaming that keeps the variables `0, …, k` and skips the two variables after them. -/
def skip2 (k j : Nat) : Nat := if j ≤ k then j else j + 2

/-- Over the valuation `p₀ … p_{k-1}, x, S`: every `z` is in `x` iff `z ∈ S` and `(S, ∈) ⊨ φ[z, p⃗]`. -/
def defsF (k : Nat) (φ : Form) : Form :=
  .all (.iff (.mem 0 (k + 1)) (.and (.mem 0 (k + 2)) (relativize (k + 2) (rename (skip2 k) φ))))

end Form

/-- The formula "some `k` parameters in `L_u` define `x` by `φ` over `L_u`", over `x, L_u`. -/
def L.paramsF (k : Nat) (φ : Form) : Form :=
  Form.exN k (.and (Form.memAll k (k + 1)) (Form.defsF k φ))

end Constructible.Hierarchy

namespace Constructible.Rel

open Hierarchy (Form)
open Truth

variable [Truth] {α : Type u} {D : α → Prop} {m : α → α → Prop}

theorem SatR_exN : ∀ (k : Nat) (ψ : Form) (v : List α),
    SatR D m Eq (Form.exN k ψ) v ↔ J (∃ ps : List α, ps.length = k ∧ (∀ p ∈ ps, D p) ∧
      SatR D m Eq ψ (ps ++ v)) := by
  intro k
  induction k with
  | zero =>
    intro ψ v
    simp only [Form.exN]
    refine ⟨fun h => ret ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, h⟩, fun h => ?_⟩
    jobtain ⟨ps, hl, _, h⟩ := h
    rw [List.length_eq_zero_iff.1 hl] at h
    exact h
  | succ k ih =>
    intro ψ v
    simp only [Form.exN]
    rw [ih]
    constructor
    · intro h
      jobtain ⟨ps, hl, hD, h⟩ := h
      jobtain ⟨x, hx, h⟩ := h
      exact ret ⟨x :: ps, by simp [hl], fun p hp => by
        cases hp with
        | head => exact hx
        | tail _ hp => exact hD p hp, by simpa using h⟩
    · intro h
      jobtain ⟨qs, hl, hD, h⟩ := h
      cases qs with
      | nil => exact Nat.noConfusion hl
      | cons x ps =>
        exact ret ⟨ps, by simpa using hl, fun p hp => hD p (List.mem_cons_of_mem _ hp), ret ⟨x,
          hD x List.mem_cons_self, by simpa using h⟩⟩

theorem SatR_memAll [∀ x y : α, Closed (x = y)] [∀ x y, Closed (m x y)] (ps : List α) (x S : α) :
    ∀ j, (hj : j ≤ ps.length) →
      (SatR D m Eq (Form.memAll j (ps.length + 1)) (ps ++ [x, S]) ↔
        ∀ i (h : i < j), m (ps[i]'(by omega)) S) := by
  have hS : (ps ++ [x, S])[ps.length + 1]? = some S := by
    rw [List.getElem?_append_right (by omega)]
    simp
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Form.memAll]
    exact ⟨fun _ i h => absurd h (Nat.not_lt_zero i), fun _ => (SatR_eq_at hS hS).2 rfl⟩
  | succ j ih =>
    intro hj
    simp only [Form.memAll, SatR_and]
    rw [ih (by omega)]
    have hj' : (ps ++ [x, S])[j]? = some (ps[j]'(by omega)) := by
      rw [List.getElem?_append_left (by omega)]
      exact List.getElem?_eq_getElem _
    rw [SatR_mem_at hj' hS]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (paramsF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- The set of a stage lies in every later stage. -/
theorem stageSet_stage {u δ : V} (h : M.o.lt u δ) : M.stageLt δ (M.stageSet u) := M.defineAt_stage h _

/-- In `L_δ`, the stage `L_u` (`u < δ`) relativizes to `L_u`. -/
theorem dom_stageSet {u δ : V} (h : M.o.lt u δ) :
    (fun y => M.stageLt δ y ∧ M.mem y (M.stageSet u)) = M.stageLt u := by
  funext y
  apply propext
  rw [M.mem_stageSet]
  exact ⟨fun h' => h'.2, fun h' => ⟨M.stageLt_mono (M.o.le_of_lt h) h', h'⟩⟩

/-- **The formula `defsF`** over `p⃗, x, L_u` in `L_δ` says that `p⃗` define `x` by `φ` over `L_u`. -/
theorem sat_defsF {u δ : V} (hu : M.o.lt u δ) (φ : Form) (ps : List S) (x : S)
    (hx : M.stageLt δ x) :
    SatR (M.stageLt δ) M.mem Eq (Form.defsF ps.length φ) (ps ++ [x, M.stageSet u]) ↔
      ∀ z, M.mem z x ↔ M.stageLt u z ∧ M.Sat u φ (z :: ps) := by
  have hxi : ∀ z : S, (z :: (ps ++ [x, M.stageSet u]))[ps.length + 1]? = some x := by
    intro z
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    simp
  have hSi : ∀ z : S, (z :: (ps ++ [x, M.stageSet u]))[ps.length + 2]? = some (M.stageSet u) := by
    intro z
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    simp
  simp only [Form.defsF, SatR_all, SatR_iff, SatR_and]
  have hren : ∀ z : S, ∀ j, (z :: (ps ++ [x, M.stageSet u]))[Form.skip2 ps.length j]? =
      (z :: ps)[j]? := by
    intro z j
    unfold Form.skip2
    rcases Nat.lt_or_ge ps.length j with hlt | hge
    · rw [ite_eq_right (Nat.not_le.2 hlt), List.getElem?_eq_none_iff.2, List.getElem?_eq_none_iff.2]
      · rw [List.length_cons]; omega
      · rw [List.length_cons, List.length_append, List.length_cons, List.length_cons,
          List.length_nil]
        omega
    · rw [ite_eq_left hge]
      cases j with
      | zero => rfl
      | succ j =>
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (by omega)]
  have key : ∀ z, (SatR (M.stageLt δ) M.mem Eq (.mem 0 (ps.length + 1))
      (z :: (ps ++ [x, M.stageSet u])) ↔ M.mem z x) ∧
      (SatR (M.stageLt δ) M.mem Eq (.mem 0 (ps.length + 2))
      (z :: (ps ++ [x, M.stageSet u])) ↔ M.mem z (M.stageSet u)) ∧
      (SatR (M.stageLt δ) M.mem Eq (Form.relativize (ps.length + 2) (Form.rename (Form.skip2 ps.length) φ))
        (z :: (ps ++ [x, M.stageSet u])) ↔ SatR (M.stageLt u) M.mem Eq φ (z :: ps)) := by
    intro z
    refine ⟨SatR_mem_at rfl (hxi z), SatR_mem_at rfl (hSi z), ?_⟩
    rw [SatR_relativize (M.stageLt δ) M.mem (M.stageSet u) _ _ _ (hSi z),
      SatR_rename φ _ (z :: ps) _ (hren z), M.dom_stageSet hu]
  constructor
  · intro h z
    constructor
    · intro hz
      have := h z (M.trans_stage hx hz)
      rw [(key z).1, (key z).2.1, (key z).2.2, M.mem_stageSet] at this
      exact this.1 hz
    · rintro ⟨hzu, hs⟩
      have := h z (M.stageLt_mono (M.o.le_of_lt hu) hzu)
      rw [(key z).1, (key z).2.1, (key z).2.2, M.mem_stageSet] at this
      exact this.2 ⟨hzu, hs⟩
  · intro h z _
    rw [(key z).1, (key z).2.1, (key z).2.2, M.mem_stageSet]
    exact h z

/-- **Parameter reflection**: if `X ≺ L_δ` contains `L_u` (`u < δ`) and `x`, and `x` is defined
over `L_u` by `φ` with parameters `a`, then `x` is defined over `L_u` by `φ` with parameters in
`X`. -/
theorem param_reflect {X : S → Prop} {δ u : V} (hX : M.Elem X δ) (hu : M.o.lt u δ)
    (hS : X (M.stageSet u)) {x : S} (hx : X x) {φ : Form} {a : List S} (hd : M.Defines u φ a x) :
    J (∃ a' : List S, a'.length = a.length ∧ (∀ p ∈ a', X p) ∧ M.Defines u φ a' x) := by
  have := M.eqS_closed
  have hxδ := hX.1 x hx
  have hv : ∀ y ∈ [x, M.stageSet u], X y := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hx
    · exact hS
  -- the formula holds in `L_δ`, with the parameters `a`
  have hδ : SatR (M.stageLt δ) M.mem Eq (paramsF a.length φ) [x, M.stageSet u] := by
    rw [paramsF, SatR_exN]
    refine ret ⟨a, rfl, fun p hp => M.stageLt_mono (M.o.le_of_lt hu) (hd.1 p hp), ?_⟩
    rw [SatR_and, SatR_memAll a x (M.stageSet u) a.length (Nat.le_refl _), M.sat_defsF hu φ a x hxδ]
    exact ⟨fun i hi => (M.mem_stageSet u _).2 (hd.1 _ (List.getElem_mem hi)), hd.2⟩
  -- hence in `X`
  have hXs := (hX.2 _ _ hv).2 hδ
  rw [paramsF, SatR_exN] at hXs
  jobtain ⟨ps, hl, hpX, hψ⟩ := hXs
  have hv' : ∀ y ∈ ps ++ [x, M.stageSet u], X y := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hpX y hy
    · exact hv y hy
  have hψδ : SatR (M.stageLt δ) M.mem Eq _ (ps ++ [x, M.stageSet u]) := (hX.2 _ _ hv').1 hψ
  rw [SatR_and, ← hl, SatR_memAll ps x (M.stageSet u) ps.length (Nat.le_refl _),
    M.sat_defsF hu φ ps x hxδ] at hψδ
  refine ret ⟨ps, hl, hpX, fun p hp => ?_, hψδ.2⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  exact (M.mem_stageSet u _).1 (hψδ.1 i hi)

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

theorem L.stageSet_stage {u δ : W} (h : o.lt u δ) : stageLt o δ (stageSet o u) :=
  ⟨⟨_, stageN_wf o u⟩, rfl, h⟩

end Constructible.Hierarchy
