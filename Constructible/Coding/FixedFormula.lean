/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.Bounds

/-!
# Satisfaction of a fixed formula at coded valuations is `Δ₀`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; `SatR_rename_lt` has a classical form and a general one.

For a formula `φ`, `tarskiUnfold φ k` is a `Δ₀` formula over a valuation whose variable `0` is a valuation
code `s` and whose variables `k, k + 1, k + 2, k + 3, …` are `A, X, ω, 0, 1, …, B - 1` (the variables
of `φ` are below `B = φ.numBound`): atoms read the values of `s` at the numerals (`Rel`), quantifiers range over
`x ∈ A` and `s' ∈ X` with `s' = cons(x, s)` (`L.consF`). `sat_tarskiUnfold`: **if `s` codes `v` over `A`
and `X` is the set of codes of lists over `A`, `tarskiUnfold φ` holds iff `(A, ∈) ⊨ φ[v]`.**

The satisfaction relation at the subformulas of a fixed `φ` is then definable over a stage a fixed
number of steps above `A`.

Counterpart: the Tarski unfolding of a fixed formula (Devlin, *Constructibility*, I.9; Kunen,
*Set Theory*, IV.5, the absoluteness of `M ⊨ φ` for a fixed `φ`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- Every variable of `φ` is below `B` (under `n` binders, below `B + n`), as a boolean. -/
def Form.vlt : Nat → Form → Bool
  | B, .mem i j => decide (i < B) && decide (j < B)
  | B, .eq i j => decide (i < B) && decide (j < B)
  | B, .neg φ => Form.vlt B φ
  | B, .and φ ψ => Form.vlt B φ && Form.vlt B ψ
  | B, .ex φ => Form.vlt (B + 1) φ

/-- One more than the largest variable index occurring in an atom of `φ` (indices as written). -/
def Form.numBound : Form → Nat
  | .mem i j => max (i + 1) (j + 1)
  | .eq i j => max (i + 1) (j + 1)
  | .neg φ => Form.numBound φ
  | .and φ ψ => max (Form.numBound φ) (Form.numBound ψ)
  | .ex φ => Form.numBound φ

/-- **Renaming with a variable bound**: only the variables below the bound must agree. -/
theorem SatR_rename_lt {α : Type u} {D : α → Prop} {m e : α → α → Prop} :
    ∀ (φ : Form) (n : Nat) (f : Nat → Nat) (v v' : List α), Form.vlt n φ = true →
      (∀ i, i < n → v'[f i]? = v[i]?) →
      (SatR D m e (Form.rename f φ) v' ↔ SatR D m e φ v) := by
  intro φ
  induction φ with
  | mem i j =>
    intro n f v v' hb h
    simp only [Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Form.rename, SatR, h i hb.1, h j hb.2]
  | eq i j =>
    intro n f v v' hb h
    simp only [Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Form.rename, SatR, h i hb.1, h j hb.2]
  | neg φ ih =>
    intro n f v v' hb h
    exact not_congr (ih n f v v' hb h)
  | and φ ψ ih₁ ih₂ =>
    intro n f v v' hb h
    simp only [Form.vlt, Bool.and_eq_true] at hb
    exact and_congr (ih₁ n f v v' hb.1 h) (ih₂ n f v v' hb.2 h)
  | ex φ ih =>
    intro n f v v' hb h
    simp only [Form.rename, SatR]
    refine exists_congr fun x => and_congr Iff.rfl (ih (n + 1) (Form.up f) (x :: v) (x :: v') hb ?_)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp only [Form.up, List.getElem?_cons_succ, h i (by omega)]

/-- `consF` read with `s', x, s` at `0, 1, 2` and `M, ω, 0` at `k, k + 2, k + 3`. -/
def tarskiUnfoldConsRen (k : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => k + 2
  | 4 => k
  | 5 => k + 3
  | j + 6 => j + 6

theorem consF_vlt : Form.vlt 6 L.consF = true := by decide

/-- **The Tarski unfolding of `φ`** with the current valuation code at `0` and `M, V, ω, 0, 1, …` at
`k, k + 1, …`. -/
def tarskiUnfold : Form → Nat → Form
  | .mem i j, k => Form.bex k (Form.bex (k + 1)
      (.and (L.fRel 2 (k + 5 + i) 1) (.and (L.fRel 2 (k + 5 + j) 0) (.mem 1 0))))
  | .eq i j, k => Form.bex k (Form.bex (k + 1)
      (.and (L.fRel 2 (k + 5 + i) 1) (.and (L.fRel 2 (k + 5 + j) 0) (.eq 1 0))))
  | .neg φ, k => .neg (tarskiUnfold φ k)
  | .and φ ψ, k => .and (tarskiUnfold φ k) (tarskiUnfold ψ k)
  | .ex φ, k => Form.bex k (Form.bex (k + 2)
      (.and (Form.rename (tarskiUnfoldConsRen (k + 2)) L.consF) (tarskiUnfold φ (k + 2))))

theorem delta0_tarskiUnfold : ∀ (φ : Form) (k : Nat), Form.Delta0 (tarskiUnfold φ k) := by
  intro φ
  induction φ with
  | mem i j => intro k; exact Form.delta0_bex (Form.delta0_bex (.and (L.delta0_fRel _ _ _)
      (.and (L.delta0_fRel _ _ _) (.mem _ _))))
  | eq i j => intro k; exact Form.delta0_bex (Form.delta0_bex (.and (L.delta0_fRel _ _ _)
      (.and (L.delta0_fRel _ _ _) (.eq _ _))))
  | neg φ ih => intro k; exact .neg (ih k)
  | and φ ψ ih₁ ih₂ => intro k; exact .and (ih₁ k) (ih₂ k)
  | ex φ ih => intro k; exact Form.delta0_bex (Form.delta0_bex
      (.and (Form.delta0_rename L.delta0_consF _) (ih (k + 2))))

end Constructible.Hierarchy

open Truth
open Constructible.Hierarchy (Form)

/-- **Renaming with a variable bound**: only the variables below the bound must agree. -/
theorem Constructible.Rel.SatR_rename_lt [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop} :
    ∀ (φ : Form) (n : Nat) (f : Nat → Nat) (v v' : List α), Form.vlt n φ = true →
      (∀ i, i < n → v'[f i]? = v[i]?) →
      (SatR D m e (Form.rename f φ) v' ↔ SatR D m e φ v) := by
  intro φ
  induction φ with
  | mem i j =>
    intro n f v v' hb h
    simp only [Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Form.rename, SatR, h i hb.1, h j hb.2]
  | eq i j =>
    intro n f v v' hb h
    simp only [Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Form.rename, SatR, h i hb.1, h j hb.2]
  | neg φ ih =>
    intro n f v v' hb h
    exact imp_congr (ih n f v v' hb h) Iff.rfl
  | and φ ψ ih₁ ih₂ =>
    intro n f v v' hb h
    simp only [Form.vlt, Bool.and_eq_true] at hb
    exact and_congr (ih₁ n f v v' hb.1 h) (ih₂ n f v v' hb.2 h)
  | ex φ ih =>
    intro n f v v' hb h
    simp only [Form.rename, SatR]
    refine J_congr (exists_congr fun x => and_congr Iff.rfl (ih (n + 1) (Form.up f) (x :: v) (x :: v') hb ?_))
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp only [Form.up, List.getElem?_cons_succ, h i (by omega)]

namespace Constructible.Univ

open Hierarchy (tarskiUnfold tarskiUnfoldConsRen consF_vlt)
open Hierarchy.L (fRel consF)
open Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- `satU_rename` with a variable bound. -/
theorem satU_rename_lt {φ : Form} {P : Prop} {f : Nat → Nat} (n : Nat) (v : List S) {v' : List S}
    (hb : Form.vlt n φ = true) (hf : ∀ i, i < n → v'[f i]? = v[i]?) (h : M.SatU φ v ↔ P) :
    M.SatU (Form.rename f φ) v' ↔ P := (SatR_rename_lt φ n f v v' hb hf).trans h

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w)) {A X : S}
  (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
  (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))

include noLast

/-- The unfolding of an atom. -/
theorem sat_tarskiUnfoldAtom {i j k : Nat} {e : List S} {s : S} {v : List S} {r : S → S → Prop} {af : Form}
    (haf : ∀ y x, M.SatU af (y :: x :: e) ↔ r x y) (hs0 : e[0]? = some s) (hk : e[k]? = some A)
    (hi : e[k + 3 + i]? = some (N.numeral i)) (hj : e[k + 3 + j]? = some (N.numeral j))
    (hs : N.IsValCode s v) (hv : ∀ x ∈ v, M.mem x A) :
    M.SatU (Form.bex k (Form.bex (k + 1) (.and (fRel 2 (k + 5 + i) 1) (.and (fRel 2 (k + 5 + j) 0) af)))) e ↔
      J (∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ r x y) := by
  have R := @satJ_fRel _ _ _ M noLast
  have ei : ∀ y x : S, (y :: x :: e)[k + 5 + i]? = some (N.numeral i) := fun y x => by
    rw [show k + 5 + i = k + 3 + i + 2 by omega]; exact hi
  have ej : ∀ y x : S, (y :: x :: e)[k + 5 + j]? = some (N.numeral j) := fun y x => by
    rw [show k + 5 + j = k + 3 + j + 2 by omega]; exact hj
  refine (satJ_bex hk fun x => satJ_bex (y := A) hk fun y =>
    satJ_and (R hs0 (ei y x) rfl) (satJ_and (R hs0 (ej y x) rfl) (satJ_of (haf y x)))).trans ⟨fun h => ?_, fun h => ?_⟩
  · jobtain ⟨x, _, y, _, h1, h2, h3⟩ := h
    jobtain h1 := (N.rel_valCode noLast hs i x).1 h1
    jobtain h2 := (N.rel_valCode noLast hs j y).1 h2
    exact ret ⟨x, y, h1, h2, h3⟩
  · jobtain ⟨x, y, hx, hy, hxy⟩ := h
    exact ret ⟨x, hv x (List.mem_of_getElem? hx), y, hv y (List.mem_of_getElem? hy),
      (N.rel_valCode noLast hs i x).2 (ret hx), (N.rel_valCode noLast hs j y).2 (ret hy), hxy⟩

include hX hcode in
/-- **The Tarski unfolding means satisfaction**: with `s` the code of `v` over `A`, `X` the set of
the codes of the lists over `A`, and `A, X, ω, 0, 1, …` at `k, k + 1, …` of the valuation,
`tarskiUnfold φ k` holds iff `(A, ∈) ⊨ φ[v]`. -/
theorem sat_tarskiUnfold : ∀ (φ : Form) (k : Nat) (e : List S) (s : S) (v : List S),
    e[0]? = some s → e[k]? = some A → e[k + 1]? = some X → e[k + 2]? = some N.omega →
    e[k + 3]? = some (N.numeral 0) →
    (∀ i, i < φ.numBound → e[k + 3 + i]? = some (N.numeral i)) →
    N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
    (M.SatU (tarskiUnfold φ k) e ↔ M.SatIn A φ v) := by
  have := M.eqS_closed
  intro φ
  induction φ with
  | mem i j =>
    intro k e s v hs0 hk _ _ _ hN hs hv
    exact N.sat_tarskiUnfoldAtom noLast (r := M.mem) (fun _ _ => satU_mem rfl rfl) hs0 hk
      (hN i (by simp [Form.numBound]; omega)) (hN j (by simp [Form.numBound]; omega)) hs hv
  | eq i j =>
    intro k e s v hs0 hk _ _ _ hN hs hv
    exact N.sat_tarskiUnfoldAtom noLast (r := Eq) (fun _ _ => satU_eq rfl rfl) hs0 hk
      (hN i (by simp [Form.numBound]; omega)) (hN j (by simp [Form.numBound]; omega)) hs hv
  | neg φ ih =>
    intro k e s v hs0 hk hk1 hk2 hk3 hN hs hv
    exact imp_congr (ih k e s v hs0 hk hk1 hk2 hk3 hN hs hv) Iff.rfl
  | and φ ψ ih₁ ih₂ =>
    intro k e s v hs0 hk hk1 hk2 hk3 hN hs hv
    exact and_congr
      (ih₁ k e s v hs0 hk hk1 hk2 hk3 (fun i hi => hN i (by simp [Form.numBound]; omega)) hs hv)
      (ih₂ k e s v hs0 hk hk1 hk2 hk3 (fun i hi => hN i (by simp [Form.numBound]; omega)) hs hv)
  | ex φ ih =>
    intro k e s v hs0 hk hk1 hk2 hk3 hN hs hv
    refine (SatR_bex hk).trans (J_congr (exists_congr fun x => (Iff.of_eq (true_and _)).trans
      (and_congr_right fun hxA => ?_)))
    have hxv := cons_mem hxA hv
    -- the matrix at `s'`
    have hcons : ∀ s' : S, M.SatU (Form.rename (tarskiUnfoldConsRen (k + 2)) consF) (s' :: x :: e) ↔
        N.IsValCode s' (x :: v) := fun s' =>
      (satU_rename_lt 6 [s', x, s, N.omega, A, N.numeral 0] consF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => exact hs0
        | 3, _ => exact hk2
        | 4, _ => exact hk
        | 5, _ => exact hk3) (M.sat_consF noLast s' x s N.omega A (N.numeral 0))).trans (N.consF_iff noLast hs hv)
    have hih : ∀ s' : S, N.IsValCode s' (x :: v) →
        (M.SatU (tarskiUnfold φ (k + 2)) (s' :: x :: e) ↔ M.SatIn A φ (x :: v)) := fun s' hs' =>
      ih (k + 2) (s' :: x :: e) s' (x :: v) rfl hk
        (by rw [show k + 2 + 1 = k + 1 + 2 by omega]; exact hk1) hk2
        (by rw [show k + 2 + 3 = k + 3 + 2 by omega]; exact hk3)
        (fun i hi => by
          rw [show k + 2 + 3 + i = k + 3 + i + 2 by omega]
          exact hN i hi) hs' hxv
    refine (SatR_bex (D := fun _ => True) (m := M.mem) (v := x :: e) (j := k + 2) (y := X) hk1).trans ⟨fun h => ?_, fun hsat => ?_⟩
    · jobtain ⟨s', _, _, h1, h2⟩ := h
      exact (hih s' ((hcons s').1 h1)).1 h2
    · exact map (fun ⟨s', hs'⟩ => ⟨s', trivial, (hX s').2 (ret ⟨_, hxv, hs'⟩), (hcons s').2 hs',
        (hih s' hs').2 hsat⟩) (hcode (x :: v) hxv)

end NatStages

end Constructible.Univ
