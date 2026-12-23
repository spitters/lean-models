/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.Cons

/-!
# Tarski's clauses as a `Δ₀` formula

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`. The meanings are the classical ones with one `J` in front.

`clauseF` is the disjunction of Tarski's clauses for a formula code `d` and a valuation code `s`,
relative to a set `t` of pairs (the satisfaction relation on the subformulas), the code-closed set
`C` and the valuation set `V`, over `[d, s, t, C, V, M, ω, 0, 1, 2, 3, 4]` (the numerals `0 … 4` are
the tags of the codes, `Constructible.Coding.Codes`). `sat_clauseF`: its meaning is `ClauseSem`.

Counterpart: Paulson, Isabelle/ZF `Satisfies_absolute.thy` (the clauses of `satisfies` as a
relativized recursion); Devlin, *Constructibility*, I.9.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 4`, `3 ↦ 9`, `4 ↦ 8`, `5 ↦ 10`, `j + 6 ↦ j + 18`: `consF` over
`[s', x, s, ω, M, 0]` read in the context of the clause for `∃`. -/
def consRen : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 9
  | 4 => 8
  | 5 => 10
  | j + 6 => j + 18

/-- Tarski's clauses over `[d, s, t, C, V, M, ω, 0, 1, 2, 3, 4]`. -/
def clauseF : Form :=
  .or
    (Form.bex 0 (Form.bex 0 (Form.bex 8 (Form.bex 9 (.and (Form.fPair 4 11 2) (.and (Form.fPair 2 1 0)
      (Form.bex 9 (Form.bex 10 (.and (L.fRel 7 3 1) (.and (L.fRel 7 2 0) (.mem 1 0))))))))))) <|
  .or
    (Form.bex 0 (Form.bex 0 (Form.bex 8 (Form.bex 9 (.and (Form.fPair 4 12 2) (.and (Form.fPair 2 1 0)
      (Form.bex 9 (Form.bex 10 (.and (L.fRel 7 3 1) (.and (L.fRel 7 2 0) (.eq 1 0))))))))))) <|
  .or (Form.bex 3 (.and (Form.fPair 1 10 0) (.neg (L.fRel 3 0 2)))) <|
  .or
    (Form.bex 0 (Form.bex 0 (Form.bex 5 (Form.bex 6 (.and (Form.fPair 4 14 2) (.and (Form.fPair 2 1 0)
      (.and (L.fRel 6 1 5) (L.fRel 6 0 5)))))))) <|
    Form.bex 3 (.and (Form.fPair 1 12 0) (Form.bex 6 (Form.bex 6
      (.and (Form.rename consRen L.consF) (L.fRel 5 2 0)))))

theorem delta0_clauseF : Form.Delta0 clauseF := by
  unfold clauseF
  repeat
    first
    | apply Form.delta0_or
    | apply Form.delta0_bex
    | apply Form.delta0_fPair
    | apply Form.delta0_rename
    | apply L.delta0_consF
    | apply Form.Delta0.and
    | apply Form.Delta0.neg
    | apply Form.Delta0.mem
    | apply Form.Delta0.eq

/-- Over `[t, C, V, M, ω, 0, 1, 2, 3, 4]`: `C` is code-closed. -/
def closedF : Form :=
  Form.ball 1 <|
  .or (Form.bex 0 (Form.bex 0 (Form.bex 7 (Form.bex 8
      (.and (Form.fPair 4 10 2) (Form.fPair 2 1 0)))))) <|
  .or (Form.bex 0 (Form.bex 0 (Form.bex 7 (Form.bex 8
      (.and (Form.fPair 4 11 2) (Form.fPair 2 1 0)))))) <|
  .or (Form.bex 2 (Form.fPair 1 9 0)) <|
  .or (Form.bex 0 (Form.bex 0 (Form.bex 4 (Form.bex 5
      (.and (Form.fPair 4 13 2) (Form.fPair 2 1 0)))))) <|
    Form.bex 2 (Form.fPair 1 11 0)

/-- Swap the first two variables. -/
def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | j + 2 => j + 2

/-- Over `[t, C, V, M, ω, 0, 1, 2, 3, 4]`: `t` is correct on `C` and `V`. -/
def correctF : Form :=
  .and closedF (Form.ball 1 (Form.ball 3 (.iff (L.fRel 2 1 0) (Form.rename swap01 clauseF))))

theorem delta0_correctF : Form.Delta0 correctF := by
  unfold correctF closedF Form.iff
  repeat
    first
    | apply Form.delta0_or
    | apply Form.delta0_bex
    | apply Form.delta0_fPair
    | apply Form.delta0_imp
    | apply Form.delta0_rename
    | apply Form.Delta0.and
    | apply Form.Delta0.neg
    | apply Form.Delta0.mem
    | apply Form.Delta0.eq

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form clauseF consRen closedF swap01 correctF)
open Hierarchy.L (consF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- The meaning of `clauseF`. -/
def ClauseSem (d s t C X A ω n₀ n₁ n₂ n₃ n₄ : S) : Prop :=
  J ((∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ M.IsPair d n₀ q ∧
      M.IsPair q i j ∧ ∃ x, M.mem x A ∧ ∃ y, M.mem y A ∧ M.Rel s i x ∧ M.Rel s j y ∧ M.mem x y) ∨
  (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ M.IsPair d n₁ q ∧
      M.IsPair q i j ∧ ∃ x, M.mem x A ∧ ∃ y, M.mem y A ∧ M.Rel s i x ∧ M.Rel s j y ∧ x = y) ∨
  (∃ d', M.mem d' C ∧ M.IsPair d n₂ d' ∧ (M.Rel t d' s → J False)) ∨
  (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ d₁, M.mem d₁ C ∧ ∃ d₂, M.mem d₂ C ∧ M.IsPair d n₃ q ∧
      M.IsPair q d₁ d₂ ∧ M.Rel t d₁ s ∧ M.Rel t d₂ s) ∨
  (∃ d', M.mem d' C ∧ M.IsPair d n₄ d' ∧ ∃ x, M.mem x A ∧ ∃ s', M.mem s' X ∧
      M.ConsSem s' x s ω A n₀ ∧ M.Rel t d' s'))

instance (d s t C X A ω n₀ n₁ n₂ n₃ n₄ : S) : Closed (M.ClauseSem d s t C X A ω n₀ n₁ n₂ n₃ n₄) :=
  inferInstanceAs (Closed (J _))

/-! ## Code-closed sets and correct satisfaction relations -/

/-- `C` is code-closed: every member of `C` has the form of a code, with its immediate subcodes in `C`. -/
def ClosedSem (C ω n₀ n₁ n₂ n₃ n₄ : S) : Prop :=
  ∀ d, M.mem d C → J (
    (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ M.IsPair d n₀ q ∧
      M.IsPair q i j) ∨
    (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ M.IsPair d n₁ q ∧
      M.IsPair q i j) ∨
    (∃ d', M.mem d' C ∧ M.IsPair d n₂ d') ∨
    (∃ u, M.mem u d ∧ ∃ q, M.mem q u ∧ ∃ d₁, M.mem d₁ C ∧ ∃ d₂, M.mem d₂ C ∧ M.IsPair d n₃ q ∧
      M.IsPair q d₁ d₂) ∨
    (∃ d', M.mem d' C ∧ M.IsPair d n₄ d'))

instance (C ω n₀ n₁ n₂ n₃ n₄ : S) : Closed (M.ClosedSem C ω n₀ n₁ n₂ n₃ n₄) :=
  inferInstanceAs (Closed (∀ d, M.mem d C → J _))

/-- `t` obeys Tarski's clauses on the code-closed set `C` and the valuations `X`. -/
def CorrectSem (t C X A ω n₀ n₁ n₂ n₃ n₄ : S) : Prop :=
  M.ClosedSem C ω n₀ n₁ n₂ n₃ n₄ ∧
    ∀ d, M.mem d C → ∀ s, M.mem s X → (M.Rel t d s ↔ M.ClauseSem d s t C X A ω n₀ n₁ n₂ n₃ n₄)

instance (t C X A ω n₀ n₁ n₂ n₃ n₄ : S) : Closed (M.CorrectSem t C X A ω n₀ n₁ n₂ n₃ n₄) :=
  inferInstanceAs (Closed (_ ∧ ∀ d, M.mem d C → ∀ s, M.mem s X → (M.Rel t d s ↔ M.ClauseSem ..)))

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- `fPair`, for `satJ_*`. -/
theorem satJ_fPair {ip ix iy : Nat} {v : List S} {p x y : S} (hp : v[ip]? = some p)
    (hx : v[ix]? = some x) (hy : v[iy]? = some y) : M.SatU (Form.fPair ip ix iy) v ↔ J (M.IsPair p x y) :=
  satJ_of (M.sat_fPair noLast hp hx hy)

/-- `fRel`, for `satJ_*`. -/
theorem satJ_fRel {ig ia ib : Nat} {v : List S} {g a b : S} (hg : v[ig]? = some g)
    (ha : v[ia]? = some a) (hb : v[ib]? = some b) : M.SatU (Hierarchy.L.fRel ig ia ib) v ↔ J (M.Rel g a b) :=
  satJ_of (M.sat_fRel noLast hg ha hb)

/-- **The meaning of Tarski's clauses.** -/
theorem sat_clauseF (d s t C X A ω n₀ n₁ n₂ n₃ n₄ : S) :
    M.SatU clauseF [d, s, t, C, X, A, ω, n₀, n₁, n₂, n₃, n₄] ↔
      M.ClauseSem d s t C X A ω n₀ n₁ n₂ n₃ n₄ := by
  have P := @satJ_fPair _ _ _ M noLast
  have R := @satJ_fRel _ _ _ M noLast
  refine satJ_or ?_ (satJ_or ?_ (satJ_or ?_ (satJ_or ?_ ?_)))
  · exact satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
      satJ_and (P rfl rfl rfl) (satJ_and (P rfl rfl rfl) (satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
        satJ_and (R rfl rfl rfl) (satJ_and (R rfl rfl rfl) (satJ_of (satU_mem rfl rfl)))))
  · exact satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
      satJ_and (P rfl rfl rfl) (satJ_and (P rfl rfl rfl) (satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
        satJ_and (R rfl rfl rfl) (satJ_and (R rfl rfl rfl) (satJ_of (satU_eq rfl rfl)))))
  · exact satJ_bex rfl fun _ => satJ_and (P rfl rfl rfl) (satJ_neg (R rfl rfl rfl))
  · exact satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
      satJ_and (P rfl rfl rfl) (satJ_and (P rfl rfl rfl) (satJ_and (R rfl rfl rfl) (R rfl rfl rfl)))
  · refine satJ_bex rfl fun d' => satJ_and (P rfl rfl rfl) (satJ_bex rfl fun x => satJ_bex rfl fun s' =>
      satJ_and (satJ_of (satU_rename [s', x, s, ω, A, n₀] (fun j => ?_) (M.sat_consF noLast s' x s ω A n₀)))
        (R rfl rfl rfl))
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | _ + 6 => rfl

theorem sat_closedF (t C X A ω n₀ n₁ n₂ n₃ n₄ : S) :
    M.SatU closedF [t, C, X, A, ω, n₀, n₁, n₂, n₃, n₄] ↔ M.ClosedSem C ω n₀ n₁ n₂ n₃ n₄ := by
  have P := @satJ_fPair _ _ _ M noLast
  refine satU_ball rfl fun d => satJ_or ?_ (satJ_or ?_ (satJ_or ?_ (satJ_or ?_ ?_)))
  · exact satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
      satJ_and (P rfl rfl rfl) (P rfl rfl rfl)
  · exact satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
      satJ_and (P rfl rfl rfl) (P rfl rfl rfl)
  · exact satJ_bex rfl fun _ => P rfl rfl rfl
  · exact satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
      satJ_and (P rfl rfl rfl) (P rfl rfl rfl)
  · exact satJ_bex rfl fun _ => P rfl rfl rfl

/-- **The meaning of `correctF`.** -/
theorem sat_correctF (t C X A ω n₀ n₁ n₂ n₃ n₄ : S) :
    M.SatU correctF [t, C, X, A, ω, n₀, n₁, n₂, n₃, n₄] ↔ M.CorrectSem t C X A ω n₀ n₁ n₂ n₃ n₄ :=
  and_congr (M.sat_closedF noLast t C X A ω n₀ n₁ n₂ n₃ n₄)
    (satU_ball rfl fun d => satU_ball rfl fun s => satU_iff (M.sat_fRel noLast rfl rfl rfl)
      (satU_rename [d, s, t, C, X, A, ω, n₀, n₁, n₂, n₃, n₄] (fun j => by
        match j with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl) (M.sat_clauseF noLast d s t C X A ω n₀ n₁ n₂ n₃ n₄)))

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} {o : WO W}

namespace L

/-- The meaning of `clauseF`. -/
def ClauseSem (d s t C V M ω n₀ n₁ n₂ n₃ n₄ : L o) : Prop :=
  (∃ u, mem o u d ∧ ∃ q, mem o q u ∧ ∃ i, mem o i ω ∧ ∃ j, mem o j ω ∧ IsPair o d n₀ q ∧
      IsPair o q i j ∧ ∃ x, mem o x M ∧ ∃ y, mem o y M ∧ Rel o s i x ∧ Rel o s j y ∧ mem o x y) ∨
  (∃ u, mem o u d ∧ ∃ q, mem o q u ∧ ∃ i, mem o i ω ∧ ∃ j, mem o j ω ∧ IsPair o d n₁ q ∧
      IsPair o q i j ∧ ∃ x, mem o x M ∧ ∃ y, mem o y M ∧ Rel o s i x ∧ Rel o s j y ∧ x = y) ∨
  (∃ d', mem o d' C ∧ IsPair o d n₂ d' ∧ ¬ Rel o t d' s) ∨
  (∃ u, mem o u d ∧ ∃ q, mem o q u ∧ ∃ d₁, mem o d₁ C ∧ ∃ d₂, mem o d₂ C ∧ IsPair o d n₃ q ∧
      IsPair o q d₁ d₂ ∧ Rel o t d₁ s ∧ Rel o t d₂ s) ∨
  (∃ d', mem o d' C ∧ IsPair o d n₄ d' ∧ ∃ x, mem o x M ∧ ∃ s', mem o s' V ∧
      ConsSem s' x s ω M n₀ ∧ Rel o t d' s')

/-- `C` is code-closed: every member of `C` has the form of a code, with its immediate subcodes in `C`. -/
def ClosedSem (C ω n₀ n₁ n₂ n₃ n₄ : L o) : Prop :=
  ∀ d, mem o d C →
    (∃ u, mem o u d ∧ ∃ q, mem o q u ∧ ∃ i, mem o i ω ∧ ∃ j, mem o j ω ∧ IsPair o d n₀ q ∧
      IsPair o q i j) ∨
    (∃ u, mem o u d ∧ ∃ q, mem o q u ∧ ∃ i, mem o i ω ∧ ∃ j, mem o j ω ∧ IsPair o d n₁ q ∧
      IsPair o q i j) ∨
    (∃ d', mem o d' C ∧ IsPair o d n₂ d') ∨
    (∃ u, mem o u d ∧ ∃ q, mem o q u ∧ ∃ d₁, mem o d₁ C ∧ ∃ d₂, mem o d₂ C ∧ IsPair o d n₃ q ∧
      IsPair o q d₁ d₂) ∨
    (∃ d', mem o d' C ∧ IsPair o d n₄ d')

/-- `t` obeys Tarski's clauses on the code-closed set `C` and the valuations `V`. -/
def CorrectSem (t C V M ω n₀ n₁ n₂ n₃ n₄ : L o) : Prop :=
  ClosedSem C ω n₀ n₁ n₂ n₃ n₄ ∧
    ∀ d, mem o d C → ∀ s, mem o s V → (Rel o t d s ↔ ClauseSem d s t C V M ω n₀ n₁ n₂ n₃ n₄)

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em noLast

/-- **The meaning of Tarski's clauses.** -/
theorem sat_clauseF (d s t C V M ω n₀ n₁ n₂ n₃ n₄ : L o) :
    SatR (fun _ => True) (mem o) Eq clauseF [d, s, t, C, V, M, ω, n₀, n₁, n₂, n₃, n₄] ↔
      ClauseSem d s t C V M ω n₀ n₁ n₂ n₃ n₄ := by
  recover em => (Univ.classic em o).sat_clauseF noLast d s t C V M ω n₀ n₁ n₂ n₃ n₄

theorem sat_closedF (t C V M ω n₀ n₁ n₂ n₃ n₄ : L o) :
    SatR (fun _ => True) (mem o) Eq closedF [t, C, V, M, ω, n₀, n₁, n₂, n₃, n₄] ↔
      ClosedSem C ω n₀ n₁ n₂ n₃ n₄ := by
  recover em => (Univ.classic em o).sat_closedF noLast t C V M ω n₀ n₁ n₂ n₃ n₄

/-- **The meaning of `correctF`.** -/
theorem sat_correctF (t C V M ω n₀ n₁ n₂ n₃ n₄ : L o) :
    SatR (fun _ => True) (mem o) Eq correctF [t, C, V, M, ω, n₀, n₁, n₂, n₃, n₄] ↔
      CorrectSem t C V M ω n₀ n₁ n₂ n₃ n₄ := by
  recover em => (Univ.classic em o).sat_correctF noLast t C V M ω n₀ n₁ n₂ n₃ n₄

end L

end Constructible.Hierarchy
