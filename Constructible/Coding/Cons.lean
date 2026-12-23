/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.Sequence

/-!
# The successor and `cons` of valuation codes as `Δ₀` formulas

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`.

* `Form.fSuccF ia ib`: `v_ib = v_ia ∪ {v_ia}` (`sat_fSuccF`, `IsSuccSet`); on numerals,
  `isSuccSet_numeral`.
* `L.consF`: over `[s', x, s, ω, M, 0]`, `s'` is the code of `x :: v` when `s` codes `v`
  (`sat_consF`, `consF_iff`): every member of `s'` is `(0, x)` or `(i + 1, a)` with
  `(i, a) ∈ s`, `(0, x) ∈ s'`, and `(i + 1, a) ∈ s'` for every `(i, a) ∈ s`.

Counterpart: Paulson, Isabelle/ZF `L_axioms.thy` (`Cons` and `nth` relativized and absolute).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

namespace Form

/-- `v_ib = v_ia ∪ {v_ia}`. -/
def fSuccF (ia ib : Nat) : Form :=
  .and (ball ib (.or (.mem 0 (ia + 1)) (.eq 0 (ia + 1))))
    (.and (.mem ia ib) (ball ia (.mem 0 (ib + 1))))

theorem delta0_fSuccF (ia ib : Nat) : Delta0 (fSuccF ia ib) :=
  .and (delta0_ball (delta0_or (.mem _ _) (.eq _ _))) (.and (.mem _ _) (delta0_ball (.mem _ _)))

end Form

namespace L

/-- Over `[s', x, s, ω, M, 0]`: `s'` is `(0, x)` added to the shift of `s`. -/
def consF : Form :=
  .and (Form.ball 0 (.or (Form.fPair 0 6 2) (Form.bex 4 (Form.bex 5 (Form.bex 7
      (.and (Form.fSuccF 2 1) (.and (fRel 6 2 0) (Form.fPair 3 1 0))))))))
    (.and (Form.bex 0 (Form.fPair 0 6 2))
      (Form.ball 3 (Form.ball 4 (Form.ball 6
        (.imp (.and (Form.fSuccF 2 1) (fRel 5 2 0)) (fRel 3 1 0))))))

theorem delta0_consF : Form.Delta0 consF :=
  .and (Form.delta0_ball (Form.delta0_or (Form.delta0_fPair _ _ _) (Form.delta0_bex
      (Form.delta0_bex (Form.delta0_bex (.and (Form.delta0_fSuccF _ _)
        (.and (delta0_fRel _ _ _) (Form.delta0_fPair _ _ _))))))))
    (.and (Form.delta0_bex (Form.delta0_fPair _ _ _))
      (Form.delta0_ball (Form.delta0_ball (Form.delta0_ball
        (Form.delta0_imp (.and (Form.delta0_fSuccF _ _) (delta0_fRel _ _ _))
          (delta0_fRel _ _ _))))))

end L

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (fRel consF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

theorem sat_fSuccF {ia ib : Nat} {v : List S} {a b : S} (ha : v[ia]? = some a)
    (hb : v[ib]? = some b) : M.SatU (Form.fSuccF ia ib) v ↔ M.IsSuccSet a b := by
  have ha' : ∀ z : S, (z :: v)[ia + 1]? = some a := fun z => by simpa using ha
  have hb' : ∀ z : S, (z :: v)[ib + 1]? = some b := fun z => by simpa using hb
  have e : M.SatU (Form.fSuccF ia ib) v ↔
      (∀ z, M.mem z b → J (M.mem z a ∨ z = a)) ∧ M.mem a b ∧ ∀ z, M.mem z a → M.mem z b :=
    and_congr (satU_ball hb fun z => satJ_or (satJ_of (satU_mem rfl (ha' z))) (satJ_of (satU_eq rfl (ha' z))))
      (and_congr (satU_mem ha hb) (satU_ball ha fun z => satU_mem rfl (hb' z)))
  refine e.trans ⟨fun ⟨h1, h2, h3⟩ z => ⟨h1 z, fun h => ?_⟩,
    fun h => ⟨fun z => (h z).1, (h a).2 (ret (Or.inr rfl)), fun z hz => (h z).2 (ret (Or.inl hz))⟩⟩
  jcases h with hz | rfl
  · exact h3 z hz
  · exact h2

/-! ## `cons` of valuation codes -/

/-- The meaning of `consF`. -/
def ConsSem (s' x s ω A n₀ : S) : Prop :=
  (∀ q, M.mem q s' → J (M.IsPair q n₀ x ∨ ∃ i, M.mem i ω ∧ ∃ i', M.mem i' ω ∧ ∃ a, M.mem a A ∧
      M.IsSuccSet i i' ∧ M.Rel s i a ∧ M.IsPair q i' a)) ∧
    J (∃ q, M.mem q s' ∧ M.IsPair q n₀ x) ∧
    (∀ i, M.mem i ω → ∀ i', M.mem i' ω → ∀ a, M.mem a A → M.IsSuccSet i i' ∧ M.Rel s i a →
      M.Rel s' i' a)

instance (s' x s ω A n₀ : S) : Closed (M.ConsSem s' x s ω A n₀) := inferInstanceAs (Closed (_ ∧ _ ∧ _))

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

theorem sat_consF (s' x s ω A n₀ : S) :
    M.SatU consF [s', x, s, ω, A, n₀] ↔ M.ConsSem s' x s ω A n₀ :=
  and_congr
    (satU_ball rfl fun _ => satJ_or (satJ_of (M.sat_fPair noLast rfl rfl rfl))
      (satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ =>
        satJ_and (satJ_of (M.sat_fSuccF rfl rfl)) (satJ_and (satJ_of (M.sat_fRel noLast rfl rfl rfl))
          (satJ_of (M.sat_fPair noLast rfl rfl rfl)))))
    (and_congr (satJ_bex rfl fun _ => satJ_of (M.sat_fPair noLast rfl rfl rfl))
      (satU_ball rfl fun _ => satU_ball rfl fun _ => satU_ball rfl fun _ =>
        satU_imp (and_congr (M.sat_fSuccF rfl rfl) (M.sat_fRel noLast rfl rfl rfl)) (M.sat_fRel noLast rfl rfl rfl)))

namespace NatStages

variable {M} (N : M.NatStages)

omit noLast in
/-- On numerals, the successor set is the next numeral. -/
theorem isSuccSet_numeral (i : Nat) (b : S) : M.IsSuccSet (N.numeral i) b ↔ b = N.numeral (i + 1) := by
  constructor
  · intro h
    exact M.ext _ _ fun z => (h z).trans (N.numeral_succ i z).symm
  · rintro rfl z
    exact N.numeral_succ i z

/-- **`consF` defines `cons`**: for `s` the code of `v` over `A`, the meaning of
`consF` at `s'` (with `ω` and the numeral `0`) says that `s'` codes `x :: v`. -/
theorem consF_iff {s s' x A : S} {v : List S} (hs : N.IsValCode s v) (hvA : ∀ y ∈ v, M.mem y A) :
    M.ConsSem s' x s N.omega A (N.numeral 0) ↔ N.IsValCode s' (x :: v) := by
  -- the pairs of `s`
  have relS := N.rel_valCode noLast hs
  have nuω : ∀ k, M.mem (N.numeral k) N.omega := fun k => (N.mem_omega _).2 (ret ⟨k, rfl⟩)
  constructor
  · rintro ⟨h1, h2, h3⟩ q
    constructor
    · intro hq
      jcases h1 q hq with h | ⟨i, hi, i', _, a, _, hsucc, hrel, hq'⟩
      · exact ret ⟨0, x, rfl, h⟩
      · jobtain ⟨k, rfl⟩ := (N.mem_omega i).1 hi
        rw [N.isSuccSet_numeral] at hsucc
        subst hsucc
        exact map (fun hk => ⟨k + 1, a, by simpa using hk, hq'⟩) ((relS k a).1 hrel)
    · intro h
      jobtain ⟨i, y, hy, hq⟩ := h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy
        jobtain ⟨q', hq', hq'x⟩ := h2
        rw [M.pair_unique hq hq'x]
        exact hq'
      | succ k =>
        simp only [List.getElem?_cons_succ] at hy
        jobtain ⟨q', hq', hq'y⟩ := h3 (N.numeral k) (nuω k) (N.numeral (k + 1)) (nuω (k + 1)) y
          (hvA y (List.mem_of_getElem? hy)) ⟨(N.isSuccSet_numeral k _).2 rfl, (relS k y).2 (ret hy)⟩
        rw [M.pair_unique hq hq'y]
        exact hq'
  · intro h
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · jobtain ⟨i, y, hy, hq'⟩ := (h q).1 hq
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy
        exact ret (Or.inl hq')
      | succ k =>
        simp only [List.getElem?_cons_succ] at hy
        exact ret (Or.inr ⟨N.numeral k, nuω k, N.numeral (k + 1), nuω (k + 1), y, hvA y (List.mem_of_getElem? hy),
          (N.isSuccSet_numeral k _).2 rfl, (relS k y).2 (ret hy), hq'⟩)
    · exact map (fun ⟨q, hq⟩ => ⟨q, (h q).2 (ret ⟨0, x, rfl, hq⟩), hq⟩) (M.exists_pair noLast (N.numeral 0) x)
    · rintro i hi i' _ a _ ⟨hsucc, hrel⟩
      jobtain ⟨k, rfl⟩ := (N.mem_omega i).1 hi
      rw [N.isSuccSet_numeral] at hsucc
      subst hsucc
      jobtain hk := (relS k a).1 hrel
      exact map (fun ⟨q, hq⟩ => ⟨q, (h q).2 (ret ⟨k + 1, a, by simpa using hk, hq⟩), hq⟩)
        (M.exists_pair noLast (N.numeral (k + 1)) a)

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} {o : WO W}

namespace L

/-- The meaning of `consF`. -/
def ConsSem (s' x s ω M n₀ : L o) : Prop :=
  (∀ q, mem o q s' → IsPair o q n₀ x ∨ ∃ i, mem o i ω ∧ ∃ i', mem o i' ω ∧ ∃ a, mem o a M ∧
      IsSuccSet o i i' ∧ Rel o s i a ∧ IsPair o q i' a) ∧
    (∃ q, mem o q s' ∧ IsPair o q n₀ x) ∧
    (∀ i, mem o i ω → ∀ i', mem o i' ω → ∀ a, mem o a M → IsSuccSet o i i' ∧ Rel o s i a →
      Rel o s' i' a)

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em in
theorem sat_fSuccF {ia ib : Nat} {v : List (L o)} {a b : L o} (ha : v[ia]? = some a)
    (hb : v[ib]? = some b) :
    SatR (fun _ => True) (mem o) Eq (Form.fSuccF ia ib) v ↔ IsSuccSet o a b := by
  recover em => (Univ.classic em o).sat_fSuccF ha hb

include em noLast in
theorem sat_consF (s' x s ω M n₀ : L o) :
    SatR (fun _ => True) (mem o) Eq consF [s', x, s, ω, M, n₀] ↔ ConsSem s' x s ω M n₀ := by
  recover em => (Univ.classic em o).sat_consF noLast s' x s ω M n₀

variable (S : NatStages o)

include em in
/-- On numerals, the successor set is the next numeral. -/
theorem isSuccSet_numeral (i : Nat) (b : L o) : IsSuccSet o (numeral S i) b ↔ b = numeral S (i + 1) := by
  recover em => (S.toUniv em).isSuccSet_numeral i b

include em noLast in
/-- **`consF` defines `cons`**: for `s` the code of `v` over `M`, the meaning of
`consF` at `s'` (with `ω` and the numeral `0`) says that `s'` codes `x :: v`. -/
theorem consF_iff {s s' x M : L o} {v : List (L o)} (hs : IsValCode S s v)
    (hvM : ∀ y ∈ v, mem o y M) :
    ConsSem s' x s (omega S) M (numeral S 0) ↔ IsValCode S s' (x :: v) := by
  recover em => (S.toUniv em).consF_iff noLast (s := s) (s' := s') (x := x) (A := M) (v := v) (by recover hs) hvM

end L

end Constructible.Hierarchy
