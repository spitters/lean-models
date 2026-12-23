/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Relativize

/-!
# Formulas and valuations as elements of `L W`, satisfaction sets

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`. Equality of formulas is under `J`.

Formulas are coded by Kuratowski pairs of numerals (`NatStages.numeral`): `mem i j` by
`(0, (i, j))`, `eq i j` by `(1, (i, j))`, `neg φ` by `(2, ⌜φ⌝)`, `and φ ψ` by `(3, (⌜φ⌝, ⌜ψ⌝))`,
`ex φ` by `(4, ⌜φ⌝)`; valuations by `∅` and `(x, s)`.

* `IsCode c φ`, `exists_code`, `code_unique`, `code_inj` (distinct formulas have distinct
  codes; by `pair_inj` and `numeral_injective`);
* `IsListCode s v`, `exists_listCode`, `listCode_unique`, `listCode_inj`;
* `SatSet A T`: `T` is a set of pairs `(⌜φ⌝, ⌜v⌝)` obeying Tarski's clauses for `(A, ∈)` (the
  internal satisfaction relation as a set);
* `satSet_iff`: **a satisfaction set agrees with satisfaction in `(A, ∈)`** at every coded
  formula and coded valuation in `A`; `satSet_unique`.

The clauses of `SatSet` read the variables of an atom by the decoded valuation (`v[i]?`), not by an
internal `nth`. The internal (`Δ₀`) statement of the clauses is `correctF` (`Constructible.Coding.TarskiClauses`), and
the satisfaction relation is a set of `L W` (`L.exists_satSet_rel`, `Constructible.Coding.SatisfactionSet`). Both use
another code of a valuation, a function from a numeral (`IsValCode`, `Constructible.Coding.Sequence`), not
`IsListCode`.

Counterpart: Devlin, *Constructibility*, I.9 (the formalized satisfaction relation `Sat`);
Paulson, Isabelle/ZF `Formula.thy` (`formula` as a datatype in ZF, `satisfies`) and `L_axioms.thy`
(`sats_iff`); Jech, *Set Theory*, ch. 12 (Gödel operations, `def(M)`).
-/

set_option linter.concreteInstances false

universe u

/-- The first component of the code of a formula. -/
def Constructible.Hierarchy.Form.tag : Constructible.Hierarchy.Form → Nat
  | .mem _ _ => 0
  | .eq _ _ => 1
  | .neg _ => 2
  | .and _ _ => 3
  | .ex _ => 4

namespace Constructible.Univ

open Hierarchy (Form)
open Truth

variable [Truth] {V S : Type u} {M : Univ V S}

/-- A pair has a member. -/
theorem pair_nonempty (noLast : ∀ v, J (∃ w, M.o.lt v w)) {p x y : S} (h : M.IsPair p x y) :
    J (∃ z, M.mem z p) :=
  map (fun ⟨z, hz⟩ => ⟨z, (h z).2 (ret (Or.inl hz))⟩) (M.exists_single noLast x)

variable (M) in
/-- `s` codes the list `v`: `∅` for `[]`, `(x, s')` for `x :: v`. -/
def IsListCode : S → List S → Prop
  | s, [] => ∀ z, M.mem z s → J False
  | s, x :: v => J (∃ s', M.IsPair s x s' ∧ IsListCode s' v)

instance (s : S) (v : List S) : Closed (M.IsListCode s v) := by
  cases v with
  | nil => exact inferInstanceAs (Closed (∀ z, M.mem z s → J False))
  | cons x v => exact inferInstanceAs (Closed (J _))

variable (M) in
/-- `(c, s) ∈ T`. -/
def InT (T c s : S) : Prop := J (∃ p, M.mem p T ∧ M.IsPair p c s)

instance (T c s : S) : Closed (M.InT T c s) := inferInstanceAs (Closed (J _))

theorem listCode_unique : ∀ (v : List S) (s s' : S), M.IsListCode s v → M.IsListCode s' v → s = s' := by
  have := M.eqS_closed
  intro v
  induction v with
  | nil =>
    exact fun s s' h h' => M.ext _ _ fun z => ⟨fun hz => absurd' (h z hz), fun hz => absurd' (h' z hz)⟩
  | cons x v ih =>
    intro s s' h h'
    jobtain ⟨t, hs, ht⟩ := h
    jobtain ⟨t', hs', ht'⟩ := h'
    rw [ih t t' ht ht'] at hs
    exact M.pair_unique hs hs'

theorem listCode_inj (noLast : ∀ v, J (∃ w, M.o.lt v w)) :
    ∀ (v v' : List S) (s : S), M.IsListCode s v → M.IsListCode s v' → J (v = v') := by
  intro v
  induction v with
  | nil =>
    intro v' s h h'
    cases v' with
    | nil => exact ret rfl
    | cons x v' =>
      jobtain ⟨t, hs, _⟩ := h'
      jobtain ⟨z, hz⟩ := pair_nonempty noLast hs
      exact absurd' (h z hz)
  | cons x v ih =>
    intro v' s h h'
    cases v' with
    | nil =>
      jobtain ⟨t, hs, _⟩ := h
      jobtain ⟨z, hz⟩ := pair_nonempty noLast hs
      exact absurd' (h' z hz)
    | cons x' v' =>
      jobtain ⟨t, hs, ht⟩ := h
      jobtain ⟨t', hs', ht'⟩ := h'
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hs hs'
      exact map (fun e => by rw [e]) (ih v' t ht ht')

namespace NatStages

variable (N : M.NatStages)

/-! ## Codes of formulas -/

/-- `c` codes the formula `φ`. -/
def IsCode : S → Form → Prop
  | c, .mem i j => J (∃ q, M.IsPair c (N.numeral 0) q ∧ M.IsPair q (N.numeral i) (N.numeral j))
  | c, .eq i j => J (∃ q, M.IsPair c (N.numeral 1) q ∧ M.IsPair q (N.numeral i) (N.numeral j))
  | c, .neg φ => J (∃ d, M.IsPair c (N.numeral 2) d ∧ IsCode d φ)
  | c, .and φ ψ => J (∃ q d e, M.IsPair c (N.numeral 3) q ∧ M.IsPair q d e ∧ IsCode d φ ∧ IsCode e ψ)
  | c, .ex φ => J (∃ d, M.IsPair c (N.numeral 4) d ∧ IsCode d φ)

instance (c : S) (φ : Form) : Closed (N.IsCode c φ) := by
  cases φ with
  | mem i j => exact inferInstanceAs (Closed (J _))
  | eq i j => exact inferInstanceAs (Closed (J _))
  | neg φ => exact inferInstanceAs (Closed (J _))
  | and φ ψ => exact inferInstanceAs (Closed (J _))
  | ex φ => exact inferInstanceAs (Closed (J _))

/-- The first component of a code is the tag of the formula. -/
theorem code_tag {c : S} {φ : Form} (h : N.IsCode c φ) : J (∃ q, M.IsPair c (N.numeral φ.tag) q) := by
  cases φ with
  | mem i j => exact map (fun ⟨q, h, _⟩ => ⟨q, h⟩) h
  | eq i j => exact map (fun ⟨q, h, _⟩ => ⟨q, h⟩) h
  | neg φ => exact map (fun ⟨q, h, _⟩ => ⟨q, h⟩) h
  | and φ ψ => exact map (fun ⟨q, _, _, h, _⟩ => ⟨q, h⟩) h
  | ex φ => exact map (fun ⟨q, h, _⟩ => ⟨q, h⟩) h

/-- **A formula has one code.** -/
theorem code_unique : ∀ (φ : Form) (c c' : S), N.IsCode c φ → N.IsCode c' φ → c = c' := by
  have := M.eqS_closed
  intro φ
  induction φ with
  | mem i j =>
    intro c c' h h'
    jobtain ⟨q, hc, hq⟩ := h
    jobtain ⟨q', hc', hq'⟩ := h'
    rw [M.pair_unique hq hq'] at hc
    exact M.pair_unique hc hc'
  | eq i j =>
    intro c c' h h'
    jobtain ⟨q, hc, hq⟩ := h
    jobtain ⟨q', hc', hq'⟩ := h'
    rw [M.pair_unique hq hq'] at hc
    exact M.pair_unique hc hc'
  | neg φ ih =>
    intro c c' h h'
    jobtain ⟨d, hc, hd⟩ := h
    jobtain ⟨d', hc', hd'⟩ := h'
    rw [ih d d' hd hd'] at hc
    exact M.pair_unique hc hc'
  | and φ ψ ih₁ ih₂ =>
    intro c c' h h'
    jobtain ⟨q, d, e, hc, hq, hd, he⟩ := h
    jobtain ⟨q', d', e', hc', hq', hd', he'⟩ := h'
    rw [ih₁ d d' hd hd', ih₂ e e' he he'] at hq
    rw [M.pair_unique hq hq'] at hc
    exact M.pair_unique hc hc'
  | ex φ ih =>
    intro c c' h h'
    jobtain ⟨d, hc, hd⟩ := h
    jobtain ⟨d', hc', hd'⟩ := h'
    rw [ih d d' hd hd'] at hc
    exact M.pair_unique hc hc'

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **Every formula has a code.** -/
theorem exists_code : ∀ φ : Form, J (∃ c, N.IsCode c φ) := by
  intro φ
  induction φ with
  | mem i j =>
    jobtain ⟨q, hq⟩ := M.exists_pair noLast (N.numeral i) (N.numeral j)
    exact map (fun ⟨c, hc⟩ => ⟨c, ret ⟨q, hc, hq⟩⟩) (M.exists_pair noLast (N.numeral 0) q)
  | eq i j =>
    jobtain ⟨q, hq⟩ := M.exists_pair noLast (N.numeral i) (N.numeral j)
    exact map (fun ⟨c, hc⟩ => ⟨c, ret ⟨q, hc, hq⟩⟩) (M.exists_pair noLast (N.numeral 1) q)
  | neg φ ih =>
    jobtain ⟨d, hd⟩ := ih
    exact map (fun ⟨c, hc⟩ => ⟨c, ret ⟨d, hc, hd⟩⟩) (M.exists_pair noLast (N.numeral 2) d)
  | and φ ψ ih₁ ih₂ =>
    jobtain ⟨d, hd⟩ := ih₁
    jobtain ⟨e, he⟩ := ih₂
    jobtain ⟨q, hq⟩ := M.exists_pair noLast d e
    exact map (fun ⟨c, hc⟩ => ⟨c, ret ⟨q, d, e, hc, hq, hd, he⟩⟩) (M.exists_pair noLast (N.numeral 3) q)
  | ex φ ih =>
    jobtain ⟨d, hd⟩ := ih
    exact map (fun ⟨c, hc⟩ => ⟨c, ret ⟨d, hc, hd⟩⟩) (M.exists_pair noLast (N.numeral 4) d)

/-- Two formulas with one code have one tag. -/
theorem code_tag_eq {c : S} {φ ψ : Form} (h : N.IsCode c φ) (h' : N.IsCode c ψ) : J (φ.tag = ψ.tag) := by
  jobtain ⟨q, hq⟩ := N.code_tag h
  jobtain ⟨q', hq'⟩ := N.code_tag h'
  exact N.numeral_injective (M.pair_inj noLast hq hq').1

/-- **Distinct formulas have distinct codes.** -/
theorem code_inj : ∀ (φ ψ : Form) (c : S), N.IsCode c φ → N.IsCode c ψ → J (φ = ψ) := by
  intro φ
  induction φ with
  | mem i j =>
    intro ψ c h h'
    jobtain ht := N.code_tag_eq noLast h h'
    cases ψ with
    | mem i' j' =>
      jobtain ⟨q, hc, hq⟩ := h
      jobtain ⟨q', hc', hq'⟩ := h'
      obtain ⟨_, rfl⟩ := M.pair_inj noLast hc hc'
      obtain ⟨hi, hj⟩ := M.pair_inj noLast hq hq'
      jobtain rfl := N.numeral_injective hi
      jobtain rfl := N.numeral_injective hj
      exact ret rfl
    | eq _ _ => simp [Form.tag] at ht
    | neg _ => simp [Form.tag] at ht
    | and _ _ => simp [Form.tag] at ht
    | ex _ => simp [Form.tag] at ht
  | eq i j =>
    intro ψ c h h'
    jobtain ht := N.code_tag_eq noLast h h'
    cases ψ with
    | eq i' j' =>
      jobtain ⟨q, hc, hq⟩ := h
      jobtain ⟨q', hc', hq'⟩ := h'
      obtain ⟨_, rfl⟩ := M.pair_inj noLast hc hc'
      obtain ⟨hi, hj⟩ := M.pair_inj noLast hq hq'
      jobtain rfl := N.numeral_injective hi
      jobtain rfl := N.numeral_injective hj
      exact ret rfl
    | mem _ _ => simp [Form.tag] at ht
    | neg _ => simp [Form.tag] at ht
    | and _ _ => simp [Form.tag] at ht
    | ex _ => simp [Form.tag] at ht
  | neg φ ih =>
    intro ψ c h h'
    jobtain ht := N.code_tag_eq noLast h h'
    cases ψ with
    | neg ψ =>
      jobtain ⟨d, hc, hd⟩ := h
      jobtain ⟨d', hc', hd'⟩ := h'
      obtain ⟨_, rfl⟩ := M.pair_inj noLast hc hc'
      exact map (congrArg _) (ih ψ d hd hd')
    | mem _ _ => simp [Form.tag] at ht
    | eq _ _ => simp [Form.tag] at ht
    | and _ _ => simp [Form.tag] at ht
    | ex _ => simp [Form.tag] at ht
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ c h h'
    jobtain ht := N.code_tag_eq noLast h h'
    cases ψ with
    | and ψ₁ ψ₂ =>
      jobtain ⟨q, d, e, hc, hq, hd, he⟩ := h
      jobtain ⟨q', d', e', hc', hq', hd', he'⟩ := h'
      obtain ⟨_, rfl⟩ := M.pair_inj noLast hc hc'
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hq'
      jobtain rfl := ih₁ ψ₁ d hd hd'
      jobtain rfl := ih₂ ψ₂ e he he'
      exact ret rfl
    | mem _ _ => simp [Form.tag] at ht
    | eq _ _ => simp [Form.tag] at ht
    | neg _ => simp [Form.tag] at ht
    | ex _ => simp [Form.tag] at ht
  | ex φ ih =>
    intro ψ c h h'
    jobtain ht := N.code_tag_eq noLast h h'
    cases ψ with
    | ex ψ =>
      jobtain ⟨d, hc, hd⟩ := h
      jobtain ⟨d', hc', hd'⟩ := h'
      obtain ⟨_, rfl⟩ := M.pair_inj noLast hc hc'
      exact map (congrArg _) (ih ψ d hd hd')
    | mem _ _ => simp [Form.tag] at ht
    | eq _ _ => simp [Form.tag] at ht
    | neg _ => simp [Form.tag] at ht
    | and _ _ => simp [Form.tag] at ht

/-! ## Codes of valuations -/

include N in
theorem exists_listCode : ∀ v : List S, J (∃ s, M.IsListCode s v) := by
  intro v
  induction v with
  | nil => exact ret ⟨N.numeral 0, N.numeral_zero⟩
  | cons x v ih =>
    jobtain ⟨s', hs'⟩ := ih
    exact map (fun ⟨s, hs⟩ => ⟨s, ret ⟨s', hs, hs'⟩⟩) (M.exists_pair noLast x s')

omit noLast

/-! ## Satisfaction sets -/

/-- Tarski's clauses for the pair `(⌜φ⌝, ⌜v⌝)` in a set `T`, for the structure `(A, ∈)`. -/
def Clause (A T : S) : Form → List S → Prop
  | .mem i j, v => J (∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ M.mem x y)
  | .eq i j, v => J (∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ x = y)
  | .neg φ, v => J (∃ c s, N.IsCode c φ ∧ M.IsListCode s v ∧ (M.InT T c s → J False))
  | .and φ ψ, v => J (∃ c d s, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsListCode s v ∧ M.InT T c s ∧ M.InT T d s)
  | .ex φ, v => J (∃ x, M.mem x A ∧ J (∃ c s, N.IsCode c φ ∧ M.IsListCode s (x :: v) ∧ M.InT T c s))

/-- **`T` is a satisfaction set for `(A, ∈)`**: at every coded formula and coded valuation in `A`,
membership in `T` obeys Tarski's clauses. -/
def SatSet (A T : S) : Prop :=
  ∀ φ c s v, N.IsCode c φ → M.IsListCode s v → (∀ x ∈ v, M.mem x A) → (M.InT T c s ↔ N.Clause A T φ v)

include noLast

/-- **A satisfaction set agrees with satisfaction in `(A, ∈)`.** -/
theorem satSet_iff {A T : S} (hT : N.SatSet A T) :
    ∀ φ c s v, N.IsCode c φ → M.IsListCode s v → (∀ x ∈ v, M.mem x A) →
      (M.InT T c s ↔ M.SatIn A φ v) := by
  intro φ
  induction φ with
  | mem i j => exact fun c s v hc hs hv => hT _ c s v hc hs hv
  | eq i j => exact fun c s v hc hs hv => hT _ c s v hc hs hv
  | neg φ ih =>
    intro c s v hc hs hv
    rw [hT _ c s v hc hs hv]
    simp only [Clause, SatIn, Rel.SatR]
    constructor
    · intro h h'
      jobtain ⟨c', s', hc', hs', h⟩ := h
      exact h ((ih c' s' v hc' hs' hv).2 h')
    · intro h
      jobtain ⟨c', hc'⟩ := N.exists_code noLast φ
      jobtain ⟨s', hs'⟩ := N.exists_listCode noLast v
      exact ret ⟨c', s', hc', hs', fun h' => h ((ih c' s' v hc' hs' hv).1 h')⟩
  | and φ ψ ih₁ ih₂ =>
    intro c s v hc hs hv
    rw [hT _ c s v hc hs hv]
    simp only [Clause, SatIn, Rel.SatR]
    constructor
    · intro h
      jobtain ⟨c', d', s', hc', hd', hs', h1, h2⟩ := h
      exact ⟨(ih₁ c' s' v hc' hs' hv).1 h1, (ih₂ d' s' v hd' hs' hv).1 h2⟩
    · rintro ⟨h1, h2⟩
      jobtain ⟨c', hc'⟩ := N.exists_code noLast φ
      jobtain ⟨d', hd'⟩ := N.exists_code noLast ψ
      jobtain ⟨s', hs'⟩ := N.exists_listCode noLast v
      exact ret ⟨c', d', s', hc', hd', hs', (ih₁ c' s' v hc' hs' hv).2 h1,
        (ih₂ d' s' v hd' hs' hv).2 h2⟩
  | ex φ ih =>
    intro c s v hc hs hv
    rw [hT _ c s v hc hs hv]
    simp only [Clause, SatIn, Rel.SatR]
    have hv' : ∀ x, M.mem x A → ∀ y ∈ x :: v, M.mem y A := by
      intro x hx y hy
      cases hy with
      | head => exact hx
      | tail _ hy => exact hv y hy
    constructor
    · intro h
      jobtain ⟨x, hx, h⟩ := h
      jobtain ⟨c', s', hc', hs', h⟩ := h
      exact ret ⟨x, hx, (ih c' s' (x :: v) hc' hs' (hv' x hx)).1 h⟩
    · intro h
      jobtain ⟨x, hx, h⟩ := h
      jobtain ⟨c', hc'⟩ := N.exists_code noLast φ
      jobtain ⟨s', hs'⟩ := N.exists_listCode noLast (x :: v)
      exact ret ⟨x, hx, ret ⟨c', s', hc', hs', (ih c' s' (x :: v) hc' hs' (hv' x hx)).2 h⟩⟩

/-- Two satisfaction sets for `(A, ∈)` agree on coded formulas and valuations. -/
theorem satSet_unique {A T T' : S} (hT : N.SatSet A T) (hT' : N.SatSet A T') (φ : Form)
    (c s : S) (v : List S) (hc : N.IsCode c φ) (hs : M.IsListCode s v)
    (hv : ∀ x ∈ v, M.mem x A) : M.InT T c s ↔ M.InT T' c s :=
  (N.satSet_iff noLast hT φ c s v hc hs hv).trans (N.satSet_iff noLast hT' φ c s v hc hs hv).symm

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} {o : WO W} (S : NatStages o)

namespace L

theorem pair_unique {p p' x y : L o} (h : IsPair o p x y) (h' : IsPair o p' x y) : p = p' :=
  ext o _ _ fun z => (h z).trans (h' z).symm

/-- `c` codes the formula `φ`. -/
def IsCode : L o → Form → Prop
  | c, .mem i j => ∃ q, IsPair o c (numeral S 0) q ∧ IsPair o q (numeral S i) (numeral S j)
  | c, .eq i j => ∃ q, IsPair o c (numeral S 1) q ∧ IsPair o q (numeral S i) (numeral S j)
  | c, .neg φ => ∃ d, IsPair o c (numeral S 2) d ∧ IsCode d φ
  | c, .and φ ψ => ∃ q d e, IsPair o c (numeral S 3) q ∧ IsPair o q d e ∧ IsCode d φ ∧ IsCode e ψ
  | c, .ex φ => ∃ d, IsPair o c (numeral S 4) d ∧ IsCode d φ

/-- **A formula has one code.** -/
theorem code_unique : ∀ (φ : Form) (c c' : L o), IsCode S c φ → IsCode S c' φ → c = c' := by
  intro φ
  induction φ with
  | mem i j =>
    rintro c c' ⟨q, hc, hq⟩ ⟨q', hc', hq'⟩
    rw [pair_unique hq hq'] at hc
    exact pair_unique hc hc'
  | eq i j =>
    rintro c c' ⟨q, hc, hq⟩ ⟨q', hc', hq'⟩
    rw [pair_unique hq hq'] at hc
    exact pair_unique hc hc'
  | neg φ ih =>
    rintro c c' ⟨d, hc, hd⟩ ⟨d', hc', hd'⟩
    rw [ih d d' hd hd'] at hc
    exact pair_unique hc hc'
  | and φ ψ ih₁ ih₂ =>
    rintro c c' ⟨q, d, e, hc, hq, hd, he⟩ ⟨q', d', e', hc', hq', hd', he'⟩
    rw [ih₁ d d' hd hd', ih₂ e e' he he'] at hq
    rw [pair_unique hq hq'] at hc
    exact pair_unique hc hc'
  | ex φ ih =>
    rintro c c' ⟨d, hc, hd⟩ ⟨d', hc', hd'⟩
    rw [ih d d' hd hd'] at hc
    exact pair_unique hc hc'

variable (o) in
/-- `s` codes the list `v`: `∅` for `[]`, `(x, s')` for `x :: v`. -/
def IsListCode : L o → List (L o) → Prop
  | s, [] => ∀ z, ¬ mem o z s
  | s, x :: v => ∃ s', IsPair o s x s' ∧ IsListCode s' v

/-- `(c, s) ∈ T`. -/
def InT (T c s : L o) : Prop := ∃ p, mem o p T ∧ IsPair o p c s

/-- Tarski's clauses for the pair `(⌜φ⌝, ⌜v⌝)` in a set `T`, for the structure `(M, ∈)`. -/
def Clause (M T : L o) : Form → List (L o) → Prop
  | .mem i j, v => ∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ mem o x y
  | .eq i j, v => ∃ x y, v[i]? = some x ∧ v[j]? = some y ∧ x = y
  | .neg φ, v => ∃ c s, IsCode S c φ ∧ IsListCode o s v ∧ ¬ InT T c s
  | .and φ ψ, v => ∃ c d s, IsCode S c φ ∧ IsCode S d ψ ∧ IsListCode o s v ∧ InT T c s ∧ InT T d s
  | .ex φ, v => ∃ x, mem o x M ∧ ∃ c s, IsCode S c φ ∧ IsListCode o s (x :: v) ∧ InT T c s

/-- **`T` is a satisfaction set for `(M, ∈)`**: at every coded formula and coded valuation in `M`,
membership in `T` obeys Tarski's clauses. -/
def SatSet (M T : L o) : Prop :=
  ∀ φ c s v, IsCode S c φ → IsListCode o s v → (∀ x ∈ v, mem o x M) → (InT T c s ↔ Clause S M T φ v)

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em noLast

/-- **Every formula has a code.** -/
theorem exists_code : ∀ φ : Form, ∃ c, IsCode S c φ := by
  recover em => (S.toUniv em).exists_code noLast

/-- **Distinct formulas have distinct codes.** -/
theorem code_inj : ∀ (φ ψ : Form) (c : L o), IsCode S c φ → IsCode S c ψ → φ = ψ := by
  recover em => (S.toUniv em).code_inj noLast

include S in
theorem exists_listCode : ∀ v : List (L o), ∃ s, IsListCode o s v := by
  recover em => (S.toUniv em).exists_listCode noLast

/-- **A satisfaction set agrees with satisfaction in `(M, ∈)`.** -/
theorem satSet_iff {M T : L o} (hT : SatSet S M T) :
    ∀ φ c s v, IsCode S c φ → IsListCode o s v → (∀ x ∈ v, mem o x M) →
      (InT T c s ↔ SatIn o M φ v) := by
  recover em => (S.toUniv em).satSet_iff noLast (A := M) (T := T) (by recover hT)

end L

end Constructible.Hierarchy
