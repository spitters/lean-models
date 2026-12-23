/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Universe

/-!
# The natural numbers of `L W`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` (`Constructible.Universe`); the
classical ones, over `L W` with `em`, are recovered at `Univ.classic em o`.

The stages are assumed to contain a strictly increasing sequence `ι : Nat → V` and a stage `om`
above it (`Univ.NatStages`, with the numerals `numeral k` as elements of `S`; `UnivC.natStages` gives them from the
stages by unique choice). In the classical universe (`NatStages`) the numeral `num k` is the name of stage `ι k` defining `∅` (`k = 0`, formula `v₀ ≠ v₀`) or `n ∪ {n}` for
`n = num (k-1)` (formula `v₀ ∈ v₁ ∨ v₀ = v₁`). The set `omega` is defined at the stage `om` by `fNat`, where
`fNat` at `x` says that every element of `x ∪ {x}` is empty or of the form `y ∪ {y}` with `y` in it. Main
results:

* `Univ.NatStages.mem_omega`, `L.mem_omega`: the members of `omega` are the numerals (`∈`-induction, `mem_wf`);
* `L.natEquiv : Nat ≃ {x // L.mem x L.omega}` (the inverse by unique choice `uc`; classical only, since `Nat`
  need not be complete over `Truth`, see `dec_of_complete_nat` in `Constructible.Modal.Values`), with
  `L.natEquiv_zero` (no members) and `L.natEquiv_succ` (the members of `k + 1` are the members of `k` and `k`).

The derived connectives `Form.or`, `Form.imp`, `Form.all`, `Form.iff` satisfy their classical
clauses relative to the modality, by its excluded middle (`Rel.SatR_or` and so on).

Counterpart: the absoluteness of `ω` for transitive models (Devlin, *Constructibility*, I.9 and II.2;
Kunen, *Set Theory*, IV.5); in Isabelle/ZF the absoluteness of `nat` for `L` (Paulson, `Relative.thy`,
`L_axioms.thy`).
-/

set_option linter.concreteInstances false

universe u

/-! ## Derived connectives -/

namespace Constructible.Hierarchy.Form

/-- Disjunction. -/
def or (φ ψ : Form) : Form := .neg (.and (.neg φ) (.neg ψ))
/-- Implication. -/
def imp (φ ψ : Form) : Form := .neg (.and φ (.neg ψ))
/-- Universal quantification. -/
def all (φ : Form) : Form := .neg (.ex (.neg φ))
/-- Biconditional. -/
def iff (φ ψ : Form) : Form := .and (imp φ ψ) (imp ψ φ)

end Constructible.Hierarchy.Form

namespace Constructible.Rel

open Hierarchy (Form)
open Truth

section Connectives

variable [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop}

theorem SatR_or (φ ψ : Form) (v : List α) :
    SatR D m e (.or φ ψ) v ↔ J (SatR D m e φ v ∨ SatR D m e ψ v) := by
  simp only [Form.or, SatR]
  constructor
  · intro h
    jcases Truth.em (SatR D m e φ v) with h1 | h1
    · exact ret (Or.inl h1)
    · jcases Truth.em (SatR D m e ψ v) with h2 | h2
      · exact ret (Or.inr h2)
      · exact absurd' (h ⟨h1, h2⟩)
  · rintro h ⟨h1, h2⟩
    jcases h with h | h
    · exact h1 h
    · exact h2 h

theorem SatR_imp (φ ψ : Form) (v : List α) :
    SatR D m e (.imp φ ψ) v ↔ (SatR D m e φ v → SatR D m e ψ v) := by
  simp only [Form.imp, SatR]
  constructor
  · intro h h1
    jcases Truth.em (SatR D m e ψ v) with h2 | h2
    · exact h2
    · exact absurd' (h ⟨h1, h2⟩)
  · rintro h ⟨h1, h2⟩
    exact h2 (h h1)

theorem SatR_all (φ : Form) (v : List α) :
    SatR D m e (.all φ) v ↔ ∀ x, D x → SatR D m e φ (x :: v) := by
  simp only [Form.all, SatR]
  constructor
  · intro h x hx
    jcases Truth.em (SatR D m e φ (x :: v)) with h1 | h1
    · exact h1
    · exact absurd' (h (ret ⟨x, hx, h1⟩))
  · intro h k
    jobtain ⟨x, hx, h1⟩ := k
    exact h1 (h x hx)

theorem SatR_iff (φ ψ : Form) (v : List α) :
    SatR D m e (.iff φ ψ) v ↔ (SatR D m e φ v ↔ SatR D m e ψ v) := by
  simp only [Form.iff, SatR, SatR_imp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem SatR_neg (φ : Form) (v : List α) : SatR D m e (.neg φ) v ↔ (SatR D m e φ v → J False) := Iff.rfl

theorem SatR_and (φ ψ : Form) (v : List α) :
    SatR D m e (.and φ ψ) v ↔ SatR D m e φ v ∧ SatR D m e ψ v := Iff.rfl

theorem SatR_ex (φ : Form) (v : List α) :
    SatR D m e (.ex φ) v ↔ J (∃ x, D x ∧ SatR D m e φ (x :: v)) := Iff.rfl

end Connectives

section Atoms

variable [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop}

theorem SatR_mem_at [∀ x y, Closed (m x y)] {i j : Nat} {v : List α} {a b : α} (h1 : v[i]? = some a)
    (h2 : v[j]? = some b) : SatR D m e (.mem i j) v ↔ m a b := by
  simp only [SatR]
  constructor
  · intro h
    jobtain ⟨x, y, hx, hy, h⟩ := h
    rw [h1] at hx; rw [h2] at hy
    cases hx; cases hy
    exact h
  · intro h
    exact ret ⟨a, b, h1, h2, h⟩

theorem SatR_eq_at [∀ x y, Closed (e x y)] {i j : Nat} {v : List α} {a b : α} (h1 : v[i]? = some a)
    (h2 : v[j]? = some b) : SatR D m e (.eq i j) v ↔ e a b := by
  simp only [SatR]
  constructor
  · intro h
    jobtain ⟨x, y, hx, hy, h⟩ := h
    rw [h1] at hx; rw [h2] at hy
    cases hx; cases hy
    exact h
  · intro h
    exact ret ⟨a, b, h1, h2, h⟩

variable [∀ x y, Closed (m x y)]

theorem SatR_mem01 (a b : α) (v : List α) : SatR D m e (.mem 0 1) (a :: b :: v) ↔ m a b :=
  SatR_mem_at rfl rfl

theorem SatR_mem02 (a b c : α) (v : List α) :
    SatR D m e (.mem 0 2) (a :: b :: c :: v) ↔ m a c :=
  SatR_mem_at rfl rfl

omit [∀ x y, Closed (m x y)]
variable [∀ x y, Closed (e x y)]

theorem SatR_eq01 (a b : α) (v : List α) : SatR D m e (.eq 0 1) (a :: b :: v) ↔ e a b :=
  SatR_eq_at rfl rfl

theorem SatR_eq00 (a : α) (v : List α) : SatR D m e (.eq 0 0) (a :: v) ↔ e a a :=
  SatR_eq_at rfl rfl

end Atoms

end Constructible.Rel

namespace Constructible.Hierarchy

section Connectives

variable {α : Type u} {D : α → Prop} {m e : α → α → Prop} (em : ∀ p : Prop, p ∨ ¬ p)

include em

theorem SatR_or (φ ψ : Form) (v : List α) :
    SatR D m e (.or φ ψ) v ↔ SatR D m e φ v ∨ SatR D m e ψ v := by
  recover em => Rel.SatR_or (D := D) (m := m) (e := e) φ ψ v

theorem SatR_imp (φ ψ : Form) (v : List α) :
    SatR D m e (.imp φ ψ) v ↔ (SatR D m e φ v → SatR D m e ψ v) := by
  recover em => Rel.SatR_imp (D := D) (m := m) (e := e) φ ψ v

theorem SatR_all (φ : Form) (v : List α) :
    SatR D m e (.all φ) v ↔ ∀ x, D x → SatR D m e φ (x :: v) := by
  recover em => Rel.SatR_all (D := D) (m := m) (e := e) φ v

theorem SatR_iff (φ ψ : Form) (v : List α) :
    SatR D m e (.iff φ ψ) v ↔ (SatR D m e φ v ↔ SatR D m e ψ v) := by
  recover em => Rel.SatR_iff (D := D) (m := m) (e := e) φ ψ v

end Connectives

section Atoms

variable {α : Type u} {D : α → Prop} {m e : α → α → Prop}

theorem SatR_mem_at {i j : Nat} {v : List α} {a b : α} (h1 : v[i]? = some a)
    (h2 : v[j]? = some b) : SatR D m e (.mem i j) v ↔ m a b := by
  simp only [SatR]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    rw [h1] at hx; rw [h2] at hy
    cases hx; cases hy
    exact h
  · intro h
    exact ⟨a, b, h1, h2, h⟩

theorem SatR_eq_at {i j : Nat} {v : List α} {a b : α} (h1 : v[i]? = some a)
    (h2 : v[j]? = some b) : SatR D m e (.eq i j) v ↔ e a b := by
  simp only [SatR]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    rw [h1] at hx; rw [h2] at hy
    cases hx; cases hy
    exact h
  · intro h
    exact ⟨a, b, h1, h2, h⟩

theorem SatR_neg (φ : Form) (v : List α) : SatR D m e (.neg φ) v ↔ ¬ SatR D m e φ v := Iff.rfl

theorem SatR_and (φ ψ : Form) (v : List α) :
    SatR D m e (.and φ ψ) v ↔ SatR D m e φ v ∧ SatR D m e ψ v := Iff.rfl

theorem SatR_ex (φ : Form) (v : List α) :
    SatR D m e (.ex φ) v ↔ ∃ x, D x ∧ SatR D m e φ (x :: v) := Iff.rfl

theorem SatR_mem01 (a b : α) (v : List α) : SatR D m e (.mem 0 1) (a :: b :: v) ↔ m a b :=
  SatR_mem_at rfl rfl

theorem SatR_eq01 (a b : α) (v : List α) : SatR D m e (.eq 0 1) (a :: b :: v) ↔ e a b :=
  SatR_eq_at rfl rfl

theorem SatR_mem02 (a b c : α) (v : List α) :
    SatR D m e (.mem 0 2) (a :: b :: c :: v) ↔ m a c :=
  SatR_mem_at rfl rfl

theorem SatR_eq00 (a : α) (v : List α) : SatR D m e (.eq 0 0) (a :: v) ↔ e a a :=
  SatR_eq_at rfl rfl

end Atoms

/-! ## Numerals: the formulas -/

/-- The formula `v₀ ≠ v₀` (the empty set). -/
def fBot : Form := .neg (.eq 0 0)

/-- The formula `v₀ ∈ v₁ ∨ v₀ = v₁` (the successor `v₁ ∪ {v₁}`). -/
def fSucc : Form := .or (.mem 0 1) (.eq 0 1)

/-- The formula of `ω`: every element of `v₀ ∪ {v₀}` is empty or of the form `y ∪ {y}` with `y` in
it. -/
def fNat : Form :=
  .all (.imp (.or (.mem 0 1) (.eq 0 1))
    (.or (.neg (.ex (.mem 0 1)))
      (.ex (.and (.mem 0 1) (.all (.iff (.mem 0 2) (.or (.mem 0 1) (.eq 0 1))))))))

end Constructible.Hierarchy

/-! ## Numerals and `ω` in a universe -/

namespace Constructible.Univ

open Hierarchy (Form fBot fSucc fNat)
open Truth Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- Stages for the natural numbers: a strictly increasing sequence and a stage above it, with the numerals: `numeral k`
is `∅` or the successor `n ∪ {n}` of `n = numeral (k - 1)`, and lies in every stage above `ι k`. -/
structure NatStages where
  /-- The stage of the numeral `k`. -/
  ι : Nat → V
  /-- Strictly increasing. -/
  mono : ∀ k, M.o.lt (ι k) (ι (k + 1))
  /-- The stage of `ω`. -/
  om : V
  /-- Above the numerals. -/
  lt_om : ∀ k, M.o.lt (ι k) om
  /-- The numeral `k`. -/
  numeral : Nat → S
  /-- Its stage. -/
  numeral_stage : ∀ (k : Nat) {w : V}, M.o.lt (ι k) w → M.stageLt w (numeral k)
  /-- Zero has no members. -/
  numeral_zero : ∀ x, M.mem x (numeral 0) → J False
  /-- The members of a successor. -/
  numeral_succ : ∀ k x, M.mem x (numeral (k + 1)) ↔ J (M.mem x (numeral k) ∨ x = numeral k)

/-- The property of `fNat`, with quantifiers over the universe. -/
def IsNumeralLike (x : S) : Prop :=
  ∀ z, J (M.mem z x ∨ z = x) →
    J ((∀ w, M.mem w z → J False) ∨ ∃ y, M.mem y z ∧ ∀ u, (M.mem u z ↔ J (M.mem u y ∨ u = y)))

instance (x : S) : Closed (M.IsNumeralLike x) := inferInstanceAs (Closed (∀ z, J _ → J _))

/-- The formula `fNat` in `L_w` is `IsNumeralLike`, for `w` any stage (`L_w` is transitive). -/
theorem sat_fNat_iff (w : V) {x : S} (hx : M.stageLt w x) : M.Sat w fNat [x] ↔ M.IsNumeralLike x := by
  have := M.eqS_closed
  simp only [Sat, fNat, SatR_all, SatR_imp, SatR_or, SatR_iff, SatR_neg, SatR_and,
    SatR_ex, SatR_mem01, SatR_eq01, SatR_mem02]
  have tr : ∀ {a b : S}, M.stageLt w b → M.mem a b → M.stageLt w a :=
    fun hb h => M.trans_stage hb h
  constructor
  · intro h z hz
    have hzw : M.stageLt w z := by
      jcases hz with hz | rfl
      · exact tr hx hz
      · exact hx
    jcases h z hzw hz with h0 | h0
    · exact ret (Or.inl fun w' hw' => h0 (ret ⟨w', tr hzw hw', hw'⟩))
    · jobtain ⟨y, hyw, hy, hyu⟩ := h0
      refine ret (Or.inr ⟨y, hy, fun u => ?_⟩)
      constructor
      · exact fun hu => (hyu u (tr hzw hu)).1 hu
      · intro hu
        have huw : M.stageLt w u := by
          jcases hu with hu | rfl
          · exact tr hyw hu
          · exact hyw
        exact (hyu u huw).2 hu
  · intro h z hzw hz
    jcases h z hz with h0 | ⟨y, hy, hyu⟩
    · refine ret (Or.inl fun h1 => ?_)
      jobtain ⟨w', _, hw'⟩ := h1
      exact h0 w' hw'
    · exact ret (Or.inr (ret ⟨y, tr hzw hy, hy, fun u _ => hyu u⟩))

namespace NatStages

variable {M} (N : M.NatStages)

/-- The members of the numeral `j` are the numerals below `j`. -/
theorem mem_numeral (j : Nat) (x : S) : M.mem x (N.numeral j) ↔ J (∃ i, i < j ∧ x = N.numeral i) := by
  induction j with
  | zero =>
    exact ⟨fun h => absurd' (N.numeral_zero x h), fun h => by
      jobtain ⟨_, h, _⟩ := h
      exact absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    rw [N.numeral_succ, ih]
    constructor
    · intro h
      jcases h with h | rfl
      · exact map (fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_succ_of_lt hi, h⟩) h
      · exact ret ⟨j, Nat.lt_succ_self j, rfl⟩
    · intro h
      jobtain ⟨i, hi, rfl⟩ := h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ret (Or.inl (ret ⟨i, hi, rfl⟩))
      · exact ret (Or.inr rfl)

/-- Distinct numbers have distinct numerals. -/
theorem numeral_injective {j k : Nat} (h : N.numeral j = N.numeral k) : J (j = k) := by
  rcases Nat.lt_trichotomy j k with hjk | hjk | hjk
  · have : M.mem (N.numeral j) (N.numeral k) := (N.mem_numeral k _).2 (ret ⟨j, hjk, rfl⟩)
    rw [← h] at this
    exact absurd' (M.mem_irrefl _ this)
  · exact ret hjk
  · have : M.mem (N.numeral k) (N.numeral j) := (N.mem_numeral j _).2 (ret ⟨k, hjk, rfl⟩)
    rw [h] at this
    exact absurd' (M.mem_irrefl _ this)

/-! ### `ω` -/

theorem isNumeralLike_numeral (k : Nat) : M.IsNumeralLike (N.numeral k) := by
  intro z hz
  have hi : J (∃ i, z = N.numeral i) := by
    jcases hz with hz | rfl
    · exact map (fun ⟨i, _, h⟩ => ⟨i, h⟩) ((N.mem_numeral k z).1 hz)
    · exact ret ⟨k, rfl⟩
  jobtain ⟨i, rfl⟩ := hi
  cases i with
  | zero => exact ret (Or.inl fun w => N.numeral_zero w)
  | succ i => exact ret (Or.inr ⟨N.numeral i, (N.numeral_succ i _).2 (ret (Or.inr rfl)), fun u => N.numeral_succ i u⟩)

theorem numeral_of_isNumeralLike (x : S) : M.IsNumeralLike x → J (∃ k, x = N.numeral k) := by
  refine M.mem_wf.induction (C := fun x => M.IsNumeralLike x → J (∃ k, x = N.numeral k)) x fun x ih h => ?_
  jcases h x (ret (Or.inr rfl)) with h0 | ⟨y, hy, hxy⟩
  · refine ret ⟨0, M.ext _ _ fun z => ⟨fun hz => absurd' (h0 z hz), fun hz => ?_⟩⟩
    exact absurd' (N.numeral_zero z hz)
  · have hNy : M.IsNumeralLike y := by
      intro z hz
      apply h z
      jcases hz with hz | rfl
      · exact ret (Or.inl ((hxy z).2 (ret (Or.inl hz))))
      · exact ret (Or.inl hy)
    jobtain ⟨k, rfl⟩ := ih y hy hNy
    refine ret ⟨k + 1, M.ext _ _ fun z => ?_⟩
    rw [hxy z, N.numeral_succ]

/-- **`ω`**: the set defined by `fNat` at the stage `om`. -/
def omega : S := M.defineAt N.om fNat

/-- **The members of `ω` are the numerals.** -/
theorem mem_omega (x : S) : M.mem x N.omega ↔ J (∃ k, x = N.numeral k) := by
  unfold omega
  rw [M.mem_defineAt]
  constructor
  · rintro ⟨hx, h⟩
    exact N.numeral_of_isNumeralLike x ((M.sat_fNat_iff N.om hx).1 h)
  · intro h
    jobtain ⟨k, rfl⟩ := h
    have hk := N.numeral_stage k (N.lt_om k)
    exact ⟨hk, (M.sat_fNat_iff N.om hk).2 (N.isNumeralLike_numeral k)⟩

end NatStages

/-- The set defined over `L_w` by a formula with parameters in `L_w` has a name of stage `w`. -/
theorem exists_isNode (w : V) (φ : Form) (a : List S) (ha : ∀ p ∈ a, M.stageLt w p) :
    J (∃ n, M.stage n = w ∧ ∀ z, M.mem z (M.denote n) ↔ M.stageLt w z ∧ M.Sat w φ (z :: a)) := by
  have ex : J (∃ qs : List M.Name,qs.map M.denote = a ∧ ∀ q ∈ qs, M.o.lt (M.stage q) w) := by
    induction a with
    | nil => exact ret ⟨[], rfl, fun _ h => nomatch h⟩
    | cons p a ih =>
      jobtain ⟨qs, h1, h2⟩ := ih fun p' hp' => ha p' (List.mem_cons_of_mem _ hp')
      jobtain ⟨m, hm, hmw⟩ := ha p List.mem_cons_self
      refine ret ⟨m :: qs, by simp [h1, hm], ?_⟩
      intro r hr
      cases hr with
      | head => exact hmw
      | tail _ hr => exact h2 r hr
  jobtain ⟨qs, rfl, hq⟩ := ex
  jobtain ⟨n, rfl, hn⟩ := M.isNode_mk w φ qs hq
  exact ret ⟨n, rfl, M.isNode_mem hn⟩

end Constructible.Univ

namespace Constructible.UnivC

open Hierarchy (Form fBot fSucc fNat)
open Truth Rel

variable [Truth] {V S : Type u} (M : UnivC V S)

/-- `y` is the successor `x ∪ {x}`. -/
def SuccAt (x y : S) : Prop := ∀ z, M.mem z y ↔ J (M.mem z x ∨ z = x)

instance (x y : S) : Closed (M.SuccAt x y) := inferInstanceAs (Closed (∀ _, _ ↔ _))

/-- The successor `x ∪ {x}`, by unique choice; `x` itself when it does not exist. -/
def succ (x : S) : S :=
  letI := M.completeS
  Complete.the (fun y => J (M.SuccAt x y ∨ (((∃ y, M.SuccAt x y) → J False) ∧ y = x))) (fun _ => inferInstance)
    (by
      jcases Truth.em (∃ y, M.SuccAt x y) with ⟨y, h⟩ | h
      · exact ret ⟨y, ret (Or.inl h)⟩
      · exact ret ⟨x, ret (Or.inr ⟨h, rfl⟩)⟩)
    (by
      intro y y' hy hy'
      jcases hy with hy | ⟨hn, rfl⟩
      · jcases hy' with hy' | ⟨hn', _⟩
        · exact M.ext _ _ fun z => (hy z).trans (hy' z).symm
        · exact absurd' (hn' ⟨y, hy⟩)
      · jcases hy' with hy' | ⟨_, rfl⟩
        · exact absurd' (hn ⟨y', hy'⟩)
        · rfl)

/-- For `x ∈ L_w`, `succ x` is `x ∪ {x}`, and it lies in every stage above `w`. -/
theorem succ_spec {w : V} {x : S} (hx : M.stageLt w x) :
    M.SuccAt x (M.succ x) ∧ ∀ w', M.o.lt w w' → M.stageLt w' (M.succ x) := by
  letI := M.completeS
  jobtain ⟨n, hw, hn⟩ := M.exists_isNode w fSucc [x] (by
    intro p hp
    cases hp with
    | head => exact hx
    | tail _ hp => cases hp)
  have h : M.SuccAt x (M.denote n) := by
    intro z
    rw [hn z]
    simp only [Univ.Sat, fSucc, SatR_or, SatR_mem01, SatR_eq01]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    jcases h with h | rfl
    · exact M.trans_stage hx h
    · exact hx
  have hs := Complete.the_spec (fun y => J (M.SuccAt x y ∨ (((∃ y, M.SuccAt x y) → J False) ∧ y = x)))
    (fun _ => inferInstance) (ret ⟨_, ret (Or.inl h)⟩) (by
      intro y y' hy hy'
      jcases hy with hy | ⟨hn, _⟩
      · jcases hy' with hy' | ⟨hn', _⟩
        · exact M.ext _ _ fun z => (hy z).trans (hy' z).symm
        · exact absurd' (hn' ⟨y, hy⟩)
      · exact absurd' (hn ⟨_, h⟩))
  have hs' : J (M.SuccAt x (M.succ x) ∨ (((∃ y, M.SuccAt x y) → J False) ∧ M.succ x = x)) := hs
  have h1 : M.SuccAt x (M.succ x) := by
    jcases hs' with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd' (h1 ⟨_, h⟩)
  have e : M.succ x = M.denote n := M.ext _ _ fun z => (h1 z).trans (h z).symm
  exact ⟨h1, fun w' hw' => ret ⟨n, e.symm, hw ▸ hw'⟩⟩

/-- The numerals: `∅`, defined over the stage `w`, and its iterated successors. -/
def numeral (w : V) : Nat → S
  | 0 => M.defineAt w fBot
  | k + 1 => M.succ (numeral w k)

/-- **Stages for the natural numbers, from the stages alone**: the numerals are given by unique choice. -/
def natStages (ι : Nat → V) (mono : ∀ k, M.o.lt (ι k) (ι (k + 1))) (om : V) (lt_om : ∀ k, M.o.lt (ι k) om) :
    M.toUniv.NatStages :=
  have hs : ∀ (k : Nat) {w : V}, M.o.lt (ι k) w → M.stageLt w (M.numeral (ι 0) k) := by
    intro k
    induction k with
    | zero => exact fun h => M.defineAt_stage h fBot
    | succ k ih => exact fun h => (M.succ_spec (ih (mono k))).2 _ h
  { ι := ι
    mono := mono
    om := om
    lt_om := lt_om
    numeral := M.numeral (ι 0)
    numeral_stage := hs
    numeral_zero := by
      intro x h
      have := M.eqS_closed
      have h1 := ((M.mem_defineAt (ι 0) fBot x).1 h).2
      simp only [Univ.Sat, fBot, SatR_neg, SatR_eq00] at h1
      exact h1 trivial
    numeral_succ := fun k => (M.succ_spec (hs k (mono k))).1 }

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- **Membership in a name, in terms of satisfaction in `L_v`.** -/
theorem mem_node_iff (v : W) (φ : Form) (qs : List (WName o))
    (hqs : ∀ q ∈ qs, o.lt q.1.stage v) (a : List (Stage o v))
    (ha : a.map Subtype.val = qs.map (mk o))
    (hwf : Name.WF o (Name.node v φ (qs.map Subtype.val))) (x : L o) :
    mem o x (mk o ⟨_, hwf⟩) ↔
      ∃ y : Stage o v, x = y.1 ∧ Sat (Stage o v) (Stage.mem o v) φ (y :: a) := by
  obtain ⟨k, rfl⟩ := mk_surj o x
  change Name.mem o k.1 (Name.node v φ (qs.map Subtype.val)) ↔ _
  rw [Name.mem_node o hwf]
  have henv : ∀ (z : WName o), o.lt z.1.stage v → ∀ q ∈ z :: qs, o.lt q.1.stage v := by
    intro z hz q hq
    cases hq with
    | head => exact hz
    | tail _ hq => exact hqs q hq
  constructor
  · rintro ⟨z, hz, hkz, hs⟩
    refine ⟨⟨mk o ⟨z, hz.1⟩, ⟨z, hz.1⟩, rfl, hz.2⟩, (mk_eq_mk o k ⟨z, hz.1⟩).2 hkz, ?_⟩
    have tr := satR_transfer o v φ (⟨z, hz.1⟩ :: qs) (henv _ hz.2)
      (⟨mk o ⟨z, hz.1⟩, ⟨z, hz.1⟩, rfl, hz.2⟩ :: a) (by simp [ha])
    simp only [List.map_cons] at tr
    exact tr.1 hs
  · rintro ⟨y, hy, hs⟩
    obtain ⟨m, hm, hlt⟩ := y.2
    refine ⟨m.1, ⟨m.2, hlt⟩, (mk_eq_mk o k m).1 (hy.trans hm.symm), ?_⟩
    have tr := satR_transfer o v φ (m :: qs) (henv _ hlt) (y :: a) (by simp [ha, hm])
    simp only [List.map_cons] at tr
    exact tr.2 hs

end L

/-! ### Numerals -/

/-- Stages for the natural numbers: a strictly increasing sequence and a stage above it. -/
structure NatStages where
  /-- The stage of the numeral `k`. -/
  ι : Nat → W
  /-- Strictly increasing. -/
  mono : ∀ k, o.lt (ι k) (ι (k + 1))
  /-- The stage of `ω`. -/
  om : W
  /-- Above the numerals. -/
  lt_om : ∀ k, o.lt (ι k) om

variable {o} (S : NatStages o)

/-- The name of the numeral `k`. -/
def num : Nat → Name W
  | 0 => .node (S.ι 0) fBot []
  | k + 1 => .node (S.ι (k + 1)) fSucc [num k]

theorem num_stage (k : Nat) : (num S k).stage = S.ι k := by
  cases k <;> rfl

theorem num_wf (k : Nat) : Name.WF o (num S k) := by
  induction k with
  | zero => simp [num, Name.WF, Name.WFL]
  | succ k ih =>
    rw [num, Name.WF_node]
    intro p hp
    cases hp with
    | head => exact ⟨(num_stage S k).symm ▸ S.mono k, ih⟩
    | tail _ hp => cases hp

namespace L

/-- The numeral `k` in `L W`. -/
def numeral (k : Nat) : L o := mk o ⟨num S k, num_wf S k⟩

theorem numeral_stage (k : Nat) {w : W} (h : o.lt (S.ι k) w) : stageLt o w (numeral S k) :=
  ⟨⟨num S k, num_wf S k⟩, rfl, (num_stage S k).symm ▸ h⟩

theorem not_mem_numeral_zero (x : L o) : ¬ mem o x (numeral S 0) := by
  intro h
  have := (mem_node_iff o (S.ι 0) fBot [] (fun _ h => by cases h) [] rfl (num_wf S 0) x).1 h
  obtain ⟨y, _, hs⟩ := this
  simp only [Sat, fBot, SatR] at hs
  exact hs ⟨y, y, rfl, rfl, rfl⟩

variable (em : ∀ p : Prop, p ∨ ¬ p)

include em in
theorem mem_numeral_succ (k : Nat) (x : L o) :
    mem o x (numeral S (k + 1)) ↔ mem o x (numeral S k) ∨ x = numeral S k := by
  have hk : o.lt (num S k).stage (S.ι (k + 1)) := (num_stage S k).symm ▸ S.mono k
  have := mem_node_iff o (S.ι (k + 1)) fSucc [⟨num S k, num_wf S k⟩]
    (fun q hq => by cases hq with | head => exact hk | tail _ h => cases h)
    [⟨numeral S k, ⟨num S k, num_wf S k⟩, rfl, hk⟩] rfl (num_wf S (k + 1)) x
  refine Iff.trans this ?_
  simp only [Sat, fSucc, SatR_or em, SatR_mem01, SatR_eq01, Stage.mem]
  constructor
  · rintro ⟨y, rfl, h | h⟩
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val h)
  · intro h
    rcases h with h | h
    · obtain ⟨z, hz, hlt⟩ := trans_stage o (numeral_stage S k (S.mono k)) h
      exact ⟨⟨x, z, hz, hlt⟩, rfl, Or.inl h⟩
    · subst h
      exact ⟨⟨numeral S k, numeral_stage S k (S.mono k)⟩, rfl, Or.inr rfl⟩

end L

/-- The stages with the numerals `L.numeral`, for the general statements. -/
def NatStages.toUniv (em : ∀ p : Prop, p ∨ ¬ p) :
    @Univ.NatStages (Truth.classical em) W (L o) (Univ.classic em o) :=
  letI := Truth.classical em
  { ι := S.ι
    mono := S.mono
    om := S.om
    lt_om := S.lt_om
    numeral := L.numeral S
    numeral_stage := fun k _ h => L.numeral_stage S k h
    numeral_zero := L.not_mem_numeral_zero S
    numeral_succ := L.mem_numeral_succ S em }

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p)

include em in
/-- The members of the numeral `j` are the numerals below `j`. -/
theorem mem_numeral (j : Nat) (x : L o) : mem o x (numeral S j) ↔ ∃ i, i < j ∧ x = numeral S i := by
  recover em => (S.toUniv em).mem_numeral j x

theorem mem_irrefl (x : L o) : ¬ mem o x x := by
  intro h
  have := (mem_wf o).apply x
  induction this with
  | intro x _ ih => exact ih x h h

include em in
theorem numeral_injective {j k : Nat} (h : numeral S j = numeral S k) : j = k := by
  recover em => (S.toUniv em).numeral_injective (j := j) (k := k) h

/-! ### `ω` -/

theorem omega_wf : Name.WF o (Name.node S.om fNat (([] : List (WName o)).map Subtype.val)) := by
  simp [Name.WF, Name.WFL]

/-- **`ω` of `L W`**: the set named `node om fNat []`. -/
def omega : L o := mk o ⟨_, omega_wf S⟩

include em in
/-- **The members of `ω` are the numerals.** -/
theorem mem_omega (x : L o) : mem o x (omega S) ↔ ∃ k, x = numeral S k := by
  recover em => (S.toUniv em).mem_omega x

/-- The natural numbers of `L W`. -/
abbrev Om : Type u := {x : L o // mem o x (omega S)}

variable (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)

/-- **`Nat ≃ ω` of `L W`**, sending `k` to the numeral `k`; the inverse by unique choice. -/
def natEquiv : Nat ≃ Om S where
  toFun k := ⟨numeral S k, (mem_omega S em _).2 ⟨k, rfl⟩⟩
  invFun x := (uc {k : ULift.{u} Nat // numeral S k.down = x.1}
    ⟨fun a b => Subtype.ext (ULift.ext (numeral_injective S em (a.2.trans b.2.symm)))⟩
    (by
      obtain ⟨k, hk⟩ := (mem_omega S em x.1).1 x.2
      exact ⟨⟨⟨k⟩, hk.symm⟩⟩)).1.down
  left_inv k := numeral_injective S em
    (uc {k' : ULift.{u} Nat // numeral S k'.down = numeral S k} _ _).2
  right_inv x := Subtype.ext (uc {k : ULift.{u} Nat // numeral S k.down = x.1} _ _).2

theorem natEquiv_val (k : Nat) : (natEquiv S em uc k).1 = numeral S k := rfl

/-- **Zero**: `natEquiv 0` has no members. -/
theorem natEquiv_zero (z : L o) : ¬ mem o z (natEquiv S em uc 0).1 :=
  not_mem_numeral_zero S z

/-- **Successor**: the members of `natEquiv (k + 1)` are the members of `natEquiv k` and
`natEquiv k` itself. -/
theorem natEquiv_succ (k : Nat) (z : L o) :
    mem o z (natEquiv S em uc (k + 1)).1 ↔ mem o z (natEquiv S em uc k).1 ∨ z = (natEquiv S em uc k).1 :=
  mem_numeral_succ S em k z

end L

end Constructible.Hierarchy
