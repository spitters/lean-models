/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.ZF

/-!
# `Δ₀` absoluteness, reflection to a stage, successor and limit ordinals

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`.

* `Form.Delta0`: the formulas whose quantifiers are bounded, `∃ x ∈ v_j, φ` written
  `.ex (.and (.mem 0 (j + 1)) φ)`.
* `SatR_delta0_absolute`: a `Δ₀` formula has the same truth value in a transitive domain `D` of an
  `∈`-structure as in the whole structure, at valuations in `D`. In a universe every stage is transitive
  (`trans_stage`), so `Δ₀` formulas reflect to every stage (`reflects_delta0`).
* `Reflects φ w`: `φ` is absolute between `L_w` and the universe at valuations in `L_w`. Separation and
  replacement over the whole universe hold for a formula that reflects to a stage containing the set and
  the parameters (`zf_sep_reflect`, `zf_repl_reflect`; for replacement, the values must lie in that
  stage); `zf_sep_delta0`: `Δ₀` separation, when there is no last stage.
* Ordinals: `ordL_succ` (the ordinal of a successor stage is `α ∪ {α}`), `ordL_limit`
  (`w` is a limit or the least stage iff `ordL w` is closed under `α ↦ α ∪ {α}`) and `ordL_zero`.

The existence of a reflecting stage for every formula (the reflection principle) needs closure
conditions on `W`; under them it is `L.reflection` (`Constructible.Reflection`).

Counterpart: Devlin, *Constructibility*, I.9 (`Δ₀` absoluteness for transitive classes), II.5
(reflection in `L`); Jech, *Set Theory*, Lemma 12.10 and Theorem 12.14 (Lévy reflection); Kunen,
*Set Theory*, IV.3; Paulson, Isabelle/ZF `Relative.thy` (absoluteness of bounded formulas) and
`Reflection.thy`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-- **Bounded (`Δ₀`) formulas**: every quantifier is `∃ x ∈ v_j`. -/
inductive Form.Delta0 : Form → Prop
  | mem (i j : Nat) : Form.Delta0 (.mem i j)
  | eq (i j : Nat) : Form.Delta0 (.eq i j)
  | neg {φ : Form} : Form.Delta0 φ → Form.Delta0 (.neg φ)
  | and {φ ψ : Form} : Form.Delta0 φ → Form.Delta0 ψ → Form.Delta0 (.and φ ψ)
  | bex (j : Nat) {φ : Form} : Form.Delta0 φ → Form.Delta0 (.ex (.and (.mem 0 (j + 1)) φ))

/-- **`Δ₀` absoluteness for transitive domains.** -/
theorem SatR_delta0_absolute {α : Type u} (D : α → Prop) (m : α → α → Prop)
    (htr : ∀ y z, D y → m z y → D z) {φ : Form} (hφ : Form.Delta0 φ) :
    ∀ v : List α, (∀ y ∈ v, D y) →
      (SatR D m Eq φ v ↔ SatR (fun _ => True) m Eq φ v) := by
  induction hφ with
  | mem i j => intro v _; exact Iff.rfl
  | eq i j => intro v _; exact Iff.rfl
  | neg _ ih =>
    intro v hv
    exact not_congr (ih v hv)
  | and _ _ ih₁ ih₂ =>
    intro v hv
    exact and_congr (ih₁ v hv) (ih₂ v hv)
  | bex j _ ih =>
    intro v hv
    simp only [SatR]
    constructor
    · rintro ⟨x, hx, ⟨a, b, ha, hb, hab⟩, h⟩
      refine ⟨x, trivial, ⟨a, b, ha, hb, hab⟩, ?_⟩
      exact (ih (x :: v) (fun y hy => by
        cases hy with
        | head => exact hx
        | tail _ hy => exact hv y hy)).1 h
    · rintro ⟨x, _, ⟨a, b, ha, hb, hab⟩, h⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      have hbD : D b := hv b (by
        simp only [List.getElem?_cons_succ] at hb
        exact List.mem_of_getElem? hb)
      have hxD : D x := htr b x hbD hab
      refine ⟨x, hxD, ⟨x, b, rfl, hb, hab⟩, ?_⟩
      exact (ih (x :: v) (fun y hy => by
        cases hy with
        | head => exact hxD
        | tail _ hy => exact hv y hy)).2 h

end Constructible.Hierarchy

namespace Constructible.Rel

open Hierarchy (Form)
open Truth

/-- **`Δ₀` absoluteness for transitive domains.** -/
theorem SatR_delta0_absolute [Truth] {α : Type u} (D : α → Prop) (m : α → α → Prop)
    (htr : ∀ y z, D y → m z y → D z) {φ : Form} (hφ : Form.Delta0 φ) :
    ∀ v : List α, (∀ y ∈ v, D y) →
      (SatR D m Eq φ v ↔ SatR (fun _ => True) m Eq φ v) := by
  induction hφ with
  | mem i j => intro v _; exact Iff.rfl
  | eq i j => intro v _; exact Iff.rfl
  | neg _ ih => exact fun v hv => imp_congr (ih v hv) Iff.rfl
  | and _ _ ih₁ ih₂ => exact fun v hv => and_congr (ih₁ v hv) (ih₂ v hv)
  | bex j _ ih =>
    intro v hv
    simp only [SatR]
    have hv' : ∀ x, D x → ∀ y ∈ x :: v, D y := by
      intro x hx y hy
      cases hy with
      | head => exact hx
      | tail _ hy => exact hv y hy
    constructor
    · exact map fun ⟨x, hx, hab, h⟩ => ⟨x, trivial, hab, (ih (x :: v) (hv' x hx)).1 h⟩
    · intro h
      jobtain ⟨x, _, hab, h⟩ := h
      jobtain ⟨a, b, ha, hb, hab⟩ := hab
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      have hbD : D b := hv b (by
        simp only [List.getElem?_cons_succ] at hb
        exact List.mem_of_getElem? hb)
      have hxD : D x := htr b x hbD hab
      exact ret ⟨x, hxD, ret ⟨x, b, rfl, hb, hab⟩, (ih (x :: v) (hv' x hxD)).2 h⟩

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- Satisfaction in the whole universe. -/
abbrev SatU (φ : Form) (a : List S) : Prop := SatR (fun _ => True) M.mem Eq φ a

/-- `φ` reflects to the stage `w`: absolute between `L_w` and the universe at valuations in `L_w`. -/
def Reflects (φ : Form) (w : V) : Prop :=
  ∀ v : List S, (∀ y ∈ v, M.stageLt w y) → (M.Sat w φ v ↔ M.SatU φ v)

/-- **`Δ₀` formulas reflect to every stage.** -/
theorem reflects_delta0 {φ : Form} (hφ : Form.Delta0 φ) (w : V) : M.Reflects φ w :=
  SatR_delta0_absolute (M.stageLt w) M.mem (fun _ _ hy h => M.trans_stage hy h) hφ

/-- **Separation** for a formula that reflects to a stage containing the set and the
parameters. -/
theorem zf_sep_reflect (w : V) (φ : Form) (hφ : M.Reflects φ w) (a : List S)
    (ha : ∀ p ∈ a, M.stageLt w p) (x : S) (hx : M.stageLt w x) :
    J (∃ y, ∀ z, M.mem z y ↔ M.mem z x ∧ M.SatU φ (z :: a)) :=
  map (fun ⟨y, hy⟩ => ⟨y, fun z => (hy z).trans (and_congr_right fun h1 => hφ (z :: a) (fun p hp => by
    cases hp with
    | head => exact M.trans_stage hx h1
    | tail _ hp => exact ha p hp))⟩) (M.zf_sep w φ a ha x hx)

/-- **Replacement** for a formula that reflects to a stage containing the set, the parameters
and the values. -/
theorem zf_repl_reflect (w : V) (φ : Form) (hφ : M.Reflects φ w) (a : List S)
    (ha : ∀ p ∈ a, M.stageLt w p) (x : S) (hx : M.stageLt w x)
    (hval : ∀ z y, M.mem z x → M.SatU φ (y :: z :: a) → M.stageLt w y) :
    J (∃ r, ∀ y, M.mem y r ↔ J (∃ z, M.mem z x ∧ M.SatU φ (y :: z :: a))) := by
  jobtain ⟨r, hr⟩ := M.zf_repl w φ a ha x hx
  have hv : ∀ y z, M.stageLt w y → M.mem z x → ∀ p ∈ y :: z :: a, M.stageLt w p := by
    intro y z hy hz p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hy
    · exact M.trans_stage hx hz
    · exact ha p hp
  refine ret ⟨r, fun y => (hr y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hy, h⟩
    exact map (fun ⟨z, hz, h⟩ => ⟨z, hz, (hφ _ (hv y z hy hz)).1 h⟩) h
  · intro h
    jobtain ⟨z, hz, h⟩ := h
    have hy := hval z y hz h
    exact ⟨hy, ret ⟨z, hz, (hφ _ (hv y z hy hz)).2 h⟩⟩

/-- Finitely many sets lie in a common stage, when there is no last stage. -/
theorem exists_stage_list (noLast : ∀ v, J (∃ w, M.o.lt v w)) (x : S) (a : List S) :
    J (∃ w, M.stageLt w x ∧ ∀ p ∈ a, M.stageLt w p) := by
  induction a with
  | nil => exact map (fun ⟨w, hw⟩ => ⟨w, hw, fun _ h => (List.not_mem_nil h).elim⟩) (M.exists_stage noLast x)
  | cons b a ih =>
    jobtain ⟨w, hx, ha⟩ := ih
    jobtain ⟨v, hv⟩ := M.exists_stage noLast b
    jobtain ⟨c, hwc, hvc, _⟩ := M.o.exists_max w v
    refine ret ⟨c, M.stageLt_mono hwc hx, fun p hp => ?_⟩
    cases hp with
    | head => exact M.stageLt_mono hvc hv
    | tail _ hp => exact M.stageLt_mono hwc (ha p hp)

/-- **`Δ₀` separation** over the universe, when there is no last stage. -/
theorem zf_sep_delta0 (noLast : ∀ v, J (∃ w, M.o.lt v w)) (φ : Form) (hφ : Form.Delta0 φ)
    (a : List S) (x : S) :
    J (∃ y, ∀ z, M.mem z y ↔ M.mem z x ∧ M.SatU φ (z :: a)) := by
  jobtain ⟨w, hx, ha⟩ := M.exists_stage_list noLast x a
  exact M.zf_sep_reflect w φ (M.reflects_delta0 hφ w) a ha x hx

/-! ## Successor and limit ordinals -/

/-- The ordinal of the least stage is empty. -/
theorem ordL_zero (w : V) (hw : ∀ v, M.o.lt v w → J False) (x : S) : M.mem x (M.ordL w) → J False := by
  intro h
  jobtain ⟨n, _, hlt⟩ := ((M.mem_ordL w x).1 h).1
  exact hw _ hlt

/-- **The ordinal of a successor stage is `α ∪ {α}`.** -/
theorem ordL_succ {w w' : V} (hs : M.o.IsSucc w w') (x : S) :
    M.mem x (M.ordL w') ↔ J (M.mem x (M.ordL w) ∨ x = M.ordL w) := by
  constructor
  · intro h
    obtain ⟨hxw, hxO⟩ := (M.mem_ordL w' x).1 h
    jobtain ⟨v, hv, rfl⟩ := (M.ordAt w').2 x hxO hxw
    jcases hs.2 v hv with hv' | rfl
    · exact ret (Or.inl ((M.ordL_mem_iff v w).2 hv'))
    · exact ret (Or.inr rfl)
  · intro h
    jcases h with h | rfl
    · obtain ⟨hxw, hxO⟩ := (M.mem_ordL w x).1 h
      exact (M.mem_ordL w' x).2 ⟨M.stageLt_mono (M.o.le_of_lt hs.1) hxw, hxO⟩
    · exact (M.ordL_mem_iff w w').2 hs.1

/-- `y` is `x ∪ {x}`. -/
def IsSuccSet (x y : S) : Prop := ∀ z, M.mem z y ↔ J (M.mem z x ∨ z = x)

instance (x y : S) : Closed (M.IsSuccSet x y) := inferInstanceAs (Closed (∀ _, _ ↔ _))

/-- A stage below another one has a successor, which is at most that one. -/
theorem exists_isSucc {v v' : V} (h : M.o.lt v v') : J (∃ s, M.o.IsSucc v s ∧ M.o.le s v') := by
  jobtain ⟨s, hs, hsmin⟩ := Modal.exists_min M.o.lt M.o.wf (fun s => M.o.lt v s) (ret ⟨v', h⟩)
  refine ret ⟨s, ⟨hs, fun u hu => ?_⟩, ?_⟩
  · jcases M.o.tri u v with h | h | h
    · exact M.o.le_of_lt h
    · exact ret (Or.inr h)
    · exact absurd' (hsmin u h hu)
  · jcases M.o.tri s v' with h' | h' | h'
    · exact M.o.le_of_lt h'
    · exact ret (Or.inr h')
    · exact absurd' (hsmin v' h h')

/-- **`w` is a limit or the least stage iff its ordinal is closed under `α ↦ α ∪ {α}`.** -/
theorem ordL_limit (w : V) :
    M.o.IsLimit w ↔ ∀ a, M.mem a (M.ordL w) → J (∃ b, M.mem b (M.ordL w) ∧ M.IsSuccSet a b) := by
  constructor
  · intro hl a ha
    obtain ⟨haw, haO⟩ := (M.mem_ordL w a).1 ha
    jobtain ⟨v, hv, rfl⟩ := (M.ordAt w).2 a haO haw
    jobtain ⟨v', hvv', hv'w⟩ := hl v hv
    -- the least stage above `v` is below `w`
    jobtain ⟨s, hsucc, hsv⟩ := M.exists_isSucc hvv'
    exact ret ⟨M.ordL s, (M.ordL_mem_iff s w).2 (M.o.lt_of_le_of_lt hsv hv'w), M.ordL_succ hsucc⟩
  · intro h v hv
    jobtain ⟨b, hb, hsb⟩ := h (M.ordL v) ((M.ordL_mem_iff v w).2 hv)
    obtain ⟨hbw, hbO⟩ := (M.mem_ordL w b).1 hb
    jobtain ⟨v', hv', rfl⟩ := (M.ordAt w).2 b hbO hbw
    exact ret ⟨v', (M.ordL_mem_iff v v').1 ((hsb _).2 (ret (Or.inr rfl))), hv'⟩

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- `φ` reflects to the stage `w`: absolute between `L_w` and `L W` at valuations in `L_w`. -/
def Reflects (φ : Form) (w : W) : Prop :=
  ∀ v : List (L o), (∀ y ∈ v, stageLt o w y) →
    (SatR (stageLt o w) (mem o) Eq φ v ↔ SatR (fun _ => True) (mem o) Eq φ v)

/-- **`Δ₀` formulas reflect to every stage.** -/
theorem reflects_delta0 {φ : Form} (hφ : Form.Delta0 φ) (w : W) : Reflects o φ w :=
  SatR_delta0_absolute (stageLt o w) (mem o) (fun _ _ hy h => trans_stage o hy h) hφ

/-- **Separation** for a formula that reflects to a stage containing the set and the
parameters. -/
theorem zf_sep_reflect (w : W) (φ : Form) (hφ : Reflects o φ w) (a : List (L o))
    (ha : ∀ p ∈ a, stageLt o w p) (x : L o) (hx : stageLt o w x) :
    ∃ y, ∀ z, mem o z y ↔ mem o z x ∧ SatR (fun _ => True) (mem o) Eq φ (z :: a) := by
  obtain ⟨y, hy⟩ := zf_sep o w φ a ha x hx
  refine ⟨y, fun z => (hy z).trans ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩⟩
  · exact (hφ (z :: a) (fun p hp => by
      cases hp with
      | head => exact trans_stage o hx h1
      | tail _ hp => exact ha p hp)).1 h2
  · exact (hφ (z :: a) (fun p hp => by
      cases hp with
      | head => exact trans_stage o hx h1
      | tail _ hp => exact ha p hp)).2 h2

/-- **Replacement** for a formula that reflects to a stage containing the set, the parameters
and the values. -/
theorem zf_repl_reflect (w : W) (φ : Form) (hφ : Reflects o φ w) (a : List (L o))
    (ha : ∀ p ∈ a, stageLt o w p) (x : L o) (hx : stageLt o w x)
    (hval : ∀ z y, mem o z x → SatR (fun _ => True) (mem o) Eq φ (y :: z :: a) → stageLt o w y) :
    ∃ r, ∀ y, mem o y r ↔ ∃ z, mem o z x ∧ SatR (fun _ => True) (mem o) Eq φ (y :: z :: a) := by
  obtain ⟨r, hr⟩ := zf_repl o w φ a ha x hx
  have hv : ∀ y z, stageLt o w y → mem o z x → ∀ p ∈ y :: z :: a, stageLt o w p := by
    intro y z hy hz p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hy
    · exact trans_stage o hx hz
    · exact ha p hp
  refine ⟨r, fun y => (hr y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hy, z, hz, h⟩
    exact ⟨z, hz, (hφ _ (hv y z hy hz)).1 h⟩
  · rintro ⟨z, hz, h⟩
    have hy := hval z y hz h
    exact ⟨hy, z, hz, (hφ _ (hv y z hy hz)).2 h⟩

/-- **`Δ₀` separation** over `L W`, when there is no last stage. -/
theorem zf_sep_delta0 (noLast : ∀ v : W, ∃ w, o.lt v w) (φ : Form) (hφ : Form.Delta0 φ)
    (a : List (L o)) (x : L o) :
    ∃ y, ∀ z, mem o z y ↔ mem o z x ∧ SatR (fun _ => True) (mem o) Eq φ (z :: a) := by
  -- a stage containing `x` and the parameters
  have : ∃ w, stageLt o w x ∧ ∀ p ∈ a, stageLt o w p := by
    induction a with
    | nil =>
      obtain ⟨w, hw⟩ := exists_stage o noLast x
      exact ⟨w, hw, fun _ h => (List.not_mem_nil h).elim⟩
    | cons b a ih =>
      obtain ⟨w, hx, ha⟩ := ih
      obtain ⟨v, hv⟩ := exists_stage o noLast b
      obtain ⟨c, hwc, hvc, _⟩ := o.exists_max w v
      refine ⟨c, stageLt_mono o hwc hx, fun p hp => ?_⟩
      cases hp with
      | head => exact stageLt_mono o hvc hv
      | tail _ hp => exact stageLt_mono o hwc (ha p hp)
  obtain ⟨w, hx, ha⟩ := this
  exact zf_sep_reflect o w φ (reflects_delta0 o hφ w) a ha x hx

/-! ### Successor and limit ordinals -/

variable (em : ∀ p : Prop, p ∨ ¬ p)

include em in
/-- The ordinal of the least stage is empty. -/
theorem ordL_zero (w : W) (hw : ∀ v, ¬ o.lt v w) (x : L o) : ¬ mem o x (ordL o w) := by
  recover em => (Univ.classic em o).ordL_zero w hw x

include em in
/-- **The ordinal of a successor stage is `α ∪ {α}`.** -/
theorem ordL_succ {w w' : W} (hs : o.IsSucc w w') (x : L o) :
    mem o x (ordL o w') ↔ mem o x (ordL o w) ∨ x = ordL o w := by
  recover em => (Univ.classic em o).ordL_succ (w := w) (w' := w') hs x

/-- `y` is `x ∪ {x}`. -/
def IsSuccSet (x y : L o) : Prop := ∀ z, mem o z y ↔ mem o z x ∨ z = x

include em in
/-- **`w` is a limit or the least stage iff its ordinal is closed under `α ↦ α ∪ {α}`.** -/
theorem ordL_limit (w : W) :
    o.IsLimit w ↔ ∀ a, mem o a (ordL o w) → ∃ b, mem o b (ordL o w) ∧ IsSuccSet o a b := by
  recover em => (Univ.classic em o).ordL_limit w

end L

end Constructible.Hierarchy
