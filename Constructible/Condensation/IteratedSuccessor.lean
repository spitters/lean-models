/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Order
import Constructible.Modal.Values

/-!
# The iterated successor of a stage as a sequence

The canonical numerals of `Constructible.Condensation.Main` are placed at the stages obtained by iterating the
successor. Over a modality the successor of a stage is given by an existence statement under `J`, and
`(∀ n, J (P n)) → J (∀ n, P n)` does not hold in general, so the sequence is constructed by unique choice in
the complete type of the stages (`Constructible.Modal.Values`).

* `seqThe`, `seqThe_zero`, `seqThe_succ`: in a complete type, a relation that is closed, total under `J` and
  functional has its orbit from any point as a Lean function `Nat → γ`. Each step is one unique choice, and
  the recursion is on `Nat`.
* `WO.succ_unique`, `WO.exists_succ`, `WO.next`, `WO.next_spec`: the successor of a stage as a function, for a
  well-order on a complete type without last element under `J`.
* `WO.iota`, `WO.iota_mono`, `WO.iota_lt_limit`: the stages of the numerals in the proof of `UnivC.condensation`, strictly
  increasing and below every limit above its first term.
* `stageSeq`, `stageSeq_mono`, `stageSeq_lt_limit`: the instance at `o.val`, the stages `HasUC.Val W` of `U o`.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

universe u

/-! ## The abstract pattern -/

section Pattern

variable [Truth] {γ : Type u} [Complete γ] (R : γ → γ → Prop) [hR : ∀ x y, Closed (R x y)]
  (ex : ∀ x, J (∃ y, R x y)) (un : ∀ x y y', R x y → R x y' → y = y')

/-- **The orbit of a point under a closed functional relation that is total under `J`**, as a function on
`Nat`. -/
def seqThe (b : γ) : Nat → γ
  | 0 => b
  | k + 1 => Complete.the (R (seqThe b k)) (fun y => hR _ y) (ex _) (un _)

@[simp] theorem seqThe_zero (b : γ) : seqThe R ex un b 0 = b := rfl

theorem seqThe_succ (b : γ) (k : Nat) : R (seqThe R ex un b k) (seqThe R ex un b (k + 1)) :=
  Complete.the_spec (R (seqThe R ex un b k)) (fun y => hR _ y) (ex _) (un _)

/-- A property that holds at `b` and that the relation preserves holds along the orbit of `b`. -/
theorem seqThe_ind (b : γ) (C : γ → Prop) (h0 : C b) (hs : ∀ x y, C x → R x y → C y) (k : Nat) :
    C (seqThe R ex un b k) := by
  induction k with
  | zero => exact h0
  | succ k ih => exact hs _ _ ih (seqThe_succ R ex un b k)

end Pattern

/-! ## The successor of a stage, and the stages of the numerals -/

namespace WO

variable [Truth] {γ : Type u} [Complete γ] (o : WO γ)

instance (w w' : γ) : Closed (o.IsSucc w w') :=
  inferInstanceAs (Closed (o.lt w w' ∧ ∀ v, o.lt v w' → o.le v w))

theorem succ_unique (w y y' : γ) (h : o.IsSucc w y) (h' : o.IsSucc w y') : y = y' := by
  jcases o.tri y y' with h1 | h1 | h1
  · exact absurd' (o.irrefl w (o.lt_of_lt_of_le h.1 (h'.2 y h1)))
  · exact h1
  · exact absurd' (o.irrefl w (o.lt_of_lt_of_le h'.1 (h.2 y' h1)))

omit [Complete γ] in
/-- A stage that is not the last has a successor (classically `L.exists_succ`,
`Constructible.StageFormula.Bounds`). -/
theorem exists_succ {w : γ} (h : J (∃ x, o.lt w x)) : J (∃ y, o.IsSucc w y) := by
  jobtain ⟨a, ha, hmin⟩ := exists_min o.lt o.wf (fun y => o.lt w y) h
  refine ret ⟨a, ha, fun v hv => ?_⟩
  jcases o.tri v w with h1 | h1 | h1
  · exact ret (Or.inl h1)
  · exact ret (Or.inr h1)
  · exact absurd' (hmin v h1 hv)

variable (noLast : ∀ w : γ, J (∃ x, o.lt w x))

/-- **The successor stage**, a function: unique choice in a complete type. -/
def next (w : γ) : γ :=
  Complete.the (o.IsSucc w) (fun _ => inferInstance) (o.exists_succ (noLast w)) (o.succ_unique w)

theorem next_spec (w : γ) : o.IsSucc w (o.next noLast w) :=
  Complete.the_spec (o.IsSucc w) (fun _ => inferInstance) (o.exists_succ (noLast w)) (o.succ_unique w)

/-- **The stages of the numerals** in the proof of `UnivC.condensation`: the iterated successors of `b`. -/
def iota (b : γ) : Nat → γ
  | 0 => b
  | k + 1 => o.next noLast (iota b k)

theorem iota_mono (b : γ) (k : Nat) : o.lt (o.iota noLast b k) (o.iota noLast b (k + 1)) :=
  (o.next_spec noLast (o.iota noLast b k)).1

/-- **The stages of the numerals lie below every limit above the first.** -/
theorem iota_lt_limit {b ω₀ : γ} (hω₀ : o.IsLimit ω₀) (hb : o.lt b ω₀) (k : Nat) : o.lt (o.iota noLast b k) ω₀ := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    jobtain ⟨v', h1, h2⟩ := hω₀ (o.iota noLast b k) ih
    have hs := o.next_spec noLast (o.iota noLast b k)
    show o.lt (o.next noLast (o.iota noLast b k)) ω₀
    jcases o.tri (o.next noLast (o.iota noLast b k)) v' with h | h | h
    · exact o.trans h h2
    · exact h ▸ h2
    · exact absurd' (o.irrefl _ (o.lt_of_lt_of_le h1 (hs.2 v' h)))

/-- The sequence is the orbit of the abstract pattern. -/
theorem iota_eq_seqThe (b : γ) (k : Nat) :
    o.iota noLast b k = seqThe o.IsSucc (fun w => o.exists_succ (noLast w)) o.succ_unique b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact o.succ_unique _ _ _ (o.next_spec noLast _) (ih ▸ seqThe_succ o.IsSucc _ o.succ_unique b k)

end WO

/-! ## At the stages of `U o` -/

section Stages

variable [Truth] [HasUC.{u}] {W : Type u} (o : WO W)

/-- No last stage, at the values: from the hypothesis that there is none, under `J`. -/
theorem val_noLast (noLast : ∀ w : W, J (∃ x, o.lt w x)) (w : HasUC.Val W) : J (∃ x, o.val.lt w x) := by
  jobtain ⟨w, rfl⟩ := Val.exists_of w
  jobtain ⟨x, hx⟩ := noLast w
  exact ret ⟨Val.of x, (o.val_lt w x).2 hx⟩

variable (noLast : ∀ w : W, J (∃ x, o.lt w x))

/-- **The stages of the numerals of `U o`**, from any first stage. -/
def stageSeq (b : HasUC.Val W) : Nat → HasUC.Val W := o.val.iota (val_noLast o noLast) b

theorem stageSeq_mono (b : HasUC.Val W) (k : Nat) :
    o.val.lt (stageSeq o noLast b k) (stageSeq o noLast b (k + 1)) := o.val.iota_mono (val_noLast o noLast) b k

theorem stageSeq_lt_limit {b ω₀ : HasUC.Val W} (hω₀ : o.val.IsLimit ω₀) (hb : o.val.lt b ω₀) (k : Nat) :
    o.val.lt (stageSeq o noLast b k) ω₀ := o.val.iota_lt_limit (val_noLast o noLast) hω₀ hb k

end Stages

end Constructible.Modal
