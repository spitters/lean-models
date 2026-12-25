/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.ClosedStage.Supremum

/-!
# The recursion that gives each ordinal a well-order

`Omega.Fib x` is the type of well-orders in `Type i` of order type `x`. A `Omega.Step C` builds an
element of `Fib x`, for `x` with the property `C`, from elements at all smaller ordinals.

* `Omega.materialize`: a step for `C` gives a well-order at every `x` such that `C` holds up to `x`;
* `Omega.stops_or_section`: **either there is a least ordinal `ρ` without `C`, and `Omega.mk` has a
  section below `ρ`, or `Omega.mk` has a section on `Ω_i`**;
* the steps: `stepBase` (ordinals up to a given one), `stepSucc` (successors), `stepOr`, and
  `Code.step`: `x` is the supremum of the values below `x` of a coded partial map on an index type
  computed from some smaller ordinal. The least code is taken, and no choice is made.

Counterpart: Carneiro, *CIC + EM ⊢ Con(ZF)*, sections 3 to 5 (the materializing recursion); there the
rule takes all definable cofinal maps, here the least one in a well-ordered type of codes.
-/

namespace Constructible.Hierarchy

universe i w

namespace Omega

/-- The well-orders of order type `x`. -/
abbrev Fib (x : Omega.{i}) : Type (i + 1) := {A : WellOrderType.{i} // mk A = x}

/-- A construction at the ordinals with `C`, from the values at all smaller ordinals. -/
def Step (C : Omega.{i} → Prop) : Type (i + 1) :=
  ∀ x, C x → (∀ y, lt y x → Fib y) → Fib x

/-- **The recursion.** -/
noncomputable def materialize {C : Omega.{i} → Prop} (S : Step C) :
    ∀ x : Omega.{i}, (∀ y, le y x → C y) → Fib x :=
  wfFix lt_wf (C := fun x => (∀ y, le y x → C y) → Fib x) fun x rec H =>
    S x (H x (Or.inr rfl)) fun y hy => rec y hy fun z hz => H z (Or.inl (lt_of_le_of_lt hz hy))

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type i, Subsingleton α → Nonempty α → α)
  (uc' : ∀ α : Type (i + 1), Subsingleton α → Nonempty α → α)

include em in
/-- **The recursion stops at a least `ρ`, or reaches all of `Ω_i`.** -/
theorem stops_or_section {C : Omega.{i} → Prop} (S : Step C) :
    (∃ ρ, ¬ C ρ ∧ (∀ y, lt y ρ → C y) ∧ Nonempty (∀ y, lt y ρ → Fib y)) ∨
      ((∀ x, C x) ∧ Nonempty (∀ x : Omega.{i}, Fib x)) := by
  rcases em (∃ ρ, ¬ C ρ) with h | h
  · obtain ⟨ρ, hρ, hmin⟩ := exists_min em lt lt_wf _ h
    have hlow : ∀ y, lt y ρ → C y := fun y hy => by
      rcases em (C y) with h1 | h1
      · exact h1
      · exact absurd hy (hmin y h1)
    exact Or.inl ⟨ρ, hρ, hlow,
      ⟨fun y hy => materialize S y fun z hz => hlow z (lt_of_le_of_lt hz hy)⟩⟩
  · have hall : ∀ x, C x := fun x => by
      rcases em (C x) with h1 | h1
      · exact h1
      · exact absurd ⟨x, h1⟩ h
    exact Or.inr ⟨hall, ⟨fun x => materialize S x fun y _ => hall y⟩⟩

/-- Unique choice decides propositions. -/
def dec (p : Prop) : Decidable p :=
  (uc (ULift.{i} (Decidable p))
    ⟨fun a b => by
      cases a
      cases b
      exact congrArg _ (Subsingleton.elim _ _)⟩
    (by
      rcases em p with h | h
      · exact ⟨⟨isTrue h⟩⟩
      · exact ⟨⟨isFalse h⟩⟩)).down

/-- Two steps give a step for the disjunction. -/
def stepOr {C D : Omega.{i} → Prop} (S : Step C) (T : Step D) : Step (fun x => C x ∨ D x) :=
  fun x h rec =>
    match dec em uc (C x) with
    | isTrue hc => S x hc rec
    | isFalse hc => T x (h.resolve_left hc) rec

/-- The ordinals up to `[B]`: the initial segments of `B`, and `B`. -/
def stepBase (B : WellOrderType.{i}) : Step (fun x => le x (mk B)) := fun x h _ =>
  match dec em uc (lt x (mk B)) with
  | isTrue hl => ⟨B.seg (segOf uc B x hl).1, (segOf uc B x hl).2.symm⟩
  | isFalse hl => ⟨B, (h.resolve_left hl).symm⟩

/-- A small family below `x`, unbounded in `x`, gives a well-order of type `x`. -/
def ofFamily {x : Omega.{i}} {A : Type i} (f : A → Omega.{i}) (hf : ∀ a, lt (f a) x)
    (hu : ∀ z, lt z x → ∃ a, le z (f a)) (rec : ∀ y, lt y x → Fib y) : Fib x :=
  ⟨ssup em uc fun a => (rec (f a) (hf a)).1, by
    apply ext_lt em uc
    intro z
    rw [lt_ssup]
    constructor
    · rintro ⟨a, ha⟩
      rw [(rec (f a) (hf a)).2] at ha
      exact lt_of_le_of_lt ha (hf a)
    · intro hz
      obtain ⟨a, ha⟩ := hu z hz
      exact ⟨a, by rw [(rec (f a) (hf a)).2]; exact ha⟩⟩

/-- `x` has a greatest predecessor. -/
def IsSuccO (x : Omega.{i}) : Prop := ∃ y, lt y x ∧ ∀ z, lt z x → le z y

/-- The successor step. -/
def stepSucc : Step.{i} IsSuccO := fun _ h rec =>
  let y := (wo em uc).pick em uc' _ h
  ofFamily em uc (A := PUnit.{i + 1}) (fun _ => y.1) (fun _ => y.2.1.1)
    (fun z hz => ⟨⟨⟩, y.2.1.2 z hz⟩) rec

/-- A type of codes `K` for partial maps into `Ω_i`; the index type `I k A` is computed from the
code and a well-order `A`. -/
structure Code (K : Type w) where
  /-- The index type. -/
  I : K → WellOrderType.{i} → Type i
  /-- The graph. -/
  q : ∀ k A, I k A → Omega.{i} → Prop
  /-- The graph is functional. -/
  func : ∀ k A a γ γ', q k A a γ → q k A a γ' → γ = γ'

namespace Code

variable (ucw : ∀ α : Type w, Subsingleton α → Nonempty α → α)
  {K : Type w} (Q : Code.{i} K) (oK : WO K)

/-- The values below `x` of the map coded by `k` over `A` are unbounded in `x`. -/
def Unb (k : K) (A : WellOrderType.{i}) (x : Omega.{i}) : Prop :=
  ∀ z, lt z x → ∃ a γ, Q.q k A a γ ∧ lt γ x ∧ le z γ

/-- `x` is reached from the smaller ordinal `α`. -/
def ReachFrom (x α : Omega.{i}) : Prop :=
  lt α x ∧ ∃ k, ∀ A, Omega.mk A = α → Q.Unb k A x

/-- `x` is reached by some code from some smaller ordinal. -/
def Reach (x : Omega.{i}) : Prop := ∃ α, Q.ReachFrom x α

/-- **The step at a reached ordinal**: the least `α`, then the least code. -/
def step : Step Q.Reach := fun x h rec =>
  let α := (wo em uc).pick em uc' _ h
  let A := rec α.1 α.2.1.1
  let k := oK.pick em ucw _ α.2.1.2
  let val : ∀ a : {a : Q.I k.1 A.1 // ∃ γ, Q.q k.1 A.1 a γ ∧ lt γ x},
      {γ // Q.q k.1 A.1 a.1 γ ∧ lt γ x} := fun a =>
    uc' _ ⟨fun γ γ' => Subtype.ext (Q.func _ _ _ _ _ γ.2.1 γ'.2.1)⟩
      (let ⟨γ, hγ⟩ := a.2; ⟨⟨γ, hγ⟩⟩)
  ofFamily em uc (fun a => (val a).1) (fun a => (val a).2.2) (fun z hz => by
    obtain ⟨a, γ, hq, hγ, hz'⟩ := k.2.1 A.1 A.2 z hz
    refine ⟨⟨a, γ, hq, hγ⟩, ?_⟩
    rw [Q.func _ _ _ _ _ (val ⟨a, γ, hq, hγ⟩).2.1 hq]
    exact hz') rec

end Code

end Omega

end Constructible.Hierarchy
