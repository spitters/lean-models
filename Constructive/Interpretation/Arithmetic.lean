/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Soundness
import Constructive.Interpretation.Choice
import Constructible.Modal.Instances

/-!
# `Π⁰₂` statements from an instance of the interface

* `pi02_G`: over an instance of the interface, a derivation of `∀ x, ∃ y, a x y = b x y` in a context with a
  valuation gives the statement about the numbers **under the modality**, when `a` and `b` compute numerals;
* `pi02_of_choice_G`: the same in the context of `choice` at `Type`, which has a valuation;
* `pi02_of_choice_friedman`: if for every proposition `A` the interface has an instance at
  the modality `J P := (P → A) → A`, then every `Π⁰₂` statement that the core derives from
  `choice : Π (A : Type), Nonempty A → A` with the sorts `Sort 0, Sort 1, Sort 2` is true, when `a` and `b` compute
  numerals. Neither excluded middle nor unique choice is a hypothesis, and the derivations
  carry no side condition other than `Der.Bounded 5`.

Counterpart: H. Friedman, *Classically and intuitionistically provably recursive functions* (1978), for the
translation at the proposition `A`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

/-- The context of `choice` at `Type` has no variable that a bounded derivation cannot use. -/
theorem ctxChoice_fix : TypeTheory.ctxChoice.fix = TypeTheory.ctxChoice := rfl

section

variable [Truth] {S : Type v} {Bt : Type u}

/-- **`Π⁰₂` statements over the interface**: `∀ x, ∃ y, a x y = b x y` derived in a context with a valuation
holds under the modality. The valuation is one of `Γ.fix`, which is `Γ` when the types of `Γ` are derived. -/
theorem pi02_G (M : GFrame S Bt) {n : Nat} {Γ : Ctx n} {ρ : Env S n} (hρ : Valid M Γ.fix ρ) {e e' : Tm n}
    {a b : Tm (n + 2)} (d : Der Γ e e' (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : Der Γ (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat, d.Bounded 5)
    (db : ∀ k j, ∃ d : Der Γ (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat, d.Bounded 5) :
    ∀ k, J (∃ j, f k j = g k j) := by
  intro k
  have h := (sound (M := M) d hd).mem ρ hρ (fun _ e => by cases e)
  have h1 : M.mem M.emp (den M (TypeTheory.exEqTy a b) (ext ρ (M.nu k))) :=
    ((M.mem_pi0 _ _ _ _).1 h).2 (M.nu k) (M.nu_mem k)
  have key : ∀ (c : Tm (n + 2)) (F : Nat → Nat → Nat) (j : Nat),
      (∃ d : Der Γ (c.inst2 (numeral k) (numeral j)) (numeral (F k j)) .nat, d.Bounded 5) →
      den M c (ext (ext ρ (M.nu k)) (M.nu j)) = M.nu (F k j) := fun c F j hc => by
    obtain ⟨dc, hdc⟩ := hc
    have := (sound (M := M) dc hdc).eq ρ hρ
    rwa [den_inst2 M c _ _ (sh_numeral k) (sh_numeral j), den_numeral, den_numeral, den_numeral] at this
  jobtain ⟨j, hj⟩ := exEq_holds a b (ext ρ (M.nu k)) h1
  rw [key a f j (da k j), key b g j (db k j)] at hj
  jobtain e := M.nu_inj _ _ hj
  exact ret ⟨j, e⟩

/-- **`Π⁰₂` statements from `choice` at `Type`, over the interface**, under the modality. -/
theorem pi02_of_choice_G (M : GFrame S Bt) {e : Tm 1} {a b : Tm 3}
    (d : Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, J (∃ j, f k j = g k j) := by
  obtain ⟨ρ, hρ⟩ := ctxChoice_valid (M := M)
  exact pi02_G M (Γ := TypeTheory.ctxChoice) (ctxChoice_fix ▸ hρ) d hd f g da db

end

/-- **`Π⁰₂` statements from `choice` at `Type`, over the interface.** If the interface has an instance at each modality
`J P := (P → A) → A`, then every `Π⁰₂` statement `∀ x, ∃ y, a x y = b x y` that the core derives from
`choice : Π (A : Type), Nonempty A → A`, by a derivation with the sorts `Sort 0`, `Sort 1`, `Sort 2`, is true:
`a` and `b` are terms that compute the numerals `f k j` and `g k j` at numerals. -/
theorem pi02_of_choice_friedman
    (H : ∀ A : Prop, ∃ (S : Type v) (Bt : Type u), Nonempty (@GFrame (Truth.friedman A) S Bt))
    {e : Tm 1} {a b : Tm 3}
    (d : Der TypeTheory.ctxChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : Der TypeTheory.ctxChoice (a.inst2 (numeral k) (numeral j)) (numeral (f k j)) .nat,
      d.Bounded 5)
    (db : ∀ k j, ∃ d : Der TypeTheory.ctxChoice (b.inst2 (numeral k) (numeral j)) (numeral (g k j)) .nat,
      d.Bounded 5) : ∀ k, ∃ j, f k j = g k j := by
  intro k
  obtain ⟨S, Bt, ⟨M⟩⟩ := H (∃ j, f k j = g k j)
  exact @pi02_of_choice_G (Truth.friedman (∃ j, f k j = g k j)) S Bt M e a b d hd f g da db k id

end Constructive
