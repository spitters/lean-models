/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Conservativity.Choice

/-!
# `Π⁰₂` statements from `propext` and `choice`

`pi02_of_choice` is for the context `choice`. Here the statement is proved for the context
`propext, choice` (`TypeTheory.ctxPropextChoice`), with `propext` in the form
`∀ a b : Prop, (a → b) → (b → a) → a = b` (`TypeTheory.propextTy`).

* `GFrame.ExtTwo`: two truth values with the same truth are equal. The interface `GFrame` does not have this as a
  field (no rule of the core needs it);
* `propext_valid`: over an instance with `ExtTwo`, the type of `propext` has a member;
* `ctxPropextChoice_valid`: the context `propext, choice` has a valuation;
* `TowerCore.frame_extTwo`: the instance over `U o` has `ExtTwo`, by extensionality of `U o`;
* `pi02_of_propext_choice`: **every `Π⁰₂` statement that the type theory derives from `propext` and `choice` at
  `Type`, by a derivation with the sorts `Sort 0`, `Sort 1`, `Sort 2`, is true.**

`Quot.sound` is a rule of the type theory (`Der.quotSoundDF`). So the three axioms of Lean are present, with `choice`
restricted to `A : Type`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

section Interface

variable [Truth] {S : Type v} {B : Type u}

/-- **Extensionality for truth values**: two members of `two` with the same truth are equal. -/
def GFrame.ExtTwo (M : GFrame S B) : Prop :=
  ∀ x y, M.mem x M.two → M.mem y M.two → (M.mem M.emp x ↔ M.mem M.emp y) → x = y

variable {M : GFrame S B}

/-- **The type of `propext` has a member**, over an instance with extensionality for truth values. -/
theorem propext_valid (hE : M.ExtTwo) (ρ : Env S 0) : M.mem M.emp (den M propextTy ρ) := by
  refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun a ha => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun b hb =>
    (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun h1 hh1 => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun h2 hh2 => ?_⟩⟩⟩⟩
  have h12 := ((M.mem_pi0 _ _ _ _).1 hh1).2
  have h21 := ((M.mem_pi0 _ _ _ _).1 hh2).2
  exact M.emp_mem_tv.2 (ret (hE a b ha hb ⟨fun h => h12 M.emp h, fun h => h21 M.emp h⟩))

/-- The context `propext, choice` is not changed by `Ctx.fix`. -/
theorem ctxPropextChoice_fix : TypeTheory.ctxPropextChoice.fix = TypeTheory.ctxPropextChoice := rfl

/-- **The context `propext, choice` has a valuation.** -/
theorem ctxPropextChoice_valid (hE : M.ExtTwo) : ∃ ρ : Env S 2, Valid M TypeTheory.ctxPropextChoice ρ := by
  obtain ⟨c, hc⟩ := choice_valid (M := M) Fin.elim0
  refine ⟨ext (ext Fin.elim0 M.emp) c, valid_ext (valid_ext (valid_nil _) (propext_valid hE _)) ?_⟩
  rwa [den_wk]

/-- **`Π⁰₂` statements from `propext` and `choice` at `Type`, over the interface**, under the modality. -/
theorem pi02_of_propext_choice_G (M : GFrame S B) (hE : M.ExtTwo) {e : Tm 2} {a b : Tm 4}
    (d : TypeTheory.Der TypeTheory.ctxPropextChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxPropextChoice (a.inst2 (numeral k) (numeral j))
      (numeral (f k j)) .nat, d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxPropextChoice (b.inst2 (numeral k) (numeral j))
      (numeral (g k j)) .nat, d.Bounded 5) : ∀ k, J (∃ j, f k j = g k j) := by
  obtain ⟨ρ, hρ⟩ := ctxPropextChoice_valid hE
  exact pi02_G M (Γ := TypeTheory.ctxPropextChoice) (ctxPropextChoice_fix ▸ hρ) d hd f g da db

end Interface

section Instance

universe w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

/-- **The instance over `U o` has extensionality for truth values.** -/
theorem TowerCore.frame_extTwo (hP : PowS o) (hC : c.ChS) : (c.frame hP hC).ExtTwo := fun x y hx hy h =>
  U.ext o x y fun z => ⟨fun hz => by
    have e := c.mem_of_two x z hx hz
    subst e
    exact h.1 hz, fun hz => by
    have e := c.mem_of_two y z hy hz
    subst e
    exact h.2 hz⟩

end Instance

universe i

/-- **Every `Π⁰₂` statement that the type theory derives from `propext` and `choice` at `Type` is true.** Let the term
`e` have the type `∀ x : ℕ, ∃ y : ℕ, a x y = b x y` in the context `propext, choice`, and let `a` and `b` compute `f`
and `g` on numerals: for all `k` and `j` the judgements `a k j ≡ f k j : ℕ` and `b k j ≡ g k j : ℕ` are derivable in
the same context. All these derivations have the sorts `Sort 0`, `Sort 1`, `Sort 2` only (`Der.Bounded 5`). Then for
every `k` there is a `j` with `f k j = g k j`. The proof uses neither excluded middle nor choice.

The statement is also a corollary of `three_without_collection` (`Constructive.Conservativity.Usable`), which allows
every context of `propext` and `choice` at `Sort 0`, `Sort 1`, `Sort 2`. -/
theorem pi02_of_propext_choice
    {e : Tm 2} {a b : Tm 4}
    (d : TypeTheory.Der TypeTheory.ctxPropextChoice e e (.pi 1 0 .nat (TypeTheory.exEqTy a b))) (hd : d.Bounded 5)
    (f g : Nat → Nat → Nat)
    (da : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxPropextChoice (a.inst2 (numeral k) (numeral j))
      (numeral (f k j)) .nat, d.Bounded 5)
    (db : ∀ k j, ∃ d : TypeTheory.Der TypeTheory.ctxPropextChoice (b.inst2 (numeral k) (numeral j))
      (numeral (g k j)) .nat, d.Bounded 5) : ∀ k, ∃ j, f k j = g k j := by
  intro k
  exact @pi02_of_propext_choice_G (Truth.friedman (∃ j, f k j = g k j)) _ _
    (@layFrame (Truth.friedman (∃ j, f k j = g k j)) (@completionUC.{0} (Truth.friedman (∃ j, f k j = g k j)))
      (highUC.{0} (∃ j, f k j = g k j)) (chSAt.{0} (∃ j, f k j = g k j)))
    (@TowerCore.frame_extTwo (Truth.friedman (∃ j, f k j = g k j))
      (@completionUC.{0} (Truth.friedman (∃ j, f k j = g k j))) _ _ _ _ _ _)
    e a b d hd f g da db k id

end Constructive
