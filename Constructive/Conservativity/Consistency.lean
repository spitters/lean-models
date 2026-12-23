/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Conservativity.Propext

/-!
# Consistency of the type theory with `propext` and `choice`

`False` is `∀ P : Prop, P` (`TypeTheory.falseN`). A proof of it in the context `propext, choice`, applied
to the proposition `∀ x : ℕ, ∃ y : ℕ, 0 = 1`, is a proof of a `Π⁰₂` statement, to which
`pi02_of_propext_choice` applies; that statement is false.

* `derNumP`: numerals have derivations in the context `propext, choice`;
* `stmt01`, `derStmt01`: the statement `∀ x : ℕ, ∃ y : ℕ, 0 = 1` and the derivation of its type;
* `consistent_propext_choice`: **the type theory with `propext` and `choice` at `Type` and the sorts
  `Sort 0`, `Sort 1`, `Sort 2` does not derive `False`.** The proof uses neither excluded middle nor
  choice.
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal
open TypeTheory

/-- A numeral in the context `propext, choice`. -/
def derNumP : ∀ k, TypeTheory.Der ctxPropextChoice (numeral k) (numeral k) .nat
  | 0 => .zeroDF
  | k + 1 => .succDF (derNumP k)

theorem derNumP_bounded : ∀ k, (derNumP k).Bounded 5
  | 0 => (by decide : 1 + 2 < 5)
  | k + 1 => ⟨by decide, derNumP_bounded k⟩

/-- The statement `∀ x : ℕ, ∃ y : ℕ, 0 = 1`. -/
abbrev stmt01 : Tm 2 := .pi 1 0 .nat (exEqTy .zero (.succ .zero))

/-- `propext, choice, x : ℕ, P : Prop, y : ℕ ⊢ (0 = 1 → P) : Prop`. -/
def derHyp01Body : TypeTheory.Der (((ctxPropextChoice.snoc .nat).snoc (.sort 0)).snoc .nat)
    (.pi 0 0 (.eq 1 .nat .zero (.succ .zero)) (.var (Fin.succ (Fin.succ fz))))
    (.pi 0 0 (.eq 1 .nat .zero (.succ .zero)) (.var (Fin.succ (Fin.succ fz)))) (.sort 0) :=
  .piDF 0 0 (.eqDF 1 .natDF .zeroDF (.succDF .zeroDF))
    (.var (Fin.succ (Fin.succ fz)) 1 (.sortDF 0)) (.var (Fin.succ (Fin.succ fz)) 1 (.sortDF 0))

/-- `propext, choice ⊢ (∀ x : ℕ, ∃ y : ℕ, 0 = 1) : Prop`. -/
def derStmt01 : TypeTheory.Der ctxPropextChoice stmt01 stmt01 (.sort 0) :=
  .piDF 1 0 .natDF
    (.piDF 1 0 (.sortDF 0)
      (.piDF 0 0 (.piDF 1 0 .natDF derHyp01Body derHyp01Body)
        (.var (Fin.succ fz) 1 (.sortDF 0)) (.var (Fin.succ fz) 1 (.sortDF 0)))
      (.piDF 0 0 (.piDF 1 0 .natDF derHyp01Body derHyp01Body)
        (.var (Fin.succ fz) 1 (.sortDF 0)) (.var (Fin.succ fz) 1 (.sortDF 0))))
    (.piDF 1 0 (.sortDF 0)
      (.piDF 0 0 (.piDF 1 0 .natDF derHyp01Body derHyp01Body)
        (.var (Fin.succ fz) 1 (.sortDF 0)) (.var (Fin.succ fz) 1 (.sortDF 0)))
      (.piDF 0 0 (.piDF 1 0 .natDF derHyp01Body derHyp01Body)
        (.var (Fin.succ fz) 1 (.sortDF 0)) (.var (Fin.succ fz) 1 (.sortDF 0))))

theorem derStmt01_bounded : derStmt01.Bounded 5 := by decide

/-- **Consistency**: no term `t` has the type `∀ P : Prop, P` in the context `propext, choice` (`choice` at `Type`), by
a derivation with the sorts `Sort 0`, `Sort 1`, `Sort 2` (`Der.Bounded 5`). -/
theorem consistent_propext_choice {t : Tm 2}
    (d : TypeTheory.Der ctxPropextChoice t t falseN) (hd : d.Bounded 5) : False := by
  have hd1 : (TypeTheory.Der.appDF 1 0 (.sortDF 0) (.var fz 1 (.sortDF 0)) d derStmt01).Bounded 5 := by
    show 1 + 2 < 5 ∧ 0 + 2 < 5 ∧ 0 + 2 < 5 ∧ (1 + 2 < 5 ∧ 0 + 2 < 5) ∧ d.Bounded 5 ∧ derStmt01.Bounded 5
    exact ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩, hd, derStmt01_bounded⟩
  obtain ⟨_, h⟩ := pi02_of_propext_choice
    (e := .app 1 0 (.sort 0) (.var fz) t stmt01) (a := .zero) (b := .succ .zero)
    (.appDF 1 0 (.sortDF 0) (.var fz 1 (.sortDF 0)) d derStmt01) hd1 (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ => ⟨derNumP 0, derNumP_bounded 0⟩) (fun _ _ => ⟨derNumP 1, derNumP_bounded 1⟩) 0
  exact absurd h (by decide)

end Constructive
