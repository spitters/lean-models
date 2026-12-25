/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Conservativity.Collection

/-!
# Any number of universes, from Collection

A universe level is not a term of Lean, so there is no theorem that quantifies over the number `k` of universes
with Collection at `k` universes as its premise. For each numeral `k ≥ 2` the term
`friedman_stages% k h₀ … hₖ₋₁` is a proof of `StagesAtFriedman k` from `hⱼ : SetCollection.{i + j}`; it applies
`closedStages_succ_set` `k - 1` times. `pi02_of_stages` then gives the theorem for `k` universes.

* `pi02_of_collection_five`: the instance for five universes.
-/

set_option linter.concreteInstances false

namespace Constructive

open Lean Constructible.Modal Constructive.Universes Truth

/-- `friedman_stages% k h₀ … hₖ₋₁ : StagesAtFriedman.{i + k - 1} k`, for a numeral `k ≥ 2` and
`hⱼ : SetCollection.{i + j}`, where the universe variable is named `i`. -/
syntax "friedman_stages% " num ident ident* : term
macro_rules
  | `(friedman_stages% $k:num $h₀:ident $hs:ident*) => do
    let n := k.getNat
    unless hs.size + 1 == n && n ≥ 2 do Macro.throwError "one hypothesis for each universe"
    let i := mkIdent `i
    let A := mkIdent `A
    let up (m : Nat) : MacroM (TSyntax `level) := do
      let mut l ← `(level| $i:ident)
      for _ in [0:m] do l ← `(level| $l + 1)
      return l
    let top ← up n
    let mut t ← `(@closedStages_one_set.{$i, $top} (Truth.friedman $A) (@completionUC (Truth.friedman $A)) $h₀)
    for j in [1:n] do
      let l ← up (j - 1)
      let h := hs[j-1]!
      let m : Term := quote j
      t ← `(@closedStages_succ_set.{$l, $top} (Truth.friedman $A) (@completionUC (Truth.friedman $A)) $h (@LowUC.mk (Truth.friedman $A) (@completionUC (Truth.friedman $A))) $m $t)
    `(fun $A:ident => $t)

universe i

/-- **Five universes, from Collection for sets at five universes.** The derivations can use `choice` at `Prop`, `Type`,
`Type 1` and `Type 2`. -/
theorem pi02_of_collection_five (h₀ : SetCollection.{i}) (h₁ : SetCollection.{i + 1})
    (h₂ : SetCollection.{i + 2}) (h₃ : SetCollection.{i + 3}) (h₄ : SetCollection.{i + 4}) :
    Pi02Conservative 5 (IsAxiom 5) :=
  pi02_of_stages (Nat.succ_pos 4) (friedman_stages% 5 h₀ h₁ h₂ h₃ h₄)

end Constructive
