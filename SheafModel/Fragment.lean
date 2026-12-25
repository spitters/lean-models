/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.KripkeCore

/-!
# A fragment of the type theory

`Der.InFragment N d` says that the derivation `d` uses only the rules of a fragment: variables, sorts and conversion, `Π`,
`λ` and application into `Prop` with β and η, `let`, proof irrelevance, equality with its recursor, the natural numbers with
their recursor into every level, sums and the unit type of level `1`, and the changes of annotations; every level `l` of a
rule satisfies `l + 2 < N`. The fragment has no `Σ`, no quotients and no `Π` into a level above `Prop`. It contains
first-order arithmetic and quantification over propositions and over types.
-/

set_option autoImplicit false

namespace SheafModel

universe v w

open TypeTheory Sheaf

variable {K : BasePreorder.{v}}

/-! ## The fragment -/

/-- **The fragment of the core with levels below `N`**: the rules for variables, sorts, `Π`, `λ`
and application into `Prop` (`l₂ = 0`), conversion, `β`, `η`, `let`, proof irrelevance, equality with its
eliminator, the natural numbers with their recursor, and sums and unit types of level `1`, with every level `l`
written in a rule satisfying `l + 2 < N`. -/
def Der.InFragment (N : Nat) : {m : Nat} → {Γ : Ctx m} → {e₁ e₂ t : Tm m} → Der Γ e₁ e₂ t → Prop
  | _, _, _, _, _, .var _ l d => l + 2 < N ∧ Der.InFragment N d
  | _, _, _, _, _, .symm d => Der.InFragment N d
  | _, _, _, _, _, .trans d₁ d₂ => Der.InFragment N d₁ ∧ Der.InFragment N d₂
  | _, _, _, _, _, .sortDF l => l + 2 < N
  | _, _, _, _, _, .piDF l₁ l₂ dA dB₁ dB₂ =>
      l₂ = 0 ∧ l₁ + 2 < N ∧ 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB₁ ∧ Der.InFragment N dB₂
  | _, _, _, _, _, .lamDF l₁ l₂ dA dB₁ dB₂ db₁ db₂ =>
      l₂ = 0 ∧ l₁ + 2 < N ∧ 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB₁ ∧ Der.InFragment N dB₂ ∧
        Der.InFragment N db₁ ∧ Der.InFragment N db₂
  | _, _, _, _, _, .appDF l₁ l₂ dA dB df da =>
      l₂ = 0 ∧ l₁ + 2 < N ∧ 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N df ∧
        Der.InFragment N da
  | _, _, _, _, _, .defeqDF l dt d => l + 2 < N ∧ Der.InFragment N dt ∧ Der.InFragment N d
  | _, _, _, _, _, .beta l₁ l₂ dA dB db da =>
      l₂ = 0 ∧ l₁ + 2 < N ∧ 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N db ∧
        Der.InFragment N da
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ => 2 < N ∧ Der.InFragment N dp ∧ Der.InFragment N d₁ ∧ Der.InFragment N d₂
  | _, _, _, _, _, .eta l₁ l₂ dA dB df =>
      l₂ = 0 ∧ l₁ + 2 < N ∧ 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N df
  | _, _, _, _, _, .zeta l₁ l₂ dA dv dr db => l₁ + 2 < N ∧ l₂ + 2 < N ∧ Der.InFragment N dA ∧
      Der.InFragment N dv ∧ Der.InFragment N dr ∧ Der.InFragment N db
  | _, _, _, _, _, .eqDF l dA da db => l + 2 < N ∧ 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N da ∧
      Der.InFragment N db
  | _, _, _, _, _, .reflDF l dA da => l + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N da
  | _, _, _, _, _, .eqRecDF l₁ l dA da dC dr db dp => l₁ + 2 < N ∧ l + 2 < N ∧ 2 < N ∧
      Der.InFragment N dA ∧ Der.InFragment N da ∧ Der.InFragment N dC ∧ Der.InFragment N dr ∧ Der.InFragment N db ∧
        Der.InFragment N dp
  | _, _, _, _, _, .eqIota l₁ l dA da dC dr => l₁ + 2 < N ∧ l + 2 < N ∧ 2 < N ∧
      Der.InFragment N dA ∧ Der.InFragment N da ∧ Der.InFragment N dC ∧ Der.InFragment N dr
  | _, _, _, _, _, .sigDF _ _ _ _ _ => False
  | _, _, _, _, _, .pairDF _ _ _ _ _ _ => False
  | _, _, _, _, _, .fstDF _ _ _ _ _ => False
  | _, _, _, _, _, .sndDF _ _ _ _ _ => False
  | _, _, _, _, _, .fstBeta _ _ _ _ _ _ => False
  | _, _, _, _, _, .sndBeta _ _ _ _ _ _ => False
  | _, _, _, _, _, .sigEta _ _ _ _ _ => False
  | _, _, _, _, _, .quotDF _ _ _ => False
  | _, _, _, _, _, .quotMkDF _ _ _ _ => False
  | _, _, _, _, _, .quotSoundDF _ _ _ _ _ _ => False
  | _, _, _, _, _, .quotLiftDF _ _ _ _ _ _ _ _ => False
  | _, _, _, _, _, .quotIndDF _ _ _ _ _ _ => False
  | _, _, _, _, _, .sumDF l _ dA dB =>
      l = 1 ∧ 1 + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB
  | _, _, _, _, _, .inlDF l _ dA dB da =>
      l = 1 ∧ 1 + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N da
  | _, _, _, _, _, .inrDF l _ dA dB db =>
      l = 1 ∧ 1 + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N db
  | _, _, _, _, _, .sumRecDF l l' _ dA dB dC dc₁ dc₂ de =>
      l = 1 ∧ 1 + 2 < N ∧ l' + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧
      Der.InFragment N dC ∧ Der.InFragment N dc₁ ∧ Der.InFragment N dc₂ ∧ Der.InFragment N de
  | _, _, _, _, _, .iotaInl l l' _ dA dB dC dc₁ dc₂ da =>
      l = 1 ∧ 1 + 2 < N ∧ l' + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧
      Der.InFragment N dC ∧ Der.InFragment N dc₁ ∧ Der.InFragment N dc₂ ∧ Der.InFragment N da
  | _, _, _, _, _, .iotaInr l l' _ dA dB dC dc₁ dc₂ db =>
      l = 1 ∧ 1 + 2 < N ∧ l' + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧
      Der.InFragment N dC ∧ Der.InFragment N dc₁ ∧ Der.InFragment N dc₂ ∧ Der.InFragment N db
  | _, _, _, _, _, .unitDF l _ =>
      l = 1 ∧ 1 + 2 < N
  | _, _, _, _, _, .starDF l _ =>
      l = 1 ∧ 1 + 2 < N
  | _, _, _, _, _, .unitEta l _ d =>
      l = 1 ∧ 1 + 2 < N ∧ Der.InFragment N d
  | _, _, _, _, _, .appAnn l₁ l₂ dA dB d =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N d
  | _, _, _, _, _, .lamAnn l₁ l₂ dA dB d =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N d
  | _, _, _, _, _, .sumRecAnn l l' dA dB d =>
      l + 2 < N ∧ l' + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N dB ∧ Der.InFragment N d
  | _, _, _, _, _, .annCoh _ _ _ dx dy => Der.InFragment N dx ∧ Der.InFragment N dy
  | _, _, _, _, _, .annCohSig _ _ _ dx dy => Der.InFragment N dx ∧ Der.InFragment N dy
  | _, _, _, _, _, .annCohQ _ _ _ dx dy => Der.InFragment N dx ∧ Der.InFragment N dy
  | _, _, _, _, _, .wkDF l dA d => l + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N d
  | _, _, _, _, _, .instDF da d => Der.InFragment N da ∧ Der.InFragment N d
  | _, _, _, _, _, .ctxConv l dA d => l + 2 < N ∧ Der.InFragment N dA ∧ Der.InFragment N d
  | _, _, _, _, _, .substDF _ dσ d => (∀ i, Der.InFragment N (dσ i)) ∧ Der.InFragment N d
  | _, _, _, _, _, .quotLiftIota _ _ _ _ _ _ _ _ => False
  | _, _, _, _, _, .natDF => 1 + 2 < N
  | _, _, _, _, _, .zeroDF => 1 + 2 < N
  | _, _, _, _, _, .succDF d => 1 + 2 < N ∧ Der.InFragment N d
  | _, _, _, _, _, .recDF l dC dz ds de => 1 + 2 < N ∧ l + 2 < N ∧ Der.InFragment N dC ∧
      Der.InFragment N dz ∧ Der.InFragment N ds ∧ Der.InFragment N de
  | _, _, _, _, _, .iotaZero l dC dz ds => 1 + 2 < N ∧ l + 2 < N ∧ Der.InFragment N dC ∧
      Der.InFragment N dz ∧ Der.InFragment N ds
  | _, _, _, _, _, .iotaSucc l dC dz ds de => 1 + 2 < N ∧ l + 2 < N ∧ Der.InFragment N dC ∧
      Der.InFragment N dz ∧ Der.InFragment N ds ∧ Der.InFragment N de


end SheafModel
