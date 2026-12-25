/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.TypeTheory.Syntax

/-!
# The derivations that a model with `N` universes interprets

`Der.Within N d` names what a derivation asks of a full model with `N` universes, rule by rule:

* `sortDF l` asks `l < N`: the sort `Sort l` is a type of the model when the universe of level `l` exists. No other
  formation rule bounds a level: a judgement `Γ ⊢ A : Sort l` is a judgement of types at every level `l`.
* `instDF` and `substDF` ask that a type of a substituted variable that is a sort `Sort l` has `l < N`: a valuation
  holds elements, and a type is an element only of a universe that exists.
* The six rules of quotients ask `0 < N`: the relation of a quotient is a term of the type `A → A → Sort 0`, which is
  a type of the model when the universe of propositions exists.

No rule is excluded. Sums and unit types ask nothing: the class has these types from level `1`, and `1 ≤ l` is a premise
of the rules of `Der`. So every condition holds for `N` large enough: every derivation is within some number of universes
(`Der.within_some` in `SheafModel/FullWithinSome.lean`).
-/

set_option autoImplicit false

namespace TypeTheory

/-- **The derivation is within a model with `N` universes.** -/
def Der.Within (N : Nat) : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} → Der Γ e₁ e₂ t → Prop
  | _, _, _, _, _, .var _ _ d => d.Within N
  | _, _, _, _, _, .symm d => d.Within N
  | _, _, _, _, _, .trans d₁ d₂ => d₁.Within N ∧ d₂.Within N
  | _, _, _, _, _, .sortDF l => l < N
  | _, _, _, _, _, .piDF _ _ dA dB₁ dB₂ => dA.Within N ∧ dB₁.Within N ∧ dB₂.Within N
  | _, _, _, _, _, .lamDF _ _ dA dB₁ dB₂ db₁ db₂ =>
      dA.Within N ∧ dB₁.Within N ∧ dB₂.Within N ∧ db₁.Within N ∧ db₂.Within N
  | _, _, _, _, _, .appDF _ _ dA dB df da => dA.Within N ∧ dB.Within N ∧ df.Within N ∧ da.Within N
  | _, _, _, _, _, .defeqDF _ dt d => dt.Within N ∧ d.Within N
  | _, _, _, _, _, .beta _ _ dA dB db da => dA.Within N ∧ dB.Within N ∧ db.Within N ∧ da.Within N
  | _, _, _, _, _, .eta _ _ dA dB df => dA.Within N ∧ dB.Within N ∧ df.Within N
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ => dp.Within N ∧ d₁.Within N ∧ d₂.Within N
  | _, _, _, _, _, .zeta _ _ dA dv dr db => dA.Within N ∧ dv.Within N ∧ dr.Within N ∧ db.Within N
  | _, _, _, _, _, .eqDF _ dA da db => dA.Within N ∧ da.Within N ∧ db.Within N
  | _, _, _, _, _, .reflDF _ dA da => dA.Within N ∧ da.Within N
  | _, _, _, _, _, .eqRecDF _ _ dA da dC dr db dp =>
      dA.Within N ∧ da.Within N ∧ dC.Within N ∧ dr.Within N ∧ db.Within N ∧ dp.Within N
  | _, _, _, _, _, .eqIota _ _ dA da dC dr => dA.Within N ∧ da.Within N ∧ dC.Within N ∧ dr.Within N
  | _, _, _, _, _, .sigDF _ _ dA dB₁ dB₂ => dA.Within N ∧ dB₁.Within N ∧ dB₂.Within N
  | _, _, _, _, _, .pairDF _ _ dA dB da db => dA.Within N ∧ dB.Within N ∧ da.Within N ∧ db.Within N
  | _, _, _, _, _, .fstDF _ _ dA dB dp => dA.Within N ∧ dB.Within N ∧ dp.Within N
  | _, _, _, _, _, .sndDF _ _ dA dB dp => dA.Within N ∧ dB.Within N ∧ dp.Within N
  | _, _, _, _, _, .fstBeta _ _ dA dB da db => dA.Within N ∧ dB.Within N ∧ da.Within N ∧ db.Within N
  | _, _, _, _, _, .sndBeta _ _ dA dB da db => dA.Within N ∧ dB.Within N ∧ da.Within N ∧ db.Within N
  | _, _, _, _, _, .sigEta _ _ dA dB dp => dA.Within N ∧ dB.Within N ∧ dp.Within N
  | _, _, _, _, _, .quotDF _ dA dr => 0 < N ∧ dA.Within N ∧ dr.Within N
  | _, _, _, _, _, .quotMkDF _ dA dr da => 0 < N ∧ dA.Within N ∧ dr.Within N ∧ da.Within N
  | _, _, _, _, _, .quotSoundDF _ dA dr da db dp =>
      0 < N ∧ dA.Within N ∧ dr.Within N ∧ da.Within N ∧ db.Within N ∧ dp.Within N
  | _, _, _, _, _, .quotLiftDF _ _ dA dr dB df dh dq =>
      0 < N ∧ dA.Within N ∧ dr.Within N ∧ dB.Within N ∧ df.Within N ∧ dh.Within N ∧ dq.Within N
  | _, _, _, _, _, .quotIndDF _ dA dr dβ dh dq =>
      0 < N ∧ dA.Within N ∧ dr.Within N ∧ dβ.Within N ∧ dh.Within N ∧ dq.Within N
  | _, _, _, _, _, .quotLiftIota _ _ dA dr dB df dh da =>
      0 < N ∧ dA.Within N ∧ dr.Within N ∧ dB.Within N ∧ df.Within N ∧ dh.Within N ∧ da.Within N
  | _, _, _, _, _, .natDF => True
  | _, _, _, _, _, .zeroDF => True
  | _, _, _, _, _, .succDF d => d.Within N
  | _, _, _, _, _, .recDF _ dC dz ds de => dC.Within N ∧ dz.Within N ∧ ds.Within N ∧ de.Within N
  | _, _, _, _, _, .iotaZero _ dC dz ds => dC.Within N ∧ dz.Within N ∧ ds.Within N
  | _, _, _, _, _, .iotaSucc _ dC dz ds de => dC.Within N ∧ dz.Within N ∧ ds.Within N ∧ de.Within N
  | _, _, _, _, _, .sumDF _ _ dA dB => dA.Within N ∧ dB.Within N
  | _, _, _, _, _, .inlDF _ _ dA dB da => dA.Within N ∧ dB.Within N ∧ da.Within N
  | _, _, _, _, _, .inrDF _ _ dA dB db => dA.Within N ∧ dB.Within N ∧ db.Within N
  | _, _, _, _, _, .sumRecDF _ _ _ dA dB dC dc₁ dc₂ de =>
      dA.Within N ∧ dB.Within N ∧ dC.Within N ∧ dc₁.Within N ∧ dc₂.Within N ∧ de.Within N
  | _, _, _, _, _, .iotaInl _ _ _ dA dB dC dc₁ dc₂ da =>
      dA.Within N ∧ dB.Within N ∧ dC.Within N ∧ dc₁.Within N ∧ dc₂.Within N ∧ da.Within N
  | _, _, _, _, _, .iotaInr _ _ _ dA dB dC dc₁ dc₂ db =>
      dA.Within N ∧ dB.Within N ∧ dC.Within N ∧ dc₁.Within N ∧ dc₂.Within N ∧ db.Within N
  | _, _, _, _, _, .unitDF _ _ => True
  | _, _, _, _, _, .starDF _ _ => True
  | _, _, _, _, _, .unitEta _ _ d => d.Within N
  | _, _, _, _, _, .appAnn _ _ dA dB d => dA.Within N ∧ dB.Within N ∧ d.Within N
  | _, _, _, _, _, .lamAnn _ _ dA dB d => dA.Within N ∧ dB.Within N ∧ d.Within N
  | _, _, _, _, _, .sumRecAnn _ _ dA dB d => dA.Within N ∧ dB.Within N ∧ d.Within N
  | _, _, _, _, _, .annCoh _ _ _ dx dy => dx.Within N ∧ dy.Within N
  | _, _, _, _, _, .annCohSig _ _ _ dx dy => dx.Within N ∧ dy.Within N
  | _, _, _, _, _, .annCohQ _ _ _ dx dy => dx.Within N ∧ dy.Within N
  | _, _, _, _, _, .wkDF _ dA d => dA.Within N ∧ d.Within N
  | _, _, _, _, _, .instDF (A := A) da d => (∀ l, A = .sort l → l < N) ∧ da.Within N ∧ d.Within N
  | _, _, _, _, _, .ctxConv _ dA d => dA.Within N ∧ d.Within N
  | _, _, _, _, _, .substDF (Γ := Γ) σ dσ d =>
      (∀ i l, (Γ.get i).subst σ = .sort l → l < N) ∧ (∀ i, (dσ i).Within N) ∧ d.Within N

end TypeTheory
