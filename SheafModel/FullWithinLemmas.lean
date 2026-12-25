/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullWithin

/-!
# `Der.Within` is monotone in the number of universes and decidable

* `Der.Within.mono`: a derivation within `N` universes is within every `N' ≥ N`. So the derivations that the models
  with one universe interpret are interpreted by every model with more universes.
* `Der.decWithin`: `Der.Within N` is decidable (a check on the derivation).
-/

set_option autoImplicit false

namespace TypeTheory

/-- **Monotonicity**: a derivation within `N` universes is within `N'` universes for `N ≤ N'`. -/
theorem Der.Within.mono {N N' : Nat} (hN : N ≤ N') : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} →
    (d : Der Γ e₁ e₂ t) → d.Within N → d.Within N'
  | _, _, _, _, _, .var _ _ d, h => mono hN d h
  | _, _, _, _, _, .symm d, h => mono hN d h
  | _, _, _, _, _, .trans d₁ d₂, h => ⟨mono hN d₁ h.1, mono hN d₂ h.2⟩
  | _, _, _, _, _, .sortDF _, h => Nat.lt_of_lt_of_le h hN
  | _, _, _, _, _, .piDF _ _ dA dB₁ dB₂, h => ⟨mono hN dA h.1, mono hN dB₁ h.2.1, mono hN dB₂ h.2.2⟩
  | _, _, _, _, _, .lamDF _ _ dA dB₁ dB₂ db₁ db₂, h =>
      ⟨mono hN dA h.1, mono hN dB₁ h.2.1, mono hN dB₂ h.2.2.1, mono hN db₁ h.2.2.2.1, mono hN db₂ h.2.2.2.2⟩
  | _, _, _, _, _, .appDF _ _ dA dB df da, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN df h.2.2.1, mono hN da h.2.2.2⟩
  | _, _, _, _, _, .defeqDF _ dt d, h => ⟨mono hN dt h.1, mono hN d h.2⟩
  | _, _, _, _, _, .beta _ _ dA dB db da, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN db h.2.2.1, mono hN da h.2.2.2⟩
  | _, _, _, _, _, .eta _ _ dA dB df, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN df h.2.2⟩
  | _, _, _, _, _, .proofIrrel dp d₁ d₂, h => ⟨mono hN dp h.1, mono hN d₁ h.2.1, mono hN d₂ h.2.2⟩
  | _, _, _, _, _, .zeta _ _ dA dv dr db, h =>
      ⟨mono hN dA h.1, mono hN dv h.2.1, mono hN dr h.2.2.1, mono hN db h.2.2.2⟩
  | _, _, _, _, _, .eqDF _ dA da db, h => ⟨mono hN dA h.1, mono hN da h.2.1, mono hN db h.2.2⟩
  | _, _, _, _, _, .reflDF _ dA da, h => ⟨mono hN dA h.1, mono hN da h.2⟩
  | _, _, _, _, _, .eqRecDF _ _ dA da dC dr db dp, h =>
      ⟨mono hN dA h.1, mono hN da h.2.1, mono hN dC h.2.2.1, mono hN dr h.2.2.2.1, mono hN db h.2.2.2.2.1,
        mono hN dp h.2.2.2.2.2⟩
  | _, _, _, _, _, .eqIota _ _ dA da dC dr, h =>
      ⟨mono hN dA h.1, mono hN da h.2.1, mono hN dC h.2.2.1, mono hN dr h.2.2.2⟩
  | _, _, _, _, _, .sigDF _ _ dA dB₁ dB₂, h => ⟨mono hN dA h.1, mono hN dB₁ h.2.1, mono hN dB₂ h.2.2⟩
  | _, _, _, _, _, .pairDF _ _ dA dB da db, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN da h.2.2.1, mono hN db h.2.2.2⟩
  | _, _, _, _, _, .fstDF _ _ dA dB dp, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN dp h.2.2⟩
  | _, _, _, _, _, .sndDF _ _ dA dB dp, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN dp h.2.2⟩
  | _, _, _, _, _, .fstBeta _ _ dA dB da db, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN da h.2.2.1, mono hN db h.2.2.2⟩
  | _, _, _, _, _, .sndBeta _ _ dA dB da db, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN da h.2.2.1, mono hN db h.2.2.2⟩
  | _, _, _, _, _, .sigEta _ _ dA dB dp, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN dp h.2.2⟩
  | _, _, _, _, _, .quotDF _ dA dr, h =>
      ⟨Nat.lt_of_lt_of_le h.1 hN, mono hN dA h.2.1, mono hN dr h.2.2⟩
  | _, _, _, _, _, .quotMkDF _ dA dr da, h =>
      ⟨Nat.lt_of_lt_of_le h.1 hN, mono hN dA h.2.1, mono hN dr h.2.2.1, mono hN da h.2.2.2⟩
  | _, _, _, _, _, .quotSoundDF _ dA dr da db dp, h =>
      ⟨Nat.lt_of_lt_of_le h.1 hN, mono hN dA h.2.1, mono hN dr h.2.2.1, mono hN da h.2.2.2.1,
        mono hN db h.2.2.2.2.1, mono hN dp h.2.2.2.2.2⟩
  | _, _, _, _, _, .quotLiftDF _ _ dA dr dB df dh dq, h =>
      ⟨Nat.lt_of_lt_of_le h.1 hN, mono hN dA h.2.1, mono hN dr h.2.2.1, mono hN dB h.2.2.2.1,
        mono hN df h.2.2.2.2.1, mono hN dh h.2.2.2.2.2.1, mono hN dq h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .quotIndDF _ dA dr dβ dh dq, h =>
      ⟨Nat.lt_of_lt_of_le h.1 hN, mono hN dA h.2.1, mono hN dr h.2.2.1, mono hN dβ h.2.2.2.1,
        mono hN dh h.2.2.2.2.1, mono hN dq h.2.2.2.2.2⟩
  | _, _, _, _, _, .quotLiftIota _ _ dA dr dB df dh da, h =>
      ⟨Nat.lt_of_lt_of_le h.1 hN, mono hN dA h.2.1, mono hN dr h.2.2.1, mono hN dB h.2.2.2.1,
        mono hN df h.2.2.2.2.1, mono hN dh h.2.2.2.2.2.1, mono hN da h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .natDF, _ => trivial
  | _, _, _, _, _, .zeroDF, _ => trivial
  | _, _, _, _, _, .succDF d, h => mono hN d h
  | _, _, _, _, _, .recDF _ dC dz ds de, h =>
      ⟨mono hN dC h.1, mono hN dz h.2.1, mono hN ds h.2.2.1, mono hN de h.2.2.2⟩
  | _, _, _, _, _, .iotaZero _ dC dz ds, h => ⟨mono hN dC h.1, mono hN dz h.2.1, mono hN ds h.2.2⟩
  | _, _, _, _, _, .iotaSucc _ dC dz ds de, h =>
      ⟨mono hN dC h.1, mono hN dz h.2.1, mono hN ds h.2.2.1, mono hN de h.2.2.2⟩
  | _, _, _, _, _, .sumDF _ _ dA dB, h => ⟨mono hN dA h.1, mono hN dB h.2⟩
  | _, _, _, _, _, .inlDF _ _ dA dB da, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN da h.2.2⟩
  | _, _, _, _, _, .inrDF _ _ dA dB db, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN db h.2.2⟩
  | _, _, _, _, _, .sumRecDF _ _ _ dA dB dC dc₁ dc₂ de, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN dC h.2.2.1, mono hN dc₁ h.2.2.2.1,
        mono hN dc₂ h.2.2.2.2.1, mono hN de h.2.2.2.2.2⟩
  | _, _, _, _, _, .iotaInl _ _ _ dA dB dC dc₁ dc₂ da, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN dC h.2.2.1, mono hN dc₁ h.2.2.2.1,
        mono hN dc₂ h.2.2.2.2.1, mono hN da h.2.2.2.2.2⟩
  | _, _, _, _, _, .iotaInr _ _ _ dA dB dC dc₁ dc₂ db, h =>
      ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN dC h.2.2.1, mono hN dc₁ h.2.2.2.1,
        mono hN dc₂ h.2.2.2.2.1, mono hN db h.2.2.2.2.2⟩
  | _, _, _, _, _, .unitDF _ _, _ => trivial
  | _, _, _, _, _, .starDF _ _, _ => trivial
  | _, _, _, _, _, .unitEta _ _ d, h => mono hN d h
  | _, _, _, _, _, .appAnn _ _ dA dB d, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN d h.2.2⟩
  | _, _, _, _, _, .lamAnn _ _ dA dB d, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN d h.2.2⟩
  | _, _, _, _, _, .sumRecAnn _ _ dA dB d, h => ⟨mono hN dA h.1, mono hN dB h.2.1, mono hN d h.2.2⟩
  | _, _, _, _, _, .annCoh _ _ _ dx dy, h => ⟨mono hN dx h.1, mono hN dy h.2⟩
  | _, _, _, _, _, .annCohSig _ _ _ dx dy, h => ⟨mono hN dx h.1, mono hN dy h.2⟩
  | _, _, _, _, _, .annCohQ _ _ _ dx dy, h => ⟨mono hN dx h.1, mono hN dy h.2⟩
  | _, _, _, _, _, .wkDF _ dA d, h => ⟨mono hN dA h.1, mono hN d h.2⟩
  | _, _, _, _, _, .instDF da d, h =>
      ⟨fun l e => Nat.lt_of_lt_of_le (h.1 l e) hN, mono hN da h.2.1, mono hN d h.2.2⟩
  | _, _, _, _, _, .ctxConv _ dA d, h => ⟨mono hN dA h.1, mono hN d h.2⟩
  | _, _, _, _, _, .substDF _ dσ d, h =>
      ⟨fun i l e => Nat.lt_of_lt_of_le (h.1 i l e) hN, fun i => mono hN (dσ i) (h.2.1 i), mono hN d h.2.2⟩

/-- A term is a sort of a level below `N`, or not a sort: decidable. -/
def Tm.decSortBelow (N : Nat) {n : Nat} (A : Tm n) : Decidable (∀ l, A = .sort l → l < N) := by
  cases A
  case sort l =>
    exact match Nat.decLt l N with
      | isTrue h => isTrue (fun l' e => by cases e; exact h)
      | isFalse h => isFalse (fun H => h (H l rfl))
  all_goals exact isTrue (fun _ e => nomatch e)

/-- A statement about all elements of `Fin n` is decidable when it is so at each of them. -/
def decForallFin : {n : Nat} → {P : Fin n → Prop} → (∀ i, Decidable (P i)) → Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => i.elim0)
  | n + 1, P, dec =>
    match dec ⟨0, Nat.succ_pos n⟩,
        decForallFin (P := fun i : Fin n => P i.succ) (fun i => dec i.succ) with
    | isTrue h0, isTrue hs => isTrue (fun i => by
        cases i with
        | mk k hk =>
          cases k with
          | zero => exact h0
          | succ k => exact hs ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    | isFalse h0, _ => isFalse (fun H => h0 (H _))
    | _, isFalse hs => isFalse (fun H => hs (fun i => H i.succ))

/-- A conjunction of two decidable statements is decidable. -/
def decAnd {p q : Prop} (a : Decidable p) (b : Decidable q) : Decidable (p ∧ q) := @instDecidableAnd _ _ a b

@[inherit_doc] local infixr:35 " ⊓ " => decAnd

/-- **`Der.Within` is decidable** (a check on the derivation). -/
def Der.decWithin (N : Nat) : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} → (d : Der Γ e₁ e₂ t) →
    Decidable (d.Within N)
  | _, _, _, _, _, .var _ _ d => d.decWithin N
  | _, _, _, _, _, .symm d => d.decWithin N
  | _, _, _, _, _, .trans d₁ d₂ => d₁.decWithin N ⊓ d₂.decWithin N
  | _, _, _, _, _, .sortDF l => Nat.decLt l N
  | _, _, _, _, _, .piDF _ _ dA dB₁ dB₂ => dA.decWithin N ⊓ dB₁.decWithin N ⊓ dB₂.decWithin N
  | _, _, _, _, _, .lamDF _ _ dA dB₁ dB₂ db₁ db₂ =>
      dA.decWithin N ⊓ dB₁.decWithin N ⊓ dB₂.decWithin N ⊓ db₁.decWithin N ⊓ db₂.decWithin N
  | _, _, _, _, _, .appDF _ _ dA dB df da => dA.decWithin N ⊓ dB.decWithin N ⊓ df.decWithin N ⊓ da.decWithin N
  | _, _, _, _, _, .defeqDF _ dt d => dt.decWithin N ⊓ d.decWithin N
  | _, _, _, _, _, .beta _ _ dA dB db da => dA.decWithin N ⊓ dB.decWithin N ⊓ db.decWithin N ⊓ da.decWithin N
  | _, _, _, _, _, .eta _ _ dA dB df => dA.decWithin N ⊓ dB.decWithin N ⊓ df.decWithin N
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ => dp.decWithin N ⊓ d₁.decWithin N ⊓ d₂.decWithin N
  | _, _, _, _, _, .zeta _ _ dA dv dr db => dA.decWithin N ⊓ dv.decWithin N ⊓ dr.decWithin N ⊓ db.decWithin N
  | _, _, _, _, _, .eqDF _ dA da db => dA.decWithin N ⊓ da.decWithin N ⊓ db.decWithin N
  | _, _, _, _, _, .reflDF _ dA da => dA.decWithin N ⊓ da.decWithin N
  | _, _, _, _, _, .eqRecDF _ _ dA da dC dr db dp =>
      dA.decWithin N ⊓ da.decWithin N ⊓ dC.decWithin N ⊓ dr.decWithin N ⊓ db.decWithin N ⊓ dp.decWithin N
  | _, _, _, _, _, .eqIota _ _ dA da dC dr => dA.decWithin N ⊓ da.decWithin N ⊓ dC.decWithin N ⊓ dr.decWithin N
  | _, _, _, _, _, .sigDF _ _ dA dB₁ dB₂ => dA.decWithin N ⊓ dB₁.decWithin N ⊓ dB₂.decWithin N
  | _, _, _, _, _, .pairDF _ _ dA dB da db => dA.decWithin N ⊓ dB.decWithin N ⊓ da.decWithin N ⊓ db.decWithin N
  | _, _, _, _, _, .fstDF _ _ dA dB dp => dA.decWithin N ⊓ dB.decWithin N ⊓ dp.decWithin N
  | _, _, _, _, _, .sndDF _ _ dA dB dp => dA.decWithin N ⊓ dB.decWithin N ⊓ dp.decWithin N
  | _, _, _, _, _, .fstBeta _ _ dA dB da db => dA.decWithin N ⊓ dB.decWithin N ⊓ da.decWithin N ⊓ db.decWithin N
  | _, _, _, _, _, .sndBeta _ _ dA dB da db => dA.decWithin N ⊓ dB.decWithin N ⊓ da.decWithin N ⊓ db.decWithin N
  | _, _, _, _, _, .sigEta _ _ dA dB dp => dA.decWithin N ⊓ dB.decWithin N ⊓ dp.decWithin N
  | _, _, _, _, _, .quotDF _ dA dr => Nat.decLt 0 N ⊓ dA.decWithin N ⊓ dr.decWithin N
  | _, _, _, _, _, .quotMkDF _ dA dr da => Nat.decLt 0 N ⊓ dA.decWithin N ⊓ dr.decWithin N ⊓ da.decWithin N
  | _, _, _, _, _, .quotSoundDF _ dA dr da db dp =>
      Nat.decLt 0 N ⊓ dA.decWithin N ⊓ dr.decWithin N ⊓ da.decWithin N ⊓ db.decWithin N ⊓ dp.decWithin N
  | _, _, _, _, _, .quotLiftDF _ _ dA dr dB df dh dq =>
      Nat.decLt 0 N ⊓ dA.decWithin N ⊓ dr.decWithin N ⊓ dB.decWithin N ⊓ df.decWithin N ⊓ dh.decWithin N ⊓
        dq.decWithin N
  | _, _, _, _, _, .quotIndDF _ dA dr dβ dh dq =>
      Nat.decLt 0 N ⊓ dA.decWithin N ⊓ dr.decWithin N ⊓ dβ.decWithin N ⊓ dh.decWithin N ⊓ dq.decWithin N
  | _, _, _, _, _, .quotLiftIota _ _ dA dr dB df dh da =>
      Nat.decLt 0 N ⊓ dA.decWithin N ⊓ dr.decWithin N ⊓ dB.decWithin N ⊓ df.decWithin N ⊓ dh.decWithin N ⊓
        da.decWithin N
  | _, _, _, _, _, .natDF => isTrue trivial
  | _, _, _, _, _, .zeroDF => isTrue trivial
  | _, _, _, _, _, .succDF d => d.decWithin N
  | _, _, _, _, _, .recDF _ dC dz ds de => dC.decWithin N ⊓ dz.decWithin N ⊓ ds.decWithin N ⊓ de.decWithin N
  | _, _, _, _, _, .iotaZero _ dC dz ds => dC.decWithin N ⊓ dz.decWithin N ⊓ ds.decWithin N
  | _, _, _, _, _, .iotaSucc _ dC dz ds de => dC.decWithin N ⊓ dz.decWithin N ⊓ ds.decWithin N ⊓ de.decWithin N
  | _, _, _, _, _, .sumDF _ _ dA dB => dA.decWithin N ⊓ dB.decWithin N
  | _, _, _, _, _, .inlDF _ _ dA dB da => dA.decWithin N ⊓ dB.decWithin N ⊓ da.decWithin N
  | _, _, _, _, _, .inrDF _ _ dA dB db => dA.decWithin N ⊓ dB.decWithin N ⊓ db.decWithin N
  | _, _, _, _, _, .sumRecDF _ _ _ dA dB dC dc₁ dc₂ de =>
      dA.decWithin N ⊓ dB.decWithin N ⊓ dC.decWithin N ⊓ dc₁.decWithin N ⊓ dc₂.decWithin N ⊓ de.decWithin N
  | _, _, _, _, _, .iotaInl _ _ _ dA dB dC dc₁ dc₂ da =>
      dA.decWithin N ⊓ dB.decWithin N ⊓ dC.decWithin N ⊓ dc₁.decWithin N ⊓ dc₂.decWithin N ⊓ da.decWithin N
  | _, _, _, _, _, .iotaInr _ _ _ dA dB dC dc₁ dc₂ db =>
      dA.decWithin N ⊓ dB.decWithin N ⊓ dC.decWithin N ⊓ dc₁.decWithin N ⊓ dc₂.decWithin N ⊓ db.decWithin N
  | _, _, _, _, _, .unitDF _ _ => isTrue trivial
  | _, _, _, _, _, .starDF _ _ => isTrue trivial
  | _, _, _, _, _, .unitEta _ _ d => d.decWithin N
  | _, _, _, _, _, .appAnn _ _ dA dB d => dA.decWithin N ⊓ dB.decWithin N ⊓ d.decWithin N
  | _, _, _, _, _, .lamAnn _ _ dA dB d => dA.decWithin N ⊓ dB.decWithin N ⊓ d.decWithin N
  | _, _, _, _, _, .sumRecAnn _ _ dA dB d => dA.decWithin N ⊓ dB.decWithin N ⊓ d.decWithin N
  | _, _, _, _, _, .annCoh _ _ _ dx dy => dx.decWithin N ⊓ dy.decWithin N
  | _, _, _, _, _, .annCohSig _ _ _ dx dy => dx.decWithin N ⊓ dy.decWithin N
  | _, _, _, _, _, .annCohQ _ _ _ dx dy => dx.decWithin N ⊓ dy.decWithin N
  | _, _, _, _, _, .wkDF _ dA d => dA.decWithin N ⊓ d.decWithin N
  | _, _, _, _, _, .instDF (A := A) da d => A.decSortBelow N ⊓ da.decWithin N ⊓ d.decWithin N
  | _, _, _, _, _, .ctxConv _ dA d => dA.decWithin N ⊓ d.decWithin N
  | _, _, _, _, _, .substDF (Γ := Γ) σ dσ d =>
      decForallFin (fun i => ((Γ.get i).subst σ).decSortBelow N) ⊓ decForallFin (fun i => (dσ i).decWithin N) ⊓
        d.decWithin N

/-- The instance: `decide` checks that a derivation is within `N` universes. -/
instance {N n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) : Decidable (d.Within N) := d.decWithin N

end TypeTheory
