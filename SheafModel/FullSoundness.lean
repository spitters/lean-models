/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullWithin
import SheafModel.FullRulesStruct
import SheafModel.FullRulesPiEta
import SheafModel.FullRulesEq
import SheafModel.FullRulesSig
import SheafModel.FullRulesNat
import SheafModel.FullRulesSum
import SheafModel.FullRulesQuot
import SheafModel.FullRulesQuotLift

/-!
# Soundness of the type theory in every full model

`interp M d h` is the interpretation of a derivation `d` of `Γ ⊢ e₁ ≡ e₂ : t` in a full model `M` with `n` universes,
for `h : d.Within n`: by recursion on the derivation, one arm per rule of `Der`. The model is an arbitrary
`FullModelCore`, and the number `n` of universes is a variable; what a derivation asks of `n` is `Der.Within n`.

`soundness` is the propositional form: at every stage and valid valuation, the two sides of the judgement denote
related elements of a code that the type denotes, or, for a judgement of a sort, equal codes.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat}

/-- **The interpretation of a derivation in a full model**, by recursion on the derivation. -/
def interp (M : FullModelCore.{v, w} Goal K n) : {m : Nat} → {Γ : Ctx m} → {e₁ e₂ t : Tm m} →
    (d : Der Γ e₁ e₂ t) → d.Within n → Interp M Γ e₁ e₂ t
  | _, _, _, _, _, .var i _ _, _ => var i
  | _, _, _, _, _, .symm d, h => symm (interp M d h)
  | _, _, _, _, _, .trans d₁ d₂, h => trans (interp M d₁ h.1) (interp M d₂ h.2)
  | _, _, _, _, _, .sortDF l, h => sortDF l h
  | _, _, _, _, _, .piDF l₁ l₂ dA dB₁ _, h => piDF l₁ l₂ (interp M dA h.1) (interp M dB₁ h.2.1)
  | _, _, _, _, _, .lamDF l₁ l₂ dA dB₁ _ db₁ _, h =>
      lamDF l₁ l₂ (interp M dA h.1) (interp M dB₁ h.2.1) (interp M db₁ h.2.2.2.1)
  | _, _, _, _, _, .appDF l₁ l₂ dA dB df da, h =>
      appDF l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M df h.2.2.1) (interp M da h.2.2.2)
  | _, _, _, _, _, .defeqDF _ dt d, h => defeqDF (interp M dt h.1) (interp M d h.2)
  | _, _, _, _, _, .beta l₁ l₂ dA dB db da, h =>
      beta l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M db h.2.2.1) (interp M da h.2.2.2)
  | _, _, _, _, _, .eta l₁ l₂ dA dB df, h => eta l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M df h.2.2)
  | _, _, _, _, _, .proofIrrel dp d₁ d₂, h =>
      proofIrrel (interp M dp h.1) (interp M d₁ h.2.1) (interp M d₂ h.2.2)
  | _, _, _, _, _, .zeta _ _ dA dv dr db, h =>
      zeta (interp M dA h.1) (interp M dv h.2.1) (interp M dr h.2.2.1) (interp M db h.2.2.2)
  | _, _, _, _, _, .eqDF l dA da db, h => eqDF l (interp M dA h.1) (interp M da h.2.1) (interp M db h.2.2)
  | _, _, _, _, _, .reflDF l dA da, h => reflDF l (interp M dA h.1) (interp M da h.2)
  | _, _, _, _, _, .eqRecDF l₁ l dA da dC dr db dp, h =>
      eqRecDF l₁ l (interp M dA h.1) (interp M da h.2.1) (interp M dC h.2.2.1) (interp M dr h.2.2.2.1)
        (interp M db h.2.2.2.2.1) (interp M dp h.2.2.2.2.2)
  | _, _, _, _, _, .eqIota l₁ l dA da dC dr, h =>
      eqIota l₁ l (interp M dA h.1) (interp M da h.2.1) (interp M dC h.2.2.1) (interp M dr h.2.2.2)
  | _, _, _, _, _, .sigDF l₁ l₂ dA dB₁ _, h => sigDF l₁ l₂ (interp M dA h.1) (interp M dB₁ h.2.1)
  | _, _, _, _, _, .pairDF l₁ l₂ dA dB da db, h =>
      pairDF l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M da h.2.2.1) (interp M db h.2.2.2)
  | _, _, _, _, _, .fstDF l₁ l₂ dA dB dp, h =>
      fstDF l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M dp h.2.2)
  | _, _, _, _, _, .sndDF l₁ l₂ dA dB dp, h =>
      sndDF l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M dp h.2.2)
  | _, _, _, _, _, .fstBeta l₁ l₂ dA dB da db, h =>
      fstBeta l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M da h.2.2.1) (interp M db h.2.2.2)
  | _, _, _, _, _, .sndBeta l₁ l₂ dA dB da db, h =>
      sndBeta l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M da h.2.2.1) (interp M db h.2.2.2)
  | _, _, _, _, _, .sigEta l₁ l₂ dA dB dp, h =>
      sigEta l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M dp h.2.2)
  | _, _, _, _, _, .quotDF l dA dr, h => quotDF l h.1 (interp M dA h.2.1) (interp M dr h.2.2)
  | _, _, _, _, _, .quotMkDF l dA dr da, h =>
      quotMkDF l h.1 (interp M dA h.2.1) (interp M dr h.2.2.1) (interp M da h.2.2.2)
  | _, _, _, _, _, .quotSoundDF l dA dr da db dp, h =>
      quotSoundDF l h.1 (interp M dA h.2.1) (interp M dr h.2.2.1) (interp M da h.2.2.2.1)
        (interp M db h.2.2.2.2.1) (interp M dp h.2.2.2.2.2)
  | _, _, _, _, _, .quotLiftDF l l₂ dA dr dB df dh dq, h =>
      quotLiftDF l l₂ h.1 (interp M dA h.2.1) (interp M dr h.2.2.1) (interp M dB h.2.2.2.1)
        (interp M df h.2.2.2.2.1) (interp M dh h.2.2.2.2.2.1) (interp M dq h.2.2.2.2.2.2)
  | _, _, _, _, _, .quotIndDF l dA dr dβ dh dq, h =>
      quotIndDF l h.1 (interp M dA h.2.1) (interp M dr h.2.2.1) (interp M dβ h.2.2.2.1)
        (interp M dh h.2.2.2.2.1) (interp M dq h.2.2.2.2.2)
  | _, _, _, _, _, .quotLiftIota l l₂ dA dr dB df dh da, h =>
      quotLiftIota l l₂ h.1 (interp M dA h.2.1) (interp M dr h.2.2.1) (interp M dB h.2.2.2.1)
        (interp M df h.2.2.2.2.1) (interp M dh h.2.2.2.2.2.1) (interp M da h.2.2.2.2.2.2)
  | _, _, _, _, _, .natDF, _ => natDF
  | _, _, _, _, _, .zeroDF, _ => zeroDF
  | _, _, _, _, _, .succDF d, h => succDF (interp M d h)
  | _, _, _, _, _, .recDF l dC dz ds de, h =>
      recDF l (interp M dC h.1) (interp M dz h.2.1) (interp M ds h.2.2.1) (interp M de h.2.2.2)
  | _, _, _, _, _, .iotaZero l dC dz ds, h =>
      iotaZero l (interp M dC h.1) (interp M dz h.2.1) (interp M ds h.2.2)
  | _, _, _, _, _, .iotaSucc l dC dz ds de, h =>
      iotaSucc l (interp M dC h.1) (interp M dz h.2.1) (interp M ds h.2.2.1) (interp M de h.2.2.2)
  | _, _, _, _, _, .sumDF l hl dA dB, h => sumDF l hl (interp M dA h.1) (interp M dB h.2)
  | _, _, _, _, _, .inlDF l hl dA dB da, h =>
      inlDF l hl (interp M dA h.1) (interp M dB h.2.1) (interp M da h.2.2)
  | _, _, _, _, _, .inrDF l hl dA dB db, h =>
      inrDF l hl (interp M dA h.1) (interp M dB h.2.1) (interp M db h.2.2)
  | _, _, _, _, _, .sumRecDF l l' hl dA dB dC dc₁ dc₂ de, h =>
      sumRecDF l l' hl (interp M dA h.1) (interp M dB h.2.1) (interp M dC h.2.2.1)
        (interp M dc₁ h.2.2.2.1) (interp M dc₂ h.2.2.2.2.1) (interp M de h.2.2.2.2.2)
  | _, _, _, _, _, .iotaInl l l' hl dA dB dC dc₁ dc₂ da, h =>
      iotaInl l l' hl (interp M dA h.1) (interp M dB h.2.1) (interp M dC h.2.2.1)
        (interp M dc₁ h.2.2.2.1) (interp M dc₂ h.2.2.2.2.1) (interp M da h.2.2.2.2.2)
  | _, _, _, _, _, .iotaInr l l' hl dA dB dC dc₁ dc₂ db, h =>
      iotaInr l l' hl (interp M dA h.1) (interp M dB h.2.1) (interp M dC h.2.2.1)
        (interp M dc₁ h.2.2.2.1) (interp M dc₂ h.2.2.2.2.1) (interp M db h.2.2.2.2.2)
  | _, _, _, _, _, .unitDF l hl, _ => unitDF l hl
  | _, _, _, _, _, .starDF l hl, _ => starDF l hl
  | _, _, _, _, _, .unitEta l hl d, h => unitEta l hl (interp M d h)
  | _, _, _, _, _, .appAnn l₁ l₂ dA dB d, h =>
      appAnn l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M d h.2.2)
  | _, _, _, _, _, .lamAnn l₁ l₂ dA dB d, h =>
      lamAnn l₁ l₂ (interp M dA h.1) (interp M dB h.2.1) (interp M d h.2.2)
  | _, _, _, _, _, .sumRecAnn l l' dA dB d, h =>
      sumRecAnn l l' (interp M dA h.1) (interp M dB h.2.1) (interp M d h.2.2)
  | _, _, _, _, _, .annCoh hx hy hs dx dy, h => annCoh hx hy hs (interp M dx h.1) (interp M dy h.2)
  | _, _, _, _, _, .annCohSig hx hy hs dx dy, h => annCohSig hx hy hs (interp M dx h.1) (interp M dy h.2)
  | _, _, _, _, _, .annCohQ _ _ hs dx dy, h => annCohQ hs (interp M dx h.1) (interp M dy h.2)
  | _, _, _, _, _, .wkDF _ dA d, h => wkDF (interp M dA h.1) (interp M d h.2)
  | _, _, _, _, _, .instDF da d, h => instDF h.1 (interp M da h.2.1) (interp M d h.2.2)
  | _, _, _, _, _, .ctxConv _ dA d, h => ctxConv (interp M dA h.1) (interp M d h.2)
  | _, _, _, _, _, .substDF σ dσ d, h =>
      substDF σ h.1 (fun i => interp M (dσ i) (h.2.1 i)) (interp M d h.2.2)

/-- **Soundness in every full model**: a derivable judgement within `n` universes has, at every stage and every valid
valuation of its context, related elements of its two sides in a code that its type denotes, or, when the type is a
sort, equal codes of its two sides. -/
theorem soundness (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m}
    (d : Der Γ e₁ e₂ t) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m) (hρ : Valid M Γ p ρ) :
    (∃ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x₁ x₂ : (M.C.S p).El T), DenotesTy M t p ρ ℓ T ∧
      Denotes M e₁ p ρ ℓ T x₁ ∧ Denotes M e₂ p ρ ℓ T x₂ ∧ (M.C.S p).Eqv T x₁ x₂) ∨
    (∃ (l : Nat) (T₁ T₂ : (M.C.S p).U l), t = .sort l ∧ DenotesTy M e₁ p ρ l T₁ ∧ DenotesTy M e₂ p ρ l T₂ ∧
      (M.C.S p).CodeEq T₁ T₂) := by
  cases interp M d hd with
  | el s =>
    exact Or.inl ⟨_, _, s.el₁ p ρ hρ _ (s.ty p ρ hρ), s.el₂ p ρ hρ _ (s.ty p ρ hρ), s.ty p ρ hρ,
      s.den_el₁ p ρ hρ _ _, s.den_el₂ p ρ hρ _ _, (s.el_rel p ρ hρ _ _).eqv⟩
  | ty s => exact Or.inr ⟨_, _, _, rfl, s.den₁ p ρ hρ, s.den₂ p ρ hρ, s.rel p ρ hρ⟩

/-- **Soundness for a type that denotes a code**: related elements of the two sides in that code. -/
theorem soundness_el (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {e₁ e₂ t : Tm m}
    (d : Der Γ e₁ e₂ t) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m) (hρ : Valid M Γ p ρ) {ℓ : Nat}
    (T : (M.C.S p).U ℓ) (hT : DenotesTy M t p ρ ℓ T) :
    ∃ x₁ x₂ : (M.C.S p).El T, Denotes M e₁ p ρ ℓ T x₁ ∧ Denotes M e₂ p ρ ℓ T x₂ ∧ (M.C.S p).Eqv T x₁ x₂ :=
  ⟨(interp M d hd).el₁ p ρ hρ T hT, (interp M d hd).el₂ p ρ hρ T hT, (interp M d hd).den_el₁ p ρ hρ T hT,
    (interp M d hd).den_el₂ p ρ hρ T hT, (interp M d hd).el_eqv p ρ hρ T hT⟩

/-- **Soundness for a judgement of a sort**: equal codes of the two sides, at every level. -/
theorem soundness_ty (M : FullModelCore.{v, w} Goal K n) {m : Nat} {Γ : Ctx m} {A₁ A₂ : Tm m} {l : Nat}
    (d : Der Γ A₁ A₂ (.sort l)) (hd : d.Within n) (p : K.P) (ρ : Valuation M.C p m) (hρ : Valid M Γ p ρ) :
    ∃ T₁ T₂ : (M.C.S p).U l, DenotesTy M A₁ p ρ l T₁ ∧ DenotesTy M A₂ p ρ l T₂ ∧ (M.C.S p).CodeEq T₁ T₂ :=
  ⟨(interp M d hd).code₁ p ρ hρ, (interp M d hd).code₂ p ρ hρ, (interp M d hd).den_code₁ p ρ hρ,
    (interp M d hd).den_code₂ p ρ hρ, (interp M d hd).code_rel p ρ hρ⟩

end Full

end SheafModel
