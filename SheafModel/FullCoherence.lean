/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullCanonCoherence

/-!
# Coherence of the interpretation in a full model

Two terms with the same skeleton (`Tm.skelQ`: equal up to the annotations that Lean's terms do not have) have related
canonical values at related valuations (`canon_coh`). For one term this is the functionality of the interpretation
(`denotes_functional`, `denotesTy_functional`); for two terms it is the soundness of the three coherence rules of
annotations. The case of an application uses the clause `FullPi.app_related`.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

theorem denotes_coh {m : Nat} {x y : Tm m} (hs : x.skelQ = y.skelQ) {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {v : (M.C.S p).El T}
    {v' : (M.C.S p).El T'} (h : Denotes M x p ρ ℓ T v) (h' : Denotes M y p ρ' ℓ' T' v') :
    ValueRel M.C ⟨ℓ, T, v⟩ ⟨ℓ', T', v'⟩ :=
  elW_functional (fun _ _ hc hc' => canon_coh x y hs hρ hc hc') h h'

theorem denotesTy_coh {m : Nat} {x y : Tm m} (hs : x.skelQ = y.skelQ) {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'}
    (h : DenotesTy M x p ρ ℓ T) (h' : DenotesTy M y p ρ' ℓ' T') : TyRel M.C ⟨ℓ, T⟩ ⟨ℓ', T'⟩ :=
  tyW_functional (fun _ _ hc hc' => canon_coh x y hs hρ hc hc') h h'

/-- **Functionality**: the elements that a term denotes at related valuations are related. -/
theorem denotes_functional {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'} {v : (M.C.S p).El T}
    {v' : (M.C.S p).El T'} (h : Denotes M e p ρ ℓ T v) (h' : Denotes M e p ρ' ℓ' T' v') :
    ValueRel M.C ⟨ℓ, T, v⟩ ⟨ℓ', T', v'⟩ :=
  denotes_coh rfl hρ h h'

/-- The codes that a term denotes at related valuations have one level. -/
theorem denotesTy_level {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {T' : (M.C.S p).U ℓ'}
    (h : DenotesTy M e p ρ ℓ T) (h' : DenotesTy M e p ρ' ℓ' T') : ℓ = ℓ' :=
  (denotesTy_coh rfl hρ h h').level

/-- **Functionality for codes**: the codes that a term denotes at related valuations are equal. -/
theorem denotesTy_functional {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ : Nat} {T T' : (M.C.S p).U ℓ}
    (h : DenotesTy M e p ρ ℓ T) (h' : DenotesTy M e p ρ' ℓ T') : (M.C.S p).CodeEq T T' :=
  tyRel_iff.mp (denotesTy_coh rfl hρ h h')

/-- **An element and a code of one term**: the element lies in the universe of the level of the code and stands for
the code. -/
theorem denotes_denotesTy {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M.C p m}
    (hρ : ValuationRel ρ ρ') {ℓ ℓ' : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} {T' : (M.C.S p).U ℓ'}
    (h : Denotes M e p ρ ℓ T x) (h' : DenotesTy M e p ρ' ℓ' T') :
    ∃ (hl : ℓ' < n) (a : (M.C.S p).El (M.univ.univ p ℓ' hl)),
      ValueRel M.C ⟨ℓ, T, x⟩ ⟨ℓ' + 1, M.univ.univ p ℓ' hl, a⟩ ∧ (M.C.S p).CodeEq (M.univ.univOut hl a) T' :=
  elW_tyW_functional (fun _ _ hc hc' => canon_coh e e rfl hρ hc hc') h h'

end Full

end SheafModel
