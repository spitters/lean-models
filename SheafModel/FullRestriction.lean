/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullCanonRestriction

/-!
# Restriction of the interpretation in a full model

The restriction of a canonical value of a term to a later stage is a value of the term there, at every valuation
related to the restricted one (`canon_res`). So the elements and the codes that a term denotes restrict
(`denotes_res`, `denotesTy_res`) and are transported along related valuations (`denotes_resp_env`,
`denotesTy_resp_env`).
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

theorem denotes_res {m : Nat} {e : Tm m} {p q : K.P} (hq : K.le q p) {ρ : Valuation M.C p m}
    {ρ₁ : Valuation M.C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T} (h : Denotes M e p ρ ℓ T x) :
    Denotes M e q ρ₁ ℓ (M.C.resU hq T) (M.C.resEl hq x) :=
  elW_res hq (fun _ hc => canon_res e hq hρ hc) h

theorem denotesTy_res {m : Nat} {e : Tm m} {p q : K.P} (hq : K.le q p) {ρ : Valuation M.C p m}
    {ρ₁ : Valuation M.C q m} (hρ : ValuationRel (restrictValuation hq ρ) ρ₁) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    (h : DenotesTy M e p ρ ℓ T) : DenotesTy M e q ρ₁ ℓ (M.C.resU hq T) :=
  tyW_res hq (fun _ hc => canon_res e hq hρ hc) h

/-- The elements that a term denotes are transported along related valuations. -/
theorem denotes_resp_env {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M.C p m} (hρ : ValuationRel ρ ρ')
    {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} (h : Denotes M e p ρ ℓ T x) : Denotes M e p ρ' ℓ T x :=
  elW_closed (denotes_res (K.refl p) (valuationRel_trans (valuationRel_restrictValuation_refl ρ) hρ) h)
    (valueRel_iff.mpr (M.C.resEl_refl_related x))

/-- The codes that a term denotes are transported along related valuations. -/
theorem denotesTy_resp_env {m : Nat} {e : Tm m} {p : K.P} {ρ ρ' : Valuation M.C p m} (hρ : ValuationRel ρ ρ')
    {ℓ : Nat} {T : (M.C.S p).U ℓ} (h : DenotesTy M e p ρ ℓ T) : DenotesTy M e p ρ' ℓ T :=
  tyW_closed (denotesTy_res (K.refl p) (valuationRel_trans (valuationRel_restrictValuation_refl ρ) hρ) h)
    (M.C.resU_refl T)

end Full

end SheafModel
