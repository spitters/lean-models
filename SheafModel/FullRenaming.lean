/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullCanonRenaming

/-!
# Renaming and the interpretation in a full model

The values of a renamed term at a valuation are the values of the term at the renamed valuation (`canon_ren`,
`denotes_ren`, `denotesTy_ren`); weakening is the case of the successor (`denotes_wk`, `denotesTy_wk`).
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

theorem denotes_ren {m m' : Nat} {e : Tm m} (r : Fin m → Fin m') {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (hρ : ∀ i, ValueRel M.C (ρ' i) (ρ (r i))) {ℓ : Nat} {T : (M.C.S p).U ℓ}
    {x : (M.C.S p).El T} : Denotes M (e.ren r) p ρ ℓ T x ↔ Denotes M e p ρ' ℓ T x :=
  ⟨elW_mono (fun c hc => (canon_ren e r hρ c).mp (cl_of hc)),
    elW_mono (fun c hc => (canon_ren e r hρ c).mpr (cl_of hc))⟩

theorem denotesTy_ren {m m' : Nat} {e : Tm m} (r : Fin m → Fin m') {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (hρ : ∀ i, ValueRel M.C (ρ' i) (ρ (r i))) {ℓ : Nat} {T : (M.C.S p).U ℓ} :
    DenotesTy M (e.ren r) p ρ ℓ T ↔ DenotesTy M e p ρ' ℓ T :=
  ⟨tyW_mono (fun c hc => (canon_ren e r hρ c).mp (cl_of hc)),
    tyW_mono (fun c hc => (canon_ren e r hρ c).mpr (cl_of hc))⟩

/-- **Weakening.** -/
theorem denotes_wk {m : Nat} (e : Tm m) {p : K.P} (ρ : Valuation M.C p m) (v : Value M.C p) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} :
    Denotes M e.wk p (extendValuation ρ v) ℓ T x ↔ Denotes M e p ρ ℓ T x :=
  denotes_ren Fin.succ (fun i => valueRel_refl (ρ i))

theorem denotesTy_wk {m : Nat} (e : Tm m) {p : K.P} (ρ : Valuation M.C p m) (v : Value M.C p) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} : DenotesTy M e.wk p (extendValuation ρ v) ℓ T ↔ DenotesTy M e p ρ ℓ T :=
  denotesTy_ren Fin.succ (fun i => valueRel_refl (ρ i))

end Full

end SheafModel
