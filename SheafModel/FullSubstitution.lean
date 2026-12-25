/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullCanonSubstitution

/-!
# Substitution and the interpretation in a full model

If the terms of a substitution `σ` denote the elements of a valuation `ρ'` at `ρ` (`SubstDenotes`), then the elements
and the codes of `e.subst σ` at `ρ` are those of `e` at `ρ'` (`denotes_subst`, `denotesTy_subst`). Instantiation of the
innermost variable (`denotes_inst`, `denotesTy_inst`) and of the two innermost variables (`denotes_inst2`,
`denotesTy_inst2`) are instances.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

theorem denotes_subst {m m' : Nat} {e : Tm m} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (h : SubstDenotes σ ρ ρ') {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} :
    Denotes M (e.subst σ) p ρ ℓ T x ↔ Denotes M e p ρ' ℓ T x :=
  (denotes_subst_both e σ h).1 ℓ T x

theorem denotesTy_subst {m m' : Nat} {e : Tm m} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (h : SubstDenotes σ ρ ρ') {ℓ : Nat} {T : (M.C.S p).U ℓ} :
    DenotesTy M (e.subst σ) p ρ ℓ T ↔ DenotesTy M e p ρ' ℓ T :=
  (denotes_subst_both e σ h).2 ℓ T

/-- The substitution of a term for the innermost variable denotes the valuation extended by its value. -/
theorem substDenotes_inst {m : Nat} (a : Tm m) {p : K.P} (ρ : Valuation M.C p m) {v : Value M.C p}
    (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) :
    SubstDenotes (M := M) (fcases a .var) ρ (extendValuation ρ v) :=
  fcases hv (fun i => Or.inl (cl_of (rfl : Canon M (.var i) p ρ _)))

/-- **Instantiation** of the innermost variable by a term. -/
theorem denotes_inst {m : Nat} (e : Tm (m + 1)) (a : Tm m) {p : K.P} (ρ : Valuation M.C p m) {v : Value M.C p}
    (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) {ℓ : Nat} {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} :
    Denotes M (e.inst a) p ρ ℓ T x ↔ Denotes M e p (extendValuation ρ v) ℓ T x :=
  denotes_subst (substDenotes_inst a ρ hv)

theorem denotesTy_inst {m : Nat} (e : Tm (m + 1)) (a : Tm m) {p : K.P} (ρ : Valuation M.C p m) {v : Value M.C p}
    (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) {ℓ : Nat} {T : (M.C.S p).U ℓ} :
    DenotesTy M (e.inst a) p ρ ℓ T ↔ DenotesTy M e p (extendValuation ρ v) ℓ T :=
  denotesTy_subst (substDenotes_inst a ρ hv)

/-- The substitution of two terms for the two innermost variables denotes the valuation extended twice. -/
theorem substDenotes_inst2 {m : Nat} (a b : Tm m) {p : K.P} (ρ : Valuation M.C p m) {v w : Value M.C p}
    (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) (hw : Denotes M b p ρ w.1 w.2.1 w.2.2) :
    SubstDenotes (M := M) (fcases b (fcases a .var)) ρ (extendValuation (extendValuation ρ v) w) :=
  fcases hw (fcases hv (fun i => Or.inl (cl_of (rfl : Canon M (.var i) p ρ _))))

/-- **Instantiation** of the two innermost variables. -/
theorem denotes_inst2 {m : Nat} (e : Tm (m + 2)) (a b : Tm m) {p : K.P} (ρ : Valuation M.C p m)
    {v w : Value M.C p} (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) (hw : Denotes M b p ρ w.1 w.2.1 w.2.2) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} :
    Denotes M (e.inst2 a b) p ρ ℓ T x ↔ Denotes M e p (extendValuation (extendValuation ρ v) w) ℓ T x :=
  denotes_subst (substDenotes_inst2 a b ρ hv hw)

theorem denotesTy_inst2 {m : Nat} (e : Tm (m + 2)) (a b : Tm m) {p : K.P} (ρ : Valuation M.C p m)
    {v w : Value M.C p} (hv : Denotes M a p ρ v.1 v.2.1 v.2.2) (hw : Denotes M b p ρ w.1 w.2.1 w.2.2) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} :
    DenotesTy M (e.inst2 a b) p ρ ℓ T ↔ DenotesTy M e p (extendValuation (extendValuation ρ v) w) ℓ T :=
  denotesTy_subst (substDenotes_inst2 a b ρ hv hw)

end Full

end SheafModel
