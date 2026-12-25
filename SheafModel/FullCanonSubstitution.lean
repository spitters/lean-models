/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullCoherence
import SheafModel.FullRestriction
import SheafModel.FullRenaming

/-!
# Substitution and the canonical values in a full model

If the terms of a substitution `σ` denote the elements of a valuation `ρ'` at `ρ` (`SubstDenotes`), then the elements
and the codes of `e.subst σ` at `ρ` are those of `e` at `ρ'` (`denotes_subst_both`). For every term but a variable the
substitution keeps the head constructor, and the canonical values of `e.subst σ` at `ρ` are those of `e` at `ρ'`
(`both_of_canon`). A variable is replaced by an arbitrary term: there the statement is functionality
(`denotes_functional`, `denotes_denotesTy`).
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-- Sets of canonical values with the same members give the same elements. -/
theorem elW_congr {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c, P c ↔ P' c) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} : elW M P ℓ T x ↔ elW M P' ℓ T x :=
  ⟨elW_mono (fun c hc => cl_of ((f c).mp hc)), elW_mono (fun c hc => cl_of ((f c).mpr hc))⟩

/-- Sets of canonical values with the same members give the same codes. -/
theorem tyW_congr {p : K.P} {P P' : SemVal M.C p → Prop} (f : ∀ c, P c ↔ P' c) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} : tyW M P ℓ T ↔ tyW M P' ℓ T :=
  ⟨tyW_mono (fun c hc => cl_of ((f c).mp hc)), tyW_mono (fun c hc => cl_of ((f c).mpr hc))⟩

/-- Terms with the same canonical values denote the same elements and the same codes. -/
theorem both_of_canon {m m' : Nat} {e : Tm m} {e' : Tm m'} {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (f : ∀ c, Canon M e' p ρ c ↔ Canon M e p ρ' c) :
    (∀ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T), Denotes M e' p ρ ℓ T x ↔ Denotes M e p ρ' ℓ T x) ∧
    (∀ (ℓ : Nat) (T : (M.C.S p).U ℓ), DenotesTy M e' p ρ ℓ T ↔ DenotesTy M e p ρ' ℓ T) :=
  ⟨fun _ _ _ => elW_congr f, fun _ _ => tyW_congr f⟩

/-- A substitution denotes a valuation: every term of it denotes the element of the valuation. -/
def SubstDenotes {m m' : Nat} (σ : Fin m → Tm m') {p : K.P} (ρ : Valuation M.C p m') (ρ' : Valuation M.C p m) :
    Prop :=
  ∀ i, Denotes M (σ i) p ρ (ρ' i).1 (ρ' i).2.1 (ρ' i).2.2

/-- The lifting of a substitution under a binder, without restriction. -/
theorem substDenotes_liftS0 {m m' : Nat} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (h : SubstDenotes σ ρ ρ') (v : Value M.C p) :
    SubstDenotes (Tm.liftS σ) (extendValuation ρ v) (extendValuation ρ' v) :=
  fcases (Or.inl (cl_of (rfl : Canon M (.var fz) p (extendValuation ρ v) _)))
    (fun i => (denotes_wk (σ i) ρ v).mpr (h i))

/-- The restriction of a substitution that denotes a valuation. -/
theorem substDenotes_res {m m' : Nat} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (h : SubstDenotes σ ρ ρ') {q : K.P} (hq : K.le q p) :
    SubstDenotes σ (restrictValuation hq ρ) (restrictValuation hq ρ') :=
  fun i => denotes_res hq (valuationRel_refl _) (h i)

/-- The lifting of a substitution under a binder at a later stage. -/
theorem substDenotes_liftS {m m' : Nat} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (h : SubstDenotes σ ρ ρ') {q : K.P} (hq : K.le q p) (v : Value M.C q) :
    SubstDenotes (Tm.liftS σ) (extendValuation (restrictValuation hq ρ) v)
      (extendValuation (restrictValuation hq ρ') v) :=
  substDenotes_liftS0 (substDenotes_res h hq) v

/-- The lifting of a substitution under two binders at a later stage. -/
theorem substDenotes_liftS2 {m m' : Nat} {σ : Fin m → Tm m'} {p : K.P} {ρ : Valuation M.C p m'}
    {ρ' : Valuation M.C p m} (h : SubstDenotes σ ρ ρ') {q : K.P} (hq : K.le q p) (v w : Value M.C q) :
    SubstDenotes (Tm.liftS (Tm.liftS σ)) (extendValuation (extendValuation (restrictValuation hq ρ) v) w)
      (extendValuation (extendValuation (restrictValuation hq ρ') v) w) :=
  substDenotes_liftS0 (substDenotes_liftS h hq v) w

/-- **Substitution**, for elements and for codes. -/
theorem denotes_subst_both {m : Nat} (e : Tm m) : ∀ {m' : Nat} (σ : Fin m → Tm m') {p : K.P}
    {ρ : Valuation M.C p m'} {ρ' : Valuation M.C p m}, SubstDenotes σ ρ ρ' →
    (∀ (ℓ : Nat) (T : (M.C.S p).U ℓ) (x : (M.C.S p).El T),
      Denotes M (e.subst σ) p ρ ℓ T x ↔ Denotes M e p ρ' ℓ T x) ∧
    (∀ (ℓ : Nat) (T : (M.C.S p).U ℓ), DenotesTy M (e.subst σ) p ρ ℓ T ↔ DenotesTy M e p ρ' ℓ T) := by
  induction e
  case var i =>
    intro _ σ p ρ ρ' h
    refine ⟨fun ℓ T x => ⟨fun k => ?_, fun k => ?_⟩, fun ℓ T => ⟨fun k => ?_, fun k => ?_⟩⟩
    · exact Or.inl ⟨_, rfl, denotes_functional (valuationRel_refl ρ) (h i) k⟩
    · cases k with
      | inl k =>
        obtain ⟨c, hc, r⟩ := k
        subst hc
        exact elW_closed (h i) r
      | inr k =>
        obtain ⟨l₀, T₀, hl, ⟨c, hc, r⟩, _⟩ := k
        subst hc
        exact r.elim
    · obtain ⟨hl, a, r, ce⟩ := denotes_denotesTy (valuationRel_refl ρ) (h i) k
      exact Or.inr ⟨hl, a, ⟨_, rfl, r⟩, ce⟩
    · cases k with
      | inl k =>
        obtain ⟨c, hc, r⟩ := k
        subst hc
        exact r.elim
      | inr k =>
        obtain ⟨hl, a, ⟨c, hc, r⟩, ce⟩ := k
        subst hc
        exact tyW_closed (tyW_of_elW hl (elW_closed (h i) r)) ce
  case sort l =>
    intro _ σ p ρ ρ' h
    exact both_of_canon (fun c => Iff.rfl)
  case pi l₁ l₂ A B ihA ihB =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, B₀, kA, kB, hv⟩ := hc
      exact ⟨A₀, B₀, ((ihA σ h).2 _ _).mp kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mp (kB q hq y), hv⟩
    · obtain ⟨A₀, B₀, kA, kB, hv⟩ := hc
      exact ⟨A₀, B₀, ((ihA σ h).2 _ _).mpr kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mpr (kB q hq y), hv⟩
  case lam l₁ l₂ A B b ihA ihB ihb =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, B₀, f, kA, kB, kb, hv⟩ := hc
      exact ⟨A₀, B₀, f, ((ihA σ h).2 _ _).mp kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mp (kB q hq y),
        fun q hq y => ((ihb _ (substDenotes_liftS h hq _)).1 _ _ _).mp (kb q hq y), hv⟩
    · obtain ⟨A₀, B₀, f, kA, kB, kb, hv⟩ := hc
      exact ⟨A₀, B₀, f, ((ihA σ h).2 _ _).mpr kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mpr (kB q hq y),
        fun q hq y => ((ihb _ (substDenotes_liftS h hq _)).1 _ _ _).mpr (kb q hq y), hv⟩
  case app l₁ l₂ A B f a ihA ihB ihf iha =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, B₀, F, y, kA, kB, kf, ka, hv⟩ := hc
      exact ⟨A₀, B₀, F, y, ((ihA σ h).2 _ _).mp kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mp (kB q hq y),
        ((ihf σ h).1 _ _ _).mp kf, ((iha σ h).1 _ _ _).mp ka, hv⟩
    · obtain ⟨A₀, B₀, F, y, kA, kB, kf, ka, hv⟩ := hc
      exact ⟨A₀, B₀, F, y, ((ihA σ h).2 _ _).mpr kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mpr (kB q hq y),
        ((ihf σ h).1 _ _ _).mpr kf, ((iha σ h).1 _ _ _).mpr ka, hv⟩
  case nat =>
    intro _ σ p ρ ρ' h
    exact both_of_canon (fun c => Iff.rfl)
  case zero =>
    intro _ σ p ρ ρ' h
    exact both_of_canon (fun c => Iff.rfl)
  case succ e ihe =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨x₀, ke, hv⟩ := hc
      exact ⟨x₀, ((ihe σ h).1 _ _ _).mp ke, hv⟩
    · obtain ⟨x₀, ke, hv⟩ := hc
      exact ⟨x₀, ((ihe σ h).1 _ _ _).mpr ke, hv⟩
  case natRec l C z s e ihC ihz ihs ihe =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨C₀, z₀, s₀, x₀, kC, kz, ks, ke, hv⟩ := hc
      exact ⟨C₀, z₀, s₀, x₀,
        fun q hq y => ((ihC _ (substDenotes_liftS h hq _)).2 _ _).mp (kC q hq y),
        ((ihz σ h).1 _ _ _).mp kz,
        fun q hq k y => ((ihs _ (substDenotes_liftS2 h hq _ _)).1 _ _ _).mp (ks q hq k y),
        ((ihe σ h).1 _ _ _).mp ke, hv⟩
    · obtain ⟨C₀, z₀, s₀, x₀, kC, kz, ks, ke, hv⟩ := hc
      exact ⟨C₀, z₀, s₀, x₀,
        fun q hq y => ((ihC _ (substDenotes_liftS h hq _)).2 _ _).mpr (kC q hq y),
        ((ihz σ h).1 _ _ _).mpr kz,
        fun q hq k y => ((ihs _ (substDenotes_liftS2 h hq _ _)).1 _ _ _).mpr (ks q hq k y),
        ((ihe σ h).1 _ _ _).mpr ke, hv⟩
  case letE A v b _ ihv ihb =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨w, ℓ, T, x, kv, kb, hv⟩ := hc
      exact ⟨w, ℓ, T, x, ((ihv σ h).1 _ _ _).mp kv,
        ((ihb _ (substDenotes_liftS0 h w)).1 _ _ _).mp kb, hv⟩
    · obtain ⟨w, ℓ, T, x, kv, kb, hv⟩ := hc
      exact ⟨w, ℓ, T, x, ((ihv σ h).1 _ _ _).mpr kv,
        ((ihb _ (substDenotes_liftS0 h w)).1 _ _ _).mpr kb, hv⟩
  case eq l A a b ihA iha ihb =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, x₀, y₀, kA, ka, kb, hv⟩ := hc
      exact ⟨A₀, x₀, y₀, ((ihA σ h).2 _ _).mp kA, ((iha σ h).1 _ _ _).mp ka,
        ((ihb σ h).1 _ _ _).mp kb, hv⟩
    · obtain ⟨A₀, x₀, y₀, kA, ka, kb, hv⟩ := hc
      exact ⟨A₀, x₀, y₀, ((ihA σ h).2 _ _).mpr kA, ((iha σ h).1 _ _ _).mpr ka,
        ((ihb σ h).1 _ _ _).mpr kb, hv⟩
  case refl l A a ihA iha =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, x₀, kA, ka, hv⟩ := hc
      exact ⟨A₀, x₀, ((ihA σ h).2 _ _).mp kA, ((iha σ h).1 _ _ _).mp ka, hv⟩
    · obtain ⟨A₀, x₀, kA, ka, hv⟩ := hc
      exact ⟨A₀, x₀, ((ihA σ h).2 _ _).mpr kA, ((iha σ h).1 _ _ _).mpr ka, hv⟩
  case eqRec l₁ l A a C r b pf _ _ _ ihr _ _ =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨ℓ, T, x, kr, hv⟩ := hc
      exact ⟨ℓ, T, x, ((ihr σ h).1 _ _ _).mp kr, hv⟩
    · obtain ⟨ℓ, T, x, kr, hv⟩ := hc
      exact ⟨ℓ, T, x, ((ihr σ h).1 _ _ _).mpr kr, hv⟩
  case sig l₁ l₂ A B ihA ihB =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, B₀, kA, kB, hv⟩ := hc
      exact ⟨A₀, B₀, ((ihA σ h).2 _ _).mp kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mp (kB q hq y), hv⟩
    · obtain ⟨A₀, B₀, kA, kB, hv⟩ := hc
      exact ⟨A₀, B₀, ((ihA σ h).2 _ _).mpr kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mpr (kB q hq y), hv⟩
  case pair l₁ l₂ A B a b ihA ihB iha ihb =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, B₀, a₀, b₀, kA, kB, ka, kb, hv⟩ := hc
      exact ⟨A₀, B₀, a₀, b₀, ((ihA σ h).2 _ _).mp kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mp (kB q hq y),
        ((iha σ h).1 _ _ _).mp ka, ((ihb σ h).1 _ _ _).mp kb, hv⟩
    · obtain ⟨A₀, B₀, a₀, b₀, kA, kB, ka, kb, hv⟩ := hc
      exact ⟨A₀, B₀, a₀, b₀, ((ihA σ h).2 _ _).mpr kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mpr (kB q hq y),
        ((iha σ h).1 _ _ _).mpr ka, ((ihb σ h).1 _ _ _).mpr kb, hv⟩
  case fst l₁ l₂ A B e ihA ihB ihe =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, B₀, P, kA, kB, ke, hv⟩ := hc
      exact ⟨A₀, B₀, P, ((ihA σ h).2 _ _).mp kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mp (kB q hq y),
        ((ihe σ h).1 _ _ _).mp ke, hv⟩
    · obtain ⟨A₀, B₀, P, kA, kB, ke, hv⟩ := hc
      exact ⟨A₀, B₀, P, ((ihA σ h).2 _ _).mpr kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mpr (kB q hq y),
        ((ihe σ h).1 _ _ _).mpr ke, hv⟩
  case snd l₁ l₂ A B e ihA ihB ihe =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨A₀, B₀, P, kA, kB, ke, hv⟩ := hc
      exact ⟨A₀, B₀, P, ((ihA σ h).2 _ _).mp kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mp (kB q hq y),
        ((ihe σ h).1 _ _ _).mp ke, hv⟩
    · obtain ⟨A₀, B₀, P, kA, kB, ke, hv⟩ := hc
      exact ⟨A₀, B₀, P, ((ihA σ h).2 _ _).mpr kA,
        fun q hq y => ((ihB _ (substDenotes_liftS h hq _)).2 _ _).mpr (kB q hq y),
        ((ihe σ h).1 _ _ _).mpr ke, hv⟩
  case quot l A rr ihA ihr =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h0, A₀, r₀, kA, kr, hv⟩ := hc
      exact ⟨h0, A₀, r₀, ((ihA σ h).2 _ _).mp kA, ((ihr σ h).1 _ _ _).mp kr, hv⟩
    · obtain ⟨h0, A₀, r₀, kA, kr, hv⟩ := hc
      exact ⟨h0, A₀, r₀, ((ihA σ h).2 _ _).mpr kA, ((ihr σ h).1 _ _ _).mpr kr, hv⟩
  case quotMk l A rr a ihA ihr iha =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h0, A₀, r₀, a₀, kA, kr, ka, hv⟩ := hc
      exact ⟨h0, A₀, r₀, a₀, ((ihA σ h).2 _ _).mp kA, ((ihr σ h).1 _ _ _).mp kr,
        ((iha σ h).1 _ _ _).mp ka, hv⟩
    · obtain ⟨h0, A₀, r₀, a₀, kA, kr, ka, hv⟩ := hc
      exact ⟨h0, A₀, r₀, a₀, ((ihA σ h).2 _ _).mpr kA, ((ihr σ h).1 _ _ _).mpr kr,
        ((iha σ h).1 _ _ _).mpr ka, hv⟩
  case quotSound l A rr a b pp ihA ihr iha ihb _ =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h0, A₀, r₀, a₀, b₀, w, kA, kr, ka, kb, hv⟩ := hc
      exact ⟨h0, A₀, r₀, a₀, b₀, w, ((ihA σ h).2 _ _).mp kA, ((ihr σ h).1 _ _ _).mp kr,
        ((iha σ h).1 _ _ _).mp ka, ((ihb σ h).1 _ _ _).mp kb, hv⟩
    · obtain ⟨h0, A₀, r₀, a₀, b₀, w, kA, kr, ka, kb, hv⟩ := hc
      exact ⟨h0, A₀, r₀, a₀, b₀, w, ((ihA σ h).2 _ _).mpr kA, ((ihr σ h).1 _ _ _).mpr kr,
        ((iha σ h).1 _ _ _).mpr ka, ((ihb σ h).1 _ _ _).mpr kb, hv⟩
  case quotLift l l₂ A rr B f hh q ihA ihr ihB ihf _ ihq =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h0, A₀, r₀, B₀, F, hf, x₀, kA, kr, kB, kf, kq, hv⟩ := hc
      exact ⟨h0, A₀, r₀, B₀, F, hf, x₀, ((ihA σ h).2 _ _).mp kA, ((ihr σ h).1 _ _ _).mp kr,
        ((ihB σ h).2 _ _).mp kB, ((ihf σ h).1 _ _ _).mp kf, ((ihq σ h).1 _ _ _).mp kq, hv⟩
    · obtain ⟨h0, A₀, r₀, B₀, F, hf, x₀, kA, kr, kB, kf, kq, hv⟩ := hc
      exact ⟨h0, A₀, r₀, B₀, F, hf, x₀, ((ihA σ h).2 _ _).mpr kA, ((ihr σ h).1 _ _ _).mpr kr,
        ((ihB σ h).2 _ _).mpr kB, ((ihf σ h).1 _ _ _).mpr kf, ((ihq σ h).1 _ _ _).mpr kq, hv⟩
  case quotInd l A rr β hh q ihA ihr ihβ _ ihq =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h0, A₀, r₀, β₀, x₀, w, kA, kr, kβ, kq, hv⟩ := hc
      exact ⟨h0, A₀, r₀, β₀, x₀, w, ((ihA σ h).2 _ _).mp kA, ((ihr σ h).1 _ _ _).mp kr,
        fun q hq y => ((ihβ _ (substDenotes_liftS h hq _)).2 _ _).mp (kβ q hq y),
        ((ihq σ h).1 _ _ _).mp kq, hv⟩
    · obtain ⟨h0, A₀, r₀, β₀, x₀, w, kA, kr, kβ, kq, hv⟩ := hc
      exact ⟨h0, A₀, r₀, β₀, x₀, w, ((ihA σ h).2 _ _).mpr kA, ((ihr σ h).1 _ _ _).mpr kr,
        fun q hq y => ((ihβ _ (substDenotes_liftS h hq _)).2 _ _).mpr (kβ q hq y),
        ((ihq σ h).1 _ _ _).mpr kq, hv⟩
  case sum l A B ihA ihB =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h₀, A₀, B₀, kA, kB, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, ((ihA σ h).2 _ _).mp kA, ((ihB σ h).2 _ _).mp kB, hv⟩
    · obtain ⟨h₀, A₀, B₀, kA, kB, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, ((ihA σ h).2 _ _).mpr kA, ((ihB σ h).2 _ _).mpr kB, hv⟩
  case inl l A B a ihA ihB iha =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h₀, A₀, B₀, a₀, kA, kB, ka, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, a₀, ((ihA σ h).2 _ _).mp kA, ((ihB σ h).2 _ _).mp kB,
        ((iha σ h).1 _ _ _).mp ka, hv⟩
    · obtain ⟨h₀, A₀, B₀, a₀, kA, kB, ka, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, a₀, ((ihA σ h).2 _ _).mpr kA, ((ihB σ h).2 _ _).mpr kB,
        ((iha σ h).1 _ _ _).mpr ka, hv⟩
  case inr l A B b ihA ihB ihb =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h₀, A₀, B₀, b₀, kA, kB, kb, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, b₀, ((ihA σ h).2 _ _).mp kA, ((ihB σ h).2 _ _).mp kB,
        ((ihb σ h).1 _ _ _).mp kb, hv⟩
    · obtain ⟨h₀, A₀, B₀, b₀, kA, kB, kb, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, b₀, ((ihA σ h).2 _ _).mpr kA, ((ihB σ h).2 _ _).mpr kB,
        ((ihb σ h).1 _ _ _).mpr kb, hv⟩
  case sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro _ σ p ρ ρ' h
    refine both_of_canon (fun c => ⟨fun hc => ?_, fun hc => ?_⟩)
    · obtain ⟨h₀, A₀, B₀, C₀, L, R, s₀, kA, kB, kC, k₁, k₂, ke, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, C₀, L, R, s₀, ((ihA σ h).2 _ _).mp kA, ((ihB σ h).2 _ _).mp kB,
        fun q hq y => ((ihC _ (substDenotes_liftS h hq _)).2 _ _).mp (kC q hq y),
        fun q hq y => ((ihc₁ _ (substDenotes_liftS h hq _)).1 _ _ _).mp (k₁ q hq y),
        fun q hq y => ((ihc₂ _ (substDenotes_liftS h hq _)).1 _ _ _).mp (k₂ q hq y),
        ((ihe σ h).1 _ _ _).mp ke, hv⟩
    · obtain ⟨h₀, A₀, B₀, C₀, L, R, s₀, kA, kB, kC, k₁, k₂, ke, hv⟩ := hc
      exact ⟨h₀, A₀, B₀, C₀, L, R, s₀, ((ihA σ h).2 _ _).mpr kA, ((ihB σ h).2 _ _).mpr kB,
        fun q hq y => ((ihC _ (substDenotes_liftS h hq _)).2 _ _).mpr (kC q hq y),
        fun q hq y => ((ihc₁ _ (substDenotes_liftS h hq _)).1 _ _ _).mpr (k₁ q hq y),
        fun q hq y => ((ihc₂ _ (substDenotes_liftS h hq _)).1 _ _ _).mpr (k₂ q hq y),
        ((ihe σ h).1 _ _ _).mpr ke, hv⟩
  case unit l =>
    intro _ σ p ρ ρ' h
    exact both_of_canon (fun c => Iff.rfl)
  case star l =>
    intro _ σ p ρ ρ' h
    exact both_of_canon (fun c => Iff.rfl)

end Full

end SheafModel
