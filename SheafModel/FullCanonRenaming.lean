/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullDenotationBasic

/-!
# Renaming and the canonical values in a full model

The canonical values of a renamed term at a valuation are, up to the relation of values, the canonical values of the
term at a valuation related to the renamed valuation (`canon_ren`). A renaming keeps the head constructor of a term,
so for every term that is not a variable the canonical values themselves agree.
-/

set_option autoImplicit false

namespace SheafModel

namespace Full

universe v w

open TypeTheory Sheaf

variable {Goal : Prop} {K : BasePreorder.{v}} {n : Nat} {M : FullModelCore.{v, w} Goal K n}

/-- Equivalent sets of canonical values have equal closures. -/
theorem cl_congr_of_iff {C : KripkeCore.{v, w} K} {p : K.P} {P P' : SemVal C p → Prop}
    (h : ∀ c, P c ↔ P' c) (c : SemVal C p) : cl C P c ↔ cl C P' c :=
  ⟨cl_mono (fun c hc => cl_of ((h c).mp hc)), cl_mono (fun c hc => cl_of ((h c).mpr hc))⟩

/-- Sets of canonical values with equal closures have the same codes. -/
theorem tyW_congr_cl {p : K.P} {P P' : SemVal M.C p → Prop} (h : ∀ c, cl M.C P c ↔ cl M.C P' c) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} : tyW M P ℓ T ↔ tyW M P' ℓ T :=
  ⟨tyW_mono (fun c hc => (h c).mp (cl_of hc)), tyW_mono (fun c hc => (h c).mpr (cl_of hc))⟩

/-- Sets of canonical values with equal closures have the same elements. -/
theorem elW_congr_cl {p : K.P} {P P' : SemVal M.C p → Prop} (h : ∀ c, cl M.C P c ↔ cl M.C P' c) {ℓ : Nat}
    {T : (M.C.S p).U ℓ} {x : (M.C.S p).El T} : elW M P ℓ T x ↔ elW M P' ℓ T x :=
  ⟨elW_mono (fun c hc => (h c).mp (cl_of hc)), elW_mono (fun c hc => (h c).mpr (cl_of hc))⟩

/-- The valuations of a binder at the lift of a renaming. -/
theorem valueRel_liftR_ext {C : KripkeCore.{v, w} K} {m m' : Nat} (r : Fin m → Fin m') {p : K.P}
    {ρ : Valuation C p m'} {ρ' : Valuation C p m} (h : ∀ i, ValueRel C (ρ' i) (ρ (r i))) (v : Value C p) :
    ∀ i, ValueRel C (extendValuation ρ' v i) (extendValuation ρ v (Tm.liftR r i)) :=
  fcases (valueRel_refl v) h

/-- The valuations of a binder at a later stage at the lift of a renaming. -/
theorem valueRel_liftR_res {C : KripkeCore.{v, w} K} {m m' : Nat} (r : Fin m → Fin m') {p : K.P}
    {ρ : Valuation C p m'} {ρ' : Valuation C p m} (h : ∀ i, ValueRel C (ρ' i) (ρ (r i))) {q : K.P}
    (hq : K.le q p) (v : Value C q) :
    ∀ i, ValueRel C (extendValuation (restrictValuation hq ρ') v i)
      (extendValuation (restrictValuation hq ρ) v (Tm.liftR r i)) :=
  fcases (valueRel_refl v) (fun i => valueRel_restrictValue hq (h i))

/-- The valuations of two binders at a later stage at the double lift of a renaming. -/
theorem valueRel_liftR_res2 {C : KripkeCore.{v, w} K} {m m' : Nat} (r : Fin m → Fin m') {p : K.P}
    {ρ : Valuation C p m'} {ρ' : Valuation C p m} (h : ∀ i, ValueRel C (ρ' i) (ρ (r i))) {q : K.P}
    (hq : K.le q p) (a b : Value C q) :
    ∀ i, ValueRel C (extendValuation (extendValuation (restrictValuation hq ρ') a) b i)
      (extendValuation (extendValuation (restrictValuation hq ρ) a) b (Tm.liftR (Tm.liftR r) i)) :=
  fcases (valueRel_refl b) (fcases (valueRel_refl a) (fun i => valueRel_restrictValue hq (h i)))

/-- **Renaming**: the values of `e.ren r` at `ρ` are the values of `e` at a valuation related to `ρ ∘ r`. -/
theorem canon_ren {m : Nat} (e : Tm m) : ∀ {m' : Nat} (r : Fin m → Fin m') {p : K.P}
    {ρ : Valuation M.C p m'} {ρ' : Valuation M.C p m}, (∀ i, ValueRel M.C (ρ' i) (ρ (r i))) →
    ∀ c : SemVal M.C p, cl M.C (Canon M (e.ren r) p ρ) c ↔ cl M.C (Canon M e p ρ') c := by
  induction e
  case var i =>
    intro _ r p ρ ρ' hρ c
    constructor
    · rintro ⟨c₀, h, rel⟩
      subst h
      exact ⟨_, rfl, semRel_trans (show SemRel M.C (.el (ρ' i).1 (ρ' i).2.1 (ρ' i).2.2)
        (.el (ρ (r i)).1 (ρ (r i)).2.1 (ρ (r i)).2.2) from hρ i) rel⟩
    · rintro ⟨c₀, h, rel⟩
      subst h
      exact ⟨_, rfl, semRel_trans (show SemRel M.C (.el (ρ (r i)).1 (ρ (r i)).2.1 (ρ (r i)).2.2)
        (.el (ρ' i).1 (ρ' i).2.1 (ρ' i).2.2) from valueRel_symm (hρ i)) rel⟩
  case sort l =>
    intro _ r p ρ ρ' hρ
    exact cl_congr_of_iff (fun _ => Iff.rfl)
  case pi l₁ l₂ A B ihA ihB =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, B₀, hA, hB, hc⟩
      exact ⟨A₀, B₀, (tyW_congr_cl (ihA r hρ)).mp hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mp (hB q hq y), hc⟩
    · rintro ⟨A₀, B₀, hA, hB, hc⟩
      exact ⟨A₀, B₀, (tyW_congr_cl (ihA r hρ)).mpr hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mpr (hB q hq y), hc⟩
  case lam l₁ l₂ A B b ihA ihB ihb =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, B₀, f, hA, hB, hb, hc⟩
      exact ⟨A₀, B₀, f, (tyW_congr_cl (ihA r hρ)).mp hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mp (hB q hq y),
        fun q hq y => (elW_congr_cl (ihb _ (valueRel_liftR_res r hρ hq _))).mp (hb q hq y), hc⟩
    · rintro ⟨A₀, B₀, f, hA, hB, hb, hc⟩
      exact ⟨A₀, B₀, f, (tyW_congr_cl (ihA r hρ)).mpr hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mpr (hB q hq y),
        fun q hq y => (elW_congr_cl (ihb _ (valueRel_liftR_res r hρ hq _))).mpr (hb q hq y), hc⟩
  case app l₁ l₂ A B f a ihA ihB ihf iha =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, B₀, F, y, hA, hB, hf, ha, hc⟩
      exact ⟨A₀, B₀, F, y, (tyW_congr_cl (ihA r hρ)).mp hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mp (hB q hq y),
        (elW_congr_cl (ihf r hρ)).mp hf, (elW_congr_cl (iha r hρ)).mp ha, hc⟩
    · rintro ⟨A₀, B₀, F, y, hA, hB, hf, ha, hc⟩
      exact ⟨A₀, B₀, F, y, (tyW_congr_cl (ihA r hρ)).mpr hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mpr (hB q hq y),
        (elW_congr_cl (ihf r hρ)).mpr hf, (elW_congr_cl (iha r hρ)).mpr ha, hc⟩
  case nat =>
    intro _ r p ρ ρ' hρ
    exact cl_congr_of_iff (fun _ => Iff.rfl)
  case zero =>
    intro _ r p ρ ρ' hρ
    exact cl_congr_of_iff (fun _ => Iff.rfl)
  case succ e ihe =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨x₀, he, hc⟩
      exact ⟨x₀, (elW_congr_cl (ihe r hρ)).mp he, hc⟩
    · rintro ⟨x₀, he, hc⟩
      exact ⟨x₀, (elW_congr_cl (ihe r hρ)).mpr he, hc⟩
  case natRec l C z s e ihC ihz ihs ihe =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨C₀, z₀, s₀, x₀, hC, hz, hs, he, hc⟩
      exact ⟨C₀, z₀, s₀, x₀,
        fun q hq y => (tyW_congr_cl (ihC _ (valueRel_liftR_res r hρ hq _))).mp (hC q hq y),
        (elW_congr_cl (ihz r hρ)).mp hz,
        fun q hq k y => (elW_congr_cl (ihs _ (valueRel_liftR_res2 r hρ hq _ _))).mp (hs q hq k y),
        (elW_congr_cl (ihe r hρ)).mp he, hc⟩
    · rintro ⟨C₀, z₀, s₀, x₀, hC, hz, hs, he, hc⟩
      exact ⟨C₀, z₀, s₀, x₀,
        fun q hq y => (tyW_congr_cl (ihC _ (valueRel_liftR_res r hρ hq _))).mpr (hC q hq y),
        (elW_congr_cl (ihz r hρ)).mpr hz,
        fun q hq k y => (elW_congr_cl (ihs _ (valueRel_liftR_res2 r hρ hq _ _))).mpr (hs q hq k y),
        (elW_congr_cl (ihe r hρ)).mpr he, hc⟩
  case letE A v b ihA ihv ihb =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨w, ℓ, T, x, hv, hb, hc⟩
      exact ⟨w, ℓ, T, x, (elW_congr_cl (ihv r hρ)).mp hv,
        (elW_congr_cl (ihb _ (valueRel_liftR_ext r hρ w))).mp hb, hc⟩
    · rintro ⟨w, ℓ, T, x, hv, hb, hc⟩
      exact ⟨w, ℓ, T, x, (elW_congr_cl (ihv r hρ)).mpr hv,
        (elW_congr_cl (ihb _ (valueRel_liftR_ext r hρ w))).mpr hb, hc⟩
  case eq l A a b ihA iha ihb =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, x₀, y₀, hA, ha, hb, hc⟩
      exact ⟨A₀, x₀, y₀, (tyW_congr_cl (ihA r hρ)).mp hA, (elW_congr_cl (iha r hρ)).mp ha,
        (elW_congr_cl (ihb r hρ)).mp hb, hc⟩
    · rintro ⟨A₀, x₀, y₀, hA, ha, hb, hc⟩
      exact ⟨A₀, x₀, y₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (elW_congr_cl (iha r hρ)).mpr ha,
        (elW_congr_cl (ihb r hρ)).mpr hb, hc⟩
  case refl l A a ihA iha =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, x₀, hA, ha, hc⟩
      exact ⟨A₀, x₀, (tyW_congr_cl (ihA r hρ)).mp hA, (elW_congr_cl (iha r hρ)).mp ha, hc⟩
    · rintro ⟨A₀, x₀, hA, ha, hc⟩
      exact ⟨A₀, x₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (elW_congr_cl (iha r hρ)).mpr ha, hc⟩
  case eqRec l₁ l A a C rr b pf ihA iha ihC ihr ihb ihp =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨ℓ, T, x, hr, hc⟩
      exact ⟨ℓ, T, x, (elW_congr_cl (ihr r hρ)).mp hr, hc⟩
    · rintro ⟨ℓ, T, x, hr, hc⟩
      exact ⟨ℓ, T, x, (elW_congr_cl (ihr r hρ)).mpr hr, hc⟩
  case sig l₁ l₂ A B ihA ihB =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, B₀, hA, hB, hc⟩
      exact ⟨A₀, B₀, (tyW_congr_cl (ihA r hρ)).mp hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mp (hB q hq y), hc⟩
    · rintro ⟨A₀, B₀, hA, hB, hc⟩
      exact ⟨A₀, B₀, (tyW_congr_cl (ihA r hρ)).mpr hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mpr (hB q hq y), hc⟩
  case pair l₁ l₂ A B a b ihA ihB iha ihb =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, B₀, a₀, b₀, hA, hB, ha, hb, hc⟩
      exact ⟨A₀, B₀, a₀, b₀, (tyW_congr_cl (ihA r hρ)).mp hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mp (hB q hq y),
        (elW_congr_cl (iha r hρ)).mp ha, (elW_congr_cl (ihb r hρ)).mp hb, hc⟩
    · rintro ⟨A₀, B₀, a₀, b₀, hA, hB, ha, hb, hc⟩
      exact ⟨A₀, B₀, a₀, b₀, (tyW_congr_cl (ihA r hρ)).mpr hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mpr (hB q hq y),
        (elW_congr_cl (iha r hρ)).mpr ha, (elW_congr_cl (ihb r hρ)).mpr hb, hc⟩
  case fst l₁ l₂ A B e ihA ihB ihe =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, B₀, P, hA, hB, he, hc⟩
      exact ⟨A₀, B₀, P, (tyW_congr_cl (ihA r hρ)).mp hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mp (hB q hq y),
        (elW_congr_cl (ihe r hρ)).mp he, hc⟩
    · rintro ⟨A₀, B₀, P, hA, hB, he, hc⟩
      exact ⟨A₀, B₀, P, (tyW_congr_cl (ihA r hρ)).mpr hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mpr (hB q hq y),
        (elW_congr_cl (ihe r hρ)).mpr he, hc⟩
  case snd l₁ l₂ A B e ihA ihB ihe =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨A₀, B₀, P, hA, hB, he, hc⟩
      exact ⟨A₀, B₀, P, (tyW_congr_cl (ihA r hρ)).mp hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mp (hB q hq y),
        (elW_congr_cl (ihe r hρ)).mp he, hc⟩
    · rintro ⟨A₀, B₀, P, hA, hB, he, hc⟩
      exact ⟨A₀, B₀, P, (tyW_congr_cl (ihA r hρ)).mpr hA,
        fun q hq y => (tyW_congr_cl (ihB _ (valueRel_liftR_res r hρ hq _))).mpr (hB q hq y),
        (elW_congr_cl (ihe r hρ)).mpr he, hc⟩
  case quot l A rr ihA ihr =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h0, A₀, r₀, hA, hr, hc⟩
      exact ⟨h0, A₀, r₀, (tyW_congr_cl (ihA r hρ)).mp hA, (elW_congr_cl (ihr r hρ)).mp hr, hc⟩
    · rintro ⟨h0, A₀, r₀, hA, hr, hc⟩
      exact ⟨h0, A₀, r₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (elW_congr_cl (ihr r hρ)).mpr hr, hc⟩
  case quotMk l A rr a ihA ihr iha =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h0, A₀, r₀, a₀, hA, hr, ha, hc⟩
      exact ⟨h0, A₀, r₀, a₀, (tyW_congr_cl (ihA r hρ)).mp hA, (elW_congr_cl (ihr r hρ)).mp hr,
        (elW_congr_cl (iha r hρ)).mp ha, hc⟩
    · rintro ⟨h0, A₀, r₀, a₀, hA, hr, ha, hc⟩
      exact ⟨h0, A₀, r₀, a₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (elW_congr_cl (ihr r hρ)).mpr hr,
        (elW_congr_cl (iha r hρ)).mpr ha, hc⟩
  case quotSound l A rr a b pp ihA ihr iha ihb ihp =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h0, A₀, r₀, a₀, b₀, w, hA, hr, ha, hb, hc⟩
      exact ⟨h0, A₀, r₀, a₀, b₀, w, (tyW_congr_cl (ihA r hρ)).mp hA, (elW_congr_cl (ihr r hρ)).mp hr,
        (elW_congr_cl (iha r hρ)).mp ha, (elW_congr_cl (ihb r hρ)).mp hb, hc⟩
    · rintro ⟨h0, A₀, r₀, a₀, b₀, w, hA, hr, ha, hb, hc⟩
      exact ⟨h0, A₀, r₀, a₀, b₀, w, (tyW_congr_cl (ihA r hρ)).mpr hA, (elW_congr_cl (ihr r hρ)).mpr hr,
        (elW_congr_cl (iha r hρ)).mpr ha, (elW_congr_cl (ihb r hρ)).mpr hb, hc⟩
  case quotLift l l₂ A rr B f hh q ihA ihr ihB ihf ihh ihq =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h0, A₀, r₀, B₀, F, hf, x₀, hA, hr, hB, hF, he, hc⟩
      exact ⟨h0, A₀, r₀, B₀, F, hf, x₀, (tyW_congr_cl (ihA r hρ)).mp hA, (elW_congr_cl (ihr r hρ)).mp hr,
        (tyW_congr_cl (ihB r hρ)).mp hB, (elW_congr_cl (ihf r hρ)).mp hF, (elW_congr_cl (ihq r hρ)).mp he, hc⟩
    · rintro ⟨h0, A₀, r₀, B₀, F, hf, x₀, hA, hr, hB, hF, he, hc⟩
      exact ⟨h0, A₀, r₀, B₀, F, hf, x₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (elW_congr_cl (ihr r hρ)).mpr hr,
        (tyW_congr_cl (ihB r hρ)).mpr hB, (elW_congr_cl (ihf r hρ)).mpr hF, (elW_congr_cl (ihq r hρ)).mpr he, hc⟩
  case quotInd l A rr β hh q ihA ihr ihβ ihh ihq =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h0, A₀, r₀, β₀, x₀, w, hA, hr, hβ, he, hc⟩
      exact ⟨h0, A₀, r₀, β₀, x₀, w, (tyW_congr_cl (ihA r hρ)).mp hA, (elW_congr_cl (ihr r hρ)).mp hr,
        fun q hq y => (tyW_congr_cl (ihβ _ (valueRel_liftR_res r hρ hq _))).mp (hβ q hq y),
        (elW_congr_cl (ihq r hρ)).mp he, hc⟩
    · rintro ⟨h0, A₀, r₀, β₀, x₀, w, hA, hr, hβ, he, hc⟩
      exact ⟨h0, A₀, r₀, β₀, x₀, w, (tyW_congr_cl (ihA r hρ)).mpr hA, (elW_congr_cl (ihr r hρ)).mpr hr,
        fun q hq y => (tyW_congr_cl (ihβ _ (valueRel_liftR_res r hρ hq _))).mpr (hβ q hq y),
        (elW_congr_cl (ihq r hρ)).mpr he, hc⟩
  case sum l A B ihA ihB =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h₀, A₀, B₀, hA, hB, hc⟩
      exact ⟨h₀, A₀, B₀, (tyW_congr_cl (ihA r hρ)).mp hA, (tyW_congr_cl (ihB r hρ)).mp hB, hc⟩
    · rintro ⟨h₀, A₀, B₀, hA, hB, hc⟩
      exact ⟨h₀, A₀, B₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (tyW_congr_cl (ihB r hρ)).mpr hB, hc⟩
  case inl l A B a ihA ihB iha =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h₀, A₀, B₀, a₀, hA, hB, ha, hc⟩
      exact ⟨h₀, A₀, B₀, a₀, (tyW_congr_cl (ihA r hρ)).mp hA, (tyW_congr_cl (ihB r hρ)).mp hB,
        (elW_congr_cl (iha r hρ)).mp ha, hc⟩
    · rintro ⟨h₀, A₀, B₀, a₀, hA, hB, ha, hc⟩
      exact ⟨h₀, A₀, B₀, a₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (tyW_congr_cl (ihB r hρ)).mpr hB,
        (elW_congr_cl (iha r hρ)).mpr ha, hc⟩
  case inr l A B b ihA ihB ihb =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h₀, A₀, B₀, b₀, hA, hB, hb, hc⟩
      exact ⟨h₀, A₀, B₀, b₀, (tyW_congr_cl (ihA r hρ)).mp hA, (tyW_congr_cl (ihB r hρ)).mp hB,
        (elW_congr_cl (ihb r hρ)).mp hb, hc⟩
    · rintro ⟨h₀, A₀, B₀, b₀, hA, hB, hb, hc⟩
      exact ⟨h₀, A₀, B₀, b₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (tyW_congr_cl (ihB r hρ)).mpr hB,
        (elW_congr_cl (ihb r hρ)).mpr hb, hc⟩
  case sumRec l l' A B C c₁ c₂ e ihA ihB ihC ihc₁ ihc₂ ihe =>
    intro _ r p ρ ρ' hρ
    refine cl_congr_of_iff (fun c => ⟨?_, ?_⟩)
    · rintro ⟨h₀, A₀, B₀, C₀, L, R, s₀, hA, hB, hC, h₁, h₂, he, hc⟩
      exact ⟨h₀, A₀, B₀, C₀, L, R, s₀, (tyW_congr_cl (ihA r hρ)).mp hA, (tyW_congr_cl (ihB r hρ)).mp hB,
        fun q hq y => (tyW_congr_cl (ihC _ (valueRel_liftR_res r hρ hq _))).mp (hC q hq y),
        fun q hq y => (elW_congr_cl (ihc₁ _ (valueRel_liftR_res r hρ hq _))).mp (h₁ q hq y),
        fun q hq y => (elW_congr_cl (ihc₂ _ (valueRel_liftR_res r hρ hq _))).mp (h₂ q hq y),
        (elW_congr_cl (ihe r hρ)).mp he, hc⟩
    · rintro ⟨h₀, A₀, B₀, C₀, L, R, s₀, hA, hB, hC, h₁, h₂, he, hc⟩
      exact ⟨h₀, A₀, B₀, C₀, L, R, s₀, (tyW_congr_cl (ihA r hρ)).mpr hA, (tyW_congr_cl (ihB r hρ)).mpr hB,
        fun q hq y => (tyW_congr_cl (ihC _ (valueRel_liftR_res r hρ hq _))).mpr (hC q hq y),
        fun q hq y => (elW_congr_cl (ihc₁ _ (valueRel_liftR_res r hρ hq _))).mpr (h₁ q hq y),
        fun q hq y => (elW_congr_cl (ihc₂ _ (valueRel_liftR_res r hρ hq _))).mpr (h₂ q hq y),
        (elW_congr_cl (ihe r hρ)).mpr he, hc⟩
  case unit l =>
    intro _ r p ρ ρ' hρ
    exact cl_congr_of_iff (fun _ => Iff.rfl)
  case star l =>
    intro _ r p ρ ρ' hρ
    exact cl_congr_of_iff (fun _ => Iff.rfl)

/-- info: 'SheafModel.Full.canon_ren' does not depend on any axioms -/
#guard_msgs in
#print axioms SheafModel.Full.canon_ren

end Full

end SheafModel
