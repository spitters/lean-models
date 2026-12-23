/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.StageClosed

/-!
# Condensation reduced to the size of the hull

The statements are relative to `[Truth]` and over a universe `M : UnivC V S`; the classical ones are
recovered at `UnivC.classic em uc o`.

For `x ∈ L_α`, a subset `s ⊆ x` in `L_δ` (`α ≤ δ`), let `X` be the stage-closed Skolem hull of
`L_α ∪ {s}` in `L_δ` (`StageHull`). Its collapse is onto a stage `L_γ`
(`condensation_iso_stageClosed`), it is the identity on `L_α` (`coll_fix`: `L_α` is transitive
and contained in `X`), and it sends `s` to `s` (the members of `s` lie in `L_α`). Hence
(`condensation_reduce`): **`s ∈ L_γ`, and `L_α ⊆ L_γ`, for `γ ≤ δ` the height of the collapse of
the hull.** `L.Condensation` follows once `γ ≤ v` for every `v > α` with no surjection from the ordinal
of `α` onto that of `v` (the size of the hull inside `L W`): `condensation_of_height`.

Counterpart: Devlin, *Constructibility*, II.5, proof of Theorem 5.5 (`L ⊨ GCH`): the collapse fixes
the transitive part of the hull and the subset; Jech, *Set Theory*, Lemma 13.17 and Theorem 13.20.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.UnivC

open Truth Constructible.Univ

variable [Truth] {V S : Type u} {M : UnivC V S}

/-- **The collapse fixes a transitive part of `X`**: if every set of `L_α` is in `X` and `X ∩ L_w`
collapses (`Good w γ`) with `α ≤ w`, the collapse is the identity on `L_α`. -/
theorem coll_fix {X : S → Prop} {w γ α : V} (hg : M.Good X w γ) (hαw : M.o.le α w)
    (hα : ∀ z, M.stageLt α z → X z) : ∀ z, M.stageLt α z → M.coll X z = z := by
  have := M.eqS_closed
  intro z
  refine M.mem_wf.induction (C := fun z => M.stageLt α z → M.coll X z = z) z fun z ih hz => ?_
  apply M.ext
  intro t
  rw [hg.spec z (hα z hz) (M.stageLt_mono hαw hz)]
  constructor
  · intro h
    jobtain ⟨t', _, ht'z, rfl⟩ := h
    rw [ih t' ht'z (M.trans_stage hz ht'z)]
    exact ht'z
  · intro htz
    exact ret ⟨t, hα t (M.trans_stage hz htz), htz, (ih t htz (M.trans_stage hz htz)).symm⟩

variable (M)

/-- The base of the hull: `L_α` and `s`. -/
def hullBase (α : V) (s : S) (y : S) : Prop := J (M.stageLt α y ∨ y = s)

/-- **Condensation with the collapse**: for `s ⊆ L_α` in `L_δ`
(`α ≤ δ`), the stage-closed hull of `L_α ∪ {s}` in `L_δ` collapses onto some `L_γ`, `γ ≤ δ`, with
`L_α ⊆ L_γ` and `s ∈ L_γ`. -/
theorem condensation_good {α δ : V} (hαδ : M.o.le α δ) {s : S} (hs : ∀ t, M.mem t s → M.stageLt α t)
    (hsδ : M.stageLt δ s) :
    J (∃ γ, M.o.le γ δ ∧ M.Good (M.StageHull δ (M.hullBase α s)) δ γ ∧
      (∀ z, M.stageLt α z → M.stageLt γ z) ∧ M.stageLt γ s) := by
  have := M.eqS_closed
  let X := M.StageHull δ (M.hullBase α s)
  have hX := M.stageHull_elem δ (M.hullBase α s)
  jobtain ⟨γ, hγ, hg⟩ := good_all hX (M.stageHull_stageClosed δ (M.hullBase α s)) δ
  have hαX : ∀ z, M.stageLt α z → X z := fun z hz => .base (ret (Or.inl hz)) (M.stageLt_mono hαδ hz)
  have hsX : X s := .base (ret (Or.inr rfl)) hsδ
  have hfix := coll_fix hg hαδ hαX
  -- the collapse of `s` is `s`
  have hcs : M.coll X s = s := by
    apply M.ext
    intro t
    rw [hg.spec s hsX hsδ]
    constructor
    · intro h
      jobtain ⟨t', _, ht's, rfl⟩ := h
      rw [hfix t' (hs t' ht's)]
      exact ht's
    · intro hts
      have htα := hs t hts
      exact ret ⟨t, hαX t htα, hts, (hfix t htα).symm⟩
  refine ret ⟨γ, hγ, hg, ?_, ?_⟩
  · intro z hz
    have := hg.into z (hαX z hz) (M.stageLt_mono hαδ hz)
    rwa [hfix z hz] at this
  · have := hg.into s hsX hsδ
    rwa [hcs] at this

/-- **Condensation, reduced to the height of the collapse**: the same for `s ⊆ x ∈ L_α`, with an isomorphism. -/
theorem condensation_reduce {α δ : V} (hαδ : M.o.le α δ) {x s : S} (hx : M.stageLt α x)
    (hs : M.Subset s x) (hsδ : M.stageLt δ s) :
    J (∃ γ, M.o.le γ δ ∧ M.IsoStage (M.StageHull δ (M.hullBase α s)) γ ∧
      (∀ z, M.stageLt α z → M.stageLt γ z) ∧ M.stageLt γ s) :=
  map (fun ⟨γ, hγ, hg, h⟩ => ⟨γ, hγ, hg.isoStage (M.stageHull_elem δ (M.hullBase α s)).1, h⟩)
    (M.condensation_good hαδ (fun t ht => M.trans_stage hx (hs t ht)) hsδ)

/-- **`Condensation` from the height bound**: suppose that, whenever the limits are unbounded and `α` is
infinite, every stage isomorphic to a hull of `condensation_reduce` (taken in a limit stage that contains
`s`) is at most every `v > α` with no surjection from the ordinal of `α` onto that of `v`. Then
condensation holds. -/
theorem condensation_of_height
    (hheight : (∀ d, J (∃ e, M.o.lt d e ∧ M.o.IsLimit e)) →
      ∀ (α δ v γ : V) (x s : S), M.InfStage α → M.o.le α δ → M.o.IsLimit δ → M.stageLt α x →
        M.Subset s x → M.stageLt δ s → M.IsoStage (M.StageHull δ (M.hullBase α s)) γ →
        M.o.lt α v → (∀ f, M.Surj f (M.ordL α) (M.ordL v) → J False) → M.o.le γ v) :
    M.Condensation := by
  intro hlim α v x s hinf hαv hx hs hnv
  -- a limit stage above `α` and the stage of `s`
  jobtain ⟨n, rfl⟩ := M.denote_surj s
  jobtain ⟨d, hαd, hnd, _⟩ := M.o.exists_max α (M.stage n)
  jobtain ⟨δ, hdδ, hδ⟩ := hlim d
  have hαδ : M.o.le α δ := M.o.le_of_lt (M.o.lt_of_le_of_lt hαd hdδ)
  have hsδ : M.stageLt δ (M.denote n) := ret ⟨n, rfl, M.o.lt_of_le_of_lt hnd hdδ⟩
  jobtain ⟨γ, _, hiso, _, hsγ⟩ := M.condensation_reduce hαδ hx hs hsδ
  exact M.stageLt_mono (hheight hlim α δ v γ x (M.denote n) hinf hαδ hδ hx hs hsδ hiso hαv hnv) hsγ

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)

/-- **The collapse fixes a transitive part of `X`**: if every set of `L_α` is in `X` and `X ∩ L_w`
collapses (`Good w γ`) with `α ≤ w`, the collapse is the identity on `L_α`. -/
theorem coll_fix {X : L o → Prop} {w γ α : W} (hg : Good o em uc X w γ) (hαw : o.le α w)
    (hα : ∀ z, stageLt o α z → X z) : ∀ z, stageLt o α z → coll o em uc X z = z := by
  recover em => UnivC.coll_fix (α := α) ((good_classic o em uc X w γ).2 hg) hαw hα

/-- The base of the hull: `L_α` and `s`. -/
def hullBase (α : W) (s : L o) (y : L o) : Prop := stageLt o α y ∨ y = s

include em uc in
/-- **Condensation, reduced to the height of the collapse**: for `x ∈ L_α` and `s ⊆ x` in `L_δ`
(`α ≤ δ`), the stage-closed hull of `L_α ∪ {s}` in `L_δ` is isomorphic to some `L_γ`, `γ ≤ δ`, with
`L_α ⊆ L_γ` and `s ∈ L_γ`. -/
theorem condensation_reduce {α δ : W} (hαδ : o.le α δ) {x s : L o} (hx : stageLt o α x)
    (hs : Subset o s x) (hsδ : stageLt o δ s) :
    ∃ γ, o.le γ δ ∧ IsoStage o (StageHull o em uc δ (hullBase o α s)) γ ∧
      (∀ z, stageLt o α z → stageLt o γ z) ∧ stageLt o γ s := by
  rw [stageHull_eq]
  recover em => (UnivC.classic em uc o).condensation_reduce (α := α) (δ := δ) hαδ (x := x) (s := s) hx hs hsδ

include em uc in
/-- **`L.Condensation` from the height bound**: suppose that, whenever the limits are unbounded and `α` is
infinite, every stage isomorphic to a hull of `condensation_reduce` (taken in a limit stage that contains
`s`) is at most every `v > α` with no surjection from the ordinal of `α` onto that of `v`. Then
condensation holds. -/
theorem condensation_of_height
    (hheight : (∀ d : W, ∃ e, o.lt d e ∧ o.IsLimit e) →
      ∀ (α δ v γ : W) (x s : L o), InfStage o α → o.le α δ → o.IsLimit δ → stageLt o α x →
        Subset o s x → stageLt o δ s → IsoStage o (StageHull o em uc δ (hullBase o α s)) γ →
        o.lt α v → (∀ f, ¬ Surj o f (ordL o α) (ordL o v)) → o.le γ v) :
    Condensation o := by
  simp only [stageHull_eq] at hheight
  recover em => (UnivC.classic em uc o).condensation_of_height (by recover hheight)

end L

end Constructible.Hierarchy
