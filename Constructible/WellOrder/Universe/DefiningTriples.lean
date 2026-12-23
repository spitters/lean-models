/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.DefiningTriples
import Constructible.WellOrder.Universe.Shortlex

/-!
# The defining triples of `Def(A)` as a set, inside a universe

The general form of `Constructible.WellOrder.DefiningTriples`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.

With the satisfaction relation `T` of `A`, its valuations `X`, the codes `K` and `D = Def(A)`,
the triples `((x, c), a)` with `x ∈ D` defined over `A` by the formula coded by `c` with the valuation coded by `a`
form a set (`NatStages.exists_defTripleSet`, by `Δ₀` separation with `defTripleF`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form defTripleF delta0_defTripleF renDT consF_vlt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- The meaning of `defTripleF`. -/
theorem sat_defTripleF (p D A T X K : S) :
    M.SatU defTripleF [p, D, A, T, X, K, N.omega, N.numeral 0] ↔
      J (∃ x, M.mem x D ∧ ∃ c, M.mem c K ∧ ∃ a, M.mem a X ∧
        (J (∃ u, M.mem u p ∧ ∃ q, M.mem q u ∧ M.IsPair q x c ∧ M.IsPair p q a) ∧
        (∀ z, M.mem z x → M.mem z A) ∧
        ∀ z, M.mem z A → (M.mem z x ↔ J (∃ s', M.mem s' X ∧
          M.ConsSem s' z a N.omega A (N.numeral 0) ∧ M.Rel T c s')))) :=
  satJ_bex rfl fun x => satJ_bex rfl fun c => satJ_bex rfl fun a => satJ_of (and_congr
    (satJ_bex rfl fun u => satJ_bex rfl fun q =>
      satJ_and (M.satJ_fPair noLast rfl rfl rfl) (M.satJ_fPair noLast rfl rfl rfl))
    (and_congr (satU_ball rfl fun z => satU_mem rfl rfl)
      (satU_ball rfl fun z => satU_iff (satU_mem rfl rfl) (satJ_bex rfl fun s' =>
        satJ_and (satJ_of (satU_rename_lt 6 [s', z, a, N.omega, A, N.numeral 0] consF_vlt
          (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)
          (M.sat_consF noLast s' z a N.omega A (N.numeral 0)))) (M.satJ_fRel noLast rfl rfl rfl)))))

/-- **The meaning of `defTripleF`** with the satisfaction relation `T`, the valuations `X`, the codes `K`
and `D = Def(A)`: the triples `((x, c), a)` such that the formula coded by `c` defines `x` over
`A` with the valuation coded by `a`. -/
theorem sat_defTripleF_iff {A T X K D : S}
    (hT : ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v))
    (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) (hD : ∀ y, M.mem y D ↔ M.DefMem A y) (p : S) :
    M.SatU defTripleF [p, D, A, T, X, K, N.omega, N.numeral 0] ↔
      J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y A) ∧
        ∀ z, M.mem z x ↔ M.mem z A ∧ M.SatIn A φ (z :: av)) := by
  rw [N.sat_defTripleF noLast]
  -- the clauses with `T` and `X` mean satisfaction
  have key : ∀ (φ : Form) (c a : S) (av : List S), N.IsCode c φ → N.IsValCode a av →
      (∀ x ∈ av, M.mem x A) → ∀ z, M.mem z A →
        (J (∃ s', M.mem s' X ∧ M.ConsSem s' z a N.omega A (N.numeral 0) ∧ M.Rel T c s') ↔
          M.SatIn A φ (z :: av)) := by
    intro φ c a av hc ha hav z hz
    have hzav : ∀ x ∈ z :: av, M.mem x A := by
      intro x hx
      cases hx with
      | head => exact hz
      | tail _ hx => exact hav x hx
    constructor
    · intro h
      jobtain ⟨s', _, hcons, hrel⟩ := h
      exact (hT φ c s' (z :: av) hc ((N.consF_iff noLast ha hav).1 hcons) hzav).1 hrel
    · intro hsat
      jobtain ⟨s', hs'⟩ := hcode (z :: av) hzav
      exact ret ⟨s', (hX s').2 (ret ⟨_, hzav, hs'⟩), (N.consF_iff noLast ha hav).2 hs',
        (hT φ c s' (z :: av) hc hs' hzav).2 hsat⟩
  constructor
  · intro h
    jobtain ⟨x, hxD, c, hcK, a, haX, hu, hsub, hdef⟩ := h
    jobtain ⟨u, _, q, _, hq, hp⟩ := hu
    jobtain ⟨φ, hφ⟩ := (hK c).1 hcK
    jobtain ⟨av, hav, ha⟩ := (hX a).1 haX
    refine ret ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, fun z => ?_⟩
    constructor
    · intro hz
      exact ⟨hsub z hz, (key φ c a av hφ ha hav z (hsub z hz)).1 ((hdef z (hsub z hz)).1 hz)⟩
    · rintro ⟨hzM, hsat⟩
      exact (hdef z hzM).2 ((key φ c a av hφ ha hav z hzM).2 hsat)
  · intro h
    jobtain ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩ := h
    have hxD : M.mem x D := (hD x).2 (ret ⟨φ, av, hav, hx⟩)
    have hcK : M.mem c K := (hK c).2 (ret ⟨φ, hφ⟩)
    have haX : M.mem a X := (hX a).2 (ret ⟨av, hav, ha⟩)
    refine ret ⟨x, hxD, c, hcK, a, haX, ?_, fun z hz => ((hx z).1 hz).1, fun z hzM => ?_⟩
    · jobtain ⟨sg, hsg⟩ := M.exists_single noLast q
      exact ret ⟨sg, (hp sg).2 (ret (Or.inl hsg)), q, (hsg q).2 rfl, hq, hp⟩
    · rw [key φ c a av hφ ha hav z hzM, hx z]
      exact ⟨fun h => h.2, fun h => ⟨hzM, h⟩⟩

/-- **The defining triples of `Def(A)` form a set**: with the satisfaction relation `T`, the
valuations `X`, the codes `K` and `D = Def(A)`, the triples `((x, c), a)` such that the formula
coded by `c` defines `x` over `A` with the valuation coded by `a` are the members of a set. -/
theorem exists_defTripleSet {A T X K D : S}
    (hT : ∀ ψ d s v, N.IsCode d ψ → N.IsValCode s v → (∀ x ∈ v, M.mem x A) →
      (M.Rel T d s ↔ M.SatIn A ψ v))
    (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) (hD : ∀ y, M.mem y D ↔ M.DefMem A y) :
    J (∃ DT, ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y A) ∧
        ∀ z, M.mem z x ↔ M.mem z A ∧ M.SatIn A φ (z :: av))) := by
  -- a stage containing all candidate triples
  have hv : J (∃ v, M.stageLt v D ∧ M.stageLt v K ∧ M.stageLt v X) := by
    jobtain ⟨v₁, h₁⟩ := M.exists_stage noLast D
    jobtain ⟨v₂, h₂⟩ := M.exists_stage noLast K
    jobtain ⟨v₃, h₃⟩ := M.exists_stage noLast X
    jobtain ⟨v₁₂, a1, a2, _⟩ := M.o.exists_max v₁ v₂
    jobtain ⟨v, b1, b2, _⟩ := M.o.exists_max v₁₂ v₃
    exact ret ⟨v, M.stageLt_mono b1 (M.stageLt_mono a1 h₁), M.stageLt_mono b1 (M.stageLt_mono a2 h₂),
      M.stageLt_mono b2 h₃⟩
  jobtain ⟨v, hDv, hKv, hXv⟩ := hv
  jobtain ⟨y₁, hy₁⟩ := noLast v
  jobtain ⟨v₁, hs₁, _⟩ := M.exists_isSucc hy₁
  jobtain ⟨y₂, hy₂⟩ := noLast v₁
  jobtain ⟨v₂, hs₂, _⟩ := M.exists_isSucc hy₂
  jobtain ⟨y₃, hy₃⟩ := noLast v₂
  jobtain ⟨v₃, hs₃, _⟩ := M.exists_isSucc hy₃
  jobtain ⟨y₄, hy₄⟩ := noLast v₃
  jobtain ⟨v₄, hs₄, _⟩ := M.exists_isSucc hy₄
  jobtain ⟨DT, hDT⟩ := M.zf_sep_delta0 noLast defTripleF delta0_defTripleF [D, A, T, X, K, N.omega, N.numeral 0]
    (M.stageSet v₄)
  refine ret ⟨DT, fun p => ?_⟩
  rw [hDT p, N.sat_defTripleF_iff noLast hT hX hcode hK hD p]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jobtain ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩ := h
  have hxD : M.mem x D := (hD x).2 (ret ⟨φ, av, hav, hx⟩)
  have hcK : M.mem c K := (hK c).2 (ret ⟨φ, hφ⟩)
  have haX : M.mem a X := (hX a).2 (ret ⟨av, hav, ha⟩)
  have hxv := M.trans_stage hDv hxD
  have hcv := M.trans_stage hKv hcK
  have hav' := M.trans_stage hXv haX
  jobtain ⟨q', hq', hq'v⟩ := M.pair_succ2 hs₁ hs₂ hxv hcv
  have hqv : M.stageLt v₂ q := M.pair_unique hq' hq ▸ hq'v
  have hav₂ : M.stageLt v₂ a := M.stageLt_mono (M.o.le_of_lt (M.o.trans hs₁.1 hs₂.1)) hav'
  jobtain ⟨p', hp', hp'v⟩ := M.pair_succ2 hs₃ hs₄ hqv hav₂
  have hpv : M.stageLt v₄ p := M.pair_unique hp' hp ▸ hp'v
  exact (M.mem_stageSet v₄ p).2 hpv

end Constructible.Univ.NatStages
