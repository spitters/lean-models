/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.OrderFormula
import Constructible.OrdinalCases

/-!
# A well-order of each set as an element of `L W`

`L.IsLtSetOn x R`: `R` is the set of pairs `(a, b)` of members of `x` with `a <_L b`.
`L.exists_isLtSetOn`: under the hypotheses of `L.exists_exactLt_all` (limit stages unbounded, the nonzero
ones at or above the stage of `ω`), every `x ∈ L W` has such an `R`, by `Δ₀` separation from the set
that is exactly `<_L` on a stage holding `x`. `L.isWellOrder_ltSetOn`: `R` is a strict well-order of the members of
`x` (irreflexive, transitive, total, and every nonempty subset of `x` in `L W` has an `R`-least
member).

Counterpart: Jech, *Set Theory*, Theorem 13.18 (`L` has a definable well-order, so `L ⊨ AC`);
Kunen, *Set Theory*, VI.4.
-/

namespace Constructible.Hierarchy

universe u

/-- Over `[ξ, f]`: no `y` with `(ξ, y) ∈ f` has `ξ ∈ y`. -/
def cantorDiagF : Form := .neg (Form.bex 1 (Form.bex 0 (Form.bex 0 (.and (Form.fPair 2 3 0) (.mem 3 0)))))

/-- Over `[p, x]`: `p = (a, b)` with `a, b ∈ x`. -/
def pairInF : Form := Form.bex 1 (Form.bex 2 (Form.fPair 2 1 0))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `R` is the set of pairs `(a, b)` of members of `x` with `a <_L b`. -/
def IsLtSetOn (x R : L o) : Prop :=
  ∀ p, mem o p R ↔ ∃ a b, mem o a x ∧ mem o b x ∧ IsPair o p a b ∧ lt o a b

include em noLast in
theorem sat_pairInF (p x : L o) :
    SatR (fun _ => True) (mem o) Eq pairInF [p, x] ↔
      ∃ a b, mem o a x ∧ mem o b x ∧ IsPair o p a b := by
  rw [pairInF, SatR_bex (y := x) rfl]
  refine exists_congr fun a => ?_
  simp only [true_and]
  rw [SatR_bex (y := x) rfl]
  constructor
  · rintro ⟨hax, b, -, hbx, h⟩
    exact ⟨b, hax, hbx, (sat_fPair o em noLast rfl rfl rfl).1 h⟩
  · rintro ⟨b, hax, hbx, h⟩
    exact ⟨hax, b, trivial, hbx, (sat_fPair o em noLast rfl rfl rfl).2 h⟩

include em noLast in
/-- **A well-order of each set as an element of `L W`**: when limit stages are unbounded and the
nonzero ones lie at or above the stage of `ω`, for every `x` the pairs `(a, b)` with `a, b ∈ x` and
`a <_L b` form a set `R`. -/
theorem exists_isLtSetOn (hom_lim : OmegaLeLimits S) (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) (x : L o) :
    ∃ R : L o, IsLtSetOn x R := by
  obtain ⟨v, hxv⟩ := exists_stage o noLast x
  obtain ⟨R₀, hR₀⟩ := exists_exactLt_all em noLast S hom_lim hlim v
  obtain ⟨R, hR⟩ := zf_sep_delta0 o noLast pairInF
    (Form.delta0_bex (Form.delta0_bex (Form.delta0_fPair 2 1 0))) [x] R₀
  refine ⟨R, fun p => ?_⟩
  rw [hR p, sat_pairInF em noLast]
  constructor
  · rintro ⟨hpR₀, a, b, hax, hbx, hpab⟩
    obtain ⟨a', b', -, -, hpab', hlt⟩ := (hR₀ p).1 hpR₀
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpab hpab'
    exact ⟨a, b, hax, hbx, hpab, hlt⟩
  · rintro ⟨a, b, hax, hbx, hpab, hlt⟩
    exact ⟨(hR₀ p).2 ⟨a, b, trans_stage o hxv hax, trans_stage o hxv hbx, hpab, hlt⟩, a, b, hax,
      hbx, hpab⟩

include em noLast in
/-- The relation of `L.IsLtSetOn x R` on the members of `x` is `<_L`. -/
theorem rel_isLtSetOn {x R : L o} (hR : IsLtSetOn x R) {a b : L o} (ha : mem o a x) (hb : mem o b x) :
    Rel o R a b ↔ lt o a b := by
  constructor
  · rintro ⟨p, hp, hpab⟩
    obtain ⟨a', b', -, -, hpab', hlt⟩ := (hR p).1 hp
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpab hpab'
    exact hlt
  · intro hlt
    obtain ⟨p, hp⟩ := exists_pair o em noLast a b
    exact ⟨p, (hR p).2 ⟨a, b, ha, hb, hp, hlt⟩, hp⟩

include em noLast in
/-- **The set of `L.IsLtSetOn x R` is a strict well-order of `x`**: its pairs have members of `x`
as components; it is irreflexive, transitive and total on `x`; every nonempty subset of `x` in
`L W` has an `R`-least member. -/
theorem isWellOrder_ltSetOn {x R : L o} (hR : IsLtSetOn x R) :
    (∀ p, mem o p R → ∃ a b, mem o a x ∧ mem o b x ∧ IsPair o p a b) ∧
    (∀ a, mem o a x → ¬ Rel o R a a) ∧
    (∀ a b c, mem o a x → mem o b x → mem o c x → Rel o R a b → Rel o R b c → Rel o R a c) ∧
    (∀ a b, mem o a x → mem o b x → Rel o R a b ∨ a = b ∨ Rel o R b a) ∧
    (∀ y, (∀ z, mem o z y → mem o z x) → (∃ z, mem o z y) →
      ∃ m, mem o m y ∧ ∀ z, mem o z y → ¬ Rel o R z m) := by
  obtain ⟨hwf, htr, htri⟩ := lt_wellOrder o em
  have irr : ∀ a : L o, ¬ lt o a a := by
    intro a h
    obtain ⟨m, rfl, hm⟩ := exists_min em (lt o) hwf (fun z => z = a) ⟨a, rfl⟩
    exact hm m rfl h
  refine ⟨fun p hp => ?_, fun a ha h => ?_, fun a b c ha hb hc h1 h2 => ?_, fun a b ha hb => ?_,
    fun y hyx hne => ?_⟩
  · obtain ⟨a, b, ha, hb, hpab, -⟩ := (hR p).1 hp
    exact ⟨a, b, ha, hb, hpab⟩
  · exact irr a ((rel_isLtSetOn em noLast hR ha ha).1 h)
  · exact (rel_isLtSetOn em noLast hR ha hc).2
      (htr ((rel_isLtSetOn em noLast hR ha hb).1 h1) ((rel_isLtSetOn em noLast hR hb hc).1 h2))
  · rcases htri a b with h | h | h
    · exact Or.inl ((rel_isLtSetOn em noLast hR ha hb).2 h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((rel_isLtSetOn em noLast hR hb ha).2 h))
  · obtain ⟨m, hmy, hm⟩ := exists_min em (lt o) hwf (fun z => mem o z y) hne
    exact ⟨m, hmy, fun z hz h => hm z hz ((rel_isLtSetOn em noLast hR (hyx z hz) (hyx m hmy)).1 h)⟩

include em noLast in
theorem sat_cantorDiagF (ξ f : L o) :
    SatR (fun _ => True) (mem o) Eq cantorDiagF [ξ, f] ↔ ¬ ∃ y, Rel o f ξ y ∧ mem o ξ y := by
  rw [cantorDiagF, SatR_neg]
  refine not_congr ?_
  rw [SatR_bex (y := f) rfl]
  constructor
  · rintro ⟨p, -, hp, h⟩
    rw [SatR_bex (y := p) rfl] at h
    obtain ⟨u, -, hu, h⟩ := h
    rw [SatR_bex (y := u) rfl] at h
    obtain ⟨y, -, -, h⟩ := h
    rw [SatR_and, sat_fPair o em noLast rfl rfl rfl, SatR_mem_at rfl rfl] at h
    exact ⟨y, ⟨p, hp, h.1⟩, h.2⟩
  · rintro ⟨y, hrel, hξy⟩
    obtain ⟨p, hp, u, hu, hyu, hpair⟩ := (rel_iff_chain em noLast).1 hrel
    refine ⟨p, trivial, hp, ?_⟩
    rw [SatR_bex (y := p) rfl]
    refine ⟨u, trivial, hu, ?_⟩
    rw [SatR_bex (y := u) rfl]
    refine ⟨y, trivial, hyu, ?_⟩
    rw [SatR_and, sat_fPair o em noLast rfl rfl rfl, SatR_mem_at rfl rfl]
    exact ⟨hpair, hξy⟩

include em noLast in
/-- **Cantor's theorem in `L W`**: no `f ∈ L W` maps `μ` onto `𝒫(μ) ∩ L W` (the diagonal set
`{ξ ∈ μ | ξ ∉ f(ξ)}` is a set of `L W` by `Δ₀` separation). -/
theorem not_surj_pow {μ P f : L o} (hP : IsPowSet o P μ) : ¬ Surj o f μ P := by
  rintro ⟨⟨-, -, hfun⟩, hsurj⟩
  have hφ : Form.Delta0 cantorDiagF :=
    .neg (Form.delta0_bex (Form.delta0_bex (Form.delta0_bex (.and (Form.delta0_fPair 2 3 0)
      (.mem 3 0)))))
  obtain ⟨Dg, hDg⟩ := zf_sep_delta0 o noLast cantorDiagF hφ [f] μ
  have hDgP : mem o Dg P := (hP Dg).2 fun z hz => ((hDg z).1 hz).1
  obtain ⟨ξ, hξ, hrel⟩ := hsurj Dg hDgP
  have hD := hDg ξ
  rw [sat_cantorDiagF em noLast] at hD
  have key : mem o ξ Dg ↔ ¬ mem o ξ Dg := by
    constructor
    · intro hin hin'
      exact (hD.1 hin).2 ⟨Dg, hrel, hin'⟩
    · intro h
      refine hD.2 ⟨hξ, ?_⟩
      rintro ⟨y, hy, hξy⟩
      obtain rfl := hfun ξ Dg y hrel hy
      exact h hξy
  rcases em (mem o ξ Dg) with h | h
  · exact key.1 h h
  · exact h (key.2 h)

end L

end Constructible.Hierarchy
