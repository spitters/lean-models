/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.OfSet

/-!
# `κ⁺ ≤ 2^κ` from an enumeration of the power set

`L.lePow_of_enum`: if `𝒫(κ) ∩ L W` is a set `P` enumerated by an ordinal `θ` (a bijection
`g ∈ L W` from `θ` onto `P`), then every ordinal `ρ` whose nonzero members are images of `κ`
(in particular `ρ = κ⁺`, the least nonzero ordinal that is no image of `κ`) injects into `P`:
`ρ ≤ 2^κ` (`L.LePow ρ κ`). The proof is Cantor's diagonal argument (`L.not_surj_pow`) applied to
`g ∘ f` for a surjection `f : κ → α`, `α ∈ ρ` outside `θ`, without forming the composite; then
`g` restricted to `ρ`.

The enumeration itself (the order type of `(P, <_L)`, a well-order in `L W` by
`L.exists_isLtSetOn`) is constructed in `Constructible.WellOrder.Enumeration`.

Counterpart: Jech, *Set Theory*, Theorem 3.16 (Hartogs) and Theorem 5.1 (Cantor); Kunen,
*Set Theory*, I.10.
-/

namespace Constructible.Hierarchy

universe u

/-- Over `[ξ, f, g, θ]`: some `y` with `(ξ, y) ∈ f` has `y ∈ θ` and no `z` with `(y, z) ∈ g`
has `ξ ∈ z`. -/
def cantorDiagCompF : Form :=
  Form.bex 1 (Form.bex 0 (Form.bex 0 (.and (Form.fPair 2 3 0) (.and (.mem 0 6)
    (.neg (Form.bex 5 (Form.bex 0 (Form.bex 0 (.and (Form.fPair 2 3 0) (.mem 6 0))))))))))

/-- Over `[p, ρ]`: `p = (a, b)` with `a ∈ ρ`. -/
def resF : Form := Form.bex 1 (Form.bex 1 (Form.bex 0 (Form.fPair 3 2 0)))

theorem delta0_cantorDiagCompF : Form.Delta0 cantorDiagCompF :=
  Form.delta0_bex (Form.delta0_bex (Form.delta0_bex (.and (Form.delta0_fPair 2 3 0) (.and
    (.mem 0 6) (.neg (Form.delta0_bex (Form.delta0_bex (Form.delta0_bex
      (.and (Form.delta0_fPair 2 3 0) (.mem 6 0))))))))))

theorem delta0_resF : Form.Delta0 resF :=
  Form.delta0_bex (Form.delta0_bex (Form.delta0_bex (Form.delta0_fPair 3 2 0)))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em noLast in
/-- **Ordinals of `L W` are comparable.** -/
theorem ord_tri {x y : L o} (hx : IsOrd o x) (hy : IsOrd o y) : mem o x y ∨ x = y ∨ mem o y x := by
  obtain ⟨w, hw⟩ := exists_stage o noLast x
  obtain ⟨w', hw'⟩ := exists_stage o noLast y
  obtain ⟨v, -, rfl⟩ := (ordAt o em w).2 x hx hw
  obtain ⟨v', -, rfl⟩ := (ordAt o em w').2 y hy hw'
  rcases o.tri v v' with h | rfl | h
  · exact Or.inl ((ordL_mem_iff o em v v').2 h)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ((ordL_mem_iff o em v' v).2 h))

include em noLast in
theorem sat_cantorDiagCompF (ξ f g θ : L o) :
    SatR (fun _ => True) (mem o) Eq cantorDiagCompF [ξ, f, g, θ] ↔
      ∃ y, Rel o f ξ y ∧ mem o y θ ∧ ¬ ∃ z, Rel o g y z ∧ mem o ξ z := by
  have inner : ∀ y u p : L o, (SatR (fun _ => True) (mem o) Eq (.neg (Form.bex 5 (Form.bex 0
      (Form.bex 0 (.and (Form.fPair 2 3 0) (.mem 6 0)))))) [y, u, p, ξ, f, g, θ] ↔
      ¬ ∃ z, Rel o g y z ∧ mem o ξ z) := by
    intro y u p
    rw [SatR_neg]
    refine not_congr ?_
    rw [SatR_bex (y := g) rfl]
    constructor
    · rintro ⟨q, -, hq, h⟩
      rw [SatR_bex (y := q) rfl] at h
      obtain ⟨u', -, hu', h⟩ := h
      rw [SatR_bex (y := u') rfl] at h
      obtain ⟨z, -, -, h⟩ := h
      rw [SatR_and, sat_fPair o em noLast rfl rfl rfl, SatR_mem_at rfl rfl] at h
      exact ⟨z, ⟨q, hq, h.1⟩, h.2⟩
    · rintro ⟨z, hrel, hξz⟩
      obtain ⟨q, hq, u', hu', hzu', hpair⟩ := (rel_iff_chain em noLast).1 hrel
      refine ⟨q, trivial, hq, ?_⟩
      rw [SatR_bex (y := q) rfl]
      refine ⟨u', trivial, hu', ?_⟩
      rw [SatR_bex (y := u') rfl]
      refine ⟨z, trivial, hzu', ?_⟩
      rw [SatR_and, sat_fPair o em noLast rfl rfl rfl, SatR_mem_at rfl rfl]
      exact ⟨hpair, hξz⟩
  rw [cantorDiagCompF, SatR_bex (y := f) rfl]
  constructor
  · rintro ⟨p, -, hp, h⟩
    rw [SatR_bex (y := p) rfl] at h
    obtain ⟨u, -, hu, h⟩ := h
    rw [SatR_bex (y := u) rfl] at h
    obtain ⟨y, -, -, h⟩ := h
    rw [SatR_and, sat_fPair o em noLast rfl rfl rfl, SatR_and, SatR_mem_at rfl rfl, inner] at h
    exact ⟨y, ⟨p, hp, h.1⟩, h.2.1, h.2.2⟩
  · rintro ⟨y, hrel, hyθ, hno⟩
    obtain ⟨p, hp, u, hu, hyu, hpair⟩ := (rel_iff_chain em noLast).1 hrel
    refine ⟨p, trivial, hp, ?_⟩
    rw [SatR_bex (y := p) rfl]
    refine ⟨u, trivial, hu, ?_⟩
    rw [SatR_bex (y := u) rfl]
    refine ⟨y, trivial, hyu, ?_⟩
    rw [SatR_and, sat_fPair o em noLast rfl rfl rfl, SatR_and, SatR_mem_at rfl rfl, inner]
    exact ⟨hpair, hyθ, hno⟩

include em noLast in
theorem sat_resF (p ρ : L o) :
    SatR (fun _ => True) (mem o) Eq resF [p, ρ] ↔ ∃ a b, mem o a ρ ∧ IsPair o p a b := by
  rw [resF, SatR_bex (y := ρ) rfl]
  constructor
  · rintro ⟨a, -, ha, h⟩
    rw [SatR_bex (y := p) rfl] at h
    obtain ⟨u, -, -, h⟩ := h
    rw [SatR_bex (y := u) rfl] at h
    obtain ⟨b, -, -, h⟩ := h
    exact ⟨a, b, ha, (sat_fPair o em noLast rfl rfl rfl).1 h⟩
  · rintro ⟨a, b, ha, hpair⟩
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    refine ⟨a, trivial, ha, ?_⟩
    rw [SatR_bex (y := p) rfl]
    refine ⟨u, trivial, hu, ?_⟩
    rw [SatR_bex (y := u) rfl]
    exact ⟨b, trivial, hbu, (sat_fPair o em noLast rfl rfl rfl).2 hpair⟩

include em noLast in
/-- **`κ⁺ ≤ 2^κ` from an enumeration of the power set**: if `P = 𝒫(κ) ∩ L W` is enumerated by an
ordinal `θ` (`g ∈ L W` injective from `θ` onto `P`), every ordinal `ρ` whose nonzero members are
images of `κ` injects into `P`. -/
theorem lePow_of_enum {κ θ P g ρ : L o} (hP : IsPowSet o P κ) (hθ : IsOrd o θ)
    (hgi : Inj o g θ P) (hgs : Surj o g θ P) (hρ : IsOrd o ρ)
    (hsmall : ∀ α, mem o α ρ → (∃ z, mem o z α) → ∃ f, Surj o f κ α) : LePow o ρ κ := by
  obtain ⟨⟨hgp, hgt, hgf⟩, hginj⟩ := hgi
  -- every member of `ρ` is a member of `θ`
  have hsub : ∀ α, mem o α ρ → mem o α θ := by
    intro α hα
    rcases em (mem o α θ) with h | hnot
    · exact h
    exfalso
    have hθα : ∀ β, mem o β θ → mem o β α := by
      rcases ord_tri em noLast (IsOrd.of_mem o hρ hα) hθ with h | rfl | h
      · exact absurd h hnot
      · exact fun β hβ => hβ
      · exact fun β hβ => (IsOrd.of_mem o hρ hα).1 θ β hβ h
    obtain ⟨β₀, hβ₀, -⟩ := hgs.2 κ ((hP κ).2 fun z hz => hz)
    obtain ⟨f, ⟨⟨-, -, hff⟩, hfs⟩⟩ := hsmall α hα ⟨β₀, hθα β₀ hβ₀⟩
    obtain ⟨Dg, hDg⟩ := zf_sep_delta0 o noLast cantorDiagCompF delta0_cantorDiagCompF [f, g, θ] κ
    obtain ⟨β, hβθ, hβD⟩ := hgs.2 Dg ((hP Dg).2 fun z hz => ((hDg z).1 hz).1)
    obtain ⟨ξ, hξ, hfξ⟩ := hfs β (hθα β hβθ)
    have hD := hDg ξ
    rw [sat_cantorDiagCompF em noLast] at hD
    rcases em (mem o ξ Dg) with h | h
    · obtain ⟨-, y, hy, -, hno⟩ := hD.1 h
      obtain rfl := hff ξ β y hfξ hy
      exact hno ⟨Dg, hβD, h⟩
    · refine h (hD.2 ⟨hξ, β, hfξ, hβθ, ?_⟩)
      rintro ⟨z, hz, hξz⟩
      obtain rfl := hgf β Dg z hβD hz
      exact h hξz
  -- `g` restricted to `ρ`
  obtain ⟨h, hh⟩ := zf_sep_delta0 o noLast resF delta0_resF [ρ] g
  have relh : ∀ a b, Rel o h a b ↔ mem o a ρ ∧ Rel o g a b := by
    intro a b
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨hpg, hsat⟩ := (hh p).1 hp
      obtain ⟨a', b', ha', hpair'⟩ := (sat_resF em noLast p ρ).1 hsat
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair'
      exact ⟨ha', p, hpg, hpair⟩
    · rintro ⟨ha, p, hpg, hpair⟩
      exact ⟨p, (hh p).2 ⟨hpg, (sat_resF em noLast p ρ).2 ⟨a, b, ha, hpair⟩⟩, hpair⟩
  refine ⟨P, h, hP, ⟨fun p hp => ?_, fun a ha => ?_, fun a b b' h1 h2 => ?_⟩,
    fun a a' b h1 h2 => ?_⟩
  · obtain ⟨hpg, hsat⟩ := (hh p).1 hp
    obtain ⟨a, b, ha, hpair⟩ := (sat_resF em noLast p ρ).1 hsat
    obtain ⟨a', b', hpair', -, hb'⟩ := hgp p hpg
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair'
    exact ⟨a, b, hpair, ha, hb'⟩
  · obtain ⟨b, hb⟩ := hgt a (hsub a ha)
    exact ⟨b, (relh a b).2 ⟨ha, hb⟩⟩
  · exact hgf a b b' ((relh a b).1 h1).2 ((relh a b').1 h2).2
  · exact hginj a a' b ((relh a b).1 h1).2 ((relh a' b).1 h2).2

end L

end Constructible.Hierarchy
