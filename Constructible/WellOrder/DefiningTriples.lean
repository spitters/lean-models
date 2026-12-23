/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeOrderSet
import Constructible.Reflection

/-!
# The defining triples of `Def(M)` as a set

The order `<_L` compares the least defining triples of two sets: stage, formula and parameters
(`L.lt_iff_setLt`). For the sets defined over one set `M`, a definition is a formula with
parameters in `M`. With the satisfaction relation `T` of `M`, its valuations `V`, the codes `K` and
the set `D = Def(M)` (`L.exists_defSet`), the triples `((x, c), a)` with `x ∈ D` defined over `M` by
the formula coded by `c` with the valuation coded by `a` form a set (`L.exists_defTripleSet`, by `Δ₀`
separation with `defTripleF`).

Counterpart: Devlin, *Constructibility*, II.3 (the definitions of the elements of `L_{α+1}` used
by `<_L`); Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- `consF` at `[s', z, a, ω, M, 0]` under `[s', z, a, c, x, p, D, M, T, V, K, ω, 0]`. -/
def renDT : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 11 | 4 => 7 | 5 => 12 | j + 6 => j + 6

/-- Over `[p, D, M, T, V, K, ω, 0]`: `p = ((x, c), a)` with `x ∈ D`, `c ∈ K`, `a ∈ V`, `x ⊆ M`, and
`z ∈ x ↔ T(c, z :: a)` for `z ∈ M`. -/
def defTripleF : Form :=
  Form.bex 1 (Form.bex 6 (Form.bex 6 (.and (Form.bex 3 (Form.bex 0 (.and (Form.fPair 0 4 3)
    (Form.fPair 5 0 2)))) (.and (Form.ball 2 (.mem 0 6)) (Form.ball 5 (.iff (.mem 0 3)
      (Form.bex 8 (.and (Form.rename renDT L.consF) (L.fRel 8 3 0)))))))))

theorem delta0_defTripleF : Form.Delta0 defTripleF :=
  Form.delta0_bex (Form.delta0_bex (Form.delta0_bex (.and (Form.delta0_bex (Form.delta0_bex
    (.and (Form.delta0_fPair _ _ _) (Form.delta0_fPair _ _ _)))) (.and (Form.delta0_ball (.mem _ _))
      (Form.delta0_ball (.and (Form.delta0_imp (.mem _ _) (Form.delta0_bex (.and
        (Form.delta0_rename L.delta0_consF _) (L.delta0_fRel _ _ _))))
        (Form.delta0_imp (Form.delta0_bex (.and
        (Form.delta0_rename L.delta0_consF _) (L.delta0_fRel _ _ _))) (.mem _ _))))))))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em noLast in
/-- The meaning of `defTripleF`. -/
theorem sat_defTripleF (p D M T V K : L o) :
    SatR (fun _ => True) (mem o) Eq defTripleF [p, D, M, T, V, K, omega S, numeral S 0] ↔
      ∃ x, mem o x D ∧ ∃ c, mem o c K ∧ ∃ a, mem o a V ∧
        (∃ u, mem o u p ∧ ∃ q, mem o q u ∧ IsPair o q x c ∧ IsPair o p q a) ∧
        (∀ z, mem o z x → mem o z M) ∧
        ∀ z, mem o z M → (mem o z x ↔ ∃ s', mem o s' V ∧
          ConsSem s' z a (omega S) M (numeral S 0) ∧ Rel o T c s') := by
  rw [defTripleF, SatR_bex (y := D) rfl]
  refine exists_congr fun x => ?_
  simp only [true_and]
  refine and_congr Iff.rfl ?_
  rw [SatR_bex (y := K) rfl]
  refine exists_congr fun c => ?_
  simp only [true_and]
  refine and_congr Iff.rfl ?_
  rw [SatR_bex (y := V) rfl]
  refine exists_congr fun a => ?_
  simp only [true_and]
  refine and_congr Iff.rfl ?_
  rw [SatR_and, SatR_and, SatR_bex (y := p) rfl, SatR_ball em (y := x) rfl,
    SatR_ball em (y := M) rfl]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine exists_congr fun u => ?_
    simp only [true_and]
    refine and_congr Iff.rfl ?_
    rw [SatR_bex (y := u) rfl]
    refine exists_congr fun q => ?_
    simp only [true_and]
    refine and_congr Iff.rfl ?_
    rw [SatR_and, sat_fPair o em noLast rfl rfl rfl, sat_fPair o em noLast rfl rfl rfl]
  · refine forall_congr' fun z => ?_
    simp only [true_implies]
    exact imp_congr Iff.rfl (SatR_mem_at rfl rfl)
  · refine forall_congr' fun z => ?_
    simp only [true_implies]
    refine imp_congr Iff.rfl ?_
    rw [SatR_iff em, SatR_mem_at rfl rfl, SatR_bex (y := V) rfl]
    refine iff_congr Iff.rfl (exists_congr fun s' => ?_)
    simp only [true_and]
    refine and_congr Iff.rfl ?_
    rw [SatR_and, SatR_rename_lt L.consF 6 renDT [s', z, a, omega S, M, numeral S 0] _ consF_vlt
      (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
      sat_consF em noLast, sat_fRel o em noLast rfl rfl rfl]

include em noLast in
/-- **The meaning of `defTripleF`** with the satisfaction relation `T`, the valuations `V`, the codes `K`
and `D = Def(M)`: the triples `((x, c), a)` such that the formula coded by `c` defines `x` over
`M` with the valuation coded by `a`. -/
theorem sat_defTripleF_iff {M T V K D : L o}
    (hT : ∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v))
    (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v)
    (hK : ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ) (hD : ∀ y, mem o y D ↔ DefMem M y) (p : L o) :
    SatR (fun _ => True) (mem o) Eq defTripleF [p, D, M, T, V, K, omega S, numeral S 0] ↔
      ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y M) ∧
        ∀ z, mem o z x ↔ mem o z M ∧ SatIn o M φ (z :: av) := by
  rw [sat_defTripleF em noLast S]
  -- the clauses with `T` and `V` mean satisfaction
  have key : ∀ (φ : Form) (c a : L o) (av : List (L o)), IsCode S c φ → IsValCode S a av →
      (∀ x ∈ av, mem o x M) → ∀ z, mem o z M →
        ((∃ s', mem o s' V ∧ ConsSem s' z a (omega S) M (numeral S 0) ∧ Rel o T c s') ↔
          SatIn o M φ (z :: av)) := by
    intro φ c a av hc ha hav z hz
    have hzav : ∀ x ∈ z :: av, mem o x M := by
      intro x hx
      cases hx with
      | head => exact hz
      | tail _ hx => exact hav x hx
    constructor
    · rintro ⟨s', _, hcons, hrel⟩
      exact (hT φ c s' (z :: av) hc ((consF_iff em noLast S ha hav).1 hcons) hzav).1 hrel
    · intro hsat
      obtain ⟨s', hs'⟩ := hcode (z :: av) hzav
      exact ⟨s', (hV s').2 ⟨_, hzav, hs'⟩, (consF_iff em noLast S ha hav).2 hs',
        (hT φ c s' (z :: av) hc hs' hzav).2 hsat⟩
  constructor
  · rintro ⟨x, hxD, c, hcK, a, haV, ⟨u, _, q, _, hq, hp⟩, hsub, hdef⟩
    obtain ⟨φ, hφ⟩ := (hK c).1 hcK
    obtain ⟨av, hav, ha⟩ := (hV a).1 haV
    refine ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, fun z => ?_⟩
    constructor
    · intro hz
      exact ⟨hsub z hz, (key φ c a av hφ ha hav z (hsub z hz)).1 ((hdef z (hsub z hz)).1 hz)⟩
    · rintro ⟨hzM, hsat⟩
      exact (hdef z hzM).2 ((key φ c a av hφ ha hav z hzM).2 hsat)
  · rintro ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩
    have hxD : mem o x D := (hD x).2 ⟨φ, av, hav, hx⟩
    have hcK : mem o c K := (hK c).2 ⟨φ, hφ⟩
    have haV : mem o a V := (hV a).2 ⟨av, hav, ha⟩
    refine ⟨x, hxD, c, hcK, a, haV, ?_, fun z hz => (hx z).1 hz |>.1, fun z hzM => ?_⟩
    · obtain ⟨sg, hsg⟩ := exists_single o em noLast q
      exact ⟨sg, (hp sg).2 (Or.inl hsg), q, (hsg q).2 rfl, hq, hp⟩
    · rw [key φ c a av hφ ha hav z hzM, hx z]
      exact ⟨fun h => h.2, fun h => ⟨hzM, h⟩⟩

include em noLast in
/-- **The defining triples of `Def(M)` form a set**: with the satisfaction relation `T`, the
valuations `V`, the codes `K` and `D = Def(M)`, the triples `((x, c), a)` such that the formula
coded by `c` defines `x` over `M` with the valuation coded by `a` are the members of a set. -/
theorem exists_defTripleSet {M T V K D : L o}
    (hT : ∀ ψ d s v, IsCode S d ψ → IsValCode S s v → (∀ x ∈ v, mem o x M) →
      (Rel o T d s ↔ SatIn o M ψ v))
    (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v)
    (hK : ∀ c, mem o c K ↔ ∃ φ, IsCode S c φ) (hD : ∀ y, mem o y D ↔ DefMem M y) :
    ∃ DT, ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y M) ∧
        ∀ z, mem o z x ↔ mem o z M ∧ SatIn o M φ (z :: av) := by
  -- a stage containing all candidate triples
  obtain ⟨v, hv⟩ : ∃ v, stageLt o v D ∧ stageLt o v K ∧ stageLt o v V := by
    obtain ⟨v₁, h₁⟩ := exists_stage o noLast D
    obtain ⟨v₂, h₂⟩ := exists_stage o noLast K
    obtain ⟨v₃, h₃⟩ := exists_stage o noLast V
    obtain ⟨v₁₂, a1, a2, _⟩ := o.exists_max v₁ v₂
    obtain ⟨v, b1, b2, _⟩ := o.exists_max v₁₂ v₃
    exact ⟨v, stageLt_mono o (le_trans_W o a1 b1) h₁, stageLt_mono o (le_trans_W o a2 b1) h₂,
      stageLt_mono o b2 h₃⟩
  obtain ⟨hDv, hKv, hVv⟩ := hv
  obtain ⟨y₁, hy₁⟩ := noLast v
  obtain ⟨v₁, hs₁, _⟩ := exists_succ o em hy₁
  obtain ⟨y₂, hy₂⟩ := noLast v₁
  obtain ⟨v₂, hs₂, _⟩ := exists_succ o em hy₂
  obtain ⟨y₃, hy₃⟩ := noLast v₂
  obtain ⟨v₃, hs₃, _⟩ := exists_succ o em hy₃
  obtain ⟨y₄, hy₄⟩ := noLast v₃
  obtain ⟨v₄, hs₄, _⟩ := exists_succ o em hy₄
  obtain ⟨DT, hDT⟩ := zf_sep_delta0 o noLast defTripleF delta0_defTripleF [D, M, T, V, K, omega S, numeral S 0]
    (stageSet o v₄)
  refine ⟨DT, fun p => ?_⟩
  rw [hDT p, sat_defTripleF_iff em noLast S hT hV hcode hK hD p]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨x, c, a, q, φ, av, hq, hp, hφ, ha, hav, hx⟩ := h
  have hxD : mem o x D := (hD x).2 ⟨φ, av, hav, hx⟩
  have hcK : mem o c K := (hK c).2 ⟨φ, hφ⟩
  have haV : mem o a V := (hV a).2 ⟨av, hav, ha⟩
  have hxv := trans_stage o hDv hxD
  have hcv := trans_stage o hKv hcK
  have hav' := trans_stage o hVv haV
  obtain ⟨q', hq', hq'v⟩ := pair_succ2 o em hs₁ hs₂ hxv hcv
  have hqv : stageLt o v₂ q := pair_unique hq' hq ▸ hq'v
  have hav₂ : stageLt o v₂ a := stageLt_mono o (o.le_of_lt (o.trans hs₁.1 hs₂.1)) hav'
  obtain ⟨p', hp', hp'v⟩ := pair_succ2 o em hs₃ hs₄ hqv hav₂
  have hpv : stageLt o v₄ p := pair_unique hp' hp ▸ hp'v
  exact (mem_stageSet o v₄ p).2 hpv

end L

end Constructible.Hierarchy
