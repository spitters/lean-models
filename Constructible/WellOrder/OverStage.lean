/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Canonical

/-!
# `<_L` and the Skolem functions definable over `L_δ`

For a limit of limit stages `δ` (between any stage below `δ` and `δ` lies a limit stage), when every
nonzero limit lies at or above the stage of `ω` (`L.OmegaLeLimits`):

* `L.exists_codeSet_codeOrder_self`: the code set `K` and the code order `E` lie in `L_δ`, for nonzero `δ`;
* `L.sat_ltF_self`: **`ltF` defines `<_L` on all of `L_δ` over `L_δ`** (from `L.sat_ltF`);
* `leastWitF φ n`, `L.sat_leastWitF`: **the Skolem function of `φ` is definable over `L_δ`**:
  `y` is the `<_L`-least witness of `φ(·, v)` in `L_δ`, and it is `L.eps` of `L.WitP δ φ v`
  (`L.eps_eq_of_leastWit`).

Counterpart: Devlin, *Constructibility*, II.3 (`<_L ∩ L_δ²` is uniformly definable over `L_δ`)
and II.5 (definable Skolem functions); Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- `ltF` at `[z, y, K, E, ω, 0 … 4]` under `[z, y] ++ v ++ [K, E, ω, 0 … 4]` (`n = |v|`). -/
def renLW (n : Nat) : Nat → Nat
  | 0 => 0 | 1 => 1 | j + 2 => j + 2 + n

/-- `φ` at `[z] ++ v` under `[z, y] ++ v ++ …`. -/
def renZ : Nat → Nat
  | 0 => 0 | j + 1 => j + 2

/-- **The Skolem function of `φ`**, over `[y] ++ v ++ [K, E, ω, 0 … 4]` with `n = |v|`: `y`
satisfies `φ(·, v)` and no `z` with `φ(z, v)` is `<_L`-below `y`. -/
def leastWitF (φ : Form) (n : Nat) : Form :=
  .and φ (.all (.imp (Form.rename renZ φ) (.neg (Form.rename (renLW n) ltF))))

theorem ltF_vlt : Form.vlt 10 ltF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- Between every stage below `δ` and `δ` lies a limit stage. -/
def IsLimitOfLimits (δ : W) : Prop := ∀ w, o.lt w δ → ∃ l, o.IsLimit l ∧ o.lt w l ∧ o.lt l δ

include em noLast in
/-- **The code set and the code order lie in `L_δ`** for a nonzero limit of limit stages `δ`, when
every nonzero limit lies at or above the stage of `ω`; and `δ` lies above the stage of `ω`. -/
theorem exists_codeSet_codeOrder_self (hom_lim : OmegaLeLimits S) {δ : W} (hll : IsLimitOfLimits (o := o) δ)
    (hne : ∃ w, o.lt w δ) :
    ∃ K E : L o, (∀ d, mem o d K ↔ ∃ φ, IsCode S d φ) ∧
      (∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
        Form.lt φ ψ) ∧ stageLt o δ K ∧ stageLt o δ E ∧ o.lt S.om δ := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨l₁, h1, hw1, h1δ⟩ := hll w hw
  obtain ⟨l₂, h2, h12, h2δ⟩ := hll l₁ h1δ
  obtain ⟨l₃, h3, h23, h3δ⟩ := hll l₂ h2δ
  obtain ⟨K, E, hom₂, -, hK, hE, hKδ, hEδ⟩ :=
    chain_data em noLast S (hom_lim l₁ h1 ⟨w, hw1⟩) h2 h3 h12 h23 h3δ
  exact ⟨K, E, hK, hE, hKδ, hEδ, o.trans hom₂ h2δ⟩

include em noLast in
/-- **`<_L` on `L_δ` is defined by `ltF` over `L_δ`**, for a limit of limit stages `δ` with the code set
`K` and the code order `E` in `L_δ`, when every nonzero limit lies at or above the stage of `ω`. -/
theorem sat_ltF_self (hom_lim : OmegaLeLimits S) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {δ : W} (hδ : o.IsLimit δ) (hll : IsLimitOfLimits (o := o) δ) (hKδ : stageLt o δ K) (hEδ : stageLt o δ E)
    {x y : L o} (hx : stageLt o δ x) (hy : stageLt o δ y) :
    SatR (stageLt o δ) (mem o) Eq ltF (x :: y :: ltPars S K E) ↔ lt o x y := by
  obtain ⟨w, hwδ, hxw, hyw⟩ := lim_stage2 o hδ hx hy
  obtain ⟨μ, hμ, hwμ, hμδ⟩ := hll w hwδ
  obtain ⟨l₂, h2, hμ2, h2δ⟩ := hll μ hμδ
  obtain ⟨l₃, h3, h23, h3δ⟩ := hll l₂ h2δ
  obtain ⟨l₄, h4, h34, h4δ⟩ := hll l₃ h3δ
  exact sat_ltF em noLast S hom_lim hK hE hμ h2 h3 h4 hδ hμ2 h23 h34 h4δ hKδ hEδ
    (stageLt_mono o (o.le_of_lt hwμ) hxw) (stageLt_mono o (o.le_of_lt hwμ) hyw)

include em noLast in
/-- **The meaning of `leastWitF`**: over a limit of limit stages `L_δ` holding `K`, `E`, for
`φ` with variables below `n + 1`, `y ∈ L_δ` and a list `v` of length `n`, `leastWitF φ n` holds iff
`y` is a witness of `φ(·, v)` in `L_δ` and no witness is `<_L`-below `y`; every nonzero limit is
assumed to lie at or above the stage of `ω`. -/
theorem sat_leastWitF (hom_lim : OmegaLeLimits S) {K : L o} (hK : ∀ d, mem o d K ↔ ∃ φ, IsCode S d φ)
    {E : L o} (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    {δ : W} (hδ : o.IsLimit δ) (hll : IsLimitOfLimits (o := o) δ) (hKδ : stageLt o δ K) (hEδ : stageLt o δ E)
    (φ : Form) (v : List (L o)) (hφ : Form.vlt (v.length + 1) φ = true)
    (y : L o) (hy : stageLt o δ y) :
    SatR (stageLt o δ) (mem o) Eq (leastWitF φ v.length) (y :: v ++ ltPars S K E) ↔
      WitP o δ φ v y ∧ ∀ z, WitP o δ φ v z → ¬ lt o z y := by
  have happ : ∀ z, SatR (stageLt o δ) (mem o) Eq φ ((z :: v) ++ ltPars S K E) ↔
      SatR (stageLt o δ) (mem o) Eq φ (z :: v) :=
    fun z => SatR_append φ (v.length + 1) (z :: v) _ hφ (Nat.le_refl _)
  rw [leastWitF, SatR_and, show y :: v ++ ltPars S K E = (y :: v) ++ ltPars S K E from rfl, happ,
    SatR_all em]
  have hz : ∀ z, (SatR (stageLt o δ) (mem o) Eq (Form.rename renZ φ)
      (z :: (y :: v ++ ltPars S K E)) ↔ SatR (stageLt o δ) (mem o) Eq φ (z :: v)) := by
    intro z
    rw [← happ z]
    exact SatR_rename (f := renZ) φ ((z :: v) ++ ltPars S K E) _ (fun i => by
      match i with
      | 0 => rfl
      | j + 1 => rfl)
  have hl : ∀ z, stageLt o δ z → (SatR (stageLt o δ) (mem o) Eq (Form.rename (renLW v.length) ltF)
      (z :: (y :: v ++ ltPars S K E)) ↔ lt o z y) := by
    intro z hzδ
    have hidx : ∀ i, i < 10 → (z :: (y :: v ++ ltPars S K E))[renLW v.length i]? =
        (z :: y :: ltPars S K E)[i]? := by
      intro i _
      match i with
      | 0 => rfl
      | 1 => rfl
      | j + 2 =>
        show (z :: y :: (v ++ ltPars S K E))[j + 2 + v.length]? = (ltPars S K E)[j]?
        have e : j + 2 + v.length = v.length + j + 1 + 1 := by omega
        rw [e, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [SatR_rename_lt ltF 10 (renLW v.length) (z :: y :: ltPars S K E) _ ltF_vlt hidx,
      sat_ltF_self em noLast S hom_lim hK hE hδ hll hKδ hEδ hzδ hy]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hy, h1⟩, fun z ⟨hzδ, hz'⟩ hlt => ?_⟩
    have := h2 z hzδ
    rw [SatR_imp em, hz z, SatR_neg, hl z hzδ] at this
    exact this hz' hlt
  · rintro ⟨⟨_, h1⟩, h2⟩
    refine ⟨h1, fun z hzδ => ?_⟩
    rw [SatR_imp em, hz z, SatR_neg, hl z hzδ]
    exact fun hz' hlt => h2 z ⟨hzδ, hz'⟩ hlt

include em in
/-- The `<_L`-least witness is `L.eps` of the witnesses. -/
theorem eps_eq_of_leastWit (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) {δ : W}
    {φ : Form} {v : List (L o)} {y : L o} (hy : WitP o δ φ v y)
    (hmin : ∀ z, WitP o δ φ v z → ¬ lt o z y) :
    eps o em uc (WitP o δ φ v) ⟨y, hy⟩ = y := by
  obtain ⟨-, htr, htri⟩ := lt_wellOrder o em
  have he := eps_mem o em uc (WitP o δ φ v) ⟨y, hy⟩
  have hl := eps_least o em uc (WitP o δ φ v) ⟨y, hy⟩ y hy
  rcases htri (eps o em uc (WitP o δ φ v) ⟨y, hy⟩) y with h | h | h
  · exact absurd h (hmin _ he)
  · exact h
  · exact absurd h hl

end L

end Constructible.Hierarchy
