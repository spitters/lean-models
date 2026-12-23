/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Approximation
import Constructible.Reflection

/-!
# The enumeration of a well-ordered set, and `κ⁺ ≤ 2^κ`

Under the closure hypotheses of `L.reflection` (`L.Collects`, `L.SeqBounded`: separation and
replacement for every formula in `L W`), a set `P` with a well-order `R` given as a set
(`L.IsWellOrderOn P R`, for instance `<_L`) is enumerated by an ordinal (`L.exists_enum`): the indices of
the values of the approximations (`L.IsEnumAp`) form a set by replacement (`idxF`), which is an
ordinal `θ`, and the union of the approximations (again by replacement) is an approximation on `θ`
onto `P` (otherwise the `R`-least element outside its range extends it).

`L.lePow_succ`, `L.lePow_cardSucc`: with power sets (`L.CollectsPow`) and the hypotheses of
`L.exists_isLtSetOn`, every ordinal `ρ` whose nonzero members are images of `κ`, in particular `κ⁺`
(which satisfies `L.IsCardSucc κ`), satisfies `ρ ≤ 2^κ`.

Counterpart: Jech, *Set Theory*, Theorem 2.12 (every well-ordered set is isomorphic to an ordinal),
Theorem 5.1 (Cantor); Kunen, *Set Theory*, I.10.
-/

namespace Constructible.Hierarchy

universe u

/-- `enumApF` at `[E, b, P, R]` under `[b, E, y, z, P, R]`. -/
def renIdx : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | j + 4 => j + 6

/-- Over `[y, z, P, R]`: some approximation `E` on `b` has `y ∈ b` and `E(y) = z`. -/
def idxF : Form := .ex (.ex (.and (Form.rename renIdx enumApF) (.and (.mem 2 0) (L.fRel 1 2 3))))

/-- `idxF` at `[y, z, P, R]` under `[y, q, z, P, R]`. -/
def renPr : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | j + 4 => j + 5

/-- Over `[q, z, P, R]`: `q = (y, z)` for the index `y` of `z`. -/
def idxPairF : Form := .ex (.and (Form.rename renPr idxF) (Form.fPair 1 0 2))

theorem enumApF_vlt : Form.vlt 4 enumApF = true := by decide
theorem idxF_vlt : Form.vlt 4 idxF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

/-- `y` is the index of `z`: some approximation `E` on `b` has `y ∈ b` and `E(y) = z`. -/
def IsIdx (P R y z : L o) : Prop := ∃ E b, IsEnumAp P R E b ∧ mem o y b ∧ Rel o E y z

include em noLast in
theorem sat_idxF (y z P R : L o) :
    SatR (fun _ => True) (mem o) Eq idxF [y, z, P, R] ↔ IsIdx P R y z := by
  simp only [idxF, SatR_ex, true_and, IsIdx]
  refine exists_congr fun E => exists_congr fun b => ?_
  rw [SatR_and, SatR_rename_lt enumApF 4 renIdx [E, b, P, R] _ enumApF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl),
    sat_enumApF em noLast, SatR_and, SatR_mem_at rfl rfl, sat_fRel o em noLast rfl rfl rfl]

include em noLast in
theorem sat_idxPairF (q z P R : L o) :
    SatR (fun _ => True) (mem o) Eq idxPairF [q, z, P, R] ↔ ∃ y, IsIdx P R y z ∧ IsPair o q y z := by
  simp only [idxPairF, SatR_ex, true_and]
  refine exists_congr fun y => ?_
  rw [SatR_and, SatR_rename_lt idxF 4 renPr [y, z, P, R] _ idxF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl),
    sat_idxF em noLast, sat_fPair o em noLast rfl rfl rfl]

include em noLast in
/-- **An element has at most one index.** -/
theorem idx_unique {P R : L o} (hR : IsWellOrderOn P R) {y y' z : L o} (h : IsIdx P R y z)
    (h' : IsIdx P R y' z) : y = y' := by
  obtain ⟨E, b, hE, hyb, hr⟩ := h
  obtain ⟨E', b', hE', hy'b', hr'⟩ := h'
  have hyO := IsOrd.of_mem o hE.1 hyb
  have hy'O := IsOrd.of_mem o hE'.1 hy'b'
  rcases ord_tri em noLast hyO hy'O with h1 | h1 | h1
  · -- `y ∈ y'`: then `E'(y) = E(y) = z = E'(y')`
    have hyb' := hE'.1.1 y' y h1 hy'b'
    obtain ⟨x, hx⟩ := hE'.2.2.1 y hyb'
    obtain rfl := enumAp_agree hR hE hE' y hyb hyb' z x hr hx
    exact enumAp_inj em noLast hE' hx hr'
  · exact h1
  · have hy'b := hE.1.1 y y' h1 hyb
    obtain ⟨x, hx⟩ := hE.2.2.1 y' hy'b
    obtain rfl := enumAp_agree hR hE' hE y' hy'b' hy'b z x hr' hx
    exact (enumAp_inj em noLast hE hx hr).symm

/-- **The value at an index is unique.** -/
theorem idx_value {P R : L o} (hR : IsWellOrderOn P R) {y z z' : L o} (h : IsIdx P R y z)
    (h' : IsIdx P R y z') : z = z' := by
  obtain ⟨E, b, hE, hyb, hr⟩ := h
  obtain ⟨E', b', hE', hyb', hr'⟩ := h'
  exact enumAp_agree hR hE hE' y hyb hyb' z z' hr hr'

include em noLast in
/-- A transitive set of ordinals is an ordinal. -/
theorem isOrd_of_members {x : L o} (htr : IsTrans o x) (hm : ∀ a, mem o a x → IsOrd o a) :
    IsOrd o x :=
  ⟨htr, fun a b c _ _ hc hab hbc => (hm c hc).1 b a hab hbc,
    fun a b ha hb => ord_tri em noLast (hm a ha) (hm b hb)⟩

include em noLast in
/-- Inserting an element into a set. -/
theorem exists_insert (s p : L o) : ∃ s', ∀ z, mem o z s' ↔ mem o z s ∨ z = p := by
  obtain ⟨v, hsv, hpv⟩ := exists_stage2 o noLast s p
  obtain ⟨s', ⟨_, hd⟩, -⟩ := exists_defines o v (.or (.mem 0 1) (.eq 0 2)) [s, p] (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hsv
    · exact hpv)
  refine ⟨s', fun z => ?_⟩
  rw [hd z, SatR_or em, SatR_mem_at rfl rfl, SatR_eq_at rfl rfl]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | rfl
    · exact trans_stage o hsv h
    · exact hpv

theorem idx_mem {P R y z : L o} (h : IsIdx P R y z) : mem o z P := by
  obtain ⟨E, b, hE, -, hr⟩ := h
  exact (hE.2.2.2.2 y z hr).1

include em noLast in
/-- **The enumeration of a well-ordered set**: under the closure hypotheses of `L.reflection`, a
set `P` with a well-order `R` given as a set is the bijective image of an ordinal `θ` under some
`E ∈ L W`, `E(γ)` the `R`-least member of `P` outside `E[γ]`. -/
theorem exists_enum (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) (hC : Collects o)
    (hS : SeqBounded o) {P R : L o} (hR : IsWellOrderOn P R) :
    ∃ θ E : L o, IsOrd o θ ∧ IsEnumAp P R E θ ∧ Inj o E θ P ∧ Surj o E θ P := by
  have hWO := hR
  -- the set of indices
  obtain ⟨Γ, hΓ⟩ := replacement o em uc noLast hC hS idxF [P, R] P (fun z y y' _ h h' =>
    idx_unique em noLast hR ((sat_idxF em noLast y z P R).1 h) ((sat_idxF em noLast y' z P R).1 h'))
  have memΓ : ∀ y, mem o y Γ ↔ ∃ z, IsIdx P R y z := by
    intro y
    rw [hΓ y]
    constructor
    · rintro ⟨z, -, h⟩
      exact ⟨z, (sat_idxF em noLast y z P R).1 h⟩
    · rintro ⟨z, h⟩
      exact ⟨z, idx_mem h, (sat_idxF em noLast y z P R).2 h⟩
  have hΓO : IsOrd o Γ := by
    refine isOrd_of_members em noLast (fun a c hca haΓ => ?_) (fun a ha => ?_)
    · obtain ⟨z, E, b, hE, hab, hr⟩ := (memΓ a).1 haΓ
      have hcb := hE.1.1 a c hca hab
      obtain ⟨w, hw⟩ := hE.2.2.1 c hcb
      exact (memΓ c).2 ⟨w, E, b, hE, hcb, hw⟩
    · obtain ⟨z, E, b, hE, hab, -⟩ := (memΓ a).1 ha
      exact IsOrd.of_mem o hE.1 hab
  -- the union of the approximations
  obtain ⟨E, hEm⟩ := replacement o em uc noLast hC hS idxPairF [P, R] P (fun z q q' _ h h' => by
    obtain ⟨y, hy, hq⟩ := (sat_idxPairF em noLast q z P R).1 h
    obtain ⟨y', hy', hq'⟩ := (sat_idxPairF em noLast q' z P R).1 h'
    obtain rfl := idx_unique em noLast hR hy hy'
    exact pair_unique hq hq')
  have relE : ∀ y z, Rel o E y z ↔ IsIdx P R y z := by
    intro y z
    constructor
    · rintro ⟨q, hq, hpair⟩
      obtain ⟨z', -, h⟩ := (hEm q).1 hq
      obtain ⟨y', hy', hpair'⟩ := (sat_idxPairF em noLast q z' P R).1 h
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair'
      exact hy'
    · intro h
      obtain ⟨q, hq⟩ := exists_pair o em noLast y z
      exact ⟨q, (hEm q).2 ⟨z, idx_mem h, (sat_idxPairF em noLast q z P R).2 ⟨y, h, hq⟩⟩, hq⟩
  have memE : ∀ q, mem o q E → ∃ y z, IsPair o q y z ∧ IsIdx P R y z := by
    intro q hq
    obtain ⟨z, -, h⟩ := (hEm q).1 hq
    obtain ⟨y, hy, hpair⟩ := (sat_idxPairF em noLast q z P R).1 h
    exact ⟨y, z, hpair, hy⟩
  have hAp : IsEnumAp P R E Γ := by
    refine ⟨hΓO, fun q hq => ?_, fun γ hγ => ?_, fun γ x x' h h' => ?_, fun γ x h => ?_⟩
    · obtain ⟨y, z, hpair, hy⟩ := memE q hq
      exact ⟨y, z, hpair, (memΓ y).2 ⟨z, hy⟩⟩
    · obtain ⟨z, hz⟩ := (memΓ γ).1 hγ
      exact ⟨z, (relE γ z).2 hz⟩
    · exact idx_value hR ((relE γ x).1 h) ((relE γ x').1 h')
    · obtain ⟨E₁, b₁, hE₁, hγb₁, hr₁⟩ := (relE γ x).1 h
      obtain ⟨hxP, hnew₁, hleast₁⟩ := hE₁.2.2.2.2 γ x hr₁
      refine ⟨hxP, fun δ y hδ hr => ?_, fun z hzP hn => hleast₁ z hzP fun δ hδ hr => ?_⟩
      · have hδb₁ := hE₁.1.1 γ δ hδ hγb₁
        obtain ⟨y', hy'⟩ := hE₁.2.2.1 δ hδb₁
        obtain rfl := idx_value hR ((relE δ y).1 hr) ⟨E₁, b₁, hE₁, hδb₁, hy'⟩
        exact hnew₁ δ y hδ hy'
      · exact hn δ hδ ((relE δ z).2 ⟨E₁, b₁, hE₁, hE₁.1.1 γ δ hδ hγb₁, hr⟩)
  -- every member of `P` has an index
  have honto : ∀ z, mem o z P → ∃ y, IsIdx P R y z := by
    rcases em (∃ z, mem o z P ∧ ¬ ∃ y, IsIdx P R y z) with ⟨z₀, hz₀P, hz₀⟩ | hall
    · exfalso
      obtain ⟨N, hN⟩ := separation o em uc noLast hC hS (.neg (.ex idxF)) [P, R] P
      have memN : ∀ z, mem o z N ↔ mem o z P ∧ ¬ ∃ y, IsIdx P R y z := by
        intro z
        rw [hN z, SatR_neg, SatR_ex]
        refine and_congr Iff.rfl (not_congr ?_)
        simp only [true_and]
        exact exists_congr fun y => sat_idxF em noLast y z P R
      obtain ⟨m, hmN, hmleast⟩ := hWO.2.2.2.2 N (fun z hz => ((memN z).1 hz).1)
        ⟨z₀, (memN z₀).2 ⟨hz₀P, hz₀⟩⟩
      obtain ⟨hmP, hmno⟩ := (memN m).1 hmN
      obtain ⟨S₁, hS₁⟩ := exists_insert em noLast Γ Γ
      obtain ⟨q₀, hq₀⟩ := exists_pair o em noLast Γ m
      obtain ⟨E₁, hE₁⟩ := exists_insert em noLast E q₀
      have relE₁ : ∀ a c, Rel o E₁ a c ↔ Rel o E a c ∨ (a = Γ ∧ c = m) := by
        intro a c
        constructor
        · rintro ⟨q, hq, hpair⟩
          rcases (hE₁ q).1 hq with hq | rfl
          · exact Or.inl ⟨q, hq, hpair⟩
          · obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hq₀
            exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨q, hq, hpair⟩ | ⟨rfl, rfl⟩)
          · exact ⟨q, (hE₁ q).2 (Or.inl hq), hpair⟩
          · exact ⟨q₀, (hE₁ q₀).2 (Or.inr rfl), hq₀⟩
      have hΓΓ := mem_irrefl Γ
      have hS₁O : IsOrd o S₁ := by
        refine isOrd_of_members em noLast (fun a c hca haS => ?_) (fun a ha => ?_)
        · rcases (hS₁ a).1 haS with ha | rfl
          · exact (hS₁ c).2 (Or.inl (hΓO.1 a c hca ha))
          · exact (hS₁ c).2 (Or.inl hca)
        · rcases (hS₁ a).1 ha with ha | rfl
          · exact IsOrd.of_mem o hΓO ha
          · exact hΓO
      have hAp₁ : IsEnumAp P R E₁ S₁ := by
        refine ⟨hS₁O, fun q hq => ?_, fun γ hγ => ?_, fun γ x x' h h' => ?_, fun γ x h => ?_⟩
        · rcases (hE₁ q).1 hq with hq | rfl
          · obtain ⟨γ, x, hpair, hγ⟩ := hAp.2.1 q hq
            exact ⟨γ, x, hpair, (hS₁ γ).2 (Or.inl hγ)⟩
          · exact ⟨Γ, m, hq₀, (hS₁ Γ).2 (Or.inr rfl)⟩
        · rcases (hS₁ γ).1 hγ with hγ | rfl
          · obtain ⟨x, hx⟩ := hAp.2.2.1 γ hγ
            exact ⟨x, (relE₁ γ x).2 (Or.inl hx)⟩
          · exact ⟨m, (relE₁ _ m).2 (Or.inr ⟨rfl, rfl⟩)⟩
        · rcases (relE₁ γ x).1 h with h | ⟨rfl, rfl⟩ <;> rcases (relE₁ γ x').1 h' with h' | ⟨h1, rfl⟩
          · exact hAp.2.2.2.1 γ x x' h h'
          · subst h1
            exact absurd (enumAp_dom em noLast hAp h) hΓΓ
          · exact absurd (enumAp_dom em noLast hAp h') hΓΓ
          · rfl
        · rcases (relE₁ γ x).1 h with h | ⟨rfl, rfl⟩
          · obtain ⟨hxP, hnew, hleast⟩ := hAp.2.2.2.2 γ x h
            have hγΓ := enumAp_dom em noLast hAp h
            refine ⟨hxP, fun δ y hδ hr => ?_, fun z hzP hn => hleast z hzP fun δ hδ hr =>
              hn δ hδ ((relE₁ δ z).2 (Or.inl hr))⟩
            rcases (relE₁ δ y).1 hr with hr | ⟨rfl, -⟩
            · exact hnew δ y hδ hr
            · exact absurd (hΓO.1 γ _ hδ hγΓ) hΓΓ
          · refine ⟨hmP, fun δ y hδ hr => ?_, fun z hzP hn => ?_⟩
            · rcases (relE₁ δ y).1 hr with hr | ⟨rfl, -⟩
              · rintro rfl
                exact hmno ⟨δ, (relE δ _).1 hr⟩
              · exact absurd hδ hΓΓ
            · have hzN : mem o z N := by
                refine (memN z).2 ⟨hzP, ?_⟩
                rintro ⟨y, hy⟩
                have hyΓ := (memΓ y).2 ⟨z, hy⟩
                exact hn y hyΓ ((relE₁ y z).2 (Or.inl ((relE y z).2 hy)))
              rcases hWO.2.2.2.1 z _ hzP hmP with h1 | h1 | h1
              · exact absurd h1 (hmleast z hzN)
              · exact Or.inl h1
              · exact Or.inr h1
      exact hmno ⟨Γ, E₁, S₁, hAp₁, (hS₁ Γ).2 (Or.inr rfl), (relE₁ Γ m).2 (Or.inr ⟨rfl, rfl⟩)⟩
    · intro z hz
      rcases em (∃ y, IsIdx P R y z) with h | h
      · exact h
      · exact absurd ⟨z, hz, h⟩ hall
  have hfun : IsFun o E Γ P := by
    refine ⟨fun q hq => ?_, hAp.2.2.1, hAp.2.2.2.1⟩
    obtain ⟨y, z, hpair, hy⟩ := memE q hq
    exact ⟨y, z, hpair, (memΓ y).2 ⟨z, hy⟩, idx_mem hy⟩
  refine ⟨Γ, E, hΓO, hAp, ⟨hfun, fun a a' c h h' => enumAp_inj em noLast hAp h h'⟩,
    ⟨hfun, fun z hz => ?_⟩⟩
  obtain ⟨y, hy⟩ := honto z hz
  exact ⟨y, (memΓ y).2 ⟨z, hy⟩, (relE y z).2 hy⟩

include em noLast in
/-- **`κ⁺ ≤ 2^κ`**: under collection for stages (`L.Collects`) and for subclasses of a stage
(`L.CollectsPow`), with limit stages unbounded and the nonzero ones at or above the stage of `ω`,
every ordinal `ρ` whose nonzero members are images of `κ` (in particular `ρ = κ⁺`) injects into
`𝒫(κ) ∩ L W`. -/
theorem lePow_succ (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) (S : NatStages o)
    (hC : Collects o) (hCP : CollectsPow o) (hom_lim : OmegaLeLimits S)
    (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) {κ ρ : L o} (hρ : IsOrd o ρ)
    (hsmall : ∀ α, mem o α ρ → (∃ z, mem o z α) → ∃ f, Surj o f κ α) : LePow o ρ κ := by
  obtain ⟨P, hP⟩ := powerSet o em noLast hCP κ
  obtain ⟨R, hR⟩ := exists_isLtSetOn em noLast S hom_lim hlim P
  obtain ⟨θ, E, hθ, -, hi, hs⟩ :=
    exists_enum em noLast uc hC (seqBounded_of_collects o em noLast S hC) (isWellOrderOn_of_isLtSetOn em noLast hR)
  exact lePow_of_enum em noLast hP hθ hi hs hρ hsmall

/-- `ρ = κ⁺`: `ρ` is the least nonzero ordinal that is no image of `κ`. The condition that `ρ` is nonzero is needed,
since no function maps a nonempty set to `∅`. -/
def IsCardSucc (κ ρ : L o) : Prop :=
  IsOrd o ρ ∧ (∀ f, ¬ Surj o f κ ρ) ∧ (∀ α, mem o α ρ → (∃ z, mem o z α) → ∃ f, Surj o f κ α) ∧ ∃ z, mem o z ρ

include em noLast in
/-- **`κ⁺ ≤ 2^κ`**: `ρ ≤ 2^κ` for every `ρ` with `L.IsCardSucc κ ρ`, under the hypotheses of `L.lePow_succ`. -/
theorem lePow_cardSucc (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α) (S : NatStages o)
    (hC : Collects o) (hCP : CollectsPow o) (hom_lim : OmegaLeLimits S)
    (hlim : ∀ v : W, ∃ μ, o.lt v μ ∧ o.IsLimit μ) {κ ρ : L o} (h : IsCardSucc κ ρ) :
    LePow o ρ κ :=
  lePow_succ em noLast uc S hC hCP hom_lim hlim h.1 h.2.2.1

end L

end Constructible.Hierarchy
