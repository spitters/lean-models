/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.PowerSetEnumeration

/-!
# Approximations of the enumeration of a well-ordered set

For a set `P` with a well-order `R` given as a set of pairs (`L.IsWellOrderOn P R`; for instance
`<_L`, `L.isWellOrderOn_of_isLtSetOn`), `L.IsEnumAp P R E b`:
`E` is a function on the ordinal `b` whose value at `γ` is the `R`-least member of `P` outside
`E[γ]`. `enumApF` is this property as a formula over `[E, b, P, R]` (`L.sat_enumApF`, in all of
`L W`). Two approximations agree where both are defined (`L.enumAp_agree`), and an approximation
is injective (`L.enumAp_inj`).

Counterpart: Jech, *Set Theory*, Theorem 2.15 (transfinite recursion) and Theorem 2.12 (every
well-ordered set is isomorphic to an ordinal).
-/

namespace Constructible.Hierarchy

universe u

/-- Over `[E, b, …]`: the members of `E` are pairs `(γ, x)` with `γ ∈ b`. -/
def enumDomF : Form := .all (.imp (.mem 0 1) (.ex (.ex (.and (Form.fPair 2 1 0) (.mem 1 4)))))

/-- Over `[E, b, …]`: `E` is total on `b`. -/
def enumTotF : Form := .all (.imp (.mem 0 2) (.ex (L.fRel 2 1 0)))

/-- Over `[E, …]`: `E` is functional. -/
def enumFunF : Form := .all (.all (.all (.imp (.and (L.fRel 3 2 1) (L.fRel 3 2 0)) (.eq 1 0))))

/-- Over `[x, γ, E, b, P, R]`: no value of `E` below `γ` is `x`. -/
def enumNewF : Form := .all (.all (.imp (.and (.mem 1 3) (L.fRel 4 1 0)) (.neg (.eq 0 2))))

/-- Over `[x, γ, E, b, P, R]`: every `z ∈ P` that is no value of `E` below `γ` is `x` or above
`x` in `R`. -/
def enumLeastF : Form :=
  .all (.imp (.mem 0 5) (.imp (.all (.imp (.mem 0 3) (.neg (L.fRel 4 0 1))))
    (.or (.eq 0 1) (L.fRel 6 1 0))))

/-- Over `[E, b, P, R]`: every value `x = E(γ)` is in `P`, new, and `R`-least among the new. -/
def enumStepF : Form :=
  .all (.all (.imp (L.fRel 2 1 0) (.and (.mem 0 4) (.and enumNewF enumLeastF))))

/-- **Approximations of the enumeration** as a formula over `[E, b, P, R]`. -/
def enumApF : Form :=
  .and (Form.rename ren1 fOrd) (.and enumDomF (.and enumTotF (.and enumFunF enumStepF)))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

/-- `E` is a function on the ordinal `b` whose value at `γ` is the `R`-least member of `P`
outside `E[γ]`. -/
def IsEnumAp (P R E b : L o) : Prop :=
  IsOrd o b ∧ (∀ q, mem o q E → ∃ γ x, IsPair o q γ x ∧ mem o γ b) ∧
    (∀ γ, mem o γ b → ∃ x, Rel o E γ x) ∧ (∀ γ x x', Rel o E γ x → Rel o E γ x' → x = x') ∧
    ∀ γ x, Rel o E γ x → mem o x P ∧ (∀ δ y, mem o δ γ → Rel o E δ y → ¬ y = x) ∧
      ∀ z, mem o z P → (∀ δ, mem o δ γ → ¬ Rel o E δ z) → z = x ∨ Rel o R x z

include em in
/-- `fOrd` defines the ordinals in all of `L W`. -/
theorem sat_fOrd_full (x : L o) : SatR (fun _ => True) (mem o) Eq fOrd [x] ↔ IsOrd o x := by
  simp only [fOrd, fTrans, fTransRel, fTri, SatR_all em, SatR_imp em, SatR_or em, SatR_and,
    SatR_mem01, SatR_mem02, SatR_mem12, SatR_mem10, SatR_eq10, SatR_mem03, SatR_mem13,
    SatR_mem23, SatR_mem21, SatR_mem20, true_implies, IsOrd, IsTrans]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b hba hax => h1 a b ⟨hba, hax⟩, fun a b c ha hb hc hab hbc =>
      h2 a b c ⟨ha, hb, hc, hab, hbc⟩, fun a b ha hb => ?_⟩
    rcases h3 a b ⟨ha, hb⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b ⟨hba, hax⟩ => h1 a b hba hax, fun a b c ⟨ha, hb, hc, hab, hbc⟩ =>
      h2 a b c ha hb hc hab hbc, fun a b ⟨ha, hb⟩ => ?_⟩
    rcases h3 a b ha hb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

include em noLast in
/-- **The meaning of `enumApF`** in all of `L W`. -/
theorem sat_enumApF (E b P R : L o) :
    SatR (fun _ => True) (mem o) Eq enumApF [E, b, P, R] ↔ IsEnumAp P R E b := by
  have hord : SatR (fun _ => True) (mem o) Eq (Form.rename ren1 fOrd) [E, b, P, R] ↔ IsOrd o b := by
    rw [SatR_rename_lt fOrd 1 ren1 [b] _ fOrd_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl), sat_fOrd_full em]
  have hdom : SatR (fun _ => True) (mem o) Eq enumDomF [E, b, P, R] ↔
      ∀ q, mem o q E → ∃ γ x, IsPair o q γ x ∧ mem o γ b := by
    rw [enumDomF, SatR_all em]
    refine forall_congr' fun q => ?_
    rw [SatR_imp em, SatR_mem_at rfl rfl, SatR_ex]
    simp only [true_implies, true_and, SatR_ex, SatR_and]
    refine imp_congr_right fun _ => exists_congr fun γ => exists_congr fun x => ?_
    rw [sat_fPair o em noLast rfl rfl rfl, SatR_mem_at rfl rfl]
  have htot : SatR (fun _ => True) (mem o) Eq enumTotF [E, b, P, R] ↔
      ∀ γ, mem o γ b → ∃ x, Rel o E γ x := by
    rw [enumTotF, SatR_all em]
    refine forall_congr' fun γ => ?_
    rw [SatR_imp em, SatR_mem_at rfl rfl, SatR_ex]
    simp only [true_implies, true_and]
    refine imp_congr_right fun _ => exists_congr fun x => ?_
    rw [sat_fRel o em noLast rfl rfl rfl]
  have hfun : SatR (fun _ => True) (mem o) Eq enumFunF [E, b, P, R] ↔
      ∀ γ x x', Rel o E γ x → Rel o E γ x' → x = x' := by
    simp only [enumFunF, SatR_all em, true_implies]
    refine forall_congr' fun γ => forall_congr' fun x => forall_congr' fun x' => ?_
    rw [SatR_imp em, SatR_and, sat_fRel o em noLast rfl rfl rfl, sat_fRel o em noLast rfl rfl rfl,
      SatR_eq_at rfl rfl]
    exact ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩
  have hstep : SatR (fun _ => True) (mem o) Eq enumStepF [E, b, P, R] ↔
      ∀ γ x, Rel o E γ x → mem o x P ∧ (∀ δ y, mem o δ γ → Rel o E δ y → ¬ y = x) ∧
        ∀ z, mem o z P → (∀ δ, mem o δ γ → ¬ Rel o E δ z) → z = x ∨ Rel o R x z := by
    simp only [enumStepF, SatR_all em, true_implies]
    refine forall_congr' fun γ => forall_congr' fun x => ?_
    rw [SatR_imp em, sat_fRel o em noLast rfl rfl rfl, SatR_and, SatR_mem_at rfl rfl, SatR_and]
    refine imp_congr_right fun _ => and_congr Iff.rfl (and_congr ?_ ?_)
    · simp only [enumNewF, SatR_all em, true_implies]
      refine forall_congr' fun δ => forall_congr' fun y => ?_
      rw [SatR_imp em, SatR_and, SatR_mem_at rfl rfl, sat_fRel o em noLast rfl rfl rfl, SatR_neg,
        SatR_eq_at rfl rfl]
      exact ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩
    · simp only [enumLeastF, SatR_all em, true_implies]
      refine forall_congr' fun z => ?_
      rw [SatR_imp em, SatR_mem_at rfl rfl, SatR_imp em, SatR_all em, SatR_or em,
        SatR_eq_at rfl rfl, sat_fRel o em noLast rfl rfl rfl]
      refine imp_congr_right fun _ => imp_congr ?_ Iff.rfl
      refine forall_congr' fun δ => ?_
      rw [SatR_imp em, SatR_mem_at rfl rfl, SatR_neg, sat_fRel o em noLast rfl rfl rfl]
      simp only [true_implies]
  rw [enumApF, SatR_and, SatR_and, SatR_and, SatR_and, hord, hdom, htot, hfun, hstep]
  rfl

/-- `R` is a strict well-order of the members of `P`, as a set of pairs (the properties of
`L.isWellOrder_ltSetOn`). -/
def IsWellOrderOn (P R : L o) : Prop :=
  (∀ p, mem o p R → ∃ a b, mem o a P ∧ mem o b P ∧ IsPair o p a b) ∧
    (∀ a, mem o a P → ¬ Rel o R a a) ∧
    (∀ a b c, mem o a P → mem o b P → mem o c P → Rel o R a b → Rel o R b c → Rel o R a c) ∧
    (∀ a b, mem o a P → mem o b P → Rel o R a b ∨ a = b ∨ Rel o R b a) ∧
    (∀ y, (∀ z, mem o z y → mem o z P) → (∃ z, mem o z y) →
      ∃ m, mem o m y ∧ ∀ z, mem o z y → ¬ Rel o R z m)

include em noLast in
/-- The set of the pairs `a <_L b` of members of `P` is a strict well-order of `P`. -/
theorem isWellOrderOn_of_isLtSetOn {P R : L o} (hR : IsLtSetOn P R) : IsWellOrderOn P R :=
  isWellOrder_ltSetOn em noLast hR

/-- **Two approximations agree** where both are defined. -/
theorem enumAp_agree {P R E E' b b' : L o} (hR : IsWellOrderOn P R) (hE : IsEnumAp P R E b)
    (hE' : IsEnumAp P R E' b') :
    ∀ γ, mem o γ b → mem o γ b' → ∀ x x', Rel o E γ x → Rel o E' γ x' → x = x' := by
  intro γ
  induction γ using wfInduction (mem_wf o) with
  | _ γ ih =>
    intro hγb hγb' x x' h h'
    have hsame : ∀ z, (∀ δ, mem o δ γ → ¬ Rel o E δ z) ↔ (∀ δ, mem o δ γ → ¬ Rel o E' δ z) := by
      intro z
      constructor
      · intro hn δ hδ hr'
        obtain ⟨y, hy⟩ := hE.2.2.1 δ (hE.1.1 γ δ hδ hγb)
        obtain rfl := ih δ hδ (hE.1.1 γ δ hδ hγb) (hE'.1.1 γ δ hδ hγb') y z hy hr'
        exact hn δ hδ hy
      · intro hn δ hδ hr
        obtain ⟨y, hy⟩ := hE'.2.2.1 δ (hE'.1.1 γ δ hδ hγb')
        obtain rfl := ih δ hδ (hE.1.1 γ δ hδ hγb) (hE'.1.1 γ δ hδ hγb') z y hr hy
        exact hn δ hδ hy
    obtain ⟨hxP, hxnew, hxleast⟩ := hE.2.2.2.2 γ x h
    obtain ⟨hx'P, hx'new, hx'least⟩ := hE'.2.2.2.2 γ x' h'
    have hnx' : ∀ δ, mem o δ γ → ¬ Rel o E δ x' :=
      (hsame x').2 fun δ hδ hr => hx'new δ x' hδ hr rfl
    have hnx : ∀ δ, mem o δ γ → ¬ Rel o E' δ x :=
      (hsame x).1 fun δ hδ hr => hxnew δ x hδ hr rfl
    rcases hxleast x' hx'P hnx' with h1 | h1
    · exact h1.symm
    rcases hx'least x hxP hnx with h2 | h2
    · exact h2
    exact absurd (hR.2.2.1 x x' x hxP hx'P hxP h1 h2) (hR.2.1 x hxP)

include em noLast in
/-- The arguments of an approximation are in its domain. -/
theorem enumAp_dom {P R E b γ x : L o} (hE : IsEnumAp P R E b) (h : Rel o E γ x) : mem o γ b := by
  obtain ⟨q, hq, hpair⟩ := h
  obtain ⟨γ', x', hpair', hγ'⟩ := hE.2.1 q hq
  obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair'
  exact hγ'

include em noLast in
/-- **An approximation is injective.** -/
theorem enumAp_inj {P R E b : L o} (hE : IsEnumAp P R E b) {γ γ' x : L o} (h : Rel o E γ x)
    (h' : Rel o E γ' x) : γ = γ' := by
  have hγ := enumAp_dom em noLast hE h
  have hγ' := enumAp_dom em noLast hE h'
  rcases ord_tri em noLast (IsOrd.of_mem o hE.1 hγ) (IsOrd.of_mem o hE.1 hγ') with h1 | h1 | h1
  · exact absurd rfl ((hE.2.2.2.2 γ' x h').2.1 γ x h1 h)
  · exact h1
  · exact absurd rfl ((hE.2.2.2.2 γ x h).2.1 γ' x h1 h')

end L

end Constructible.Hierarchy
