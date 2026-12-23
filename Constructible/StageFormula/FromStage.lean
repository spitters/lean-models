/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.StageFormula.Complete
import Constructible.StageFormula.DefinableStep

/-!
# The formula `y = L_b` started at a stage `L_c`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical forms are `SatR_append` and `L.stageSet_mono`.

The recursion of `N.StageEqSem` starts at `∅`, and its witnesses for the stages below the codes of
formulas lie above those codes. `N.StageEqFromSem` starts the recursion at a stage `L_c` given as a
parameter `Lc` with its ordinal `bc`: the relation `f` is total on the ordinals `γ` with
`bc ≤ γ ≤ b`, `f(bc) = Lc`, `f(γ + 1) = Def(f(γ))`, and `f(λ) = ⋃_{bc ≤ γ < λ} f(γ)` at limits
`λ > bc`.

* `stageEqFromF`: the formula over `[y, b, K, ω, 0 … 4, bc, Lc]`;
* `sat_stageEqFromF`: in a stage `L_δ` above `ω`, `stageEqFromF` means `N.StageEqFromSem`;
* `stageEqFrom_sound_dom`: **soundness**: in a domain holding valuation codes of the lists of the
  stages below `u`, `N.StageEqFromSem` at `(y, ordL u)` with `Lc = L_c`, `bc = ordL c` gives `y = L_u`.

Counterpart: Devlin, *Constructibility*, II.2 (the function `α ↦ L_α` is `Σ₁` over limit levels);
Paulson, Isabelle/ZF `L_axioms.thy`.
-/

set_option linter.concreteInstances false

universe u

/-- **Appending values above the variables of a formula** does not change its meaning. -/
theorem Constructible.Rel.SatR_append [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop} :
    ∀ (φ : Constructible.Hierarchy.Form) (n : Nat) (v r : List α), Constructible.Hierarchy.Form.vlt n φ = true → n ≤ v.length →
      (SatR D m e φ (v ++ r) ↔ SatR D m e φ v) := by
  intro φ
  induction φ with
  | mem i j =>
    intro n v r hb hn
    simp only [Constructible.Hierarchy.Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [SatR, List.getElem?_append_left (Nat.lt_of_lt_of_le hb.1 hn),
      List.getElem?_append_left (Nat.lt_of_lt_of_le hb.2 hn)]
  | eq i j =>
    intro n v r hb hn
    simp only [Constructible.Hierarchy.Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [SatR, List.getElem?_append_left (Nat.lt_of_lt_of_le hb.1 hn),
      List.getElem?_append_left (Nat.lt_of_lt_of_le hb.2 hn)]
  | neg φ ih =>
    intro n v r hb hn
    exact imp_congr (ih n v r hb hn) Iff.rfl
  | and φ ψ ih ih' =>
    intro n v r hb hn
    simp only [Constructible.Hierarchy.Form.vlt, Bool.and_eq_true] at hb
    exact and_congr (ih n v r hb.1 hn) (ih' n v r hb.2 hn)
  | ex φ ih =>
    intro n v r hb hn
    exact Truth.J_congr (exists_congr fun x => and_congr Iff.rfl
      (ih (n + 1) (x :: v) r hb (Nat.succ_le_succ hn)))

namespace Constructible.Hierarchy

/-- **Appending values above the variables of a formula** does not change its meaning. -/
theorem SatR_append {α : Type u} {D : α → Prop} {m e : α → α → Prop} :
    ∀ (φ : Form) (n : Nat) (v r : List α), Form.vlt n φ = true → n ≤ v.length →
      (SatR D m e φ (v ++ r) ↔ SatR D m e φ v) := by
  intro φ
  induction φ with
  | mem i j =>
    intro n v r hb hn
    simp only [Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [SatR, List.getElem?_append_left (Nat.lt_of_lt_of_le hb.1 hn),
      List.getElem?_append_left (Nat.lt_of_lt_of_le hb.2 hn)]
  | eq i j =>
    intro n v r hb hn
    simp only [Form.vlt, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [SatR, List.getElem?_append_left (Nat.lt_of_lt_of_le hb.1 hn),
      List.getElem?_append_left (Nat.lt_of_lt_of_le hb.2 hn)]
  | neg φ ih =>
    intro n v r hb hn
    exact not_congr (ih n v r hb hn)
  | and φ ψ ih ih' =>
    intro n v r hb hn
    simp only [Form.vlt, Bool.and_eq_true] at hb
    exact and_congr (ih n v r hb.1 hn) (ih' n v r hb.2 hn)
  | ex φ ih =>
    intro n v r hb hn
    exact exists_congr fun x => and_congr Iff.rfl
      (ih (n + 1) (x :: v) r hb (Nat.succ_le_succ hn))

/-- Context `[z, u, p, γ, f, b', y, b, K, ω, 0 … 4, bc, Lc]`: if `γ = bc` then `z = Lc`. -/
def baseF : Form :=
  .imp (.and (Form.ball 3 (.mem 0 16)) (Form.ball 15 (.mem 0 4)))
    (.and (Form.ball 0 (.mem 0 17)) (Form.ball 16 (.mem 0 1)))

/-- Same context: `bc ∈ γ`. -/
def limGF : Form := .mem 15 3

/-- The conditions at `(γ, z)`, started at `bc`. -/
def condFC : Form := .and baseF (.and succF (.imp (.and limHF limGF) (.and unionSubF subUnionF)))

/-- Context `[f, b', y, b, K, ω, 0 … 4, bc, Lc]`: every `(γ, z) ∈ f` with `γ ∈ b'` has `γ ∉ bc`
and satisfies the conditions. -/
def stepFC : Form :=
  Form.ball 1 (Form.ball 1 (Form.ball 0 (Form.ball 0
    (.imp (Form.fPair 2 3 0) (.and (.neg (.mem 3 15)) condFC)))))

/-- Same context: `f` is total on the `γ ∈ b'` with `γ ∉ bc`. -/
def totFC : Form :=
  Form.ball 1 (.imp (.neg (.mem 0 12)) (Form.bex 1 (Form.bex 0 (Form.bex 0 (Form.fPair 2 3 0)))))

/-- **The formula of `y = L_b`, started at `bc`**, over `[y, b, K, ω, 0 … 4, bc, Lc]`. -/
def stageEqFromF : Form :=
  .and (Form.rename ren1 fOrd)
    (.ex (.ex (.and (Form.fSuccF 3 1) (.and totFC (.and stepFC (L.fRel 0 3 2))))))

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form fOrd succF limHF unionSubF subUnionF ren1 baseF limGF condFC stepFC totFC stageEqFromF)
open Hierarchy.L (fRel delta0_fRel)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-- Two sets with the same members, as two bounded statements. -/
theorem eq_iff_sub {x y : S} : ((∀ t, M.mem t x → M.mem t y) ∧ ∀ t, M.mem t y → M.mem t x) ↔ x = y :=
  ⟨fun h => M.ext _ _ fun t => ⟨h.1 t, h.2 t⟩, fun h => h ▸ ⟨fun _ h => h, fun _ h => h⟩⟩

namespace NatStages

variable (N : M.NatStages)

/-- The conditions of `N.StageEqFromSem` at `(γ, z)`. -/
abbrev FromStageClauses (D : S → Prop) (K bc Lc f b' γ z : S) : Prop :=
  (M.mem γ bc → J False) ∧ (γ = bc → z = Lc) ∧ N.SuccClause D K f b' γ z ∧
    (M.IsLimSet γ ∧ M.mem bc γ → M.IsUnionOf f γ z)

/-- `y = L_b`, started at `bc` with `f(bc) = Lc`, with its unbounded quantifiers over `D`. -/
def StageEqFromSem (D : S → Prop) (K bc Lc y b : S) : Prop :=
  M.IsOrd b ∧ J (∃ b', D b' ∧ ∃ f, D f ∧ M.IsSuccSet b b' ∧
    (∀ γ, M.mem γ b' → (M.mem γ bc → J False) → J (∃ z, M.Rel f γ z)) ∧
    (∀ γ z, M.mem γ b' → M.Rel f γ z → N.FromStageClauses D K bc Lc f b' γ z) ∧ M.Rel f b y)

instance (D : S → Prop) (K bc Lc y b : S) : Closed (N.StageEqFromSem D K bc Lc y b) :=
  inferInstanceAs (Closed (_ ∧ J _))

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

section Formula

variable {D : S → Prop} (htr : ∀ y z, D y → M.mem z y → D z)

include htr

theorem sat_condFC {z u p γ f b' y b K bc Lc : S}
    (hv : ∀ x ∈ z :: u :: p :: γ :: f :: b' :: y :: b :: (N.stageEqPar K ++ [bc, Lc]), D x) :
    SatR D M.mem Eq (.and (.neg (.mem 3 15)) condFC)
      (z :: u :: p :: γ :: f :: b' :: y :: b :: (N.stageEqPar K ++ [bc, Lc])) ↔
        N.FromStageClauses D K bc Lc f b' γ z := by
  refine and_congr (satD_neg (satD_mem rfl rfl)) (and_congr (satD_imp ?_ ?_) (and_congr
    (N.sat_succF noLast htr hv) (satD_imp (and_congr (M.sat_limHF htr hv) (satD_mem rfl rfl))
      (M.sat_limCF noLast htr hv))))
  · exact (and_congr (satD_ball htr hv rfl fun x _ => satD_mem rfl rfl)
      (satD_ball htr hv rfl fun x _ => satD_mem rfl rfl)).trans eq_iff_sub
  · exact (and_congr (satD_ball htr hv rfl fun x _ => satD_mem rfl rfl)
      (satD_ball htr hv rfl fun x _ => satD_mem rfl rfl)).trans eq_iff_sub

/-- **The formula of `y = L_b` started at `bc` means `StageEqFromSem`** in a transitive domain
that contains the values and in which `fOrd` defines the ordinals at `b`. -/
theorem sat_stageEqFromF_dom {y b K bc Lc : S} (hv : ∀ x ∈ y :: b :: (N.stageEqPar K ++ [bc, Lc]), D x)
    (hord : SatR D M.mem Eq (Form.rename ren1 fOrd) (y :: b :: (N.stageEqPar K ++ [bc, Lc])) ↔ M.IsOrd b) :
    SatR D M.mem Eq stageEqFromF (y :: b :: (N.stageEqPar K ++ [bc, Lc])) ↔ N.StageEqFromSem D K bc Lc y b := by
  have := M.eqS_closed
  refine and_congr hord (satD_ex hv fun b' hb' => satD_ex hb' fun f hf => satD_J ?_)
  refine and_congr (satD_of htr hf (Form.delta0_fSuccF 3 1) (M.sat_fSuccF rfl rfl)) ?_
  refine and_congr (satD_ball htr hf rfl fun γ hγ => satD_imp (satD_neg (satD_mem rfl rfl))
    (M.satD_dom noLast htr hγ rfl)) ?_
  refine and_congr ?_ (satD_of htr hf (delta0_fRel 0 3 2) (M.sat_fRel noLast rfl rfl rfl))
  have e : SatR D M.mem Eq stepFC (f :: b' :: y :: b :: (N.stageEqPar K ++ [bc, Lc])) ↔
      ∀ γ, M.mem γ b' → ∀ z, M.Rel f γ z → N.FromStageClauses D K bc Lc f b' γ z :=
    satD_ball htr hf rfl fun γ hγ => M.satD_rball noLast htr hγ rfl fun z u p hz => N.sat_condFC noLast htr hz
  exact e.trans ⟨fun h γ z h1 h2 => h γ h1 z h2, fun h γ h1 z h2 => h γ z h1 h2⟩

end Formula

/-- **The formula of `y = L_b` started at `bc` means `StageEqFromSem`** in a stage `L_δ` above `ω`, for
parameters in `L_δ`. -/
theorem sat_stageEqFromF {δ : V} (hom : M.o.lt N.om δ) {y b K bc Lc : S} (hy : M.stageLt δ y)
    (hb : M.stageLt δ b) (hK : M.stageLt δ K) (hbc : M.stageLt δ bc) (hLc : M.stageLt δ Lc) :
    M.Sat δ stageEqFromF (y :: b :: (N.stageEqPar K ++ [bc, Lc])) ↔ N.StageEqFromSem (M.stageLt δ) K bc Lc y b := by
  refine N.sat_stageEqFromF_dom noLast (stage_trans δ) (forall_cons hy (forall_cons hb fun x hx => ?_)) (M.sat_ord1 hb)
  rcases List.mem_append.1 hx with hx | hx
  · exact forall_cons hK (N.params_stage hom) x hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hbc
    · exact hLc

/-- **Soundness of `y = L_β` started at `L_c`**: if `StageEqFromSem` holds with `bc = ordL c` and
`Lc = L_c` in a domain `D` holding valuation codes of the lists of the stages below `u`, for `y` and
the ordinal of `u`, then `y = L_u`. -/
theorem stageEqFrom_sound_dom {D : S → Prop} {K : S}
    (hK : ∀ c, M.mem c K ↔ J (∃ φ, N.IsCode c φ)) {y : S} {c u : V}
    (hcodeD : ∀ v', M.o.lt v' u → ∀ l : List S, (∀ x ∈ l, M.mem x (M.stageSet v')) →
      J (∃ s, N.IsValCode s l ∧ D s))
    (h : N.StageEqFromSem D K (M.ordL c) (M.stageSet c) y (M.ordL u)) : y = M.stageSet u := by
  have := M.eqS_closed
  obtain ⟨_, h⟩ := h
  jobtain ⟨b', _, f, _, hsucc, htot, hstep, hfy⟩ := h
  have memb' : ∀ v, M.o.le v u → M.mem (M.ordL v) b' := fun v => M.mem_succSet_of_le hsucc
  have notc : ∀ v, M.o.le c v → M.mem (M.ordL v) (M.ordL c) → J False := fun v hv hm =>
    M.o.irrefl _ (M.o.lt_of_le_of_lt hv ((M.ordL_mem_iff v c).1 hm))
  have claim : ∀ v, M.o.le v u → ∀ z, M.Rel f (M.ordL v) z → z = M.stageSet v := by
    intro v
    refine M.o.wf.induction (C := fun v => M.o.le v u → ∀ z, M.Rel f (M.ordL v) z → z = M.stageSet v) v
      fun v ih hvu z hz => ?_
    obtain ⟨hnc, hB, hS, hL⟩ := hstep (M.ordL v) z (memb' v hvu) hz
    have below : ∀ w, M.o.lt w v → M.o.le w u := fun w hw => M.o.le_of_lt (M.o.lt_of_lt_of_le hw hvu)
    jcases M.o.tri c v with hlt | rfl | hgt
    · jcases M.stage_cases v with hmin | ⟨v', hv'⟩ | ⟨hlim, _, _⟩
      · exact absurd' (hmin c hlt)
      · exact N.succ_sound noLast hK (hcodeD v' (M.o.lt_of_lt_of_le hv'.1 hvu)) hS hv' (memb' v' (below v' hv'.1))
          (htot _ (memb' v' (below v' hv'.1)) (notc v' (hv'.2 c hlt))) (ih v' hv'.1 (below v' hv'.1))
      · refine M.union_sound hlim (hL ⟨M.isLimSet_ordL hlim hlt, (M.ordL_mem_iff c v).2 hlt⟩)
          (fun w hw => ih w hw (below w hw)) fun w hw => ?_
        exact map (fun ⟨w', hw', hww', hcw'⟩ => ⟨w', hww', hw', htot _ (memb' w' (below w' hw')) (notc w' hcw')⟩)
          (M.o.exists_max_lt hw hlt)
    · exact hB rfl
    · exact absurd' (hnc ((M.ordL_mem_iff v c).2 hgt))
  exact claim u (M.o.le_refl u) y hfy

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy.L

/-- The stage sets increase. -/
theorem stageSet_mono {W : Type u} {o : WO W} {v w : W} (h : o.le v w) {x : L o}
    (hx : mem o x (stageSet o v)) : mem o x (stageSet o w) :=
  (mem_stageSet o w x).2 (stageLt_mono o h ((mem_stageSet o v x).1 hx))

end Constructible.Hierarchy.L
