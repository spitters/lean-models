/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.Collapse

/-!
# Condensation for stage-closed elementary substructures

The statements are relative to `[Truth]` and over a universe `M : UnivC V S`; the classical ones are
recovered at `UnivC.classic em uc o`. The classical hull `L.StageHull` is a separate inductive predicate, equal
to the general one (`L.stageHull_eq`).

* `good_all`: for an elementary substructure `X` of `L_δ` that is stage-closed, every stage `w`
  has a `γ ≤ w` such that the collapse maps `X ∩ L_w` onto `L_γ` (`Good`). The induction over
  `w` distinguishes: no stage of `X` below `w` (then `X ∩ L_w = ∅`); a largest stage `u` of `X`
  below `w` (then `X ∩ L_w` consists of `X ∩ L_u` and the elements of `X` defined over `L_u`, and
  collapses onto `L_{γ_u + 1} = Def(L_{γ_u})`, by parameter reflection `param_reflect` and
  `good_def`); stages of `X` unbounded below `w` (a union). `X` need not be closed under `J`.
* `condensation_iso_stageClosed`: **a stage-closed elementary substructure of `L_δ` is
  isomorphic to a stage `L_γ`** (`IsoStage`).
* `StageHull`: the Skolem hull closed also under `x ↦ L_u`, `u` the stage of the least name of `x`;
  `stageHull_elem` (elementary, Tarski–Vaught) and `stageHull_stageClosed`. So the hypotheses of
  `condensation_iso_stageClosed` hold for the hulls used in condensation.

This is the collapse step of condensation for the Skolem hulls of the proof.

Counterpart: Devlin, *Constructibility*, II.5, Lemma 5.2; Jech, *Set Theory*, Lemma 13.17;
Paulson does not formalize condensation in Isabelle/ZF.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy.L

/-- Moves the variable `k` to the front: `j < k ↦ j + 1`, `k ↦ 0`, `j > k ↦ j`. -/
def toFront (k j : Nat) : Nat := if j < k then j + 1 else if j = k then 0 else j

theorem getElem?_toFront {α : Type u} (a : List α) (x S : α) :
    ∀ j, (x :: (a ++ [S]))[toFront a.length j]? = (a ++ [x, S])[j]? := by
  intro j
  unfold toFront
  rcases Nat.lt_trichotomy j a.length with hlt | rfl | hgt
  · rw [ite_eq_left hlt, List.getElem?_cons_succ, List.getElem?_append_left hlt,
      List.getElem?_append_left hlt]
  · rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    rfl
  · obtain ⟨d, rfl⟩ : ∃ d, j = a.length + 1 + d := ⟨j - (a.length + 1), by omega⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show a.length + 1 + d = (a.length + d) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show a.length + d - a.length = d by omega, show a.length + d + 1 - a.length = d + 1 by omega,
      List.getElem?_cons_succ]

end Constructible.Hierarchy.L

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (toFront getElem?_toFront)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

/-! ## Stages compared by their members -/

theorem le_of_not_lt {a b : V} (h : M.o.lt b a → J False) : M.o.le a b := by
  jcases M.o.tri a b with h1 | h1 | h1
  · exact M.o.le_of_lt h1
  · exact ret (Or.inr h1)
  · exact absurd' (h h1)

theorem stage_le_of_sub {γ γ' : V} (h : ∀ y, M.stageLt γ y → M.stageLt γ' y) : M.o.le γ γ' :=
  le_of_not_lt fun h1 => M.not_stageLt_ordL γ' (h _ (M.ordL_stage h1))

theorem stage_eq_of_iff {γ γ' : V} (h : ∀ y, M.stageLt γ y ↔ M.stageLt γ' y) : γ = γ' := by
  have := M.eqV_closed
  jcases stage_le_of_sub (fun y => (h y).1) with h1 | h1
  · jcases stage_le_of_sub (fun y => (h y).2) with h2 | h2
    · exact absurd' (M.o.irrefl γ (M.o.trans h1 h2))
    · exact h2.symm
  · exact h1

/-! ## Existence of defined sets in an elementary substructure -/

/-- **A set defined over a stage of `X` with parameters in `X` is in `X`**, under the modality. -/
theorem exists_in_elem {X : S → Prop} {δ u : V} (hX : M.Elem X δ) (hS : X (M.stageSet u))
    {ψ : Form} {a : List S} (ha : ∀ p ∈ a, X p ∧ M.stageLt u p) {x : S}
    (hd : M.Defines u ψ a x) : J (X x) := by
  have hu := stageSet_lt_of_elem hX hS
  let F : Form := .ex (Form.rename (toFront a.length) (Form.defsF a.length ψ))
  have hv : ∀ y ∈ a ++ [M.stageSet u], X y := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact (ha y hy).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact hS
  have hren : ∀ z : S, M.stageLt δ z → (SatR (M.stageLt δ) M.mem Eq
      (Form.rename (toFront a.length) (Form.defsF a.length ψ)) (z :: (a ++ [M.stageSet u])) ↔
      ∀ t, M.mem t z ↔ M.stageLt u t ∧ M.Sat u ψ (t :: a)) :=
    fun z hz => (SatR_rename _ _ _ _ (getElem?_toFront a z _)).trans (M.sat_defsF hu ψ a z hz)
  have hxδ : M.stageLt δ x := stageLt_of_defines hd hu
  have hδ : SatR (M.stageLt δ) M.mem Eq F (a ++ [M.stageSet u]) := ret ⟨x, hxδ, (hren x hxδ).2 hd.2⟩
  have hXs : J _ := (hX.2 F _ hv).2 hδ
  jobtain ⟨x', hx', h'⟩ := hXs
  have hv' : ∀ y ∈ x' :: (a ++ [M.stageSet u]), X y := by
    intro y hy
    cases hy with
    | head => exact hx'
    | tail _ hy => exact hv y hy
  have h'' := (hren x' (hX.1 x' hx')).1 ((hX.2 _ _ hv').1 h')
  have e : x' = x := M.defines_unique ⟨hd.1, h''⟩ hd
  exact ret (e ▸ hx')

end Constructible.Univ

namespace Constructible.UnivC

open Hierarchy (Form)
open Truth Constructible.Rel Constructible.Univ

variable [Truth] {V S : Type u} {M : UnivC V S} {X : S → Prop}

/-! ## The induction over the stages -/

theorem Good.unique {w γ γ' : V} (hg : M.Good X w γ) (hg' : M.Good X w γ') : γ = γ' := by
  apply stage_eq_of_iff (M := M.toUniv)
  intro y
  constructor
  · intro hy
    jobtain ⟨x, hx, hxw, rfl⟩ := hg.onto y hy
    exact hg'.into x hx hxw
  · intro hy
    jobtain ⟨x, hx, hxw, rfl⟩ := hg'.onto y hy
    exact hg.into x hx hxw

/-- Lists of `L_γ` are collapses of lists of `X ∩ L_u`. -/
theorem Good.onto_list {u γ : V} (hg : M.Good X u γ) :
    ∀ b : List S, (∀ y ∈ b, M.stageLt γ y) →
      J (∃ a : List S, a.map (M.coll X) = b ∧ ∀ p ∈ a, X p ∧ M.stageLt u p) := by
  intro b
  induction b with
  | nil => exact fun _ => ret ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons y b ih =>
    intro hb
    jobtain ⟨a, ha, haX⟩ := ih (fun y' hy' => hb y' (List.mem_cons_of_mem _ hy'))
    jobtain ⟨x, hx, hxu, rfl⟩ := hg.onto y (hb y List.mem_cons_self)
    refine ret ⟨x :: a, by simp [ha], fun p hp => ?_⟩
    cases hp with
    | head => exact ⟨hx, hxu⟩
    | tail _ hp => exact haX p hp

/-- The induction step at `w` when `u` is the largest stage of `X` below `w`: the height is the successor of the
height at `u`. -/
theorem good_step {δ w u γu : V} (hX : M.Elem X δ) (hSu : X (M.stageSet u)) (huw : M.o.lt u w)
    (hγu : M.o.le γu u) (hg : M.Good X u γu)
    (K : ∀ x, X x → M.stageLt w x → J (∃ u', M.o.le u' u ∧ X (M.stageSet u') ∧ ∃ φ a, M.Defines u' φ a x)) :
    J (∃ γ, M.o.le γ w ∧ M.Good X w γ) := by
  have := M.eqS_closed
  jobtain ⟨s, hs, hsw⟩ := M.exists_isSucc (M.o.lt_of_le_of_lt hγu huw)
  -- the elements of `X ∩ L_w`: in `L_u`, or defined over `L_u` with parameters in `X`
  have F : ∀ x, X x → M.stageLt w x → J (M.stageLt u x ∨ ∃ φ a, (∀ p ∈ a, X p) ∧ M.Defines u φ a x) := by
    intro x hx hxw
    jobtain ⟨u', hu', hSu', φ, a, hd⟩ := K x hx hxw
    jcases hu' with h | rfl
    · exact ret (Or.inl (stageLt_of_defines hd h))
    · exact map (fun ⟨a', _, ha', hd'⟩ => Or.inr ⟨φ, a', ha', hd'⟩)
        (M.param_reflect hX (stageSet_lt_of_elem hX hSu') hSu' hx hd)
  have memb : ∀ x, X x → M.stageLt w x → ∀ z, M.mem z x → M.stageLt u z := by
    intro x hx hxw z hz
    jcases F x hx hxw with h | ⟨φ, a, _, hd⟩
    · exact M.trans_stage h hz
    · exact ((hd.2 z).1 hz).1
  have spec : ∀ x, X x → M.stageLt w x →
      ∀ t, M.mem t (M.coll X x) ↔ J (∃ z, X z ∧ M.mem z x ∧ t = M.coll X z) := by
    intro x hx hxw
    jcases F x hx hxw with h | ⟨φ, a, ha, hd⟩
    · exact hg.spec x hx h
    · exact (good_def hX hSu hg ha hd).1
  -- a member of `x` is one of `x'` when the collapses agree
  have sub : ∀ x x', X x → X x' → M.stageLt w x → M.stageLt w x' → M.coll X x = M.coll X x' →
      ∀ z, X z → M.mem z x → M.mem z x' := by
    intro x x' hx hx' hxw hx'w he z hz hzx
    jobtain ⟨z', hz', hz'x', hze⟩ := (spec x' hx' hx'w _).1 (he ▸ (spec x hx hxw _).2 (ret ⟨z, hz, hzx, rfl⟩))
    rw [hg.inj z z' hz hz' (memb x hx hxw z hzx) (memb x' hx' hx'w z' hz'x') hze]
    exact hz'x'
  refine ret ⟨s, hsw, ⟨?_, ?_, ?_, spec⟩⟩
  · -- into
    intro x hx hxw
    jcases F x hx hxw with h | ⟨φ, a, ha, hd⟩
    · exact M.stageLt_mono (M.o.le_of_lt hs.1) (hg.into x hx h)
    · exact stageLt_of_defines (good_def hX hSu hg ha hd).2 hs.1
  · -- onto
    intro y hy
    jobtain ⟨n, rfl, hn⟩ := hy
    jcases hs.2 _ hn with hlt | heq
    · exact map (fun ⟨x, hx, hxu, hcx⟩ => ⟨x, hx, M.stageLt_mono (M.o.le_of_lt huw) hxu, hcx⟩)
        (hg.onto _ (ret ⟨n, rfl, hlt⟩))
    · obtain ⟨ψ, qs, hnd⟩ := M.isNode_exists n
      have hdb := M.defines_denote hnd
      rw [heq] at hdb
      jobtain ⟨a, hab, ha⟩ := hg.onto_list _ hdb.1
      jobtain ⟨x', hdx', _⟩ := M.exists_defines u ψ a (fun p hp => (ha p hp).2)
      jobtain hx' := exists_in_elem hX hSu ha hdx'
      have hcx := (good_def hX hSu hg (fun p hp => (ha p hp).1) hdx').2
      rw [hab] at hcx
      exact ret ⟨x', hx', stageLt_of_defines hdx' huw, M.defines_unique hcx hdb⟩
  · -- inj
    intro x x' hx hx' hxw hx'w he
    exact elem_ext hX hx hx' fun z hz =>
      ⟨sub x x' hx hx' hxw hx'w he z hz, sub x' x hx' hx hx'w hxw he.symm z hz⟩

/-- The induction step at `w` when the stages of `X` below `w` have no largest element: the height is the least
bound of the heights below. -/
theorem good_limit {w : V} (ih : ∀ u, M.o.lt u w → J (∃ γ, M.o.le γ u ∧ M.Good X u γ))
    (cover : ∀ x, X x → M.stageLt w x → J (∃ u, (X (M.stageSet u) ∧ M.o.lt u w) ∧ M.stageLt u x)) :
    J (∃ γ, M.o.le γ w ∧ M.Good X w γ) := by
  have := M.eqS_closed
  -- the bound of the heights
  let B : V → Prop := fun v => ∀ u γ', X (M.stageSet u) ∧ M.o.lt u w → M.Good X u γ' → M.o.le γ' v
  have hBw : B w := by
    intro u γ' hu hg'
    jobtain ⟨γu, hγu, hgu⟩ := ih u hu.2
    rw [← hgu.unique hg']
    exact M.o.le_of_lt (M.o.lt_of_le_of_lt hγu hu.2)
  jobtain ⟨γ, hγ, hγmin⟩ := Modal.exists_min M.o.lt M.o.wf B (ret ⟨w, hBw⟩)
  have hγw : M.o.le γ w := le_of_not_lt fun h => hγmin w hBw h
  -- the induction hypothesis below `w`, with its height under `γ`
  have hih : ∀ u, X (M.stageSet u) ∧ M.o.lt u w → J (∃ γu, M.o.le γu γ ∧ M.Good X u γu) :=
    fun u hu => map (fun ⟨γu, _, hgu⟩ => ⟨γu, hγ u γu hu hgu, hgu⟩) (ih u hu.2)
  -- two elements lie in a common stage of `X`
  have common : ∀ x x', X x → X x' → M.stageLt w x → M.stageLt w x' →
      J (∃ u, (X (M.stageSet u) ∧ M.o.lt u w) ∧ M.stageLt u x ∧ M.stageLt u x') := by
    intro x x' hx hx' hxw hx'w
    jobtain ⟨u₁, hu₁, h₁⟩ := cover x hx hxw
    jobtain ⟨u₂, hu₂, h₂⟩ := cover x' hx' hx'w
    jcases M.o.tri u₁ u₂ with h | rfl | h
    · exact ret ⟨u₂, hu₂, M.stageLt_mono (M.o.le_of_lt h) h₁, h₂⟩
    · exact ret ⟨u₁, hu₁, h₁, h₂⟩
    · exact ret ⟨u₁, hu₁, h₁, M.stageLt_mono (M.o.le_of_lt h) h₂⟩
  refine ret ⟨γ, hγw, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx hxw
    jobtain ⟨u, hu, hxu⟩ := cover x hx hxw
    jobtain ⟨γu, hγu, hgu⟩ := hih u hu
    exact M.stageLt_mono hγu (hgu.into x hx hxu)
  · intro y hy
    jobtain ⟨n, rfl, hn⟩ := hy
    -- some height exceeds the stage of the name
    jcases Truth.em (∃ u γu, (X (M.stageSet u) ∧ M.o.lt u w) ∧ M.Good X u γu ∧ M.o.lt (M.stage n) γu)
      with ⟨u, γu, hu, hgu, hlt⟩ | h
    · exact map (fun ⟨x, hx, hxu, hcx⟩ => ⟨x, hx, M.stageLt_mono (M.o.le_of_lt hu.2) hxu, hcx⟩)
        (hgu.onto _ (ret ⟨n, rfl, hlt⟩))
    · exact absurd' (hγmin _ (fun u γ' hu hg' => le_of_not_lt fun h1 => h ⟨u, γ', hu, hg', h1⟩) hn)
  · intro x x' hx hx' hxw hx'w he
    jobtain ⟨u, hu, h₁, h₂⟩ := common x x' hx hx' hxw hx'w
    jobtain ⟨γu, _, hgu⟩ := hih u hu
    exact hgu.inj x x' hx hx' h₁ h₂ he
  · intro x hx hxw
    jobtain ⟨u, hu, hxu⟩ := cover x hx hxw
    jobtain ⟨γu, _, hgu⟩ := hih u hu
    exact hgu.spec x hx hxu

/-- **The induction over the stages**: every `X ∩ L_w` collapses onto some `L_γ`, `γ ≤ w`. -/
theorem good_all {δ : V} (hX : M.Elem X δ) (hSC : M.StageClosed X) (w : V) :
    J (∃ γ, M.o.le γ w ∧ M.Good X w γ) := by
  refine M.o.wf.induction (C := fun w => J (∃ γ, M.o.le γ w ∧ M.Good X w γ)) w fun w ih => ?_
  -- every element of `X ∩ L_w` is defined over a stage of `X` below `w`
  have K : ∀ x, X x → M.stageLt w x → J (∃ u, (X (M.stageSet u) ∧ M.o.lt u w) ∧
      ∃ φ a, M.Defines u φ a x) := by
    intro x hx hxw
    jobtain ⟨u, φ, a, hS, hd, hn⟩ := hSC x hx
    refine ret ⟨u, ⟨hS, ?_⟩, φ, a, hd⟩
    jcases M.o.tri u w with h | h | h
    · exact h
    · exact absurd' (hn (h ▸ hxw))
    · exact absurd' (hn (M.stageLt_mono (M.o.le_of_lt h) hxw))
  jcases Truth.em (∃ u, X (M.stageSet u) ∧ M.o.lt u w) with ⟨u₀, hu₀⟩ | hnone
  · jcases Truth.em (∃ u, (X (M.stageSet u) ∧ M.o.lt u w) ∧
        ∀ u', X (M.stageSet u') ∧ M.o.lt u' w → M.o.le u' u) with ⟨u, ⟨hSu, huw⟩, hmax⟩ | hnomax
    · -- a largest stage `u` of `X` below `w`
      jobtain ⟨γu, hγu, hg⟩ := ih u huw
      exact good_step hX hSu huw hγu hg fun x hx hxw =>
        map (fun ⟨u', hu', hd⟩ => ⟨u', hmax u' hu', hu'.1, hd⟩) (K x hx hxw)
    · -- the stages of `X` below `w` have no largest element
      refine good_limit ih fun x hx hxw => ?_
      jobtain ⟨u, hu, φ, a, hd⟩ := K x hx hxw
      jcases Truth.em (∃ u', (X (M.stageSet u') ∧ M.o.lt u' w) ∧ M.o.lt u u') with ⟨u', hu', huu'⟩ | h
      · exact ret ⟨u', hu', stageLt_of_defines hd huu'⟩
      · exact absurd' (hnomax ⟨u, hu, fun u' hu' => le_of_not_lt fun h1 => h ⟨u', hu', h1⟩⟩)
  · -- no stage of `X` below `w`: `X ∩ L_w` is empty
    have hempty : ∀ x, X x → M.stageLt w x → J False := by
      intro x hx hxw
      jobtain ⟨u, hu, _⟩ := K x hx hxw
      exact hnone ⟨u, hu⟩
    have := M.eqS_closed
    jobtain ⟨m, _, hmin⟩ := Modal.exists_min M.o.lt M.o.wf (fun _ => True) (ret ⟨w, trivial⟩)
    refine ret ⟨m, le_of_not_lt fun h => hmin w trivial h,
      ⟨fun x hx hxw => absurd' (hempty x hx hxw), fun y hy => ?_,
        fun x _ hx _ hxw => absurd' (hempty x hx hxw), fun x hx hxw => absurd' (hempty x hx hxw)⟩⟩
    jobtain ⟨n, _, hn⟩ := hy
    exact absurd' (hmin _ trivial hn)

/-- The collapse is an isomorphism onto the stage. -/
theorem Good.isoStage {δ γ : V} (hg : M.Good X δ γ) (hX : ∀ x, X x → M.stageLt δ x) : M.IsoStage X γ := by
  refine ⟨fun x y => X x ∧ y = M.coll X x, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => ret ⟨_, hg.into x hx (hX x hx), hx, rfl⟩
  · exact fun y hy => map (fun ⟨x, hx, _, e⟩ => ⟨x, hx, hx, e.symm⟩) (hg.onto y hy)
  · rintro x y y' ⟨_, rfl⟩ ⟨_, rfl⟩
    rfl
  · rintro x x' y ⟨hx, rfl⟩ ⟨hx', he⟩
    exact hg.inj x x' hx hx' (hX x hx) (hX x' hx') he
  · rintro x x' y y' hx hx' ⟨_, rfl⟩ ⟨_, rfl⟩
    exact hg.mem_iff hx hx' (hX x hx) (hX x' hx')

/-- **Condensation for stage-closed elementary substructures**: a stage-closed elementary
substructure of `L_δ` is isomorphic, by its collapse, to a stage `L_γ`, `γ ≤ δ`. -/
theorem condensation_iso_stageClosed {δ : V} (hX : M.Elem X δ) (hSC : M.StageClosed X) :
    J (∃ γ, M.o.le γ δ ∧ M.IsoStage X γ) :=
  map (fun ⟨γ, hγ, hg⟩ => ⟨γ, hγ, hg.isoStage hX.1⟩) (good_all hX hSC δ)

/-! ## Stage-closed Skolem hulls -/

variable (M)

/-- **The stage-closed Skolem hull** of `B ∩ L_δ` in `L_δ`: closed under the `lt`-least
witnesses and under `x ↦ L_u`, `u` the stage of the least name of `x`. A witness is taken as soon as one exists
under the modality. -/
inductive StageHull (δ : V) (B : S → Prop) : S → Prop
  | base {x : S} : B x → M.stageLt δ x → StageHull δ B x
  | wit (φ : Form) (v : List S) (hv : ∀ y ∈ v, StageHull δ B y) (h : J (∃ x, M.WitP δ φ v x)) :
      StageHull δ B (M.eps (M.WitP δ φ v) h)
  | stg {x : S} (hx : StageHull δ B x) (n : M.Name) (hn : M.IsLeastName x n) :
      StageHull δ B (M.stageSet (M.stage n))

theorem stageHull_stage {δ : V} {B : S → Prop} {x : S} (h : M.StageHull δ B x) : M.stageLt δ x := by
  induction h with
  | base _ hx => exact hx
  | wit φ v _ h _ => exact (M.eps_mem _ h).1
  | stg _ n hn ih =>
    jobtain ⟨m, hm, hmδ⟩ := ih
    exact M.stageSet_stage (M.o.lt_of_le_of_lt (M.stage_le_of_leastName hn hm) hmδ)

/-- The stage-closed hull is an elementary substructure of `L_δ` (Tarski–Vaught). -/
theorem stageHull_elem (δ : V) (B : S → Prop) : M.Elem (M.StageHull δ B) δ := by
  refine ⟨fun x h => M.stageHull_stage h, ?_⟩
  intro φ
  induction φ with
  | mem i j => exact fun v _ => Iff.rfl
  | eq i j => exact fun v _ => Iff.rfl
  | neg φ ih => exact fun v hv => imp_congr (ih v hv) Iff.rfl
  | and φ ψ ih₁ ih₂ => exact fun v hv => and_congr (ih₁ v hv) (ih₂ v hv)
  | ex φ ih =>
    intro v hv
    have hv' : ∀ x, M.StageHull δ B x → ∀ y ∈ x :: v, M.StageHull δ B y := by
      intro x hx y hy
      cases hy with
      | head => exact hx
      | tail _ hy => exact hv y hy
    constructor
    · exact map fun ⟨x, hx, h⟩ => ⟨x, M.stageHull_stage hx, (ih (x :: v) (hv' x hx)).1 h⟩
    · intro hex
      have hH : M.StageHull δ B (M.eps (M.WitP δ φ v) hex) := .wit φ v hv hex
      exact ret ⟨_, hH, (ih (_ :: v) (hv' _ hH)).2 (M.eps_mem (M.WitP δ φ v) hex).2⟩

/-- The stage-closed hull is stage-closed. -/
theorem stageHull_stageClosed (δ : V) (B : S → Prop) : M.StageClosed (M.StageHull δ B) := by
  intro x hx
  jobtain ⟨n, hn⟩ := M.exists_leastName x
  obtain ⟨φ, qs, hnd⟩ := M.isNode_exists n
  refine ret ⟨M.stage n, φ, qs.map M.denote, .stg hx n hn, hn.1 ▸ M.defines_denote hnd, fun h => ?_⟩
  jobtain ⟨m, hm, hmv⟩ := h
  exact M.o.irrefl _ (M.o.lt_of_le_of_lt (M.stage_le_of_leastName hn hm) hmv)

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- The set with name `n` is defined over the stage of `n` by some formula and parameters. -/
theorem name_defines (n : WName o) : ∃ ψ b, Defines o n.1.stage ψ b (mk o n) := by
  obtain ⟨⟨v, ψ, ps⟩, hwf⟩ := n
  obtain ⟨qs, _, h1, _, _⟩ : ∃ (qs : List (WName o)) (a : List (Stage o v)),
      qs.map Subtype.val = ps ∧ (∀ q ∈ qs, o.lt q.1.stage v) ∧ a.map Subtype.val = qs.map (mk o) :=
    lift_list o v ps (fun p hp => ⟨((Name.WF_node o).1 hwf p hp).2, ((Name.WF_node o).1 hwf p hp).1⟩)
  subst h1
  exact ⟨ψ, _, defines_mk o v ψ qs hwf⟩

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)

include em in
theorem stage_le_of_sub {γ γ' : W} (h : ∀ y, stageLt o γ y → stageLt o γ' y) : o.le γ γ' := by
  recover em => Univ.stage_le_of_sub (M := Univ.classic em o) (γ := γ) (γ' := γ') h

include em in
theorem stage_eq_of_iff {γ γ' : W} (h : ∀ y, stageLt o γ y ↔ stageLt o γ' y) : γ = γ' := by
  recover em => Univ.stage_eq_of_iff (M := Univ.classic em o) (γ := γ) (γ' := γ') h

variable {X : L o → Prop}

/-- **The induction over the stages**: every `X ∩ L_w` collapses onto some `L_γ`, `γ ≤ w`. -/
theorem good_all {δ : W} (hX : Elem o X δ) (hSC : StageClosed o X) (w : W) :
    ∃ γ, o.le γ w ∧ Good o em uc X w γ := by
  have h : ∃ γ, o.le γ w ∧ @UnivC.Good (Truth.classical em) W (L o) (UnivC.classic em uc o) X w γ := by
    recover em => UnivC.good_all (M := UnivC.classic em uc o) (X := X) (δ := δ) (by recover hX) (by recover hSC) w
  obtain ⟨γ, h1, h2⟩ := h
  exact ⟨γ, h1, (good_classic o em uc X w γ).1 h2⟩

include em uc in
/-- **Condensation for stage-closed elementary substructures**: a stage-closed elementary
substructure of `L_δ` is isomorphic, by its collapse, to a stage `L_γ`, `γ ≤ δ`. -/
theorem condensation_iso_stageClosed {δ : W} (hX : Elem o X δ) (hSC : StageClosed o X) :
    ∃ γ, o.le γ δ ∧ IsoStage o X γ := by
  recover em => UnivC.condensation_iso_stageClosed (M := UnivC.classic em uc o) (X := X) (δ := δ)
    (by recover hX) (by recover hSC)

/-! ### Stage-closed Skolem hulls -/

/-- **The stage-closed Skolem hull** of `B ∩ L_δ` in `L_δ`: closed under the `L.lt`-least
witnesses and under `x ↦ L_u`, `u` the stage of the least name of `x`. -/
inductive StageHull (δ : W) (B : L o → Prop) : L o → Prop
  | base {x : L o} : B x → stageLt o δ x → StageHull δ B x
  | wit (φ : Form) (v : List (L o)) (hv : ∀ y ∈ v, StageHull δ B y) (h : ∃ x, WitP o δ φ v x) :
      StageHull δ B (eps o em uc (WitP o δ φ v) h)
  | stg {x : L o} (hx : StageHull δ B x) (n : WName o) (hn : IsLeastName o x n) :
      StageHull δ B (stageSet o n.1.stage)

/-- The hull is the general one at the classical universe. -/
theorem stageHull_eq (δ : W) (B : L o → Prop) :
    StageHull o em uc δ B = @UnivC.StageHull (Truth.classical em) W (L o) (UnivC.classic em uc o) δ B := by
  funext x
  apply propext
  constructor
  · intro h
    induction h with
    | base hB hx => recover em => UnivC.StageHull.base (M := UnivC.classic em uc o) hB hx
    | wit φ v _ h ih => recover em => UnivC.StageHull.wit (M := UnivC.classic em uc o) (B := B) φ v ih (by recover h)
    | stg _ n hn ih => recover em => UnivC.StageHull.stg (M := UnivC.classic em uc o) ih n (by recover hn)
  · intro h
    letI := Truth.classical em
    induction h with
    | base hB hx => exact .base hB hx
    | wit φ v _ h ih => recover StageHull.wit (o := o) (em := em) (uc := uc) (B := B) φ v ih (by recover h)
    | stg _ n hn ih => recover StageHull.stg (o := o) (em := em) (uc := uc) ih n (by recover hn)

theorem stageHull_stage {δ : W} {B : L o → Prop} {x : L o} (h : StageHull o em uc δ B x) :
    stageLt o δ x := by
  rw [stageHull_eq] at h
  recover em => (UnivC.classic em uc o).stageHull_stage h

/-- The stage-closed hull is an elementary substructure of `L_δ` (Tarski–Vaught). -/
theorem stageHull_elem (δ : W) (B : L o → Prop) : Elem o (StageHull o em uc δ B) δ := by
  rw [stageHull_eq]
  recover em => (UnivC.classic em uc o).stageHull_elem δ B

/-- The stage-closed hull is stage-closed. -/
theorem stageHull_stageClosed (δ : W) (B : L o → Prop) : StageClosed o (StageHull o em uc δ B) := by
  rw [stageHull_eq]
  recover em => (UnivC.classic em uc o).stageHull_stageClosed δ B

end L

end Constructible.Hierarchy
