/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.Parameters

/-!
# The collapse of a stage-closed elementary substructure

The statements are relative to `[Truth]` and over a universe `M : UnivC V S`; the classical ones are
recovered at `UnivC.classic em uc o`. The classical collapse `L.coll` is the general one at this universe.

`X` is an elementary substructure of `L_δ` (`Elem`), `δ` a limit, and `X` is *stage-closed*
(`StageClosed`): every `x ∈ X` is defined over some `L_u` with `L_u ∈ X` and `x ∉ L_u` (the stage
of the least name of `x`). The collapse `coll`, `coll x = {coll z | z ∈ X ∩ x}`, is defined by
`∈`-recursion with unique choice (the set with given members is unique by extensionality); the recursion is
`Truth.fixD`, into the complete type of the sets.

* `Good w γ`: the collapse maps `X ∩ L_w` onto `L_γ`, injectively, with `coll x` the set of the
  collapses of the members of `x` in `X`;
* `elem_stage_transfer`: in `X`, satisfaction relativized to `L_u ∈ X` is satisfaction in `L_u`
  (elementarity for the relativized formula);
* `good_def`: if `Good u γ`, `L_u ∈ X` and `x' ∈ X` is defined over `L_u` by `ψ` with parameters
  `a` in `X`, then `coll x'` is defined over `L_γ` by `ψ` with the parameters `coll a`.

The induction over the stages (`Constructible.Condensation.StageClosed`) gives `condensation_iso_stageClosed`: a
stage-closed elementary substructure of a limit stage is isomorphic to a stage. Stage-closure
replaces the absoluteness of `β ↦ L_β` in the proof of condensation: the stages that the
collapse needs are elements of `X` by hypothesis, not found by a formula defining `L_β` from `β`.

Counterpart: Devlin, *Constructibility*, II.5, Lemma 5.2 (condensation), whose proof uses the
`Σ₁`-definability of `β ↦ L_β`; Mostowski's collapse; Osius and Shulman for the collapse of a
well-founded extensional relation.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy.L

/-- Insert one variable at position `k` (the variables from `k` on move up by one). -/
def insAt (k j : Nat) : Nat := if j < k then j else j + 1

theorem getElem?_insAt {α : Type u} (v : List α) (S : α) :
    ∀ j, (v ++ [S])[insAt v.length j]? = v[j]? := by
  intro j
  unfold insAt
  rcases Nat.lt_or_ge j v.length with hlt | hge
  · rw [ite_eq_left hlt, List.getElem?_append_left hlt]
  · rw [ite_eq_right (Nat.not_lt.2 hge), List.getElem?_eq_none_iff.2, List.getElem?_eq_none_iff.2 hge]
    rw [List.length_append, List.length_cons, List.length_nil]
    omega

end Constructible.Hierarchy.L

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (insAt getElem?_insAt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- `X` is stage-closed: every element is defined over a stage in `X`, and not in that stage. -/
def StageClosed (X : S → Prop) : Prop :=
  ∀ x, X x → J (∃ u φ a, X (M.stageSet u) ∧ M.Defines u φ a x ∧ (M.stageLt u x → J False))

variable {M}

/-! ## The stages of an elementary substructure -/

theorem stageSet_lt_of_elem {X : S → Prop} {δ u : V} (hX : M.Elem X δ) (hS : X (M.stageSet u)) :
    M.o.lt u δ := by
  have h := hX.1 _ hS
  jcases M.o.tri u δ with h1 | rfl | h1
  · exact h1
  · exact absurd' (M.mem_irrefl _ ((M.mem_stageSet u _).2 h))
  · exact absurd' (M.mem_irrefl _ ((M.mem_stageSet u _).2 (M.stageLt_mono (M.o.le_of_lt h1) h)))

/-- **Satisfaction in `X ∩ L_u` is satisfaction in `L_u`**, for `L_u ∈ X`, at valuations in
`X ∩ L_u`. -/
theorem elem_stage_transfer {X : S → Prop} {δ u : V} (hX : M.Elem X δ) (hS : X (M.stageSet u)) (φ : Form)
    (v : List S) (hv : ∀ y ∈ v, X y ∧ M.stageLt u y) :
    SatR (fun y => X y ∧ M.stageLt u y) M.mem Eq φ v ↔ SatR (M.stageLt u) M.mem Eq φ v := by
  have hu := stageSet_lt_of_elem hX hS
  have hlast : (v ++ [M.stageSet u])[v.length]? = some (M.stageSet u) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hvX : ∀ y ∈ v ++ [M.stageSet u], X y := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact (hv y hy).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact hS
  have e : SatR X M.mem Eq _ _ ↔ SatR (M.stageLt δ) M.mem Eq _ _ :=
    hX.2 (Form.relativize v.length (Form.rename (insAt v.length) φ)) (v ++ [M.stageSet u]) hvX
  rw [SatR_relativize _ _ _ _ _ _ hlast, SatR_relativize _ _ _ _ _ _ hlast,
    SatR_rename φ _ v _ (getElem?_insAt v _), SatR_rename φ _ v _ (getElem?_insAt v _),
    M.dom_stageSet hu] at e
  have hdom : (fun y => X y ∧ M.mem y (M.stageSet u)) = (fun y => X y ∧ M.stageLt u y) := by
    funext y
    rw [M.mem_stageSet]
  rw [hdom] at e
  exact e

/-- A set defined over a stage lies in every later stage. -/
theorem stageLt_of_defines {u w : V} {φ : Form} {a : List S} {x : S}
    (hd : M.Defines u φ a x) (h : M.o.lt u w) : M.stageLt w x := by
  jobtain ⟨y, hy, hyw⟩ := M.exists_defines u φ a hd.1
  rw [M.defines_unique hd hy]
  exact hyw w h

end Constructible.Univ

namespace Constructible.UnivC

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : UnivC V S) (X : S → Prop)

/-! ## The collapse -/

/-- The members of the collapse of `x`, given the collapses of its members. -/
def CollM (x : S) (rec : ∀ z, M.mem z x → S) (t : S) : Prop :=
  J (∃ z, ∃ hz : M.mem z x, X z ∧ t = rec z hz)

/-- The candidates for the collapse of `x`, given the collapses of its members. -/
def CollC (x : S) (rec : ∀ z, M.mem z x → S) (y : S) : Prop :=
  J ((∀ t, M.mem t y ↔ M.CollM X x rec t) ∨
    (((∃ y', ∀ t, M.mem t y' ↔ M.CollM X x rec t) → J False) ∧ y = x))

instance (x : S) (rec : ∀ z, M.mem z x → S) (y : S) : Closed (M.CollC X x rec y) :=
  inferInstanceAs (Closed (J _))

theorem collC_unique (x : S) (rec : ∀ z, M.mem z x → S) (y y' : S) (hy : M.CollC X x rec y)
    (hy' : M.CollC X x rec y') : y = y' := by
  have := M.eqS_closed
  jcases hy with h | ⟨hn, e⟩
  · jcases hy' with h' | ⟨hn', e'⟩
    · exact M.ext _ _ fun t => (h t).trans (h' t).symm
    · exact absurd' (hn' ⟨y, h⟩)
  · jcases hy' with h' | ⟨hn', e'⟩
    · exact absurd' (hn ⟨y', h'⟩)
    · rw [e, e']

theorem collC_exists (x : S) (rec : ∀ z, M.mem z x → S) : J (∃ y, M.CollC X x rec y) := by
  jcases Truth.em (∃ y', ∀ t, M.mem t y' ↔ M.CollM X x rec t) with ⟨y, hy⟩ | hn
  · exact ret ⟨y, ret (Or.inl hy)⟩
  · exact ret ⟨x, ret (Or.inr ⟨hn, rfl⟩)⟩

/-- One step of the collapse. -/
def collF (x : S) (rec : ∀ z, M.mem z x → S) : S :=
  letI := M.completeS
  Complete.the (M.CollC X x rec) (fun _ => inferInstance) (M.collC_exists X x rec) (M.collC_unique X x rec)

/-- **The collapse** of `X`: `coll x = {coll z | z ∈ X ∩ x}` when that set exists. -/
def coll : S → S :=
  letI := M.completeS
  Truth.fixD (F := fun _ => S) (M.collF X) M.mem_wf

theorem coll_eq (x : S) : M.coll X x = M.collF X x (fun z _ => M.coll X z) :=
  letI := M.completeS
  Truth.fixD_eq (F := fun _ => S) (M.collF X) M.mem_wf x

/-- **The collapse of `x`** is the set of the collapses of the members of `x` in `X`, when such a
set exists. -/
theorem coll_spec (x : S) (h : J (∃ y, ∀ t, M.mem t y ↔ J (∃ z, X z ∧ M.mem z x ∧ t = M.coll X z))) :
    ∀ t, M.mem t (M.coll X x) ↔ J (∃ z, X z ∧ M.mem z x ∧ t = M.coll X z) := by
  letI := M.completeS
  have sw : ∀ t, M.CollM X x (fun z _ => M.coll X z) t ↔ J (∃ z, X z ∧ M.mem z x ∧ t = M.coll X z) :=
    fun t => J_congr ⟨fun ⟨z, hz, hX, ht⟩ => ⟨z, hX, hz, ht⟩, fun ⟨z, hX, hz, ht⟩ => ⟨z, hz, hX, ht⟩⟩
  have hc : M.CollC X x (fun z _ => M.coll X z) (M.collF X x fun z _ => M.coll X z) :=
    Complete.the_spec (M.CollC X x fun z _ => M.coll X z) _ _ _
  rw [M.coll_eq]
  jcases hc with hc | ⟨hn, _⟩
  · exact fun t => (hc t).trans (sw t)
  · jobtain ⟨y, hy⟩ := h
    exact absurd' (hn ⟨y, fun t => (hy t).trans (sw t).symm⟩)

/-! ## The induction statement -/

/-- `X ∩ L_w` collapses onto `L_γ`. -/
structure Good (w γ : V) : Prop where
  into : ∀ x, X x → M.stageLt w x → M.stageLt γ (M.coll X x)
  onto : ∀ y, M.stageLt γ y → J (∃ x, X x ∧ M.stageLt w x ∧ M.coll X x = y)
  inj : ∀ x x', X x → X x' → M.stageLt w x → M.stageLt w x' → M.coll X x = M.coll X x' → x = x'
  spec : ∀ x, X x → M.stageLt w x →
    ∀ t, M.mem t (M.coll X x) ↔ J (∃ z, X z ∧ M.mem z x ∧ t = M.coll X z)

variable {M X}

/-- The collapse preserves membership on `X ∩ L_w`. -/
theorem Good.mem_iff {w γ : V} (hg : M.Good X w γ) {z x : S} (hz : X z) (hx : X x)
    (hzw : M.stageLt w z) (hxw : M.stageLt w x) : M.mem z x ↔ M.mem (M.coll X z) (M.coll X x) := by
  constructor
  · intro h
    exact (hg.spec x hx hxw _).2 (ret ⟨z, hz, h, rfl⟩)
  · intro h
    jobtain ⟨z', hz', hz'x, he⟩ := (hg.spec x hx hxw _).1 h
    rw [hg.inj z z' hz hz' hzw (M.trans_stage hxw hz'x) he]
    exact hz'x

/-- **Transfer along the collapse**: satisfaction in `X ∩ L_w` is satisfaction in `L_γ` at the
collapsed valuation. -/
theorem Good.sat_iff {w γ : V} (hg : M.Good X w γ) (φ : Form) (v : List S)
    (hv : ∀ y ∈ v, X y ∧ M.stageLt w y) :
    SatR (fun y => X y ∧ M.stageLt w y) M.mem Eq φ v ↔
      SatR (M.stageLt γ) M.mem Eq φ (v.map (M.coll X)) :=
  SatR_map (M.coll X) (fun _ h => h)
    (fun x hx => hg.into x hx.1 hx.2)
    (fun y hy => map (fun ⟨x, hx, hxw, e⟩ => ⟨x, ⟨hx, hxw⟩, e⟩) (hg.onto y hy))
    (fun _ _ hx hy => hg.mem_iff hx.1 hy.1 hx.2 hy.2)
    (fun x y hx hy => ⟨fun h => h ▸ rfl, fun h => hg.inj x y hx.1 hy.1 hx.2 hy.2 h⟩) φ v hv

/-- **The collapse of a set defined over a stage of `X`.** -/
theorem good_def {δ u γ : V} (hX : M.Elem X δ) (hS : X (M.stageSet u)) (hg : M.Good X u γ) {ψ : Form}
    {a : List S} {x' : S} (ha : ∀ p ∈ a, X p) (hd : M.Defines u ψ a x') :
    (∀ t, M.mem t (M.coll X x') ↔ J (∃ z, X z ∧ M.mem z x' ∧ t = M.coll X z)) ∧
      M.Defines γ ψ (a.map (M.coll X)) (M.coll X x') := by
  have haL : ∀ p ∈ a, X p ∧ M.stageLt u p := fun p hp => ⟨ha p hp, hd.1 p hp⟩
  have hca : ∀ p ∈ a.map (M.coll X), M.stageLt γ p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hg.into q (ha q hq) (hd.1 q hq)
  -- the chain: `L_γ ⊨ ψ[coll z, coll a] ↔ X ∩ L_u ⊨ ψ[z, a] ↔ L_u ⊨ ψ[z, a] ↔ z ∈ x'`
  have chain : ∀ z, X z → M.stageLt u z →
      (SatR (M.stageLt γ) M.mem Eq ψ (M.coll X z :: a.map (M.coll X)) ↔ M.mem z x') := by
    intro z hz hzu
    have hv : ∀ q ∈ z :: a, X q ∧ M.stageLt u q := by
      intro q hq
      cases hq with
      | head => exact ⟨hz, hzu⟩
      | tail _ hq => exact haL q hq
    refine (hg.sat_iff ψ (z :: a) hv).symm.trans ((Univ.elem_stage_transfer hX hS ψ (z :: a) hv).trans ?_)
    exact ⟨fun h => (hd.2 z).2 ⟨hzu, h⟩, fun h => ((hd.2 z).1 h).2⟩
  have hmem : ∀ y, M.Defines γ ψ (a.map (M.coll X)) y →
      ∀ t, M.mem t y ↔ J (∃ z, X z ∧ M.mem z x' ∧ t = M.coll X z) := by
    intro y hy t
    rw [hy.2 t]
    constructor
    · rintro ⟨ht, hs⟩
      jobtain ⟨z, hz, hzu, rfl⟩ := hg.onto t ht
      exact ret ⟨z, hz, (chain z hz hzu).1 hs, rfl⟩
    · intro h
      jobtain ⟨z, hz, hzx, rfl⟩ := h
      have hzu : M.stageLt u z := ((hd.2 z).1 hzx).1
      exact ⟨hg.into z hz hzu, (chain z hz hzu).2 hzx⟩
  have hspec := M.coll_spec X x'
    (map (fun ⟨y, hy, _⟩ => ⟨y, hmem y hy⟩) (M.exists_defines γ ψ (a.map (M.coll X)) hca))
  refine ⟨hspec, hca, fun t => ?_⟩
  jobtain ⟨y, hy, _⟩ := M.exists_defines γ ψ (a.map (M.coll X)) hca
  exact (hspec t).trans ((hmem y hy t).symm.trans (hy.2 t))

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- A set defined over a stage lies in every later stage. -/
theorem stageLt_of_defines {u w : W} {φ : Form} {a : List (L o)} {x : L o}
    (hd : Defines o u φ a x) (h : o.lt u w) : stageLt o w x := by
  obtain ⟨y, hy, hyw⟩ := exists_defines o u φ a hd.1
  rw [defines_unique o hd hy]
  exact hyw w h

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)
  (X : L o → Prop)

/-- `X` is stage-closed: every element is defined over a stage in `X`, and not in that stage. -/
def StageClosed : Prop :=
  ∀ x, X x → ∃ u φ a, X (stageSet o u) ∧ Defines o u φ a x ∧ ¬ stageLt o u x

/-- **The collapse** of `X`: `coll x = {coll z | z ∈ X ∩ x}` when that set exists. -/
def coll : L o → L o :=
  letI := Truth.classical em
  (UnivC.classic em uc o).coll X

/-- **The collapse of `x`** is the set of the collapses of the members of `x` in `X`, when such a
set exists. -/
theorem coll_spec (x : L o)
    (h : ∃ y, ∀ t, mem o t y ↔ ∃ z, X z ∧ mem o z x ∧ t = coll o em uc X z) :
    ∀ t, mem o t (coll o em uc X x) ↔ ∃ z, X z ∧ mem o z x ∧ t = coll o em uc X z := by
  recover em => (UnivC.classic em uc o).coll_spec X x h

/-- `X ∩ L_w` collapses onto `L_γ`. -/
structure Good (w γ : W) : Prop where
  into : ∀ x, X x → stageLt o w x → stageLt o γ (coll o em uc X x)
  onto : ∀ y, stageLt o γ y → ∃ x, X x ∧ stageLt o w x ∧ coll o em uc X x = y
  inj : ∀ x x', X x → X x' → stageLt o w x → stageLt o w x' →
    coll o em uc X x = coll o em uc X x' → x = x'
  spec : ∀ x, X x → stageLt o w x →
    ∀ t, mem o t (coll o em uc X x) ↔ ∃ z, X z ∧ mem o z x ∧ t = coll o em uc X z

/-- The general notion at the classical universe is the classical one. -/
theorem good_classic (w γ : W) :
    @UnivC.Good (Truth.classical em) W (L o) (UnivC.classic em uc o) X w γ ↔ Good o em uc X w γ :=
  letI := Truth.classical em
  ⟨fun h => ⟨h.into, h.onto, h.inj, h.spec⟩, fun h => ⟨h.into, h.onto, h.inj, h.spec⟩⟩

variable {X}

/-- The collapse preserves membership on `X ∩ L_w`. -/
theorem Good.mem_iff {w γ : W} (hg : Good o em uc X w γ) {z x : L o} (hz : X z) (hx : X x)
    (hzw : stageLt o w z) (hxw : stageLt o w x) :
    mem o z x ↔ mem o (coll o em uc X z) (coll o em uc X x) := by
  recover em => ((good_classic o em uc X w γ).2 hg).mem_iff hz hx hzw hxw

/-- **Transfer along the collapse**: satisfaction in `X ∩ L_w` is satisfaction in `L_γ` at the
collapsed valuation. -/
theorem Good.sat_iff {w γ : W} (hg : Good o em uc X w γ) (φ : Form) (v : List (L o))
    (hv : ∀ y ∈ v, X y ∧ stageLt o w y) :
    SatR (fun y => X y ∧ stageLt o w y) (mem o) Eq φ v ↔
      SatR (stageLt o γ) (mem o) Eq φ (v.map (coll o em uc X)) := by
  recover em => ((good_classic o em uc X w γ).2 hg).sat_iff φ v hv

end L

end Constructible.Hierarchy
