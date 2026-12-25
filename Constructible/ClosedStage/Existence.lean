/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.ClosedStage.Basic
import Constructible.ClosedStage.Recursion
import Constructible.Condensation.SkolemTerm
import Constructible.NameMap

/-!
# Closed stages exist

`OmegaIn o` embeds `Ω_i` as the initial segment of `Θ` below `t`. The recursion of
`Constructible.ClosedStage.Recursion` is run with four codes of partial maps (`Omega.Code`):

* `L.repCode`: for `f : L Θ`, the map from `L_α` that sends `a` to the least stage of some `y` with
  `(a, y) ∈ f`;
* `L.stCode`: the least stage of a constructible subset of `L_α`;
* `L.skCode`: the collapses of the values of the Skolem terms over `L_α ∪ {s}`; by condensation this
  bounds the stage of a subset `s` of `L_α`;
* `L.limCode`: the sequence `α + n`, so that the recursion stops only at limits of limits.

Main result:

* `L.exists_closedAt`: **above each ordinal of `Ω_i` there is `r ≤ Ω_i` with `L.ClosedAt o r`**, from
  excluded middle and unique choice at the levels `i`, `i + 1` and that of `Θ`.

The proof has two cases. If the recursion stops at `ρ < Ω_i`, no coded map is cofinal in `ρ`, and
`ρ` is closed. If it does not stop, every ordinal of `Ω_i` has a chosen well-order, so `Ω_i` is
regular, and `Ω_i` itself is closed.

Counterpart: Kunen, *Set Theory*, I.13 (inaccessible cardinals); Carneiro, *CIC + EM ⊢ Con(ZF)*.
-/

namespace Constructible.Hierarchy

universe i v w

/-- The lexicographic product of two well-orders. -/
def WO.prod {α : Type v} {β : Type w} (a : WO α) (b : WO β) : WO (α × β) where
  lt x y := a.lt x.1 y.1 ∨ (x.1 = y.1 ∧ b.lt x.2 y.2)
  wf := by
    constructor
    rintro ⟨x, y⟩
    induction x using wfInduction a.wf generalizing y with
    | _ x ihx =>
      induction y using wfInduction b.wf with
      | _ y ihy =>
        constructor
        rintro ⟨x', y'⟩ (h | ⟨h, h'⟩)
        · exact ihx x' h y'
        · cases h
          exact ihy y' h'
  trans := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨x'', y''⟩ (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact Or.inl (a.trans h k)
    · cases k
      exact Or.inl h
    · cases h
      exact Or.inl k
    · cases h
      cases k
      exact Or.inr ⟨rfl, b.trans h' k'⟩
  tri := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    rcases a.tri x x' with h | h | h
    · exact Or.inl (Or.inl h)
    · cases h
      rcases b.tri y y' with h | h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inl h))

namespace L

open Omega (Regular Code)

variable {Θ : Type v} {o : WO Θ} (E : OmegaIn.{i} o)
  (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type i, Subsingleton α → Nonempty α → α)
  (uc' : ∀ α : Type (i + 1), Subsingleton α → Nonempty α → α)
  (ucv : ∀ α : Type v, Subsingleton α → Nonempty α → α)

/-! ## Boundedness of codes below `r` -/

/-- The values below `r` of each coded map on each `x` below `r` are bounded below `r`. -/
def BddAt {K : Type w} (Q : Code.{i} K) (r : Θ) : Prop :=
  ∀ k x, o.lt (E.e x) r → ∃ A, Omega.mk A = x ∧ ∃ z, o.lt (E.e z) r ∧
    ∀ a γ, Q.q k A a γ → o.lt (E.e γ) r → Omega.lt γ z

include em uc in
/-- Where the recursion stops, the coded maps are bounded. -/
theorem bdd_of_not_reach {K : Type w} {Q : Code.{i} K} {ρ : Omega.{i}} (h : ¬ Q.Reach ρ) :
    BddAt E Q (E.e ρ) := by
  intro k x hx
  rcases em (∃ A, Omega.mk A = x ∧ ¬ Q.Unb k A ρ) with ⟨A, hA, hn⟩ | hno
  · refine ⟨A, hA, ?_⟩
    rcases em (∃ z, Omega.lt z ρ ∧ ¬ ∃ a γ, Q.q k A a γ ∧ Omega.lt γ ρ ∧ Omega.le z γ) with
      ⟨z, hz, hz'⟩ | hz
    · refine ⟨z, (E.lt_iff _ _).2 hz, fun a γ hq hγ => ?_⟩
      rcases em (Omega.lt γ z) with h1 | h1
      · exact h1
      · exact absurd ⟨a, γ, hq, (E.lt_iff _ _).1 hγ, Omega.le_of_not_lt em uc h1⟩ hz'
    · refine absurd (fun z hz1 => ?_) hn
      rcases em (∃ a γ, Q.q k A a γ ∧ Omega.lt γ ρ ∧ Omega.le z γ) with h1 | h1
      · exact h1
      · exact absurd ⟨z, hz1, h1⟩ hz
  · refine absurd ⟨x, (E.lt_iff _ _).1 hx, k, fun A hA => ?_⟩ h
    rcases em (Q.Unb k A ρ) with h1 | h1
    · exact h1
    · exact absurd ⟨A, hA, h1⟩ hno

include uc' in
/-- If `Ω_i` is regular, the coded maps are bounded in `Ω_i`. -/
theorem bdd_top {K : Type w} (Q : Code.{i} K) (hR : Regular.{i}) : BddAt E Q E.t := by
  intro k x _
  obtain ⟨A, hA⟩ := Omega.mk_surj x
  let val : ∀ a : {a : Q.I k A // ∃ γ, Q.q k A a γ}, {γ // Q.q k A a.1 γ} := fun a =>
    uc' _ ⟨fun γ γ' => Subtype.ext (Q.func _ _ _ _ _ γ.2 γ'.2)⟩
      (let ⟨γ, hγ⟩ := a.2; ⟨⟨γ, hγ⟩⟩)
  obtain ⟨β, hβ⟩ := hR _ fun a => (val a).1
  refine ⟨A, hA, β, (E.range _).2 ⟨β, rfl⟩, fun a γ hq _ => ?_⟩
  have h1 : Omega.lt (val ⟨a, γ, hq⟩).1 β := hβ ⟨a, γ, hq⟩
  rwa [Q.func _ _ _ _ _ (val ⟨a, γ, hq⟩).2 hq] at h1

/-! ## The names over a carrier -/

/-- The set named by a name over the carrier of `A`. -/
def NVal (A : WellOrderType.{i}) (n : Name A.carrier) (x : L o) : Prop :=
  ∃ h : Name.WF o (Name.map (fun a => E.e (Omega.mk (A.seg a))) n), mk o ⟨_, h⟩ = x

theorem nval_func {A : WellOrderType.{i}} {n : Name A.carrier} {x x' : L o} (h : NVal E A n x)
    (h' : NVal E A n x') : x = x' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

/-- **Locality**: the names over the carrier of `A` cover the stage `L_[A]`. -/
theorem exists_nval {A : WellOrderType.{i}} {x : L o} (h : stageLt o (E.e (Omega.mk A)) x) :
    ∃ n, NVal E A n x := by
  obtain ⟨⟨n, hn⟩, rfl, hlt⟩ := h
  obtain ⟨m, rfl⟩ := Name.exists_map (fun a => E.e (Omega.mk (A.seg a))) o (E.e (Omega.mk A))
    (fun θ hθ => by
      obtain ⟨y, rfl⟩ := (E.range θ).1 (o.trans hθ ((E.range _).2 ⟨_, rfl⟩))
      obtain ⟨a, rfl⟩ := (Omega.lt_mk_iff _ _).1 ((E.lt_iff _ _).1 hθ)
      exact ⟨a, rfl⟩) n hn hlt
  exact ⟨m, hn, rfl⟩

/-- `γ` is the least stage with the property `P`. -/
def LeastSt (P : Omega.{i} → Prop) (γ : Omega.{i}) : Prop := P γ ∧ ∀ γ', P γ' → ¬ Omega.lt γ' γ

include em uc in
theorem leastSt_unique {P : Omega.{i} → Prop} {γ γ' : Omega.{i}} (h : LeastSt P γ)
    (h' : LeastSt P γ') : γ = γ' := by
  rcases Omega.lt_tri em uc γ γ' with h1 | h1 | h1
  · exact absurd h1 (h'.2 _ h.1)
  · exact h1
  · exact absurd h1 (h.2 _ h'.1)

/-! ## The four codes -/

/-- Some `y ∈ L_γ` has `(a, y) ∈ f`. -/
def HasAt (f a : L o) (γ : Omega.{i}) : Prop := ∃ y, stageLt o (E.e γ) y ∧ Rel o f a y

/-- The least stages of the values of the relations in `L Θ` on a stage. -/
def repCode : Code.{i} (L o) where
  I _ A := Name A.carrier
  q f A n γ := ∃ a, NVal E A n a ∧ LeastSt (HasAt E f a) γ
  func _ _ _ _ _ := by
    rintro ⟨a, ha, h⟩ ⟨a', ha', h'⟩
    cases nval_func E ha ha'
    exact leastSt_unique em uc h h'

/-- `s` is the set of the sets named by the names with `P`. -/
def IsImgN (s : L o) (A : WellOrderType.{i}) (P : Name A.carrier → Prop) : Prop :=
  ∀ x, mem o x s ↔ ∃ n, P n ∧ NVal E A n x

/-- The least stages of the constructible subsets of a stage. -/
def stCode : Code.{i} PUnit.{v + 1} where
  I _ A := Name A.carrier → Prop
  q _ A P γ := ∃ s, IsImgN E s A P ∧ LeastSt (fun γ => stageLt o (E.e γ) s) γ
  func _ _ _ _ _ := by
    rintro ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    cases ext o s s' fun x => (hs x).trans (hs' x).symm
    exact leastSt_unique em uc h h'

include em uc in
theorem e_injective {x y : Omega.{i}} (h : E.e x = E.e y) : x = y := by
  rcases Omega.lt_tri em uc x y with h1 | h1 | h1
  · have h2 := (E.lt_iff _ _).2 h1
    rw [h] at h2
    exact absurd h2 (o.irrefl _)
  · exact h1
  · have h2 := (E.lt_iff _ _).2 h1
    rw [h] at h2
    exact absurd h2 (o.irrefl _)

/-- The collapses of the values of the Skolem terms over `L_α ∪ {s}` in `L_δ`; the code is the pair
`(s, δ)`. -/
def skCode : Code.{i} (L o × Θ) where
  I _ A := SkolemTerm (Name A.carrier)
  q k A t γ := ∃ y, Val o em ucv k.2 (NVal E A) k.1 t [y] ∧
    coll o em ucv (StageHull o em ucv k.2 (hullBase o (E.e (Omega.mk A)) k.1)) y = ordL o (E.e γ)
  func _ _ t _ _ := by
    rintro ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    cases val_func (c := NVal E _) (fun _ _ _ => nval_func E) t _ _ hy hy'
    exact e_injective E em uc (ordL_injective o em (h.symm.trans h'))

/-- `γ = x + n`. -/
def AddN (x : Omega.{i}) : Nat → Omega.{i} → Prop
  | 0, γ => γ = x
  | n + 1, γ => ∃ γ', AddN x n γ' ∧ Omega.lt γ' γ ∧ ∀ z, Omega.lt z γ → Omega.le z γ'

include em uc in
theorem addN_func {x : Omega.{i}} (n : Nat) : ∀ γ γ', AddN x n γ → AddN x n γ' → γ = γ' := by
  induction n with
  | zero =>
    intro γ γ' h h'
    exact Eq.trans h (Eq.symm h')
  | succ n ih =>
    rintro γ γ' ⟨δ, hδ, h1, h2⟩ ⟨δ', hδ', h1', h2'⟩
    cases ih δ δ' hδ hδ'
    rcases Omega.lt_tri em uc γ γ' with h | h | h
    · exact absurd (Omega.lt_of_le_of_lt (h2' _ h) h1) (Omega.irrefl _)
    · exact h
    · exact absurd (Omega.lt_of_le_of_lt (h2 _ h) h1') (Omega.irrefl _)

/-- The maps `n ↦ x + n`: with this code, the recursion stops only at limits of limits. -/
def limCode : Code.{i} PUnit.{v + 1} where
  I _ _ := ULift.{i} Nat
  q _ A n γ := AddN (Omega.mk A) n.down γ
  func _ _ n _ _ := addN_func em uc n.down _ _

/-! ## The closure properties where the recursion stops -/

variable (noLast : ∀ v : Θ, ∃ w, o.lt v w)

include em uc noLast in
/-- Where `L.skCode` is bounded, every constructible subset of a stage below the limit `r` lies in
`L_r`. -/
theorem sub_stage_of_bdd {r : Θ} (hr : o.le r E.t) (hlim : o.IsLimit r)
    (hB : BddAt E (skCode E em uc ucv) r) {α : Θ} (hα : o.lt α r) {s : L o}
    (hs : ∀ z, mem o z s → stageLt o α z) : stageLt o r s := by
  rcases em (stageLt o r s) with h | hsr
  · exact h
  exfalso
  obtain ⟨α', hαα', hα'⟩ := hlim α hα
  obtain ⟨x, rfl⟩ := (E.range α').1 (o.lt_of_lt_of_le hα' hr)
  obtain ⟨d, hd⟩ := exists_stage o noLast s
  obtain ⟨δ, h1, h2, _⟩ := o.exists_max (E.e x) d
  obtain ⟨A, rfl, z, hz, hb⟩ := hB (s, δ) x hα'
  obtain ⟨t, y, ht, hy⟩ := exists_term_of_lt o em ucv h1 (x := stageSet o α)
    ⟨⟨_, stageN_wf o α⟩, rfl, hαα'⟩
    (fun u hu => (mem_stageSet o α u).2 (hs u hu)) (stageLt_mono o h2 hd) hsr
    (c := NVal E A) (fun _ hx => exists_nval E hx) hz
  exact Omega.irrefl z (hb t z ⟨y, ht, hy⟩ hz)

include em uc in
/-- Where `L.limCode` is bounded, `r` is a limit of limits. -/
theorem lims_of_bdd {r : Θ} (hr : o.le r E.t) (hlim : o.IsLimit r)
    (hB : BddAt E (limCode.{i, v} em uc) r) {α : Θ} (hα : o.lt α r) :
    ∃ l, o.lt α l ∧ o.lt l r ∧ o.IsLimit l := by
  obtain ⟨x, rfl⟩ := (E.range α).1 (o.lt_of_lt_of_le hα hr)
  obtain ⟨A, rfl, z, hz, hb⟩ := hB ⟨⟩ x hα
  have ex : ∀ n, ∃ γ, AddN (Omega.mk A) n γ ∧ o.lt (E.e γ) r := by
    intro n
    induction n with
    | zero => exact ⟨_, rfl, hα⟩
    | succ n ih =>
      obtain ⟨γ, hγ, hγr⟩ := ih
      obtain ⟨v, hv, hvr⟩ := hlim _ hγr
      obtain ⟨y, rfl⟩ := (E.range v).1 (o.lt_of_lt_of_le hvr hr)
      obtain ⟨m, hm, hmin⟩ := exists_min em Omega.lt Omega.lt_wf (Omega.lt γ)
        ⟨y, (E.lt_iff _ _).1 hv⟩
      refine ⟨m, ⟨γ, hγ, hm, fun w hw => Omega.le_of_not_lt em uc fun h => hmin w h hw⟩, ?_⟩
      rcases Omega.le_of_not_lt em uc (hmin y ((E.lt_iff _ _).1 hv)) with h | h
      · exact o.trans ((E.lt_iff _ _).2 h) hvr
      · rwa [h]
  have hzP : ∀ n γ, AddN (Omega.mk A) n γ → Omega.lt γ z := by
    intro n γ hγ
    obtain ⟨γ', h', hr'⟩ := ex n
    rw [addN_func em uc n γ γ' hγ h']
    exact hb ⟨n⟩ γ' h' hr'
  obtain ⟨l, hl, hmin⟩ := exists_min em Omega.lt Omega.lt_wf
    (fun l => ∀ n γ, AddN (Omega.mk A) n γ → Omega.lt γ l) ⟨z, hzP⟩
  have hlr : o.lt (E.e l) r := by
    rcases Omega.le_of_not_lt em uc (hmin z hzP) with h | h
    · exact o.trans ((E.lt_iff _ _).2 h) hz
    · rwa [h]
  refine ⟨E.e l, (E.lt_iff _ _).2 (hl 0 _ rfl), hlr, fun v hv => ?_⟩
  obtain ⟨y, rfl⟩ := (E.range v).1 (o.trans hv (o.lt_of_lt_of_le hlr hr))
  have hy : ∃ n γ, AddN (Omega.mk A) n γ ∧ ¬ Omega.lt γ y := by
    rcases em (∃ n γ, AddN (Omega.mk A) n γ ∧ ¬ Omega.lt γ y) with h | h
    · exact h
    · refine absurd ((E.lt_iff _ _).1 hv) (hmin y fun n γ hγ => ?_)
      rcases em (Omega.lt γ y) with h1 | h1
      · exact h1
      · exact absurd ⟨n, γ, hγ, h1⟩ h
  obtain ⟨n, γ, hγ, hn⟩ := hy
  obtain ⟨γ₁, h₁, _⟩ := ex (n + 1)
  have h₁' := h₁
  obtain ⟨γ', hγ', hlt, _⟩ := h₁'
  have hyγ₁ : Omega.lt y γ₁ := by
    rw [addN_func em uc n γ γ' hγ hγ'] at hn
    exact Omega.lt_of_le_of_lt (Omega.le_of_not_lt em uc hn) hlt
  exact ⟨E.e γ₁, (E.lt_iff _ _).2 hyγ₁, (E.lt_iff _ _).2 (hl (n + 1) γ₁ h₁)⟩

include em uc noLast in
/-- Where the four codes are bounded, `L_r` is closed. -/
theorem closedAt_of_bdd {r : Θ} (hr : o.le r E.t) (hpos : ∃ v, o.lt v r) (hlim : o.IsLimit r)
    (h0 : BddAt E (limCode.{i, v} em uc) r)
    (h1 : BddAt E (repCode E em uc) r) (h2 : BddAt E (stCode E em uc) r)
    (h3 : BddAt E (skCode E em uc ucv) r) : ClosedAt o r := by
  -- a set in `L_r` has a least stage in `Ω_i`, below `r`
  have least : ∀ P : Omega.{i} → Prop, (∃ γ, o.lt (E.e γ) r ∧ P γ) →
      ∃ γ, o.lt (E.e γ) r ∧ LeastSt P γ := by
    rintro P ⟨γ, hγ, hP⟩
    obtain ⟨m, hm, hmin⟩ := exists_min em Omega.lt Omega.lt_wf P ⟨γ, hP⟩
    refine ⟨m, ?_, hm, hmin⟩
    rcases Omega.le_of_not_lt em uc (hmin γ hP) with h | h
    · exact o.trans ((E.lt_iff _ _).2 h) hγ
    · rwa [h]
  have inO : ∀ y, stageLt o r y → ∃ γ, o.lt (E.e γ) r ∧ stageLt o (E.e γ) y := by
    intro y hy
    obtain ⟨v, hv, hyv⟩ := (limit_eq_union o hlim y).1 hy
    obtain ⟨γ, rfl⟩ := (E.range v).1 (o.lt_of_lt_of_le hv hr)
    exact ⟨γ, hv, hyv⟩
  refine ⟨hpos, hlim, fun α hα => lims_of_bdd E em uc hr hlim h0 hα, ?_, ?_⟩
  · intro α hα f
    obtain ⟨x, rfl⟩ := (E.range α).1 (o.lt_of_lt_of_le hα hr)
    obtain ⟨A, rfl, z, hz, hb⟩ := h1 f x hα
    refine ⟨E.e z, hz, ?_⟩
    rintro a ha ⟨y, hy, hay⟩
    obtain ⟨γ₀, hγ₀, hyγ₀⟩ := inO y hy
    obtain ⟨γ, hγ, hl⟩ := least (HasAt E f a) ⟨γ₀, hγ₀, y, hyγ₀, hay⟩
    obtain ⟨n, hn⟩ := exists_nval E ha
    obtain ⟨y', hy', hay'⟩ := hl.1
    exact ⟨y', stageLt_mono o (o.le_of_lt ((E.lt_iff _ _).2 (hb n γ ⟨a, hn, hl⟩ hγ))) hy', hay'⟩
  · intro α hα
    obtain ⟨x, rfl⟩ := (E.range α).1 (o.lt_of_lt_of_le hα hr)
    obtain ⟨A, rfl, z, hz, hb⟩ := h2 ⟨⟩ x hα
    refine ⟨E.e z, hz, fun s hs => ?_⟩
    obtain ⟨γ₀, hγ₀, hsγ₀⟩ := inO s (sub_stage_of_bdd E em uc ucv noLast hr hlim h3 hα hs)
    obtain ⟨γ, hγ, hl⟩ := least (fun γ => stageLt o (E.e γ) s) ⟨γ₀, hγ₀, hsγ₀⟩
    refine stageLt_mono o (o.le_of_lt ((E.lt_iff _ _).2 (hb (fun n => ∃ x, NVal E A n x ∧
      mem o x s) γ ⟨s, fun x => ⟨fun hx => ?_, ?_⟩, hl⟩ hγ))) hl.1
    · obtain ⟨n, hn⟩ := exists_nval E (hs x hx)
      exact ⟨n, ⟨x, hn, hx⟩, hn⟩
    · rintro ⟨n, ⟨x', hn', hx'⟩, hn⟩
      rwa [nval_func E hn hn']

include em uc uc' ucv noLast in
/-- **Closed stages exist**: above every ordinal of `Ω_i` there is `r ≤ Ω_i` such that `L_r` is
closed in `L Θ`. No collection is assumed. -/
theorem exists_closedAt (β : Omega.{i}) :
    ∃ r, o.lt (E.e β) r ∧ o.le r E.t ∧ ClosedAt o r := by
  obtain ⟨B, rfl⟩ := Omega.mk_surj β
  let punit : WO PUnit.{v + 1} := ⟨fun _ _ => False, ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩,
    fun h _ => h, fun _ _ => Or.inr (Or.inl rfl)⟩
  let S := Omega.stepOr em uc (Omega.stepOr em uc (Omega.stepBase em uc B)
      (Omega.stepOr em uc (Omega.stepSucc em uc uc')
        ((limCode.{i, v} em uc).step em uc uc' ucv punit)))
    (Omega.stepOr em uc ((repCode E em uc).step em uc uc' ucv (ltWO o em))
      (Omega.stepOr em uc ((stCode E em uc).step em uc uc' ucv punit)
        ((skCode E em uc ucv).step em uc uc' ucv ((ltWO o em).prod o))))
  rcases Omega.stops_or_section em S with ⟨ρ, hρ, _, _⟩ | ⟨_, ⟨sec⟩⟩
  · have hB : Omega.lt (Omega.mk B) ρ := by
      rcases Omega.lt_tri em uc (Omega.mk B) ρ with h | h | h
      · exact h
      · exact absurd (Or.inl (Or.inl (Or.inr h.symm))) hρ
      · exact absurd (Or.inl (Or.inl (Or.inl h))) hρ
    have hlt : o.lt (E.e ρ) E.t := (E.range _).2 ⟨ρ, rfl⟩
    refine ⟨E.e ρ, (E.lt_iff _ _).2 hB, o.le_of_lt hlt,
      closedAt_of_bdd E em uc ucv noLast (o.le_of_lt hlt) ⟨_, (E.lt_iff _ _).2 hB⟩ ?_
        (bdd_of_not_reach E em uc fun h => hρ (Or.inl (Or.inr (Or.inr h))))
        (bdd_of_not_reach E em uc fun h => hρ (Or.inr (Or.inl h)))
        (bdd_of_not_reach E em uc fun h => hρ (Or.inr (Or.inr (Or.inl h))))
        (bdd_of_not_reach E em uc fun h => hρ (Or.inr (Or.inr (Or.inr h))))⟩
    intro v hv
    obtain ⟨y, rfl⟩ := (E.range v).1 (o.trans hv hlt)
    rcases em (∃ z, Omega.lt y z ∧ Omega.lt z ρ) with ⟨z, h1, h2⟩ | h
    · exact ⟨E.e z, (E.lt_iff _ _).2 h1, (E.lt_iff _ _).2 h2⟩
    · refine absurd (Or.inl (Or.inr (Or.inl ⟨y, (E.lt_iff _ _).1 hv, fun z hz => ?_⟩))) hρ
      exact Omega.le_of_not_lt em uc fun h' => h ⟨z, h', hz⟩
  · have hR : Regular.{i} := Omega.regular_of_section em uc sec
    have hB : o.lt (E.e (Omega.mk B)) E.t := (E.range _).2 ⟨_, rfl⟩
    refine ⟨E.t, hB, o.le_refl _, closedAt_of_bdd E em uc ucv noLast (o.le_refl _) ⟨_, hB⟩ ?_
      (bdd_top E uc' _ hR) (bdd_top E uc' _ hR) (bdd_top E uc' _ hR) (bdd_top E uc' _ hR)⟩
    intro v hv
    obtain ⟨y, rfl⟩ := (E.range v).1 hv
    obtain ⟨z, hz⟩ := Omega.exists_gt em uc y
    exact ⟨E.e z, (E.lt_iff _ _).2 hz, (E.range _).2 ⟨z, rfl⟩⟩

end L

end Constructible.Hierarchy
