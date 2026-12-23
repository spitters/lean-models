/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Condensation.Counterexample

/-!
# Finite sequences as elements of `L W`

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`. The lemmas `satJ_*` compute the meaning
of a formula with one `J` in front of the classical text.

A valuation is coded by a function from a numeral `n = {0, …, n - 1}` to `A` (a set of Kuratowski pairs), so that "`s` is
a function from `n` to `A`" is a `Δ₀` formula (`Form.fFun`, `sat_fFun`, with `IsFun` of
`Constructible.Function`).

* Limit stages are closed under pairs and under `s ∪ {p}` (`lim_pair`, `lim_insert`).
* `exists_valCode`: every list `v` over `A` has a code `s`, a function from the numeral
  `|v|` to `A` with `s(i) = v[i]`, in every limit stage containing `ω` and `A`.
* `exists_valSet`: for `w` a limit stage containing `ω` and `A`, the functions from numerals to `A`
  form a set `A^{<ω}`, in every stage above `w`; its members are exactly the codes of lists over `A`.

Counterpart: Devlin, *Constructibility*, I.9 (`A^{<ω}` and its absoluteness); Paulson,
Isabelle/ZF `L_axioms.thy` and `Rec_Separation.thy` (the lists of `L` and `nth`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Hierarchy

/-! ## The formula of functions -/

namespace Form

/-- Over `s, n, A`: every member of `s` is a pair `(i, a)` with `i ∈ n`, `a ∈ A`. -/
def fFun1 : Form := ball 0 (bex 2 (bex 4 (fPair 2 1 0)))

/-- Over `s, n, A`: every `i ∈ n` has a pair `(i, a) ∈ s` with `a ∈ A`. -/
def fFun2 : Form := ball 1 (bex 1 (bex 4 (fPair 1 2 0)))

/-- Over `s, n, A`: `(i, a), (i, a') ∈ s` with `i ∈ n`, `a, a' ∈ A` implies `a = a'`. -/
def fFun3 : Form :=
  ball 0 (ball 1 (ball 3 (ball 5 (ball 6 (.imp (.and (fPair 4 2 1) (fPair 3 2 0)) (.eq 1 0))))))

/-- Over `s, n, A` (variables `0, 1, 2`): `s` is a function from `n` to `A`. -/
def fFun : Form := .and fFun1 (.and fFun2 fFun3)

theorem delta0_imp {φ ψ : Form} (h : Delta0 φ) (h' : Delta0 ψ) : Delta0 (.imp φ ψ) :=
  .neg (.and h (.neg h'))

theorem delta0_fFun : Delta0 fFun :=
  .and (delta0_ball (delta0_bex (delta0_bex (delta0_fPair _ _ _))))
    (.and (delta0_ball (delta0_bex (delta0_bex (delta0_fPair _ _ _))))
      (delta0_ball (delta0_ball (delta0_ball (delta0_ball (delta0_ball
        (delta0_imp (.and (delta0_fPair _ _ _) (delta0_fPair _ _ _)) (.eq _ _))))))))

end Form

namespace L

/-- `0 ↦ 1`, `1 ↦ 0`, `2 ↦ 3`, `j + 3 ↦ j + 4`: `fFun` over `[s, n, A]` read in `n :: [s, ω, A]`. -/
def valRen : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | j + 3 => j + 4

/-- Over `s, ω, A`: `s` is a function from some `n ∈ ω` to `A`. -/
def valF : Form := Form.bex 1 (Form.rename valRen Form.fFun)

theorem delta0_valF : Form.Delta0 valF :=
  Form.delta0_bex (Form.delta0_rename Form.delta0_fFun _)

end L

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (valRen valF delta0_valF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-! ## The meaning of a formula, with one `J` in front -/

section Meaning

variable {M} {φ ψ : Form} {v : List S} {P Q : Prop}

theorem satJ_of (h : M.SatU φ v ↔ P) : M.SatU φ v ↔ J P := ⟨fun k => ret (h.1 k), fun k => elim k h.2⟩

theorem satJ_and (h₁ : M.SatU φ v ↔ J P) (h₂ : M.SatU ψ v ↔ J Q) : M.SatU (.and φ ψ) v ↔ J (P ∧ Q) :=
  ⟨fun ⟨a, b⟩ => bind (h₁.1 a) fun p => map (fun q => ⟨p, q⟩) (h₂.1 b),
    fun k => ⟨h₁.2 (map And.left k), h₂.2 (map And.right k)⟩⟩

theorem satJ_or (h₁ : M.SatU φ v ↔ J P) (h₂ : M.SatU ψ v ↔ J Q) : M.SatU (.or φ ψ) v ↔ J (P ∨ Q) :=
  (SatR_or φ ψ v).trans ⟨fun k => bind k fun k => k.elim (fun a => map Or.inl (h₁.1 a)) fun b => map Or.inr (h₂.1 b),
    map (Or.imp (fun p => h₁.2 (ret p)) fun q => h₂.2 (ret q))⟩

theorem satJ_neg (h : M.SatU φ v ↔ J P) : M.SatU (.neg φ) v ↔ J (P → J False) :=
  ⟨fun k => ret fun p => k (h.2 (ret p)), fun k s => bind k fun f => bind (h.1 s) f⟩

theorem satJ_bex {j : Nat} {y : S} {P : S → Prop} (hj : v[j]? = some y)
    (h : ∀ x, M.SatU φ (x :: v) ↔ J (P x)) : M.SatU (Form.bex j φ) v ↔ J (∃ x, M.mem x y ∧ P x) :=
  (SatR_bex hj).trans ⟨fun k => bind k fun ⟨x, _, hx, hs⟩ => map (fun p => ⟨x, hx, p⟩) ((h x).1 hs),
    map fun ⟨x, hx, p⟩ => ⟨x, trivial, hx, (h x).2 (ret p)⟩⟩

theorem satU_ball {j : Nat} {y : S} {P : S → Prop} (hj : v[j]? = some y)
    (h : ∀ x, M.SatU φ (x :: v) ↔ P x) : M.SatU (Form.ball j φ) v ↔ ∀ x, M.mem x y → P x :=
  (SatR_ball hj).trans (forall_congr' fun x =>
    ⟨fun k hx => (h x).1 (k trivial hx), fun k _ hx => (h x).2 (k hx)⟩)

theorem satU_imp (h₁ : M.SatU φ v ↔ P) (h₂ : M.SatU ψ v ↔ Q) : M.SatU (.imp φ ψ) v ↔ (P → Q) :=
  (SatR_imp φ ψ v).trans (imp_congr h₁ h₂)

theorem satU_iff (h₁ : M.SatU φ v ↔ P) (h₂ : M.SatU ψ v ↔ Q) : M.SatU (.iff φ ψ) v ↔ (P ↔ Q) :=
  (SatR_iff φ ψ v).trans (iff_congr h₁ h₂)

theorem satU_mem {i j : Nat} {a b : S} (h₁ : v[i]? = some a) (h₂ : v[j]? = some b) :
    M.SatU (.mem i j) v ↔ M.mem a b := SatR_mem_at h₁ h₂

theorem satU_eq {i j : Nat} {a b : S} (h₁ : v[i]? = some a) (h₂ : v[j]? = some b) :
    M.SatU (.eq i j) v ↔ a = b :=
  have := M.eqS_closed
  SatR_eq_at h₁ h₂

theorem satU_rename {f : Nat → Nat} (v : List S) {v' : List S} (hf : ∀ i, v'[f i]? = v[i]?)
    (h : M.SatU φ v ↔ P) : M.SatU (Form.rename f φ) v' ↔ P := (SatR_rename φ f v v' hf).trans h

end Meaning

section

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

theorem sat_fFun1 (s n A : S) :
    M.SatU Form.fFun1 [s, n, A] ↔
      ∀ p, M.mem p s → J (∃ i, M.mem i n ∧ ∃ a, M.mem a A ∧ M.IsPair p i a) :=
  satU_ball rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_of (M.sat_fPair noLast rfl rfl rfl)

theorem sat_fFun2 (s n A : S) :
    M.SatU Form.fFun2 [s, n, A] ↔
      ∀ i, M.mem i n → J (∃ p, M.mem p s ∧ ∃ a, M.mem a A ∧ M.IsPair p i a) :=
  satU_ball rfl fun _ => satJ_bex rfl fun _ => satJ_bex rfl fun _ => satJ_of (M.sat_fPair noLast rfl rfl rfl)

theorem sat_fFun3 (s n A : S) :
    M.SatU Form.fFun3 [s, n, A] ↔
      ∀ p, M.mem p s → ∀ p', M.mem p' s → ∀ i, M.mem i n → ∀ a, M.mem a A → ∀ a', M.mem a' A →
        M.IsPair p i a ∧ M.IsPair p' i a' → a = a' :=
  satU_ball rfl fun _ => satU_ball rfl fun _ => satU_ball rfl fun _ => satU_ball rfl fun _ => satU_ball rfl fun _ =>
    satU_imp (and_congr (M.sat_fPair noLast rfl rfl rfl) (M.sat_fPair noLast rfl rfl rfl)) (satU_eq rfl rfl)

/-- **The formula of functions**: `fFun` holds at `[s, n, A]` iff `s` is a function from
`n` to `A`. -/
theorem sat_fFun (s n A : S) : M.SatU Form.fFun [s, n, A] ↔ M.IsFun s n A := by
  have := M.eqS_closed
  refine (and_congr (M.sat_fFun1 noLast s n A)
    (and_congr (M.sat_fFun2 noLast s n A) (M.sat_fFun3 noLast s n A))).trans ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    -- the second component of a pair in `s` is in `A`, and its first in `n`
    have comp : ∀ p i b, M.mem p s → M.IsPair p i b → M.mem i n ∧ M.mem b A := by
      intro p i b hp hpib
      jobtain ⟨i', hi', a', ha', hp'⟩ := h1 p hp
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hp' hpib
      exact ⟨hi', ha'⟩
    refine ⟨fun p hp => ?_, fun i hi => ?_, fun i b b' hb hb' => ?_⟩
    · exact map (fun ⟨i', hi', a', ha', hp'⟩ => ⟨i', a', hp', hi', ha'⟩) (h1 p hp)
    · exact map (fun ⟨p, hp, a, _, hpa⟩ => ⟨a, ret ⟨p, hp, hpa⟩⟩) (h2 i hi)
    · jobtain ⟨p, hp, hpb⟩ := hb
      jobtain ⟨p', hp', hpb'⟩ := hb'
      obtain ⟨hi, hbA⟩ := comp p i b hp hpb
      obtain ⟨_, hb'A⟩ := comp p' i b' hp' hpb'
      exact h3 p hp p' hp' i hi b hbA b' hb'A ⟨hpb, hpb'⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp => ?_, fun i hi => ?_, ?_⟩
    · exact map (fun ⟨i', a', hp', hi', ha'⟩ => ⟨i', hi', a', ha', hp'⟩) (h1 p hp)
    · jobtain ⟨b, hb⟩ := h2 i hi
      jobtain ⟨p, hp, hpb⟩ := hb
      jobtain ⟨i', a', hp', _, ha'⟩ := h1 p hp
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hp' hpb
      exact ret ⟨p, hp, a', ha', hpb⟩
    · rintro p hp p' hp' i _ a _ a' _ ⟨hpa, hpa'⟩
      exact h3 i a a' (ret ⟨p, hp, hpa⟩) (ret ⟨p', hp', hpa'⟩)

end

/-! ## Limit stages -/

/-- Two sets of a limit stage lie in a common earlier stage. -/
theorem lim_stage2 {w : V} (hw : M.o.IsLimit w) {x y : S} (hx : M.stageLt w x)
    (hy : M.stageLt w y) : J (∃ v, M.o.lt v w ∧ M.stageLt v x ∧ M.stageLt v y) := by
  jobtain ⟨n, hn, hnw⟩ := hx
  jobtain ⟨m, hm, hmw⟩ := hy
  jobtain ⟨c, hc, hnc, hmc⟩ := M.o.exists_max_lt hnw hmw
  exact map (fun ⟨v, hcv, hvw⟩ =>
    ⟨v, hvw, ret ⟨n, hn, M.o.lt_of_le_of_lt hnc hcv⟩, ret ⟨m, hm, M.o.lt_of_le_of_lt hmc hcv⟩⟩) (hw c hc)

/-- **Limit stages are closed under `s ∪ {p}`.** -/
theorem lim_insert {w : V} (hw : M.o.IsLimit w) {s p : S} (hs : M.stageLt w s) (hp : M.stageLt w p) :
    J (∃ s', (∀ z, M.mem z s' ↔ J (M.mem z s ∨ z = p)) ∧ M.stageLt w s') := by
  have := M.eqS_closed
  jobtain ⟨v, hvw, hsv, hpv⟩ := M.lim_stage2 hw hs hp
  jobtain ⟨s', hd, hs'⟩ := M.exists_defines v (.or (.mem 0 1) (.eq 0 2)) [s, p] (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hsv
    · exact hpv)
  refine ret ⟨s', fun z => ?_, hs' w hvw⟩
  rw [hd.2 z, Sat, SatR_or, SatR_mem01, SatR_eq_at (b := p) rfl rfl]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jcases h with h | rfl
  · exact M.trans_stage hsv h
  · exact hpv

/-- **Limit stages are closed under pairs.** -/
theorem lim_pair {w : V} (hw : M.o.IsLimit w) {x y : S} (hx : M.stageLt w x) (hy : M.stageLt w y) :
    J (∃ p, M.IsPair p x y ∧ M.stageLt w p) := by
  jobtain ⟨v, hvw, hxv, hyv⟩ := M.lim_stage2 hw hx hy
  jobtain ⟨v₁, hvv₁, hv₁w⟩ := hw v hvw
  exact map (fun ⟨p, hp, hpw⟩ => ⟨p, hp, hpw w hv₁w⟩) (M.exists_pair_at hvv₁ hxv hyv)

/-! ## Codes of lists -/

namespace NatStages

variable {M} (N : M.NatStages)

/-- `ω` lies in every stage above `om`. -/
theorem omega_stage {w : V} (hom : M.o.lt N.om w) : M.stageLt w N.omega := M.defineAt_stage hom _

/-- The numerals lie in every stage above `om`. -/
theorem numeral_stage_om {w : V} (hom : M.o.lt N.om w) (k : Nat) : M.stageLt w (N.numeral k) :=
  N.numeral_stage k (M.o.trans (N.lt_om k) hom)

/-- `s` codes the list `v`: `s = {(i, v[i]) | i < |v|}`. -/
def IsValCode (s : S) (v : List S) : Prop :=
  ∀ p, M.mem p s ↔ J (∃ i x, v[i]? = some x ∧ M.IsPair p (N.numeral i) x)

instance (s : S) (v : List S) : Closed (N.IsValCode s v) := inferInstanceAs (Closed (∀ p, M.mem p s ↔ J _))

/-- **Every list in a limit stage above `ω` has a code in that stage.** -/
theorem exists_valCode {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) :
    ∀ v : List S, (∀ x ∈ v, M.stageLt w x) → J (∃ s, N.IsValCode s v ∧ M.stageLt w s) := by
  suffices key : ∀ l : List S, (∀ x ∈ l.reverse, M.stageLt w x) →
      J (∃ s, N.IsValCode s l.reverse ∧ M.stageLt w s) by
    intro v hv
    have := key v.reverse (by rw [List.reverse_reverse]; exact hv)
    rwa [List.reverse_reverse] at this
  intro l
  induction l with
  | nil =>
    intro _
    refine ret ⟨N.numeral 0, fun p => ⟨fun h => absurd' (N.numeral_zero p h), fun h => ?_⟩, N.numeral_stage_om hom 0⟩
    jobtain ⟨i, x, hx, _⟩ := h
    exact absurd hx (by simp)
  | cons x l ih =>
    rw [List.reverse_cons]
    generalize l.reverse = v at ih ⊢
    intro hv
    jobtain ⟨s, hs, hsw⟩ := ih (fun y hy => hv y (List.mem_append_left _ hy))
    have hxw : M.stageLt w x := hv x (List.mem_append_right _ List.mem_cons_self)
    jobtain ⟨p, hp, hpw⟩ := M.lim_pair hw (N.numeral_stage_om hom v.length) hxw
    jobtain ⟨s', hs', hs'w⟩ := M.lim_insert hw hsw hpw
    refine ret ⟨s', fun q => ?_, hs'w⟩
    rw [hs' q, hs q]
    constructor
    · intro h
      jcases h with h | rfl
      · refine map (fun ⟨i, y, hy, hq⟩ => ⟨i, y, ?_, hq⟩) h
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]
        exact hy
      · refine ret ⟨v.length, x, ?_, hp⟩
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
    · intro h
      jobtain ⟨i, y, hy, hq⟩ := h
      rcases Nat.lt_or_ge i v.length with hi | hi
      · rw [List.getElem?_append_left hi] at hy
        exact ret (Or.inl (ret ⟨i, y, hy, hq⟩))
      · rw [List.getElem?_append_right hi] at hy
        rcases Nat.lt_or_ge (i - v.length) 1 with h1 | h1
        · have hi' : i = v.length := by omega
          subst hi'
          rw [Nat.sub_self] at hy
          cases hy
          exact ret (Or.inr (M.pair_unique hq hp))
        · rw [List.getElem?_eq_none_iff.2 (by
            rw [List.length_cons, List.length_nil]; exact h1)] at hy
          cases hy

theorem valCode_unique {s s' : S} {v : List S} (h : N.IsValCode s v) (h' : N.IsValCode s' v) : s = s' :=
  M.ext _ _ fun p => (h p).trans (h' p).symm

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- The values of a code. -/
theorem rel_valCode {s : S} {v : List S} (h : N.IsValCode s v) (k : Nat) (a : S) :
    M.Rel s (N.numeral k) a ↔ J (v[k]? = some a) := by
  constructor
  · intro hr
    jobtain ⟨p, hp, hpka⟩ := hr
    jobtain ⟨i, y, hy, hpy⟩ := (h p).1 hp
    obtain ⟨hki, rfl⟩ := M.pair_inj noLast hpka hpy
    jobtain rfl := N.numeral_injective hki
    exact ret hy
  · intro hk
    jobtain hk := hk
    exact map (fun ⟨p, hp⟩ => ⟨p, (h p).2 (ret ⟨k, a, hk, hp⟩), hp⟩) (M.exists_pair noLast (N.numeral k) a)

/-- The code of a list over `A` is a function from the numeral of its length to `A`. -/
theorem valCode_isFun {s A : S} {v : List S} (h : N.IsValCode s v) (hA : ∀ x ∈ v, M.mem x A) :
    M.IsFun s (N.numeral v.length) A := by
  have := M.eqS_closed
  refine ⟨fun p hp => ?_, fun a ha => ?_, fun a b b' hb hb' => ?_⟩
  · refine map (fun ⟨i, x, hx, hpx⟩ => ⟨N.numeral i, x, hpx, (N.mem_numeral _ _).2 (ret ⟨i, ?_, rfl⟩), ?_⟩)
      ((h p).1 hp)
    · exact (List.getElem?_eq_some_iff.1 hx).1
    · exact hA x (List.mem_of_getElem? hx)
  · jobtain ⟨i, hi, rfl⟩ := (N.mem_numeral _ _).1 ha
    exact ret ⟨v[i]'hi, (N.rel_valCode noLast h i _).2 (ret (List.getElem?_eq_getElem hi))⟩
  · have ha : J (∃ i, a = N.numeral i) := by
      jobtain ⟨p, hp, hpab⟩ := hb
      jobtain ⟨i, x, _, hpx⟩ := (h p).1 hp
      exact ret ⟨i, (M.pair_inj noLast hpab hpx).1⟩
    jobtain ⟨i, rfl⟩ := ha
    jobtain h1 := (N.rel_valCode noLast h i b).1 hb
    jobtain h2 := (N.rel_valCode noLast h i b').1 hb'
    exact Option.some.inj (h1.symm.trans h2)

/-- A function from a numeral `k` to `A` codes a list of length `k` over `A`. -/
theorem isFun_valCode {s A : S} {k : Nat} (h : M.IsFun s (N.numeral k) A) :
    J (∃ v : List S, v.length = k ∧ (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v) := by
  -- the value at a numeral is in `A`
  have hval : ∀ a b, M.Rel s a b → M.mem b A := by
    intro a b hr
    jobtain ⟨p, hp, hpab⟩ := hr
    jobtain ⟨a', b', hp', _, hb'⟩ := h.1 p hp
    obtain ⟨_, rfl⟩ := M.pair_inj noLast hp' hpab
    exact hb'
  have build : ∀ j, j ≤ k → J (∃ v : List S, v.length = j ∧
      ∀ i (hi : i < v.length), M.Rel s (N.numeral i) (v[i]'hi)) := by
    intro j
    induction j with
    | zero => exact fun _ => ret ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      jobtain ⟨v, hv, hrel⟩ := ih (Nat.le_of_succ_le hj)
      jobtain ⟨b, hb⟩ := h.2.1 (N.numeral j) ((N.mem_numeral k _).2 (ret ⟨j, hj, rfl⟩))
      refine ret ⟨v ++ [b], by simp [hv], fun i hi => ?_⟩
      rw [List.length_append, List.length_cons, List.length_nil] at hi
      rcases Nat.lt_or_ge i v.length with h1 | h1
      · rw [List.getElem_append_left h1]
        exact hrel i h1
      · have hi' : i = v.length := by omega
        subst hi'
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [← hv] at hb
        exact hb
  jobtain ⟨v, hv, hrel⟩ := build k (Nat.le_refl k)
  refine ret ⟨v, hv, fun x hx => ?_, fun p => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    exact hval _ _ (hrel i hi)
  · constructor
    · intro hp
      jobtain ⟨a, b, hpab, ha, _⟩ := h.1 p hp
      jobtain ⟨i, hi, rfl⟩ := (N.mem_numeral k a).1 ha
      have hi' : i < v.length := hv ▸ hi
      have hb : b = v[i]'hi' := h.2.2 _ _ _ (ret ⟨p, hp, hpab⟩) (hrel i hi')
      exact ret ⟨i, b, by rw [hb]; exact List.getElem?_eq_getElem hi', hpab⟩
    · intro hx
      jobtain ⟨i, x, hx, hpx⟩ := hx
      have hi := (List.getElem?_eq_some_iff.1 hx).1
      jobtain ⟨p', hp', hp'x⟩ := hrel i hi
      have hxv : x = v[i]'hi := ((List.getElem?_eq_some_iff.1 hx).2).symm
      rw [← hxv] at hp'x
      rw [M.pair_unique hpx hp'x]
      exact hp'

/-! ## The set `A^{<ω}` -/

/-- The meaning of `valF`. -/
theorem sat_valF (s A : S) : M.SatU valF [s, N.omega, A] ↔ J (∃ k, M.IsFun s (N.numeral k) A) := by
  have e : M.SatU valF [s, N.omega, A] ↔ J (∃ n, M.mem n N.omega ∧ M.IsFun s n A) :=
    satJ_bex rfl fun n => satJ_of (satU_rename [s, n, A] (fun j => by
        match j with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => rfl) (M.sat_fFun noLast s n A))
  refine e.trans ⟨fun h => ?_, map fun ⟨k, h⟩ => ⟨N.numeral k, (N.mem_omega _).2 (ret ⟨k, rfl⟩), h⟩⟩
  jobtain ⟨n, hn, h⟩ := h
  jobtain ⟨k, rfl⟩ := (N.mem_omega n).1 hn
  exact ret ⟨k, h⟩

/-- **`A^{<ω}` is a set**: for a limit stage `w` above `ω` containing `A`, the codes of the lists
over `A` form a set. -/
theorem exists_valSet {w : V} (hw : M.o.IsLimit w) (hom : M.o.lt N.om w) {A : S}
    (hA : M.stageLt w A) :
    J (∃ X, (∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v)) ∧
      ∀ w', M.o.lt w w' → M.stageLt w' X) := by
  have hωw : M.stageLt w N.omega := N.omega_stage hom
  have hpar : ∀ q ∈ [N.omega, A], M.stageLt w q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hωw
    · exact hA
  jobtain ⟨X, hX, hXw⟩ := M.exists_defines w valF [N.omega, A] hpar
  have hR := M.reflects_delta0 delta0_valF w
  refine ret ⟨X, fun s => ?_, hXw⟩
  have hval : M.stageLt w s → ∀ q ∈ [s, N.omega, A], M.stageLt w q := by
    intro hs q hq
    cases hq with
    | head => exact hs
    | tail _ hq => exact hpar q hq
  rw [hX.2 s]
  constructor
  · rintro ⟨hs, h⟩
    jobtain ⟨k, hk⟩ := (N.sat_valF noLast s A).1 ((hR _ (hval hs)).1 h)
    exact map (fun ⟨v, _, hvA, hcode⟩ => ⟨v, hvA, hcode⟩) (N.isFun_valCode noLast hk)
  · intro h
    jobtain ⟨v, hvA, hcode⟩ := h
    jobtain ⟨s₀, hs₀, hs₀w⟩ := N.exists_valCode hw hom v (fun x hx => M.trans_stage hA (hvA x hx))
    have hs : M.stageLt w s := (N.valCode_unique hs₀ hcode) ▸ hs₀w
    exact ⟨hs, (hR _ (hval hs)).2 ((N.sat_valF noLast s A).2 (ret ⟨v.length, N.valCode_isFun noLast hcode hvA⟩))⟩

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- Two sets of a limit stage lie in a common earlier stage. -/
theorem lim_stage2 {w : W} (hw : o.IsLimit w) {x y : L o} (hx : stageLt o w x)
    (hy : stageLt o w y) : ∃ v, o.lt v w ∧ stageLt o v x ∧ stageLt o v y := by
  obtain ⟨n, hn, hnw⟩ := hx
  obtain ⟨m, hm, hmw⟩ := hy
  obtain ⟨c, hc, hnc, hmc⟩ := o.exists_max_lt hnw hmw
  obtain ⟨v, hcv, hvw⟩ := hw c hc
  exact ⟨v, hvw, ⟨n, hn, o.lt_of_le_of_lt hnc hcv⟩, ⟨m, hm, o.lt_of_le_of_lt hmc hcv⟩⟩

/-- `s` codes the list `v`: `s = {(i, v[i]) | i < |v|}`. -/
def IsValCode {o : WO W} (S : NatStages o) (s : L o) (v : List (L o)) : Prop :=
  ∀ p, mem o p s ↔ ∃ i x, v[i]? = some x ∧ IsPair o p (numeral S i) x

theorem valCode_unique {o : WO W} (S : NatStages o) {s s' : L o} {v : List (L o)} (h : IsValCode S s v)
    (h' : IsValCode S s' v) : s = s' :=
  ext o _ _ fun p => (h p).trans (h' p).symm

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w)

include em noLast in
/-- **The formula of functions**: `fFun` holds at `[s, n, A]` in `L W` iff `s` is a function from
`n` to `A`. -/
theorem sat_fFun (s n A : L o) :
    SatR (fun _ => True) (mem o) Eq Form.fFun [s, n, A] ↔ IsFun o s n A := by
  recover em => (Univ.classic em o).sat_fFun noLast s n A

include em in
/-- **Limit stages are closed under `s ∪ {p}`.** -/
theorem lim_insert {w : W} (hw : o.IsLimit w) {s p : L o} (hs : stageLt o w s)
    (hp : stageLt o w p) : ∃ s', (∀ z, mem o z s' ↔ mem o z s ∨ z = p) ∧ stageLt o w s' := by
  recover em => (Univ.classic em o).lim_insert (w := w) hw (s := s) (p := p) hs hp

include em in
/-- **Limit stages are closed under pairs.** -/
theorem lim_pair {w : W} (hw : o.IsLimit w) {x y : L o} (hx : stageLt o w x)
    (hy : stageLt o w y) : ∃ p, IsPair o p x y ∧ stageLt o w p := by
  recover em => (Univ.classic em o).lim_pair (w := w) hw (x := x) (y := y) hx hy

variable {o} (S : NatStages o)

include em in
/-- **Every list in a limit stage above `ω` has a code in that stage.** -/
theorem exists_valCode {w : W} (hw : o.IsLimit w) (hom : o.lt S.om w) :
    ∀ v : List (L o), (∀ x ∈ v, stageLt o w x) → ∃ s, IsValCode S s v ∧ stageLt o w s := by
  recover em => (S.toUniv em).exists_valCode (w := w) hw hom

include em noLast in
/-- The code of a list over `A` is a function from the numeral of its length to `A`. -/
theorem valCode_isFun {s A : L o} {v : List (L o)} (h : IsValCode S s v)
    (hA : ∀ x ∈ v, mem o x A) : IsFun o s (numeral S v.length) A := by
  recover em => (S.toUniv em).valCode_isFun noLast (s := s) (A := A) (v := v) (by recover h) hA

include em noLast in
/-- A function from a numeral `k` to `A` codes a list of length `k` over `A`. -/
theorem isFun_valCode {s A : L o} {k : Nat} (h : IsFun o s (numeral S k) A) :
    ∃ v : List (L o), v.length = k ∧ (∀ x ∈ v, mem o x A) ∧ IsValCode S s v := by
  recover em => (S.toUniv em).isFun_valCode noLast (s := s) (A := A) (k := k) (by recover h)

include em noLast in
/-- **`A^{<ω}` is a set**: for a limit stage `w` above `ω` containing `A`, the codes of the lists
over `A` form a set of `L W`. -/
theorem exists_valSet {w : W} (hw : o.IsLimit w) (hom : o.lt S.om w) {A : L o}
    (hA : stageLt o w A) :
    ∃ V, (∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x A) ∧ IsValCode S s v) ∧
      ∀ w', o.lt w w' → stageLt o w' V := by
  recover em => (S.toUniv em).exists_valSet noLast (w := w) hw hom (A := A) hA

end L

end Constructible.Hierarchy
