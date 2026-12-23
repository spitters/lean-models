/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeFormula
import Constructible.WellOrder.Universe.CodeOrder

/-!
# The formula of the Polish-code relation, inside a universe

The general form of `Constructible.WellOrder.CodeFormula`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. The formulas (`val3F`, `encF`, …) are those of
`Constructible.WellOrder.CodeFormula`.

* `NatStages.sat_val3F`: `val3F` says that `s` is the valuation code of a list `[a, b, c]`;
* `NatStages.EncSemD D A h`: `EncSem` with the witnesses of its clauses in the domain `D`;
  `NatStages.encSemD_encSem`;
* `NatStages.sat_encF`: in a stage containing the parameters, `encF` means `EncSemD`;
* `NatStages.encSemD_complete`: completeness with the witnesses in the stage.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form val3F delta0_val3F renC2 renC4 renA3 renC3 encAtomF encUnF encAndF encF appF appF_vlt
  consF_vlt)
open Hierarchy.L (fRel consF delta0_consF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- The meaning of `val3F`: `s` is the valuation code of the list `[a, b, c]`. -/
theorem sat_val3F {is ia ib ic i0 i1 i2 : Nat} {l : List S} {s a b c : S}
    (hs : l[is]? = some s) (ha : l[ia]? = some a) (hb : l[ib]? = some b) (hc : l[ic]? = some c)
    (h0 : l[i0]? = some (N.numeral 0)) (h1 : l[i1]? = some (N.numeral 1))
    (h2 : l[i2]? = some (N.numeral 2)) :
    SatR (fun _ => True) M.mem Eq (val3F is ia ib ic i0 i1 i2) l ↔ N.IsValCode s [a, b, c] := by
  have P : ∀ (p : S) (ii ix : Nat) (n x : S), l[ii]? = some n → l[ix]? = some x →
      (M.SatU (Form.fPair 0 (ii + 1) (ix + 1)) (p :: l) ↔ J (M.IsPair p n x)) := fun p ii ix n x hn hx =>
    M.satJ_fPair noLast rfl (by simpa using hn) (by simpa using hx)
  have e : M.SatU (val3F is ia ib ic i0 i1 i2) l ↔
      (∀ p, M.mem p s → J (M.IsPair p (N.numeral 0) a ∨ (M.IsPair p (N.numeral 1) b ∨ M.IsPair p (N.numeral 2) c))) ∧
        J (∃ p, M.mem p s ∧ M.IsPair p (N.numeral 0) a) ∧ J (∃ p, M.mem p s ∧ M.IsPair p (N.numeral 1) b) ∧
        J (∃ p, M.mem p s ∧ M.IsPair p (N.numeral 2) c) :=
    and_congr (satU_ball hs fun p => satJ_or (P p _ _ _ _ h0 ha) (satJ_or (P p _ _ _ _ h1 hb) (P p _ _ _ _ h2 hc)))
      (and_congr (satJ_bex hs fun p => P p _ _ _ _ h0 ha)
        (and_congr (satJ_bex hs fun p => P p _ _ _ _ h1 hb) (satJ_bex hs fun p => P p _ _ _ _ h2 hc)))
  refine e.trans ?_
  constructor
  · rintro ⟨hall, h0', h1', h2'⟩ p
    constructor
    · intro hp
      jcases hall p hp with h | h | h
      · exact ret ⟨0, a, rfl, h⟩
      · exact ret ⟨1, b, rfl, h⟩
      · exact ret ⟨2, c, rfl, h⟩
    · intro h
      jobtain ⟨i, x, hx, hpx⟩ := h
      jobtain ⟨p₀, hp₀, hp₀'⟩ := h0'
      jobtain ⟨p₁, hp₁, hp₁'⟩ := h1'
      jobtain ⟨p₂, hp₂, hp₂'⟩ := h2'
      match i, hx with
      | 0, hx =>
        cases hx
        exact (M.pair_unique hp₀' hpx) ▸ hp₀
      | 1, hx =>
        cases hx
        exact (M.pair_unique hp₁' hpx) ▸ hp₁
      | 2, hx =>
        cases hx
        exact (M.pair_unique hp₂' hpx) ▸ hp₂
  · intro hv
    have get : ∀ (i : Nat) (x : S), [a, b, c][i]? = some x → J (∃ p, M.mem p s ∧ M.IsPair p (N.numeral i) x) :=
      fun i x hx => by
        jobtain ⟨p, hp⟩ := M.exists_pair noLast (N.numeral i) x
        exact ret ⟨p, (hv p).2 (ret ⟨i, x, hx, hp⟩), hp⟩
    refine ⟨fun p hp => ?_, get 0 a rfl, get 1 b rfl, get 2 c rfl⟩
    jobtain ⟨i, x, hx, hpx⟩ := (hv p).1 hp
    match i, hx with
    | 0, hx => cases hx; exact ret (Or.inl hpx)
    | 1, hx => cases hx; exact ret (Or.inr (Or.inl hpx))
    | 2, hx => cases hx; exact ret (Or.inr (Or.inr hpx))

/-- `EncSem` with the existential witnesses of its clauses in the domain `D`. -/
def EncSemD (D : S → Prop) (A h : S) : Prop :=
  (∀ c s q i j, M.Rel h c s → M.IsPair c (N.numeral 0) q → M.IsPair q i j →
      N.IsValCode s [N.numeral 0, i, j]) ∧
    (∀ c s q i j, M.Rel h c s → M.IsPair c (N.numeral 1) q → M.IsPair q i j →
      N.IsValCode s [N.numeral 1, i, j]) ∧
    (∀ c s d, M.Rel h c s → M.IsPair c (N.numeral 2) d →
      J (∃ s', D s' ∧ M.Rel h d s' ∧ M.ConsSem s (N.numeral 2) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ c s d, M.Rel h c s → M.IsPair c (N.numeral 4) d →
      J (∃ s', D s' ∧ M.Rel h d s' ∧ M.ConsSem s (N.numeral 4) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ c s q d₁ d₂, M.Rel h c s → M.IsPair c (N.numeral 3) q → M.IsPair q d₁ d₂ →
      J (∃ s₁ s₂ s₁₂ n₁, D s₁ ∧ D s₂ ∧ D s₁₂ ∧ D n₁ ∧ M.Rel h d₁ s₁ ∧ M.Rel h d₂ s₂ ∧
        (∀ k, M.mem k n₁ ↔ J (∃ x, M.Rel s₁ k x)) ∧ M.AppSem A s₁ s₂ s₁₂ n₁ ∧
        M.ConsSem s (N.numeral 3) s₁₂ N.omega N.omega (N.numeral 0)))

instance (D : S → Prop) (A h : S) : Closed (N.EncSemD D A h) := by
  unfold EncSemD
  infer_instance

theorem encSemD_encSem {D : S → Prop} {A h : S} (he : N.EncSemD D A h) : N.EncSem A h := by
  obtain ⟨h0, h1, h2, h4, h3⟩ := he
  refine ⟨h0, h1, fun c s d hr hd => ?_, fun c s d hr hd => ?_,
    fun c s q d₁ d₂ hr hq hd => ?_⟩
  · jobtain ⟨s', _, h', hc⟩ := h2 c s d hr hd
    exact ret ⟨s', h', hc⟩
  · jobtain ⟨s', _, h', hc⟩ := h4 c s d hr hd
    exact ret ⟨s', h', hc⟩
  · jobtain ⟨s₁, s₂, s₁₂, n₁, _, _, _, _, r1, r2, hn, ha, hc⟩ := h3 c s q d₁ d₂ hr hq hd
    exact ret ⟨s₁, s₂, s₁₂, n₁, r1, r2, hn, ha, hc⟩

section Sat

variable {δ : V} (h A : S)
  (hctx : ∀ x ∈ [h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4], M.stageLt δ x)

include noLast hctx in
/-- **The formula of the Polish-code relation**: in a stage containing the parameters, `encF`
means `EncSemD`. -/
theorem sat_encF :
    SatR (M.stageLt δ) M.mem Eq encF [h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
      N.EncSemD (M.stageLt δ) A h := by
  have := M.eqS_closed
  have htr : ∀ y z, M.stageLt δ y → M.mem z y → M.stageLt δ z := fun _ _ h1 h2 => M.trans_stage h1 h2
  have pairD : ∀ {p a b : S}, M.stageLt δ p → M.IsPair p a b → M.stageLt δ a ∧ M.stageLt δ b :=
    fun hp hpair => M.pair_mem_domain noLast htr hp hpair
  have relD : ∀ {g a b : S}, M.stageLt δ g → M.Rel g a b → M.stageLt δ a ∧ M.stageLt δ b :=
    fun hg hr => M.rel_mem_domain noLast htr hg hr
  have cons_ok : ∀ (x : S) (l : List S), M.stageLt δ x → (∀ y ∈ l, M.stageLt δ y) →
      ∀ y ∈ x :: l, M.stageLt δ y := fun x l hx hl => cons_mem_domain x l hx hl
  have hrel : ∀ (l : List S) (ig ia ib : Nat) (g a b : S), (∀ x ∈ l, M.stageLt δ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (M.stageLt δ) M.mem Eq (fRel ig ia ib) l ↔ M.Rel g a b) :=
    fun l ig ia ib g a b hl h1 h2 h3 => sat_fRel_stage noLast l ig ia ib g a b hl h1 h2 h3
  have hpairF : ∀ (l : List S) (ip ia ib : Nat) (p a b : S), (∀ x ∈ l, M.stageLt δ x) →
      l[ip]? = some p → l[ia]? = some a → l[ib]? = some b →
      (SatR (M.stageLt δ) M.mem Eq (Form.fPair ip ia ib) l ↔ M.IsPair p a b) :=
    fun l ip ia ib p a b hl h1 h2 h3 => sat_fPair_stage noLast l ip ia ib p a b hl h1 h2 h3
  have hhD : M.stageLt δ h := hctx h (by simp)
  have hAD : M.stageLt δ A := hctx A (by simp)
  -- `consF` read through a renaming
  have hcons : ∀ (l : List S) (r : Nat → Nat) (s' x s ω A' n₀ : S), (∀ y ∈ l, M.stageLt δ y) →
      (∀ i, i < 6 → l[r i]? = [s', x, s, ω, A', n₀][i]?) →
      (SatR (M.stageLt δ) M.mem Eq (Form.rename r consF) l ↔ M.ConsSem s' x s ω A' n₀) :=
    fun l r s' x s ω A' n₀ hl hr =>
      (SatR_delta0_absolute _ M.mem htr (Form.delta0_rename delta0_consF r) l hl).trans
        ((SatR_rename_lt consF 6 r [s', x, s, ω, A', n₀] l consF_vlt hr).trans (M.sat_consF noLast _ _ _ _ _ _))
  -- `val3F` in the stage
  have hval3 : ∀ (l : List S) (is ia ib ic i0 i1 i2 : Nat) (s a b c : S), (∀ y ∈ l, M.stageLt δ y) →
      l[is]? = some s → l[ia]? = some a → l[ib]? = some b → l[ic]? = some c →
      l[i0]? = some (N.numeral 0) → l[i1]? = some (N.numeral 1) → l[i2]? = some (N.numeral 2) →
      (SatR (M.stageLt δ) M.mem Eq (val3F is ia ib ic i0 i1 i2) l ↔ N.IsValCode s [a, b, c]) :=
    fun l is ia ib ic i0 i1 i2 s a b c hl hs ha hb hc h0 h1 h2 =>
      (SatR_delta0_absolute _ M.mem htr (delta0_val3F _ _ _ _ _ _ _) l hl).trans
        (N.sat_val3F noLast hs ha hb hc h0 h1 h2)
  rw [encF, SatR_and, SatR_and, SatR_and, SatR_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [encAtomF]
    simp only [SatR_all]
    have key : ∀ c s q i j, M.stageLt δ c → M.stageLt δ s → M.stageLt δ q → M.stageLt δ i →
        M.stageLt δ j →
        (SatR (M.stageLt δ) M.mem Eq (.imp (fRel 5 4 3) (.imp (Form.fPair 4 8 2)
          (.imp (Form.fPair 2 1 0) (val3F 3 8 1 0 8 9 10))))
          [j, i, q, s, c, h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
        (M.Rel h c s → M.IsPair c (N.numeral 0) q → M.IsPair q i j →
          N.IsValCode s [N.numeral 0, i, j])) := by
      intro c s q i j hc hs hq hi hj
      have h13 := cons_ok j _ hj (cons_ok i _ hi (cons_ok q _ hq (cons_ok s _ hs
        (cons_ok c _ hc hctx))))
      rw [SatR_imp, SatR_imp, SatR_imp, hrel _ 5 4 3 h c s h13 rfl rfl rfl,
        hpairF _ 4 8 2 c (N.numeral 0) q h13 rfl rfl rfl, hpairF _ 2 1 0 q i j h13 rfl rfl rfl,
        hval3 _ 3 8 1 0 8 9 10 s (N.numeral 0) i j h13 rfl rfl rfl rfl rfl rfl rfl]
    constructor
    · intro H c s q i j hr hcq hqij
      obtain ⟨hc, hs⟩ := relD hhD hr
      have hq := (pairD hc hcq).2
      obtain ⟨hi, hj⟩ := pairD hq hqij
      exact (key c s q i j hc hs hq hi hj).1 (H c hc s hs q hq i hi j hj) hr hcq hqij
    · intro H c hc s hs q hq i hi j hj
      exact (key c s q i j hc hs hq hi hj).2 (H c s q i j)
  · rw [encAtomF]
    simp only [SatR_all]
    have key : ∀ c s q i j, M.stageLt δ c → M.stageLt δ s → M.stageLt δ q → M.stageLt δ i →
        M.stageLt δ j →
        (SatR (M.stageLt δ) M.mem Eq (.imp (fRel 5 4 3) (.imp (Form.fPair 4 9 2)
          (.imp (Form.fPair 2 1 0) (val3F 3 9 1 0 8 9 10))))
          [j, i, q, s, c, h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
        (M.Rel h c s → M.IsPair c (N.numeral 1) q → M.IsPair q i j →
          N.IsValCode s [N.numeral 1, i, j])) := by
      intro c s q i j hc hs hq hi hj
      have h13 := cons_ok j _ hj (cons_ok i _ hi (cons_ok q _ hq (cons_ok s _ hs
        (cons_ok c _ hc hctx))))
      rw [SatR_imp, SatR_imp, SatR_imp, hrel _ 5 4 3 h c s h13 rfl rfl rfl,
        hpairF _ 4 9 2 c (N.numeral 1) q h13 rfl rfl rfl, hpairF _ 2 1 0 q i j h13 rfl rfl rfl,
        hval3 _ 3 9 1 0 8 9 10 s (N.numeral 1) i j h13 rfl rfl rfl rfl rfl rfl rfl]
    constructor
    · intro H c s q i j hr hcq hqij
      obtain ⟨hc, hs⟩ := relD hhD hr
      have hq := (pairD hc hcq).2
      obtain ⟨hi, hj⟩ := pairD hq hqij
      exact (key c s q i j hc hs hq hi hj).1 (H c hc s hs q hq i hi j hj) hr hcq hqij
    · intro H c hc s hs q hq i hi j hj
      exact (key c s q i j hc hs hq hi hj).2 (H c s q i j)
  · rw [encUnF]
    simp only [SatR_all]
    have key : ∀ c s d, M.stageLt δ c → M.stageLt δ s → M.stageLt δ d →
        (SatR (M.stageLt δ) M.mem Eq (.imp (fRel 3 2 1) (.imp (Form.fPair 2 8 0)
          (.ex (.and (fRel 4 1 0) (Form.rename renC2 consF)))))
          [d, s, c, h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
        (M.Rel h c s → M.IsPair c (N.numeral 2) d →
          J (∃ s', M.stageLt δ s' ∧ M.Rel h d s' ∧
            M.ConsSem s (N.numeral 2) s' N.omega N.omega (N.numeral 0)))) := by
      intro c s d hc hs hd
      have h11 := cons_ok d _ hd (cons_ok s _ hs (cons_ok c _ hc hctx))
      rw [SatR_imp, SatR_imp, hrel _ 3 2 1 h c s h11 rfl rfl rfl,
        hpairF _ 2 8 0 c (N.numeral 2) d h11 rfl rfl rfl, SatR_ex]
      refine imp_congr_right fun _ => imp_congr_right fun _ => J_congr (exists_congr fun s' =>
        and_congr_right fun hs' => ?_)
      have h12 := cons_ok s' _ hs' h11
      rw [SatR_and, hrel _ 4 1 0 h d s' h12 rfl rfl rfl,
        hcons _ renC2 s (N.numeral 2) s' N.omega N.omega (N.numeral 0) h12 (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)]
    constructor
    · intro H c s d hr hcd
      obtain ⟨hc, hs⟩ := relD hhD hr
      have hd := (pairD hc hcd).2
      exact (key c s d hc hs hd).1 (H c hc s hs d hd) hr hcd
    · intro H c hc s hs d hd
      exact (key c s d hc hs hd).2 (H c s d)
  · rw [encUnF]
    simp only [SatR_all]
    have key : ∀ c s d, M.stageLt δ c → M.stageLt δ s → M.stageLt δ d →
        (SatR (M.stageLt δ) M.mem Eq (.imp (fRel 3 2 1) (.imp (Form.fPair 2 10 0)
          (.ex (.and (fRel 4 1 0) (Form.rename renC4 consF)))))
          [d, s, c, h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
        (M.Rel h c s → M.IsPair c (N.numeral 4) d →
          J (∃ s', M.stageLt δ s' ∧ M.Rel h d s' ∧
            M.ConsSem s (N.numeral 4) s' N.omega N.omega (N.numeral 0)))) := by
      intro c s d hc hs hd
      have h11 := cons_ok d _ hd (cons_ok s _ hs (cons_ok c _ hc hctx))
      rw [SatR_imp, SatR_imp, hrel _ 3 2 1 h c s h11 rfl rfl rfl,
        hpairF _ 2 10 0 c (N.numeral 4) d h11 rfl rfl rfl, SatR_ex]
      refine imp_congr_right fun _ => imp_congr_right fun _ => J_congr (exists_congr fun s' =>
        and_congr_right fun hs' => ?_)
      have h12 := cons_ok s' _ hs' h11
      rw [SatR_and, hrel _ 4 1 0 h d s' h12 rfl rfl rfl,
        hcons _ renC4 s (N.numeral 4) s' N.omega N.omega (N.numeral 0) h12 (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)]
    constructor
    · intro H c s d hr hcd
      obtain ⟨hc, hs⟩ := relD hhD hr
      have hd := (pairD hc hcd).2
      exact (key c s d hc hs hd).1 (H c hc s hs d hd) hr hcd
    · intro H c hc s hs d hd
      exact (key c s d hc hs hd).2 (H c s d)
  · rw [encAndF]
    simp only [SatR_all]
    have key : ∀ c s q d₁ d₂, M.stageLt δ c → M.stageLt δ s → M.stageLt δ q →
        M.stageLt δ d₁ → M.stageLt δ d₂ →
        (SatR (M.stageLt δ) M.mem Eq (.imp (fRel 5 4 3) (.imp (Form.fPair 4 11 2)
          (.imp (Form.fPair 2 1 0) (.ex (.ex (.ex (.ex (.and (fRel 9 5 3) (.and (fRel 9 4 2)
            (.and (.all (.iff (.mem 0 1) (.ex (fRel 5 1 0))))
              (.and (Form.rename renA3 appF) (Form.rename renC3 consF))))))))))))
          [d₂, d₁, q, s, c, h, A, N.omega, N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
        (M.Rel h c s → M.IsPair c (N.numeral 3) q → M.IsPair q d₁ d₂ →
          J (∃ s₁ s₂ s₁₂ n₁, M.stageLt δ s₁ ∧ M.stageLt δ s₂ ∧ M.stageLt δ s₁₂ ∧ M.stageLt δ n₁ ∧
            M.Rel h d₁ s₁ ∧ M.Rel h d₂ s₂ ∧ (∀ k, M.mem k n₁ ↔ J (∃ x, M.Rel s₁ k x)) ∧
            M.AppSem A s₁ s₂ s₁₂ n₁ ∧ M.ConsSem s (N.numeral 3) s₁₂ N.omega N.omega (N.numeral 0)))) := by
      intro c s q d₁ d₂ hc hs hq hd₁ hd₂
      have h13 := cons_ok d₂ _ hd₂ (cons_ok d₁ _ hd₁ (cons_ok q _ hq (cons_ok s _ hs
        (cons_ok c _ hc hctx))))
      -- the matrix at the four witnesses
      have body : ∀ s₁ s₂ s₁₂ n₁, M.stageLt δ s₁ → M.stageLt δ s₂ → M.stageLt δ s₁₂ → M.stageLt δ n₁ →
          (SatR (M.stageLt δ) M.mem Eq (.and (fRel 9 5 3) (.and (fRel 9 4 2)
            (.and (.all (.iff (.mem 0 1) (.ex (fRel 5 1 0))))
              (.and (Form.rename renA3 appF) (Form.rename renC3 consF)))))
            [n₁, s₁₂, s₂, s₁, d₂, d₁, q, s, c, h, A, N.omega,
              N.numeral 0, N.numeral 1, N.numeral 2, N.numeral 3, N.numeral 4] ↔
          M.Rel h d₁ s₁ ∧ M.Rel h d₂ s₂ ∧ (∀ k, M.mem k n₁ ↔ J (∃ x, M.Rel s₁ k x)) ∧
            M.AppSem A s₁ s₂ s₁₂ n₁ ∧ M.ConsSem s (N.numeral 3) s₁₂ N.omega N.omega (N.numeral 0)) := by
        intro s₁ s₂ s₁₂ n₁ hs₁ hs₂ hs₁₂ hn₁
        have h17 := cons_ok n₁ _ hn₁ (cons_ok s₁₂ _ hs₁₂ (cons_ok s₂ _ hs₂ (cons_ok s₁ _ hs₁ h13)))
        rw [SatR_and, SatR_and, SatR_and, SatR_and, hrel _ 9 5 3 h d₁ s₁ h17 rfl rfl rfl,
          hrel _ 9 4 2 h d₂ s₂ h17 rfl rfl rfl, SatR_all,
          SatR_rename_lt appF 5 renA3 [A, s₁, s₂, s₁₂, n₁] _ appF_vlt (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl),
          M.sat_appF noLast A s₁ s₂ s₁₂ n₁ (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact hAD
            · exact hs₁
            · exact hs₂
            · exact hs₁₂
            · exact hn₁),
          hcons _ renC3 s (N.numeral 3) s₁₂ N.omega N.omega (N.numeral 0) h17 (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
            | 5, _ => rfl)]
        refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
        constructor
        · intro hdom k
          constructor
          · intro hk
            have hkD := htr n₁ k hn₁ hk
            have h18 := cons_ok k _ hkD h17
            have := (SatR_iff _ _ _).1 (hdom k hkD)
            rw [SatR_mem_at rfl rfl, SatR_ex] at this
            jobtain ⟨x, hx, hr⟩ := this.1 hk
            exact ret ⟨x, (hrel _ 5 1 0 s₁ k x (cons_ok x _ hx h18) rfl rfl rfl).1 hr⟩
          · intro hx
            jobtain ⟨x, hr⟩ := hx
            obtain ⟨hkD, hxD⟩ := relD hs₁ hr
            have h18 := cons_ok k _ hkD h17
            have := (SatR_iff _ _ _).1 (hdom k hkD)
            rw [SatR_mem_at rfl rfl, SatR_ex] at this
            exact this.2 (ret ⟨x, hxD, (hrel _ 5 1 0 s₁ k x (cons_ok x _ hxD h18) rfl rfl rfl).2 hr⟩)
        · intro hdom k hkD
          have h18 := cons_ok k _ hkD h17
          rw [SatR_iff, SatR_mem_at rfl rfl, SatR_ex, hdom k]
          refine J_congr ⟨?_, ?_⟩
          · rintro ⟨x, hr⟩
            exact ⟨x, (relD hs₁ hr).2, (hrel _ 5 1 0 s₁ k x (cons_ok x _ (relD hs₁ hr).2 h18) rfl rfl
              rfl).2 hr⟩
          · rintro ⟨x, hx, hr⟩
            exact ⟨x, (hrel _ 5 1 0 s₁ k x (cons_ok x _ hx h18) rfl rfl rfl).1 hr⟩
      rw [SatR_imp, SatR_imp, SatR_imp, hrel _ 5 4 3 h c s h13 rfl rfl rfl,
        hpairF _ 4 11 2 c (N.numeral 3) q h13 rfl rfl rfl, hpairF _ 2 1 0 q d₁ d₂ h13 rfl rfl rfl]
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      simp only [SatR_ex]
      constructor
      · intro hb
        jobtain ⟨s₁, hs₁, hb⟩ := hb
        jobtain ⟨s₂, hs₂, hb⟩ := hb
        jobtain ⟨s₁₂, hs₁₂, hb⟩ := hb
        jobtain ⟨n₁, hn₁, hb⟩ := hb
        obtain ⟨r1, r2, hdom, happ, hc'⟩ := (body s₁ s₂ s₁₂ n₁ hs₁ hs₂ hs₁₂ hn₁).1 hb
        exact ret ⟨s₁, s₂, s₁₂, n₁, hs₁, hs₂, hs₁₂, hn₁, r1, r2, hdom, happ, hc'⟩
      · intro hb
        jobtain ⟨s₁, s₂, s₁₂, n₁, hs₁, hs₂, hs₁₂, hn₁, r1, r2, hdom, happ, hc'⟩ := hb
        exact ret ⟨s₁, hs₁, ret ⟨s₂, hs₂, ret ⟨s₁₂, hs₁₂, ret ⟨n₁, hn₁,
          (body s₁ s₂ s₁₂ n₁ hs₁ hs₂ hs₁₂ hn₁).2 ⟨r1, r2, hdom, happ, hc'⟩⟩⟩⟩⟩
    constructor
    · intro H c s q d₁ d₂ hr hcq hqd
      obtain ⟨hc, hs⟩ := relD hhD hr
      have hq := (pairD hc hcq).2
      obtain ⟨hd₁, hd₂⟩ := pairD hq hqd
      exact (key c s q d₁ d₂ hc hs hq hd₁ hd₂).1 (H c hc s hs q hq d₁ hd₁ d₂ hd₂) hr hcq hqd
    · intro H c hc s hs q hq d₁ hd₁ d₂ hd₂
      exact (key c s q d₁ d₂ hc hs hq hd₁ hd₂).2 (H c s q d₁ d₂)

end Sat

/-- The clauses of `EncSemD` at one pair `(c, s)`. -/
def EncClausesIn (D : S → Prop) (A h c s : S) : Prop :=
  (∀ q i j, M.IsPair c (N.numeral 0) q → M.IsPair q i j → N.IsValCode s [N.numeral 0, i, j]) ∧
    (∀ q i j, M.IsPair c (N.numeral 1) q → M.IsPair q i j → N.IsValCode s [N.numeral 1, i, j]) ∧
    (∀ d, M.IsPair c (N.numeral 2) d →
      J (∃ s', D s' ∧ M.Rel h d s' ∧ M.ConsSem s (N.numeral 2) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ d, M.IsPair c (N.numeral 4) d →
      J (∃ s', D s' ∧ M.Rel h d s' ∧ M.ConsSem s (N.numeral 4) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ q d₁ d₂, M.IsPair c (N.numeral 3) q → M.IsPair q d₁ d₂ →
      J (∃ s₁ s₂ s₁₂ n₁, D s₁ ∧ D s₂ ∧ D s₁₂ ∧ D n₁ ∧ M.Rel h d₁ s₁ ∧ M.Rel h d₂ s₂ ∧
        (∀ k, M.mem k n₁ ↔ J (∃ x, M.Rel s₁ k x)) ∧
        M.AppSem A s₁ s₂ s₁₂ n₁ ∧ M.ConsSem s (N.numeral 3) s₁₂ N.omega N.omega (N.numeral 0)))

instance (D : S → Prop) (A h c s : S) : Closed (N.EncClausesIn D A h c s) := by
  unfold EncClausesIn
  infer_instance

theorem encSemD_iff_at {D : S → Prop} {A h : S} :
    N.EncSemD D A h ↔ ∀ c s, M.Rel h c s → N.EncClausesIn D A h c s :=
  ⟨fun ⟨h0, h1, h2, h4, h3⟩ c s hr => ⟨fun q i j hq hij => h0 c s q i j hr hq hij,
      fun q i j hq hij => h1 c s q i j hr hq hij, fun d hd => h2 c s d hr hd,
      fun d hd => h4 c s d hr hd, fun q d₁ d₂ hq hd => h3 c s q d₁ d₂ hr hq hd⟩,
    fun h => ⟨fun c s q i j hr hq hij => (h c s hr).1 q i j hq hij,
      fun c s q i j hr hq hij => (h c s hr).2.1 q i j hq hij,
      fun c s d hr hd => (h c s hr).2.2.1 d hd, fun c s d hr hd => (h c s hr).2.2.2.1 d hd,
      fun c s q d₁ d₂ hr hq hd => (h c s hr).2.2.2.2 q d₁ d₂ hq hd⟩⟩

theorem encClausesIn_mono {D : S → Prop} {A h h' c s : S} (hsub : ∀ x y, M.Rel h x y → M.Rel h' x y)
    (he : N.EncClausesIn D A h c s) : N.EncClausesIn D A h' c s := by
  obtain ⟨e0, e1, e2, e4, e3⟩ := he
  refine ⟨e0, e1, fun d hd => ?_, fun d hd => ?_, fun q d₁ d₂ hq hd => ?_⟩
  · jobtain ⟨s', hD, hs', hc⟩ := e2 d hd
    exact ret ⟨s', hD, hsub _ _ hs', hc⟩
  · jobtain ⟨s', hD, hs', hc⟩ := e4 d hd
    exact ret ⟨s', hD, hsub _ _ hs', hc⟩
  · jobtain ⟨s₁, s₂, s₁₂, n₁, d1, d2, d3, d4, h1, h2, h3, h4, h5⟩ := e3 q d₁ d₂ hq hd
    exact ret ⟨s₁, s₂, s₁₂, n₁, d1, d2, d3, d4, hsub _ _ h1, hsub _ _ h2, h3, h4, h5⟩

include noLast in
/-- **Completeness of the Polish-code relation, with the witnesses in the stage**: in a limit stage above `ω`,
every code `c` of a formula `φ` has a relation `h` there satisfying `EncSemD`, relating `c` to a code of
`(φ.enc).map numeral`. -/
theorem encSemD_complete {μ : V} (hμ : M.o.IsLimit μ) (hom : M.o.lt N.om μ) {A : S}
    (hA : N.IsAddSet A) :
    ∀ (φ : Form) (c : S), N.IsCode c φ → J (∃ h s, M.stageLt μ h ∧ M.stageLt μ s ∧
      N.EncSemD (M.stageLt μ) A h ∧ M.Rel h c s ∧ N.IsValCode s (φ.enc.map N.numeral)) := by
  have := M.eqS_closed
  have hN : ∀ k, M.stageLt μ (N.numeral k) := N.numeral_stage_om hom
  have hcμ := N.code_stage hμ hom
  have numμ : ∀ v : List Nat, ∀ y ∈ v.map N.numeral, M.stageLt μ y := by
    intro v y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact hN k
  have numω : ∀ v : List Nat, ∀ y ∈ v.map N.numeral, M.mem y N.omega := by
    intro v y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact (N.mem_omega _).2 (ret ⟨k, rfl⟩)
  -- inserting `(c, s)` into a relation
  have ins : ∀ {h c s : S}, M.stageLt μ h → M.stageLt μ c → M.stageLt μ s →
      J (∃ h', M.stageLt μ h' ∧ (∀ x y, M.Rel h' x y ↔ J (M.Rel h x y ∨ (x = c ∧ y = s)))) :=
    fun hh hc hs => M.lim_insert_pair noLast hμ hh hc hs
  have insEnc : ∀ {h h' c s : S}, N.EncSemD (M.stageLt μ) A h →
      (∀ x y, M.Rel h' x y ↔ J (M.Rel h x y ∨ (x = c ∧ y = s))) → N.EncClausesIn (M.stageLt μ) A h' c s →
      N.EncSemD (M.stageLt μ) A h' := by
    intro h h' c s he hh' hat
    refine N.encSemD_iff_at.2 fun x y hr => ?_
    jcases (hh' x y).1 hr with hr | ⟨rfl, rfl⟩
    · exact N.encClausesIn_mono (fun a b hab => (hh' a b).2 (ret (Or.inl hab))) (N.encSemD_iff_at.1 he x y hr)
    · exact hat
  have empty : N.EncSemD (M.stageLt μ) A (N.numeral 0) :=
    N.encSemD_iff_at.2 fun x y hr => by
      jobtain ⟨p, hp, _⟩ := hr
      exact absurd' (N.numeral_zero p hp)
  have tagNe : ∀ {c q q' : S} {a b : Nat}, M.IsPair c (N.numeral a) q → M.IsPair c (N.numeral b) q' →
      a ≠ b → J False := fun h h' hne => N.codeTag_ne noLast h h' hne
  intro φ
  induction φ with
  | mem i j =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨q, hcq, hq⟩ := hc
    jobtain ⟨s, hs, hsμ⟩ := N.exists_valCode hμ hom ((Form.mem i j).enc.map N.numeral) (numμ _)
    jobtain ⟨h, hhμ, hh⟩ := ins (h := N.numeral 0) (hN 0) hcs hsμ
    refine ret ⟨h, s, hhμ, hsμ, insEnc empty hh ⟨fun q' i' j' hq' hij => ?_, fun q' i' j' hq' _ => ?_,
      fun d hd => ?_, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩)),
      hs⟩
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hij
      exact hs
    · exact absurd' (tagNe hcq hq' (by decide))
    · exact absurd' (tagNe hcq hd (by decide))
    · exact absurd' (tagNe hcq hd (by decide))
    · exact absurd' (tagNe hcq hq' (by decide))
  | eq i j =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨q, hcq, hq⟩ := hc
    jobtain ⟨s, hs, hsμ⟩ := N.exists_valCode hμ hom ((Form.eq i j).enc.map N.numeral) (numμ _)
    jobtain ⟨h, hhμ, hh⟩ := ins (h := N.numeral 0) (hN 0) hcs hsμ
    refine ret ⟨h, s, hhμ, hsμ, insEnc empty hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' hij => ?_,
      fun d hd => ?_, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩)),
      hs⟩
    · exact absurd' (tagNe hcq hq' (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hij
      exact hs
    · exact absurd' (tagNe hcq hd (by decide))
    · exact absurd' (tagNe hcq hd (by decide))
    · exact absurd' (tagNe hcq hq' (by decide))
  | neg φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨h₀, s₀, h₀μ, hs₀μ, he₀, hr₀, hv₀⟩ := ih d hd
    jobtain ⟨s, hs, hsμ⟩ := N.exists_valCode hμ hom ((Form.neg φ).enc.map N.numeral) (numμ _)
    jobtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ret ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩)),
      hs⟩
    · exact absurd' (tagNe hcd hq' (by decide))
    · exact absurd' (tagNe hcd hq' (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcd hd'
      exact ret ⟨s₀, hs₀μ, (hh _ _).2 (ret (Or.inl hr₀)), (N.consF_iff noLast hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact absurd' (tagNe hcd hd' (by decide))
    · exact absurd' (tagNe hcd hq' (by decide))
  | ex φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨h₀, s₀, h₀μ, hs₀μ, he₀, hr₀, hv₀⟩ := ih d hd
    jobtain ⟨s, hs, hsμ⟩ := N.exists_valCode hμ hom ((Form.ex φ).enc.map N.numeral) (numμ _)
    jobtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ret ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩)),
      hs⟩
    · exact absurd' (tagNe hcd hq' (by decide))
    · exact absurd' (tagNe hcd hq' (by decide))
    · exact absurd' (tagNe hcd hd' (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcd hd'
      exact ret ⟨s₀, hs₀μ, (hh _ _).2 (ret (Or.inl hr₀)), (N.consF_iff noLast hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact absurd' (tagNe hcd hq' (by decide))
  | and φ ψ ih₁ ih₂ =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    jobtain ⟨h₁, s₁, h₁μ, hs₁μ, he₁, hr₁, hv₁⟩ := ih₁ d₁ hd₁
    jobtain ⟨h₂, s₂, h₂μ, hs₂μ, he₂, hr₂, hv₂⟩ := ih₂ d₂ hd₂
    jobtain ⟨h₀, hh₀, h₀μ⟩ := M.lim_union hμ h₁μ h₂μ
    have hR₀ : ∀ x y, M.Rel h₀ x y ↔ J (M.Rel h₁ x y ∨ M.Rel h₂ x y) := rel_union hh₀
    have he₀ : N.EncSemD (M.stageLt μ) A h₀ := N.encSemD_iff_at.2 fun x y hr => by
      jcases (hR₀ x y).1 hr with hr | hr
      · exact N.encClausesIn_mono (fun a b hab => (hR₀ a b).2 (ret (Or.inl hab)))
          (N.encSemD_iff_at.1 he₁ x y hr)
      · exact N.encClausesIn_mono (fun a b hab => (hR₀ a b).2 (ret (Or.inr hab)))
          (N.encSemD_iff_at.1 he₂ x y hr)
    let l₁ := φ.enc.map N.numeral
    let l₂ := ψ.enc.map N.numeral
    jobtain ⟨s₁₂, hs₁₂, hs₁₂μ⟩ := N.exists_valCode hμ hom (l₁ ++ l₂) (fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact numμ _ y hy
      · exact numμ _ y hy)
    jobtain ⟨s, hs, hsμ⟩ := N.exists_valCode hμ hom ((Form.and φ ψ).enc.map N.numeral) (numμ _)
    jobtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ret ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁' d₂' hq' hd' => ?_⟩,
      (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩)), hs⟩
    · exact absurd' (tagNe hcq hq' (by decide))
    · exact absurd' (tagNe hcq hq' (by decide))
    · exact absurd' (tagNe hcq hd' (by decide))
    · exact absurd' (tagNe hcq hd' (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hd'
      refine ret ⟨s₁, s₂, s₁₂, N.numeral l₁.length, hs₁μ, hs₂μ, hs₁₂μ, hN _,
        (hh _ _).2 (ret (Or.inl ((hR₀ _ _).2 (ret (Or.inl hr₁))))),
        (hh _ _).2 (ret (Or.inl ((hR₀ _ _).2 (ret (Or.inr hr₂))))), fun k => ?_,
        N.appSem_complete noLast hA hv₁ hv₂ hs₁₂, (N.consF_iff noLast hs₁₂ (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · exact numω _ y hy
          · exact numω _ y hy)).2 (by simpa [Form.enc, l₁, l₂, List.map_append] using hs)⟩
      rw [N.mem_numeral]
      constructor
      · intro hk'
        jobtain ⟨i, hi, rfl⟩ := hk'
        exact ret ⟨_, (N.rel_valCode noLast hv₁ i _).2 (ret (List.getElem?_eq_getElem hi))⟩
      · intro hx
        jobtain ⟨x, hx⟩ := hx
        jobtain ⟨p, hp, hpair⟩ := hx
        jobtain ⟨i, y, hiy, hpiy⟩ := (hv₁ p).1 hp
        obtain ⟨rfl, _⟩ := M.pair_inj noLast hpair hpiy
        exact ret ⟨i, (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩

end Constructible.Univ.NatStages
