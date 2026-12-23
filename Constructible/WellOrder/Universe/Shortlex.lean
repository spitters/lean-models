/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeOrder

/-!
# The shortlex order of coded lists by a relation, inside a universe

The general form of `lex_iff_exists`, `L.SLexRel` and `L.slexRel_iff` (`Constructible.WellOrder.CodeOrder`): relative
to `[Truth]` and over a universe `M : Univ V S` with numerals `N : M.NatStages`.

* `Rel.lex_iff_exists`: the lexicographic order `Modal.Lex` by the first difference;
* `Univ.SLexRel`, `Univ.NatStages.slexRel_iff`: the shortlex order of coded lists with the entries compared by a
  relation given as a set; on valuation codes it is `Modal.SLex`;
* `Univ.sat_slexRelF`: the meaning of the formula `slexRelF` in a stage.
-/

set_option linter.concreteInstances false

universe u v

namespace Constructible.Rel

open Truth

variable [Truth]

/-- The modality commutes with a bounded quantifier over the natural numbers: if `J (P i)` for all `i < k`, then
`J (∀ i, i < k → P i)`. -/
theorem forall_lt_J {P : Nat → Prop} : ∀ k : Nat, (∀ i, i < k → J (P i)) → J (∀ i, i < k → P i)
  | 0, _ => ret fun i hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h =>
    bind (forall_lt_J k fun i hi => h i (Nat.lt_succ_of_lt hi)) fun hk =>
      map (fun hl i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hk i hi
        · exact hl) (h k (Nat.lt_succ_self k))

/-- The lexicographic order by the first difference. -/
theorem lex_iff_exists {α : Type v} (r : α → α → Prop) :
    ∀ l l' : List α, Modal.Lex r l l' ↔ J (∃ k : Nat, (∀ i : Nat, i < k → l[i]? = l'[i]?) ∧
      ∃ a b, l[k]? = some a ∧ l'[k]? = some b ∧ r a b) := by
  intro l
  induction l with
  | nil =>
    intro l'
    constructor
    · intro h
      exact absurd' (by cases l' <;> exact h)
    · intro h
      jobtain ⟨k, _, a, b, ha, _⟩ := h
      simp at ha
  | cons a as ih =>
    intro l'
    cases l' with
    | nil =>
      constructor
      · intro h
        exact absurd' (Modal.lex_nil_right r _ h)
      · intro h
        jobtain ⟨k, _, a', b, _, hb, _⟩ := h
        simp at hb
    | cons b bs =>
      rw [Modal.lex_cons_cons]
      constructor
      · intro h
        jcases h with hl | ⟨rfl, hl⟩
        · exact ret ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), a, b, rfl, rfl, hl⟩
        · jobtain ⟨k, hk, a', b', ha', hb', hr⟩ := (ih bs).1 hl
          refine ret ⟨k + 1, fun i hi => ?_, a', b', ha', hb', hr⟩
          cases i with
          | zero => rfl
          | succ i => exact hk i (Nat.lt_of_succ_lt_succ hi)
      · intro h
        jobtain ⟨k, hk, a', b', ha', hb', hr⟩ := h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hb'
          subst ha' hb'
          exact ret (Or.inl hr)
        | succ k =>
          have h0 := hk 0 (Nat.succ_pos k)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
          subst h0
          exact ret (Or.inr ⟨rfl, (ih bs).2 (ret ⟨k, fun i hi => hk (i + 1) (Nat.succ_lt_succ hi),
            a', b', ha', hb', hr⟩)⟩)

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form slexRelF)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

variable (M) in
/-- The shortlex order of the lists coded by `s` and `t` (of lengths `n`, `m`), the entries
compared by the relation `R` (a set of pairs). -/
def SLexRel (R s t n m : S) : Prop :=
  J (M.mem n m ∨ (n = m ∧ ∃ k, M.mem k n ∧ (∀ i, M.mem i k → ∀ x, M.Rel s i x ↔ M.Rel t i x) ∧
    ∃ x y, M.Rel s k x ∧ M.Rel t k y ∧ M.Rel R x y))

instance (R s t n m : S) : Closed (M.SLexRel R s t n m) := inferInstanceAs (Closed (J _))

/-- The argument and the value of a relation in a stage are in the stage. -/
theorem rel_stageLt (noLast : ∀ v, J (∃ w, M.o.lt v w)) {δ : V} {g a b : S} (hg : M.stageLt δ g)
    (h : M.Rel g a b) : M.stageLt δ a ∧ M.stageLt δ b := by
  jobtain ⟨p, hp, hpair⟩ := h
  have hpD := M.trans_stage hg hp
  jobtain ⟨sg, hsg⟩ := M.exists_single noLast a
  have hsp : M.mem sg p := (hpair sg).2 (ret (Or.inl hsg))
  jobtain ⟨u, hu, hbu⟩ := double_mem_pair noLast hpair
  exact ⟨M.trans_stage (M.trans_stage hpD hsp) ((hsg a).2 rfl), M.trans_stage (M.trans_stage hpD hu) hbu⟩

/-- `fRel` in a stage that contains the valuation. -/
theorem sat_fRel_stage (noLast : ∀ v, J (∃ w, M.o.lt v w)) {δ : V} (l : List S) (ig ia ib : Nat) (g a b : S)
    (hl : ∀ x ∈ l, M.stageLt δ x) (h1 : l[ig]? = some g) (h2 : l[ia]? = some a) (h3 : l[ib]? = some b) :
    SatR (M.stageLt δ) M.mem Eq (Hierarchy.L.fRel ig ia ib) l ↔ M.Rel g a b :=
  (M.reflects_delta0 (Hierarchy.L.delta0_fRel ig ia ib) δ l hl).trans (M.sat_fRel noLast h1 h2 h3)

/-- `fPair` in a stage that contains the valuation. -/
theorem sat_fPair_stage (noLast : ∀ v, J (∃ w, M.o.lt v w)) {δ : V} (l : List S) (ip ix iy : Nat) (p x y : S)
    (hl : ∀ z ∈ l, M.stageLt δ z) (h1 : l[ip]? = some p) (h2 : l[ix]? = some x) (h3 : l[iy]? = some y) :
    SatR (M.stageLt δ) M.mem Eq (Form.fPair ip ix iy) l ↔ M.IsPair p x y :=
  (M.reflects_delta0 (Form.delta0_fPair ip ix iy) δ l hl).trans (M.sat_fPair noLast h1 h2 h3)

/-- If `x` and all elements of the list `l` are in a stage, so are all elements of `x :: l`. -/
theorem cons_stageLt {δ : V} (x : S) (l : List S) (hx : M.stageLt δ x) (hl : ∀ y ∈ l, M.stageLt δ y) :
    ∀ y ∈ x :: l, M.stageLt δ y := by
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hl y hy

/-- **The formula of the shortlex order of coded lists by a relation**: in a stage containing
the parameters, `slexRelF` means `SLexRel`. -/
theorem sat_slexRelF (noLast : ∀ v, J (∃ w, M.o.lt v w)) {δ : V} (s t n m R : S)
    (hctx : ∀ x ∈ [s, t, n, m, R], M.stageLt δ x) :
    M.Sat δ slexRelF [s, t, n, m, R] ↔ M.SLexRel R s t n m := by
  have := M.eqS_closed
  have hrel := @sat_fRel_stage _ _ _ M noLast δ
  have hsD : M.stageLt δ s := hctx s (by simp)
  have htD : M.stageLt δ t := hctx t (by simp)
  have hnD : M.stageLt δ n := hctx n (by simp)
  rw [slexRelF, Sat, SatR_or]
  unfold SLexRel
  constructor
  · intro h
    jcases h with h | ⟨hnm, h⟩
    · exact ret (Or.inl ((SatR_mem_at rfl rfl).1 h))
    · have hnm : n = m := (SatR_eq_at rfl rfl).1 hnm
      jobtain ⟨k, hk, hkn, h⟩ := (SatR_bex (y := n) rfl).1 h
      have h5 := cons_stageLt k _ hk hctx
      rw [SatR_and, SatR_ball (y := k) rfl] at h
      obtain ⟨h1, h2⟩ := h
      jobtain ⟨x, hx, h2⟩ := h2
      jobtain ⟨y, hy, hsx, hty, hxy⟩ := h2
      have h7 := cons_stageLt y _ hy (cons_stageLt x _ hx h5)
      refine ret (Or.inr ⟨hnm, k, hkn, fun i hik x' => ?_, x, y, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).1 hsx,
        (hrel _ 4 2 0 t k y h7 rfl rfl rfl).1 hty, (hrel _ 7 1 0 R x y h7 rfl rfl rfl).1 hxy⟩)
      have hiD := M.trans_stage hk hik
      have h6 := cons_stageLt i _ hiD h5
      have hall := (SatR_all _ _).1 (h1 i hiD hik)
      constructor
      · intro hr
        have hx'D := (rel_stageLt noLast hsD hr).2
        have h := (SatR_iff _ _ _).1 (hall x' hx'D)
        rw [hrel _ 3 1 0 s i x' (cons_stageLt x' _ hx'D h6) rfl rfl rfl,
          hrel _ 4 1 0 t i x' (cons_stageLt x' _ hx'D h6) rfl rfl rfl] at h
        exact h.1 hr
      · intro hr
        have hx'D := (rel_stageLt noLast htD hr).2
        have h := (SatR_iff _ _ _).1 (hall x' hx'D)
        rw [hrel _ 3 1 0 s i x' (cons_stageLt x' _ hx'D h6) rfl rfl rfl,
          hrel _ 4 1 0 t i x' (cons_stageLt x' _ hx'D h6) rfl rfl rfl] at h
        exact h.2 hr
  · intro h
    jcases h with h | ⟨hnm, k, hkn, heq, x, y, hx, hy, hxy⟩
    · exact ret (Or.inl ((SatR_mem_at rfl rfl).2 h))
    · have hk := M.trans_stage hnD hkn
      have h5 := cons_stageLt k _ hk hctx
      refine ret (Or.inr ⟨(SatR_eq_at rfl rfl).2 hnm, (SatR_bex (y := n) rfl).2 (ret ⟨k, hk, hkn, ?_⟩)⟩)
      rw [SatR_and, SatR_ball (y := k) rfl]
      refine ⟨fun i hiD hik => ?_, ?_⟩
      · have h6 := cons_stageLt i _ hiD h5
        rw [SatR_all]
        intro x' hx'D
        rw [SatR_iff, hrel _ 3 1 0 s i x' (cons_stageLt x' _ hx'D h6) rfl rfl rfl,
          hrel _ 4 1 0 t i x' (cons_stageLt x' _ hx'D h6) rfl rfl rfl]
        exact heq i hik x'
      · have hxD := (rel_stageLt noLast hsD hx).2
        have hyD := (rel_stageLt noLast htD hy).2
        have h7 := cons_stageLt y _ hyD (cons_stageLt x _ hxD h5)
        exact ret ⟨x, hxD, ret ⟨y, hyD, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).2 hx,
          (hrel _ 4 2 0 t k y h7 rfl rfl rfl).2 hy, (hrel _ 7 1 0 R x y h7 rfl rfl rfl).2 hxy⟩⟩

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

/-- Membership of numerals. -/
theorem mem_numeral_numeral (a b : Nat) : M.mem (N.numeral a) (N.numeral b) ↔ J (a < b) := by
  rw [N.mem_numeral]
  constructor
  · intro h
    jobtain ⟨i, hi, h⟩ := h
    jobtain rfl := N.numeral_injective h
    exact ret hi
  · exact map fun h => ⟨a, h, rfl⟩

include noLast in
/-- **On valuation codes, `SLexRel R` is the shortlex order by the relation `R`.** -/
theorem slexRel_iff {R s t : S} {l l' : List S} (hs : N.IsValCode s l) (ht : N.IsValCode t l') :
    M.SLexRel R s t (N.numeral l.length) (N.numeral l'.length) ↔ Modal.SLex (M.Rel R) l l' := by
  unfold SLexRel Modal.SLex
  constructor
  · intro h
    jcases h with h | ⟨hnm, k, hk, heq, x, y, hx, hy, hxy⟩
    · exact map Or.inl ((N.mem_numeral_numeral _ _).1 h)
    · jobtain hlen := N.numeral_injective hnm
      jobtain ⟨k', hk', rfl⟩ := (N.mem_numeral _ _).1 hk
      jobtain hx' := (N.rel_valCode noLast hs k' x).1 hx
      jobtain hy' := (N.rel_valCode noLast ht k' y).1 hy
      have hall : J (∀ i, i < k' → l[i]? = l'[i]?) := by
        refine forall_lt_J k' fun i hi => ?_
        have hil : i < l.length := Nat.lt_trans hi hk'
        have hc : l[i]? = some l[i] := List.getElem?_eq_getElem hil
        have h1 := (heq (N.numeral i) ((N.mem_numeral_numeral _ _).2 (ret hi)) l[i]).1
          ((N.rel_valCode noLast hs i l[i]).2 (ret hc))
        exact map (fun h => by rw [hc, h]) ((N.rel_valCode noLast ht i l[i]).1 h1)
      jobtain hall := hall
      exact ret (Or.inr ⟨hlen, (lex_iff_exists _ _ _).2 (ret ⟨k', hall, x, y, hx', hy', hxy⟩)⟩)
  · intro h
    jcases h with h | ⟨hlen, hlex⟩
    · exact ret (Or.inl ((N.mem_numeral_numeral _ _).2 (ret h)))
    · jobtain ⟨k, heq, a, b, ha, hb, hab⟩ := (lex_iff_exists _ _ _).1 hlex
      have hkl : k < l.length := (List.getElem?_eq_some_iff.1 ha).1
      refine ret (Or.inr ⟨by rw [hlen], N.numeral k, (N.mem_numeral_numeral _ _).2 (ret hkl), fun i hi x => ?_, a, b,
        (N.rel_valCode noLast hs k a).2 (ret ha), (N.rel_valCode noLast ht k b).2 (ret hb), hab⟩)
      jobtain ⟨i', hi', rfl⟩ := (N.mem_numeral _ _).1 hi
      rw [N.rel_valCode noLast hs i' x, N.rel_valCode noLast ht i' x, heq i' hi']

end NatStages

end Constructible.Univ
