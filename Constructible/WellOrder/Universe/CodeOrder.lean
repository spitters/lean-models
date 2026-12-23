/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeOrder
import Constructible.WellOrder.Universe.Append
import Constructible.WellOrder.Universe.Shortlex

/-!
# The order of formulas by their Polish codes, inside a universe

The general form of `Constructible.WellOrder.CodeOrder`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. The general forms of `L.SLexRel` and `lex_iff_exists` are in
`Constructible.WellOrder.Universe.Shortlex`.

* `Univ.SLexSem s t n m`, `NatStages.slexSem_iff`: on codes of lists of numerals, `SLexSem` is the shortlex order;
* `NatStages.formLt_iff`: `Rel.formLt φ ψ` iff the codes of their Polish codes are in `SLexSem`;
* `Univ.sat_appF`, `Univ.sat_slexF`: the formulas of the concatenation and of the shortlex order in a stage.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form appF slexF)
open Hierarchy.L (fRel)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- The shortlex order of the lists coded by `s` and `t` (of lengths `n`, `m`). -/
def SLexSem (s t n m : S) : Prop :=
  J (M.mem n m ∨ (n = m ∧ ∃ k, M.mem k n ∧ (∀ i, M.mem i k → ∀ x, M.Rel s i x ↔ M.Rel t i x) ∧
    ∃ x y, M.Rel s k x ∧ M.Rel t k y ∧ M.mem x y))

instance (s t n m : S) : Closed (M.SLexSem s t n m) := inferInstanceAs (Closed (J _))

namespace NatStages

variable {M} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **On codes of lists of numerals, `SLexSem` is the shortlex order.** -/
theorem slexSem_iff {s t : S} {l l' : List Nat} (hs : N.IsValCode s (l.map N.numeral))
    (ht : N.IsValCode t (l'.map N.numeral)) :
    M.SLexSem s t (N.numeral l.length) (N.numeral l'.length) ↔ Modal.SLex (· < ·) l l' := by
  have relS : ∀ {u : S} {v : List Nat}, N.IsValCode u (v.map N.numeral) → ∀ i x,
      M.Rel u (N.numeral i) x ↔ J (∃ a, v[i]? = some a ∧ x = N.numeral a) := by
    intro u v hu i x
    rw [N.rel_valCode noLast hu i x, List.getElem?_map]
    refine J_congr ?_
    constructor
    · intro h
      cases hv : v[i]? with
      | none => rw [hv] at h; exact absurd h (by simp)
      | some a =>
        rw [hv] at h
        exact ⟨a, rfl, (Option.some.inj h).symm⟩
    · rintro ⟨a, ha, rfl⟩
      rw [ha]
      rfl
  unfold SLexSem Modal.SLex
  constructor
  · intro h
    jcases h with h | ⟨hnm, k, hk, heq, x, y, hx, hy, hxy⟩
    · exact map Or.inl ((N.mem_numeral_numeral _ _).1 h)
    · jobtain hlen := N.numeral_injective hnm
      jobtain ⟨k', hk', rfl⟩ := (N.mem_numeral _ _).1 hk
      jobtain ⟨a, ha, rfl⟩ := (relS hs k' x).1 hx
      jobtain ⟨b, hb, rfl⟩ := (relS ht k' y).1 hy
      jobtain hab := (N.mem_numeral_numeral a b).1 hxy
      have hall : J (∀ i, i < k' → l[i]? = l'[i]?) := by
        refine forall_lt_J k' fun i hi => ?_
        have hil : i < l.length := Nat.lt_trans hi hk'
        have hc : l[i]? = some l[i] := List.getElem?_eq_getElem hil
        have h1 := (heq (N.numeral i) ((N.mem_numeral_numeral _ _).2 (ret hi)) (N.numeral l[i])).1
          ((relS hs i _).2 (ret ⟨l[i], hc, rfl⟩))
        jobtain ⟨c', hc', hcc⟩ := (relS ht i _).1 h1
        jobtain e := N.numeral_injective hcc
        exact ret (by rw [hc, hc', e])
      jobtain hall := hall
      exact ret (Or.inr ⟨hlen, (lex_iff_exists _ _ _).2 (ret ⟨k', hall, a, b, ha, hb, hab⟩)⟩)
  · intro h
    jcases h with h | ⟨hlen, hlex⟩
    · exact ret (Or.inl ((N.mem_numeral_numeral _ _).2 (ret h)))
    · jobtain ⟨k, heq, a, b, ha, hb, hab⟩ := (lex_iff_exists _ _ _).1 hlex
      have hkl : k < l.length := (List.getElem?_eq_some_iff.1 ha).1
      refine ret (Or.inr ⟨by rw [hlen], N.numeral k, (N.mem_numeral_numeral _ _).2 (ret hkl), fun i hi x => ?_,
        N.numeral a, N.numeral b, (relS hs k _).2 (ret ⟨a, ha, rfl⟩), (relS ht k _).2 (ret ⟨b, hb, rfl⟩),
        (N.mem_numeral_numeral a b).2 (ret hab)⟩)
      jobtain ⟨i', hi', rfl⟩ := (N.mem_numeral _ _).1 hi
      rw [relS hs i' x, relS ht i' x, heq i' hi']

include noLast in
/-- **The order of formulas inside the universe**: if relations `h`, `h'` satisfying `EncSem` relate a code of `φ` to
`s` and a code of `ψ` to `t`, then `Rel.formLt φ ψ` iff `s` and `t`, with the lengths of the Polish codes, are in
`SLexSem`. -/
theorem formLt_iff {A h h' : S} (hA : N.IsAddSet A) (he : N.EncSem A h) (he' : N.EncSem A h')
    {φ ψ : Form} {c d s t : S} (hc : N.IsCode c φ) (hd : N.IsCode d ψ) (hs : M.Rel h c s)
    (ht : M.Rel h' d t) :
    Rel.formLt φ ψ ↔ M.SLexSem s t (N.numeral φ.enc.length) (N.numeral ψ.enc.length) :=
  (N.slexSem_iff noLast (N.encSem_sound noLast hA he φ c s hc hs)
    (N.encSem_sound noLast hA he' ψ d t hd ht)).symm

end NatStages

variable {M} (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **The formula of the concatenation**: in a stage `L_δ` containing its parameters, `appF`
means `AppSem`. -/
theorem sat_appF {δ : V} (A s₁ s₂ s n₁ : S) (hctx : ∀ x ∈ [A, s₁, s₂, s, n₁], M.stageLt δ x) :
    SatR (M.stageLt δ) M.mem Eq appF [A, s₁, s₂, s, n₁] ↔ M.AppSem A s₁ s₂ s n₁ := by
  have := M.eqS_closed
  have htr : ∀ y z, M.stageLt δ y → M.mem z y → M.stageLt δ z := fun _ _ h1 h2 => M.trans_stage h1 h2
  have hD : ∀ x, x = A ∨ x = s₁ ∨ x = s₂ ∨ x = s ∨ x = n₁ → M.stageLt δ x := by
    intro x hx
    apply hctx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  -- the components of a pair in a member of the domain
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
  have hsD := hD s (by simp)
  have hAD := hD A (by simp)
  rw [appF, SatR_and]
  refine and_congr ?_ ?_
  · rw [SatR_ball (y := s) rfl]
    have e : ∀ p, M.stageLt δ p → (SatR (M.stageLt δ) M.mem Eq (.ex (.ex (Form.fPair 2 1 0)))
        (p :: [A, s₁, s₂, s, n₁]) ↔ J (∃ k x, M.IsPair p k x)) := by
      intro p hpD
      simp only [SatR_ex]
      constructor
      · intro h
        jobtain ⟨k, hk, h⟩ := h
        jobtain ⟨x, hx, h⟩ := h
        exact ret ⟨k, x, (hpairF _ 2 1 0 p k x (cons_ok x _ hx (cons_ok k _ hk (cons_ok p _ hpD hctx)))
          rfl rfl rfl).1 h⟩
      · intro h
        jobtain ⟨k, x, hkx⟩ := h
        obtain ⟨hk, hx⟩ := pairD hpD hkx
        exact ret ⟨k, hk, ret ⟨x, hx, (hpairF _ 2 1 0 p k x
          (cons_ok x _ hx (cons_ok k _ hk (cons_ok p _ hpD hctx))) rfl rfl rfl).2 hkx⟩⟩
    exact ⟨fun h p hp => (e p (htr s p hsD hp)).1 (h p (htr s p hsD hp) hp),
      fun h p hpD hp => (e p hpD).2 (h p hp)⟩
  · have hs₁D := hD s₁ (by simp)
    have hs₂D := hD s₂ (by simp)
    have hn₁D := hD n₁ (by simp)
    -- the matrix at `k, x` in the domain
    have point : ∀ k x, M.stageLt δ k → M.stageLt δ x →
        (SatR (M.stageLt δ) M.mem Eq (.iff (fRel 5 1 0) (.or (.and (fRel 3 1 0) (.mem 1 6))
          (.ex (.ex (.ex (.ex (.and (fRel 8 3 4) (.and (Form.fPair 1 10 3)
            (.and (Form.fPair 0 1 2) (.and (.mem 0 6) (.eq 5 2)))))))))))
          (x :: k :: [A, s₁, s₂, s, n₁]) ↔
        (M.Rel s k x ↔ J ((M.Rel s₁ k x ∧ M.mem k n₁) ∨
          ∃ j r q p, M.Rel s₂ j x ∧ M.IsPair q n₁ j ∧ M.IsPair p q r ∧ M.mem p A ∧ k = r))) := by
      intro k x hk hx
      have h7 := cons_ok x _ hx (cons_ok k _ hk hctx)
      have inner : SatR (M.stageLt δ) M.mem Eq (.ex (.ex (.ex (.ex (.and (fRel 8 3 4)
          (.and (Form.fPair 1 10 3) (.and (Form.fPair 0 1 2) (.and (.mem 0 6) (.eq 5 2)))))))))
          (x :: k :: [A, s₁, s₂, s, n₁]) ↔
          J (∃ j r q p, M.Rel s₂ j x ∧ M.IsPair q n₁ j ∧ M.IsPair p q r ∧ M.mem p A ∧ k = r) := by
        simp only [SatR_ex, SatR_and]
        constructor
        · intro h
          jobtain ⟨j, hj, h⟩ := h
          jobtain ⟨r, hr, h⟩ := h
          jobtain ⟨q, hq, h⟩ := h
          jobtain ⟨p, hp, h1, h2, h3, h4, h5⟩ := h
          have h11 := cons_ok p _ hp (cons_ok q _ hq (cons_ok r _ hr (cons_ok j _ hj h7)))
          rw [hrel _ 8 3 4 s₂ j x h11 rfl rfl rfl] at h1
          rw [hpairF _ 1 10 3 q n₁ j h11 rfl rfl rfl] at h2
          rw [hpairF _ 0 1 2 p q r h11 rfl rfl rfl] at h3
          rw [SatR_mem_at rfl rfl] at h4
          rw [SatR_eq_at rfl rfl] at h5
          exact ret ⟨j, r, q, p, h1, h2, h3, h4, h5⟩
        · intro h
          jobtain ⟨j, r, q, p, h1, h2, h3, h4, h5⟩ := h
          have hj := (relD hs₂D h1).1
          have hp := htr A p hAD h4
          obtain ⟨hq, hr⟩ := pairD hp h3
          have h11 := cons_ok p _ hp (cons_ok q _ hq (cons_ok r _ hr (cons_ok j _ hj h7)))
          refine ret ⟨j, hj, ret ⟨r, hr, ret ⟨q, hq, ret ⟨p, hp, ?_, ?_, ?_, ?_, ?_⟩⟩⟩⟩
          · exact (hrel _ 8 3 4 s₂ j x h11 rfl rfl rfl).2 h1
          · exact (hpairF _ 1 10 3 q n₁ j h11 rfl rfl rfl).2 h2
          · exact (hpairF _ 0 1 2 p q r h11 rfl rfl rfl).2 h3
          · exact (SatR_mem_at rfl rfl).2 h4
          · exact (SatR_eq_at rfl rfl).2 h5
      rw [SatR_iff, hrel _ 5 1 0 s k x h7 rfl rfl rfl, SatR_or, SatR_and,
        hrel _ 3 1 0 s₁ k x h7 rfl rfl rfl, SatR_mem_at rfl rfl]
      refine iff_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
      · jcases h with h | h
        · exact ret (Or.inl h)
        · exact map Or.inr (inner.1 h)
      · exact map (Or.imp id fun h => inner.2 (ret h)) h
    rw [SatR_all]
    constructor
    · intro h k x
      -- both sides force `k, x` into the domain
      have inD : J (M.Rel s k x ∨ (M.Rel s₁ k x ∧ M.mem k n₁) ∨
          ∃ j r q p, M.Rel s₂ j x ∧ M.IsPair q n₁ j ∧ M.IsPair p q r ∧ M.mem p A ∧ k = r) →
          M.stageLt δ k ∧ M.stageLt δ x := by
        intro h
        jcases h with hr | ⟨hr, _⟩ | ⟨j, r, q, p, h1, _, h3, h4, rfl⟩
        · exact relD hsD hr
        · exact relD hs₁D hr
        · have hp := htr A p hAD h4
          exact ⟨(pairD hp h3).2, (relD hs₂D h1).2⟩
      constructor
      · intro hr
        obtain ⟨hk, hx⟩ := inD (ret (Or.inl hr))
        have := (SatR_all _ _).1 (h k hk) x hx
        exact ((point k x hk hx).1 this).1 hr
      · intro hR
        obtain ⟨hk, hx⟩ := inD (map Or.inr hR)
        have := (SatR_all _ _).1 (h k hk) x hx
        exact ((point k x hk hx).1 this).2 hR
    · intro h k hk
      rw [SatR_all]
      intro x hx
      exact (point k x hk hx).2 (h k x)

include noLast in
/-- **The formula of the shortlex order of coded lists**: in a stage containing the parameters,
`slexF` means `SLexSem`. -/
theorem sat_slexF {δ : V} (s t n m : S) (hctx : ∀ x ∈ [s, t, n, m], M.stageLt δ x) :
    SatR (M.stageLt δ) M.mem Eq slexF [s, t, n, m] ↔ M.SLexSem s t n m := by
  have := M.eqS_closed
  have htr : ∀ y z, M.stageLt δ y → M.mem z y → M.stageLt δ z := fun _ _ h1 h2 => M.trans_stage h1 h2
  have relD : ∀ {g a b : S}, M.stageLt δ g → M.Rel g a b → M.stageLt δ a ∧ M.stageLt δ b :=
    fun hg hr => M.rel_mem_domain noLast htr hg hr
  have cons_ok : ∀ (x : S) (l : List S), M.stageLt δ x → (∀ y ∈ l, M.stageLt δ y) →
      ∀ y ∈ x :: l, M.stageLt δ y := fun x l hx hl => cons_mem_domain x l hx hl
  have hrel : ∀ (l : List S) (ig ia ib : Nat) (g a b : S), (∀ x ∈ l, M.stageLt δ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (M.stageLt δ) M.mem Eq (fRel ig ia ib) l ↔ M.Rel g a b) :=
    fun l ig ia ib g a b hl h1 h2 h3 => sat_fRel_stage noLast l ig ia ib g a b hl h1 h2 h3
  have hsD : M.stageLt δ s := hctx s (by simp)
  have htD : M.stageLt δ t := hctx t (by simp)
  have hnD : M.stageLt δ n := hctx n (by simp)
  rw [slexF, SatR_or]
  unfold SLexSem
  constructor
  · intro h
    jcases h with h | ⟨hnm, h⟩
    · exact ret (Or.inl ((SatR_mem_at rfl rfl).1 h))
    · have hnm : n = m := (SatR_eq_at rfl rfl).1 hnm
      jobtain ⟨k, hk, hkn, h⟩ := (SatR_bex (y := n) rfl).1 h
      have h5 := cons_ok k _ hk hctx
      rw [SatR_and, SatR_ball (y := k) rfl] at h
      obtain ⟨h1, h2⟩ := h
      jobtain ⟨x, hx, h2⟩ := h2
      jobtain ⟨y, hy, hsx, hty, hxy⟩ := h2
      have h7 := cons_ok y _ hy (cons_ok x _ hx h5)
      refine ret (Or.inr ⟨hnm, k, hkn, fun i hik x' => ?_, x, y, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).1 hsx,
        (hrel _ 4 2 0 t k y h7 rfl rfl rfl).1 hty, (SatR_mem_at rfl rfl).1 hxy⟩)
      have hiD := htr k i hk hik
      have h6 := cons_ok i _ hiD h5
      have hall := (SatR_all _ _).1 (h1 i hiD hik)
      constructor
      · intro hr
        have hx'D := (relD hsD hr).2
        have h := (SatR_iff _ _ _).1 (hall x' hx'D)
        rw [hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
          hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl] at h
        exact h.1 hr
      · intro hr
        have hx'D := (relD htD hr).2
        have h := (SatR_iff _ _ _).1 (hall x' hx'D)
        rw [hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
          hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl] at h
        exact h.2 hr
  · intro h
    jcases h with h | ⟨hnm, k, hkn, heq, x, y, hx, hy, hxy⟩
    · exact ret (Or.inl ((SatR_mem_at rfl rfl).2 h))
    · have hk := htr n k hnD hkn
      have h5 := cons_ok k _ hk hctx
      refine ret (Or.inr ⟨(SatR_eq_at rfl rfl).2 hnm, (SatR_bex (y := n) rfl).2 (ret ⟨k, hk, hkn, ?_⟩)⟩)
      rw [SatR_and, SatR_ball (y := k) rfl]
      refine ⟨fun i hiD hik => ?_, ?_⟩
      · have h6 := cons_ok i _ hiD h5
        rw [SatR_all]
        intro x' hx'D
        rw [SatR_iff, hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
          hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl]
        exact heq i hik x'
      · have hxD := (relD hsD hx).2
        have hyD := (relD htD hy).2
        have h7 := cons_ok y _ hyD (cons_ok x _ hxD h5)
        exact ret ⟨x, hxD, ret ⟨y, hyD, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).2 hx,
          (hrel _ 4 2 0 t k y h7 rfl rfl rfl).2 hy, (SatR_mem_at rfl rfl).2 hxy⟩⟩

end Constructible.Univ
