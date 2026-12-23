/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Append

/-!
# The order of formulas by their Polish codes, inside `L W`

`Form.lt` compares the Polish codes in the shortlex order. On coded lists of numerals:

* `lex_iff_exists`: the lexicographic order of lists by the first difference;
* `L.SLexSem s t n m`: the shortlex order of the lists coded by `s` and `t`, of lengths `n` and `m`
  (the lengths compared by `∈`, then the first difference, numerals compared by `∈`);
* `L.slexSem_iff`: **on codes of lists of numerals, `SLexSem` is `SLex (· < ·)`**;
* `L.SLexRel`, `L.slexRel_iff`: the shortlex order of coded lists with the entries compared by a
  relation given as a set (for the parameters in `<_L`);
* `L.formLt_iff`: **`Form.lt φ ψ` iff the codes of their Polish codes are in `SLexSem`**, for any
  relations satisfying `L.EncSem`;
* `appF`, `L.sat_appF`, `slexF`, `L.sat_slexF`: the formulas of the concatenation and of the
  shortlex order, with their meaning in a stage.

Counterpart: Paulson, Isabelle/ZF `Formula.thy`; Devlin, *Constructibility*, II.3 (the order of
`<_L` on formulas).
-/

namespace Constructible.Hierarchy

universe u v

theorem lex_iff_exists {α : Type v} (r : α → α → Prop) :
    ∀ l l' : List α, Lex r l l' ↔ ∃ k : Nat, (∀ i : Nat, i < k → l[i]? = l'[i]?) ∧
      ∃ a b, l[k]? = some a ∧ l'[k]? = some b ∧ r a b := by
  intro l
  induction l with
  | nil =>
    intro l'
    constructor
    · intro h
      exact absurd h (by cases l' <;> simp [Lex])
    · rintro ⟨k, _, a, b, ha, _⟩
      simp at ha
  | cons a as ih =>
    intro l'
    cases l' with
    | nil =>
      constructor
      · intro h
        exact absurd h (lex_nil_right r _)
      · rintro ⟨k, _, a', b, _, hb, _⟩
        simp at hb
    | cons b bs =>
      rw [lex_cons_cons]
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), a, b, rfl, rfl, h⟩
        · obtain ⟨k, hk, a', b', ha', hb', hr⟩ := (ih bs).1 h
          refine ⟨k + 1, fun i hi => ?_, a', b', ha', hb', hr⟩
          cases i with
          | zero => rfl
          | succ i => exact hk i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨k, hk, a', b', ha', hb', hr⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hb'
          subst ha' hb'
          exact Or.inl hr
        | succ k =>
          have h0 := hk 0 (Nat.succ_pos k)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
          subst h0
          exact Or.inr ⟨rfl, (ih bs).2 ⟨k, fun i hi => hk (i + 1) (Nat.succ_lt_succ hi),
            a', b', ha', hb', hr⟩⟩

/-- Over `[A, s₁, s₂, s, n₁]`: `L.AppSem A s₁ s₂ s n₁`. -/
def appF : Form :=
  .and (Form.ball 3 (.ex (.ex (Form.fPair 2 1 0))))
    (.all (.all (.iff (L.fRel 5 1 0) (.or (.and (L.fRel 3 1 0) (.mem 1 6))
      (.ex (.ex (.ex (.ex (.and (L.fRel 8 3 4) (.and (Form.fPair 1 10 3)
        (.and (Form.fPair 0 1 2) (.and (.mem 0 6) (.eq 5 2)))))))))))))

/-- Over `[s, t, n, m]`: `L.SLexSem s t n m`. -/
def slexF : Form :=
  .or (.mem 2 3) (.and (.eq 2 3) (Form.bex 2 (.and
    (Form.ball 0 (.all (.iff (L.fRel 3 1 0) (L.fRel 4 1 0))))
    (.ex (.ex (.and (L.fRel 3 2 1) (.and (L.fRel 4 2 0) (.mem 1 0))))))))

/-- Over `[s, t, n, m, R]`: `L.SLexRel R s t n m`. -/
def slexRelF : Form :=
  .or (.mem 2 3) (.and (.eq 2 3) (Form.bex 2 (.and
    (Form.ball 0 (.all (.iff (L.fRel 3 1 0) (L.fRel 4 1 0))))
    (.ex (.ex (.and (L.fRel 3 2 1) (.and (L.fRel 4 2 0) (L.fRel 7 1 0))))))))

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- The shortlex order of the lists coded by `s` and `t` (of lengths `n`, `m`). -/
def SLexSem (s t n m : L o) : Prop :=
  mem o n m ∨ (n = m ∧ ∃ k, mem o k n ∧ (∀ i, mem o i k → ∀ x, Rel o s i x ↔ Rel o t i x) ∧
    ∃ x y, Rel o s k x ∧ Rel o t k y ∧ mem o x y)

include em noLast in
/-- **On codes of lists of numerals, `SLexSem` is the shortlex order.** -/
theorem slexSem_iff {s t : L o} {l l' : List Nat} (hs : IsValCode S s (l.map (numeral S)))
    (ht : IsValCode S t (l'.map (numeral S))) :
    SLexSem s t (numeral S l.length) (numeral S l'.length) ↔ SLex (· < ·) l l' := by
  have relS : ∀ {u : L o} {v : List Nat}, IsValCode S u (v.map (numeral S)) → ∀ i x,
      Rel o u (numeral S i) x ↔ ∃ a, v[i]? = some a ∧ x = numeral S a := by
    intro u v hu i x
    rw [rel_valCode em noLast S hu i x, List.getElem?_map]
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
  -- the first components of a valuation code are numerals
  have fstNum : ∀ {u : L o} {v : List Nat}, IsValCode S u (v.map (numeral S)) → ∀ k x,
      Rel o u k x → ∃ i, k = numeral S i := by
    intro u v hu k x ⟨p, hp, hpair⟩
    obtain ⟨i, y, _, hpiy⟩ := (hu p).1 hp
    exact ⟨i, (pair_inj o em noLast hpair hpiy).1⟩
  have memN : ∀ a b, mem o (numeral S a) (numeral S b) ↔ a < b := by
    intro a b
    rw [mem_numeral S em]
    exact ⟨fun ⟨i, hi, h⟩ => numeral_injective S em h ▸ hi, fun h => ⟨a, h, rfl⟩⟩
  unfold SLexSem SLex
  rw [memN, lex_iff_exists]
  refine or_congr Iff.rfl ⟨fun ⟨hnm, k, hk, heq, x, y, hx, hy, hxy⟩ => ?_, fun ⟨hlen, k, heq, a, b,
    ha, hb, hab⟩ => ?_⟩
  · have hlen := numeral_injective S em hnm
    obtain ⟨k', rfl⟩ : ∃ k', k = numeral S k' := by
      obtain ⟨i, _, rfl⟩ := (mem_numeral S em _ _).1 hk
      exact ⟨i, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (relS hs k' x).1 hx
    obtain ⟨b, hb, rfl⟩ := (relS ht k' y).1 hy
    refine ⟨hlen, k', fun i hi => ?_, a, b, ha, hb, (memN a b).1 hxy⟩
    have hil : i < l.length := Nat.lt_trans hi ((memN _ _).1 hk)
    have hil' : i < l'.length := hlen ▸ hil
    obtain ⟨c, hc⟩ : ∃ c, l[i]? = some c := ⟨l[i], List.getElem?_eq_getElem hil⟩
    have h1 := (heq (numeral S i) ((memN _ _).2 hi) (numeral S c)).1 ((relS hs i _).2 ⟨c, hc, rfl⟩)
    obtain ⟨c', hc', hcc⟩ := (relS ht i _).1 h1
    rw [hc, hc', numeral_injective S em hcc]
  · have hkl : k < l.length := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨by rw [hlen], numeral S k, (memN _ _).2 hkl, fun i hi x => ?_, numeral S a, numeral S b,
      (relS hs k _).2 ⟨a, ha, rfl⟩, (relS ht k _).2 ⟨b, hb, rfl⟩, (memN a b).2 hab⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = numeral S i' := by
      obtain ⟨j, _, rfl⟩ := (mem_numeral S em _ _).1 hi
      exact ⟨j, rfl⟩
    rw [relS hs i' x, relS ht i' x, heq i' ((memN _ _).1 hi)]

include em noLast in
/-- **The order of formulas inside `L W`**: for relations satisfying `EncSem`, `Form.lt φ ψ` iff
the coded Polish codes of the codes of `φ` and `ψ` are in `SLexSem`. -/
theorem formLt_iff {A h h' : L o} (hA : IsAddSet S A) (he : EncSem S A h) (he' : EncSem S A h')
    {φ ψ : Form} {c d s t : L o} (hc : IsCode S c φ) (hd : IsCode S d ψ) (hs : Rel o h c s)
    (ht : Rel o h' d t) :
    Form.lt φ ψ ↔ SLexSem s t (numeral S φ.enc.length) (numeral S ψ.enc.length) :=
  (slexSem_iff em noLast S (encSem_sound em noLast S hA he φ c s hc hs)
    (encSem_sound em noLast S hA he' ψ d t hd ht)).symm

include em noLast in
/-- **The formula of the concatenation**: in a stage `L_δ` containing its parameters, `appF`
means `L.AppSem`. -/
theorem sat_appF {δ : W} (A s₁ s₂ s n₁ : L o) (hctx : ∀ x ∈ [A, s₁, s₂, s, n₁], stageLt o δ x) :
    SatR (stageLt o δ) (mem o) Eq appF [A, s₁, s₂, s, n₁] ↔ AppSem A s₁ s₂ s n₁ := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have hD : ∀ x, x = A ∨ x = s₁ ∨ x = s₂ ∨ x = s ∨ x = n₁ → stageLt o δ x := by
    intro x hx
    apply hctx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  -- the components of a pair in a member of the domain
  have pairD : ∀ {p a b : L o}, stageLt o δ p → IsPair o p a b → stageLt o δ a ∧ stageLt o δ b := by
    intro p a b hp hpair
    obtain ⟨sg, hsg⟩ := exists_single o em noLast a
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg a (htr p sg hp hsp) ((hsg a).2 rfl), htr u b (htr p u hp hu) hbu⟩
  have relD : ∀ {g a b : L o}, stageLt o δ g → Rel o g a b → stageLt o δ a ∧ stageLt o δ b :=
    fun hg ⟨p, hp, hpair⟩ => pairD (htr _ p hg hp) hpair
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o δ x → (∀ y ∈ l, stageLt o δ y) →
      ∀ y ∈ x :: l, stageLt o δ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  have hrel : ∀ (l : List (L o)) (ig ia ib : Nat) (g a b : L o), (∀ x ∈ l, stageLt o δ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (stageLt o δ) (mem o) Eq (L.fRel ig ia ib) l ↔ Rel o g a b) := by
    intro l ig ia ib g a b hl h1 h2 h3
    rw [SatR_delta0_absolute _ (mem o) htr (L.delta0_fRel ig ia ib) l hl, sat_fRel o em noLast h1 h2 h3]
  have hpairF : ∀ (l : List (L o)) (ip ia ib : Nat) (p a b : L o), (∀ x ∈ l, stageLt o δ x) →
      l[ip]? = some p → l[ia]? = some a → l[ib]? = some b →
      (SatR (stageLt o δ) (mem o) Eq (Form.fPair ip ia ib) l ↔ IsPair o p a b) := by
    intro l ip ia ib p a b hl h1 h2 h3
    rw [SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair ip ia ib) l hl,
      sat_fPair o em noLast h1 h2 h3]
  have hsD := hD s (by simp)
  have hAD := hD A (by simp)
  rw [appF, SatR_and]
  refine and_congr ?_ ?_
  · rw [SatR_ball em (y := s) rfl, dball_iff htr hsD]
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    have hpD := htr s p hsD hp
    simp only [SatR_ex]
    constructor
    · rintro ⟨k, hk, x, hx, h⟩
      exact ⟨k, x, (hpairF _ 2 1 0 p k x (cons_ok x _ hx (cons_ok k _ hk (cons_ok p _ hpD hctx)))
        rfl rfl rfl).1 h⟩
    · rintro ⟨k, x, hkx⟩
      obtain ⟨hk, hx⟩ := pairD hpD hkx
      exact ⟨k, hk, x, hx, (hpairF _ 2 1 0 p k x
        (cons_ok x _ hx (cons_ok k _ hk (cons_ok p _ hpD hctx))) rfl rfl rfl).2 hkx⟩
  · have hs₁D := hD s₁ (by simp)
    have hs₂D := hD s₂ (by simp)
    have hn₁D := hD n₁ (by simp)
    -- the matrix at `k, x` in the domain
    have point : ∀ k x, stageLt o δ k → stageLt o δ x →
        (SatR (stageLt o δ) (mem o) Eq (.iff (L.fRel 5 1 0) (.or (.and (L.fRel 3 1 0) (.mem 1 6))
          (.ex (.ex (.ex (.ex (.and (L.fRel 8 3 4) (.and (Form.fPair 1 10 3)
            (.and (Form.fPair 0 1 2) (.and (.mem 0 6) (.eq 5 2)))))))))))
          (x :: k :: [A, s₁, s₂, s, n₁]) ↔
        (Rel o s k x ↔ (Rel o s₁ k x ∧ mem o k n₁) ∨
          ∃ j r q p, Rel o s₂ j x ∧ IsPair o q n₁ j ∧ IsPair o p q r ∧ mem o p A ∧ k = r)) := by
      intro k x hk hx
      have h7 := cons_ok x _ hx (cons_ok k _ hk hctx)
      rw [SatR_iff em, hrel _ 5 1 0 s k x h7 rfl rfl rfl, SatR_or em, SatR_and,
        hrel _ 3 1 0 s₁ k x h7 rfl rfl rfl, SatR_mem_at rfl rfl]
      refine iff_congr Iff.rfl (or_congr Iff.rfl ?_)
      simp only [SatR_ex, SatR_and]
      constructor
      · rintro ⟨j, hj, r, hr, q, hq, p, hp, h1, h2, h3, h4, h5⟩
        have h11 := cons_ok p _ hp (cons_ok q _ hq (cons_ok r _ hr (cons_ok j _ hj h7)))
        rw [hrel _ 8 3 4 s₂ j x h11 rfl rfl rfl] at h1
        rw [hpairF _ 1 10 3 q n₁ j h11 rfl rfl rfl] at h2
        rw [hpairF _ 0 1 2 p q r h11 rfl rfl rfl] at h3
        rw [SatR_mem_at rfl rfl] at h4
        rw [SatR_eq_at rfl rfl] at h5
        exact ⟨j, r, q, p, h1, h2, h3, h4, h5⟩
      · rintro ⟨j, r, q, p, h1, h2, h3, h4, h5⟩
        have hj := (relD hs₂D h1).1
        have hp := htr A p hAD h4
        obtain ⟨hq, hr⟩ := pairD hp h3
        have h11 := cons_ok p _ hp (cons_ok q _ hq (cons_ok r _ hr (cons_ok j _ hj h7)))
        refine ⟨j, hj, r, hr, q, hq, p, hp, ?_, ?_, ?_, ?_, ?_⟩
        · exact (hrel _ 8 3 4 s₂ j x h11 rfl rfl rfl).2 h1
        · exact (hpairF _ 1 10 3 q n₁ j h11 rfl rfl rfl).2 h2
        · exact (hpairF _ 0 1 2 p q r h11 rfl rfl rfl).2 h3
        · exact (SatR_mem_at rfl rfl).2 h4
        · exact (SatR_eq_at rfl rfl).2 h5
    rw [SatR_all em]
    constructor
    · intro h k x
      -- both sides force `k, x` into the domain
      have inD : (Rel o s k x ∨ (Rel o s₁ k x ∧ mem o k n₁) ∨
          ∃ j r q p, Rel o s₂ j x ∧ IsPair o q n₁ j ∧ IsPair o p q r ∧ mem o p A ∧ k = r) →
          stageLt o δ k ∧ stageLt o δ x := by
        rintro (hr | ⟨hr, _⟩ | ⟨j, r, q, p, h1, _, h3, h4, rfl⟩)
        · exact relD hsD hr
        · exact relD hs₁D hr
        · have hp := htr A p hAD h4
          exact ⟨(pairD hp h3).2, (relD hs₂D h1).2⟩
      constructor
      · intro hr
        obtain ⟨hk, hx⟩ := inD (Or.inl hr)
        have := (SatR_all em _ _).1 (h k hk) x hx
        exact ((point k x hk hx).1 this).1 hr
      · intro hR
        obtain ⟨hk, hx⟩ := inD (Or.inr hR)
        have := (SatR_all em _ _).1 (h k hk) x hx
        exact ((point k x hk hx).1 this).2 hR
    · intro h k hk
      rw [SatR_all em]
      intro x hx
      exact (point k x hk hx).2 (h k x)

include em noLast in
/-- **The formula of the shortlex order of coded lists**: in a stage containing the parameters,
`slexF` means `L.SLexSem`. -/
theorem sat_slexF {δ : W} (s t n m : L o) (hctx : ∀ x ∈ [s, t, n, m], stageLt o δ x) :
    SatR (stageLt o δ) (mem o) Eq slexF [s, t, n, m] ↔ SLexSem s t n m := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have relD : ∀ {g a b : L o}, stageLt o δ g → Rel o g a b → stageLt o δ a ∧ stageLt o δ b := by
    intro g a b hg ⟨p, hp, hpair⟩
    have hpD := htr g p hg hp
    obtain ⟨sg, hsg⟩ := exists_single o em noLast a
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg a (htr p sg hpD hsp) ((hsg a).2 rfl), htr u b (htr p u hpD hu) hbu⟩
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o δ x → (∀ y ∈ l, stageLt o δ y) →
      ∀ y ∈ x :: l, stageLt o δ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  have hrel : ∀ (l : List (L o)) (ig ia ib : Nat) (g a b : L o), (∀ x ∈ l, stageLt o δ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (stageLt o δ) (mem o) Eq (L.fRel ig ia ib) l ↔ Rel o g a b) := by
    intro l ig ia ib g a b hl h1 h2 h3
    rw [SatR_delta0_absolute _ (mem o) htr (L.delta0_fRel ig ia ib) l hl, sat_fRel o em noLast h1 h2 h3]
  have hsD : stageLt o δ s := hctx s (by simp)
  have htD : stageLt o δ t := hctx t (by simp)
  have hnD : stageLt o δ n := hctx n (by simp)
  rw [slexF, SatR_or em, SatR_mem_at rfl rfl, SatR_and, SatR_eq_at rfl rfl,
    SatR_bex (y := n) rfl]
  refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨k, hk, hkn, h⟩ => ?_, fun ⟨k, hkn, heq, x, y,
    hx, hy, hxy⟩ => ?_⟩)
  · have h5 := cons_ok k _ hk hctx
    rw [SatR_and, SatR_ball em (y := k) rfl] at h
    obtain ⟨h1, h2⟩ := h
    simp only [SatR_ex, SatR_and] at h2
    obtain ⟨x, hx, y, hy, hsx, hty, hxy⟩ := h2
    have h7 := cons_ok y _ hy (cons_ok x _ hx h5)
    refine ⟨k, hkn, fun i hik x' => ?_, x, y, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).1 hsx,
      (hrel _ 4 2 0 t k y h7 rfl rfl rfl).1 hty, (SatR_mem_at rfl rfl).1 hxy⟩
    have hiD := htr k i hk hik
    have h6 := cons_ok i _ hiD h5
    have hall := (SatR_all em _ _).1 (h1 i hiD hik)
    constructor
    · intro hr
      have hx'D := (relD hsD hr).2
      have h := (SatR_iff em _ _ _).1 (hall x' hx'D)
      rw [hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
        hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl] at h
      exact h.1 hr
    · intro hr
      have hx'D := (relD htD hr).2
      have h := (SatR_iff em _ _ _).1 (hall x' hx'D)
      rw [hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
        hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl] at h
      exact h.2 hr
  · have hk := htr n k hnD hkn
    have h5 := cons_ok k _ hk hctx
    refine ⟨k, hk, hkn, ?_⟩
    rw [SatR_and, SatR_ball em (y := k) rfl]
    refine ⟨fun i hiD hik => ?_, ?_⟩
    · have h6 := cons_ok i _ hiD h5
      rw [SatR_all em]
      intro x' hx'D
      rw [SatR_iff em, hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
        hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl]
      exact heq i hik x'
    · simp only [SatR_ex, SatR_and]
      have hxD := (relD hsD hx).2
      have hyD := (relD htD hy).2
      have h7 := cons_ok y _ hyD (cons_ok x _ hxD h5)
      exact ⟨x, hxD, y, hyD, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).2 hx,
        (hrel _ 4 2 0 t k y h7 rfl rfl rfl).2 hy, (SatR_mem_at rfl rfl).2 hxy⟩

/-- The shortlex order of the lists coded by `s` and `t` (of lengths `n`, `m`), the entries
compared by the relation `R` (a set of pairs). -/
def SLexRel (R s t n m : L o) : Prop :=
  mem o n m ∨ (n = m ∧ ∃ k, mem o k n ∧ (∀ i, mem o i k → ∀ x, Rel o s i x ↔ Rel o t i x) ∧
    ∃ x y, Rel o s k x ∧ Rel o t k y ∧ Rel o R x y)

include em noLast in
/-- **On valuation codes, `SLexRel R` is the shortlex order by the relation `R`.** -/
theorem slexRel_iff {R s t : L o} {l l' : List (L o)} (hs : IsValCode S s l)
    (ht : IsValCode S t l') :
    SLexRel R s t (numeral S l.length) (numeral S l'.length) ↔ SLex (Rel o R) l l' := by
  have memN : ∀ a b, mem o (numeral S a) (numeral S b) ↔ a < b := by
    intro a b
    rw [mem_numeral S em]
    exact ⟨fun ⟨i, hi, h⟩ => numeral_injective S em h ▸ hi, fun h => ⟨a, h, rfl⟩⟩
  unfold SLexRel SLex
  rw [memN, lex_iff_exists]
  refine or_congr Iff.rfl ⟨fun ⟨hnm, k, hk, heq, x, y, hx, hy, hxy⟩ => ?_, fun ⟨hlen, k, heq, a, b,
    ha, hb, hab⟩ => ?_⟩
  · have hlen := numeral_injective S em hnm
    obtain ⟨k', rfl⟩ : ∃ k', k = numeral S k' := by
      obtain ⟨i, _, rfl⟩ := (mem_numeral S em _ _).1 hk
      exact ⟨i, rfl⟩
    refine ⟨hlen, k', fun i hi => ?_, x, y, (rel_valCode em noLast S hs k' x).1 hx,
      (rel_valCode em noLast S ht k' y).1 hy, hxy⟩
    have hil : i < l.length := Nat.lt_trans hi ((memN _ _).1 hk)
    obtain ⟨c, hc⟩ : ∃ c, l[i]? = some c := ⟨l[i], List.getElem?_eq_getElem hil⟩
    have h1 := (heq (numeral S i) ((memN _ _).2 hi) c).1 ((rel_valCode em noLast S hs i c).2 hc)
    rw [hc, (rel_valCode em noLast S ht i c).1 h1]
  · have hkl : k < l.length := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨by rw [hlen], numeral S k, (memN _ _).2 hkl, fun i hi x => ?_, a, b,
      (rel_valCode em noLast S hs k a).2 ha, (rel_valCode em noLast S ht k b).2 hb, hab⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = numeral S i' := by
      obtain ⟨j, _, rfl⟩ := (mem_numeral S em _ _).1 hi
      exact ⟨j, rfl⟩
    rw [rel_valCode em noLast S hs i' x, rel_valCode em noLast S ht i' x, heq i' ((memN _ _).1 hi)]

include em noLast in
/-- **The formula of the shortlex order of coded lists by a relation**: in a stage containing
the parameters, `slexRelF` means `L.SLexRel`. -/
theorem sat_slexRelF {δ : W} (s t n m R : L o) (hctx : ∀ x ∈ [s, t, n, m, R], stageLt o δ x) :
    SatR (stageLt o δ) (mem o) Eq slexRelF [s, t, n, m, R] ↔ SLexRel R s t n m := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have relD : ∀ {g a b : L o}, stageLt o δ g → Rel o g a b → stageLt o δ a ∧ stageLt o δ b := by
    intro g a b hg ⟨p, hp, hpair⟩
    have hpD := htr g p hg hp
    obtain ⟨sg, hsg⟩ := exists_single o em noLast a
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg a (htr p sg hpD hsp) ((hsg a).2 rfl), htr u b (htr p u hpD hu) hbu⟩
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o δ x → (∀ y ∈ l, stageLt o δ y) →
      ∀ y ∈ x :: l, stageLt o δ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  have hrel : ∀ (l : List (L o)) (ig ia ib : Nat) (g a b : L o), (∀ x ∈ l, stageLt o δ x) →
      l[ig]? = some g → l[ia]? = some a → l[ib]? = some b →
      (SatR (stageLt o δ) (mem o) Eq (L.fRel ig ia ib) l ↔ Rel o g a b) := by
    intro l ig ia ib g a b hl h1 h2 h3
    rw [SatR_delta0_absolute _ (mem o) htr (L.delta0_fRel ig ia ib) l hl, sat_fRel o em noLast h1 h2 h3]
  have hsD : stageLt o δ s := hctx s (by simp)
  have htD : stageLt o δ t := hctx t (by simp)
  have hnD : stageLt o δ n := hctx n (by simp)
  rw [slexRelF, SatR_or em, SatR_mem_at rfl rfl, SatR_and, SatR_eq_at rfl rfl,
    SatR_bex (y := n) rfl]
  refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨k, hk, hkn, h⟩ => ?_, fun ⟨k, hkn, heq, x, y,
    hx, hy, hxy⟩ => ?_⟩)
  · have h5 := cons_ok k _ hk hctx
    rw [SatR_and, SatR_ball em (y := k) rfl] at h
    obtain ⟨h1, h2⟩ := h
    simp only [SatR_ex, SatR_and] at h2
    obtain ⟨x, hx, y, hy, hsx, hty, hxy⟩ := h2
    have h7 := cons_ok y _ hy (cons_ok x _ hx h5)
    refine ⟨k, hkn, fun i hik x' => ?_, x, y, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).1 hsx,
      (hrel _ 4 2 0 t k y h7 rfl rfl rfl).1 hty, (hrel _ 7 1 0 R x y h7 rfl rfl rfl).1 hxy⟩
    have hiD := htr k i hk hik
    have h6 := cons_ok i _ hiD h5
    have hall := (SatR_all em _ _).1 (h1 i hiD hik)
    constructor
    · intro hr
      have hx'D := (relD hsD hr).2
      have h := (SatR_iff em _ _ _).1 (hall x' hx'D)
      rw [hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
        hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl] at h
      exact h.1 hr
    · intro hr
      have hx'D := (relD htD hr).2
      have h := (SatR_iff em _ _ _).1 (hall x' hx'D)
      rw [hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
        hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl] at h
      exact h.2 hr
  · have hk := htr n k hnD hkn
    have h5 := cons_ok k _ hk hctx
    refine ⟨k, hk, hkn, ?_⟩
    rw [SatR_and, SatR_ball em (y := k) rfl]
    refine ⟨fun i hiD hik => ?_, ?_⟩
    · have h6 := cons_ok i _ hiD h5
      rw [SatR_all em]
      intro x' hx'D
      rw [SatR_iff em, hrel _ 3 1 0 s i x' (cons_ok x' _ hx'D h6) rfl rfl rfl,
        hrel _ 4 1 0 t i x' (cons_ok x' _ hx'D h6) rfl rfl rfl]
      exact heq i hik x'
    · simp only [SatR_ex, SatR_and]
      have hxD := (relD hsD hx).2
      have hyD := (relD htD hy).2
      have h7 := cons_ok y _ hyD (cons_ok x _ hxD h5)
      exact ⟨x, hxD, y, hyD, (hrel _ 3 2 1 s k x h7 rfl rfl rfl).2 hx,
        (hrel _ 4 2 0 t k y h7 rfl rfl rfl).2 hy, (hrel _ 7 1 0 R x y h7 rfl rfl rfl).2 hxy⟩

end L

end Constructible.Hierarchy
