/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeOrder

/-!
# The formula of the Polish-code relation

* `val3F`, `L.sat_val3F`: "`s` codes the three-element list `[a, b, c]`";
* `L.EncSemD D A h`: `L.EncSem` with the existential witnesses of the clauses in the domain `D`; it
  implies `L.EncSem A h` (`L.encSemD_encSem`);
* `encF`, `L.sat_encF`: **the formula of `EncSemD`** and its meaning in a stage containing the
  parameters;
* `L.encSemD_complete`: a limit stage above `ω` contains, for every code of a formula, a relation
  satisfying `L.EncSemD` that is defined at this code.

Counterpart: Paulson, Isabelle/ZF `Rec_Separation.thy` (the formulas of recursively defined
relations on formulas).
-/

namespace Constructible.Hierarchy

universe u

/-- `v_is` codes `[v_ia, v_ib, v_ic]`, the numerals `0, 1, 2` at `i0, i1, i2`. -/
def val3F (is ia ib ic i0 i1 i2 : Nat) : Form :=
  .and (Form.ball is (.or (Form.fPair 0 (i0 + 1) (ia + 1)) (.or (Form.fPair 0 (i1 + 1) (ib + 1))
    (Form.fPair 0 (i2 + 1) (ic + 1)))))
    (.and (Form.bex is (Form.fPair 0 (i0 + 1) (ia + 1)))
      (.and (Form.bex is (Form.fPair 0 (i1 + 1) (ib + 1))) (Form.bex is (Form.fPair 0 (i2 + 1) (ic + 1)))))

theorem delta0_val3F (is ia ib ic i0 i1 i2 : Nat) : Form.Delta0 (val3F is ia ib ic i0 i1 i2) :=
  .and (Form.delta0_ball (Form.delta0_or (Form.delta0_fPair _ _ _)
    (Form.delta0_or (Form.delta0_fPair _ _ _) (Form.delta0_fPair _ _ _))))
    (.and (Form.delta0_bex (Form.delta0_fPair _ _ _)) (.and (Form.delta0_bex (Form.delta0_fPair _ _ _))
      (Form.delta0_bex (Form.delta0_fPair _ _ _))))

/-- `consF` at `[s, n₂, s', ω, ω, 0]` under `[s', d, s, c, h, A, ω, 0 … 4]`. -/
def renC2 : Nat → Nat
  | 0 => 2 | 1 => 9 | 2 => 0 | 3 => 6 | 4 => 6 | 5 => 7 | j + 6 => j + 6

/-- `consF` at `[s, n₄, s', ω, ω, 0]` under `[s', d, s, c, h, A, ω, 0 … 4]`. -/
def renC4 : Nat → Nat
  | 0 => 2 | 1 => 11 | 2 => 0 | 3 => 6 | 4 => 6 | 5 => 7 | j + 6 => j + 6

/-- `appF` at `[A, s₁, s₂, s₁₂, n₁]` under `[n₁, s₁₂, s₂, s₁, d₂, d₁, q, s, c, h, A, ω, 0 … 4]`. -/
def renA3 : Nat → Nat
  | 0 => 10 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 0 | j + 5 => j + 5

/-- `consF` at `[s, n₃, s₁₂, ω, ω, 0]` under `[n₁, s₁₂, s₂, s₁, d₂, d₁, q, s, c, h, A, ω, 0 … 4]`. -/
def renC3 : Nat → Nat
  | 0 => 7 | 1 => 15 | 2 => 1 | 3 => 11 | 4 => 11 | 5 => 12 | j + 6 => j + 6

/-- The atomic clause over `[h, A, ω, 0 … 4]`, with the tag at the index `it` under the five quantifiers. -/
def encAtomF (it : Nat) : Form :=
  .all (.all (.all (.all (.all (.imp (L.fRel 5 4 3) (.imp (Form.fPair 4 it 2)
    (.imp (Form.fPair 2 1 0) (val3F 3 it 1 0 8 9 10))))))))

/-- The unary clause over `[h, A, ω, 0 … 4]`, with the tag at the index `it` under the three universal quantifiers
and the renaming `r` of `consF`. -/
def encUnF (it : Nat) (r : Nat → Nat) : Form :=
  .all (.all (.all (.imp (L.fRel 3 2 1) (.imp (Form.fPair 2 it 0)
    (.ex (.and (L.fRel 4 1 0) (Form.rename r L.consF)))))))

/-- The clause of `∧`, over `[h, A, ω, 0 … 4]`. -/
def encAndF : Form :=
  .all (.all (.all (.all (.all (.imp (L.fRel 5 4 3) (.imp (Form.fPair 4 11 2)
    (.imp (Form.fPair 2 1 0) (.ex (.ex (.ex (.ex (.and (L.fRel 9 5 3) (.and (L.fRel 9 4 2)
      (.and (.all (.iff (.mem 0 1) (.ex (L.fRel 5 1 0))))
        (.and (Form.rename renA3 appF) (Form.rename renC3 L.consF))))))))))))))))

/-- **The formula of `EncSemD`** over `[h, A, ω, 0 … 4]`. -/
def encF : Form :=
  .and (encAtomF 8) (.and (encAtomF 9) (.and (encUnF 8 renC2) (.and (encUnF 10 renC4) encAndF)))

theorem appF_vlt : Form.vlt 5 appF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em noLast in
/-- The meaning of `val3F`. -/
theorem sat_val3F {is ia ib ic i0 i1 i2 : Nat} {l : List (L o)} {s a b c : L o}
    (hs : l[is]? = some s) (ha : l[ia]? = some a) (hb : l[ib]? = some b) (hc : l[ic]? = some c)
    (h0 : l[i0]? = some (numeral S 0)) (h1 : l[i1]? = some (numeral S 1))
    (h2 : l[i2]? = some (numeral S 2)) :
    SatR (fun _ => True) (mem o) Eq (val3F is ia ib ic i0 i1 i2) l ↔ IsValCode S s [a, b, c] := by
  have P : ∀ (p : L o) (ii ix : Nat) (n x : L o), l[ii]? = some n → l[ix]? = some x →
      (SatR (fun _ => True) (mem o) Eq (Form.fPair 0 (ii + 1) (ix + 1)) (p :: l) ↔
        IsPair o p n x) := fun p ii ix n x hn hx =>
    sat_fPair o em noLast rfl (by simpa using hn) (by simpa using hx)
  rw [val3F, SatR_and, SatR_and, SatR_and, SatR_ball em (y := s) hs, SatR_bex (y := s) hs,
    SatR_bex (y := s) hs, SatR_bex (y := s) hs]
  simp only [true_implies, true_and, SatR_or em, P _ _ _ _ _ h0 ha, P _ _ _ _ _ h1 hb,
    P _ _ _ _ _ h2 hc]
  constructor
  · rintro ⟨hall, ⟨p₀, hp₀, hp₀'⟩, ⟨p₁, hp₁, hp₁'⟩, ⟨p₂, hp₂, hp₂'⟩⟩ p
    constructor
    · intro hp
      rcases hall p hp with h | h | h
      · exact ⟨0, a, rfl, h⟩
      · exact ⟨1, b, rfl, h⟩
      · exact ⟨2, c, rfl, h⟩
    · rintro ⟨i, x, hx, hpx⟩
      match i, hx with
      | 0, hx =>
        cases hx
        exact (pair_unique hp₀' hpx) ▸ hp₀
      | 1, hx =>
        cases hx
        exact (pair_unique hp₁' hpx) ▸ hp₁
      | 2, hx =>
        cases hx
        exact (pair_unique hp₂' hpx) ▸ hp₂
  · intro hv
    have get : ∀ (i : Nat) (x : L o), [a, b, c][i]? = some x → ∃ p, mem o p s ∧ IsPair o p (numeral S i) x :=
      fun i x hx => by
        obtain ⟨p, hp⟩ := exists_pair o em noLast (numeral S i) x
        exact ⟨p, (hv p).2 ⟨i, x, hx, hp⟩, hp⟩
    refine ⟨fun p hp => ?_, get 0 a rfl, get 1 b rfl, get 2 c rfl⟩
    obtain ⟨i, x, hx, hpx⟩ := (hv p).1 hp
    match i, hx with
    | 0, hx => cases hx; exact Or.inl hpx
    | 1, hx => cases hx; exact Or.inr (Or.inl hpx)
    | 2, hx => cases hx; exact Or.inr (Or.inr hpx)

/-- `EncSem` with the existential witnesses of its clauses in the domain `D`. -/
def EncSemD (D : L o → Prop) (A h : L o) : Prop :=
  (∀ c s q i j, Rel o h c s → IsPair o c (numeral S 0) q → IsPair o q i j →
      IsValCode S s [numeral S 0, i, j]) ∧
    (∀ c s q i j, Rel o h c s → IsPair o c (numeral S 1) q → IsPair o q i j →
      IsValCode S s [numeral S 1, i, j]) ∧
    (∀ c s d, Rel o h c s → IsPair o c (numeral S 2) d →
      ∃ s', D s' ∧ Rel o h d s' ∧ ConsSem s (numeral S 2) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ c s d, Rel o h c s → IsPair o c (numeral S 4) d →
      ∃ s', D s' ∧ Rel o h d s' ∧ ConsSem s (numeral S 4) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ c s q d₁ d₂, Rel o h c s → IsPair o c (numeral S 3) q → IsPair o q d₁ d₂ →
      ∃ s₁ s₂ s₁₂ n₁, D s₁ ∧ D s₂ ∧ D s₁₂ ∧ D n₁ ∧ Rel o h d₁ s₁ ∧ Rel o h d₂ s₂ ∧
        (∀ k, mem o k n₁ ↔ ∃ x, Rel o s₁ k x) ∧ AppSem A s₁ s₂ s₁₂ n₁ ∧
        ConsSem s (numeral S 3) s₁₂ (omega S) (omega S) (numeral S 0))

theorem encSemD_encSem {D : L o → Prop} {A h : L o} (he : EncSemD S D A h) : EncSem S A h := by
  obtain ⟨h0, h1, h2, h4, h3⟩ := he
  refine ⟨h0, h1, fun c s d hr hd => ?_, fun c s d hr hd => ?_,
    fun c s q d₁ d₂ hr hq hd => ?_⟩
  · obtain ⟨s', _, h', hc⟩ := h2 c s d hr hd
    exact ⟨s', h', hc⟩
  · obtain ⟨s', _, h', hc⟩ := h4 c s d hr hd
    exact ⟨s', h', hc⟩
  · obtain ⟨s₁, s₂, s₁₂, n₁, _, _, _, _, r1, r2, hn, ha, hc⟩ := h3 c s q d₁ d₂ hr hq hd
    exact ⟨s₁, s₂, s₁₂, n₁, r1, r2, hn, ha, hc⟩

section Sat

variable {δ : W} (h A : L o)
  (hctx : ∀ x ∈ [h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4],
    stageLt o δ x)

include em noLast hctx in
/-- **The formula of the Polish-code relation**: in a stage containing the parameters, `encF`
means `L.EncSemD`. -/
theorem sat_encF :
    SatR (stageLt o δ) (mem o) Eq encF [h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3,
      numeral S 4] ↔ EncSemD S (stageLt o δ) A h := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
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
  have hhD : stageLt o δ h := hctx h (by simp)
  have hAD : stageLt o δ A := hctx A (by simp)
  -- `consF` read through a renaming
  have hcons : ∀ (l : List (L o)) (r : Nat → Nat) (s' x s ω M n₀ : L o), (∀ y ∈ l, stageLt o δ y) →
      (∀ i, i < 6 → l[r i]? = [s', x, s, ω, M, n₀][i]?) →
      (SatR (stageLt o δ) (mem o) Eq (Form.rename r L.consF) l ↔ ConsSem s' x s ω M n₀) := by
    intro l r s' x s ω M n₀ hl hr
    rw [SatR_delta0_absolute _ (mem o) htr (Form.delta0_rename delta0_consF r) l hl,
      SatR_rename_lt L.consF 6 r [s', x, s, ω, M, n₀] l consF_vlt hr, sat_consF em noLast]
  rw [encF, SatR_and, SatR_and, SatR_and, SatR_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [encAtomF]
    simp only [SatR_all em]
    have key : ∀ c s q i j, stageLt o δ c → stageLt o δ s → stageLt o δ q → stageLt o δ i →
        stageLt o δ j →
        (SatR (stageLt o δ) (mem o) Eq (.imp (L.fRel 5 4 3) (.imp (Form.fPair 4 8 2)
          (.imp (Form.fPair 2 1 0) (val3F 3 8 1 0 8 9 10))))
          [j, i, q, s, c, h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4] ↔
        (Rel o h c s → IsPair o c (numeral S 0) q → IsPair o q i j →
          IsValCode S s [numeral S 0, i, j])) := by
      intro c s q i j hc hs hq hi hj
      have h13 := cons_ok j _ hj (cons_ok i _ hi (cons_ok q _ hq (cons_ok s _ hs
        (cons_ok c _ hc hctx))))
      rw [SatR_imp em, SatR_imp em, SatR_imp em, hrel _ 5 4 3 h c s h13 rfl rfl rfl,
        hpairF _ 4 8 2 c (numeral S 0) q h13 rfl rfl rfl, hpairF _ 2 1 0 q i j h13 rfl rfl rfl,
        SatR_delta0_absolute _ (mem o) htr (delta0_val3F _ _ _ _ _ _ _) _ h13,
        sat_val3F em noLast S rfl rfl rfl rfl rfl rfl rfl]
    constructor
    · intro H c s q i j hr hcq hqij
      obtain ⟨hc, hs⟩ := relD hhD hr
      have hq := (pairD hc hcq).2
      obtain ⟨hi, hj⟩ := pairD hq hqij
      exact (key c s q i j hc hs hq hi hj).1 (H c hc s hs q hq i hi j hj) hr hcq hqij
    · intro H c hc s hs q hq i hi j hj
      exact (key c s q i j hc hs hq hi hj).2 (H c s q i j)
  · rw [encAtomF]
    simp only [SatR_all em]
    have key : ∀ c s q i j, stageLt o δ c → stageLt o δ s → stageLt o δ q → stageLt o δ i →
        stageLt o δ j →
        (SatR (stageLt o δ) (mem o) Eq (.imp (L.fRel 5 4 3) (.imp (Form.fPair 4 9 2)
          (.imp (Form.fPair 2 1 0) (val3F 3 9 1 0 8 9 10))))
          [j, i, q, s, c, h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4] ↔
        (Rel o h c s → IsPair o c (numeral S 1) q → IsPair o q i j →
          IsValCode S s [numeral S 1, i, j])) := by
      intro c s q i j hc hs hq hi hj
      have h13 := cons_ok j _ hj (cons_ok i _ hi (cons_ok q _ hq (cons_ok s _ hs
        (cons_ok c _ hc hctx))))
      rw [SatR_imp em, SatR_imp em, SatR_imp em, hrel _ 5 4 3 h c s h13 rfl rfl rfl,
        hpairF _ 4 9 2 c (numeral S 1) q h13 rfl rfl rfl, hpairF _ 2 1 0 q i j h13 rfl rfl rfl,
        SatR_delta0_absolute _ (mem o) htr (delta0_val3F _ _ _ _ _ _ _) _ h13,
        sat_val3F em noLast S rfl rfl rfl rfl rfl rfl rfl]
    constructor
    · intro H c s q i j hr hcq hqij
      obtain ⟨hc, hs⟩ := relD hhD hr
      have hq := (pairD hc hcq).2
      obtain ⟨hi, hj⟩ := pairD hq hqij
      exact (key c s q i j hc hs hq hi hj).1 (H c hc s hs q hq i hi j hj) hr hcq hqij
    · intro H c hc s hs q hq i hi j hj
      exact (key c s q i j hc hs hq hi hj).2 (H c s q i j)
  · rw [encUnF]
    simp only [SatR_all em]
    have key : ∀ c s d, stageLt o δ c → stageLt o δ s → stageLt o δ d →
        (SatR (stageLt o δ) (mem o) Eq (.imp (L.fRel 3 2 1) (.imp (Form.fPair 2 8 0)
          (.ex (.and (L.fRel 4 1 0) (Form.rename renC2 L.consF)))))
          [d, s, c, h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4] ↔
        (Rel o h c s → IsPair o c (numeral S 2) d →
          ∃ s', stageLt o δ s' ∧ Rel o h d s' ∧
            ConsSem s (numeral S 2) s' (omega S) (omega S) (numeral S 0))) := by
      intro c s d hc hs hd
      have h11 := cons_ok d _ hd (cons_ok s _ hs (cons_ok c _ hc hctx))
      rw [SatR_imp em, SatR_imp em, hrel _ 3 2 1 h c s h11 rfl rfl rfl,
        hpairF _ 2 8 0 c (numeral S 2) d h11 rfl rfl rfl, SatR_ex]
      refine imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun s' =>
        and_congr_right fun hs' => ?_
      have h12 := cons_ok s' _ hs' h11
      rw [SatR_and, hrel _ 4 1 0 h d s' h12 rfl rfl rfl,
        hcons _ renC2 s (numeral S 2) s' (omega S) (omega S) (numeral S 0) h12 (fun i hi => by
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
    simp only [SatR_all em]
    have key : ∀ c s d, stageLt o δ c → stageLt o δ s → stageLt o δ d →
        (SatR (stageLt o δ) (mem o) Eq (.imp (L.fRel 3 2 1) (.imp (Form.fPair 2 10 0)
          (.ex (.and (L.fRel 4 1 0) (Form.rename renC4 L.consF)))))
          [d, s, c, h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4] ↔
        (Rel o h c s → IsPair o c (numeral S 4) d →
          ∃ s', stageLt o δ s' ∧ Rel o h d s' ∧
            ConsSem s (numeral S 4) s' (omega S) (omega S) (numeral S 0))) := by
      intro c s d hc hs hd
      have h11 := cons_ok d _ hd (cons_ok s _ hs (cons_ok c _ hc hctx))
      rw [SatR_imp em, SatR_imp em, hrel _ 3 2 1 h c s h11 rfl rfl rfl,
        hpairF _ 2 10 0 c (numeral S 4) d h11 rfl rfl rfl, SatR_ex]
      refine imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun s' =>
        and_congr_right fun hs' => ?_
      have h12 := cons_ok s' _ hs' h11
      rw [SatR_and, hrel _ 4 1 0 h d s' h12 rfl rfl rfl,
        hcons _ renC4 s (numeral S 4) s' (omega S) (omega S) (numeral S 0) h12 (fun i hi => by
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
    simp only [SatR_all em]
    have key : ∀ c s q d₁ d₂, stageLt o δ c → stageLt o δ s → stageLt o δ q →
        stageLt o δ d₁ → stageLt o δ d₂ →
        (SatR (stageLt o δ) (mem o) Eq (.imp (L.fRel 5 4 3) (.imp (Form.fPair 4 11 2)
          (.imp (Form.fPair 2 1 0) (.ex (.ex (.ex (.ex (.and (L.fRel 9 5 3) (.and (L.fRel 9 4 2)
            (.and (.all (.iff (.mem 0 1) (.ex (L.fRel 5 1 0))))
              (.and (Form.rename renA3 appF) (Form.rename renC3 L.consF))))))))))))
          [d₂, d₁, q, s, c, h, A, omega S, numeral S 0, numeral S 1, numeral S 2, numeral S 3, numeral S 4] ↔
        (Rel o h c s → IsPair o c (numeral S 3) q → IsPair o q d₁ d₂ →
          ∃ s₁ s₂ s₁₂ n₁, stageLt o δ s₁ ∧ stageLt o δ s₂ ∧ stageLt o δ s₁₂ ∧ stageLt o δ n₁ ∧
            Rel o h d₁ s₁ ∧ Rel o h d₂ s₂ ∧ (∀ k, mem o k n₁ ↔ ∃ x, Rel o s₁ k x) ∧
            AppSem A s₁ s₂ s₁₂ n₁ ∧ ConsSem s (numeral S 3) s₁₂ (omega S) (omega S) (numeral S 0))) := by
      intro c s q d₁ d₂ hc hs hq hd₁ hd₂
      have h13 := cons_ok d₂ _ hd₂ (cons_ok d₁ _ hd₁ (cons_ok q _ hq (cons_ok s _ hs
        (cons_ok c _ hc hctx))))
      rw [SatR_imp em, SatR_imp em, SatR_imp em, hrel _ 5 4 3 h c s h13 rfl rfl rfl,
        hpairF _ 4 11 2 c (numeral S 3) q h13 rfl rfl rfl, hpairF _ 2 1 0 q d₁ d₂ h13 rfl rfl rfl]
      refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      simp only [SatR_ex]
      refine exists_congr fun s₁ => ?_
      constructor
      · rintro ⟨hs₁, s₂, hs₂, s₁₂, hs₁₂, n₁, hn₁, hb⟩
        have h17 := cons_ok n₁ _ hn₁ (cons_ok s₁₂ _ hs₁₂ (cons_ok s₂ _ hs₂ (cons_ok s₁ _ hs₁ h13)))
        rw [SatR_and, SatR_and, SatR_and, SatR_and, hrel _ 9 5 3 h d₁ s₁ h17 rfl rfl rfl,
          hrel _ 9 4 2 h d₂ s₂ h17 rfl rfl rfl, SatR_all em,
          SatR_rename_lt appF 5 renA3 [A, s₁, s₂, s₁₂, n₁] _ appF_vlt (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl),
          sat_appF em noLast A s₁ s₂ s₁₂ n₁ (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact hAD
            · exact hs₁
            · exact hs₂
            · exact hs₁₂
            · exact hn₁),
          hcons _ renC3 s (numeral S 3) s₁₂ (omega S) (omega S) (numeral S 0) h17 (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
            | 5, _ => rfl)] at hb
        obtain ⟨r1, r2, hdom, happ, hc'⟩ := hb
        refine ⟨s₂, s₁₂, n₁, hs₁, hs₂, hs₁₂, hn₁, r1, r2, fun k => ?_, happ, hc'⟩
        constructor
        · intro hk
          have hkD := htr n₁ k hn₁ hk
          have h18 := cons_ok k _ hkD h17
          have := (SatR_iff em _ _ _).1 (hdom k hkD)
          rw [SatR_mem_at rfl rfl, SatR_ex] at this
          obtain ⟨x, hx, hr⟩ := this.1 hk
          exact ⟨x, (hrel _ 5 1 0 s₁ k x (cons_ok x _ hx h18) rfl rfl rfl).1 hr⟩
        · rintro ⟨x, hr⟩
          obtain ⟨hkD, hxD⟩ := relD hs₁ hr
          have h18 := cons_ok k _ hkD h17
          have := (SatR_iff em _ _ _).1 (hdom k hkD)
          rw [SatR_mem_at rfl rfl, SatR_ex] at this
          exact this.2 ⟨x, hxD, (hrel _ 5 1 0 s₁ k x (cons_ok x _ hxD h18) rfl rfl rfl).2 hr⟩
      · rintro ⟨s₂, s₁₂, n₁, hs₁, hs₂, hs₁₂, hn₁, r1, r2, hdom, happ, hc'⟩
        refine ⟨hs₁, s₂, hs₂, s₁₂, hs₁₂, n₁, hn₁, ?_⟩
        have h17 := cons_ok n₁ _ hn₁ (cons_ok s₁₂ _ hs₁₂ (cons_ok s₂ _ hs₂ (cons_ok s₁ _ hs₁ h13)))
        rw [SatR_and, SatR_and, SatR_and, SatR_and, hrel _ 9 5 3 h d₁ s₁ h17 rfl rfl rfl,
          hrel _ 9 4 2 h d₂ s₂ h17 rfl rfl rfl, SatR_all em,
          SatR_rename_lt appF 5 renA3 [A, s₁, s₂, s₁₂, n₁] _ appF_vlt (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl),
          sat_appF em noLast A s₁ s₂ s₁₂ n₁ (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact hAD
            · exact hs₁
            · exact hs₂
            · exact hs₁₂
            · exact hn₁),
          hcons _ renC3 s (numeral S 3) s₁₂ (omega S) (omega S) (numeral S 0) h17 (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
            | 5, _ => rfl)]
        refine ⟨r1, r2, fun k hkD => ?_, happ, hc'⟩
        have h18 := cons_ok k _ hkD h17
        rw [SatR_iff em, SatR_mem_at rfl rfl, SatR_ex, hdom k]
        constructor
        · rintro ⟨x, hr⟩
          exact ⟨x, (relD hs₁ hr).2, (hrel _ 5 1 0 s₁ k x (cons_ok x _ (relD hs₁ hr).2 h18) rfl rfl
            rfl).2 hr⟩
        · rintro ⟨x, hx, hr⟩
          exact ⟨x, (hrel _ 5 1 0 s₁ k x (cons_ok x _ hx h18) rfl rfl rfl).1 hr⟩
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
def EncClausesIn (D : L o → Prop) (A h c s : L o) : Prop :=
  (∀ q i j, IsPair o c (numeral S 0) q → IsPair o q i j → IsValCode S s [numeral S 0, i, j]) ∧
    (∀ q i j, IsPair o c (numeral S 1) q → IsPair o q i j → IsValCode S s [numeral S 1, i, j]) ∧
    (∀ d, IsPair o c (numeral S 2) d →
      ∃ s', D s' ∧ Rel o h d s' ∧ ConsSem s (numeral S 2) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ d, IsPair o c (numeral S 4) d →
      ∃ s', D s' ∧ Rel o h d s' ∧ ConsSem s (numeral S 4) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ q d₁ d₂, IsPair o c (numeral S 3) q → IsPair o q d₁ d₂ →
      ∃ s₁ s₂ s₁₂ n₁, D s₁ ∧ D s₂ ∧ D s₁₂ ∧ D n₁ ∧ Rel o h d₁ s₁ ∧ Rel o h d₂ s₂ ∧
        (∀ k, mem o k n₁ ↔ ∃ x, Rel o s₁ k x) ∧
        AppSem A s₁ s₂ s₁₂ n₁ ∧ ConsSem s (numeral S 3) s₁₂ (omega S) (omega S) (numeral S 0))

theorem encSemD_iff_at {D : L o → Prop} {A h : L o} :
    EncSemD S D A h ↔ ∀ c s, Rel o h c s → EncClausesIn S D A h c s :=
  ⟨fun ⟨h0, h1, h2, h4, h3⟩ c s hr => ⟨fun q i j hq hij => h0 c s q i j hr hq hij,
      fun q i j hq hij => h1 c s q i j hr hq hij, fun d hd => h2 c s d hr hd,
      fun d hd => h4 c s d hr hd, fun q d₁ d₂ hq hd => h3 c s q d₁ d₂ hr hq hd⟩,
    fun h => ⟨fun c s q i j hr hq hij => (h c s hr).1 q i j hq hij,
      fun c s q i j hr hq hij => (h c s hr).2.1 q i j hq hij,
      fun c s d hr hd => (h c s hr).2.2.1 d hd, fun c s d hr hd => (h c s hr).2.2.2.1 d hd,
      fun c s q d₁ d₂ hr hq hd => (h c s hr).2.2.2.2 q d₁ d₂ hq hd⟩⟩

theorem encClausesIn_mono {D : L o → Prop} {A h h' c s : L o} (hsub : ∀ x y, Rel o h x y → Rel o h' x y)
    (he : EncClausesIn S D A h c s) : EncClausesIn S D A h' c s := by
  obtain ⟨e0, e1, e2, e4, e3⟩ := he
  refine ⟨e0, e1, fun d hd => ?_, fun d hd => ?_, fun q d₁ d₂ hq hd => ?_⟩
  · obtain ⟨s', hD, hs', hc⟩ := e2 d hd
    exact ⟨s', hD, hsub _ _ hs', hc⟩
  · obtain ⟨s', hD, hs', hc⟩ := e4 d hd
    exact ⟨s', hD, hsub _ _ hs', hc⟩
  · obtain ⟨s₁, s₂, s₁₂, n₁, d1, d2, d3, d4, h1, h2, h3, h4, h5⟩ := e3 q d₁ d₂ hq hd
    exact ⟨s₁, s₂, s₁₂, n₁, d1, d2, d3, d4, hsub _ _ h1, hsub _ _ h2, h3, h4, h5⟩

include em noLast in
/-- **Completeness of the Polish-code relation, with the witnesses in the stage**: in a limit stage
above `ω`, every code `c` of a formula `φ` has a relation `h` there satisfying `EncSemD` for this
stage and relating `c` to a code of `(φ.enc).map numeral`. -/
theorem encSemD_complete {μ : W} (hμ : o.IsLimit μ) (hom : o.lt S.om μ) {A : L o}
    (hA : IsAddSet S A) :
    ∀ (φ : Form) (c : L o), IsCode S c φ → ∃ h s, stageLt o μ h ∧ stageLt o μ s ∧
      EncSemD S (stageLt o μ) A h ∧ Rel o h c s ∧ IsValCode S s (φ.enc.map (numeral S)) := by
  have hN : ∀ k, stageLt o μ (numeral S k) := numeral_lt hom
  have hcμ := code_stage em S hμ hom
  have numμ : ∀ v : List Nat, ∀ y ∈ v.map (numeral S), stageLt o μ y := by
    intro v y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact hN k
  have numω : ∀ v : List Nat, ∀ y ∈ v.map (numeral S), mem o y (omega S) := by
    intro v y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact (mem_omega S em _).2 ⟨k, rfl⟩
  -- inserting `(c, s)` into a relation
  have ins : ∀ {h c s : L o}, stageLt o μ h → stageLt o μ c → stageLt o μ s →
      ∃ h', stageLt o μ h' ∧ (∀ x y, Rel o h' x y ↔ Rel o h x y ∨ (x = c ∧ y = s)) := by
    intro h c s hh hc hs
    obtain ⟨p, hp, hpμ⟩ := lim_pair o em hμ hc hs
    obtain ⟨h', hh', hh'μ⟩ := lim_insert o em hμ hh hpμ
    refine ⟨h', hh'μ, fun x y => ?_⟩
    constructor
    · rintro ⟨p', hp', hpair⟩
      rcases (hh' p').1 hp' with h1 | rfl
      · exact Or.inl ⟨p', h1, hpair⟩
      · obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hp
        exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨p', hp', hpair⟩ | ⟨rfl, rfl⟩)
      · exact ⟨p', (hh' p').2 (Or.inl hp'), hpair⟩
      · exact ⟨p, (hh' p).2 (Or.inr rfl), hp⟩
  have insEnc : ∀ {h h' c s : L o}, EncSemD S (stageLt o μ) A h →
      (∀ x y, Rel o h' x y ↔ Rel o h x y ∨ (x = c ∧ y = s)) → EncClausesIn S (stageLt o μ) A h' c s →
      EncSemD S (stageLt o μ) A h' := by
    intro h h' c s he hh' hat
    refine (encSemD_iff_at S).2 fun x y hr => ?_
    rcases (hh' x y).1 hr with hr | ⟨rfl, rfl⟩
    · exact encClausesIn_mono S (fun a b hab => (hh' a b).2 (Or.inl hab)) ((encSemD_iff_at S).1 he x y hr)
    · exact hat
  have empty : EncSemD S (stageLt o μ) A (numeral S 0) :=
    (encSemD_iff_at S).2 fun x y ⟨p, hp, _⟩ => absurd hp (not_mem_numeral_zero S p)
  have tagNe : ∀ {c q q' : L o} {a b : Nat}, IsPair o c (numeral S a) q → IsPair o c (numeral S b) q' →
      a ≠ b → False := fun h h' hne => hne (codeTag_eq em noLast S h h')
  intro φ
  induction φ with
  | mem i j =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨q, hcq, hq⟩ := hc
    obtain ⟨s, hs, hsμ⟩ := exists_valCode em S hμ hom ((Form.mem i j).enc.map (numeral S))
      (numμ _)
    obtain ⟨h, hhμ, hh⟩ := ins (h := numeral S 0) (hN 0) hcs hsμ
    refine ⟨h, s, hhμ, hsμ, insEnc empty hh ⟨fun q' i' j' hq' hij => ?_, fun q' i' j' hq' _ => ?_,
      fun d hd => ?_, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (Or.inr ⟨rfl, rfl⟩),
      hs⟩
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hq hij
      exact hs
    · exact (tagNe hcq hq' (by decide)).elim
    · exact (tagNe hcq hd (by decide)).elim
    · exact (tagNe hcq hd (by decide)).elim
    · exact (tagNe hcq hq' (by decide)).elim
  | eq i j =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨q, hcq, hq⟩ := hc
    obtain ⟨s, hs, hsμ⟩ := exists_valCode em S hμ hom ((Form.eq i j).enc.map (numeral S))
      (numμ _)
    obtain ⟨h, hhμ, hh⟩ := ins (h := numeral S 0) (hN 0) hcs hsμ
    refine ⟨h, s, hhμ, hsμ, insEnc empty hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' hij => ?_,
      fun d hd => ?_, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (Or.inr ⟨rfl, rfl⟩),
      hs⟩
    · exact (tagNe hcq hq' (by decide)).elim
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hq hij
      exact hs
    · exact (tagNe hcq hd (by decide)).elim
    · exact (tagNe hcq hd (by decide)).elim
    · exact (tagNe hcq hq' (by decide)).elim
  | neg φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨d, hcd, hd⟩ := hc
    obtain ⟨h₀, s₀, h₀μ, hs₀μ, he₀, hr₀, hv₀⟩ := ih d hd
    obtain ⟨s, hs, hsμ⟩ := exists_valCode em S hμ hom ((Form.neg φ).enc.map (numeral S)) (numμ _)
    obtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (Or.inr ⟨rfl, rfl⟩),
      hs⟩
    · exact (tagNe hcd hq' (by decide)).elim
    · exact (tagNe hcd hq' (by decide)).elim
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcd hd'
      exact ⟨s₀, hs₀μ, (hh _ _).2 (Or.inl hr₀), (consF_iff em noLast S hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact (tagNe hcd hd' (by decide)).elim
    · exact (tagNe hcd hq' (by decide)).elim
  | ex φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨d, hcd, hd⟩ := hc
    obtain ⟨h₀, s₀, h₀μ, hs₀μ, he₀, hr₀, hv₀⟩ := ih d hd
    obtain ⟨s, hs, hsμ⟩ := exists_valCode em S hμ hom ((Form.ex φ).enc.map (numeral S)) (numμ _)
    obtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (Or.inr ⟨rfl, rfl⟩),
      hs⟩
    · exact (tagNe hcd hq' (by decide)).elim
    · exact (tagNe hcd hq' (by decide)).elim
    · exact (tagNe hcd hd' (by decide)).elim
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcd hd'
      exact ⟨s₀, hs₀μ, (hh _ _).2 (Or.inl hr₀), (consF_iff em noLast S hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact (tagNe hcd hq' (by decide)).elim
  | and φ ψ ih₁ ih₂ =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    obtain ⟨h₁, s₁, h₁μ, hs₁μ, he₁, hr₁, hv₁⟩ := ih₁ d₁ hd₁
    obtain ⟨h₂, s₂, h₂μ, hs₂μ, he₂, hr₂, hv₂⟩ := ih₂ d₂ hd₂
    obtain ⟨h₀, hh₀, h₀μ⟩ := lim_union em hμ h₁μ h₂μ
    have hR₀ : ∀ x y, Rel o h₀ x y ↔ Rel o h₁ x y ∨ Rel o h₂ x y := by
      intro x y
      constructor
      · rintro ⟨p, hp, hpair⟩
        rcases (hh₀ p).1 hp with hp | hp
        · exact Or.inl ⟨p, hp, hpair⟩
        · exact Or.inr ⟨p, hp, hpair⟩
      · rintro (⟨p, hp, hpair⟩ | ⟨p, hp, hpair⟩)
        · exact ⟨p, (hh₀ p).2 (Or.inl hp), hpair⟩
        · exact ⟨p, (hh₀ p).2 (Or.inr hp), hpair⟩
    have he₀ : EncSemD S (stageLt o μ) A h₀ := (encSemD_iff_at S).2 fun x y hr => by
      rcases (hR₀ x y).1 hr with hr | hr
      · exact encClausesIn_mono S (fun a b hab => (hR₀ a b).2 (Or.inl hab))
          ((encSemD_iff_at S).1 he₁ x y hr)
      · exact encClausesIn_mono S (fun a b hab => (hR₀ a b).2 (Or.inr hab))
          ((encSemD_iff_at S).1 he₂ x y hr)
    let l₁ := φ.enc.map (numeral S)
    let l₂ := ψ.enc.map (numeral S)
    obtain ⟨s₁₂, hs₁₂, hs₁₂μ⟩ := exists_valCode em S hμ hom (l₁ ++ l₂) (fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact numμ _ y hy
      · exact numμ _ y hy)
    obtain ⟨s, hs, hsμ⟩ := exists_valCode em S hμ hom ((Form.and φ ψ).enc.map (numeral S)) (numμ _)
    obtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁' d₂' hq' hd' => ?_⟩,
      (hh _ _).2 (Or.inr ⟨rfl, rfl⟩), hs⟩
    · exact (tagNe hcq hq' (by decide)).elim
    · exact (tagNe hcq hq' (by decide)).elim
    · exact (tagNe hcq hd' (by decide)).elim
    · exact (tagNe hcq hd' (by decide)).elim
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hq hd'
      refine ⟨s₁, s₂, s₁₂, numeral S l₁.length, hs₁μ, hs₂μ, hs₁₂μ, hN _,
        (hh _ _).2 (Or.inl ((hR₀ _ _).2 (Or.inl hr₁))),
        (hh _ _).2 (Or.inl ((hR₀ _ _).2 (Or.inr hr₂))), fun k => ?_,
        appSem_complete em noLast S hA hv₁ hv₂ hs₁₂, (consF_iff em noLast S hs₁₂ (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · exact numω _ y hy
          · exact numω _ y hy)).2 (by simpa [Form.enc, l₁, l₂, List.map_append] using hs)⟩
      rw [mem_numeral S em]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, (rel_valCode em noLast S hv₁ i _).2 (List.getElem?_eq_getElem hi)⟩
      · rintro ⟨x, p, hp, hpair⟩
        obtain ⟨i, y, hiy, hpiy⟩ := (hv₁ p).1 hp
        obtain ⟨rfl, _⟩ := pair_inj o em noLast hpair hpiy
        exact ⟨i, (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩

end L

end Constructible.Hierarchy
