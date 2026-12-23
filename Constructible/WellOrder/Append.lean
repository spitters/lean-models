/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeLength

/-!
# Concatenation of coded lists inside `L W`

The Polish code of `φ ∧ ψ` is `3 :: (enc φ ++ enc ψ)`, so the internal codes need concatenation. A
list is coded by a valuation code (`L.IsValCode`: the pairs `(numeral i, l[i])`). `L.AppSem A s₁ s₂ s n₁`:
the members of `s` are pairs, and `(k, x) ∈ s` iff `(k, x) ∈ s₁` with `k ∈ n₁`, or
`(j, x) ∈ s₂` and `k = n₁ + j` (read from the addition graph `A`).

* `L.appSem_sound`: **if `s₁`, `s₂` code `l₁`, `l₂` and `n₁ = numeral l₁.length`, then `s` codes
  `l₁ ++ l₂`**;
* `L.EncSem`, `L.encSem_sound`: a relation from codes of formulas to the codes of their Polish
  codes (`Form.enc` as lists of numerals), by the clauses of `Form.enc` with `cons`
  (`L.ConsSem`) and concatenation; soundness by induction on formulas;
* `L.appSem_complete`: every code of `l₁ ++ l₂` satisfies `L.AppSem` with the codes of `l₁` and `l₂`;
* `L.encSem_complete`: a limit stage above `ω` contains, for every code of a formula, a relation
  satisfying `L.EncSem` that is defined at this code.

Counterpart: Paulson, Isabelle/ZF `List.thy` (`app`) and `Rec_Separation.thy`.
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `s` codes the concatenation of the lists coded by `s₁` (of length `n₁`) and `s₂`. -/
def AppSem (A s₁ s₂ s n₁ : L o) : Prop :=
  (∀ p, mem o p s → ∃ k x, IsPair o p k x) ∧
    ∀ k x, Rel o s k x ↔ (Rel o s₁ k x ∧ mem o k n₁) ∨
      ∃ j r q p, Rel o s₂ j x ∧ IsPair o q n₁ j ∧ IsPair o p q r ∧ mem o p A ∧ k = r

include em noLast in
/-- **Soundness of the concatenation.** -/
theorem appSem_sound {A s₁ s₂ s : L o} {l₁ l₂ : List (L o)} (hA : IsAddSet S A)
    (h₁ : IsValCode S s₁ l₁) (h₂ : IsValCode S s₂ l₂)
    (h : AppSem A s₁ s₂ s (numeral S l₁.length)) : IsValCode S s (l₁ ++ l₂) := by
  obtain ⟨hpairs, hrel⟩ := h
  have relS : ∀ i x, Rel o s (numeral S i) x ↔ (l₁ ++ l₂)[i]? = some x := by
    intro i x
    rw [hrel]
    constructor
    · rintro (⟨hr, hi⟩ | ⟨j, r, q, p, hr, hq, hp, hpA, hk⟩)
      · obtain ⟨i', hi', hii'⟩ := (mem_numeral S em _ _).1 hi
        rw [numeral_injective S em hii'] at hr ⊢
        rw [List.getElem?_append_left hi']
        exact (rel_valCode em noLast S h₁ i' x).1 hr
      · obtain ⟨a, b, q', hq', hp'⟩ := (hA p).1 hpA
        obtain ⟨hqq, hrr⟩ := pair_inj o em noLast hp hp'
        subst hqq
        obtain ⟨ha, hb⟩ := pair_inj o em noLast hq hq'
        have ha' := numeral_injective S em ha
        subst ha' hb hrr
        have hik := numeral_injective S em hk
        subst hik
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact (rel_valCode em noLast S h₂ b x).1 hr
    · intro hx
      rcases Nat.lt_or_ge i l₁.length with hi | hi
      · rw [List.getElem?_append_left hi] at hx
        exact Or.inl ⟨(rel_valCode em noLast S h₁ i x).2 hx, (mem_numeral S em _ _).2 ⟨i, hi, rfl⟩⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hx
        obtain ⟨q, hq⟩ := exists_pair o em noLast (numeral S l₁.length) (numeral S j)
        obtain ⟨p, hp⟩ := exists_pair o em noLast q (numeral S (l₁.length + j))
        exact Or.inr ⟨numeral S j, _, q, p, (rel_valCode em noLast S h₂ j x).2 hx, hq, hp,
          (hA p).2 ⟨_, _, q, hq, hp⟩, rfl⟩
  intro p
  constructor
  · intro hp
    obtain ⟨k, x, hpkx⟩ := hpairs p hp
    have hr : Rel o s k x := ⟨p, hp, hpkx⟩
    -- `k` is a numeral: it comes from `s₁` or from the addition graph
    have hk : ∃ i, k = numeral S i := by
      rcases (hrel k x).1 hr with ⟨_, hk⟩ | ⟨j, r, q, p', _, _, hp', hpA, rfl⟩
      · obtain ⟨i, _, rfl⟩ := (mem_numeral S em _ _).1 hk
        exact ⟨i, rfl⟩
      · obtain ⟨a, b, q', _, hp''⟩ := (hA p').1 hpA
        exact ⟨a + b, (pair_inj o em noLast hp' hp'').2⟩
    obtain ⟨i, rfl⟩ := hk
    exact ⟨i, x, (relS i x).1 hr, hpkx⟩
  · rintro ⟨i, x, hx, hpix⟩
    obtain ⟨p', hp', hpair⟩ := (relS i x).2 hx
    exact (pair_unique hpair hpix) ▸ hp'

/-- `h` relates codes of formulas to the codes of their Polish codes (as lists of numerals). -/
def EncSem (A h : L o) : Prop :=
  (∀ c s q i j, Rel o h c s → IsPair o c (numeral S 0) q → IsPair o q i j →
      IsValCode S s [numeral S 0, i, j]) ∧
    (∀ c s q i j, Rel o h c s → IsPair o c (numeral S 1) q → IsPair o q i j →
      IsValCode S s [numeral S 1, i, j]) ∧
    (∀ c s d, Rel o h c s → IsPair o c (numeral S 2) d →
      ∃ s', Rel o h d s' ∧ ConsSem s (numeral S 2) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ c s d, Rel o h c s → IsPair o c (numeral S 4) d →
      ∃ s', Rel o h d s' ∧ ConsSem s (numeral S 4) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ c s q d₁ d₂, Rel o h c s → IsPair o c (numeral S 3) q → IsPair o q d₁ d₂ →
      ∃ s₁ s₂ s₁₂ n₁, Rel o h d₁ s₁ ∧ Rel o h d₂ s₂ ∧ (∀ k, mem o k n₁ ↔ ∃ x, Rel o s₁ k x) ∧
        AppSem A s₁ s₂ s₁₂ n₁ ∧ ConsSem s (numeral S 3) s₁₂ (omega S) (omega S) (numeral S 0))

include em noLast in
/-- **Soundness of the Polish-code relation**: `h` relates the code of `φ` to a code of the list
`(φ.enc).map numeral`. -/
theorem encSem_sound {A h : L o} (hA : IsAddSet S A) (he : EncSem S A h) :
    ∀ (φ : Form) (c s : L o), IsCode S c φ → Rel o h c s →
      IsValCode S s (φ.enc.map (numeral S)) := by
  obtain ⟨h0, h1, h2, h4, h3⟩ := he
  have numω : ∀ v : List Nat, ∀ y ∈ v.map (numeral S), mem o y (omega S) := by
    intro v y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact (mem_omega S em _).2 ⟨k, rfl⟩
  intro φ
  induction φ with
  | mem i j =>
    rintro c s ⟨q, hcq, hq⟩ hr
    exact h0 c s q _ _ hr hcq hq
  | eq i j =>
    rintro c s ⟨q, hcq, hq⟩ hr
    exact h1 c s q _ _ hr hcq hq
  | neg φ ih =>
    rintro c s ⟨d, hcd, hd⟩ hr
    obtain ⟨s', hs', hcons⟩ := h2 c s d hr hcd
    have hv := ih d s' hd hs'
    exact (consF_iff em noLast S hv (numω _)).1 hcons
  | ex φ ih =>
    rintro c s ⟨d, hcd, hd⟩ hr
    obtain ⟨s', hs', hcons⟩ := h4 c s d hr hcd
    have hv := ih d s' hd hs'
    exact (consF_iff em noLast S hv (numω _)).1 hcons
  | and φ ψ ih₁ ih₂ =>
    rintro c s ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ hr
    obtain ⟨s₁, s₂, s₁₂, n₁, hs₁, hs₂, hn₁, happ, hcons⟩ := h3 c s q d₁ d₂ hr hcq hq
    have hv₁ := ih₁ d₁ s₁ hd₁ hs₁
    have hv₂ := ih₂ d₂ s₂ hd₂ hs₂
    -- `n₁` is the length of the first list
    have hn : n₁ = numeral S (φ.enc.map (numeral S)).length := by
      apply ext o
      intro k
      rw [hn₁ k, mem_numeral S em]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨p, hp, hpair⟩ := hx
        obtain ⟨i, y, hiy, hpiy⟩ := (hv₁ p).1 hp
        obtain ⟨rfl, _⟩ := pair_inj o em noLast hpair hpiy
        exact ⟨i, (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, (rel_valCode em noLast S hv₁ i _).2 (List.getElem?_eq_getElem hi)⟩
    subst hn
    have h12 := appSem_sound em noLast S hA hv₁ hv₂ happ
    have hcons' := (consF_iff em noLast S h12 (fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact numω _ y hy
      · exact numω _ y hy)).1 hcons
    simpa [Form.enc, List.map_append] using hcons'

include em noLast in
/-- **Completeness of the concatenation**: a code of `l₁ ++ l₂` satisfies `L.AppSem` with codes of `l₁` and `l₂`. -/
theorem appSem_complete {A s₁ s₂ s : L o} {l₁ l₂ : List (L o)} (hA : IsAddSet S A)
    (h₁ : IsValCode S s₁ l₁) (h₂ : IsValCode S s₂ l₂) (h : IsValCode S s (l₁ ++ l₂)) :
    AppSem A s₁ s₂ s (numeral S l₁.length) := by
  -- the first components of a valuation code are numerals
  have fstNum : ∀ {t : L o} {l : List (L o)}, IsValCode S t l → ∀ k x, Rel o t k x →
      ∃ i, k = numeral S i ∧ l[i]? = some x := by
    intro t l ht k x ⟨p, hp, hpair⟩
    obtain ⟨i, y, hiy, hpiy⟩ := (ht p).1 hp
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpiy
    exact ⟨i, rfl, hiy⟩
  refine ⟨fun p hp => ?_, fun k x => ?_⟩
  · obtain ⟨i, y, _, hpiy⟩ := (h p).1 hp
    exact ⟨_, _, hpiy⟩
  constructor
  · intro hr
    obtain ⟨i, rfl, hx⟩ := fstNum h k x hr
    rcases Nat.lt_or_ge i l₁.length with hi | hi
    · rw [List.getElem?_append_left hi] at hx
      exact Or.inl ⟨(rel_valCode em noLast S h₁ i x).2 hx, (mem_numeral S em _ _).2 ⟨i, hi, rfl⟩⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hx
      obtain ⟨q, hq⟩ := exists_pair o em noLast (numeral S l₁.length) (numeral S j)
      obtain ⟨p, hp⟩ := exists_pair o em noLast q (numeral S (l₁.length + j))
      exact Or.inr ⟨numeral S j, _, q, p, (rel_valCode em noLast S h₂ j x).2 hx, hq, hp,
        (hA p).2 ⟨_, _, q, hq, hp⟩, rfl⟩
  · rintro (⟨hr, _⟩ | ⟨j, r, q, p, hr, hq, hp, hpA, rfl⟩)
    · obtain ⟨i, rfl, hx⟩ := fstNum h₁ k x hr
      have hi : i < l₁.length := (List.getElem?_eq_some_iff.1 hx).1
      exact (rel_valCode em noLast S h i x).2 (by rw [List.getElem?_append_left hi]; exact hx)
    · obtain ⟨j', rfl, hx⟩ := fstNum h₂ j x hr
      obtain ⟨a, b, q', hq', hp'⟩ := (hA p).1 hpA
      obtain ⟨hqq, hrr⟩ := pair_inj o em noLast hp hp'
      subst hqq hrr
      obtain ⟨ha, hb⟩ := pair_inj o em noLast hq hq'
      obtain rfl := numeral_injective S em ha
      obtain rfl := numeral_injective S em hb
      exact (rel_valCode em noLast S h _ x).2 (by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hx)

/-- The clauses of `EncSem` at one pair `(c, s)`. -/
def EncClauses (A h c s : L o) : Prop :=
  (∀ q i j, IsPair o c (numeral S 0) q → IsPair o q i j → IsValCode S s [numeral S 0, i, j]) ∧
    (∀ q i j, IsPair o c (numeral S 1) q → IsPair o q i j → IsValCode S s [numeral S 1, i, j]) ∧
    (∀ d, IsPair o c (numeral S 2) d →
      ∃ s', Rel o h d s' ∧ ConsSem s (numeral S 2) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ d, IsPair o c (numeral S 4) d →
      ∃ s', Rel o h d s' ∧ ConsSem s (numeral S 4) s' (omega S) (omega S) (numeral S 0)) ∧
    (∀ q d₁ d₂, IsPair o c (numeral S 3) q → IsPair o q d₁ d₂ →
      ∃ s₁ s₂ s₁₂ n₁, Rel o h d₁ s₁ ∧ Rel o h d₂ s₂ ∧ (∀ k, mem o k n₁ ↔ ∃ x, Rel o s₁ k x) ∧
        AppSem A s₁ s₂ s₁₂ n₁ ∧ ConsSem s (numeral S 3) s₁₂ (omega S) (omega S) (numeral S 0))

theorem encSem_iff_at {A h : L o} : EncSem S A h ↔ ∀ c s, Rel o h c s → EncClauses S A h c s :=
  ⟨fun ⟨h0, h1, h2, h4, h3⟩ c s hr => ⟨fun q i j hq hij => h0 c s q i j hr hq hij,
      fun q i j hq hij => h1 c s q i j hr hq hij, fun d hd => h2 c s d hr hd,
      fun d hd => h4 c s d hr hd, fun q d₁ d₂ hq hd => h3 c s q d₁ d₂ hr hq hd⟩,
    fun h => ⟨fun c s q i j hr hq hij => (h c s hr).1 q i j hq hij,
      fun c s q i j hr hq hij => (h c s hr).2.1 q i j hq hij,
      fun c s d hr hd => (h c s hr).2.2.1 d hd, fun c s d hr hd => (h c s hr).2.2.2.1 d hd,
      fun c s q d₁ d₂ hr hq hd => (h c s hr).2.2.2.2 q d₁ d₂ hq hd⟩⟩

theorem encClauses_mono {A h h' c s : L o} (hsub : ∀ x y, Rel o h x y → Rel o h' x y)
    (he : EncClauses S A h c s) : EncClauses S A h' c s := by
  obtain ⟨e0, e1, e2, e4, e3⟩ := he
  refine ⟨e0, e1, fun d hd => ?_, fun d hd => ?_, fun q d₁ d₂ hq hd => ?_⟩
  · obtain ⟨s', hs', hc⟩ := e2 d hd
    exact ⟨s', hsub _ _ hs', hc⟩
  · obtain ⟨s', hs', hc⟩ := e4 d hd
    exact ⟨s', hsub _ _ hs', hc⟩
  · obtain ⟨s₁, s₂, s₁₂, n₁, h1, h2, h3, h4, h5⟩ := e3 q d₁ d₂ hq hd
    exact ⟨s₁, s₂, s₁₂, n₁, hsub _ _ h1, hsub _ _ h2, h3, h4, h5⟩

include em noLast in
/-- **Completeness of the Polish-code relation**: in a limit stage above `ω`, every code `c` of a
formula `φ` has a relation `h` there satisfying `EncSem`, relating `c` to a code of
`(φ.enc).map numeral`. -/
theorem encSem_complete {μ : W} (hμ : o.IsLimit μ) (hom : o.lt S.om μ) {A : L o}
    (hA : IsAddSet S A) :
    ∀ (φ : Form) (c : L o), IsCode S c φ → ∃ h s, stageLt o μ h ∧ stageLt o μ s ∧ EncSem S A h ∧
      Rel o h c s ∧ IsValCode S s (φ.enc.map (numeral S)) := by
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
  have insEnc : ∀ {h h' c s : L o}, EncSem S A h →
      (∀ x y, Rel o h' x y ↔ Rel o h x y ∨ (x = c ∧ y = s)) → EncClauses S A h' c s →
      EncSem S A h' := by
    intro h h' c s he hh' hat
    refine (encSem_iff_at S).2 fun x y hr => ?_
    rcases (hh' x y).1 hr with hr | ⟨rfl, rfl⟩
    · exact encClauses_mono S (fun a b hab => (hh' a b).2 (Or.inl hab)) ((encSem_iff_at S).1 he x y hr)
    · exact hat
  have empty : EncSem S A (numeral S 0) :=
    (encSem_iff_at S).2 fun x y ⟨p, hp, _⟩ => absurd hp (not_mem_numeral_zero S p)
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
    obtain ⟨h₀, s₀, h₀μ, _, he₀, hr₀, hv₀⟩ := ih d hd
    obtain ⟨s, hs, hsμ⟩ := exists_valCode em S hμ hom ((Form.neg φ).enc.map (numeral S)) (numμ _)
    obtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (Or.inr ⟨rfl, rfl⟩),
      hs⟩
    · exact (tagNe hcd hq' (by decide)).elim
    · exact (tagNe hcd hq' (by decide)).elim
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcd hd'
      exact ⟨s₀, (hh _ _).2 (Or.inl hr₀), (consF_iff em noLast S hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact (tagNe hcd hd' (by decide)).elim
    · exact (tagNe hcd hq' (by decide)).elim
  | ex φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨d, hcd, hd⟩ := hc
    obtain ⟨h₀, s₀, h₀μ, _, he₀, hr₀, hv₀⟩ := ih d hd
    obtain ⟨s, hs, hsμ⟩ := exists_valCode em S hμ hom ((Form.ex φ).enc.map (numeral S)) (numμ _)
    obtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (Or.inr ⟨rfl, rfl⟩),
      hs⟩
    · exact (tagNe hcd hq' (by decide)).elim
    · exact (tagNe hcd hq' (by decide)).elim
    · exact (tagNe hcd hd' (by decide)).elim
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcd hd'
      exact ⟨s₀, (hh _ _).2 (Or.inl hr₀), (consF_iff em noLast S hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact (tagNe hcd hq' (by decide)).elim
  | and φ ψ ih₁ ih₂ =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    obtain ⟨h₁, s₁, h₁μ, _, he₁, hr₁, hv₁⟩ := ih₁ d₁ hd₁
    obtain ⟨h₂, s₂, h₂μ, _, he₂, hr₂, hv₂⟩ := ih₂ d₂ hd₂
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
    have he₀ : EncSem S A h₀ := (encSem_iff_at S).2 fun x y hr => by
      rcases (hR₀ x y).1 hr with hr | hr
      · exact encClauses_mono S (fun a b hab => (hR₀ a b).2 (Or.inl hab)) ((encSem_iff_at S).1 he₁ x y hr)
      · exact encClauses_mono S (fun a b hab => (hR₀ a b).2 (Or.inr hab)) ((encSem_iff_at S).1 he₂ x y hr)
    let l₁ := φ.enc.map (numeral S)
    let l₂ := ψ.enc.map (numeral S)
    obtain ⟨s₁₂, hs₁₂, _⟩ := exists_valCode em S hμ hom (l₁ ++ l₂) (fun y hy => by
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
      refine ⟨s₁, s₂, s₁₂, numeral S l₁.length, (hh _ _).2 (Or.inl ((hR₀ _ _).2 (Or.inl hr₁))),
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
