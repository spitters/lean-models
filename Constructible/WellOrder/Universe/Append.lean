/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Append
import Constructible.WellOrder.Universe.CodeLength

/-!
# Concatenation of coded lists inside a universe

The general form of `Constructible.WellOrder.Append`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. `A` is the graph of addition (`NatStages.IsAddSet`).

* `Univ.AppSem A s₁ s₂ s n₁`: `s` codes the concatenation of the lists coded by `s₁` and `s₂`
  (`NatStages.appSem_sound`, `NatStages.appSem_complete`);
* `NatStages.EncSem A h`: the relation `h` relates codes of formulas to the codes of their Polish codes
  (`NatStages.encSem_sound`, `NatStages.encSem_complete`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- `s` codes the concatenation of the lists coded by `s₁` (of length `n₁`) and `s₂`. -/
def AppSem (A s₁ s₂ s n₁ : S) : Prop :=
  (∀ p, M.mem p s → J (∃ k x, M.IsPair p k x)) ∧
    ∀ k x, M.Rel s k x ↔ J ((M.Rel s₁ k x ∧ M.mem k n₁) ∨
      ∃ j r q p, M.Rel s₂ j x ∧ M.IsPair q n₁ j ∧ M.IsPair p q r ∧ M.mem p A ∧ k = r)

instance (A s₁ s₂ s n₁ : S) : Closed (M.AppSem A s₁ s₂ s n₁) := by
  unfold AppSem
  infer_instance

namespace NatStages

variable {M} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **Soundness of the concatenation.** -/
theorem appSem_sound {A s₁ s₂ s : S} {l₁ l₂ : List S} (hA : N.IsAddSet A)
    (h₁ : N.IsValCode s₁ l₁) (h₂ : N.IsValCode s₂ l₂)
    (h : M.AppSem A s₁ s₂ s (N.numeral l₁.length)) : N.IsValCode s (l₁ ++ l₂) := by
  obtain ⟨hpairs, hrel⟩ := h
  have relS : ∀ i x, M.Rel s (N.numeral i) x ↔ J ((l₁ ++ l₂)[i]? = some x) := by
    intro i x
    rw [hrel]
    constructor
    · intro k
      jcases k with ⟨hr, hi⟩ | ⟨j, r, q, p, hr, hq, hp, hpA, hk⟩
      · jobtain ⟨i', hi', hii'⟩ := (N.mem_numeral _ _).1 hi
        jobtain e := N.numeral_injective hii'
        subst e
        jobtain hx := (N.rel_valCode noLast h₁ i x).1 hr
        exact ret (by rw [List.getElem?_append_left hi']; exact hx)
      · jobtain ⟨a, b, q', hq', hp'⟩ := (hA p).1 hpA
        obtain ⟨hqq, hrr⟩ := M.pair_inj noLast hp hp'
        subst hqq
        obtain ⟨ha, hb⟩ := M.pair_inj noLast hq hq'
        jobtain ha' := N.numeral_injective ha
        subst ha' hb hrr
        jobtain hik := N.numeral_injective hk
        subst hik
        jobtain hx := (N.rel_valCode noLast h₂ b x).1 hr
        exact ret (by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact hx)
    · intro hx
      jobtain hx := hx
      rcases Nat.lt_or_ge i l₁.length with hi | hi
      · rw [List.getElem?_append_left hi] at hx
        exact ret (Or.inl ⟨(N.rel_valCode noLast h₁ i x).2 (ret hx), (N.mem_numeral _ _).2 (ret ⟨i, hi, rfl⟩)⟩)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hx
        jobtain ⟨q, hq⟩ := M.exists_pair noLast (N.numeral l₁.length) (N.numeral j)
        jobtain ⟨p, hp⟩ := M.exists_pair noLast q (N.numeral (l₁.length + j))
        exact ret (Or.inr ⟨N.numeral j, _, q, p, (N.rel_valCode noLast h₂ j x).2 (ret hx), hq, hp,
          (hA p).2 (ret ⟨_, _, q, hq, hp⟩), rfl⟩)
  intro p
  constructor
  · intro hp
    jobtain ⟨k, x, hpkx⟩ := hpairs p hp
    have hr : M.Rel s k x := ret ⟨p, hp, hpkx⟩
    -- `k` is a numeral: it comes from `s₁` or from the addition graph
    have hk : J (∃ i, k = N.numeral i) := by
      jcases (hrel k x).1 hr with ⟨_, hk⟩ | ⟨j, r, q, p', _, _, hp', hpA, rfl⟩
      · jobtain ⟨i, _, rfl⟩ := (N.mem_numeral _ _).1 hk
        exact ret ⟨i, rfl⟩
      · jobtain ⟨a, b, q', _, hp''⟩ := (hA p').1 hpA
        exact ret ⟨a + b, (M.pair_inj noLast hp' hp'').2⟩
    jobtain ⟨i, rfl⟩ := hk
    jobtain hx := (relS i x).1 hr
    exact ret ⟨i, x, hx, hpkx⟩
  · intro h
    jobtain ⟨i, x, hx, hpix⟩ := h
    jobtain ⟨p', hp', hpair⟩ := (relS i x).2 (ret hx)
    exact (M.pair_unique hpair hpix) ▸ hp'

/-- `h` relates codes of formulas to the codes of their Polish codes (as lists of numerals). -/
def EncSem (A h : S) : Prop :=
  (∀ c s q i j, M.Rel h c s → M.IsPair c (N.numeral 0) q → M.IsPair q i j →
      N.IsValCode s [N.numeral 0, i, j]) ∧
    (∀ c s q i j, M.Rel h c s → M.IsPair c (N.numeral 1) q → M.IsPair q i j →
      N.IsValCode s [N.numeral 1, i, j]) ∧
    (∀ c s d, M.Rel h c s → M.IsPair c (N.numeral 2) d →
      J (∃ s', M.Rel h d s' ∧ M.ConsSem s (N.numeral 2) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ c s d, M.Rel h c s → M.IsPair c (N.numeral 4) d →
      J (∃ s', M.Rel h d s' ∧ M.ConsSem s (N.numeral 4) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ c s q d₁ d₂, M.Rel h c s → M.IsPair c (N.numeral 3) q → M.IsPair q d₁ d₂ →
      J (∃ s₁ s₂ s₁₂ n₁, M.Rel h d₁ s₁ ∧ M.Rel h d₂ s₂ ∧ (∀ k, M.mem k n₁ ↔ J (∃ x, M.Rel s₁ k x)) ∧
        M.AppSem A s₁ s₂ s₁₂ n₁ ∧ M.ConsSem s (N.numeral 3) s₁₂ N.omega N.omega (N.numeral 0)))

instance (A h : S) : Closed (N.EncSem A h) := by
  unfold EncSem
  infer_instance

include noLast in
/-- **Soundness of the Polish-code relation**: `h` relates the code of `φ` to a code of the list
`(φ.enc).map numeral`. -/
theorem encSem_sound {A h : S} (hA : N.IsAddSet A) (he : N.EncSem A h) :
    ∀ (φ : Form) (c s : S), N.IsCode c φ → M.Rel h c s →
      N.IsValCode s (φ.enc.map N.numeral) := by
  obtain ⟨h0, h1, h2, h4, h3⟩ := he
  have numω : ∀ v : List Nat, ∀ y ∈ v.map N.numeral, M.mem y N.omega := by
    intro v y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
    exact (N.mem_omega _).2 (ret ⟨k, rfl⟩)
  intro φ
  induction φ with
  | mem i j =>
    intro c s hc hr
    jobtain ⟨q, hcq, hq⟩ := hc
    exact h0 c s q _ _ hr hcq hq
  | eq i j =>
    intro c s hc hr
    jobtain ⟨q, hcq, hq⟩ := hc
    exact h1 c s q _ _ hr hcq hq
  | neg φ ih =>
    intro c s hc hr
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨s', hs', hcons⟩ := h2 c s d hr hcd
    have hv := ih d s' hd hs'
    exact (N.consF_iff noLast hv (numω _)).1 hcons
  | ex φ ih =>
    intro c s hc hr
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨s', hs', hcons⟩ := h4 c s d hr hcd
    have hv := ih d s' hd hs'
    exact (N.consF_iff noLast hv (numω _)).1 hcons
  | and φ ψ ih₁ ih₂ =>
    intro c s hc hr
    jobtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    jobtain ⟨s₁, s₂, s₁₂, n₁, hs₁, hs₂, hn₁, happ, hcons⟩ := h3 c s q d₁ d₂ hr hcq hq
    have hv₁ := ih₁ d₁ s₁ hd₁ hs₁
    have hv₂ := ih₂ d₂ s₂ hd₂ hs₂
    -- `n₁` is the length of the first list
    have hn : n₁ = N.numeral (φ.enc.map N.numeral).length := by
      apply M.ext
      intro k
      rw [hn₁ k, N.mem_numeral]
      constructor
      · intro hx
        jobtain ⟨x, hx⟩ := hx
        jobtain ⟨p, hp, hpair⟩ := hx
        jobtain ⟨i, y, hiy, hpiy⟩ := (hv₁ p).1 hp
        obtain ⟨rfl, _⟩ := M.pair_inj noLast hpair hpiy
        exact ret ⟨i, (List.getElem?_eq_some_iff.1 hiy).1, rfl⟩
      · intro hk'
        jobtain ⟨i, hi, rfl⟩ := hk'
        exact ret ⟨_, (N.rel_valCode noLast hv₁ i _).2 (ret (List.getElem?_eq_getElem hi))⟩
    subst hn
    have h12 := N.appSem_sound noLast hA hv₁ hv₂ happ
    have hcons' := (N.consF_iff noLast h12 (fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact numω _ y hy
      · exact numω _ y hy)).1 hcons
    simpa [Form.enc, List.map_append] using hcons'

include noLast in
/-- **Completeness of the concatenation.** -/
theorem appSem_complete {A s₁ s₂ s : S} {l₁ l₂ : List S} (hA : N.IsAddSet A)
    (h₁ : N.IsValCode s₁ l₁) (h₂ : N.IsValCode s₂ l₂) (h : N.IsValCode s (l₁ ++ l₂)) :
    M.AppSem A s₁ s₂ s (N.numeral l₁.length) := by
  -- the first components of a valuation code are numerals
  have fstNum : ∀ {t : S} {l : List S}, N.IsValCode t l → ∀ k x, M.Rel t k x →
      J (∃ i, k = N.numeral i ∧ l[i]? = some x) := by
    intro t l ht k x hr
    jobtain ⟨p, hp, hpair⟩ := hr
    jobtain ⟨i, y, hiy, hpiy⟩ := (ht p).1 hp
    obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpair hpiy
    exact ret ⟨i, rfl, hiy⟩
  refine ⟨fun p hp => ?_, fun k x => ?_⟩
  · jobtain ⟨i, y, _, hpiy⟩ := (h p).1 hp
    exact ret ⟨_, _, hpiy⟩
  constructor
  · intro hr
    jobtain ⟨i, rfl, hx⟩ := fstNum h k x hr
    rcases Nat.lt_or_ge i l₁.length with hi | hi
    · rw [List.getElem?_append_left hi] at hx
      exact ret (Or.inl ⟨(N.rel_valCode noLast h₁ i x).2 (ret hx), (N.mem_numeral _ _).2 (ret ⟨i, hi, rfl⟩)⟩)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hx
      jobtain ⟨q, hq⟩ := M.exists_pair noLast (N.numeral l₁.length) (N.numeral j)
      jobtain ⟨p, hp⟩ := M.exists_pair noLast q (N.numeral (l₁.length + j))
      exact ret (Or.inr ⟨N.numeral j, _, q, p, (N.rel_valCode noLast h₂ j x).2 (ret hx), hq, hp,
        (hA p).2 (ret ⟨_, _, q, hq, hp⟩), rfl⟩)
  · intro hk
    jcases hk with ⟨hr, _⟩ | ⟨j, r, q, p, hr, hq, hp, hpA, rfl⟩
    · jobtain ⟨i, rfl, hx⟩ := fstNum h₁ k x hr
      have hi : i < l₁.length := (List.getElem?_eq_some_iff.1 hx).1
      exact (N.rel_valCode noLast h i x).2 (ret (by rw [List.getElem?_append_left hi]; exact hx))
    · jobtain ⟨j', rfl, hx⟩ := fstNum h₂ j x hr
      jobtain ⟨a, b, q', hq', hp'⟩ := (hA p).1 hpA
      obtain ⟨hqq, hrr⟩ := M.pair_inj noLast hp hp'
      subst hqq hrr
      obtain ⟨ha, hb⟩ := M.pair_inj noLast hq hq'
      jobtain rfl := N.numeral_injective ha
      jobtain rfl := N.numeral_injective hb
      exact (N.rel_valCode noLast h _ x).2 (ret (by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hx))

/-- The clauses of `EncSem` at one pair `(c, s)`. -/
def EncClauses (A h c s : S) : Prop :=
  (∀ q i j, M.IsPair c (N.numeral 0) q → M.IsPair q i j → N.IsValCode s [N.numeral 0, i, j]) ∧
    (∀ q i j, M.IsPair c (N.numeral 1) q → M.IsPair q i j → N.IsValCode s [N.numeral 1, i, j]) ∧
    (∀ d, M.IsPair c (N.numeral 2) d →
      J (∃ s', M.Rel h d s' ∧ M.ConsSem s (N.numeral 2) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ d, M.IsPair c (N.numeral 4) d →
      J (∃ s', M.Rel h d s' ∧ M.ConsSem s (N.numeral 4) s' N.omega N.omega (N.numeral 0))) ∧
    (∀ q d₁ d₂, M.IsPair c (N.numeral 3) q → M.IsPair q d₁ d₂ →
      J (∃ s₁ s₂ s₁₂ n₁, M.Rel h d₁ s₁ ∧ M.Rel h d₂ s₂ ∧ (∀ k, M.mem k n₁ ↔ J (∃ x, M.Rel s₁ k x)) ∧
        M.AppSem A s₁ s₂ s₁₂ n₁ ∧ M.ConsSem s (N.numeral 3) s₁₂ N.omega N.omega (N.numeral 0)))

instance (A h c s : S) : Closed (N.EncClauses A h c s) := by
  unfold EncClauses
  infer_instance

theorem encSem_iff_at {A h : S} : N.EncSem A h ↔ ∀ c s, M.Rel h c s → N.EncClauses A h c s :=
  ⟨fun ⟨h0, h1, h2, h4, h3⟩ c s hr => ⟨fun q i j hq hij => h0 c s q i j hr hq hij,
      fun q i j hq hij => h1 c s q i j hr hq hij, fun d hd => h2 c s d hr hd,
      fun d hd => h4 c s d hr hd, fun q d₁ d₂ hq hd => h3 c s q d₁ d₂ hr hq hd⟩,
    fun h => ⟨fun c s q i j hr hq hij => (h c s hr).1 q i j hq hij,
      fun c s q i j hr hq hij => (h c s hr).2.1 q i j hq hij,
      fun c s d hr hd => (h c s hr).2.2.1 d hd, fun c s d hr hd => (h c s hr).2.2.2.1 d hd,
      fun c s q d₁ d₂ hr hq hd => (h c s hr).2.2.2.2 q d₁ d₂ hq hd⟩⟩

theorem encClauses_mono {A h h' c s : S} (hsub : ∀ x y, M.Rel h x y → M.Rel h' x y)
    (he : N.EncClauses A h c s) : N.EncClauses A h' c s := by
  obtain ⟨e0, e1, e2, e4, e3⟩ := he
  refine ⟨e0, e1, fun d hd => ?_, fun d hd => ?_, fun q d₁ d₂ hq hd => ?_⟩
  · jobtain ⟨s', hs', hc⟩ := e2 d hd
    exact ret ⟨s', hsub _ _ hs', hc⟩
  · jobtain ⟨s', hs', hc⟩ := e4 d hd
    exact ret ⟨s', hsub _ _ hs', hc⟩
  · jobtain ⟨s₁, s₂, s₁₂, n₁, h1, h2, h3, h4, h5⟩ := e3 q d₁ d₂ hq hd
    exact ret ⟨s₁, s₂, s₁₂, n₁, hsub _ _ h1, hsub _ _ h2, h3, h4, h5⟩

include noLast in
/-- **Completeness of the Polish-code relation**: in a limit stage above `ω`, every code `c` of a
formula `φ` has a relation `h` there satisfying `EncSem`, relating `c` to a code of
`(φ.enc).map numeral`. -/
theorem encSem_complete {μ : V} (hμ : M.o.IsLimit μ) (hom : M.o.lt N.om μ) {A : S}
    (hA : N.IsAddSet A) :
    ∀ (φ : Form) (c : S), N.IsCode c φ → J (∃ h s, M.stageLt μ h ∧ M.stageLt μ s ∧ N.EncSem A h ∧
      M.Rel h c s ∧ N.IsValCode s (φ.enc.map N.numeral)) := by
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
  have insEnc : ∀ {h h' c s : S}, N.EncSem A h →
      (∀ x y, M.Rel h' x y ↔ J (M.Rel h x y ∨ (x = c ∧ y = s))) → N.EncClauses A h' c s →
      N.EncSem A h' := by
    intro h h' c s he hh' hat
    refine N.encSem_iff_at.2 fun x y hr => ?_
    jcases (hh' x y).1 hr with hr | ⟨rfl, rfl⟩
    · exact N.encClauses_mono (fun a b hab => (hh' a b).2 (ret (Or.inl hab))) (N.encSem_iff_at.1 he x y hr)
    · exact hat
  have empty : N.EncSem A (N.numeral 0) :=
    N.encSem_iff_at.2 fun x y hr => by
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
    jobtain ⟨h₀, s₀, h₀μ, _, he₀, hr₀, hv₀⟩ := ih d hd
    jobtain ⟨s, hs, hsμ⟩ := N.exists_valCode hμ hom ((Form.neg φ).enc.map N.numeral) (numμ _)
    jobtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ret ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩)),
      hs⟩
    · exact absurd' (tagNe hcd hq' (by decide))
    · exact absurd' (tagNe hcd hq' (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcd hd'
      exact ret ⟨s₀, (hh _ _).2 (ret (Or.inl hr₀)), (N.consF_iff noLast hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact absurd' (tagNe hcd hd' (by decide))
    · exact absurd' (tagNe hcd hq' (by decide))
  | ex φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨h₀, s₀, h₀μ, _, he₀, hr₀, hv₀⟩ := ih d hd
    jobtain ⟨s, hs, hsμ⟩ := N.exists_valCode hμ hom ((Form.ex φ).enc.map N.numeral) (numμ _)
    jobtain ⟨h, hhμ, hh⟩ := ins h₀μ hcs hsμ
    refine ret ⟨h, s, hhμ, hsμ, insEnc he₀ hh ⟨fun q' i' j' hq' _ => ?_, fun q' i' j' hq' _ => ?_,
      fun d' hd' => ?_, fun d' hd' => ?_, fun q' d₁ d₂ hq' _ => ?_⟩, (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩)),
      hs⟩
    · exact absurd' (tagNe hcd hq' (by decide))
    · exact absurd' (tagNe hcd hq' (by decide))
    · exact absurd' (tagNe hcd hd' (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcd hd'
      exact ret ⟨s₀, (hh _ _).2 (ret (Or.inl hr₀)), (N.consF_iff noLast hv₀ (numω _)).2 (by
        simpa [Form.enc] using hs)⟩
    · exact absurd' (tagNe hcd hq' (by decide))
  | and φ ψ ih₁ ih₂ =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    jobtain ⟨h₁, s₁, h₁μ, _, he₁, hr₁, hv₁⟩ := ih₁ d₁ hd₁
    jobtain ⟨h₂, s₂, h₂μ, _, he₂, hr₂, hv₂⟩ := ih₂ d₂ hd₂
    jobtain ⟨h₀, hh₀, h₀μ⟩ := M.lim_union hμ h₁μ h₂μ
    have hR₀ : ∀ x y, M.Rel h₀ x y ↔ J (M.Rel h₁ x y ∨ M.Rel h₂ x y) := rel_union hh₀
    have he₀ : N.EncSem A h₀ := N.encSem_iff_at.2 fun x y hr => by
      jcases (hR₀ x y).1 hr with hr | hr
      · exact N.encClauses_mono (fun a b hab => (hR₀ a b).2 (ret (Or.inl hab))) (N.encSem_iff_at.1 he₁ x y hr)
      · exact N.encClauses_mono (fun a b hab => (hR₀ a b).2 (ret (Or.inr hab))) (N.encSem_iff_at.1 he₂ x y hr)
    let l₁ := φ.enc.map N.numeral
    let l₂ := ψ.enc.map N.numeral
    jobtain ⟨s₁₂, hs₁₂, _⟩ := N.exists_valCode hμ hom (l₁ ++ l₂) (fun y hy => by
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
      refine ret ⟨s₁, s₂, s₁₂, N.numeral l₁.length, (hh _ _).2 (ret (Or.inl ((hR₀ _ _).2 (ret (Or.inl hr₁))))),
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

end NatStages

end Constructible.Univ
