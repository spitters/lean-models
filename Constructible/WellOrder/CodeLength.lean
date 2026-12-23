/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Addition

/-!
# The length of the Polish code of a formula, inside `L W`

`Form.lt` compares first the lengths of the codes `Form.enc`. `L.LenSem S A h` says that the relation `h`
assigns to codes of formulas the length of their Polish code, by the clauses `3` for atoms,
`m + 1` for `¬` and `∃`, `m₁ + m₂ + 1` for `∧` (the sum read from the addition graph `A`,
`L.exists_addSet`), and that `h` is defined on the immediate subcodes of its arguments.

* `L.lenSem_sound`: **if `LenSem` holds and `h` relates the code of `φ` to `n`, then
  `n = numeral (φ.enc.length)`**;
* `L.lenSem_complete`: in a limit stage above `ω`, such an `h` exists for every code.

Counterpart: Devlin, *Constructibility*, I.9 (the formalized syntax); Paulson, Isabelle/ZF
`Formula.thy` (`depth`, `length` of formulas).
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `A` is the graph of addition on the numerals. -/
def IsAddSet (A : L o) : Prop :=
  ∀ p, mem o p A ↔ ∃ a b q, IsPair o q (numeral S a) (numeral S b) ∧ IsPair o p q (numeral S (a + b))

/-- `h` assigns to codes the lengths of their Polish codes (clauses and closure). -/
def LenSem (A h : L o) : Prop :=
  (∀ c n q, Rel o h c n → (IsPair o c (numeral S 0) q ∨ IsPair o c (numeral S 1) q) →
      n = numeral S 3) ∧
    (∀ c n d, Rel o h c n → (IsPair o c (numeral S 2) d ∨ IsPair o c (numeral S 4) d) →
      ∃ m, Rel o h d m ∧ IsSuccSet o m n) ∧
    (∀ c n q d₁ d₂, Rel o h c n → IsPair o c (numeral S 3) q → IsPair o q d₁ d₂ →
      ∃ m₁ m₂ r q' p', Rel o h d₁ m₁ ∧ Rel o h d₂ m₂ ∧ IsPair o q' m₁ m₂ ∧ IsPair o p' q' r ∧
        mem o p' A ∧ IsSuccSet o r n)

theorem enc_length_and (φ ψ : Form) :
    (Form.and φ ψ).enc.length = φ.enc.length + ψ.enc.length + 1 := by
  simp [Form.enc, List.length_append]

include em noLast in
/-- **Soundness of the length relation.** -/
theorem lenSem_sound {A h : L o} (hA : IsAddSet S A) (hl : LenSem S A h) :
    ∀ (φ : Form) (c n : L o), IsCode S c φ → Rel o h c n → n = numeral S φ.enc.length := by
  obtain ⟨hat, hun, hbin⟩ := hl
  intro φ
  induction φ with
  | mem i j =>
    rintro c n ⟨q, hcq, _⟩ hr
    exact hat c n q hr (Or.inl hcq)
  | eq i j =>
    rintro c n ⟨q, hcq, _⟩ hr
    exact hat c n q hr (Or.inr hcq)
  | neg φ ih =>
    rintro c n ⟨d, hcd, hd⟩ hr
    obtain ⟨m, hm, hs⟩ := hun c n d hr (Or.inl hcd)
    rw [ih d m hd hm] at hs
    rw [numeral_succ_unique em S hs]
    simp [Form.enc]
  | and φ ψ ih₁ ih₂ =>
    rintro c n ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ hr
    obtain ⟨m₁, m₂, r, q', p', hm₁, hm₂, hq', hp', hpA, hs⟩ := hbin c n q d₁ d₂ hr hcq hq
    rw [ih₁ d₁ m₁ hd₁ hm₁] at hq'
    rw [ih₂ d₂ m₂ hd₂ hm₂] at hq'
    obtain ⟨a, b, q'', hq'', hp''⟩ := (hA p').1 hpA
    obtain ⟨hqq, hr'⟩ := pair_inj o em noLast hp' hp''
    subst hqq
    obtain ⟨ha, hb⟩ := pair_inj o em noLast hq' hq''
    obtain rfl := numeral_injective S em ha
    obtain rfl := numeral_injective S em hb
    subst hr'
    rw [numeral_succ_unique em S hs, enc_length_and]
  | ex φ ih =>
    rintro c n ⟨d, hcd, hd⟩ hr
    obtain ⟨m, hm, hs⟩ := hun c n d hr (Or.inr hcd)
    rw [ih d m hd hm] at hs
    rw [numeral_succ_unique em S hs]
    simp [Form.enc]

include em noLast in
/-- The tag of a code is unique. -/
theorem codeTag_eq {c q q' : L o} {a b : Nat} (h : IsPair o c (numeral S a) q)
    (h' : IsPair o c (numeral S b) q') : a = b :=
  numeral_injective S em (pair_inj o em noLast h h').1

/-- The clauses of `LenSem` at one pair `(c, n)`. -/
def LenClauses (A h c n : L o) : Prop :=
  (∀ q, (IsPair o c (numeral S 0) q ∨ IsPair o c (numeral S 1) q) → n = numeral S 3) ∧
    (∀ d, (IsPair o c (numeral S 2) d ∨ IsPair o c (numeral S 4) d) →
      ∃ m, Rel o h d m ∧ IsSuccSet o m n) ∧
    (∀ q d₁ d₂, IsPair o c (numeral S 3) q → IsPair o q d₁ d₂ →
      ∃ m₁ m₂ r q' p', Rel o h d₁ m₁ ∧ Rel o h d₂ m₂ ∧ IsPair o q' m₁ m₂ ∧ IsPair o p' q' r ∧
        mem o p' A ∧ IsSuccSet o r n)

theorem lenSem_iff_at {A h : L o} : LenSem S A h ↔ ∀ c n, Rel o h c n → LenClauses S A h c n :=
  ⟨fun ⟨h1, h2, h3⟩ c n hr => ⟨fun q hq => h1 c n q hr hq, fun d hd => h2 c n d hr hd,
      fun q d₁ d₂ hq hd => h3 c n q d₁ d₂ hr hq hd⟩,
    fun h => ⟨fun c n q hr hq => (h c n hr).1 q hq, fun c n d hr hd => (h c n hr).2.1 d hd,
      fun c n q d₁ d₂ hr hq hd => (h c n hr).2.2 q d₁ d₂ hq hd⟩⟩

/-- `LenClauses` is monotone in the relation. -/
theorem lenClauses_mono {A h h' c n : L o} (hsub : ∀ x y, Rel o h x y → Rel o h' x y)
    (hl : LenClauses S A h c n) : LenClauses S A h' c n := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨h1, fun d hd => ?_, fun q d₁ d₂ hq hd => ?_⟩
  · obtain ⟨m, hm, hs⟩ := h2 d hd
    exact ⟨m, hsub _ _ hm, hs⟩
  · obtain ⟨m₁, m₂, r, q', p', hm₁, hm₂, hq', hp', hpA, hs⟩ := h3 q d₁ d₂ hq hd
    exact ⟨m₁, m₂, r, q', p', hsub _ _ hm₁, hsub _ _ hm₂, hq', hp', hpA, hs⟩

include em noLast in
/-- **Completeness of the length relation**: in a limit stage above `ω`, every code `c` of a
formula `φ` has a relation `h` there satisfying `LenSem` with `h(c) = numeral (φ.enc.length)`. -/
theorem lenSem_complete {μ : W} (hμ : o.IsLimit μ) (hom : o.lt S.om μ) {A : L o}
    (hA : IsAddSet S A) :
    ∀ (φ : Form) (c : L o), IsCode S c φ → ∃ h, stageLt o μ h ∧ LenSem S A h ∧
      Rel o h c (numeral S φ.enc.length) := by
  have hN : ∀ k, stageLt o μ (numeral S k) := numeral_lt hom
  have hcμ := code_stage em S hμ hom
  -- inserting `(c, numeral n)` into a relation
  have ins : ∀ {h c : L o} (n : Nat), stageLt o μ h → stageLt o μ c →
      ∃ h', stageLt o μ h' ∧ (∀ x y, Rel o h' x y ↔ Rel o h x y ∨ (x = c ∧ y = numeral S n)) := by
    intro h c n hh hc
    obtain ⟨p, hp, hpμ⟩ := lim_pair o em hμ hc (hN n)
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
  -- the insertion keeps `LenSem` when the new pair satisfies the clauses
  have insLen : ∀ {h h' c : L o} {n : Nat}, LenSem S A h →
      (∀ x y, Rel o h' x y ↔ Rel o h x y ∨ (x = c ∧ y = numeral S n)) →
      LenClauses S A h' c (numeral S n) → LenSem S A h' := by
    intro h h' c n hl hh' hat
    refine (lenSem_iff_at S).2 fun x y hr => ?_
    rcases (hh' x y).1 hr with hr | ⟨rfl, rfl⟩
    · exact lenClauses_mono S (fun a b hab => (hh' a b).2 (Or.inl hab)) ((lenSem_iff_at S).1 hl x y hr)
    · exact hat
  have empty : LenSem S A (numeral S 0) :=
    (lenSem_iff_at S).2 fun x y ⟨p, hp, _⟩ => absurd hp (not_mem_numeral_zero S p)
  have tagNe : ∀ {c q q' : L o} {a b : Nat}, IsPair o c (numeral S a) q → IsPair o c (numeral S b) q' →
      a ≠ b → False := fun h h' hne => hne (codeTag_eq em noLast S h h')
  intro φ
  induction φ with
  | mem i j =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨q, hcq, _⟩ := hc
    obtain ⟨h, hhμ, hh⟩ := ins (h := numeral S 0) (c := c) 3 (hN 0) hcs
    refine ⟨h, hhμ, insLen empty hh ⟨fun _ _ => rfl, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩,
      (hh _ _).2 (Or.inr ⟨rfl, rfl⟩)⟩
    · rcases hd with hd | hd
      · exact (tagNe hcq hd (by decide)).elim
      · exact (tagNe hcq hd (by decide)).elim
    · exact (tagNe hcq hq' (by decide)).elim
  | eq i j =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨q, hcq, _⟩ := hc
    obtain ⟨h, hhμ, hh⟩ := ins (h := numeral S 0) (c := c) 3 (hN 0) hcs
    refine ⟨h, hhμ, insLen empty hh ⟨fun _ _ => rfl, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩,
      (hh _ _).2 (Or.inr ⟨rfl, rfl⟩)⟩
    · rcases hd with hd | hd
      · exact (tagNe hcq hd (by decide)).elim
      · exact (tagNe hcq hd (by decide)).elim
    · exact (tagNe hcq hq' (by decide)).elim
  | neg φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨d, hcd, hd⟩ := hc
    obtain ⟨h₀, h₀μ, hl₀, hr₀⟩ := ih d hd
    obtain ⟨h, hhμ, hh⟩ := ins (h := h₀) (c := c) (φ.enc.length + 1) h₀μ hcs
    refine ⟨h, hhμ, insLen hl₀ hh ⟨fun q hq => ?_, fun d' hd' => ?_, fun q d₁ d₂ hq _ => ?_⟩,
      (hh _ _).2 (Or.inr ⟨rfl, by simp [Form.enc]⟩)⟩
    · rcases hq with hq | hq
      · exact (tagNe hcd hq (by decide)).elim
      · exact (tagNe hcd hq (by decide)).elim
    · rcases hd' with hd' | hd'
      · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcd hd'
        exact ⟨_, (hh _ _).2 (Or.inl hr₀), isSuccSet_numeral_succ em S _⟩
      · exact (tagNe hcd hd' (by decide)).elim
    · exact (tagNe hcd hq (by decide)).elim
  | ex φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨d, hcd, hd⟩ := hc
    obtain ⟨h₀, h₀μ, hl₀, hr₀⟩ := ih d hd
    obtain ⟨h, hhμ, hh⟩ := ins (h := h₀) (c := c) (φ.enc.length + 1) h₀μ hcs
    refine ⟨h, hhμ, insLen hl₀ hh ⟨fun q hq => ?_, fun d' hd' => ?_, fun q d₁ d₂ hq _ => ?_⟩,
      (hh _ _).2 (Or.inr ⟨rfl, by simp [Form.enc]⟩)⟩
    · rcases hq with hq | hq
      · exact (tagNe hcd hq (by decide)).elim
      · exact (tagNe hcd hq (by decide)).elim
    · rcases hd' with hd' | hd'
      · exact (tagNe hcd hd' (by decide)).elim
      · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcd hd'
        exact ⟨_, (hh _ _).2 (Or.inl hr₀), isSuccSet_numeral_succ em S _⟩
    · exact (tagNe hcd hq (by decide)).elim
  | and φ ψ ih₁ ih₂ =>
    intro c hc
    have hcs := hcμ _ c hc
    obtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    obtain ⟨h₁, h₁μ, hl₁, hr₁⟩ := ih₁ d₁ hd₁
    obtain ⟨h₂, h₂μ, hl₂, hr₂⟩ := ih₂ d₂ hd₂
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
    have hl₀ : LenSem S A h₀ := (lenSem_iff_at S).2 fun x y hr => by
      rcases (hR₀ x y).1 hr with hr | hr
      · exact lenClauses_mono S (fun a b hab => (hR₀ a b).2 (Or.inl hab)) ((lenSem_iff_at S).1 hl₁ x y hr)
      · exact lenClauses_mono S (fun a b hab => (hR₀ a b).2 (Or.inr hab)) ((lenSem_iff_at S).1 hl₂ x y hr)
    obtain ⟨h, hhμ, hh⟩ := ins (h := h₀) (c := c) (φ.enc.length + ψ.enc.length + 1) h₀μ hcs
    refine ⟨h, hhμ, insLen hl₀ hh ⟨fun q' hq' => ?_, fun d' hd' => ?_, fun q' d₁' d₂' hq' hd' => ?_⟩,
      (hh _ _).2 (Or.inr ⟨rfl, by rw [enc_length_and]⟩)⟩
    · rcases hq' with hq' | hq'
      · exact (tagNe hcq hq' (by decide)).elim
      · exact (tagNe hcq hq' (by decide)).elim
    · rcases hd' with hd' | hd'
      · exact (tagNe hcq hd' (by decide)).elim
      · exact (tagNe hcq hd' (by decide)).elim
    · obtain ⟨_, rfl⟩ := pair_inj o em noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hq hd'
      obtain ⟨q'', hq''⟩ := exists_pair o em noLast (numeral S φ.enc.length) (numeral S ψ.enc.length)
      obtain ⟨p', hp'⟩ := exists_pair o em noLast q'' (numeral S (φ.enc.length + ψ.enc.length))
      exact ⟨_, _, _, q'', p', (hh _ _).2 (Or.inl ((hR₀ _ _).2 (Or.inl hr₁))),
        (hh _ _).2 (Or.inl ((hR₀ _ _).2 (Or.inr hr₂))), hq'', hp',
        (hA p').2 ⟨_, _, q'', hq'', hp'⟩, isSuccSet_numeral_succ em S _⟩

end L

end Constructible.Hierarchy
