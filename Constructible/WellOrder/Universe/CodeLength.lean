/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.CodeLength
import Constructible.WellOrder.Universe.Addition

/-!
# The length of the Polish code of a formula, inside a universe

The general form of `Constructible.WellOrder.CodeLength`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. `IsAddSet` is in `Constructible.WellOrder.Universe.Statements`.

* `NatStages.LenSem A h`: the relation `h` assigns to codes of formulas the length of their Polish code;
* `NatStages.lenSem_sound`, `NatStages.lenSem_complete`.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ.NatStages

open Hierarchy (Form)
open Hierarchy.L (enc_length_and)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

instance (A : S) : Closed (N.IsAddSet A) := inferInstanceAs (Closed (∀ p, M.mem p A ↔ J _))

/-- `h` assigns to codes of formulas the lengths of their Polish codes: at every pair `(c, n)` of `h`, the clause for
the outermost constructor of the formula coded by `c` holds, and `h` has values at the codes of its immediate
subformulas. `A` is the graph of addition. -/
def LenSem (A h : S) : Prop :=
  (∀ c n q, M.Rel h c n → J (M.IsPair c (N.numeral 0) q ∨ M.IsPair c (N.numeral 1) q) → n = N.numeral 3) ∧
    (∀ c n d, M.Rel h c n → J (M.IsPair c (N.numeral 2) d ∨ M.IsPair c (N.numeral 4) d) →
      J (∃ m, M.Rel h d m ∧ M.IsSuccSet m n)) ∧
    (∀ c n q d₁ d₂, M.Rel h c n → M.IsPair c (N.numeral 3) q → M.IsPair q d₁ d₂ →
      J (∃ m₁ m₂ r q' p', M.Rel h d₁ m₁ ∧ M.Rel h d₂ m₂ ∧ M.IsPair q' m₁ m₂ ∧ M.IsPair p' q' r ∧
        M.mem p' A ∧ M.IsSuccSet r n))

instance (A h : S) : Closed (N.LenSem A h) := by
  have := M.eqS_closed
  unfold LenSem
  infer_instance

include noLast in
/-- **Soundness of the length relation.** -/
theorem lenSem_sound {A h : S} (hA : N.IsAddSet A) (hl : N.LenSem A h) :
    ∀ (φ : Form) (c n : S), N.IsCode c φ → M.Rel h c n → n = N.numeral φ.enc.length := by
  have := M.eqS_closed
  obtain ⟨hat, hun, hbin⟩ := hl
  intro φ
  induction φ with
  | mem i j =>
    intro c n hc hr
    jobtain ⟨q, hcq, _⟩ := hc
    exact hat c n q hr (ret (Or.inl hcq))
  | eq i j =>
    intro c n hc hr
    jobtain ⟨q, hcq, _⟩ := hc
    exact hat c n q hr (ret (Or.inr hcq))
  | neg φ ih =>
    intro c n hc hr
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨m, hm, hs⟩ := hun c n d hr (ret (Or.inl hcd))
    rw [ih d m hd hm] at hs
    rw [N.numeral_succ_unique hs]
    simp [Form.enc]
  | and φ ψ ih₁ ih₂ =>
    intro c n hc hr
    jobtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    jobtain ⟨m₁, m₂, r, q', p', hm₁, hm₂, hq', hp', hpA, hs⟩ := hbin c n q d₁ d₂ hr hcq hq
    rw [ih₁ d₁ m₁ hd₁ hm₁] at hq'
    rw [ih₂ d₂ m₂ hd₂ hm₂] at hq'
    jobtain ⟨a, b, q'', hq'', hp''⟩ := (hA p').1 hpA
    obtain ⟨hqq, hr'⟩ := M.pair_inj noLast hp' hp''
    subst hqq
    obtain ⟨ha, hb⟩ := M.pair_inj noLast hq' hq''
    jobtain rfl := N.numeral_injective ha
    jobtain rfl := N.numeral_injective hb
    subst hr'
    rw [N.numeral_succ_unique hs, enc_length_and]
  | ex φ ih =>
    intro c n hc hr
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨m, hm, hs⟩ := hun c n d hr (ret (Or.inr hcd))
    rw [ih d m hd hm] at hs
    rw [N.numeral_succ_unique hs]
    simp [Form.enc]

include noLast in
/-- The tag of a code is unique. -/
theorem codeTag_eq {c q q' : S} {a b : Nat} (h : M.IsPair c (N.numeral a) q)
    (h' : M.IsPair c (N.numeral b) q') : J (a = b) :=
  N.numeral_injective (M.pair_inj noLast h h').1

include noLast in
/-- Two tags of a code are not distinct. -/
theorem codeTag_ne {c q q' : S} {a b : Nat} (h : M.IsPair c (N.numeral a) q)
    (h' : M.IsPair c (N.numeral b) q') (hne : a ≠ b) : J False :=
  map hne (N.codeTag_eq noLast h h')

/-- The clauses of `LenSem` at one pair `(c, n)`. -/
def LenClauses (A h c n : S) : Prop :=
  (∀ q, J (M.IsPair c (N.numeral 0) q ∨ M.IsPair c (N.numeral 1) q) → n = N.numeral 3) ∧
    (∀ d, J (M.IsPair c (N.numeral 2) d ∨ M.IsPair c (N.numeral 4) d) →
      J (∃ m, M.Rel h d m ∧ M.IsSuccSet m n)) ∧
    (∀ q d₁ d₂, M.IsPair c (N.numeral 3) q → M.IsPair q d₁ d₂ →
      J (∃ m₁ m₂ r q' p', M.Rel h d₁ m₁ ∧ M.Rel h d₂ m₂ ∧ M.IsPair q' m₁ m₂ ∧ M.IsPair p' q' r ∧
        M.mem p' A ∧ M.IsSuccSet r n))

instance (A h c n : S) : Closed (N.LenClauses A h c n) := by
  have := M.eqS_closed
  unfold LenClauses
  infer_instance

theorem lenSem_iff_at {A h : S} : N.LenSem A h ↔ ∀ c n, M.Rel h c n → N.LenClauses A h c n :=
  ⟨fun ⟨h1, h2, h3⟩ c n hr => ⟨fun q hq => h1 c n q hr hq, fun d hd => h2 c n d hr hd,
      fun q d₁ d₂ hq hd => h3 c n q d₁ d₂ hr hq hd⟩,
    fun h => ⟨fun c n q hr hq => (h c n hr).1 q hq, fun c n d hr hd => (h c n hr).2.1 d hd,
      fun c n q d₁ d₂ hr hq hd => (h c n hr).2.2 q d₁ d₂ hq hd⟩⟩

/-- `LenClauses` is monotone in the relation. -/
theorem lenClauses_mono {A h h' c n : S} (hsub : ∀ x y, M.Rel h x y → M.Rel h' x y)
    (hl : N.LenClauses A h c n) : N.LenClauses A h' c n := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨h1, fun d hd => ?_, fun q d₁ d₂ hq hd => ?_⟩
  · jobtain ⟨m, hm, hs⟩ := h2 d hd
    exact ret ⟨m, hsub _ _ hm, hs⟩
  · jobtain ⟨m₁, m₂, r, q', p', hm₁, hm₂, hq', hp', hpA, hs⟩ := h3 q d₁ d₂ hq hd
    exact ret ⟨m₁, m₂, r, q', p', hsub _ _ hm₁, hsub _ _ hm₂, hq', hp', hpA, hs⟩

end Constructible.Univ.NatStages

namespace Constructible.Univ

open Truth

variable [Truth] {V S : Type u} (M : Univ V S) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- Inserting the pair `(c, s)` into a relation, in a limit stage. -/
theorem lim_insert_pair {μ : V} (hμ : M.o.IsLimit μ) {h c s : S} (hh : M.stageLt μ h) (hc : M.stageLt μ c)
    (hs : M.stageLt μ s) :
    J (∃ h', M.stageLt μ h' ∧ ∀ x y, M.Rel h' x y ↔ J (M.Rel h x y ∨ (x = c ∧ y = s))) := by
  have := M.eqS_closed
  jobtain ⟨p, hp, hpμ⟩ := M.lim_pair hμ hc hs
  jobtain ⟨h', hh', hh'μ⟩ := M.lim_insert hμ hh hpμ
  refine ret ⟨h', hh'μ, fun x y => ?_⟩
  constructor
  · intro k
    jobtain ⟨p', hp', hpair⟩ := k
    jcases (hh' p').1 hp' with h1 | rfl
    · exact ret (Or.inl (ret ⟨p', h1, hpair⟩))
    · obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hpair hp
      exact ret (Or.inr ⟨rfl, rfl⟩)
  · intro k
    jcases k with k | ⟨rfl, rfl⟩
    · jobtain ⟨p', hp', hpair⟩ := k
      exact ret ⟨p', (hh' p').2 (ret (Or.inl hp')), hpair⟩
    · exact ret ⟨p, (hh' p).2 (ret (Or.inr rfl)), hp⟩

end Constructible.Univ

namespace Constructible.Univ.NatStages

open Hierarchy (Form)
open Hierarchy.L (enc_length_and)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S} (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast in
/-- **Completeness of the length relation**: in a limit stage above `ω`, every code `c` of a
formula `φ` has a relation `h` there satisfying `LenSem` with `h(c) = numeral (φ.enc.length)`. -/
theorem lenSem_complete {μ : V} (hμ : M.o.IsLimit μ) (hom : M.o.lt N.om μ) {A : S}
    (hA : N.IsAddSet A) :
    ∀ (φ : Form) (c : S), N.IsCode c φ → J (∃ h, M.stageLt μ h ∧ N.LenSem A h ∧
      M.Rel h c (N.numeral φ.enc.length)) := by
  have := M.eqS_closed
  have hN : ∀ k, M.stageLt μ (N.numeral k) := N.numeral_stage_om hom
  have hcμ := N.code_stage hμ hom
  -- inserting `(c, numeral n)` into a relation
  have ins : ∀ {h c : S} (n : Nat), M.stageLt μ h → M.stageLt μ c →
      J (∃ h', M.stageLt μ h' ∧ (∀ x y, M.Rel h' x y ↔ J (M.Rel h x y ∨ (x = c ∧ y = N.numeral n)))) :=
    fun n hh hc => M.lim_insert_pair noLast hμ hh hc (hN n)
  -- the insertion keeps `LenSem` when the new pair satisfies the clauses
  have insLen : ∀ {h h' c : S} {n : Nat}, N.LenSem A h →
      (∀ x y, M.Rel h' x y ↔ J (M.Rel h x y ∨ (x = c ∧ y = N.numeral n))) →
      N.LenClauses A h' c (N.numeral n) → N.LenSem A h' := by
    intro h h' c n hl hh' hat
    refine N.lenSem_iff_at.2 fun x y hr => ?_
    jcases (hh' x y).1 hr with hr | ⟨rfl, rfl⟩
    · exact N.lenClauses_mono (fun a b hab => (hh' a b).2 (ret (Or.inl hab))) (N.lenSem_iff_at.1 hl x y hr)
    · exact hat
  have empty : N.LenSem A (N.numeral 0) :=
    N.lenSem_iff_at.2 fun x y hr => by
      jobtain ⟨p, hp, _⟩ := hr
      exact absurd' (N.numeral_zero p hp)
  have tagNe : ∀ {c q q' : S} {a b : Nat}, M.IsPair c (N.numeral a) q → M.IsPair c (N.numeral b) q' →
      a ≠ b → J False := fun h h' hne => N.codeTag_ne noLast h h' hne
  intro φ
  induction φ with
  | mem i j =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨q, hcq, _⟩ := hc
    jobtain ⟨h, hhμ, hh⟩ := ins (h := N.numeral 0) (c := c) 3 (hN 0) hcs
    refine ret ⟨h, hhμ, insLen empty hh ⟨fun _ _ => rfl, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩,
      (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩))⟩
    · jcases hd with hd | hd
      · exact absurd' (tagNe hcq hd (by decide))
      · exact absurd' (tagNe hcq hd (by decide))
    · exact absurd' (tagNe hcq hq' (by decide))
  | eq i j =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨q, hcq, _⟩ := hc
    jobtain ⟨h, hhμ, hh⟩ := ins (h := N.numeral 0) (c := c) 3 (hN 0) hcs
    refine ret ⟨h, hhμ, insLen empty hh ⟨fun _ _ => rfl, fun d hd => ?_, fun q' d₁ d₂ hq' _ => ?_⟩,
      (hh _ _).2 (ret (Or.inr ⟨rfl, rfl⟩))⟩
    · jcases hd with hd | hd
      · exact absurd' (tagNe hcq hd (by decide))
      · exact absurd' (tagNe hcq hd (by decide))
    · exact absurd' (tagNe hcq hq' (by decide))
  | neg φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨h₀, h₀μ, hl₀, hr₀⟩ := ih d hd
    jobtain ⟨h, hhμ, hh⟩ := ins (h := h₀) (c := c) (φ.enc.length + 1) h₀μ hcs
    refine ret ⟨h, hhμ, insLen hl₀ hh ⟨fun q hq => ?_, fun d' hd' => ?_, fun q d₁ d₂ hq _ => ?_⟩,
      (hh _ _).2 (ret (Or.inr ⟨rfl, by simp [Form.enc]⟩))⟩
    · jcases hq with hq | hq
      · exact absurd' (tagNe hcd hq (by decide))
      · exact absurd' (tagNe hcd hq (by decide))
    · jcases hd' with hd' | hd'
      · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcd hd'
        exact ret ⟨_, (hh _ _).2 (ret (Or.inl hr₀)), N.isSuccSet_numeral_succ _⟩
      · exact absurd' (tagNe hcd hd' (by decide))
    · exact absurd' (tagNe hcd hq (by decide))
  | ex φ ih =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨d, hcd, hd⟩ := hc
    jobtain ⟨h₀, h₀μ, hl₀, hr₀⟩ := ih d hd
    jobtain ⟨h, hhμ, hh⟩ := ins (h := h₀) (c := c) (φ.enc.length + 1) h₀μ hcs
    refine ret ⟨h, hhμ, insLen hl₀ hh ⟨fun q hq => ?_, fun d' hd' => ?_, fun q d₁ d₂ hq _ => ?_⟩,
      (hh _ _).2 (ret (Or.inr ⟨rfl, by simp [Form.enc]⟩))⟩
    · jcases hq with hq | hq
      · exact absurd' (tagNe hcd hq (by decide))
      · exact absurd' (tagNe hcd hq (by decide))
    · jcases hd' with hd' | hd'
      · exact absurd' (tagNe hcd hd' (by decide))
      · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcd hd'
        exact ret ⟨_, (hh _ _).2 (ret (Or.inl hr₀)), N.isSuccSet_numeral_succ _⟩
    · exact absurd' (tagNe hcd hq (by decide))
  | and φ ψ ih₁ ih₂ =>
    intro c hc
    have hcs := hcμ _ c hc
    jobtain ⟨q, d₁, d₂, hcq, hq, hd₁, hd₂⟩ := hc
    jobtain ⟨h₁, h₁μ, hl₁, hr₁⟩ := ih₁ d₁ hd₁
    jobtain ⟨h₂, h₂μ, hl₂, hr₂⟩ := ih₂ d₂ hd₂
    jobtain ⟨h₀, hh₀, h₀μ⟩ := M.lim_union hμ h₁μ h₂μ
    have hR₀ : ∀ x y, M.Rel h₀ x y ↔ J (M.Rel h₁ x y ∨ M.Rel h₂ x y) := M.rel_union hh₀
    have hl₀ : N.LenSem A h₀ := N.lenSem_iff_at.2 fun x y hr => by
      jcases (hR₀ x y).1 hr with hr | hr
      · exact N.lenClauses_mono (fun a b hab => (hR₀ a b).2 (ret (Or.inl hab))) (N.lenSem_iff_at.1 hl₁ x y hr)
      · exact N.lenClauses_mono (fun a b hab => (hR₀ a b).2 (ret (Or.inr hab))) (N.lenSem_iff_at.1 hl₂ x y hr)
    jobtain ⟨h, hhμ, hh⟩ := ins (h := h₀) (c := c) (φ.enc.length + ψ.enc.length + 1) h₀μ hcs
    refine ret ⟨h, hhμ, insLen hl₀ hh ⟨fun q' hq' => ?_, fun d' hd' => ?_, fun q' d₁' d₂' hq' hd' => ?_⟩,
      (hh _ _).2 (ret (Or.inr ⟨rfl, by rw [enc_length_and]⟩))⟩
    · jcases hq' with hq' | hq'
      · exact absurd' (tagNe hcq hq' (by decide))
      · exact absurd' (tagNe hcq hq' (by decide))
    · jcases hd' with hd' | hd'
      · exact absurd' (tagNe hcq hd' (by decide))
      · exact absurd' (tagNe hcq hd' (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hcq hq'
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hd'
      jobtain ⟨q'', hq''⟩ := M.exists_pair noLast (N.numeral φ.enc.length) (N.numeral ψ.enc.length)
      jobtain ⟨p', hp'⟩ := M.exists_pair noLast q'' (N.numeral (φ.enc.length + ψ.enc.length))
      exact ret ⟨_, _, _, q'', p', (hh _ _).2 (ret (Or.inl ((hR₀ _ _).2 (ret (Or.inl hr₁))))),
        (hh _ _).2 (ret (Or.inl ((hR₀ _ _).2 (ret (Or.inr hr₂))))), hq'', hp',
        (hA p').2 (ret ⟨_, _, q'', hq'', hp'⟩), N.isSuccSet_numeral_succ _⟩

end Constructible.Univ.NatStages
