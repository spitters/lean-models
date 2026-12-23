/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.TripleFormula
import Constructible.WellOrder.Universe.TripleOrder

/-!
# The formula of the coded triple order, inside a universe

The general form of `Constructible.WellOrder.TripleFormula`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.

The formula `codeTripleLtF` over `[c, a, c', a', E, R]` means, in a stage holding the parameters, the order
of coded triples `CodeTripleLt` with the lengths given by the domains of the valuation codes (`sat_codeTripleLtF`,
`NatStages.codeTripleLtR_iff`), and `leastCodeTripleF` over `[x, c, a, DT, E, R]` means the least coded triple
`IsLeastCodeTriple` (`sat_leastCodeTripleF`, `NatStages.isLeastCodeTripleIn_iff`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form slexRelF codeTripleLtF renCT slexRelF_vlt inTripleSetF renLC leastCodeTripleF codeTripleLtF_vlt)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

variable (M) in
/-- `CodeTripleLt` with the domains of the valuation codes computed inside `L_δ`. -/
def CodeTripleLtR (δ : V) (E R c a c' a' : S) : Prop :=
  J (∃ n, M.stageLt δ n ∧ ∃ n', M.stageLt δ n' ∧
    (∀ i, M.stageLt δ i → (M.mem i n ↔ J (∃ x, M.stageLt δ x ∧ M.Rel a i x))) ∧
    (∀ i, M.stageLt δ i → (M.mem i n' ↔ J (∃ x, M.stageLt δ x ∧ M.Rel a' i x))) ∧
    M.CodeTripleLt E R c a c' a' n n')

instance (δ : V) (E R c a c' a' : S) : Closed (M.CodeTripleLtR δ E R c a c' a') := inferInstanceAs (Closed (J _))

variable (M) in
/-- `IsLeastCodeTriple` with the competitors and the order computed inside `L_δ`. -/
def IsLeastCodeTripleIn (δ : V) (DT E R x c a : S) : Prop :=
  M.InTripleSet DT x c a ∧ ∀ c', M.stageLt δ c' → ∀ a', M.stageLt δ a' → M.InTripleSet DT x c' a' →
    M.CodeTripleLtR δ E R c' a' c a → J False

instance (δ : V) (DT E R x c a : S) : Closed (M.IsLeastCodeTripleIn δ DT E R x c a) :=
  inferInstanceAs (Closed (M.InTripleSet DT x c a ∧ ∀ c', M.stageLt δ c' → ∀ a', M.stageLt δ a' →
    M.InTripleSet DT x c' a' → M.CodeTripleLtR δ E R c' a' c a → J False))

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- The entries of a pair in a stage are in the stage. -/
theorem pair_stageLt {δ : V} {p a b : S} (hp : M.stageLt δ p) (hpair : M.IsPair p a b) :
    M.stageLt δ a ∧ M.stageLt δ b := by
  jobtain ⟨sg, hsg⟩ := M.exists_single noLast a
  have hsp : M.mem sg p := (hpair sg).2 (ret (Or.inl hsg))
  jobtain ⟨u, hu, hbu⟩ := double_mem_pair noLast hpair
  exact ⟨M.trans_stage (M.trans_stage hp hsp) ((hsg a).2 rfl), M.trans_stage (M.trans_stage hp hu) hbu⟩

/-- **The formula of the coded triple order**: in a stage holding the parameters, `codeTripleLtF` means
`CodeTripleLtR`. -/
theorem sat_codeTripleLtF {δ : V} (c a c' a' E R : S) (hctx : ∀ x ∈ [c, a, c', a', E, R], M.stageLt δ x) :
    M.Sat δ codeTripleLtF [c, a, c', a', E, R] ↔ M.CodeTripleLtR δ E R c a c' a' := by
  have := M.eqS_closed
  have hrel := @sat_fRel_stage _ _ _ M noLast δ
  have hED : M.stageLt δ E := hctx E (by simp)
  have body : ∀ n n', M.stageLt δ n → M.stageLt δ n' →
      (SatR (M.stageLt δ) M.mem Eq (.and (.all (.iff (.mem 0 2) (.ex (Hierarchy.L.fRel 5 1 0))))
        (.and (.all (.iff (.mem 0 1) (.ex (Hierarchy.L.fRel 7 1 0))))
          (.or (.ex (.and (.mem 0 7) (Form.fPair 0 3 5))) (.and (.eq 2 4) (Form.rename renCT slexRelF)))))
        (n' :: n :: [c, a, c', a', E, R]) ↔
      ((∀ i, M.stageLt δ i → (M.mem i n ↔ J (∃ x, M.stageLt δ x ∧ M.Rel a i x))) ∧
        (∀ i, M.stageLt δ i → (M.mem i n' ↔ J (∃ x, M.stageLt δ x ∧ M.Rel a' i x))) ∧
        M.CodeTripleLt E R c a c' a' n n')) := by
    intro n n' hn hn'
    have h8 := cons_stageLt n' _ hn' (cons_stageLt n _ hn hctx)
    have domA : ∀ i, M.stageLt δ i →
        (SatR (M.stageLt δ) M.mem Eq (.iff (.mem 0 2) (.ex (Hierarchy.L.fRel 5 1 0))) (i :: n' :: n ::
          [c, a, c', a', E, R]) ↔ (M.mem i n ↔ J (∃ x, M.stageLt δ x ∧ M.Rel a i x))) := by
      intro i hi
      rw [SatR_iff, SatR_mem_at rfl rfl, SatR_ex]
      refine iff_congr Iff.rfl (J_congr (exists_congr fun x => and_congr_right fun hx => ?_))
      exact hrel _ 5 1 0 a i x (cons_stageLt x _ hx (cons_stageLt i _ hi h8)) rfl rfl rfl
    have domA' : ∀ i, M.stageLt δ i →
        (SatR (M.stageLt δ) M.mem Eq (.iff (.mem 0 1) (.ex (Hierarchy.L.fRel 7 1 0))) (i :: n' :: n ::
          [c, a, c', a', E, R]) ↔ (M.mem i n' ↔ J (∃ x, M.stageLt δ x ∧ M.Rel a' i x))) := by
      intro i hi
      rw [SatR_iff, SatR_mem_at rfl rfl, SatR_ex]
      refine iff_congr Iff.rfl (J_congr (exists_congr fun x => and_congr_right fun hx => ?_))
      exact hrel _ 7 1 0 a' i x (cons_stageLt x _ hx (cons_stageLt i _ hi h8)) rfl rfl rfl
    have pairP : ∀ p, M.stageLt δ p →
        (SatR (M.stageLt δ) M.mem Eq (.and (.mem 0 7) (Form.fPair 0 3 5)) (p :: n' :: n :: [c, a, c', a', E, R]) ↔
          M.mem p E ∧ M.IsPair p c c') := fun p hp =>
      and_congr (SatR_mem_at rfl rfl)
        (sat_fPair_stage noLast (p :: n' :: n :: [c, a, c', a', E, R]) 0 3 5 p c c' (cons_stageLt p _ hp h8)
          rfl rfl rfl)
    have slexP : SatR (M.stageLt δ) M.mem Eq (.and (.eq 2 4) (Form.rename renCT slexRelF))
        (n' :: n :: [c, a, c', a', E, R]) ↔ (c = c' ∧ M.SLexRel R a a' n n') :=
      and_congr (SatR_eq_at rfl rfl)
        ((SatR_rename_lt slexRelF 5 renCT [a, a', n, n', R] _ slexRelF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl)).trans
        (sat_slexRelF noLast a a' n n' R (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hctx _ (by simp)
          · exact hctx _ (by simp)
          · exact hn
          · exact hn'
          · exact hctx _ (by simp))))
    rw [SatR_and, SatR_and, SatR_all, SatR_all, SatR_or]
    refine and_congr (forall_congr' fun i => imp_congr_right fun hi => domA i hi)
      (and_congr (forall_congr' fun i => imp_congr_right fun hi => domA' i hi) ?_)
    unfold CodeTripleLt
    constructor
    · intro h
      jcases h with h | h
      · jobtain ⟨p, hp, h⟩ := h
        exact ret (Or.inl ⟨p, (pairP p hp).1 h⟩)
      · exact ret (Or.inr (slexP.1 h))
    · intro h
      jcases h with ⟨p, hpE, hpair⟩ | h
      · have hp := M.trans_stage hED hpE
        exact ret (Or.inl (ret ⟨p, hp, (pairP p hp).2 ⟨hpE, hpair⟩⟩))
      · exact ret (Or.inr (slexP.2 h))
  unfold codeTripleLtF CodeTripleLtR
  constructor
  · intro h
    jobtain ⟨n, hn, h⟩ := h
    jobtain ⟨n', hn', h⟩ := h
    exact ret ⟨n, hn, n', hn', (body n n' hn hn').1 h⟩
  · intro h
    jobtain ⟨n, hn, n', hn', h⟩ := h
    exact ret ⟨n, hn, ret ⟨n', hn', (body n n' hn hn').2 h⟩⟩

/-- Inside a stage holding `a` and `n`, the relativized domain condition is `IsDom`. -/
theorem isDom_rel_iff {δ : V} {a n : S} (ha : M.stageLt δ a) (hn : M.stageLt δ n) :
    (∀ i, M.stageLt δ i → (M.mem i n ↔ J (∃ x, M.stageLt δ x ∧ M.Rel a i x))) ↔ M.IsDom a n := by
  constructor
  · intro h i
    jcases Truth.em (M.stageLt δ i) with hi | hi
    · rw [h i hi]
      exact J_congr ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, (rel_stageLt noLast ha hx).2, hx⟩⟩
    · constructor
      · exact fun hm => absurd' (hi (M.trans_stage hn hm))
      · intro k
        jobtain ⟨x, hx⟩ := k
        exact absurd' (hi (rel_stageLt noLast ha hx).1)
  · intro h i _
    rw [h i]
    exact J_congr ⟨fun ⟨x, hx⟩ => ⟨x, (rel_stageLt noLast ha hx).2, hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩

/-- In a stage holding the context, `inTripleSetF` means `InTripleSet`. -/
theorem sat_inTripleSetF {δ : V} {l : List S} (hl : ∀ y ∈ l, M.stageLt δ y) {ix ic ia id : Nat}
    {x c a DT : S} (hx : l[ix]? = some x) (hc : l[ic]? = some c) (ha : l[ia]? = some a)
    (hd : l[id]? = some DT) :
    SatR (M.stageLt δ) M.mem Eq (inTripleSetF ix ic ia id) l ↔ M.InTripleSet DT x c a := by
  have hDT : M.stageLt δ DT := hl DT (List.mem_of_getElem? hd)
  have es : ∀ q p, M.stageLt δ q → M.stageLt δ p →
      (SatR (M.stageLt δ) M.mem Eq (.and (Form.fPair 1 (ix + 2) (ic + 2)) (.and (Form.fPair 0 1 (ia + 2))
        (.mem 0 (id + 2)))) (p :: q :: l) ↔ (M.IsPair q x c ∧ M.IsPair p q a ∧ M.mem p DT)) := by
    intro q p hq hp
    have h2 := cons_stageLt p _ hp (cons_stageLt q _ hq hl)
    exact and_congr
      (sat_fPair_stage noLast (p :: q :: l) 1 (ix + 2) (ic + 2) q x c h2 rfl (by simpa using hx) (by simpa using hc))
      (and_congr (sat_fPair_stage noLast (p :: q :: l) 0 1 (ia + 2) p q a h2 rfl rfl (by simpa using ha))
        (SatR_mem_at rfl (by simpa using hd)))
  unfold inTripleSetF InTripleSet
  constructor
  · intro h
    jobtain ⟨q, hq, h⟩ := h
    jobtain ⟨p, hp, h⟩ := h
    exact ret ⟨q, p, (es q p hq hp).1 h⟩
  · intro h
    jobtain ⟨q, p, hq, hp, hpm⟩ := h
    have hpD := M.trans_stage hDT hpm
    have hqD : M.stageLt δ q := (pair_stageLt noLast hpD hp).1
    exact ret ⟨q, hqD, ret ⟨p, hpD, (es q p hqD hpD).2 ⟨hq, hp, hpm⟩⟩⟩

/-- **The formula of the least coded triple**: in a stage holding the parameters, `leastCodeTripleF`
means `IsLeastCodeTripleIn`. -/
theorem sat_leastCodeTripleF {δ : V} (x c a DT E R : S) (hctx : ∀ y ∈ [x, c, a, DT, E, R], M.stageLt δ y) :
    M.Sat δ leastCodeTripleF [x, c, a, DT, E, R] ↔ M.IsLeastCodeTripleIn δ DT E R x c a := by
  unfold IsLeastCodeTripleIn leastCodeTripleF
  refine (SatR_and _ _ _).trans (and_congr (sat_inTripleSetF noLast hctx rfl rfl rfl rfl) ((SatR_all _ _).trans
    (forall_congr' fun c' => imp_congr_right fun hc' => (SatR_all _ _).trans
      (forall_congr' fun a' => imp_congr_right fun ha' => ?_))))
  have h8 := cons_stageLt a' _ ha' (cons_stageLt c' _ hc' hctx)
  exact (SatR_imp _ _ _).trans (imp_congr (sat_inTripleSetF noLast h8 rfl rfl rfl rfl) ((SatR_neg _ _).trans (imp_congr
    ((SatR_rename_lt codeTripleLtF 6 renLC [c', a', c, a, E, R] _ codeTripleLtF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)).trans
    (sat_codeTripleLtF noLast c' a' c a E R (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hc'
      · exact ha'
      all_goals exact hctx _ (by simp)))) Iff.rfl)))

/-- The entries of a triple in a set of `L_δ` lie in `L_δ`. -/
theorem inTripleSet_stage {δ : V} {DT x c a : S} (hDT : M.stageLt δ DT) (h : M.InTripleSet DT x c a) :
    M.stageLt δ x ∧ M.stageLt δ c ∧ M.stageLt δ a := by
  jobtain ⟨q, p, hq, hp, hpm⟩ := h
  obtain ⟨hqD, haD⟩ := pair_stageLt noLast (M.trans_stage hDT hpm) hp
  obtain ⟨hxD, hcD⟩ := pair_stageLt noLast hqD hq
  exact ⟨hxD, hcD, haD⟩

namespace NatStages

variable (N : M.NatStages)

/-- **Inside a stage holding the valuation codes and the numerals, `CodeTripleLtR` is
`CodeTripleLtD`.** -/
theorem codeTripleLtR_iff {δ : V} (hN : ∀ k, M.stageLt δ (N.numeral k)) {E R c a c' a' : S}
    {av av' : List S} (ha : N.IsValCode a av) (ha' : N.IsValCode a' av')
    (haδ : M.stageLt δ a) (ha'δ : M.stageLt δ a') :
    M.CodeTripleLtR δ E R c a c' a' ↔ M.CodeTripleLtD E R c a c' a' := by
  constructor
  · intro h
    jobtain ⟨n, hn, n', hn', h1, h2, h3⟩ := h
    exact ret ⟨n, n', (isDom_rel_iff noLast haδ hn).1 h1, (isDom_rel_iff noLast ha'δ hn').1 h2, h3⟩
  · intro h
    jobtain ⟨n, n', h1, h2, h3⟩ := h
    have hn : M.stageLt δ n := ((N.isDom_iff noLast ha n).1 h1) ▸ hN _
    have hn' : M.stageLt δ n' := ((N.isDom_iff noLast ha' n').1 h2) ▸ hN _
    exact ret ⟨n, hn, n', hn', (isDom_rel_iff noLast haδ hn).2 h1, (isDom_rel_iff noLast ha'δ hn').2 h2, h3⟩

/-- **Inside a stage holding `DT` and the numerals, `IsLeastCodeTripleIn` is `IsLeastCodeTriple`**, when the
third entries of the triples in `DT` are valuation codes. -/
theorem isLeastCodeTripleIn_iff {δ : V} (hN : ∀ k, M.stageLt δ (N.numeral k)) {DT E R x c a : S}
    (hDT : M.stageLt δ DT) (hv : ∀ x c a, M.InTripleSet DT x c a → J (∃ av, N.IsValCode a av)) :
    M.IsLeastCodeTripleIn δ DT E R x c a ↔ M.IsLeastCodeTriple DT E R x c a := by
  unfold IsLeastCodeTripleIn IsLeastCodeTriple
  refine and_congr_right fun h1 => ?_
  jobtain ⟨av, ha⟩ := hv x c a h1
  have haδ := (inTripleSet_stage noLast hDT h1).2.2
  constructor
  · intro h2 c' a' hin hlt
    jobtain ⟨av', ha'⟩ := hv x c' a' hin
    obtain ⟨-, hc'δ, ha'δ⟩ := inTripleSet_stage noLast hDT hin
    exact h2 c' hc'δ a' ha'δ hin ((N.codeTripleLtR_iff noLast hN ha' ha ha'δ haδ).2 hlt)
  · intro h2 c' _ a' _ hin hlt
    jobtain ⟨av', ha'⟩ := hv x c' a' hin
    obtain ⟨-, -, ha'δ⟩ := inTripleSet_stage noLast hDT hin
    exact h2 c' a' hin ((N.codeTripleLtR_iff noLast hN ha' ha ha'δ haδ).1 hlt)

end NatStages

end Constructible.Univ
