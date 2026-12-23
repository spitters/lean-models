/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.SuccessorFormula
import Constructible.WellOrder.Universe.TripleFormula

/-!
# The formula of the successor step of the order, inside a universe

The general form of `Constructible.WellOrder.SuccessorFormula`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`.

The formula `succLtF` over `[x, y, A, DT, E, R]` means, in a stage holding the parameters, the
successor step `SuccLt` of the order `M.lt` (`NatStages.succLt_iff`) with the stage `L_w` given as the set `A`
(`sat_succLtF`, `NatStages.succLtR_iff`). By separation in a limit stage holding the parameters, the successor step
is a set: a set agreeing with `M.lt` on `L_w` yields one agreeing with `M.lt` on `L_{w+1}`
(`NatStages.exists_succLtSet`). At a limit, the union of such sets for cofinally many earlier stages is such a set
(`exactLt_union`). The hypothesis `hcode` says that every finite list of elements of `L_w` has a valuation code.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form codeTripleLtF codeTripleLtF_vlt leastCodeTripleF leastCodeTripleF_vlt succLtF succLtF_vlt
  succSetF renSA renSB renSC renSS)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

variable (M) in
/-- `SuccLt` with `L_w` given as `A` and the least triples and their order computed inside `L_δ`. -/
def SuccLtR (δ : V) (A DT E R x y : S) : Prop :=
  J ((M.mem x A ∧ M.mem y A ∧ M.Rel R x y) ∨ (M.mem x A ∧ (M.mem y A → J False)) ∨
    ((M.mem x A → J False) ∧ (M.mem y A → J False) ∧ ∃ c, M.stageLt δ c ∧ ∃ a, M.stageLt δ a ∧
      ∃ c', M.stageLt δ c' ∧ ∃ a', M.stageLt δ a' ∧ (M.IsLeastCodeTripleIn δ DT E R x c a ∧
        M.IsLeastCodeTripleIn δ DT E R y c' a' ∧ M.CodeTripleLtR δ E R c a c' a')))

instance (δ : V) (A DT E R x y : S) : Closed (M.SuccLtR δ A DT E R x y) := inferInstanceAs (Closed (J _))

variable (M) in
/-- `R` is exactly the order on `L_w`: its elements are the pairs `(x, y)` of `L_w` with `M.lt x y`. -/
def ExactLt (w : V) (R : S) : Prop :=
  ∀ p, M.mem p R ↔ J (∃ x y, M.stageLt w x ∧ M.stageLt w y ∧ M.IsPair p x y ∧ M.lt x y)

instance (w : V) (R : S) : Closed (M.ExactLt w R) := inferInstanceAs (Closed (∀ p, M.mem p R ↔ J _))

/-- **The limit step of the order**: for a limit `μ`, the union `U` of a set `Q` of sets, each exactly
the order on some `L_w` with `w < μ` and cofinal below `μ`, is exactly the order on `L_μ`. -/
theorem exactLt_union {μ : V} (hμ : M.o.IsLimit μ) {Q U : S}
    (hQ : ∀ R, M.mem R Q → J (∃ w, M.o.lt w μ ∧ M.ExactLt w R))
    (hcov : ∀ v, M.o.lt v μ → J (∃ R w, M.mem R Q ∧ M.o.le v w ∧ M.ExactLt w R))
    (hU : ∀ p, M.mem p U ↔ J (∃ R, M.mem R Q ∧ M.mem p R)) : M.ExactLt μ U := by
  intro p
  rw [hU p]
  constructor
  · intro h
    jobtain ⟨R, hRQ, hp⟩ := h
    jobtain ⟨w, hwμ, hR⟩ := hQ R hRQ
    jobtain ⟨x, y, hx, hy, hpair, hlt⟩ := (hR p).1 hp
    exact ret ⟨x, y, M.stageLt_mono (M.o.le_of_lt hwμ) hx, M.stageLt_mono (M.o.le_of_lt hwμ) hy, hpair, hlt⟩
  · intro h
    jobtain ⟨x, y, hx, hy, hpair, hlt⟩ := h
    jobtain ⟨v, hvμ, hxv, hyv⟩ := M.lim_stage2 hμ hx hy
    jobtain ⟨R, w, hRQ, hvw, hR⟩ := hcov v hvμ
    exact ret ⟨R, hRQ, (hR p).2 (ret ⟨x, y, M.stageLt_mono hvw hxv, M.stageLt_mono hvw hyv, hpair, hlt⟩)⟩

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **The formula of the successor step**: in a stage holding the parameters, `succLtF` means
`SuccLtR`. -/
theorem sat_succLtF {δ : V} (x y A DT E R : S) (hctx : ∀ z ∈ [x, y, A, DT, E, R], M.stageLt δ z) :
    M.Sat δ succLtF [x, y, A, DT, E, R] ↔ M.SuccLtR δ A DT E R x y := by
  have e1 : SatR (M.stageLt δ) M.mem Eq (.and (.mem 0 2) (.and (.mem 1 2) (Hierarchy.L.fRel 5 0 1)))
      [x, y, A, DT, E, R] ↔ (M.mem x A ∧ M.mem y A ∧ M.Rel R x y) :=
    and_congr (SatR_mem_at rfl rfl) (and_congr (SatR_mem_at rfl rfl)
      (sat_fRel_stage noLast _ 5 0 1 R x y hctx rfl rfl rfl))
  have e2 : SatR (M.stageLt δ) M.mem Eq (.and (.mem 0 2) (.neg (.mem 1 2)))
      [x, y, A, DT, E, R] ↔ (M.mem x A ∧ (M.mem y A → J False)) :=
    and_congr (SatR_mem_at rfl rfl) ((SatR_neg _ _).trans (imp_congr (SatR_mem_at rfl rfl) Iff.rfl))
  have e3 : SatR (M.stageLt δ) M.mem Eq (.neg (.mem 0 2)) [x, y, A, DT, E, R] ↔ (M.mem x A → J False) :=
    (SatR_neg _ _).trans (imp_congr (SatR_mem_at rfl rfl) Iff.rfl)
  have e4 : SatR (M.stageLt δ) M.mem Eq (.neg (.mem 1 2)) [x, y, A, DT, E, R] ↔ (M.mem y A → J False) :=
    (SatR_neg _ _).trans (imp_congr (SatR_mem_at rfl rfl) Iff.rfl)
  have inner : ∀ c a c' a', M.stageLt δ c → M.stageLt δ a → M.stageLt δ c' → M.stageLt δ a' →
      (SatR (M.stageLt δ) M.mem Eq (.and (Form.rename renSA leastCodeTripleF)
        (.and (Form.rename renSB leastCodeTripleF) (Form.rename renSC codeTripleLtF)))
        (a' :: c' :: a :: c :: [x, y, A, DT, E, R]) ↔
      (M.IsLeastCodeTripleIn δ DT E R x c a ∧ M.IsLeastCodeTripleIn δ DT E R y c' a' ∧
        M.CodeTripleLtR δ E R c a c' a')) := by
    intro c a c' a' hc ha hc' ha'
    exact and_congr
      ((SatR_rename_lt leastCodeTripleF 6 renSA [x, c, a, DT, E, R] _ leastCodeTripleF_vlt (fun i hi => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)).trans
      (sat_leastCodeTripleF noLast x c a DT E R (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hctx _ (by simp)
        · exact hc
        · exact ha
        all_goals exact hctx _ (by simp))))
      (and_congr
        ((SatR_rename_lt leastCodeTripleF 6 renSB [y, c', a', DT, E, R] _ leastCodeTripleF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)).trans
        (sat_leastCodeTripleF noLast y c' a' DT E R (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hctx _ (by simp)
          · exact hc'
          · exact ha'
          all_goals exact hctx _ (by simp))))
        ((SatR_rename_lt codeTripleLtF 6 renSC [c, a, c', a', E, R] _ codeTripleLtF_vlt (fun i hi => by
          match i, hi with
          | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)).trans
        (sat_codeTripleLtF noLast c a c' a' E R (fun z hz => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hc
          · exact ha
          · exact hc'
          · exact ha'
          all_goals exact hctx _ (by simp)))))
  unfold succLtF SuccLtR
  refine (SatR_or _ _ _).trans ?_
  constructor
  · intro h
    jcases h with h | h
    · exact ret (Or.inl (e1.1 h))
    · jcases (SatR_or _ _ _).1 h with h | h
      · exact ret (Or.inr (Or.inl (e2.1 h)))
      · obtain ⟨hx, hy, h⟩ := h
        jobtain ⟨c, hc, h⟩ := h
        jobtain ⟨a, ha, h⟩ := h
        jobtain ⟨c', hc', h⟩ := h
        jobtain ⟨a', ha', h⟩ := h
        exact ret (Or.inr (Or.inr ⟨e3.1 hx, e4.1 hy, c, hc, a, ha, c', hc', a', ha',
          (inner c a c' a' hc ha hc' ha').1 h⟩))
  · intro h
    jcases h with h | h | ⟨hx, hy, c, hc, a, ha, c', hc', a', ha', h⟩
    · exact ret (Or.inl (e1.2 h))
    · exact ret (Or.inr ((SatR_or _ _ _).2 (ret (Or.inl (e2.2 h)))))
    · exact ret (Or.inr ((SatR_or _ _ _).2 (ret (Or.inr ⟨e3.2 hx, e4.2 hy, ret ⟨c, hc, ret ⟨a, ha,
        ret ⟨c', hc', ret ⟨a', ha', (inner c a c' a' hc ha hc' ha').2 h⟩⟩⟩⟩⟩))))

/-- A set that is exactly the order on `L_w` agrees with `M.lt` on `L_w`. -/
theorem exactLt_rel {w : V} {R : S} (h : M.ExactLt w R) {x y : S} (hx : M.stageLt w x)
    (hy : M.stageLt w y) : M.Rel R x y ↔ M.lt x y := by
  constructor
  · intro hr
    jobtain ⟨p, hp, hpair⟩ := hr
    jobtain ⟨x0, y0, -, -, hpair0, hlt⟩ := (h p).1 hp
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair hpair0
    subst e1 e2
    exact hlt
  · intro hlt
    jobtain ⟨p, hp⟩ := M.exists_pair noLast x y
    exact ret ⟨p, (h p).2 (ret ⟨x, y, hx, hy, hp, hlt⟩), hp⟩

namespace NatStages

variable (N : M.NatStages)

/-- **Inside a stage holding `DT` and the numerals, `SuccLtR` over `A = L_w` is `SuccLt`**,
when the third entries of the triples in `DT` are valuation codes. With `succLt_iff` and
`sat_succLtF`, the formula `succLtF` defines `M.lt` on `L_{w+1}`. -/
theorem succLtR_iff {δ w : V} (hN : ∀ k, M.stageLt δ (N.numeral k)) {DT E R x y : S}
    (hDT : M.stageLt δ DT) (hv : ∀ x c a, M.InTripleSet DT x c a → J (∃ av, N.IsValCode a av)) :
    M.SuccLtR δ (M.stageSet w) DT E R x y ↔ M.SuccLt w DT E R x y := by
  unfold SuccLtR SuccLt
  simp only [M.mem_stageSet]
  constructor
  · intro h
    jcases h with h | h | ⟨hx, hy, c, _, a, haδ, c', _, a', ha'δ, h1, h2, h3⟩
    · exact ret (Or.inl h)
    · exact ret (Or.inr (Or.inl h))
    · jobtain ⟨av, ha⟩ := hv x c a h1.1
      jobtain ⟨av', ha'⟩ := hv y c' a' h2.1
      exact ret (Or.inr (Or.inr ⟨hx, hy, c, a, c', a', (N.isLeastCodeTripleIn_iff noLast hN hDT hv).1 h1,
        (N.isLeastCodeTripleIn_iff noLast hN hDT hv).1 h2,
        (N.codeTripleLtR_iff noLast hN ha ha' haδ ha'δ).1 h3⟩))
  · intro h
    jcases h with h | h | ⟨hx, hy, c, a, c', a', h1, h2, h3⟩
    · exact ret (Or.inl h)
    · exact ret (Or.inr (Or.inl h))
    · jobtain ⟨av, ha⟩ := hv x c a h1.1
      jobtain ⟨av', ha'⟩ := hv y c' a' h2.1
      obtain ⟨-, hcδ, haδ⟩ := inTripleSet_stage noLast hDT h1.1
      obtain ⟨-, hc'δ, ha'δ⟩ := inTripleSet_stage noLast hDT h2.1
      exact ret (Or.inr (Or.inr ⟨hx, hy, c, hcδ, a, haδ, c', hc'δ, a', ha'δ,
        (N.isLeastCodeTripleIn_iff noLast hN hDT hv).2 h1, (N.isLeastCodeTripleIn_iff noLast hN hDT hv).2 h2,
        (N.codeTripleLtR_iff noLast hN ha ha' haδ ha'δ).2 h3⟩))

/-- **The meaning of `succSetF`**: in a stage `L_δ` above `ω` and `w + 1` that holds the
triple set `DT` over `L_w`, the code order `E` and a set `R` agreeing with `M.lt` on `L_w`,
`succSetF` holds of `p` iff `p` is a pair `(x, y)` of `L_{w+1}` with `M.lt x y`. -/
theorem sat_succSetF {w w' δ : V} (hs : M.o.IsSucc w w')
    (hom : M.o.lt N.om δ) (hwδ : M.o.lt w' δ) {DT E R : S}
    (hDT : ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y (M.stageSet w)) ∧
        ∀ z, M.mem z x ↔ M.mem z (M.stageSet w) ∧ M.SatIn (M.stageSet w) φ (z :: av)))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet w)) → J (∃ s, N.IsValCode s v))
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hR : ∀ x y, M.stageLt w x → M.stageLt w y → (M.Rel R x y ↔ M.lt x y))
    (hDTδ : M.stageLt δ DT) (hEδ : M.stageLt δ E) (hRδ : M.stageLt δ R) :
    ∀ p, M.stageLt δ p → (M.Sat δ succSetF (p :: [M.stageSet w', M.stageSet w, DT, E, R]) ↔
      J (∃ x y, M.stageLt w' x ∧ M.stageLt w' y ∧ M.IsPair p x y ∧ M.lt x y)) := by
  have hww' : M.o.lt w w' := hs.1
  have hN : ∀ k, M.stageLt δ (N.numeral k) := fun k => N.numeral_stage_om hom k
  have up : ∀ {z : S}, M.stageLt w' z → M.stageLt δ z := fun h => M.stageLt_mono (M.o.le_of_lt hwδ) h
  have hv : ∀ x c a, M.InTripleSet DT x c a → J (∃ av, N.IsValCode a av) := by
    intro x c a h
    jobtain ⟨q, p, hq, hp, hpm⟩ := h
    jobtain ⟨x0, c0, a0, q0, φ0, av0, hq0, hp0, -, ha0, -, -⟩ := (hDT p).1 hpm
    obtain ⟨-, e⟩ := M.pair_inj noLast hp hp0
    subst e
    exact ret ⟨av0, ha0⟩
  have hps : ∀ z ∈ [M.stageSet w', M.stageSet w, DT, E, R], M.stageLt δ z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact M.defineAt_stage hwδ _
    · exact M.defineAt_stage (M.o.trans hww' hwδ) _
    · exact hDTδ
    · exact hEδ
    · exact hRδ
  intro p hp
  have h6 := cons_stageLt p _ hp hps
  have inner : ∀ x y, M.stageLt δ x → M.stageLt δ y →
      (SatR (M.stageLt δ) M.mem Eq (.and (.mem 1 3) (.and (.mem 0 3) (.and (Form.fPair 2 1 0)
        (Form.rename renSS succLtF)))) (y :: x :: p :: [M.stageSet w', M.stageSet w, DT, E, R]) ↔
      (M.stageLt w' x ∧ M.stageLt w' y ∧ M.IsPair p x y ∧ M.SuccLt w DT E R x y)) := by
    intro x y hx hy
    have h8 := cons_stageLt y _ hy (cons_stageLt x _ hx h6)
    exact and_congr ((SatR_mem_at rfl rfl).trans (M.mem_stageSet w' x))
      (and_congr ((SatR_mem_at rfl rfl).trans (M.mem_stageSet w' y))
        (and_congr (sat_fPair_stage noLast _ 2 1 0 p x y h8 rfl rfl rfl)
          ((SatR_rename_lt succLtF 6 renSS [x, y, M.stageSet w, DT, E, R] _ succLtF_vlt (fun i hi => by
            match i, hi with
            | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl)).trans
          ((sat_succLtF noLast x y (M.stageSet w) DT E R (fun z hz => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hx
            · exact hy
            all_goals exact hps _ (by simp))).trans (N.succLtR_iff noLast hN hDTδ hv)))))
  unfold succSetF
  constructor
  · intro h
    jobtain ⟨x, hx, h⟩ := h
    jobtain ⟨y, hy, h⟩ := h
    obtain ⟨hxw, hyw, hpair, hlt⟩ := (inner x y hx hy).1 h
    exact ret ⟨x, y, hxw, hyw, hpair, (N.succLt_iff noLast hs hDT hcode hE hR hxw hyw).1 hlt⟩
  · intro h
    jobtain ⟨x, y, hxw, hyw, hpair, hlt⟩ := h
    exact ret ⟨x, up hxw, ret ⟨y, up hyw, (inner x y (up hxw) (up hyw)).2
      ⟨hxw, hyw, hpair, (N.succLt_iff noLast hs hDT hcode hE hR hxw hyw).2 hlt⟩⟩⟩

/-- **The successor step of the order is a set**: in a limit stage `L_δ` above `ω` and `w + 1` that
holds the triple set `DT` over `L_w`, the code order `E` and a set `R` agreeing with `M.lt` on
`L_w`, some set `R'` is exactly the order on `L_{w+1}` (`ExactLt`). -/
theorem exists_succLtSet {w w' δ : V} (hs : M.o.IsSucc w w') (hδ : M.o.IsLimit δ)
    (hom : M.o.lt N.om δ) (hwδ : M.o.lt w' δ) {DT E R : S}
    (hDT : ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y (M.stageSet w)) ∧
        ∀ z, M.mem z x ↔ M.mem z (M.stageSet w) ∧ M.SatIn (M.stageSet w) φ (z :: av)))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet w)) → J (∃ s, N.IsValCode s v))
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hR : ∀ x y, M.stageLt w x → M.stageLt w y → (M.Rel R x y ↔ M.lt x y))
    (hDTδ : M.stageLt δ DT) (hEδ : M.stageLt δ E) (hRδ : M.stageLt δ R) :
    J (∃ R' : S, M.ExactLt w' R') := by
  have hww' : M.o.lt w w' := hs.1
  have up : ∀ {z : S}, M.stageLt w' z → M.stageLt δ z := fun h => M.stageLt_mono (M.o.le_of_lt hwδ) h
  have hps : ∀ z ∈ [M.stageSet w', M.stageSet w, DT, E, R], M.stageLt δ z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact M.defineAt_stage hwδ _
    · exact M.defineAt_stage (M.o.trans hww' hwδ) _
    · exact hDTδ
    · exact hEδ
    · exact hRδ
  jobtain ⟨Rs, ⟨_, hRs⟩, -⟩ := M.exists_defines δ succSetF _ hps
  have key := N.sat_succSetF noLast hs hom hwδ hDT hcode hE hR hDTδ hEδ hRδ
  refine ret ⟨Rs, fun p => ?_⟩
  rw [hRs p]
  constructor
  · rintro ⟨hpδ, hsat⟩
    exact (key p hpδ).1 hsat
  · intro h
    have hpδ : M.stageLt δ p := by
      jobtain ⟨x, y, hx, hy, hpair, hlt⟩ := h
      jobtain ⟨p', hpair', hp'δ⟩ := M.lim_pair hδ (up hx) (up hy)
      exact M.pair_unique hpair' hpair ▸ hp'δ
    exact ⟨hpδ, (key p hpδ).2 h⟩

end NatStages

end Constructible.Univ
