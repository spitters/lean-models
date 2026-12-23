/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.TripleOrder

/-!
# The formula of the coded triple order

Two formulas used to define `L.SuccLt` (`L.succLt_iff`) over a stage. The formula `codeTripleLtF` over
`[c, a, c', a', E, R]` means, in a stage holding the parameters, the order of coded triples
`L.CodeTripleLt` with the lengths given by the domains of the valuation codes
(`L.sat_codeTripleLtF`, `L.codeTripleLtR_iff`), and `leastCodeTripleF` over `[x, c, a, DT, E, R]` means the least
coded triple `L.IsLeastCodeTriple` (`L.sat_leastCodeTripleF`, `L.isLeastCodeTripleIn_iff`).

Counterpart: Devlin, *Constructibility*, II.3 (the definability of `<_{α+1}` over `L_α`);
Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

/-- `slexRelF` at `[a, a', n, n', R]` under `[n', n, c, a, c', a', E, R]`. -/
def renCT : Nat → Nat
  | 0 => 3 | 1 => 5 | 2 => 1 | 3 => 0 | 4 => 7 | j + 5 => j + 8

/-- Over `[c, a, c', a', E, R]`: `L.CodeTripleLt E R c a c' a' n n'` for the domains `n`, `n'` of
`a`, `a'`. -/
def codeTripleLtF : Form :=
  .ex (.ex (.and (.all (.iff (.mem 0 2) (.ex (L.fRel 5 1 0))))
    (.and (.all (.iff (.mem 0 1) (.ex (L.fRel 7 1 0))))
      (.or (.ex (.and (.mem 0 7) (Form.fPair 0 3 5))) (.and (.eq 2 4) (Form.rename renCT slexRelF))))))

theorem slexRelF_vlt : Form.vlt 5 slexRelF = true := by decide

/-- `((x, c), a) ∈ DT` (`L.InTripleSet`) for the variables `ix`, `ic`, `ia`, `id`. -/
def inTripleSetF (ix ic ia id : Nat) : Form :=
  .ex (.ex (.and (Form.fPair 1 (ix + 2) (ic + 2)) (.and (Form.fPair 0 1 (ia + 2)) (.mem 0 (id + 2)))))

/-- `codeTripleLtF` at `[c', a', c, a, E, R]` under `[a', c', x, c, a, DT, E, R]`. -/
def renLC : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 4 | 4 => 6 | 5 => 7 | j + 6 => j + 8

/-- Over `[x, c, a, DT, E, R]`: `L.IsLeastCodeTriple DT E R x c a`. -/
def leastCodeTripleF : Form :=
  .and (inTripleSetF 0 1 2 3) (.all (.all (Form.imp (inTripleSetF 2 1 0 5) (.neg (Form.rename renLC codeTripleLtF)))))

theorem codeTripleLtF_vlt : Form.vlt 6 codeTripleLtF = true := by decide

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- `CodeTripleLt` with the domains of the valuation codes computed inside `L_δ`. -/
def CodeTripleLtR (δ : W) (E R c a c' a' : L o) : Prop :=
  ∃ n, stageLt o δ n ∧ ∃ n', stageLt o δ n' ∧
    (∀ i, stageLt o δ i → (mem o i n ↔ ∃ x, stageLt o δ x ∧ Rel o a i x)) ∧
    (∀ i, stageLt o δ i → (mem o i n' ↔ ∃ x, stageLt o δ x ∧ Rel o a' i x)) ∧
    CodeTripleLt E R c a c' a' n n'

include em noLast in
/-- **The formula of the coded triple order**: in a stage holding the parameters, `codeTripleLtF` means
`L.CodeTripleLtR`. -/
theorem sat_codeTripleLtF {δ : W} (c a c' a' E R : L o)
    (hctx : ∀ x ∈ [c, a, c', a', E, R], stageLt o δ x) :
    SatR (stageLt o δ) (mem o) Eq codeTripleLtF [c, a, c', a', E, R] ↔ CodeTripleLtR δ E R c a c' a' := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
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
  have hED : stageLt o δ E := hctx E (by simp)
  unfold CodeTripleLtR CodeTripleLt
  rw [codeTripleLtF, SatR_ex]
  refine exists_congr fun n => and_congr_right fun hn => ?_
  rw [SatR_ex]
  refine exists_congr fun n' => and_congr_right fun hn' => ?_
  have h8 := cons_ok n' _ hn' (cons_ok n _ hn hctx)
  rw [SatR_and, SatR_and, SatR_all em, SatR_all em, SatR_or em, SatR_ex, SatR_and,
    SatR_eq_at rfl rfl,
    SatR_rename_lt slexRelF 5 renCT [a, a', n, n', R] _ slexRelF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl),
    sat_slexRelF em noLast a a' n n' R (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hctx _ (by simp)
      · exact hctx _ (by simp)
      · exact hn
      · exact hn'
      · exact hctx _ (by simp))]
  have domA : ∀ i, stageLt o δ i →
      (SatR (stageLt o δ) (mem o) Eq (.iff (.mem 0 2) (.ex (L.fRel 5 1 0))) (i :: n' :: n ::
        [c, a, c', a', E, R]) ↔ (mem o i n ↔ ∃ x, stageLt o δ x ∧ Rel o a i x)) := by
    intro i hi
    rw [SatR_iff em, SatR_mem_at rfl rfl, SatR_ex]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_)
    exact hrel _ 5 1 0 a i x (cons_ok x _ hx (cons_ok i _ hi h8)) rfl rfl rfl
  have domA' : ∀ i, stageLt o δ i →
      (SatR (stageLt o δ) (mem o) Eq (.iff (.mem 0 1) (.ex (L.fRel 7 1 0))) (i :: n' :: n ::
        [c, a, c', a', E, R]) ↔ (mem o i n' ↔ ∃ x, stageLt o δ x ∧ Rel o a' i x)) := by
    intro i hi
    rw [SatR_iff em, SatR_mem_at rfl rfl, SatR_ex]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun hx => ?_)
    exact hrel _ 7 1 0 a' i x (cons_ok x _ hx (cons_ok i _ hi h8)) rfl rfl rfl
  have pairP : (∃ p, stageLt o δ p ∧ SatR (stageLt o δ) (mem o) Eq
      (.and (.mem 0 7) (Form.fPair 0 3 5)) (p :: n' :: n :: [c, a, c', a', E, R])) ↔
      ∃ p, mem o p E ∧ IsPair o p c c' := by
    refine exists_congr fun p => ?_
    rw [SatR_and, SatR_mem_at rfl rfl]
    constructor
    · rintro ⟨hp, h1, h2⟩
      rw [SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 0 3 5) _ (cons_ok p _ hp h8),
        sat_fPair o em noLast rfl rfl rfl] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hp := htr E p hED h1
      refine ⟨hp, h1, ?_⟩
      rw [SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 0 3 5) _ (cons_ok p _ hp h8),
        sat_fPair o em noLast rfl rfl rfl]
      exact h2
  rw [pairP]
  exact and_congr (forall_congr' fun i => imp_congr_right fun hi => domA i hi)
    (and_congr (forall_congr' fun i => imp_congr_right fun hi => domA' i hi) Iff.rfl)

include em noLast in
/-- Inside a stage holding `a` and `n`, the relativized domain condition is `L.IsDom`. -/
theorem isDom_rel_iff {δ : W} {a n : L o} (ha : stageLt o δ a) (hn : stageLt o δ n) :
    (∀ i, stageLt o δ i → (mem o i n ↔ ∃ x, stageLt o δ x ∧ Rel o a i x)) ↔ IsDom a n := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have relD : ∀ {i x : L o}, Rel o a i x → stageLt o δ i ∧ stageLt o δ x := by
    rintro i x ⟨p, hp, hpair⟩
    have hpD := htr a p ha hp
    obtain ⟨sg, hsg⟩ := exists_single o em noLast i
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hxu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg i (htr p sg hpD hsp) ((hsg i).2 rfl), htr u x (htr p u hpD hu) hxu⟩
  constructor
  · intro h i
    rcases em (stageLt o δ i) with hi | hi
    · rw [h i hi]
      exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, (relD hx).2, hx⟩⟩
    · exact ⟨fun hm => absurd (htr n i hn hm) hi, fun ⟨x, hx⟩ => absurd (relD hx).1 hi⟩
  · intro h i _
    rw [h i]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (relD hx).2, hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩

include em noLast in
/-- **Inside a stage holding the valuation codes and the numerals, `L.CodeTripleLtR` is
`L.CodeTripleLtD`.** -/
theorem codeTripleLtR_iff {δ : W} (hN : ∀ k, stageLt o δ (numeral S k)) {E R c a c' a' : L o}
    {av av' : List (L o)} (ha : IsValCode S a av) (ha' : IsValCode S a' av')
    (haδ : stageLt o δ a) (ha'δ : stageLt o δ a') :
    CodeTripleLtR δ E R c a c' a' ↔ CodeTripleLtD E R c a c' a' := by
  constructor
  · rintro ⟨n, hn, n', hn', h1, h2, h3⟩
    exact ⟨n, n', (isDom_rel_iff em noLast haδ hn).1 h1, (isDom_rel_iff em noLast ha'δ hn').1 h2, h3⟩
  · rintro ⟨n, n', h1, h2, h3⟩
    have hn : stageLt o δ n := ((isDom_iff em noLast S ha n).1 h1) ▸ hN _
    have hn' : stageLt o δ n' := ((isDom_iff em noLast S ha' n').1 h2) ▸ hN _
    exact ⟨n, hn, n', hn', (isDom_rel_iff em noLast haδ hn).2 h1, (isDom_rel_iff em noLast ha'δ hn').2 h2,
      h3⟩

include em noLast in
/-- In a stage holding the context, `inTripleSetF` means `L.InTripleSet`. -/
theorem sat_inTripleSetF {δ : W} {l : List (L o)} (hl : ∀ y ∈ l, stageLt o δ y) {ix ic ia id : Nat}
    {x c a DT : L o} (hx : l[ix]? = some x) (hc : l[ic]? = some c) (ha : l[ia]? = some a)
    (hd : l[id]? = some DT) :
    SatR (stageLt o δ) (mem o) Eq (inTripleSetF ix ic ia id) l ↔ InTripleSet DT x c a := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o δ x → (∀ y ∈ l, stageLt o δ y) →
      ∀ y ∈ x :: l, stageLt o δ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  have hDT : stageLt o δ DT := hl DT (List.mem_of_getElem? hd)
  unfold InTripleSet
  rw [inTripleSetF, SatR_ex]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [SatR_ex] at h
    obtain ⟨p, hp, h⟩ := h
    have h2 := cons_ok p _ hp (cons_ok q _ hq hl)
    rw [SatR_and, SatR_and, SatR_mem_at rfl (by simpa using hd),
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 1 (ix + 2) (ic + 2)) _ h2,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 0 1 (ia + 2)) _ h2,
      sat_fPair o em noLast rfl (by simpa using hx) (by simpa using hc),
      sat_fPair o em noLast rfl rfl (by simpa using ha)] at h
    exact ⟨q, p, h.1, h.2.1, h.2.2⟩
  · rintro ⟨q, p, hq, hp, hpm⟩
    have hpD := htr DT p hDT hpm
    have hqD : stageLt o δ q := by
      obtain ⟨sg, hsg⟩ := exists_single o em noLast q
      have hsp : mem o sg p := (hp sg).2 (Or.inl hsg)
      exact htr sg q (htr p sg hpD hsp) ((hsg q).2 rfl)
    refine ⟨q, hqD, ?_⟩
    rw [SatR_ex]
    refine ⟨p, hpD, ?_⟩
    have h2 := cons_ok p _ hpD (cons_ok q _ hqD hl)
    rw [SatR_and, SatR_and, SatR_mem_at rfl (by simpa using hd),
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 1 (ix + 2) (ic + 2)) _ h2,
      SatR_delta0_absolute _ (mem o) htr (Form.delta0_fPair 0 1 (ia + 2)) _ h2,
      sat_fPair o em noLast rfl (by simpa using hx) (by simpa using hc),
      sat_fPair o em noLast rfl rfl (by simpa using ha)]
    exact ⟨hq, hp, hpm⟩

/-- `L.IsLeastCodeTriple` with the competitors and the order computed inside `L_δ`. -/
def IsLeastCodeTripleIn (δ : W) (DT E R x c a : L o) : Prop :=
  InTripleSet DT x c a ∧ ∀ c', stageLt o δ c' → ∀ a', stageLt o δ a' → InTripleSet DT x c' a' →
    ¬ CodeTripleLtR δ E R c' a' c a

include em noLast in
/-- **The formula of the least coded triple**: in a stage holding the parameters, `leastCodeTripleF`
means `L.IsLeastCodeTripleIn`. -/
theorem sat_leastCodeTripleF {δ : W} (x c a DT E R : L o)
    (hctx : ∀ y ∈ [x, c, a, DT, E, R], stageLt o δ y) :
    SatR (stageLt o δ) (mem o) Eq leastCodeTripleF [x, c, a, DT, E, R] ↔ IsLeastCodeTripleIn δ DT E R x c a := by
  have cons_ok : ∀ (x : L o) (l : List (L o)), stageLt o δ x → (∀ y ∈ l, stageLt o δ y) →
      ∀ y ∈ x :: l, stageLt o δ y := by
    intro x l hx hl y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl y hy
  unfold IsLeastCodeTripleIn
  rw [leastCodeTripleF, SatR_and, sat_inTripleSetF em noLast hctx rfl rfl rfl rfl, SatR_all em]
  refine and_congr Iff.rfl (forall_congr' fun c' => imp_congr_right fun hc' => ?_)
  rw [SatR_all em]
  refine forall_congr' fun a' => imp_congr_right fun ha' => ?_
  have h8 := cons_ok a' _ ha' (cons_ok c' _ hc' hctx)
  rw [SatR_imp em, SatR_neg, sat_inTripleSetF em noLast h8 rfl rfl rfl rfl,
    SatR_rename_lt codeTripleLtF 6 renLC [c', a', c, a, E, R] _ codeTripleLtF_vlt (fun i hi => by
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl),
    sat_codeTripleLtF em noLast c' a' c a E R (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hc'
      · exact ha'
      all_goals exact hctx _ (by simp))]

include em noLast in
/-- The entries of a triple in a set of `L_δ` lie in `L_δ`. -/
theorem inTripleSet_stage {δ : W} {DT x c a : L o} (hDT : stageLt o δ DT) (h : InTripleSet DT x c a) :
    stageLt o δ x ∧ stageLt o δ c ∧ stageLt o δ a := by
  have htr : ∀ y z, stageLt o δ y → mem o z y → stageLt o δ z := fun _ _ h1 h2 => trans_stage o h1 h2
  have pairD : ∀ {p a b : L o}, stageLt o δ p → IsPair o p a b → stageLt o δ a ∧ stageLt o δ b := by
    intro p a b hp hpair
    obtain ⟨sg, hsg⟩ := exists_single o em noLast a
    have hsp : mem o sg p := (hpair sg).2 (Or.inl hsg)
    obtain ⟨u, hu, hbu⟩ := double_mem_pair em noLast hpair
    exact ⟨htr sg a (htr p sg hp hsp) ((hsg a).2 rfl), htr u b (htr p u hp hu) hbu⟩
  obtain ⟨q, p, hq, hp, hpm⟩ := h
  obtain ⟨hqD, haD⟩ := pairD (htr DT p hDT hpm) hp
  obtain ⟨hxD, hcD⟩ := pairD hqD hq
  exact ⟨hxD, hcD, haD⟩

include em noLast in
/-- **Inside a stage holding `DT` and the numerals, `L.IsLeastCodeTripleIn` is `L.IsLeastCodeTriple`**, when the
third entries of the triples in `DT` are valuation codes. -/
theorem isLeastCodeTripleIn_iff {δ : W} (hN : ∀ k, stageLt o δ (numeral S k)) {DT E R x c a : L o}
    (hDT : stageLt o δ DT) (hv : ∀ x c a, InTripleSet DT x c a → ∃ av, IsValCode S a av) :
    IsLeastCodeTripleIn δ DT E R x c a ↔ IsLeastCodeTriple DT E R x c a := by
  unfold IsLeastCodeTripleIn IsLeastCodeTriple
  refine and_congr_right fun h1 => ?_
  obtain ⟨av, ha⟩ := hv x c a h1
  have haδ := (inTripleSet_stage em noLast hDT h1).2.2
  constructor
  · intro h2 c' a' hin hlt
    obtain ⟨av', ha'⟩ := hv x c' a' hin
    obtain ⟨-, hc'δ, ha'δ⟩ := inTripleSet_stage em noLast hDT hin
    exact h2 c' hc'δ a' ha'δ hin ((codeTripleLtR_iff em noLast S hN ha' ha ha'δ haδ).2 hlt)
  · intro h2 c' _ a' _ hin hlt
    obtain ⟨av', ha'⟩ := hv x c' a' hin
    obtain ⟨-, -, ha'δ⟩ := inTripleSet_stage em noLast hDT hin
    exact h2 c' a' hin ((codeTripleLtR_iff em noLast S hN ha' ha ha'δ haδ).1 hlt)

end L

end Constructible.Hierarchy
