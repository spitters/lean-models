/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.DefiningTriples

/-!
# The order of coded defining triples

Inside one stage the order by sets (`L.lt_iff_setLt`) compares defining triples by formula, then by
the parameter lists in the shortlex order of `L.lt`. On codes this is `CodeTripleLt E R`: the code
pair lies in the code order set `E` (`L.exists_codeOrderSet`), or the codes agree and the valuation
codes are in `SLexRel R` for a set `R` that agrees with `L.lt` on the parameters
(`L.codeTripleLt_iff`). For `x` outside `L_w`, the least coded triple of `x` in the triple set `DT`
over `L_w` is its least defining triple (`L.isLeastCodeTriple_iff_isLeastDef`). Hence the successor step of
`<_L` (`L.succLt_iff`): on `L_{w+1}`, `L.lt` is `SuccLt` (elements of `L_w` by `R`, elements of
`L_w` before the others, the others by their least coded triples). The hypothesis `hcode` says that
every finite list of elements of `L_w` has a valuation code.

Counterpart: Devlin, *Constructibility*, II.3 (the order `<_{α+1}` on the elements of
`L_{α+1}`); Jech, *Set Theory*, Theorem 13.18.
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

/-- The order of coded triples of one stage: the formula codes in the code order `E`, or equal
formula codes and the valuation codes `a`, `a'` (of lengths `n`, `n'`) in shortlex order by `R`. -/
def CodeTripleLt (E R c a c' a' n n' : L o) : Prop :=
  (∃ p, mem o p E ∧ IsPair o p c c') ∨ (c = c' ∧ SLexRel R a a' n n')

include em noLast in
/-- **On codes, `CodeTripleLt` is the order of triples of one stage**: with `E` the code order set
and `R` agreeing with `L.lt` on the parameters, the coded comparison is `Form.lt`, then the
shortlex order of `L.lt`. -/
theorem codeTripleLt_iff {E R c c' a a' : L o} {φ φ' : Form} {av av' : List (L o)}
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hc : IsCode S c φ) (hc' : IsCode S c' φ') (ha : IsValCode S a av) (ha' : IsValCode S a' av')
    (hR : ∀ x ∈ av, ∀ y ∈ av', (Rel o R x y ↔ lt o x y)) :
    CodeTripleLt E R c a c' a' (numeral S av.length) (numeral S av'.length) ↔
      Form.lt φ φ' ∨ (φ = φ' ∧ SLex (lt o) av av') := by
  have h1 : (∃ p, mem o p E ∧ IsPair o p c c') ↔ Form.lt φ φ' := by
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨ψ, ψ', d, d', hd, hd', hpair', hlt⟩ := (hE p).1 hp
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hpair hpair'
      rw [code_inj S em noLast φ ψ c hc hd, code_inj S em noLast φ' ψ' c' hc' hd']
      exact hlt
    · intro hlt
      obtain ⟨p, hp⟩ := exists_pair o em noLast c c'
      exact ⟨p, (hE p).2 ⟨φ, φ', c, c', hc, hc', hp, hlt⟩, hp⟩
  have h2 : c = c' ↔ φ = φ' := by
    constructor
    · rintro rfl
      exact code_inj S em noLast φ φ' c hc hc'
    · rintro rfl
      exact code_unique S φ c c' hc hc'
  have h3 : SLex (Rel o R) av av' ↔ SLex (lt o) av av' := by
    have e := slex_map_iff (Rel o R) (lt o) id av av'
      (fun x hx y hy => ⟨hR x hx y hy, Iff.rfl⟩)
    simpa using e
  unfold CodeTripleLt
  rw [h1, h2, slexRel_iff em noLast S ha ha', h3]

/-- `n` is the domain of the valuation code `s`: the indices `i` with a pair `(i, x)` in `s`. -/
def IsDom (s n : L o) : Prop := ∀ i, mem o i n ↔ ∃ x, Rel o s i x

include em noLast in
/-- **The domain of a valuation code is the numeral of the length.** -/
theorem isDom_iff {s : L o} {l : List (L o)} (hs : IsValCode S s l) (n : L o) :
    IsDom s n ↔ n = numeral S l.length := by
  have key : IsDom s (numeral S l.length) := by
    intro i
    rw [mem_numeral S em]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨p, hp⟩ := exists_pair o em noLast (numeral S j) (l[j]'hj)
      exact ⟨l[j]'hj, p, (hs p).2 ⟨j, l[j]'hj, List.getElem?_eq_getElem hj, hp⟩, hp⟩
    · rintro ⟨x, p, hp, hpair⟩
      obtain ⟨j, y, hj, hpair'⟩ := (hs p).1 hp
      obtain ⟨rfl, -⟩ := pair_inj o em noLast hpair hpair'
      exact ⟨j, (List.getElem?_eq_some_iff.1 hj).1, rfl⟩
  constructor
  · intro h
    exact ext o n _ (fun z => (h z).trans (key z).symm)
  · rintro rfl
    exact key

/-- `CodeTripleLt` with the lengths given as the domains of the valuation codes. -/
def CodeTripleLtD (E R c a c' a' : L o) : Prop :=
  ∃ n n', IsDom a n ∧ IsDom a' n' ∧ CodeTripleLt E R c a c' a' n n'

include em noLast in
/-- **`CodeTripleLtD` is the order of triples of one stage** (`L.codeTripleLt_iff` without the
length numerals). -/
theorem codeTripleLtD_iff {E R c c' a a' : L o} {φ φ' : Form} {av av' : List (L o)}
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hc : IsCode S c φ) (hc' : IsCode S c' φ') (ha : IsValCode S a av) (ha' : IsValCode S a' av')
    (hR : ∀ x ∈ av, ∀ y ∈ av', (Rel o R x y ↔ lt o x y)) :
    CodeTripleLtD E R c a c' a' ↔ Form.lt φ φ' ∨ (φ = φ' ∧ SLex (lt o) av av') := by
  rw [← codeTripleLt_iff em noLast S hE hc hc' ha ha' hR]
  constructor
  · rintro ⟨n, n', hn, hn', h⟩
    rw [(isDom_iff em noLast S ha n).1 hn, (isDom_iff em noLast S ha' n').1 hn'] at h
    exact h
  · intro h
    exact ⟨_, _, (isDom_iff em noLast S ha _).2 rfl, (isDom_iff em noLast S ha' _).2 rfl, h⟩

/-- `((x, c), a) ∈ DT` with the pairs named. -/
def InTripleSet (DT x c a : L o) : Prop := ∃ q p, IsPair o q x c ∧ IsPair o p q a ∧ mem o p DT

/-- `(c, a)` is the least coded triple of `x` in `DT` for the order `CodeTripleLtD E R`. -/
def IsLeastCodeTriple (DT E R x c a : L o) : Prop :=
  InTripleSet DT x c a ∧ ∀ c' a', InTripleSet DT x c' a' → ¬ CodeTripleLtD E R c' a' c a

include em noLast in
/-- **The least coded triple is the least defining triple of the stage**: with `DT` the defining
triples over `L_w` (`L.exists_defTripleSet`), `E` the code order and `R` agreeing with `L.lt` on
`L_w`, `(c, a)` is least for `x` iff `(φ, av)` defines `x` over `L_w` and no `(φ', av')` defining
`x` over `L_w` is below it (`Form.lt`, then the shortlex order of `L.lt`). -/
theorem isLeastCodeTriple_iff {w : W} {DT E R x c a : L o} {φ : Form} {av : List (L o)}
    (hDT : ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y (stageSet o w)) ∧
        ∀ z, mem o z x ↔ mem o z (stageSet o w) ∧ SatIn o (stageSet o w) φ (z :: av))
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o w)) → ∃ s, IsValCode S s v)
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hR : ∀ x y, stageLt o w x → stageLt o w y → (Rel o R x y ↔ lt o x y))
    (hc : IsCode S c φ) (ha : IsValCode S a av) :
    IsLeastCodeTriple DT E R x c a ↔ Defines o w φ av x ∧ ∀ φ' av', Defines o w φ' av' x →
      ¬ (Form.lt φ' φ ∨ (φ' = φ ∧ SLex (lt o) av' av)) := by
  -- an entry of `DT` is a defining triple
  have inDT : ∀ {c' a' : L o} {φ' : Form} {av' : List (L o)}, IsCode S c' φ' →
      IsValCode S a' av' → (InTripleSet DT x c' a' ↔ Defines o w φ' av' x) := by
    intro c' a' φ' av' hc' ha'
    constructor
    · rintro ⟨q, p, hq, hp, hpm⟩
      obtain ⟨x0, c0, a0, q0, φ0, av0, hq0, hp0, hc0, ha0, hav0, hx0⟩ := (hDT p).1 hpm
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hp hp0
      obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hq hq0
      obtain rfl := code_inj S em noLast φ' φ0 c' hc' hc0
      obtain rfl := valCode_inj em noLast S ha' ha0
      refine ⟨fun y hy => (mem_stageSet o w y).1 (hav0 y hy), fun z => ?_⟩
      rw [hx0 z, mem_stageSet, satIn_stageSet]
    · rintro ⟨hav, hx⟩
      obtain ⟨q, hq⟩ := exists_pair o em noLast x c'
      obtain ⟨p, hp⟩ := exists_pair o em noLast q a'
      refine ⟨q, p, hq, hp, (hDT p).2 ⟨x, c', a', q, φ', av', hq, hp, hc', ha',
        fun y hy => (mem_stageSet o w y).2 (hav y hy), fun z => ?_⟩⟩
      rw [hx z, mem_stageSet, satIn_stageSet]
  have hRl : ∀ {av' : List (L o)}, (∀ y ∈ av', stageLt o w y) → (∀ y ∈ av, stageLt o w y) →
      ∀ x ∈ av', ∀ y ∈ av, (Rel o R x y ↔ lt o x y) :=
    fun h1 h2 x hx y hy => hR x y (h1 x hx) (h2 y hy)
  unfold IsLeastCodeTriple
  constructor
  · rintro ⟨h1, h2⟩
    have hd := (inDT hc ha).1 h1
    refine ⟨hd, fun φ' av' hd' hlt => ?_⟩
    obtain ⟨c', hc'⟩ := exists_code S em noLast φ'
    obtain ⟨a', ha'⟩ := hcode av' (fun y hy => (mem_stageSet o w y).2 (hd'.1 y hy))
    exact h2 c' a' ((inDT hc' ha').2 hd')
      ((codeTripleLtD_iff em noLast S hE hc' hc ha' ha (hRl hd'.1 hd.1)).2 hlt)
  · rintro ⟨hd, h2⟩
    refine ⟨(inDT hc ha).2 hd, fun c' a' h1 hlt => ?_⟩
    obtain ⟨q, p, hq, hp, hpm⟩ := h1
    obtain ⟨x0, c0, a0, q0, φ', av', hq0, hp0, hc0, ha0, -, -⟩ := (hDT p).1 hpm
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hp hp0
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hq hq0
    have hd' := (inDT hc0 ha0).1 ⟨q, p, hq, hp, hpm⟩
    exact h2 φ' av' hd'
      ((codeTripleLtD_iff em noLast S hE hc0 hc ha0 ha (hRl hd'.1 hd.1)).1 hlt)

/-! ## New elements of a successor stage -/

/-- **The least defining triple of a set not in `L_w`, among triples of stage `w`**: for `x`
outside `L_w`, `(w, φ, av)` is its least defining triple iff `(φ, av)` is least among the
definitions of `x` over `L_w`. -/
theorem isLeastDef_new_iff {w : W} {x : L o} (hx : ¬ stageLt o w x) {φ : Form}
    {av : List (L o)} :
    IsLeastDef o x (w, φ, av) ↔ Defines o w φ av x ∧ ∀ φ' av', Defines o w φ' av' x →
      ¬ (Form.lt φ' φ ∨ (φ' = φ ∧ SLex (lt o) av' av)) := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun φ' av' hd' hlt => h (w, φ', av') hd' ?_⟩
    unfold TripleLt
    rcases hlt with h' | ⟨rfl, h'⟩
    · exact Or.inr ⟨rfl, Or.inl h'⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, h'⟩⟩
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    rintro ⟨w', φ', av'⟩ hd' hlt
    unfold TripleLt at hlt
    rcases hlt with h' | ⟨rfl, h'⟩
    · exact hx (stageLt_of_defines o hd' h')
    · exact h φ' av' hd' h'

include em noLast in
/-- **The least coded triple of a new element is its least defining triple**: for `x` outside
`L_w`, `c` the code of `φ` and `a` the valuation code of `av`, `(c, a)` is the least coded triple of
`x` in `DT` iff `(w, φ, av)` is the least defining triple of `x` (`L.IsLeastDef`). By
`L.lt_iff_setLt`, `<_L` compares sets by their least defining triples. -/
theorem isLeastCodeTriple_iff_isLeastDef {w : W} {DT E R x c a : L o} {φ : Form} {av : List (L o)}
    (hx : ¬ stageLt o w x)
    (hDT : ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y (stageSet o w)) ∧
        ∀ z, mem o z x ↔ mem o z (stageSet o w) ∧ SatIn o (stageSet o w) φ (z :: av))
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o w)) → ∃ s, IsValCode S s v)
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hR : ∀ x y, stageLt o w x → stageLt o w y → (Rel o R x y ↔ lt o x y))
    (hc : IsCode S c φ) (ha : IsValCode S a av) :
    IsLeastCodeTriple DT E R x c a ↔ IsLeastDef o x (w, φ, av) := by
  rw [isLeastCodeTriple_iff em noLast S hDT hcode hE hR hc ha, isLeastDef_new_iff hx]

/-! ## The order on a successor stage -/

theorem lt_asymm' (em : ∀ p : Prop, p ∨ ¬ p) {x y : L o} (h : lt o x y) : ¬ lt o y x := by
  have key : ∀ a, Acc (lt o) a → ∀ b, lt o a b → lt o b a → False := by
    intro a ha
    induction ha with
    | intro a _ ih => exact fun b hab hba => ih b hba a hba hab
  exact key x ((lt_wellOrder o em).1.apply x) y h

include em in
/-- The least defining triple of an element of `L_w` has a stage below `w`. -/
theorem leastDef_stage_lt {w : W} {x : L o} (hx : stageLt o w x) {t : Triple o}
    (ht : IsLeastDef o x t) : o.lt t.1 w := by
  obtain ⟨m, hm, hmw⟩ := hx
  obtain ⟨n, w0, φ, qs, hn, hnq, hd⟩ := exists_isLeastDef o em x
  have hle := stage_le_of_leastName o hn hm
  rw [hnq] at hle
  rw [isLeastDef_unique o em ht hd]
  exact o.lt_of_le_of_lt hle hmw

include em in
/-- **Old before new**: an element of `L_w` is `L.lt`-below every set outside `L_w`. -/
theorem lt_old_new {w : W} {x y : L o} (hx : stageLt o w x) (hy : ¬ stageLt o w y) :
    lt o x y := by
  obtain ⟨_, w0, φ, qs, -, -, hdx⟩ := exists_isLeastDef o em x
  obtain ⟨_, w1, ψ, qs', -, -, hdy⟩ := exists_isLeastDef o em y
  have h0 : o.lt w0 w := leastDef_stage_lt em hx hdx
  refine (lt_iff_setLt o em x y).2 ⟨_, _, hdx, hdy, Or.inl ?_⟩
  rcases o.tri w1 w with h | rfl | h
  · exact absurd (stageLt_of_defines o hdy.1 h) hy
  · exact h0
  · exact o.trans h0 h

include em in
/-- An element of `L_{w+1}` outside `L_w` has a least defining triple of stage `w`. -/
theorem exists_leastDef_new {w w' : W} (hs : o.IsSucc w w') {x : L o} (hx : stageLt o w' x)
    (hxw : ¬ stageLt o w x) : ∃ φ av, IsLeastDef o x (w, φ, av) := by
  obtain ⟨_, w0, φ, qs, -, -, hd⟩ := exists_isLeastDef o em x
  obtain ⟨φ1, a1, hd1⟩ := defines_of_succ hs hx
  refine ⟨φ, qs.map (mk o), ?_⟩
  rcases o.tri w0 w with h | rfl | h
  · exact absurd (stageLt_of_defines o hd.1 h) hxw
  · exact hd
  · exact absurd (Or.inl h) (hd.2 (w, φ1, a1) hd1)

/-- `x <_L y` on `L_{w+1}` from the order `R` on `L_w`: old elements by `R`, old before new, new
elements by their least coded triples in `DT`. -/
def SuccLt (w : W) (DT E R x y : L o) : Prop :=
  (stageLt o w x ∧ stageLt o w y ∧ Rel o R x y) ∨ (stageLt o w x ∧ ¬ stageLt o w y) ∨
    (¬ stageLt o w x ∧ ¬ stageLt o w y ∧ ∃ c a c' a', IsLeastCodeTriple DT E R x c a ∧
      IsLeastCodeTriple DT E R y c' a' ∧ CodeTripleLtD E R c a c' a')

include em noLast in
/-- **The successor step of `<_L`**: with `DT` the defining triples over `L_w`, `E` the code
order and `R` agreeing with `L.lt` on `L_w`, `SuccLt` is `L.lt` on `L_{w+1}`. -/
theorem succLt_iff {w w' : W} (hs : o.IsSucc w w') {DT E R : L o}
    (hDT : ∀ p, mem o p DT ↔ ∃ x c a q φ av, IsPair o q x c ∧ IsPair o p q a ∧ IsCode S c φ ∧
      IsValCode S a av ∧ (∀ y ∈ av, mem o y (stageSet o w)) ∧
        ∀ z, mem o z x ↔ mem o z (stageSet o w) ∧ SatIn o (stageSet o w) φ (z :: av))
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x (stageSet o w)) → ∃ s, IsValCode S s v)
    (hE : ∀ p, mem o p E ↔ ∃ φ ψ c d, IsCode S c φ ∧ IsCode S d ψ ∧ IsPair o p c d ∧
      Form.lt φ ψ)
    (hR : ∀ x y, stageLt o w x → stageLt o w y → (Rel o R x y ↔ lt o x y))
    {x y : L o} (hx : stageLt o w' x) (hy : stageLt o w' y) :
    SuccLt w DT E R x y ↔ lt o x y := by
  -- the coded entries of a least coded triple
  have codes : ∀ {z c a : L o}, IsLeastCodeTriple DT E R z c a → ∃ φ av, IsCode S c φ ∧ IsValCode S a av := by
    rintro z c a ⟨⟨q, p, hq, hp, hpm⟩, -⟩
    obtain ⟨x0, c0, a0, q0, φ0, av0, hq0, hp0, hc0, ha0, -, -⟩ := (hDT p).1 hpm
    obtain ⟨rfl, rfl⟩ := pair_inj o em noLast hp hp0
    obtain ⟨-, rfl⟩ := pair_inj o em noLast hq hq0
    exact ⟨φ0, av0, hc0, ha0⟩
  have hRl : ∀ {av av' : List (L o)}, (∀ y ∈ av, stageLt o w y) → (∀ y ∈ av', stageLt o w y) →
      ∀ x ∈ av, ∀ y ∈ av', (Rel o R x y ↔ lt o x y) :=
    fun h1 h2 x hx y hy => hR x y (h1 x hx) (h2 y hy)
  unfold SuccLt
  rcases em (stageLt o w x) with hxw | hxw <;> rcases em (stageLt o w y) with hyw | hyw
  · simp only [hxw, hyw, true_and, not_true_eq_false, false_and, and_false, or_false]
    exact hR x y hxw hyw
  · simp only [hxw, hyw, true_and, not_false_eq_true, false_and, and_false, or_false,
      not_true_eq_false, false_or, true_iff, and_true]
    exact lt_old_new em hxw hyw
  · simp only [hxw, hyw, not_true_eq_false, false_and, and_false, or_false,
      not_false_eq_true, true_and, false_iff]
    exact lt_asymm' em (lt_old_new em hyw hxw)
  · simp only [hxw, hyw, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨c, a, c', a', h1, h2, h3⟩
      obtain ⟨φ, av, hc, ha⟩ := codes h1
      obtain ⟨φ', av', hc', ha'⟩ := codes h2
      have hd1 := (isLeastCodeTriple_iff_isLeastDef em noLast S hxw hDT hcode hE hR hc ha).1 h1
      have hd2 := (isLeastCodeTriple_iff_isLeastDef em noLast S hyw hDT hcode hE hR hc' ha').1 h2
      refine (lt_iff_setLt o em x y).2 ⟨_, _, hd1, hd2, Or.inr ⟨rfl, ?_⟩⟩
      exact (codeTripleLtD_iff em noLast S hE hc hc' ha ha' (hRl hd1.1.1 hd2.1.1)).1 h3
    · intro hlt
      obtain ⟨t, t', hdx, hdy, htt⟩ := (lt_iff_setLt o em x y).1 hlt
      obtain ⟨φ, av, hd1⟩ := exists_leastDef_new em hs hx hxw
      obtain ⟨φ', av', hd2⟩ := exists_leastDef_new em hs hy hyw
      obtain rfl := isLeastDef_unique o em hdx hd1
      obtain rfl := isLeastDef_unique o em hdy hd2
      obtain ⟨c, hc⟩ := exists_code S em noLast φ
      obtain ⟨c', hc'⟩ := exists_code S em noLast φ'
      obtain ⟨a, ha⟩ := hcode av (fun z hz => (mem_stageSet o w z).2 (hd1.1.1 z hz))
      obtain ⟨a', ha'⟩ := hcode av' (fun z hz => (mem_stageSet o w z).2 (hd2.1.1 z hz))
      refine ⟨c, a, c', a', (isLeastCodeTriple_iff_isLeastDef em noLast S hxw hDT hcode hE hR hc ha).2 hd1,
        (isLeastCodeTriple_iff_isLeastDef em noLast S hyw hDT hcode hE hR hc' ha').2 hd2, ?_⟩
      refine (codeTripleLtD_iff em noLast S hE hc hc' ha ha' (hRl hd1.1.1 hd2.1.1)).2 ?_
      rcases htt with h | ⟨-, h⟩
      · exact absurd h (o.irrefl w)
      · exact h

end L

end Constructible.Hierarchy
