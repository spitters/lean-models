/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.TripleOrder
import Constructible.WellOrder.Universe.DefiningTriples

/-!
# The order of coded defining triples, inside a universe

The general form of `Constructible.WellOrder.TripleOrder`: relative to `[Truth]` and over a universe
`M : Univ V S` with numerals `N : M.NatStages`. On codes the order of the defining triples of one stage is
`CodeTripleLt E R` (`NatStages.codeTripleLt_iff`). For `x` outside `L_w`, the least coded triple of `x` in the triple
set `DT` over `L_w` is its least defining triple (`NatStages.isLeastCodeTriple_iff_isLeastDef`). Hence the successor
step of the order `M.lt` (`NatStages.succLt_iff`): on `L_{w+1}`, `M.lt` is `SuccLt`. The hypothesis `hcode` says that
every finite list of elements of `L_w` has a valuation code.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- The order of coded triples of one stage: the formula codes in the code order `E`, or equal
formula codes and the valuation codes `a`, `a'` (of lengths `n`, `n'`) in shortlex order by `R`. -/
def CodeTripleLt (E R c a c' a' n n' : S) : Prop :=
  J ((∃ p, M.mem p E ∧ M.IsPair p c c') ∨ (c = c' ∧ M.SLexRel R a a' n n'))

instance (E R c a c' a' n n' : S) : Closed (M.CodeTripleLt E R c a c' a' n n') := inferInstanceAs (Closed (J _))

/-- `n` is the domain of the valuation code `s`: the indices `i` with a pair `(i, x)` in `s`. -/
def IsDom (s n : S) : Prop := ∀ i, M.mem i n ↔ J (∃ x, M.Rel s i x)

instance (s n : S) : Closed (M.IsDom s n) := inferInstanceAs (Closed (∀ i, M.mem i n ↔ J _))

/-- `CodeTripleLt` with the lengths given as the domains of the valuation codes. -/
def CodeTripleLtD (E R c a c' a' : S) : Prop :=
  J (∃ n n', M.IsDom a n ∧ M.IsDom a' n' ∧ M.CodeTripleLt E R c a c' a' n n')

instance (E R c a c' a' : S) : Closed (M.CodeTripleLtD E R c a c' a') := inferInstanceAs (Closed (J _))

/-- `((x, c), a) ∈ DT` with the pairs named. -/
def InTripleSet (DT x c a : S) : Prop := J (∃ q p, M.IsPair q x c ∧ M.IsPair p q a ∧ M.mem p DT)

instance (DT x c a : S) : Closed (M.InTripleSet DT x c a) := inferInstanceAs (Closed (J _))

/-- `(c, a)` is the least coded triple of `x` in `DT` for the order `CodeTripleLtD E R`. -/
def IsLeastCodeTriple (DT E R x c a : S) : Prop :=
  M.InTripleSet DT x c a ∧ ∀ c' a', M.InTripleSet DT x c' a' → M.CodeTripleLtD E R c' a' c a → J False

instance (DT E R x c a : S) : Closed (M.IsLeastCodeTriple DT E R x c a) :=
  inferInstanceAs (Closed (M.InTripleSet DT x c a ∧
    ∀ c' a', M.InTripleSet DT x c' a' → M.CodeTripleLtD E R c' a' c a → J False))

/-- `x <_L y` on `L_{w+1}` from the order `R` on `L_w`: old elements by `R`, old before new, new
elements by their least coded triples in `DT`. -/
def SuccLt (w : V) (DT E R x y : S) : Prop :=
  J ((M.stageLt w x ∧ M.stageLt w y ∧ M.Rel R x y) ∨ (M.stageLt w x ∧ (M.stageLt w y → J False)) ∨
    ((M.stageLt w x → J False) ∧ (M.stageLt w y → J False) ∧ ∃ c a c' a', M.IsLeastCodeTriple DT E R x c a ∧
      M.IsLeastCodeTriple DT E R y c' a' ∧ M.CodeTripleLtD E R c a c' a'))

instance (w : V) (DT E R x y : S) : Closed (M.SuccLt w DT E R x y) := inferInstanceAs (Closed (J _))

/-! ## New elements of a successor stage -/

variable {M}

/-- **The least defining triple of a set not in `L_w`, among triples of stage `w`**: for `x`
outside `L_w`, `(w, φ, av)` is its least defining triple iff `(φ, av)` is least among the
definitions of `x` over `L_w`. -/
theorem isLeastDef_new_iff {w : V} {x : S} (hx : M.stageLt w x → J False) {φ : Form} {av : List S} :
    M.IsLeastDef x (w, φ, av) ↔ M.Defines w φ av x ∧ ∀ φ' av', M.Defines w φ' av' x →
      (formLt φ' φ ∨ (φ' = φ ∧ Modal.SLex M.lt av' av)) → J False := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun φ' av' hd' hlt => h (w, φ', av') hd' ?_⟩
    exact ret (Or.inr ⟨rfl, ret hlt⟩)
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    rintro ⟨w', φ', av'⟩ hd' hlt
    jcases hlt with h' | ⟨e, h'⟩
    · exact hx (M.stageLt_of_defines hd' h')
    · have e : w' = w := e
      subst e
      jobtain h' := h'
      exact h φ' av' hd' h'

theorem lt_asymm' {x y : S} (h : M.lt x y) : M.lt y x → J False :=
  fun h' => M.ltWO.irrefl x (M.ltWO.trans h h')

/-- The least defining triple of an element of `L_w` has a stage below `w`. -/
theorem leastDef_stage_lt {w : V} {x : S} (hx : M.stageLt w x) {t : Triple V S}
    (ht : M.IsLeastDef x t) : M.o.lt t.1 w := by
  jobtain ⟨m, hm, hmw⟩ := hx
  jobtain ⟨n, φ, qs, hn, hnq, hd⟩ := M.exists_isLeastDef x
  have hle := M.stage_le_of_leastName hn hm
  jobtain e := M.isLeastDef_unique ht hd
  subst e
  exact M.o.lt_of_le_of_lt hle hmw

/-- **Old before new**: an element of `L_w` is below every set outside `L_w`. -/
theorem lt_old_new {w : V} {x y : S} (hx : M.stageLt w x) (hy : M.stageLt w y → J False) :
    M.lt x y := by
  jobtain ⟨n, φ, qs, -, -, hdx⟩ := M.exists_isLeastDef x
  jobtain ⟨m, ψ, qs', -, -, hdy⟩ := M.exists_isLeastDef y
  have h0 : M.o.lt (M.stage n) w := leastDef_stage_lt hx hdx
  refine (M.lt_iff_setLt x y).2 (ret ⟨_, _, hdx, hdy, ret (Or.inl ?_)⟩)
  show M.o.lt (M.stage n) (M.stage m)
  jcases M.o.tri (M.stage m) w with h | h | h
  · exact absurd' (hy (M.stageLt_of_defines hdy.1 h))
  · rw [h]
    exact h0
  · exact M.o.trans h0 h

/-- An element of `L_{w+1}` outside `L_w` has a least defining triple of stage `w`. -/
theorem exists_leastDef_new {w w' : V} (hs : M.o.IsSucc w w') {x : S} (hx : M.stageLt w' x)
    (hxw : M.stageLt w x → J False) : J (∃ φ av, M.IsLeastDef x (w, φ, av)) := by
  jobtain ⟨n, φ, qs, -, -, hd⟩ := M.exists_isLeastDef x
  jobtain ⟨φ1, a1, hd1⟩ := M.defines_of_succ hs hx
  jcases M.o.tri (M.stage n) w with h | h | h
  · exact absurd' (hxw (M.stageLt_of_defines hd.1 h))
  · subst h
    exact ret ⟨φ, _, hd⟩
  · exact absurd' (hd.2 (w, φ1, a1) hd1 (ret (Or.inl h)))

namespace NatStages

variable (N : M.NatStages) (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

/-- **On codes, `CodeTripleLt` is the order of triples of one stage**: with `E` the code order set
and `R` agreeing with `M.lt` on the parameters, the coded comparison is `Rel.formLt`, then the
shortlex order of `M.lt`. -/
theorem codeTripleLt_iff {E R c c' a a' : S} {φ φ' : Form} {av av' : List S}
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hc : N.IsCode c φ) (hc' : N.IsCode c' φ') (ha : N.IsValCode a av) (ha' : N.IsValCode a' av')
    (hR : ∀ x ∈ av, ∀ y ∈ av', (M.Rel R x y ↔ M.lt x y)) :
    M.CodeTripleLt E R c a c' a' (N.numeral av.length) (N.numeral av'.length) ↔
      J (formLt φ φ' ∨ (φ = φ' ∧ Modal.SLex M.lt av av')) := by
  have h1 : (∃ p, M.mem p E ∧ M.IsPair p c c') → formLt φ φ' := by
    rintro ⟨p, hp, hpair⟩
    jobtain ⟨ψ, ψ', d, d', hd, hd', hpair', hlt⟩ := (hE p).1 hp
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hpair hpair'
    subst e1 e2
    jobtain e1 := N.code_inj noLast φ ψ c hc hd
    jobtain e2 := N.code_inj noLast φ' ψ' c' hc' hd'
    rw [e1, e2]
    exact hlt
  have h1' : formLt φ φ' → J (∃ p, M.mem p E ∧ M.IsPair p c c') := fun hlt =>
    map (fun ⟨p, hp⟩ => ⟨p, (hE p).2 (ret ⟨φ, φ', c, c', hc, hc', hp, hlt⟩), hp⟩) (M.exists_pair noLast c c')
  have h3 : Modal.SLex (M.Rel R) av av' ↔ Modal.SLex M.lt av av' := by
    have e := slex_map_iff (M.Rel R) M.lt id av av' (fun x hx y hy => ⟨hR x hx y hy, Iff.rfl⟩)
    simpa using e
  unfold CodeTripleLt
  constructor
  · intro h
    jcases h with hl | ⟨hcc, hl⟩
    · exact ret (Or.inl (h1 hl))
    · subst hcc
      jobtain e := N.code_inj noLast φ φ' c hc hc'
      exact ret (Or.inr ⟨e, h3.1 ((N.slexRel_iff noLast ha ha').1 hl)⟩)
  · intro h
    jcases h with hl | ⟨e, hl⟩
    · exact map Or.inl (h1' hl)
    · subst e
      exact ret (Or.inr ⟨N.code_unique φ c c' hc hc', (N.slexRel_iff noLast ha ha').2 (h3.2 hl)⟩)

/-- **The domain of a valuation code is the numeral of the length.** -/
theorem isDom_iff {s : S} {l : List S} (hs : N.IsValCode s l) (n : S) :
    M.IsDom s n ↔ n = N.numeral l.length := by
  have := M.eqS_closed
  have key : M.IsDom s (N.numeral l.length) := by
    intro i
    rw [N.mem_numeral]
    constructor
    · intro h
      jobtain ⟨j, hj, e⟩ := h
      subst e
      exact ret ⟨l[j]'hj, (N.rel_valCode noLast hs j _).2 (ret (List.getElem?_eq_getElem hj))⟩
    · intro h
      jobtain ⟨x, hx⟩ := h
      jobtain ⟨p, hp, hpair⟩ := hx
      jobtain ⟨j, y, hj, hpair'⟩ := (hs p).1 hp
      obtain ⟨e, -⟩ := M.pair_inj noLast hpair hpair'
      exact ret ⟨j, (List.getElem?_eq_some_iff.1 hj).1, e⟩
  constructor
  · intro h
    exact M.ext n _ (fun z => (h z).trans (key z).symm)
  · rintro rfl
    exact key

/-- **`CodeTripleLtD` is the order of triples of one stage** (`codeTripleLt_iff` without the
length numerals). -/
theorem codeTripleLtD_iff {E R c c' a a' : S} {φ φ' : Form} {av av' : List S}
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hc : N.IsCode c φ) (hc' : N.IsCode c' φ') (ha : N.IsValCode a av) (ha' : N.IsValCode a' av')
    (hR : ∀ x ∈ av, ∀ y ∈ av', (M.Rel R x y ↔ M.lt x y)) :
    M.CodeTripleLtD E R c a c' a' ↔ J (formLt φ φ' ∨ (φ = φ' ∧ Modal.SLex M.lt av av')) := by
  constructor
  · intro h
    jobtain ⟨n, n', hn, hn', h⟩ := h
    rw [(N.isDom_iff noLast ha n).1 hn, (N.isDom_iff noLast ha' n').1 hn'] at h
    exact (N.codeTripleLt_iff noLast hE hc hc' ha ha' hR).1 h
  · intro h
    exact ret ⟨_, _, (N.isDom_iff noLast ha _).2 rfl, (N.isDom_iff noLast ha' _).2 rfl,
      (N.codeTripleLt_iff noLast hE hc hc' ha ha' hR).2 h⟩

/-- **The least coded triple is the least defining triple of the stage**: with `DT` the defining
triples over `L_w` (`exists_defTripleSet`), `E` the code order and `R` agreeing with `M.lt` on
`L_w`, `(c, a)` is least for `x` iff `(φ, av)` defines `x` over `L_w` and no `(φ', av')` defining
`x` over `L_w` is below it (`Rel.formLt`, then the shortlex order of `M.lt`). -/
theorem isLeastCodeTriple_iff {w : V} {DT E R x c a : S} {φ : Form} {av : List S}
    (hDT : ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y (M.stageSet w)) ∧
        ∀ z, M.mem z x ↔ M.mem z (M.stageSet w) ∧ M.SatIn (M.stageSet w) φ (z :: av)))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet w)) → J (∃ s, N.IsValCode s v))
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hR : ∀ x y, M.stageLt w x → M.stageLt w y → (M.Rel R x y ↔ M.lt x y))
    (hc : N.IsCode c φ) (ha : N.IsValCode a av) :
    M.IsLeastCodeTriple DT E R x c a ↔ M.Defines w φ av x ∧ ∀ φ' av', M.Defines w φ' av' x →
      (formLt φ' φ ∨ (φ' = φ ∧ Modal.SLex M.lt av' av)) → J False := by
  -- an entry of `DT` is a defining triple
  have inDT : ∀ {c' a' : S} {φ' : Form} {av' : List S}, N.IsCode c' φ' →
      N.IsValCode a' av' → (M.InTripleSet DT x c' a' ↔ M.Defines w φ' av' x) := by
    intro c' a' φ' av' hc' ha'
    constructor
    · intro h
      jobtain ⟨q, p, hq, hp, hpm⟩ := h
      jobtain ⟨x0, c0, a0, q0, φ0, av0, hq0, hp0, hc0, ha0, hav0, hx0⟩ := (hDT p).1 hpm
      obtain ⟨e1, e2⟩ := M.pair_inj noLast hp hp0
      subst e1 e2
      obtain ⟨e1, e2⟩ := M.pair_inj noLast hq hq0
      subst e1 e2
      jobtain e1 := N.code_inj noLast φ' φ0 c' hc' hc0
      subst e1
      jobtain e2 := N.valCode_inj noLast ha' ha0
      subst e2
      refine ⟨fun y hy => (M.mem_stageSet w y).1 (hav0 y hy), fun z => ?_⟩
      rw [hx0 z, M.mem_stageSet, M.satIn_stageSet]
    · rintro ⟨hav, hx⟩
      jobtain ⟨q, hq⟩ := M.exists_pair noLast x c'
      jobtain ⟨p, hp⟩ := M.exists_pair noLast q a'
      refine ret ⟨q, p, hq, hp, (hDT p).2 (ret ⟨x, c', a', q, φ', av', hq, hp, hc', ha',
        fun y hy => (M.mem_stageSet w y).2 (hav y hy), fun z => ?_⟩)⟩
      rw [hx z, M.mem_stageSet, M.satIn_stageSet]
  have hRl : ∀ {av' : List S}, (∀ y ∈ av', M.stageLt w y) → (∀ y ∈ av, M.stageLt w y) →
      ∀ x ∈ av', ∀ y ∈ av, (M.Rel R x y ↔ M.lt x y) :=
    fun h1 h2 x hx y hy => hR x y (h1 x hx) (h2 y hy)
  unfold IsLeastCodeTriple
  constructor
  · rintro ⟨h1, h2⟩
    have hd := (inDT hc ha).1 h1
    refine ⟨hd, fun φ' av' hd' hlt => ?_⟩
    jobtain ⟨c', hc'⟩ := N.exists_code noLast φ'
    jobtain ⟨a', ha'⟩ := hcode av' (fun y hy => (M.mem_stageSet w y).2 (hd'.1 y hy))
    exact h2 c' a' ((inDT hc' ha').2 hd')
      ((N.codeTripleLtD_iff noLast hE hc' hc ha' ha (hRl hd'.1 hd.1)).2 (ret hlt))
  · rintro ⟨hd, h2⟩
    refine ⟨(inDT hc ha).2 hd, fun c' a' h1 hlt => ?_⟩
    jobtain ⟨q, p, hq, hp, hpm⟩ := h1
    jobtain ⟨x0, c0, a0, q0, φ', av', hq0, hp0, hc0, ha0, -, -⟩ := (hDT p).1 hpm
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hp hp0
    subst e1 e2
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hq hq0
    subst e1 e2
    have hd' := (inDT hc0 ha0).1 (ret ⟨_, _, hq, hp, hpm⟩)
    jobtain hlt := (N.codeTripleLtD_iff noLast hE hc0 hc ha0 ha (hRl hd'.1 hd.1)).1 hlt
    exact h2 φ' av' hd' hlt

/-- **The least coded triple of a new element is its least defining triple**: for `x` outside `L_w`, `c` the code of
`φ` and `a` the valuation code of `av`, `(c, a)` is the least coded triple of `x` in `DT` iff `(w, φ, av)` is the
least defining triple of `x` (`IsLeastDef`). By `lt_iff_setLt`, `M.lt` compares sets by their least defining
triples. -/
theorem isLeastCodeTriple_iff_isLeastDef {w : V} {DT E R x c a : S} {φ : Form} {av : List S}
    (hx : M.stageLt w x → J False)
    (hDT : ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y (M.stageSet w)) ∧
        ∀ z, M.mem z x ↔ M.mem z (M.stageSet w) ∧ M.SatIn (M.stageSet w) φ (z :: av)))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet w)) → J (∃ s, N.IsValCode s v))
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hR : ∀ x y, M.stageLt w x → M.stageLt w y → (M.Rel R x y ↔ M.lt x y))
    (hc : N.IsCode c φ) (ha : N.IsValCode a av) :
    M.IsLeastCodeTriple DT E R x c a ↔ M.IsLeastDef x (w, φ, av) := by
  rw [N.isLeastCodeTriple_iff noLast hDT hcode hE hR hc ha, isLeastDef_new_iff hx]

/-! ## The order on a successor stage -/

/-- **The successor step of the order**: with `DT` the defining triples over `L_w`, `E` the code
order and `R` agreeing with `M.lt` on `L_w`, `SuccLt` is `M.lt` on `L_{w+1}`. -/
theorem succLt_iff {w w' : V} (hs : M.o.IsSucc w w') {DT E R : S}
    (hDT : ∀ p, M.mem p DT ↔ J (∃ x c a q φ av, M.IsPair q x c ∧ M.IsPair p q a ∧ N.IsCode c φ ∧
      N.IsValCode a av ∧ (∀ y ∈ av, M.mem y (M.stageSet w)) ∧
        ∀ z, M.mem z x ↔ M.mem z (M.stageSet w) ∧ M.SatIn (M.stageSet w) φ (z :: av)))
    (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x (M.stageSet w)) → J (∃ s, N.IsValCode s v))
    (hE : ∀ p, M.mem p E ↔ J (∃ φ ψ c d, N.IsCode c φ ∧ N.IsCode d ψ ∧ M.IsPair p c d ∧ formLt φ ψ))
    (hR : ∀ x y, M.stageLt w x → M.stageLt w y → (M.Rel R x y ↔ M.lt x y))
    {x y : S} (hx : M.stageLt w' x) (hy : M.stageLt w' y) :
    M.SuccLt w DT E R x y ↔ M.lt x y := by
  -- the coded entries of a least coded triple
  have codes : ∀ {z c a : S}, M.IsLeastCodeTriple DT E R z c a → J (∃ φ av, N.IsCode c φ ∧ N.IsValCode a av) := by
    rintro z c a ⟨h, -⟩
    jobtain ⟨q, p, hq, hp, hpm⟩ := h
    jobtain ⟨x0, c0, a0, q0, φ0, av0, hq0, hp0, hc0, ha0, -, -⟩ := (hDT p).1 hpm
    obtain ⟨e1, e2⟩ := M.pair_inj noLast hp hp0
    subst e1 e2
    obtain ⟨-, e2⟩ := M.pair_inj noLast hq hq0
    subst e2
    exact ret ⟨φ0, av0, hc0, ha0⟩
  have hRl : ∀ {av av' : List S}, (∀ y ∈ av, M.stageLt w y) → (∀ y ∈ av', M.stageLt w y) →
      ∀ x ∈ av, ∀ y ∈ av', (M.Rel R x y ↔ M.lt x y) :=
    fun h1 h2 x hx y hy => hR x y (h1 x hx) (h2 y hy)
  unfold SuccLt
  jcases Truth.em (M.stageLt w x) with hxw | hxw
  · jcases Truth.em (M.stageLt w y) with hyw | hyw
    · constructor
      · intro h
        jcases h with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact (hR x y hxw hyw).1 h
        · exact absurd' (h hyw)
        · exact absurd' (h hxw)
      · exact fun h => ret (Or.inl ⟨hxw, hyw, (hR x y hxw hyw).2 h⟩)
    · exact ⟨fun _ => lt_old_new hxw hyw, fun _ => ret (Or.inr (Or.inl ⟨hxw, hyw⟩))⟩
  · jcases Truth.em (M.stageLt w y) with hyw | hyw
    · constructor
      · intro h
        jcases h with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
        · exact absurd' (hxw h)
        · exact absurd' (hxw h)
        · exact absurd' (h hyw)
      · exact fun h => absurd' (lt_asymm' (lt_old_new hyw hxw) h)
    · constructor
      · intro h
        jcases h with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨_, _, c, a, c', a', h1, h2, h3⟩
        · exact absurd' (hxw h)
        · exact absurd' (hxw h)
        · jobtain ⟨φ, av, hc, ha⟩ := codes h1
          jobtain ⟨φ', av', hc', ha'⟩ := codes h2
          have hd1 := (N.isLeastCodeTriple_iff_isLeastDef noLast hxw hDT hcode hE hR hc ha).1 h1
          have hd2 := (N.isLeastCodeTriple_iff_isLeastDef noLast hyw hDT hcode hE hR hc' ha').1 h2
          refine (M.lt_iff_setLt x y).2 (ret ⟨_, _, hd1, hd2, ret (Or.inr ⟨rfl, ?_⟩)⟩)
          exact (N.codeTripleLtD_iff noLast hE hc hc' ha ha' (hRl hd1.1.1 hd2.1.1)).1 h3
      · intro hlt
        jobtain ⟨t, t', hdx, hdy, htt⟩ := (M.lt_iff_setLt x y).1 hlt
        jobtain ⟨φ, av, hd1⟩ := exists_leastDef_new hs hx hxw
        jobtain ⟨φ', av', hd2⟩ := exists_leastDef_new hs hy hyw
        jobtain e1 := M.isLeastDef_unique hdx hd1
        jobtain e2 := M.isLeastDef_unique hdy hd2
        subst e1 e2
        jobtain ⟨c, hc⟩ := N.exists_code noLast φ
        jobtain ⟨c', hc'⟩ := N.exists_code noLast φ'
        jobtain ⟨a, ha⟩ := hcode av (fun z hz => (M.mem_stageSet w z).2 (hd1.1.1 z hz))
        jobtain ⟨a', ha'⟩ := hcode av' (fun z hz => (M.mem_stageSet w z).2 (hd2.1.1 z hz))
        refine ret (Or.inr (Or.inr ⟨hxw, hyw, c, a, c', a',
          (N.isLeastCodeTriple_iff_isLeastDef noLast hxw hDT hcode hE hR hc ha).2 hd1,
          (N.isLeastCodeTriple_iff_isLeastDef noLast hyw hDT hcode hE hR hc' ha').2 hd2, ?_⟩))
        refine (N.codeTripleLtD_iff noLast hE hc hc' ha ha' (hRl hd1.1.1 hd2.1.1)).2 ?_
        jcases htt with h | ⟨-, h⟩
        · exact absurd' (M.o.irrefl w h)
        · exact h

end NatStages

end Constructible.Univ
