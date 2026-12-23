/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Ordinal

/-!
# The order of names compared with the order by sets

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`.

`lt` (`Constructible.Universe`, `Constructible.Order`) orders sets by their least names, and compares
the parameters of names as names. Gödel's order compares sets by the least triple (stage, formula,
parameter list) defining them, with the parameters compared as sets in the order itself. This file
proves that the two agree: `lt` satisfies the recursion of the order by sets.

* `Defines w φ a x`: `x = {z ∈ L_w | L_w ⊨ φ[z, a]}`, with satisfaction in `L_w` as a predicate
  on the universe (`SatR (stageLt w)`), the parameters `a` in `L_w`.
* `TripleLt`: stage, then formula, then the parameter lists in the shortlex order of
  `lt`. `IsLeastDef x t`: `t` defines `x` and no triple below `t` defines `x`.
* `Univ.leastName_params`: the parameters of a least name are least names (replacing a parameter by
  the least name of its set gives a smaller name of the same set).
* `Univ.isLeastDef_of_leastName`: the triple of the least name of `x` is the least triple defining
  `x`; `isLeastDef_unique`.
* `lt_iff_setLt`: **`lt x y` iff the least defining triple of `x` is below that of `y`.**

So the order by names is the order by sets. Parameter lists are compared in the shortlex order of
`lt` (shorter lists first, then lexicographically). A formula's valuation is a list, so names
with the same formula may carry parameter lists of different lengths (unused trailing parameters);
the least name never carries such a parameter list when a shorter one defines the same set.

Counterpart: Gödel's `<_L` (Devlin, *Constructibility*, II.3: `x <_L y` iff the least stage, then
the least defining formula, then the `<_L`-least parameter tuple compare); Jech, *Set Theory*,
Theorem 13.18; Paulson, Isabelle/ZF `AC_in_L.thy` (the order of `L` by the least defining triple
through the enumeration of formulas).
-/

set_option linter.concreteInstances false

universe u

/-! ## Lexicographic orders under maps and replacement -/

namespace Constructible.Rel

open Truth

section Lists

variable [Truth] {α : Type u}

theorem lex_replace (r : α → α → Prop) (s t : List α) {a a' : α} (h : r a' a) :
    Modal.Lex r (s ++ a' :: t) (s ++ a :: t) := by
  induction s with
  | nil => exact ret (Or.inl h)
  | cons b s ih => exact ret (Or.inr ⟨rfl, ih⟩)

theorem slex_replace (r : α → α → Prop) (s t : List α) {a a' : α} (h : r a' a) :
    Modal.SLex r (s ++ a' :: t) (s ++ a :: t) :=
  ret (Or.inr ⟨by simp, lex_replace r s t h⟩)

end Lists

end Constructible.Rel

namespace Constructible.Hierarchy

section Lists

variable {α β : Type u}

theorem lex_map_iff (r : α → α → Prop) (r' : β → β → Prop) (f : β → α) :
    ∀ (l l' : List β), (∀ a ∈ l, ∀ b ∈ l', (r (f a) (f b) ↔ r' a b) ∧ (f a = f b ↔ a = b)) →
      (Lex r (l.map f) (l'.map f) ↔ Lex r' l l') := by
  intro l
  induction l with
  | nil => intro l' _; cases l' <;> simp [Lex]
  | cons a as ih =>
    intro l' h
    cases l' with
    | nil => simp [Lex]
    | cons b bs =>
      simp only [List.map_cons, lex_cons_cons]
      have hab := h a List.mem_cons_self b List.mem_cons_self
      rw [hab.1, hab.2, ih bs (fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]

theorem slex_map_iff (r : α → α → Prop) (r' : β → β → Prop) (f : β → α) (l l' : List β)
    (h : ∀ a ∈ l, ∀ b ∈ l', (r (f a) (f b) ↔ r' a b) ∧ (f a = f b ↔ a = b)) :
    SLex r (l.map f) (l'.map f) ↔ SLex r' l l' := by
  unfold SLex
  rw [List.length_map, List.length_map, lex_map_iff r r' f l l' h]

end Lists

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-! ## Definitions over a stage, as predicates on the universe -/

/-- `x = {z ∈ L_w | L_w ⊨ φ[z, a]}`, with the parameters `a` in `L_w`. -/
def Defines (w : V) (φ : Form) (a : List S) (x : S) : Prop :=
  (∀ p ∈ a, M.stageLt w p) ∧ ∀ z, M.mem z x ↔ M.stageLt w z ∧ M.Sat w φ (z :: a)

instance (w : V) (φ : Form) (a : List S) (x : S) : Closed (M.Defines w φ a x) :=
  inferInstanceAs (Closed ((∀ p ∈ a, M.stageLt w p) ∧ ∀ z, M.mem z x ↔ M.stageLt w z ∧ M.Sat w φ (z :: a)))

/-- **The set of a name is the set it defines.** -/
theorem defines_denote {n : M.Name} {φ : Form} {qs : List M.Name} (h : M.IsNode n φ qs) :
    M.Defines (M.stage n) φ (qs.map M.denote) (M.denote n) := by
  refine ⟨fun p hp => ?_, M.isNode_mem h⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ret ⟨q, rfl, M.isNode_lt h q hq⟩

/-- Two sets defined by the same triple are equal. -/
theorem defines_unique {w : V} {φ : Form} {a : List S} {x y : S}
    (hx : M.Defines w φ a x) (hy : M.Defines w φ a y) : x = y :=
  M.ext x y fun z => (hx.2 z).trans (hy.2 z).symm

/-! ## The order of the sets is a well-order -/

/-- **`lt` is a well-order.** Counterpart: Gödel's `<_L`. -/
def ltWO : Modal.WO S where
  lt := M.lt
  lt_closed _ _ := inferInstance
  wf := by
    have key : ∀ n : M.Name, ∀ x, M.IsLeastName x n → Truth.Acc M.lt x := by
      intro n
      refine M.nameLt_wf.induction (C := fun n => ∀ x, M.IsLeastName x n → Truth.Acc M.lt x) n fun n ih x hx => ?_
      refine Truth.Acc.intro _ fun y h => ?_
      jobtain ⟨m, n', hm, hn', hlt⟩ := h
      jobtain rfl := M.leastName_unique hn' hx
      exact ih m hlt y hm
    constructor
    intro x
    jobtain ⟨n, hn⟩ := M.exists_leastName x
    exact key n x hn
  trans := by
    intro x y z h h'
    jobtain ⟨n, m, hn, hm, h1⟩ := h
    jobtain ⟨m', k, hm', hk, h2⟩ := h'
    jobtain rfl := M.leastName_unique hm' hm
    exact ret ⟨n, k, hn, hk, M.nameLt_trans h1 h2⟩
  tri := by
    intro x y
    jobtain ⟨n, hn⟩ := M.exists_leastName x
    jobtain ⟨m, hm⟩ := M.exists_leastName y
    jcases M.nameLt_tri n m with h | rfl | h
    · exact ret (Or.inl (ret ⟨n, m, hn, hm, h⟩))
    · exact ret (Or.inr (Or.inl (hn.1.symm.trans hm.1)))
    · exact ret (Or.inr (Or.inr (ret ⟨m, n, hm, hn, h⟩)))

/-! ## The parameters of least names -/

instance (x : S) (n : M.Name) : Closed (M.IsLeastName x n) :=
  have := M.eqS_closed
  inferInstanceAs (Closed (M.denote n = x ∧ ∀ m, M.denote m = x → M.nameLt m n → J False))

/-- A name of an earlier stage is smaller. -/
theorem nameLt_of_stage {n m : M.Name} (h : M.o.lt (M.stage n) (M.stage m)) : M.nameLt n m := by
  obtain ⟨φ, qs, hn⟩ := M.isNode_exists n
  obtain ⟨ψ, rs, hm⟩ := M.isNode_exists m
  exact (M.nameLt_iff hn hm).2 (ret (Or.inl h))

theorem stage_le_of_leastName {x : S} {n m : M.Name} (hn : M.IsLeastName x n)
    (hm : M.denote m = x) : M.o.le (M.stage n) (M.stage m) := by
  jcases M.o.tri (M.stage n) (M.stage m) with h | h | h
  · exact M.o.le_of_lt h
  · exact ret (Or.inr h)
  · exact absurd' (hn.2 m hm (M.nameLt_of_stage h))

/-- A list of sets in `L_w` has a list of least names, each of stage below `w`. -/
theorem exists_leastNames (w : V) (a : List S) (ha : ∀ p ∈ a, M.stageLt w p) :
    J (∃ qs : List M.Name, qs.map M.denote = a ∧ (∀ q ∈ qs, M.IsLeastName (M.denote q) q) ∧
      ∀ q ∈ qs, M.o.lt (M.stage q) w) := by
  induction a with
  | nil => exact ret ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | cons p a ih =>
    jobtain ⟨qs, h1, h2, h3⟩ := ih (fun p' hp' => ha p' (List.mem_cons_of_mem _ hp'))
    jobtain ⟨q, hq⟩ := M.exists_leastName p
    jobtain ⟨m, hm, hmw⟩ := ha p List.mem_cons_self
    refine ret ⟨q :: qs, by simp [h1, hq.1], ?_, ?_⟩
    · intro r hr
      cases hr with
      | head => exact hq.1 ▸ hq
      | tail _ hr => exact h2 r hr
    · intro r hr
      cases hr with
      | head => exact M.o.lt_of_le_of_lt (M.stage_le_of_leastName hq hm) hmw
      | tail _ hr => exact h3 r hr

/-- **The parameters of a least name are least names.** -/
theorem leastName_params {x : S} {n : M.Name} (hn : M.IsLeastName x n) {φ : Form} {qs : List M.Name}
    (hq : M.IsNode n φ qs) : ∀ q ∈ qs, M.IsLeastName (M.denote q) q := by
  intro q hqmem
  jobtain ⟨q', hq'⟩ := M.exists_leastName (M.denote q)
  jcases M.nameLt_tri q q' with h | rfl | h
  · exact absurd' (hq'.2 q rfl h)
  · exact hq'
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hqmem
    have hstage : M.o.le (M.stage q') (M.stage q) := M.stage_le_of_leastName hq' rfl
    have hlt := M.isNode_lt hq
    jobtain ⟨n', hs, hn'⟩ := M.isNode_mk (M.stage n) φ (s ++ q' :: t) (by
      intro p hp
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · exact hlt p (by simp [hp])
      · exact M.o.lt_of_le_of_lt hstage (hlt q (by simp))
      · exact hlt p (by simp [hp]))
    have hmap : (s ++ q' :: t).map M.denote = (s ++ q :: t).map M.denote := by simp [hq'.1]
    have hx : M.denote n' = x := by
      have e1 := M.defines_denote hn'
      rw [hmap, hs] at e1
      exact (M.defines_unique e1 (M.defines_denote hq)).trans hn.1
    exact absurd' (hn.2 n' hx ((M.nameLt_iff hn' hq).2
      (ret (Or.inr ⟨hs, ret (Or.inr ⟨rfl, slex_replace _ _ _ h⟩)⟩))))

/-- On least names, `lt` is the order of names. -/
theorem lt_iff_nameLt_of_least {p q : M.Name} (hp : M.IsLeastName (M.denote p) p)
    (hq : M.IsLeastName (M.denote q) q) : M.lt (M.denote p) (M.denote q) ↔ M.nameLt p q := by
  constructor
  · intro h
    jobtain ⟨n, m, hn, hm, hlt⟩ := h
    jobtain rfl := M.leastName_unique hn hp
    jobtain rfl := M.leastName_unique hm hq
    exact hlt
  · intro h
    exact ret ⟨p, q, hp, hq, h⟩

/-- On least names, `denote` is injective. -/
theorem eq_iff_of_least {p q : M.Name} (hp : M.IsLeastName (M.denote p) p)
    (hq : M.IsLeastName (M.denote q) q) : J (M.denote p = M.denote q) ↔ J (p = q) := by
  constructor
  · intro h
    jobtain h := h
    rw [h] at hp
    exact M.leastName_unique hp hq
  · exact map (congrArg M.denote)

theorem slex_lt_iff_of_least (ps qs : List M.Name)
    (hps : ∀ p ∈ ps, M.IsLeastName (M.denote p) p) (hqs : ∀ q ∈ qs, M.IsLeastName (M.denote q) q) :
    Modal.SLex M.lt (ps.map M.denote) (qs.map M.denote) ↔ Modal.SLex M.nameLt ps qs :=
  Rel.slex_map_iff M.lt M.nameLt M.denote ps qs fun a ha b hb =>
    ⟨M.lt_iff_nameLt_of_least (hps a ha) (hqs b hb), M.eq_iff_of_least (hps a ha) (hqs b hb)⟩

/-! ## The order by sets -/

omit [Truth] in
variable (V S) in
/-- A defining triple: stage, formula, parameters. -/
abbrev Triple : Type u := V × Form × List S

/-- The order of triples: stage, then formula, then the parameter lists in the shortlex order of
`lt`. -/
def TripleLt (t t' : Triple V S) : Prop :=
  J (M.o.lt t.1 t'.1 ∨ (t.1 = t'.1 ∧ J (formLt t.2.1 t'.2.1 ∨ (t.2.1 = t'.2.1 ∧ Modal.SLex M.lt t.2.2 t'.2.2))))

instance (t t' : Triple V S) : Closed (M.TripleLt t t') := inferInstanceAs (Closed (J _))

/-- `t` is the least triple defining `x`. -/
def IsLeastDef (x : S) (t : Triple V S) : Prop :=
  M.Defines t.1 t.2.1 t.2.2 x ∧ ∀ t' : Triple V S, M.Defines t'.1 t'.2.1 t'.2.2 x → M.TripleLt t' t → J False

/-- **The order by sets**: by least defining triples. -/
def SetLt (x y : S) : Prop :=
  J (∃ t t', M.IsLeastDef x t ∧ M.IsLeastDef y t' ∧ M.TripleLt t t')

theorem tripleLt_tri (t t' : Triple V S) : J (M.TripleLt t t' ∨ t = t' ∨ M.TripleLt t' t) := by
  obtain ⟨w, φ, a⟩ := t
  obtain ⟨w', φ', a'⟩ := t'
  simp only [TripleLt]
  jcases M.o.tri w w' with h | rfl | h
  · exact ret (Or.inl (ret (Or.inl h)))
  · jcases formLt_tri φ φ' with h | rfl | h
    · exact ret (Or.inl (ret (Or.inr ⟨rfl, ret (Or.inl h)⟩)))
    · jcases Modal.slex_tri M.lt a a' (fun x _ y _ => M.ltWO.tri x y) with h | rfl | h
      · exact ret (Or.inl (ret (Or.inr ⟨rfl, ret (Or.inr ⟨rfl, h⟩)⟩)))
      · exact ret (Or.inr (Or.inl rfl))
      · exact ret (Or.inr (Or.inr (ret (Or.inr ⟨rfl, ret (Or.inr ⟨rfl, h⟩)⟩))))
    · exact ret (Or.inr (Or.inr (ret (Or.inr ⟨rfl, ret (Or.inl h)⟩))))
  · exact ret (Or.inr (Or.inr (ret (Or.inl h))))

theorem isLeastDef_unique {x : S} {t t' : Triple V S} (h : M.IsLeastDef x t) (h' : M.IsLeastDef x t') :
    J (t = t') := by
  jcases M.tripleLt_tri t t' with hl | he | hl
  · exact absurd' (h'.2 t h.1 hl)
  · exact ret he
  · exact absurd' (h.2 t' h'.1 hl)

/-- **The triple of the least name is the least defining triple.** -/
theorem isLeastDef_of_leastName {x : S} {n : M.Name} (hn : M.IsLeastName x n) {φ : Form} {qs : List M.Name}
    (hq : M.IsNode n φ qs) : M.IsLeastDef x (M.stage n, φ, qs.map M.denote) := by
  refine ⟨hn.1 ▸ M.defines_denote hq, ?_⟩
  rintro ⟨w', φ', a'⟩ hd hlt
  jobtain ⟨qs', rfl, h2, h3⟩ := M.exists_leastNames w' a' hd.1
  jobtain ⟨m, rfl, hm⟩ := M.isNode_mk w' φ' qs' h3
  refine hn.2 m (M.defines_unique (M.defines_denote hm) hd) ((M.nameLt_iff hm hq).2 ?_)
  rw [← M.slex_lt_iff_of_least qs' qs h2 (M.leastName_params hn hq)]
  exact hlt

/-- Every set has a least defining triple, the triple of its least name. -/
theorem exists_isLeastDef (x : S) :
    J (∃ n φ qs, M.IsLeastName x n ∧ M.IsNode n φ qs ∧ M.IsLeastDef x (M.stage n, φ, qs.map M.denote)) := by
  jobtain ⟨n, hn⟩ := M.exists_leastName x
  obtain ⟨φ, qs, h⟩ := M.isNode_exists n
  exact ret ⟨n, φ, qs, hn, h, M.isLeastDef_of_leastName hn h⟩

/-- **The order of names is the order by sets**: `lt x y` iff the least defining triple of `x`
is below the least defining triple of `y` (stage, formula, then parameters in the shortlex order
of `lt`). -/
theorem lt_iff_setLt (x y : S) : M.lt x y ↔ M.SetLt x y := by
  have : Closed (M.SetLt x y) := inferInstanceAs (Closed (J _))
  jobtain ⟨n, φ, qs, hn, hnq, hdx⟩ := M.exists_isLeastDef x
  jobtain ⟨m, φ', qs', hm, hmq, hdy⟩ := M.exists_isLeastDef y
  have key : M.nameLt n m ↔ M.TripleLt (M.stage n, φ, qs.map M.denote) (M.stage m, φ', qs'.map M.denote) := by
    rw [M.nameLt_iff hnq hmq, ← M.slex_lt_iff_of_least qs qs' (M.leastName_params hn hnq) (M.leastName_params hm hmq)]
    exact Iff.rfl
  constructor
  · intro h
    jobtain ⟨n', m', hn', hm', h⟩ := h
    jobtain rfl := M.leastName_unique hn hn'
    jobtain rfl := M.leastName_unique hm hm'
    exact ret ⟨_, _, hdx, hdy, key.1 h⟩
  · intro h
    jobtain ⟨t, t', ht, ht', h⟩ := h
    jobtain rfl := M.isLeastDef_unique ht hdx
    jobtain rfl := M.isLeastDef_unique ht' hdy
    exact ret ⟨n, m, hn, hm, key.2 h⟩

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- `x = {z ∈ L_w | L_w ⊨ φ[z, a]}`, with the parameters `a` in `L_w`. -/
def Defines (w : W) (φ : Form) (a : List (L o)) (x : L o) : Prop :=
  (∀ p ∈ a, stageLt o w p) ∧
    ∀ z, mem o z x ↔ stageLt o w z ∧ SatR (stageLt o w) (mem o) Eq φ (z :: a)

/-- **The set named by a name is the set it defines.** -/
theorem defines_mk (w : W) (φ : Form) (qs : List (WName o))
    (hwf : Name.WF o (Name.node w φ (qs.map Subtype.val))) :
    Defines o w φ (qs.map (mk o)) (mk o ⟨_, hwf⟩) := by
  have hqs : ∀ q ∈ qs, o.lt q.1.stage w := fun q hq =>
    ((Name.WF_node o).1 hwf q.1 (List.mem_map_of_mem hq)).1
  refine ⟨fun p hp => ?_, Univ.mem_name o w φ qs hwf⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨q, rfl, hqs q hq⟩

/-- Two sets defined by the same triple are equal. -/
theorem defines_unique {w : W} {φ : Form} {a : List (L o)} {x y : L o}
    (hx : Defines o w φ a x) (hy : Defines o w φ a y) : x = y :=
  ext o x y fun z => (hx.2 z).trans (hy.2 z).symm

theorem stage_le_of_leastName {x : L o} {n m : WName o} (hn : IsLeastName o x n)
    (hm : mk o m = x) : o.le n.1.stage m.1.stage := by
  rcases o.tri n.1.stage m.1.stage with h | h | h
  · exact o.le_of_lt h
  · exact Or.inr h
  · exfalso
    apply hn.2 m hm
    cases hm' : m.1 with
    | node v φ ps =>
      cases hn' : n.1 with
      | node v' φ' ps' =>
        rw [hm', hn'] at h
        rw [Name.nlt_node]
        exact Or.inl h

/-- A defining triple: stage, formula, parameters. -/
abbrev Triple : Type u := W × Form × List (L o)

/-- The order of triples: stage, then formula, then the parameter lists in the shortlex order of
`L.lt`. -/
def TripleLt (t t' : Triple o) : Prop :=
  o.lt t.1 t'.1 ∨ (t.1 = t'.1 ∧ (Form.lt t.2.1 t'.2.1 ∨ (t.2.1 = t'.2.1 ∧ SLex (lt o) t.2.2 t'.2.2)))

/-- `t` is the least triple defining `x`. -/
def IsLeastDef (x : L o) (t : Triple o) : Prop :=
  Defines o t.1 t.2.1 t.2.2 x ∧ ∀ t', Defines o t'.1 t'.2.1 t'.2.2 x → ¬ TripleLt o t' t

/-- **The order by sets**: by least defining triples. -/
def SetLt (x y : L o) : Prop :=
  ∃ t t', IsLeastDef o x t ∧ IsLeastDef o y t' ∧ TripleLt o t t'

theorem isLeastDef_unique {x : L o} {t t' : Triple o} (em : ∀ p : Prop, p ∨ ¬ p)
    (h : IsLeastDef o x t) (h' : IsLeastDef o x t') : t = t' := by
  recover em => (Univ.classic em o).isLeastDef_unique (x := x) (t := t) (t' := t')
    (by recover h) (by recover h')

variable (em : ∀ p : Prop, p ∨ ¬ p)

include em in
/-- Every set has a least defining triple, the triple of its least name. -/
theorem exists_isLeastDef (x : L o) :
    ∃ n : WName o, ∃ w φ, ∃ qs : List (WName o), IsLeastName o x n ∧
      n.1 = Name.node w φ (qs.map Subtype.val) ∧ IsLeastDef o x (w, φ, qs.map (mk o)) := by
  have h : ∃ (n : WName o) (φ : Form) (qs : List (WName o)), IsLeastName o x n ∧
      n.1 = Name.node n.1.stage φ (qs.map Subtype.val) ∧ IsLeastDef o x (n.1.stage, φ, qs.map (mk o)) := by
    recover em => (Univ.classic em o).exists_isLeastDef x
  obtain ⟨n, φ, qs, h⟩ := h
  exact ⟨n, _, φ, qs, h⟩

include em in
/-- **The order of names is the order by sets**: `L.lt x y` iff the least defining triple of `x`
is below the least defining triple of `y` (stage, formula, then parameters in the shortlex order
of `L.lt`). -/
theorem lt_iff_setLt (x y : L o) : lt o x y ↔ SetLt o x y := by
  recover em => (Univ.classic em o).lt_iff_setLt x y

end L

end Constructible.Hierarchy
