/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.Formula

/-!
# Names of constructible sets, membership and equivalence, relative to a modality

The constructions of `Constructible.Names`, with satisfaction and equality relative to `[Truth]`.

A well-order `W` (the structure `WO`: a well-founded, transitive, trichotomous relation) indexes the
stages. A name `node w φ ps` denotes `{x ∈ L_w | L_w ⊨ φ[x, ps]}`, where `L_w` consists of the
denotations of the well-formed names of stage below `w`. Membership `Name.mem` and equivalence
`Name.eqv` are defined together by one well-founded recursion (`Name.rel`) with values in `Prop`,
over tasks `(kind, x, y)` ordered by `TLt`: a task is below another when both its stages lie below
the larger stage of the other, or when it is an equivalence task whose stages are at most the
larger stage of a membership task. The only inductive types are finitary (`Form`, `Name`).

* `x ∈ node v φ ps` iff some `y` of stage below `v` is equivalent to `x` and `L_v ⊨ φ[y, ps]`;
* `node v φ ps ≈ node v' φ' ps'` iff every member representative of either side has an
  equivalent member representative on the other side.

Main results: `Name.eqv_refl`, `Name.eqv_symm`, `Name.eqv_trans` (`Name.eqv_equiv`), the
compatibility of `Name.mem` with `Name.eqv`, and extensionality `Name.eqv_iff_mem`.

Counterpart: Gödel's constructible hierarchy `L_{α+1} = Def(L_α)`; the stages follow Park's staged
sets (the stage of a name as its birthday); the presentation by names over a well-order follows
the material/structural correspondence of Osius and Shulman (an `∈`-structure as a type with a
well-founded extensional relation). Paulson's Isabelle/ZF development defines `L` inside ZF by
transfinite recursion over the ordinals; here the recursion is over a given well-order and the sets
are quotients of names.
-/

set_option linter.concreteInstances false

namespace Constructible.Modal

open Truth

variable [Truth]

universe u

/-- A well-order: well-founded, transitive and trichotomous. -/
structure WO (W : Type u) where
  /-- The strict order. -/
  lt : W → W → Prop
  /-- The order is closed. -/
  lt_closed : ∀ a b : W, Closed (lt a b)
  /-- Well-foundedness. -/
  wf : Truth.WF lt
  /-- Transitivity. -/
  trans : ∀ {a b c : W}, lt a b → lt b c → lt a c
  /-- Trichotomy. -/
  tri : ∀ a b : W, J (lt a b ∨ a = b ∨ lt b a)

namespace WO

variable {W : Type u} (o : WO W)

instance (a b : W) : Closed (o.lt a b) := o.lt_closed a b

/-- The non-strict order. -/
def le (a b : W) : Prop := J (o.lt a b ∨ a = b)

instance (a b : W) : Closed (o.le a b) := inferInstanceAs (Closed (J _))

theorem irrefl (a : W) : o.lt a a → J False := fun h =>
  (o.wf.induction (C := fun x => o.lt x x → J False) a (fun x ih hx => ih x hx hx)) h

theorem le_refl (a : W) : o.le a a := ret (Or.inr rfl)

theorem lt_of_lt_of_le {a b c : W} (h1 : o.lt a b) (h2 : o.le b c) : o.lt a c := by
  jcases h2 with h2 | rfl
  · exact o.trans h1 h2
  · exact h1

theorem lt_of_le_of_lt {a b c : W} (h1 : o.le a b) (h2 : o.lt b c) : o.lt a c := by
  jcases h1 with h1 | rfl
  · exact o.trans h1 h2
  · exact h2

theorem le_of_lt {a b : W} (h : o.lt a b) : o.le a b := ret (Or.inl h)

/-- Two elements have a common upper bound that is one of them. -/
theorem exists_max (a b : W) : J (∃ c, o.le a c ∧ o.le b c ∧ (c = a ∨ c = b)) := by
  jcases o.tri a b with h | h | h
  · exact ret ⟨b, o.le_of_lt h, o.le_refl b, Or.inr rfl⟩
  · subst h; exact ret ⟨a, o.le_refl a, o.le_refl a, Or.inl rfl⟩
  · exact ret ⟨a, o.le_refl a, o.le_of_lt h, Or.inl rfl⟩

/-- Below `w`, two elements have a common upper bound below `w`. -/
theorem exists_max_lt {a b w : W} (ha : o.lt a w) (hb : o.lt b w) :
    J (∃ c, o.lt c w ∧ o.le a c ∧ o.le b c) := by
  jobtain ⟨c, hac, hbc, hc⟩ := o.exists_max a b
  rcases hc with rfl | rfl
  · exact ret ⟨_, ha, hac, hbc⟩
  · exact ret ⟨_, hb, hac, hbc⟩

end WO

/-- Names of constructible sets over the stages `W`: `node w φ ps` stands for
`{x ∈ L_w | L_w ⊨ φ[x, ps]}`. -/
inductive Name (W : Type u) : Type u where
  | node (w : W) (φ : Form) (ps : List (Name W))

namespace Name

variable {W : Type u} (o : WO W)

/-- The stage of a name. -/
def stage : Name W → W
  | node w _ _ => w

/-- The formula of a name. -/
def form : Name W → Form
  | node _ φ _ => φ

/-- The parameters of a name. -/
def params : Name W → List (Name W)
  | node _ _ ps => ps

mutual
/-- A name is well formed when the stages of its parameters lie below its stage, hereditarily. -/
def WF : Name W → Prop
  | node w _ ps => WFL w ps
/-- The parameter lists of well-formed names of stage `w`. -/
def WFL (w : W) : List (Name W) → Prop
  | [] => True
  | p :: ps => (o.lt p.stage w ∧ WF p) ∧ WFL w ps
end

theorem WFL_iff (w : W) (ps : List (Name W)) :
    WFL o w ps ↔ ∀ p ∈ ps, o.lt p.stage w ∧ WF o p := by
  induction ps with
  | nil => simp [WFL]
  | cons p ps ih => simp [WFL, ih]

theorem WF_node {w : W} {φ : Form} {ps : List (Name W)} :
    WF o (node w φ ps) ↔ ∀ p ∈ ps, o.lt p.stage w ∧ WF o p := by
  simp only [WF]; exact WFL_iff o w ps

/-- The domain of stage `v`: the well-formed names of stage below `v`. -/
def D (v : W) (x : Name W) : Prop := WF o x ∧ o.lt x.stage v

/-- A task: membership (`false`) or equivalence (`true`) of two names. -/
abbrev Task (W : Type u) := Bool × Name W × Name W

/-- The order of tasks: each stage is below one of the two stages of the other task, or the first task is
an equivalence, the other a membership, and each stage is at most one of the two stages of the other. -/
def TLt (t s : Task W) : Prop :=
  J (((o.lt t.2.1.stage s.2.1.stage ∨ o.lt t.2.1.stage s.2.2.stage) ∧
    (o.lt t.2.2.stage s.2.1.stage ∨ o.lt t.2.2.stage s.2.2.stage)) ∨
  (t.1 = true ∧ s.1 = false ∧
    (o.le t.2.1.stage s.2.1.stage ∨ o.le t.2.1.stage s.2.2.stage) ∧
    (o.le t.2.2.stage s.2.1.stage ∨ o.le t.2.2.stage s.2.2.stage)))

theorem TLt_wf : Truth.WF (TLt o) := by
  -- Every task whose stages are at most `w` is accessible, by induction on `w`.
  have key : ∀ w : W, ∀ t : Task W, o.le t.2.1.stage w → o.le t.2.2.stage w → Truth.Acc (TLt o) t := by
    intro w
    refine o.wf.induction w ?_
    · intro w ih
      -- tasks with both stages below `w` are accessible
      have low : ∀ t : Task W, o.lt t.2.1.stage w → o.lt t.2.2.stage w → Truth.Acc (TLt o) t := by
        intro t h1 h2
        jobtain ⟨c, hc, h1', h2'⟩ := o.exists_max_lt h1 h2
        exact ih c hc t h1' h2'
      have below : ∀ t s : Task W, o.le s.2.1.stage w → o.le s.2.2.stage w →
          ((o.lt t.2.1.stage s.2.1.stage ∨ o.lt t.2.1.stage s.2.2.stage) ∧
            (o.lt t.2.2.stage s.2.1.stage ∨ o.lt t.2.2.stage s.2.2.stage)) → Truth.Acc (TLt o) t := by
        intro t s hs1 hs2 ⟨h1, h2⟩
        apply low
        · rcases h1 with h | h
          · exact o.lt_of_lt_of_le h hs1
          · exact o.lt_of_lt_of_le h hs2
        · rcases h2 with h | h
          · exact o.lt_of_lt_of_le h hs1
          · exact o.lt_of_lt_of_le h hs2
      have leW : ∀ (a b c : W), o.le b w → o.le c w → (o.le a b ∨ o.le a c) → o.le a w := by
        intro a b c hb hc h
        rcases h with h | h
        · jcases h with h | rfl
          · exact o.le_of_lt (o.lt_of_lt_of_le h hb)
          · exact hb
        · jcases h with h | rfl
          · exact o.le_of_lt (o.lt_of_lt_of_le h hc)
          · exact hc
      -- equivalence tasks
      have eqv : ∀ t : Task W, t.1 = true → o.le t.2.1.stage w → o.le t.2.2.stage w →
          Truth.Acc (TLt o) t := by
        intro t ht h1 h2
        refine Truth.Acc.intro _ ?_
        intro s hs
        jcases hs with hs | ⟨_, hf, _⟩
        · exact below s t h1 h2 hs
        · rw [ht] at hf; exact absurd hf (by decide)
      intro t h1 h2
      refine Truth.Acc.intro _ ?_
      intro s hs
      jcases hs with hs | ⟨hs1, _, hs3, hs4⟩
      · exact below s t h1 h2 hs
      · exact eqv s hs1 (leW _ _ _ h1 h2 hs3) (leW _ _ _ h1 h2 hs4)
  constructor
  intro t
  jobtain ⟨c, h1, h2, _⟩ := o.exists_max t.2.1.stage t.2.2.stage
  exact key c t h1 h2

/-- The body of the recursion, for a family `R` of relations (`R false` membership,
`R true` equivalence). -/
def body (R : Bool → Name W → Name W → Prop) : Task W → Prop
  | (false, x, node v φ ps) =>
      J (∃ y, D o v y ∧ R true x y ∧ SatR (D o v) (R false) (R true) φ (y :: ps))
  | (true, node v φ ps, node v' φ' ps') =>
      (∀ c, D o v c → SatR (D o v) (R false) (R true) φ (c :: ps) →
        J (∃ d, D o v' d ∧ R true c d ∧ SatR (D o v') (R false) (R true) φ' (d :: ps'))) ∧
      (∀ d, D o v' d → SatR (D o v') (R false) (R true) φ' (d :: ps') →
        J (∃ c, D o v c ∧ R true c d ∧ SatR (D o v) (R false) (R true) φ (c :: ps)))

instance body_cl (R : Bool → Name W → Name W → Prop) : ∀ t, Closed (body o R t)
  | (false, _, node _ _ _) => inferInstanceAs (Closed (J _))
  | (true, node _ _ _, node _ _ _) => inferInstanceAs (Closed ((∀ _, _ → _ → J _) ∧ ∀ _, _ → _ → J _))

/-- Membership and equivalence of names, by well-founded recursion over `TLt`. -/
def rel : Task W → Prop :=
  Truth.fix (TLt o) (fun t R => body o (fun k x y => ∃ h : TLt o (k, x, y) t, R (k, x, y) h) t)

/-- Membership of names. -/
def mem (x y : Name W) : Prop := rel o (false, x, y)

/-- Equivalence of names: the same members. -/
def eqv (x y : Name W) : Prop := rel o (true, x, y)

theorem rel_eq (t : Task W) :
    rel o t = body o (fun k x y => ∃ _ : TLt o (k, x, y) t, rel o (k, x, y)) t := by
  unfold rel
  exact Truth.fix_eq (TLt_wf o) t

instance (x y : Name W) : Closed (mem o x y) := Truth.fix_closed (TLt_wf o) _
instance (x y : Name W) : Closed (eqv o x y) := Truth.fix_closed (TLt_wf o) _

/-- If all tasks on names of stage below `v` are below the task `t`, then the relations restricted to the
tasks below `t` give the same satisfaction over `D v` as `mem` and `eqv`. -/
private theorem satR_guard {v : W} {t : Task W}
    (hv : ∀ x y : Name W, ∀ k, o.lt x.stage v → o.lt y.stage v → TLt o (k, x, y) t)
    (φ : Form) (env : List (Name W)) (henv : ∀ x ∈ env, o.lt x.stage v) :
    SatR (D o v) (fun x y => ∃ _ : TLt o (false, x, y) t, rel o (false, x, y))
        (fun x y => ∃ _ : TLt o (true, x, y) t, rel o (true, x, y)) φ env ↔
      SatR (D o v) (mem o) (eqv o) φ env := by
  apply SatR_congr (Q := fun x => o.lt x.stage v) (fun x h => h.2)
  · intro x y hx hy
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv x y false hx hy, h⟩⟩
  · intro x y hx hy
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv x y true hx hy, h⟩⟩
  · exact henv

/-- **Unfolding of membership.** -/
theorem mem_node {x : Name W} {v : W} {φ : Form} {ps : List (Name W)}
    (hw : WF o (node v φ ps)) :
    mem o x (node v φ ps) ↔
      J (∃ y, D o v y ∧ eqv o x y ∧ SatR (D o v) (mem o) (eqv o) φ (y :: ps)) := by
  rw [WF_node] at hw
  have hv : ∀ a b : Name W, ∀ k, o.lt a.stage v → o.lt b.stage v →
      TLt o (k, a, b) (false, x, node v φ ps) :=
    fun a b k ha hb => ret (Or.inl ⟨Or.inr ha, Or.inr hb⟩)
  unfold mem
  rw [rel_eq]
  simp only [body]
  refine J_congr ?_
  constructor
  · rintro ⟨y, hy, ⟨_, hxy⟩, hs⟩
    refine ⟨y, hy, hxy, ?_⟩
    refine (satR_guard o hv φ (y :: ps) ?_).1 hs
    intro z hz
    cases hz with
    | head => exact hy.2
    | tail _ hz => exact (hw z hz).1
  · rintro ⟨y, hy, hxy, hs⟩
    refine ⟨y, hy, ⟨ret (Or.inr ⟨rfl, rfl, Or.inl (o.le_refl _), Or.inr (o.le_of_lt hy.2)⟩), hxy⟩, ?_⟩
    refine (satR_guard o hv φ (y :: ps) ?_).2 hs
    intro z hz
    cases hz with
    | head => exact hy.2
    | tail _ hz => exact (hw z hz).1

/-- **Unfolding of equivalence.** -/
theorem eqv_node {v v' : W} {φ φ' : Form} {ps ps' : List (Name W)}
    (hw : WF o (node v φ ps)) (hw' : WF o (node v' φ' ps')) :
    eqv o (node v φ ps) (node v' φ' ps') ↔
      ((∀ c, D o v c → SatR (D o v) (mem o) (eqv o) φ (c :: ps) →
        J (∃ d, D o v' d ∧ eqv o c d ∧ SatR (D o v') (mem o) (eqv o) φ' (d :: ps'))) ∧
      (∀ d, D o v' d → SatR (D o v') (mem o) (eqv o) φ' (d :: ps') →
        J (∃ c, D o v c ∧ eqv o c d ∧ SatR (D o v) (mem o) (eqv o) φ (c :: ps)))) := by
  rw [WF_node] at hw hw'
  have hv : ∀ a b : Name W, ∀ k, o.lt a.stage v → o.lt b.stage v →
      TLt o (k, a, b) (true, node v φ ps, node v' φ' ps') :=
    fun a b k ha hb => ret (Or.inl ⟨Or.inl ha, Or.inl hb⟩)
  have hv' : ∀ a b : Name W, ∀ k, o.lt a.stage v' → o.lt b.stage v' →
      TLt o (k, a, b) (true, node v φ ps, node v' φ' ps') :=
    fun a b k ha hb => ret (Or.inl ⟨Or.inr ha, Or.inr hb⟩)
  have hcd : ∀ c d : Name W, o.lt c.stage v → o.lt d.stage v' →
      TLt o (true, c, d) (true, node v φ ps, node v' φ' ps') :=
    fun c d hc hd => ret (Or.inl ⟨Or.inl hc, Or.inr hd⟩)
  have env1 : ∀ c, D o v c → ∀ z ∈ c :: ps, o.lt z.stage v := by
    intro c hc z hz
    cases hz with
    | head => exact hc.2
    | tail _ hz => exact (hw z hz).1
  have env2 : ∀ d, D o v' d → ∀ z ∈ d :: ps', o.lt z.stage v' := by
    intro d hd z hz
    cases hz with
    | head => exact hd.2
    | tail _ hz => exact (hw' z hz).1
  unfold eqv
  rw [rel_eq]
  simp only [body]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro c hc hs
      jobtain ⟨d, hd, ⟨_, hcd'⟩, hs'⟩ := h1 c hc ((satR_guard o hv φ _ (env1 c hc)).2 hs)
      exact ret ⟨d, hd, hcd', (satR_guard o hv' φ' _ (env2 d hd)).1 hs'⟩
    · intro d hd hs
      jobtain ⟨c, hc, ⟨_, hcd'⟩, hs'⟩ := h2 d hd ((satR_guard o hv' φ' _ (env2 d hd)).2 hs)
      exact ret ⟨c, hc, hcd', (satR_guard o hv φ _ (env1 c hc)).1 hs'⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro c hc hs
      jobtain ⟨d, hd, hcd', hs'⟩ := h1 c hc ((satR_guard o hv φ _ (env1 c hc)).1 hs)
      exact ret ⟨d, hd, ⟨hcd c d hc.2 hd.2, hcd'⟩, (satR_guard o hv' φ' _ (env2 d hd)).2 hs'⟩
    · intro d hd hs
      jobtain ⟨c, hc, hcd', hs'⟩ := h2 d hd ((satR_guard o hv' φ' _ (env2 d hd)).1 hs)
      exact ret ⟨c, hc, ⟨hcd c d hc.2 hd.2, hcd'⟩, (satR_guard o hv φ _ (env1 c hc)).2 hs'⟩
/-! ## Induction over triples of stages -/

/-- `(a', b', c')` lies below `(a, b, c)`: below every common upper bound of the stages. -/
def Below (a' b' c' a b c : Name W) : Prop :=
  ∀ w, o.le a.stage w → o.le b.stage w → o.le c.stage w →
    o.lt a'.stage w ∧ o.lt b'.stage w ∧ o.lt c'.stage w

theorem le_trans' {a b c : W} (h1 : o.le a b) (h2 : o.le b c) : o.le a c := by
  jcases h1 with h1 | rfl
  · exact o.le_of_lt (o.lt_of_lt_of_le h1 h2)
  · exact h2

/-- A triple lies below another when each of its stages lies below some stage of the other. -/
theorem below_of {a' b' c' a b c : Name W}
    (ha : o.lt a'.stage a.stage ∨ o.lt a'.stage b.stage ∨ o.lt a'.stage c.stage)
    (hb : o.lt b'.stage a.stage ∨ o.lt b'.stage b.stage ∨ o.lt b'.stage c.stage)
    (hc : o.lt c'.stage a.stage ∨ o.lt c'.stage b.stage ∨ o.lt c'.stage c.stage) :
    Below o a' b' c' a b c := by
  intro w h1 h2 h3
  have f : ∀ x : W, (o.lt x a.stage ∨ o.lt x b.stage ∨ o.lt x c.stage) → o.lt x w := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact o.lt_of_lt_of_le hx h1
    · exact o.lt_of_lt_of_le hx h2
    · exact o.lt_of_lt_of_le hx h3
  exact ⟨f _ ha, f _ hb, f _ hc⟩

/-- **Induction over triples of names**, ordered by the stages. -/
theorem ind3 (P : Name W → Name W → Name W → Prop) [∀ a b c, Closed (P a b c)]
    (step : ∀ a b c, (∀ a' b' c', Below o a' b' c' a b c → P a' b' c') → P a b c) :
    ∀ a b c, P a b c := by
  have key : ∀ w : W, ∀ a b c : Name W, o.le a.stage w → o.le b.stage w → o.le c.stage w →
      P a b c := by
    intro w
    refine o.wf.induction w ?_
    · intro w ih
      intro a b c h1 h2 h3
      apply step
      intro a' b' c' hB
      obtain ⟨ha, hb, hc⟩ := hB w h1 h2 h3
      jobtain ⟨u1, hu1, ha1, hb1⟩ := o.exists_max_lt ha hb
      jobtain ⟨u, hu, h1u, hcu⟩ := o.exists_max_lt hu1 hc
      exact ih u hu a' b' c' (le_trans' o ha1 h1u) (le_trans' o hb1 h1u) hcu
  intro a b c
  jobtain ⟨u1, ha1, hb1, _⟩ := o.exists_max a.stage b.stage
  jobtain ⟨u, h1u, hcu, _⟩ := o.exists_max u1 c.stage
  exact key u a b c (le_trans' o ha1 h1u) (le_trans' o hb1 h1u) hcu

/-! ## `Name.eqv` is an equivalence -/

theorem eqv_refl : ∀ a : Name W, WF o a → eqv o a a := by
  intro a
  refine ind3 o (fun a _ _ => WF o a → eqv o a a) ?_ a a a
  intro a b c ih ha
  cases a with
  | node v φ ps =>
    rw [eqv_node o ha ha]
    have h : ∀ x, D o v x → eqv o x x := fun x hx =>
      ih x x x (below_of o (Or.inl hx.2) (Or.inl hx.2) (Or.inl hx.2)) hx.1
    exact ⟨fun x hx hs => ret ⟨x, hx, h x hx, hs⟩, fun x hx hs => ret ⟨x, hx, h x hx, hs⟩⟩

theorem eqv_symm : ∀ a b : Name W, WF o a → WF o b → eqv o a b → eqv o b a := by
  intro a b
  refine ind3 o (fun a b _ => WF o a → WF o b → eqv o a b → eqv o b a) ?_ a b a
  intro a b c ih ha hb hab
  cases a with
  | node v φ ps =>
    cases b with
    | node v' φ' ps' =>
      rw [eqv_node o ha hb] at hab
      rw [eqv_node o hb ha]
      obtain ⟨h1, h2⟩ := hab
      have s : ∀ x y, D o v x → D o v' y → eqv o x y → eqv o y x := fun x y hx hy hxy =>
        ih x y x (below_of o (Or.inl hx.2) (Or.inr (Or.inl hy.2)) (Or.inl hx.2)) hx.1 hy.1 hxy
      constructor
      · intro d hd hs
        jobtain ⟨c, hc, hcd, hs'⟩ := h2 d hd hs
        exact ret ⟨c, hc, s c d hc hd hcd, hs'⟩
      · intro c hc hs
        jobtain ⟨d, hd, hcd, hs'⟩ := h1 c hc hs
        exact ret ⟨d, hd, s c d hc hd hcd, hs'⟩

theorem eqv_trans : ∀ a b c : Name W, WF o a → WF o b → WF o c →
    eqv o a b → eqv o b c → eqv o a c := by
  intro a b c
  refine ind3 o (fun a b c => WF o a → WF o b → WF o c → eqv o a b → eqv o b c → eqv o a c)
    ?_ a b c
  intro a b c ih ha hb hc hab hbc
  cases a with
  | node v φ ps =>
    cases b with
    | node v' φ' ps' =>
      cases c with
      | node v'' φ'' ps'' =>
        rw [eqv_node o ha hb] at hab
        rw [eqv_node o hb hc] at hbc
        rw [eqv_node o ha hc]
        have t : ∀ x y z, D o v x → D o v' y → D o v'' z → eqv o x y → eqv o y z → eqv o x z :=
          fun x y z hx hy hz =>
            ih x y z (below_of o (Or.inl hx.2) (Or.inr (Or.inl hy.2)) (Or.inr (Or.inr hz.2)))
              hx.1 hy.1 hz.1
        constructor
        · intro x hx hs
          jobtain ⟨y, hy, hxy, hs1⟩ := hab.1 x hx hs
          jobtain ⟨z, hz, hyz, hs2⟩ := hbc.1 y hy hs1
          exact ret ⟨z, hz, t x y z hx hy hz hxy hyz, hs2⟩
        · intro z hz hs
          jobtain ⟨y, hy, hyz, hs1⟩ := hbc.2 z hz hs
          jobtain ⟨x, hx, hxy, hs2⟩ := hab.2 y hy hs1
          exact ret ⟨x, hx, t x y z hx hy hz hxy hyz, hs2⟩

/-- **`Name.eqv` is an equivalence relation on well-formed names.** -/
theorem eqv_equiv : Equivalence (fun a b : {n : Name W // WF o n} => eqv o a.1 b.1) :=
  ⟨fun a => eqv_refl o a.1 a.2, fun {a b} h => eqv_symm o a.1 b.1 a.2 b.2 h,
    fun {a b c} h1 h2 => eqv_trans o a.1 b.1 c.1 a.2 b.2 c.2 h1 h2⟩

/-! ## Membership respects equivalence; extensionality -/

/-- A member of a name of stage `v` has an equivalent representative of stage below `v`. -/
theorem mem_stage {x y : Name W} (hy : WF o y) (h : mem o x y) :
    J (∃ z, D o y.stage z ∧ eqv o x z) := by
  cases y with
  | node v φ ps =>
    jobtain ⟨z, hz, hxz, _⟩ := (mem_node o hy).1 h
    exact ret ⟨z, hz, hxz⟩

theorem mem_congr_left {x x' y : Name W} (hx : WF o x) (hx' : WF o x') (hy : WF o y)
    (hxx : eqv o x x') (h : mem o x y) : mem o x' y := by
  cases y with
  | node v φ ps =>
    jobtain ⟨z, hz, hxz, hs⟩ := (mem_node o hy).1 h
    exact (mem_node o hy).2
      (ret ⟨z, hz, eqv_trans o x' x z hx' hx hz.1 (eqv_symm o x x' hx hx' hxx) hxz, hs⟩)

theorem mem_congr_right {x y y' : Name W} (hx : WF o x) (hy : WF o y) (hy' : WF o y')
    (hyy : eqv o y y') (h : mem o x y) : mem o x y' := by
  cases y with
  | node v φ ps =>
    cases y' with
    | node v' φ' ps' =>
      jobtain ⟨c, hc, hxc, hs⟩ := (mem_node o hy).1 h
      jobtain ⟨d, hd, hcd, hs'⟩ := ((eqv_node o hy hy').1 hyy).1 c hc hs
      exact (mem_node o hy').2 (ret ⟨d, hd, eqv_trans o x c d hx hc.1 hd.1 hxc hcd, hs'⟩)

/-- **Extensionality of names**: equivalent names are those with the same well-formed members. -/
theorem eqv_iff_mem {a b : Name W} (ha : WF o a) (hb : WF o b) :
    eqv o a b ↔ ∀ x, WF o x → (mem o x a ↔ mem o x b) := by
  constructor
  · intro h x hx
    exact ⟨mem_congr_right o hx ha hb h, mem_congr_right o hx hb ha (eqv_symm o a b ha hb h)⟩
  · intro h
    cases a with
    | node v φ ps =>
      cases b with
      | node v' φ' ps' =>
        rw [eqv_node o ha hb]
        constructor
        · intro c hc hs
          have hm : mem o c (node v φ ps) :=
            (mem_node o ha).2 (ret ⟨c, hc, eqv_refl o c hc.1, hs⟩)
          jobtain ⟨d, hd, hcd, hs'⟩ := (mem_node o hb).1 ((h c hc.1).1 hm)
          exact ret ⟨d, hd, hcd, hs'⟩
        · intro d hd hs
          have hm : mem o d (node v' φ' ps') :=
            (mem_node o hb).2 (ret ⟨d, hd, eqv_refl o d hd.1, hs⟩)
          jobtain ⟨c, hc, hdc, hs'⟩ := (mem_node o ha).1 ((h d hd.1).2 hm)
          exact ret ⟨c, hc, eqv_symm o d c hd.1 hc.1 hdc, hs'⟩

end Name

/-! ## The constructible universe `L W` -/

variable {W : Type u} (o : WO W)

/-- Well-formed names. -/
abbrev WName : Type u := {n : Name W // Name.WF o n}

/-- Equivalence of well-formed names. -/
instance WName.setoid : Setoid (WName o) := ⟨fun a b => Name.eqv o a.1 b.1, Name.eqv_equiv o⟩

/-- **The constructible universe over the stages `W`**: well-formed names modulo `Name.eqv`.
Counterpart: Gödel's `L` (Devlin, *Constructibility*, II); Paulson's `L` in Isabelle/ZF. -/
def L : Type u := Quotient (WName.setoid o)

namespace L

/-- The set denoted by a well-formed name. -/
def mk (n : WName o) : L o := Quotient.mk _ n

/-- Membership of `L W`. -/
def mem : L o → L o → Prop :=
  Quotient.lift₂ (fun a b : WName o => Name.mem o a.1 b.1) (by
    intro a1 b1 a2 b2 ha hb
    apply propext
    constructor
    · intro h
      exact Name.mem_congr_right o a2.2 b1.2 b2.2 hb (Name.mem_congr_left o a1.2 a2.2 b1.2 ha h)
    · intro h
      exact Name.mem_congr_right o a1.2 b2.2 b1.2 (Name.eqv_symm o _ _ b1.2 b2.2 hb)
        (Name.mem_congr_left o a2.2 a1.2 b2.2 (Name.eqv_symm o _ _ a1.2 a2.2 ha) h))

theorem mem_mk (a b : WName o) : mem o (mk o a) (mk o b) ↔ Name.mem o a.1 b.1 := Iff.rfl

theorem mk_eq_mk (a b : WName o) : mk o a = mk o b ↔ Name.eqv o a.1 b.1 :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem mk_surj (x : L o) : ∃ n, mk o n = x := Quotient.exists_rep x

instance (x y : L o) : Closed (mem o x y) := by
  obtain ⟨a, rfl⟩ := mk_surj o x
  obtain ⟨b, rfl⟩ := mk_surj o y
  exact inferInstanceAs (Closed (Name.mem o a.1 b.1))

/-- **Extensionality of `L W`.** -/
theorem ext (x y : L o) (h : ∀ z, mem o z x ↔ mem o z y) : x = y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      exact (Name.eqv_iff_mem o a.2 b.2).2 fun n hn => h (mk o ⟨n, hn⟩)

/-- An element of `mk n` has a name of stage below the stage of `n`. -/
theorem mem_stage (x : L o) (n : WName o) (h : mem o x (mk o n)) :
    J (∃ m : WName o, mk o m = x ∧ o.lt m.1.stage n.1.stage) := by
  induction x using Quotient.inductionOn with
  | h a =>
    jobtain ⟨z, hz, hxz⟩ := Name.mem_stage o n.2 h
    exact ret ⟨⟨z, hz.1⟩, (Quotient.sound hxz).symm, hz.2⟩

/-- **Membership in `L W` is well founded.** -/
theorem mem_wf : Truth.WF (mem o) := by
  have key : ∀ w : W, ∀ n : WName o, n.1.stage = w → Truth.Acc (mem o) (mk o n) := by
    intro w
    refine o.wf.induction w ?_
    · intro w ih
      intro n hn
      refine Truth.Acc.intro _ ?_
      intro x hx
      jobtain ⟨m, rfl, hm⟩ := mem_stage o x n hx
      exact ih _ (hn ▸ hm) m rfl
  constructor
  intro x
  obtain ⟨n, rfl⟩ := mk_surj o x
  exact key _ n rfl

/-- `L_w`: the sets with a name of stage below `w`. -/
def stageLt (w : W) (x : L o) : Prop := J (∃ n : WName o, mk o n = x ∧ o.lt n.1.stage w)

instance (w : W) (x : L o) : Closed (stageLt o w x) := inferInstanceAs (Closed (J _))

/-- **The stages are transitive**: a member of a set in `L_w` lies in `L_w`. -/
theorem trans_stage {w : W} {x y : L o} (hy : stageLt o w y) (h : mem o x y) : stageLt o w x := by
  jobtain ⟨n, rfl, hn⟩ := hy
  jobtain ⟨m, rfl, hm⟩ := mem_stage o x n h
  exact ret ⟨m, rfl, o.trans hm hn⟩

/-- The stages are increasing. -/
theorem stageLt_mono {v w : W} (hvw : o.le v w) {x : L o} (h : stageLt o v x) : stageLt o w x := by
  jobtain ⟨n, rfl, hn⟩ := h
  exact ret ⟨n, rfl, o.lt_of_lt_of_le hn hvw⟩

end L

end Constructible.Modal
