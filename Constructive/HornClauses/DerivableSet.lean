/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.HornClauses.TreeSet

/-!
# The derivable trees of a finite list of rules are a set of `U1`

**The general lemma** (`der_set`): for a finite list `rs` of rules whose variables are bound,

  `∃ R, U1 R ∧ ∀ y, y ∈ R ↔ J (∃ t, y = cd t ∧ Der rs t)`.

It is applied once, to the program of all the tables (`Constructive.HornClauses.Program`); each table is a section of
the set (`SEC tag`: the codes of the `t` with `node tag t` derivable) or a section of a section (`SEC2`).

The proof. A set `g` of pairs (clock, code) is **consistent** (`ConsD`) if each of its members `(c, y)` is the
conclusion of a rule at values of the variables in `TREE`, with every premise `w` at a clock `c' ∈ c` in `g`.
`G` is the set of the pairs that lie in some consistent set of `U1` inside the stage `T1`; it is cut out of `U1`
by one formula (`F.ed`), it is in `U1` by `pow` for data, and it is consistent itself.

* `consD_sound`: the members of a consistent set are derivable, by induction on `∈` along the clock. The rules
  need no order of their own.
* completeness: by induction on the derivation; the clock of the conclusion is above the clocks of the
  premises (`clk_lt`), and `G` with one more member is consistent.

The formulas are made by recursion on the patterns and on the list of rules (`F.pat`, `F.prem`, `F.rule`,
`F.any`); `sat_pat`, …, `sat_any` say what they mean.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u} (M : Ground S B) (dc : Descr M)

/-! ## Lists under the modality -/

theorem J_all_list {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, J (P a)) → J (∀ a ∈ l, P a)
  | [], _ => ret fun _ h => nomatch h
  | a :: l, h => by
    jobtain h1 := h a (List.mem_cons_self ..)
    jobtain h2 := J_all_list (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ret (all_cons h1 h2)

theorem list_bound {α : Type} {Q : α → Nat → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ k, Q a k) →
    ∃ k, ∀ a ∈ l, ∃ k', k' < k ∧ Q a k'
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | a :: l, h => by
    obtain ⟨k1, h1⟩ := h a (List.mem_cons_self ..)
    obtain ⟨k2, h2⟩ := list_bound (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max (k1 + 1) k2, all_cons ⟨k1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _), h1⟩
      fun b hb => ?_⟩
    obtain ⟨k', hlt, hq⟩ := h2 b hb
    exact ⟨k', Nat.lt_of_lt_of_le hlt (Nat.le_max_right _ _), hq⟩

theorem look_app {xs v : List S} {n i : Nat} {x : S} (hl : xs.length = n) (h : v[i]? = some x) :
    (xs ++ v)[i + n]? = some x := by
  subst hl
  rw [Constructible.List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
  exact h

theorem look_front {xs v : List S} {n : Nat} (hl : xs.length = n) (j : Nat) (hj : j < n) :
    (xs ++ v)[0 + j]? = xs[j]? := by
  subst hl
  rw [Nat.zero_add, Constructible.List.getElem?_append_left hj]

theorem look_shift2 {xs v : List S} {n off : Nat} (hv : ∀ j, j < n → v[off + j]? = xs[j]?) (a b : S) :
    ∀ j, j < n → (a :: b :: v)[off + 2 + j]? = xs[j]? := fun j hj => by
  rw [Nat.add_right_comm off 2 j, Constructible.List.getElem?_cons_succ, Constructible.List.getElem?_cons_succ]
  exact hv j hj

/-! ## Truth, and finitely many quantifiers over a set -/

namespace F

def tt : Form := .neg (.and (.eq 0 0) (.neg (.eq 0 0)))

def ff : Form := .neg tt

/-- `n` existential quantifiers over the members of `v[dm]`. -/
def exD : Nat → Nat → Form → Form
  | 0, _, φ => φ
  | n + 1, dm, φ => exD n dm (.ex (.and (.mem 0 (dm + n + 1)) φ))

end F

theorem sat_tt (v : List S) : SatR (U1 M.toBase) M.mem Eq F.tt v := by
  simp only [F.tt, SatR]
  exact fun h => h.2 h.1

theorem sat_ff (v : List S) : SatR (U1 M.toBase) M.mem Eq F.ff v ↔ J False :=
  ⟨fun h => h (sat_tt M v), fun h _ => h⟩

theorem sat_exD {Dm : S} (hDm : U1 M.toBase Dm) : ∀ (n dm : Nat) (φ : Form) (v : List S), v[dm]? = some Dm →
    (SatR (U1 M.toBase) M.mem Eq (F.exD n dm φ) v ↔
      J (∃ xs : List S, xs.length = n ∧ (∀ x ∈ xs, M.mem x Dm) ∧ SatR (U1 M.toBase) M.mem Eq φ (xs ++ v)))
  | 0, dm, φ, v, _ => by
    refine ⟨fun h => ret ⟨[], rfl, all_nil, h⟩, fun h => ?_⟩
    jobtain ⟨xs, hl, _, h⟩ := h
    cases xs with
    | nil => exact h
    | cons x xs => cases hl
  | n + 1, dm, φ, v, hd => by
    refine (sat_exD hDm n dm _ v hd).trans ⟨fun h => ?_, fun h => ?_⟩
    · jobtain ⟨xs, hl, hx, h⟩ := h
      have h : J (∃ x, U1 M.toBase x ∧ (SatR (U1 M.toBase) M.mem Eq (.mem 0 (dm + n + 1)) (x :: (xs ++ v)) ∧
          SatR (U1 M.toBase) M.mem Eq φ (x :: (xs ++ v)))) := h
      jobtain ⟨x, _, hxm, h⟩ := h
      have hm : M.mem x Dm := (SatR_mem_at (look_z x _) (look_s x (look_app hl hd))).1 hxm
      exact ret ⟨x :: xs, congrArg (· + 1) hl, all_cons hm hx, h⟩
    · jobtain ⟨xs, hl, hx, h⟩ := h
      cases xs with
      | nil => cases hl
      | cons x xs =>
        have hl' : xs.length = n := Nat.succ.inj hl
        have hm : M.mem x Dm := hx x (List.mem_cons_self ..)
        refine ret ⟨xs, hl', fun y hy => hx y (List.mem_cons_of_mem _ hy), ?_⟩
        show J (∃ x, U1 M.toBase x ∧ (SatR (U1 M.toBase) M.mem Eq (.mem 0 (dm + n + 1)) (x :: (xs ++ v)) ∧
          SatR (U1 M.toBase) M.mem Eq φ (x :: (xs ++ v))))
        exact ret ⟨x, hDm.trans hm, (SatR_mem_at (look_z x _) (look_s x (look_app hl' hd))).2 hm, h⟩

/-! ## The value of a pattern -/

/-- **`x` is the value of the pattern at the values `xs` of the variables.** -/
def PV (xs : List S) : Pat → S → Prop
  | .var j, x => J (∃ y, xs[j]? = some y ∧ x = y)
  | .leaf, x => IsEmp M x
  | .node a b, x =>
    J (∃ y, U1 M.toBase y ∧ J (∃ z, U1 M.toBase z ∧ (PV xs a y ∧ (PV xs b z ∧ IsKp M x y z))))

/-- `v[i]` is the value of the pattern, with the variable `j` at `v[off + j]`. -/
def F.pat : Pat → Nat → Nat → Form
  | .var j, off, i => .eq i (off + j)
  | .leaf, _, i => F.emp i
  | .node a b, off, i =>
    .ex (.ex (.and (F.pat a (off + 2) 1) (.and (F.pat b (off + 2) 0) (F.kp (i + 2) 1 0))))

theorem sat_pat (xs : List S) (n : Nat) : ∀ (p : Pat) (v : List S) (off i : Nat) (x : S), p.Lt n →
    v[i]? = some x → (∀ j, j < n → v[off + j]? = xs[j]?) →
    (SatR (U1 M.toBase) M.mem Eq (F.pat p off i) v ↔ PV M xs p x)
  | .var j, v, off, i, x, hp, hi, hv => by
    show J (∃ x' y, v[i]? = some x' ∧ v[off + j]? = some y ∧ x' = y) ↔ J (∃ y, xs[j]? = some y ∧ x = y)
    rw [hi, hv j hp]
    exact J_congr ⟨fun ⟨x', y, e, h, h'⟩ => ⟨y, h, by cases e; exact h'⟩, fun ⟨y, h, h'⟩ => ⟨x, y, rfl, h, h'⟩⟩
  | .leaf, v, off, i, x, _, hi, _ => sat_emp M hi
  | .node a b, v, off, i, x, hp, hi, hv =>
    jex_congr fun y _ => jex_congr fun z _ =>
      and_congr (sat_pat xs n a (z :: y :: v) (off + 2) 1 y hp.1 (look_s z (look_z y v)) (look_shift2 hv z y))
        (and_congr (sat_pat xs n b (z :: y :: v) (off + 2) 0 z hp.2 (look_z z _) (look_shift2 hv z y))
          (sat_kp M (look_s z (look_s y hi)) (look_s z (look_z y v)) (look_z z _)))

/-- The values of the variables: the codes of the trees `ts`. -/
def cds (ts : List T) : List S := ts.map fun t => (cd M dc t).1

theorem pv_sound (ts : List T) : ∀ (p : Pat) (x : S), U1 M.toBase x → PV M (cds M dc ts) p x →
    x = (cd M dc (p.inst ts)).1
  | .var j, x, _, h => by
    have : ∀ x y : S, Closed (x = y) := M.eqCl
    jobtain ⟨y, hy, e⟩ := h
    rw [cds, Constructible.List.getElem?_map] at hy
    rw [e]
    show y = (cd M dc (ts[j]?.getD .leaf)).1
    cases ht : ts[j]? with
    | none => rw [ht] at hy; cases hy
    | some t => rw [ht] at hy; cases hy; rfl
  | .leaf, x, hx, h => IsEmp.eq M dc h hx
  | .node a b, x, hx, h => by
    have : ∀ x y : S, Closed (x = y) := M.eqCl
    jobtain ⟨y, hy, h⟩ := h
    jobtain ⟨z, hz, ha, hb, hk⟩ := h
    have e1 := pv_sound ts a y hy ha
    have e2 := pv_sound ts b z hz hb
    subst e1
    subst e2
    exact eq_kpU M dc hx (cd M dc (a.inst ts)) (cd M dc (b.inst ts)) hk

theorem pv_complete (ts : List T) : ∀ p : Pat, p.Lt ts.length → PV M (cds M dc ts) p (cd M dc (p.inst ts)).1
  | .var j, h => by
    refine ret ⟨_, ?_, rfl⟩
    show (cds M dc ts)[j]? = some (cd M dc (ts[j]?.getD .leaf)).1
    rw [cds, Constructible.List.getElem?_map, Constructible.List.getElem?_eq_getElem h]
    rfl
  | .leaf, _ => isEmp_emU M dc
  | .node a b, h => ret ⟨_, (cd M dc (a.inst ts)).2, ret ⟨_, (cd M dc (b.inst ts)).2, pv_complete ts a h.1,
      pv_complete ts b h.2, isKp_kpU M dc _ _⟩⟩

/-! ## Premises, rules, consistent sets -/

/-- The premise `p` holds at a clock below `c`, in `g`. -/
def PremC (xs : List S) (g c : S) (p : Pat) : Prop :=
  J (∃ c', U1 M.toBase c' ∧ (M.mem c' c ∧ J (∃ w, U1 M.toBase w ∧ (PV M xs p w ∧ InR M g c' w))))

def PremsC (xs : List S) (g c : S) : List Pat → Prop
  | [] => True
  | p :: ps => PremC M xs g c p ∧ PremsC xs g c ps

/-- `y` is the conclusion of the rule `r` at values in `Dm`, with the premises in `g` below the clock `c`. -/
def RuleC (Dm g c y : S) (r : Rule) : Prop :=
  J (∃ xs : List S, xs.length = r.nv ∧ (∀ x ∈ xs, M.mem x Dm) ∧ (PV M xs r.concl y ∧ PremsC M xs g c r.prem))

def AnyC (Dm g c y : S) : List Rule → Prop
  | [] => J False
  | r :: rs => J (RuleC M Dm g c y r ∨ AnyC Dm g c y rs)

/-- **The set `g` of pairs (clock, code) is consistent.** -/
def ConsD (rs : List Rule) (Dm g : S) : Prop :=
  ∀ p, U1 M.toBase p → (M.mem p g →
    J (∃ c, U1 M.toBase c ∧ J (∃ y, U1 M.toBase y ∧ (IsKp M p c y ∧ AnyC M Dm g c y rs))))

/-- `p` is a member of a consistent set of `U1` inside `T1`. -/
def ED (rs : List Rule) (Dm T1 p : S) : Prop :=
  J (∃ g, U1 M.toBase g ∧ ((∀ z, U1 M.toBase z → (M.mem z g → M.mem z T1)) ∧ (ConsD M rs Dm g ∧ M.mem p g)))

instance (xs : List S) (g c : S) (p : Pat) : Closed (PremC M xs g c p) := inferInstanceAs (Closed (J _))
instance (Dm g c y : S) (r : Rule) : Closed (RuleC M Dm g c y r) := inferInstanceAs (Closed (J _))
instance (rs : List Rule) (Dm T1 p : S) : Closed (ED M rs Dm T1 p) := inferInstanceAs (Closed (J _))

instance (Dm g c y : S) : ∀ rs : List Rule, Closed (AnyC M Dm g c y rs)
  | [] => inferInstanceAs (Closed (J _))
  | _ :: _ => inferInstanceAs (Closed (J _))

namespace F

def prem (p : Pat) (off g c : Nat) : Form :=
  .ex (.and (.mem 0 (c + 1)) (.ex (.and (pat p (off + 2) 0) (inR (g + 2) 1 0))))

def prems : List Pat → Nat → Nat → Nat → Form
  | [], _, _, _ => tt
  | p :: ps, off, g, c => .and (prem p off g c) (prems ps off g c)

def rule (r : Rule) (dm g c y : Nat) : Form :=
  exD r.nv dm (.and (pat r.concl 0 (y + r.nv)) (prems r.prem 0 (g + r.nv) (c + r.nv)))

def any : List Rule → Nat → Nat → Nat → Nat → Form
  | [], _, _, _, _ => ff
  | r :: rs, dm, g, c, y => .or (rule r dm g c y) (any rs dm g c y)

def consD (rs : List Rule) (dm g : Nat) : Form :=
  .all (.imp (.mem 0 (g + 1)) (.ex (.ex (.and (kp 2 1 0) (any rs (dm + 3) (g + 3) 1 0)))))

def ed (rs : List Rule) (dm t1 p : Nat) : Form :=
  .ex (.and (.all (.imp (.mem 0 1) (.mem 0 (t1 + 2)))) (.and (consD rs (dm + 1) 0) (.mem (p + 1) 0)))

end F

section Sat

variable {v : List S}

theorem sat_prem (xs : List S) (n : Nat) (p : Pat) {off g c : Nat} {xg xc : S} (hp : p.Lt n)
    (hg : v[g]? = some xg) (hc : v[c]? = some xc) (hv : ∀ j, j < n → v[off + j]? = xs[j]?) :
    SatR (U1 M.toBase) M.mem Eq (F.prem p off g c) v ↔ PremC M xs xg xc p :=
  jex_congr fun c' _ => and_congr (SatR_mem_at (look_z c' v) (look_s c' hc))
    (jex_congr fun w _ => and_congr
      (sat_pat M xs n p (w :: c' :: v) (off + 2) 0 w hp (look_z w _) (look_shift2 hv w c'))
      (sat_inR M (look_s w (look_s c' hg)) (look_s w (look_z c' v)) (look_z w _)))

theorem sat_prems (xs : List S) (n : Nat) {off g c : Nat} {xg xc : S} (hg : v[g]? = some xg)
    (hc : v[c]? = some xc) (hv : ∀ j, j < n → v[off + j]? = xs[j]?) : ∀ ps : List Pat, (∀ p ∈ ps, p.Lt n) →
    (SatR (U1 M.toBase) M.mem Eq (F.prems ps off g c) v ↔ PremsC M xs xg xc ps)
  | [], _ => ⟨fun _ => trivial, fun _ => sat_tt M v⟩
  | p :: ps, h => and_congr (sat_prem M xs n p (h p (List.mem_cons_self ..)) hg hc hv)
      (sat_prems xs n hg hc hv ps fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem sat_rule (r : Rule) (hr : r.Ok) {dm g c y : Nat} {Dm xg xc xy : S} (hDm : U1 M.toBase Dm)
    (hd : v[dm]? = some Dm) (hg : v[g]? = some xg) (hc : v[c]? = some xc) (hy : v[y]? = some xy) :
    SatR (U1 M.toBase) M.mem Eq (F.rule r dm g c y) v ↔ RuleC M Dm xg xc xy r :=
  (sat_exD M hDm r.nv dm _ v hd).trans (J_congr (exists_congr fun xs =>
    ⟨fun ⟨hl, hx, h1, h2⟩ => ⟨hl, hx,
        (sat_pat M xs r.nv r.concl _ 0 _ xy hr.1 (look_app hl hy) (look_front hl)).1 h1,
        (sat_prems M xs r.nv (look_app hl hg) (look_app hl hc) (look_front hl) r.prem hr.2).1 h2⟩,
      fun ⟨hl, hx, h1, h2⟩ => ⟨hl, hx,
        (sat_pat M xs r.nv r.concl _ 0 _ xy hr.1 (look_app hl hy) (look_front hl)).2 h1,
        (sat_prems M xs r.nv (look_app hl hg) (look_app hl hc) (look_front hl) r.prem hr.2).2 h2⟩⟩))

theorem sat_any {dm g c y : Nat} {Dm xg xc xy : S} (hDm : U1 M.toBase Dm)
    (hd : v[dm]? = some Dm) (hg : v[g]? = some xg) (hc : v[c]? = some xc) (hy : v[y]? = some xy) :
    ∀ rs : List Rule, (∀ r ∈ rs, r.Ok) →
      (SatR (U1 M.toBase) M.mem Eq (F.any rs dm g c y) v ↔ AnyC M Dm xg xc xy rs)
  | [], _ => sat_ff M v
  | r :: rs, h => (SatR_or _ _ _).trans (J_congr (or_congr
      (sat_rule M r (h r (List.mem_cons_self ..)) hDm hd hg hc hy)
      (sat_any hDm hd hg hc hy rs fun q hq => h q (List.mem_cons_of_mem _ hq))))

theorem sat_consD (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) {dm g : Nat} {Dm xg : S} (hDm : U1 M.toBase Dm)
    (hd : v[dm]? = some Dm) (hg : v[g]? = some xg) :
    SatR (U1 M.toBase) M.mem Eq (F.consD rs dm g) v ↔ ConsD M rs Dm xg :=
  (SatR_all _ _).trans (forall_congr' fun p => imp_congr Iff.rfl
    ((SatR_imp _ _ _).trans (imp_congr (SatR_mem_at (look_z p v) (look_s p hg))
      (jex_congr fun c _ => jex_congr fun y _ =>
        and_congr (sat_kp M (look_s y (look_s c (look_z p v))) (look_s y (look_z c _)) (look_z y _))
          (sat_any M hDm (look_s y (look_s c (look_s p hd))) (look_s y (look_s c (look_s p hg)))
            (look_s y (look_z c _)) (look_z y _) rs hok)))))

theorem sat_ed (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) {dm t1 p : Nat} {Dm T1 xp : S} (hDm : U1 M.toBase Dm)
    (hd : v[dm]? = some Dm) (ht : v[t1]? = some T1) (hp : v[p]? = some xp) :
    SatR (U1 M.toBase) M.mem Eq (F.ed rs dm t1 p) v ↔ ED M rs Dm T1 xp :=
  jex_congr fun g _ => and_congr
    ((SatR_all _ _).trans (forall_congr' fun z => imp_congr Iff.rfl
      ((SatR_imp _ _ _).trans (imp_congr (SatR_mem_at (look_z z _) (look_s z (look_z g v)))
        (SatR_mem_at (look_z z _) (look_s z (look_s g ht)))))))
    (and_congr (sat_consD M rs hok hDm (look_s g hd) (look_z g v)) (SatR_mem_at (look_s g hp) (look_z g v)))

end Sat

/-! ## Monotonicity -/

theorem InR.mono {g g' a b : S} (h : InR M g a b) (hm : ∀ p, U1 M.toBase p → M.mem p g → M.mem p g') :
    InR M g' a b := by
  jobtain ⟨p, hp, hk, hpg⟩ := h
  exact ret ⟨p, hp, hk, hm p hp hpg⟩

theorem PremsC.mono {xs : List S} {g g' c : S} (hm : ∀ p, U1 M.toBase p → M.mem p g → M.mem p g') :
    ∀ {ps : List Pat}, PremsC M xs g c ps → PremsC M xs g' c ps
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨by
      jobtain ⟨c', hc', hcc, h⟩ := h1
      jobtain ⟨w, hw, hpv, hin⟩ := h
      exact ret ⟨c', hc', hcc, ret ⟨w, hw, hpv, hin.mono M hm⟩⟩, PremsC.mono hm h2⟩

theorem AnyC.mono {Dm g g' c y : S} (hm : ∀ p, U1 M.toBase p → M.mem p g → M.mem p g') :
    ∀ {rs : List Rule}, AnyC M Dm g c y rs → AnyC M Dm g' c y rs
  | [], h => h
  | r :: rs, h => by
    have h : J (RuleC M Dm g c y r ∨ AnyC M Dm g c y rs) := h
    show J (RuleC M Dm g' c y r ∨ AnyC M Dm g' c y rs)
    jcases h with h | h
    · jobtain ⟨xs, hl, hx, h1, h2⟩ := h
      exact ret (Or.inl (ret ⟨xs, hl, hx, h1, PremsC.mono M hm h2⟩))
    · exact ret (Or.inr (AnyC.mono hm h))

theorem premsC_mem {xs : List S} {g c : S} : ∀ {ps : List Pat}, PremsC M xs g c ps → ∀ p ∈ ps, PremC M xs g c p
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h1, h2⟩, q, hq => by
    cases hq with
    | head => exact h1
    | tail _ hq => exact premsC_mem h2 q hq

theorem premsC_of {xs : List S} {g c : S} : ∀ {ps : List Pat}, (∀ p ∈ ps, PremC M xs g c p) → PremsC M xs g c ps
  | [], _ => trivial
  | p :: _, h => ⟨h p (List.mem_cons_self ..), premsC_of fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem anyC_dec {Dm g c y : S} : ∀ {rs : List Rule}, AnyC M Dm g c y rs → J (∃ r, r ∈ rs ∧ RuleC M Dm g c y r)
  | [], h => absurd' h
  | r :: rs, h => by
    have h : J (RuleC M Dm g c y r ∨ AnyC M Dm g c y rs) := h
    jcases h with h | h
    · exact ret ⟨r, List.mem_cons_self .., h⟩
    · jobtain ⟨r', hr', h⟩ := anyC_dec h
      exact ret ⟨r', List.mem_cons_of_mem _ hr', h⟩

theorem anyC_of {Dm g c y : S} {r : Rule} (h : RuleC M Dm g c y r) : ∀ {rs : List Rule}, r ∈ rs → AnyC M Dm g c y rs
  | [], hr => nomatch hr
  | r' :: rs, hr => by
    show J (RuleC M Dm g c y r' ∨ AnyC M Dm g c y rs)
    cases hr with
    | head => exact ret (Or.inl h)
    | tail _ hr => exact ret (Or.inr (anyC_of h hr))

/-! ## The members of a consistent set are derivable -/

theorem list_dec {Dm : S} (hDm : ∀ x, M.mem x Dm → J (∃ t, x = (cd M dc t).1)) :
    ∀ xs : List S, (∀ x ∈ xs, M.mem x Dm) → J (∃ ts : List T, xs = cds M dc ts)
  | [], _ => ret ⟨[], rfl⟩
  | x :: xs, h => by
    jobtain ⟨t, e⟩ := hDm x (h x (List.mem_cons_self ..))
    jobtain ⟨ts, e'⟩ := list_dec hDm xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ret ⟨t :: ts, by rw [e, e']; rfl⟩

theorem consD_sound (rs : List Rule) {Dm : S} (hDm : ∀ x, M.mem x Dm → J (∃ t, x = (cd M dc t).1)) {g : S}
    (hg : ConsD M rs Dm g) (c : S) : ∀ p y, U1 M.toBase p → U1 M.toBase c → U1 M.toBase y → IsKp M p c y →
    M.mem p g → J (∃ t, y = (cd M dc t).1 ∧ Der rs t) := by
  refine M.wf.induction (C := fun c => ∀ p y, U1 M.toBase p → U1 M.toBase c → U1 M.toBase y → IsKp M p c y →
    M.mem p g → J (∃ t, y = (cd M dc t).1 ∧ Der rs t)) c ?_
  intro c ih p y hp hc hy hk hpg
  jobtain ⟨c1, hc1, h⟩ := hg p hp hpg
  jobtain ⟨y1, hy1, hk1, hany⟩ := h
  obtain ⟨e1, e2⟩ := kp_inj M hc1 hy1 hc hy hk1 hk
  subst e1
  subst e2
  jobtain ⟨r, hr, hrule⟩ := anyC_dec M hany
  jobtain ⟨xs, hl, hx, hcon, hprems⟩ := hrule
  jobtain ⟨ts, e⟩ := list_dec M dc hDm xs hx
  subst e
  have hy' : y1 = (cd M dc (r.concl.inst ts)).1 := pv_sound M dc ts r.concl y1 hy hcon
  have hpr : ∀ q ∈ r.prem, J (Der rs (q.inst ts)) := fun q hq => by
    jobtain ⟨c', hc', hc'c, h⟩ := premsC_mem M hprems q hq
    jobtain ⟨w, hw, hpv, hin⟩ := h
    jobtain ⟨pp, hpp, hkpp, hppg⟩ := hin
    jobtain ⟨t', e, d⟩ := ih c' hc'c pp w hpp hc' hw hkpp hppg
    have e' := pv_sound M dc ts q w hw hpv
    jobtain e'' := cd_inj M dc _ _ (e.symm.trans e')
    subst e''
    exact ret d
  jobtain hall := J_all_list hpr
  rw [cds, List.length_map] at hl
  exact ret ⟨_, hy', Der.mk r ts hr hl hall⟩

/-! ## The general lemma -/

/-- **The derivable trees of a finite list of rules are a set of `U1`.** -/
theorem der_set (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) :
    ∃ R, U1 M.toBase R ∧ ∀ y, M.mem y R ↔ J (∃ t, y = (cd M dc t).1 ∧ Der rs t) := by
  have hDm : ∀ x, M.mem x (TREE M dc) → J (∃ t, x = (cd M dc t).1) := fun x => (mem_TREE M dc x).1
  have hDU := TREE_U1 M dc
  have hT1 : U1 M.toBase (M.stS (M.nxt (M.nxt (bw M)))) := M.stS_U1 _
  obtain ⟨G, hG0⟩ := M.sep' (F.ed rs 1 2 0) [TREE M dc, M.stS (M.nxt (M.nxt (bw M)))]
    (all_cons hDU (all_cons hT1 all_nil))
  have hG : ∀ p, M.mem p G ↔ U1 M.toBase p ∧ ED M rs (TREE M dc) (M.stS (M.nxt (M.nxt (bw M)))) p := fun p =>
    (hG0 p).trans (and_congr Iff.rfl (sat_ed M rs hok hDU rfl rfl rfl))
  have hGT : ∀ z, M.mem z G → M.mem z (M.stS (M.nxt (M.nxt (bw M)))) := fun z hz => by
    obtain ⟨hzU, h⟩ := (hG z).1 hz
    jobtain ⟨g, _, hsub, _, hzg⟩ := h
    exact hsub z hzU hzg
  have hGU : U1 M.toBase G := U1.of_sub fun z hz => (M.stS_iff _ _).1 (hGT z hz)
  have hGc : ConsD M rs (TREE M dc) G := by
    intro p hp hpG
    jobtain ⟨g, hg, hsub, hc, hpg⟩ := ((hG p).1 hpG).2
    jobtain ⟨c, hcU, h⟩ := hc p hp hpg
    jobtain ⟨y, hy, hk, hany⟩ := h
    exact ret ⟨c, hcU, ret ⟨y, hy, hk, AnyC.mono M (fun q hq hqg => (hG q).2 ⟨hq, ret ⟨g, hg, hsub, hc, hqg⟩⟩)
      hany⟩⟩
  -- a pair that is justified by `G` is in `G`
  have hcl : ∀ (c y p : S), U1 M.toBase c → U1 M.toBase y → U1 M.toBase p → IsKp M p c y →
      M.mem p (M.stS (M.nxt (M.nxt (bw M)))) → AnyC M (TREE M dc) G c y rs → M.mem p G := by
    intro c y p hc hy hp hk hpT hany
    obtain ⟨g', hg', hm⟩ := exists_adj M hGU hp
    have hsub : ∀ q, U1 M.toBase q → M.mem q G → M.mem q g' := fun q _ hq => (hm q).2 (ret (Or.inl hq))
    refine (hG p).2 ⟨hp, ret ⟨g', hg', fun z _ hz => ?_, fun q hq hqg' => ?_, (hm p).2 (ret (Or.inr rfl))⟩⟩
    · jcases (hm z).1 hz with h | e
      · exact hGT z h
      · rw [e]; exact hpT
    · jcases (hm q).1 hqg' with h | e
      · jobtain ⟨c1, hc1, h⟩ := hGc q hq h
        jobtain ⟨y1, hy1, hk1, hany1⟩ := h
        exact ret ⟨c1, hc1, ret ⟨y1, hy1, hk1, AnyC.mono M hsub hany1⟩⟩
      · rw [e]
        exact ret ⟨c, hc, ret ⟨y, hy, hk, AnyC.mono M hsub hany⟩⟩
  -- every derivable tree is in `G` at some clock
  have hcomp : ∀ t, Der rs t → ∃ k, M.mem (kpU M dc (clk M dc k) (cd M dc t)).1 G := by
    intro t d
    induction d with
    | mk r ts hr hl _ ih =>
      obtain ⟨k, hk⟩ := list_bound ih
      refine ⟨k, hcl _ _ _ (clk M dc k).2 (cd M dc _).2 (kpU M dc _ _).2 (isKp_kpU M dc _ _)
        ((M.stS_iff _ _).2 (kp_inSt M (kpU M dc _ _).2 (isKp_kpU M dc _ _) (clk_w M dc k) (cd_w M dc _)))
        (anyC_of M (ret ⟨cds M dc ts, ?_, ?_, ?_, ?_⟩) hr)⟩
      · rw [cds, List.length_map]; exact hl
      · intro x hx
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
        exact cd_TREE M dc t
      · exact pv_complete M dc ts r.concl (hl ▸ (hok r hr).1)
      · refine premsC_of M fun p hp => ?_
        obtain ⟨k', hlt, hm⟩ := hk p hp
        exact ret ⟨_, (clk M dc k').2, clk_lt M dc hlt, ret ⟨_, (cd M dc (p.inst ts)).2,
          pv_complete M dc ts p (hl ▸ (hok r hr).2 p hp), ret ⟨_, (kpU M dc _ _).2, isKp_kpU M dc _ _, hm⟩⟩⟩
  -- the set of the second components
  obtain ⟨R, hR0⟩ := M.sep' (.ex (F.inR 2 0 1)) [G] (all_cons hGU all_nil)
  have hR : ∀ y, M.mem y R ↔ U1 M.toBase y ∧ J (∃ c, U1 M.toBase c ∧ InR M G c y) := fun y =>
    (hR0 y).trans (and_congr Iff.rfl (jex_congr fun c _ => sat_inR M rfl rfl rfl))
  have hR2 : ∀ y, M.mem y R ↔ J (∃ t, y = (cd M dc t).1 ∧ Der rs t) := by
    intro y
    constructor
    · intro h
      obtain ⟨hy, h⟩ := (hR y).1 h
      jobtain ⟨c, hc, hin⟩ := h
      jobtain ⟨p, hp, hk, hpG⟩ := hin
      exact consD_sound M dc rs hDm hGc c p y hp hc hy hk hpG
    · intro h
      have hy : U1 M.toBase y := by
        jobtain ⟨t, e, _⟩ := h
        rw [e]
        exact (cd M dc t).2
      refine (hR y).2 ⟨hy, ?_⟩
      jobtain ⟨t, e, d⟩ := h
      obtain ⟨k, hk⟩ := hcomp t d
      rw [e]
      exact ret ⟨_, (clk M dc k).2, ret ⟨_, (kpU M dc _ _).2, isKp_kpU M dc _ _, hk⟩⟩
  refine ⟨R, U1.of_sub (b := bw M) fun y hy => ?_, hR2⟩
  jobtain ⟨t, e, _⟩ := (hR2 y).1 hy
  rw [e]
  exact cd_w M dc t

/-- **The set of the codes of the derivable trees.** -/
def DER (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) : S :=
  pick M dc (fun y => J (∃ t, y = (cd M dc t).1 ∧ Der rs t)) (der_set M dc rs hok)

theorem mem_DER (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (y : S) :
    M.mem y (DER M dc rs hok) ↔ J (∃ t, y = (cd M dc t).1 ∧ Der rs t) :=
  pick_iff M dc _ (der_set M dc rs hok) y

theorem DER_U1 (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) : U1 M.toBase (DER M dc rs hok) :=
  pick_U1 M dc _ (der_set M dc rs hok)

/-! ## Sections -/

/-- **The section of a set of codes at a tree**: the codes of the trees `t` with `node tag t` in the set. -/
theorem sec_gen (P : T → Prop) (R : S) (hRU : U1 M.toBase R)
    (hR : ∀ y, M.mem y R ↔ J (∃ t, y = (cd M dc t).1 ∧ P t)) (tag : T) :
    ∃ X, U1 M.toBase X ∧ ∀ p, M.mem p X ↔ J (∃ t, p = (cd M dc t).1 ∧ P (.node tag t)) := by
  obtain ⟨X, hX0⟩ := M.sep' (F.inR 1 2 0) [R, (cd M dc tag).1]
    (all_cons hRU (all_cons (cd M dc tag).2 all_nil))
  have hX : ∀ p, M.mem p X ↔ U1 M.toBase p ∧ InR M R (cd M dc tag).1 p := fun p =>
    (hX0 p).trans (and_congr Iff.rfl (sat_inR M rfl rfl rfl))
  have hX2 : ∀ p, M.mem p X ↔ J (∃ t, p = (cd M dc t).1 ∧ P (.node tag t)) := by
    intro p
    constructor
    · intro h
      obtain ⟨hp, h⟩ := (hX p).1 h
      jobtain ⟨q, hq, hk, hqR⟩ := h
      jobtain ⟨t, e, d⟩ := (hR q).1 hqR
      have e2 : q = (kpU M dc (cd M dc tag) ⟨p, hp⟩).1 := eq_kpU M dc hq (cd M dc tag) ⟨p, hp⟩ hk
      jobtain ⟨t1, t2, e3, e4, e5⟩ := cd_node_inv M dc t _ _ (e.symm.trans e2)
      jobtain e6 := cd_inj M dc _ _ e4
      subst e3
      subst e6
      exact ret ⟨t2, e5.symm, d⟩
    · intro h
      have hp : U1 M.toBase p := by
        jobtain ⟨t, e, _⟩ := h
        rw [e]
        exact (cd M dc t).2
      refine (hX p).2 ⟨hp, ?_⟩
      jobtain ⟨t, e, d⟩ := h
      rw [e]
      exact ret ⟨_, (cd M dc (.node tag t)).2, isKp_kpU M dc _ _, (hR _).2 (ret ⟨_, rfl, d⟩)⟩
  refine ⟨X, U1.of_sub (b := bw M) fun p hp => ?_, hX2⟩
  jobtain ⟨t, e, _⟩ := (hX2 p).1 hp
  rw [e]
  exact cd_w M dc t

/-- **The section at a tag**: the codes of the trees `t` with `node tag t` derivable. -/
theorem sec_set (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag : T) :
    ∃ X, U1 M.toBase X ∧ ∀ p, M.mem p X ↔ J (∃ t, p = (cd M dc t).1 ∧ Der rs (.node tag t)) :=
  sec_gen M dc (Der rs) (DER M dc rs hok) (DER_U1 M dc rs hok) (mem_DER M dc rs hok) tag

def SEC (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag : T) : S :=
  pick M dc (fun p => J (∃ t, p = (cd M dc t).1 ∧ Der rs (.node tag t))) (sec_set M dc rs hok tag)

theorem mem_SEC (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag : T) (p : S) :
    M.mem p (SEC M dc rs hok tag) ↔ J (∃ t, p = (cd M dc t).1 ∧ Der rs (.node tag t)) :=
  pick_iff M dc _ (sec_set M dc rs hok tag) p

theorem SEC_U1 (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag : T) : U1 M.toBase (SEC M dc rs hok tag) :=
  pick_U1 M dc _ (sec_set M dc rs hok tag)

/-- The section of a section. -/
theorem sec2_set (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag a : T) :
    ∃ X, U1 M.toBase X ∧ ∀ p, M.mem p X ↔ J (∃ t, p = (cd M dc t).1 ∧ Der rs (.node tag (.node a t))) :=
  sec_gen M dc (fun t => Der rs (.node tag t)) (SEC M dc rs hok tag) (SEC_U1 M dc rs hok tag)
    (mem_SEC M dc rs hok tag) a

def SEC2 (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag a : T) : S :=
  pick M dc (fun p => J (∃ t, p = (cd M dc t).1 ∧ Der rs (.node tag (.node a t)))) (sec2_set M dc rs hok tag a)

theorem mem_SEC2 (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag a : T) (p : S) :
    M.mem p (SEC2 M dc rs hok tag a) ↔ J (∃ t, p = (cd M dc t).1 ∧ Der rs (.node tag (.node a t))) :=
  pick_iff M dc _ (sec2_set M dc rs hok tag a) p

theorem SEC2_U1 (rs : List Rule) (hok : ∀ r ∈ rs, r.Ok) (tag a : T) : U1 M.toBase (SEC2 M dc rs hok tag a) :=
  pick_U1 M dc _ (sec2_set M dc rs hok tag a)

/-- The pair of two codes is the code of the node. -/
theorem kp_cd {p : S} (hp : U1 M.toBase p) (a b : T) :
    IsKp M p (cd M dc a).1 (cd M dc b).1 ↔ p = (cd M dc (.node a b)).1 :=
  ⟨fun h => eq_kpU M dc hp _ _ h, fun e => e ▸ isKp_kpU M dc _ _⟩

end Constructive
