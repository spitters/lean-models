/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.UniverseSeparation
import Constructive.Interpretation.Interface
import Constructible.Modal.Order

/-!
# The fields of `GFrame` over `U o` that need no rule of definability

Over `U o` with `c : TowerCore o B`. Everything here is from `TowerCore`, unique choice (`U.the`) and the
operations of `Constructive.Majorant.OperationSets`.

* `sel Q d`: **definition by unique choice with a default**: the only element of `Q` if there is exactly one,
  and `d` otherwise. It takes the place of definition by cases.
  `setOr P e`: the set of the `z` with `P z` if there is one, and `e` otherwise.
* truth values: `two`, `tv`, with `mem_tv`, `tv_mem`, `mem_of_two`, `two_pos`;
* `Type`: `u1`, with `st_u1`, `u1_st` (the bounds are those of `leafGroundOf`);
* numbers: `suc x := pr emp x`, the numerals are the codes of the trees `T.num k` (`cd_num`), `om` is the set
  of the codes of the trees derivable by two rules (`der_set`); `nu_mem`, `mem_om`, `nu_inj`, `om_pos`;
* `recV`, `recV_nu`; `caseV` with its three laws; `least`, `least_mem` (the order of least names);
* `mem_mem_pr`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} (o : WO W)

attribute [local instance] uEqCl

/-! ## Definition by unique choice with a default -/

section Sel

variable (Q : U o → Prop) (d : U o)

/-- The predicate of `sel`. -/
def SelP (y : U o) : Prop :=
  (∀ x, Q x → (∀ x', Q x' → x' = x) → y = x) ∧ ((∀ x, Q x → (∀ x', Q x' → x' = x) → J False) → y = d)

instance (y : U o) : Closed (SelP o Q d y) :=
  inferInstanceAs (Closed ((∀ x, Q x → (∀ x', Q x' → x' = x) → y = x) ∧
    ((∀ x, Q x → (∀ x', Q x' → x' = x) → J False) → y = d)))

theorem sel_ex : J (∃ y, SelP o Q d y) := by
  jcases Truth.em (∃ x, Q x ∧ ∀ x', Q x' → x' = x) with h | hn
  · obtain ⟨x, hx, hu⟩ := h
    exact ret ⟨x, fun x1 h1 _ => (hu x1 h1).symm, fun hno => absurd' (hno x hx hu)⟩
  · exact ret ⟨d, fun x hx hu => absurd' (hn ⟨x, hx, hu⟩), fun _ => rfl⟩

theorem sel_un (y y' : U o) (hy : SelP o Q d y) (hy' : SelP o Q d y') : y = y' := by
  jcases Truth.em (∃ x, Q x ∧ ∀ x', Q x' → x' = x) with h | hn
  · obtain ⟨x, hx, hu⟩ := h
    exact (hy.1 x hx hu).trans (hy'.1 x hx hu).symm
  · exact (hy.2 fun x hx hu => hn ⟨x, hx, hu⟩).trans (hy'.2 fun x hx hu => hn ⟨x, hx, hu⟩).symm

/-- **The only element of `Q`, or `d`.** -/
def sel : U o := U.the o (SelP o Q d) (sel_ex o Q d) (sel_un o Q d)

variable {Q d}

theorem sel_eq {x : U o} (hx : Q x) (hu : ∀ x', Q x' → x' = x) : sel o Q d = x :=
  (U.the_spec o (SelP o Q d) (sel_ex o Q d) (sel_un o Q d)).1 x hx hu

theorem sel_none (h : ∀ x, Q x → J False) : sel o Q d = d :=
  (U.the_spec o (SelP o Q d) (sel_ex o Q d) (sel_un o Q d)).2 fun x hx _ => h x hx

end Sel

/-- **The set of the `z` with `P z`, or `e`.** -/
def setOr (P : U o → Prop) (e : U o) : U o := sel o (fun s => ∀ z, U.mem o z s ↔ P z) e

theorem mem_setOr {P : U o → Prop} [∀ z, Closed (P z)] {e : U o} (h : J (∃ s, ∀ z, U.mem o z s ↔ P z)) (z : U o) :
    U.mem o z (setOr o P e) ↔ P z := by
  jobtain ⟨s, hs⟩ := h
  have e1 : setOr o P e = s :=
    sel_eq o (Q := fun s => ∀ z, U.mem o z s ↔ P z) hs fun s' hs' =>
      U.ext o _ _ fun z => (hs' z).trans (hs z).symm
  rw [e1]
  exact hs z

theorem setOr_sub {P : U o → Prop} [∀ z, Closed (P z)] {e : U o} (he : ∀ z, U.mem o z e → J False) (z : U o)
    (hz : U.mem o z (setOr o P e)) : P z := by
  jcases Truth.em (∃ s, ∀ z, U.mem o z s ↔ P z) with h | hn
  · exact (mem_setOr o (ret h) z).1 hz
  · have e1 : setOr o P e = e := sel_none o (Q := fun s => ∀ z, U.mem o z s ↔ P z) fun x hx => hn ⟨x, hx⟩
    rw [e1] at hz
    exact absurd' (he z hz)

theorem setOr_congr {P P' : U o → Prop} (e : U o) (h : ∀ z, P z ↔ P' z) : setOr o P e = setOr o P' e := by
  have : P = P' := funext fun z => propext (h z)
  rw [this]

variable {o} {B : Type w} (c : TowerCore o B)

/-! ## Abbreviations -/

/-- The ground structure with the data as bounds. -/
abbrev TowerCore.gr : Ground (U o) B := groundOf c.data

/-- **The base of the instance**: the bounds are the transitive sets inside the stages of the data. -/
abbrev TowerCore.base : Base (U o) (LB (groundOf c.data)) := (leafGroundOf c.data).toBase

abbrev TowerCore.emp : U o := empU o c.top

abbrev TowerCore.one : U o := oneU o c.top c.unb

abbrev TowerCore.pr (a b : U o) : U o := prU o c.unb a b

/-- The full stage of a datum, as a bound. -/
abbrev TowerCore.full (b : B) : LB (groundOf c.data) := LB.full (groundOf c.data) b

theorem TowerCore.full_iff (b : B) (z : U o) : c.base.inSt (c.full b) z ↔ U.stageLt o (c.pos b) z :=
  c.gr.stS_iff b z

theorem TowerCore.pos_nxt {b : B} {x : U o} (h : U.stageLt o (c.pos b) x) : U.stageLt o (c.pos (c.nxt b)) x :=
  c.pow b x fun _ hz => U.trans_stage o h hz

theorem TowerCore.mem_emp (z : U o) (h : U.mem o z c.emp) : J False := empU_spec o c.top z h

theorem TowerCore.mem_one (z : U o) : U.mem o z c.one ↔ z = c.emp := oneU_iff o c.top c.unb z

theorem TowerCore.one_ne_emp (h : c.one = c.emp) : J False := emp_ne_one o c.top c.unb h.symm

/-- The members of the members of a pair are its components. -/
theorem TowerCore.mem_mem_pr (a b z w : U o) (hz : U.mem o z (c.pr a b)) (hw : U.mem o w z) :
    J (w = a ∨ w = b) := by
  jobtain ⟨u, hu, h⟩ := prU_spec o c.unb a b
  jobtain ⟨v, hv, hp⟩ := h
  jcases (hp z).1 hz with e | e
  · subst e
    exact ret (Or.inl ((hu w).1 hw))
  · subst e
    exact (hv w).1 hw

/-! ## Truth values -/

/-- The set of the truth values. -/
def TowerCore.two : U o := setOr o (fun z => J (z = c.emp ∨ z = c.one)) c.emp

theorem TowerCore.mem_two (z : U o) : U.mem o z c.two ↔ J (z = c.emp ∨ z = c.one) :=
  mem_setOr o (ret (up_ex o c.unb c.emp c.one)) z

/-- The truth value of a proposition. -/
def TowerCore.tv (p : Prop) : U o := setOr o (fun z => z = c.emp ∧ J p) c.emp

theorem TowerCore.mem_tv (p : Prop) (z : U o) : U.mem o z (c.tv p) ↔ z = c.emp ∧ J p := by
  refine mem_setOr o ?_ z
  jcases Truth.em p with h | h
  · exact ret ⟨c.one, fun z => (c.mem_one z).trans ⟨fun e => ⟨e, ret h⟩, fun e => e.1⟩⟩
  · exact ret ⟨c.emp, fun z => ⟨fun hz => absurd' (c.mem_emp z hz), fun hz => absurd' (Truth.bind hz.2 h)⟩⟩

theorem TowerCore.tv_mem (p : Prop) : U.mem o (c.tv p) c.two := by
  refine (c.mem_two _).2 ?_
  jcases Truth.em p with h | h
  · refine ret (Or.inr (U.ext o _ _ fun z => (c.mem_tv p z).trans ?_))
    exact ⟨fun e => (c.mem_one z).2 e.1, fun e => ⟨(c.mem_one z).1 e, ret h⟩⟩
  · exact ret (Or.inl (eq_empU o c.top fun z hz => Truth.bind ((c.mem_tv p z).1 hz).2 h))

theorem TowerCore.mem_of_two (x z : U o) (hx : U.mem o x c.two) (hz : U.mem o z x) : z = c.emp := by
  jcases (c.mem_two x).1 hx with e | e
  · subst e
    exact absurd' (c.mem_emp z hz)
  · subst e
    exact (c.mem_one z).1 hz

theorem TowerCore.one_two : U.mem o c.one c.two := (c.mem_two _).2 (ret (Or.inr rfl))

/-- The truth values lie in the stage of a datum. -/
theorem TowerCore.two_pos : U.stageLt o (c.pos (c.nxt (c.nxt (c.nxt c.b0)))) c.two :=
  c.pow _ _ fun z hz => by
    jcases (c.mem_two z).1 hz with e | e
    · subst e
      exact c.pos_nxt c.emp_pos
    · subst e
      exact c.one_pos

/-! ## `Type` -/

/-- The set of the members of the stages of the bounds. -/
def TowerCore.u1 : U o := c.tower.u1

theorem TowerCore.u1_iff (z : U o) : U.mem o z c.u1 ↔ U.stageLt o c.top z := c.tower.u1_iff z

theorem TowerCore.st_u1 (b : LB (groundOf c.data)) (x : U o) (h : c.base.inSt b x) : U.mem o x c.u1 :=
  (c.u1_iff x).2 ((c.top_iff x).2 (ret ⟨b.1.2, b.2.2 x h⟩))

theorem TowerCore.u1_st (x : U o) (h : U.mem o x c.u1) : J (∃ b, c.base.inSt b x) := by
  jobtain ⟨b, hb⟩ := (c.top_iff x).1 ((c.u1_iff x).1 h)
  exact ret ⟨c.full b, (c.full_iff b x).2 hb⟩

/-! ## The numbers -/

/-- The rules of the numerals: `leaf`, and `node leaf t` for a numeral `t`. -/
def numRules : List Rule := [⟨0, [], .leaf⟩, ⟨1, [.var 0], .node .leaf (.var 0)⟩]

theorem numRules_ok : ∀ r ∈ numRules, r.Ok := by decide

theorem der_num {t : T} : Der numRules t ↔ ∃ k, t = T.num k := by
  constructor
  · intro d
    induction d with
    | mk r ts hr hl hp ih =>
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨0, rfl⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · obtain ⟨k, hk⟩ := ih (.var 0) List.mem_cons_self
          exact ⟨k + 1, congrArg (T.node .leaf) hk⟩
        · cases hr
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact Der.mk ⟨0, [], .leaf⟩ [] List.mem_cons_self rfl fun p hp => nomatch hp
    | succ k ih =>
      refine Der.mk ⟨1, [.var 0], .node .leaf (.var 0)⟩ [T.num k]
        (List.mem_cons_of_mem _ List.mem_cons_self) rfl fun p hp => ?_
      rw [List.mem_singleton.1 hp]
      exact ih

/-- The set of the numbers. -/
def TowerCore.om : U o := DER c.gr (descrOf c.data) numRules numRules_ok

/-- The successor. -/
def TowerCore.suc (x : U o) : U o := c.pr c.emp x

theorem TowerCore.cd_leaf : (cd c.gr (descrOf c.data) .leaf).1 = c.emp :=
  eq_empU o c.top (mem_emU c.gr (descrOf c.data))

theorem TowerCore.cd_node (a b : T) : (cd c.gr (descrOf c.data) (.node a b)).1 =
    c.pr (cd c.gr (descrOf c.data) a).1 (cd c.gr (descrOf c.data) b).1 := by
  refine eq_prU o c.unb ?_
  refine ret ⟨(upU c.gr (descrOf c.data) (cd c.gr (descrOf c.data) a) (cd c.gr (descrOf c.data) a)).1,
    fun z => (mem_upU c.gr (descrOf c.data) _ _ z).trans ⟨fun h => ?_, fun e => ret (Or.inl e)⟩,
    ret ⟨(upU c.gr (descrOf c.data) (cd c.gr (descrOf c.data) a) (cd c.gr (descrOf c.data) b)).1,
      mem_upU c.gr (descrOf c.data) _ _, mem_upU c.gr (descrOf c.data) _ _⟩⟩
  jcases h with e | e
  · exact e
  · exact e

/-- **The numerals are the codes of the trees `T.num k`.** -/
theorem TowerCore.cd_num (k : Nat) : (cd c.gr (descrOf c.data) (T.num k)).1 = itr c.suc c.emp k := by
  induction k with
  | zero => exact c.cd_leaf
  | succ k ih =>
    show (cd c.gr (descrOf c.data) (.node .leaf (T.num k))).1 = c.pr c.emp (itr c.suc c.emp k)
    rw [c.cd_node, c.cd_leaf, ih]

theorem TowerCore.nu_mem (k : Nat) : U.mem o (itr c.suc c.emp k) c.om :=
  (mem_DER c.gr (descrOf c.data) numRules numRules_ok _).2
    (ret ⟨T.num k, (c.cd_num k).symm, der_num.2 ⟨k, rfl⟩⟩)

theorem TowerCore.mem_om (z : U o) (h : U.mem o z c.om) : J (∃ k, z = itr c.suc c.emp k) := by
  jobtain ⟨t, e, d⟩ := (mem_DER c.gr (descrOf c.data) numRules numRules_ok z).1 h
  obtain ⟨k, rfl⟩ := der_num.1 d
  exact ret ⟨k, e.trans (c.cd_num k)⟩

theorem TowerCore.nu_inj (j k : Nat) (h : itr c.suc c.emp j = itr c.suc c.emp k) : J (j = k) := by
  rw [← c.cd_num, ← c.cd_num] at h
  exact map T.num_inj (cd_inj c.gr (descrOf c.data) _ _ h)

/-- The datum of the numbers. -/
def TowerCore.bom : B := c.nxt (c.supN (itr c.nxt c.b0))

/-- The set of the numbers lies in the stage of a datum. -/
theorem TowerCore.om_pos : U.stageLt o (c.pos c.bom) c.om :=
  c.pow _ _ fun z hz => by
    jobtain ⟨t, e, _⟩ := (mem_DER c.gr (descrOf c.data) numRules numRules_ok z).1 hz
    rw [e]
    exact cd_w c.gr (descrOf c.data) t

/-- **Recursion on the numbers**, for arbitrary `z` and `s`: by unique choice. -/
def TowerCore.recV (z : U o) (s : U o → U o → U o) (n : U o) : U o :=
  sel o (fun y => ∃ k, n = itr c.suc c.emp k ∧ y = recN (itr c.suc c.emp) z s k) c.emp

theorem TowerCore.recV_nu (z : U o) (s : U o → U o → U o) (k : Nat) :
    c.recV z s (itr c.suc c.emp k) = recN (itr c.suc c.emp) z s k :=
  sel_eq o (Q := fun y => ∃ k', itr c.suc c.emp k = itr c.suc c.emp k' ∧ y = recN (itr c.suc c.emp) z s k')
    ⟨k, rfl, rfl⟩ fun y' ⟨k', e, hy⟩ => by
      jobtain rfl := c.nu_inj _ _ e
      exact hy

/-! ## Case analysis -/

/-- **Case analysis**, for arbitrary `c₁`, `c₂`: by unique choice. -/
def TowerCore.caseV (A B' : U o) (c₁ c₂ : U o → U o) (e : U o) : U o :=
  sel o (fun y => (∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁ a) ∨
    ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂ b) c.emp

theorem TowerCore.caseV_congr (A B' : U o) (c₁ c₁' c₂ c₂' : U o → U o) (e : U o)
    (h1 : ∀ a, U.mem o a A → c₁ a = c₁' a) (h2 : ∀ b, U.mem o b B' → c₂ b = c₂' b) :
    c.caseV A B' c₁ c₂ e = c.caseV A B' c₁' c₂' e := by
  have : (fun y => (∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁ a) ∨
      ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂ b) =
      fun y => (∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁' a) ∨
        ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂' b := by
    funext y
    apply propext
    constructor
    · rintro (⟨a, ha, e1, e2⟩ | ⟨b, hb, e1, e2⟩)
      · exact Or.inl ⟨a, ha, e1, e2.trans (h1 a ha)⟩
      · exact Or.inr ⟨b, hb, e1, e2.trans (h2 b hb)⟩
    · rintro (⟨a, ha, e1, e2⟩ | ⟨b, hb, e1, e2⟩)
      · exact Or.inl ⟨a, ha, e1, e2.trans (h1 a ha).symm⟩
      · exact Or.inr ⟨b, hb, e1, e2.trans (h2 b hb).symm⟩
  unfold TowerCore.caseV
  rw [this]

theorem TowerCore.case_inl (A B' : U o) (c₁ c₂ : U o → U o) (a : U o) (ha : U.mem o a A) :
    c.caseV A B' c₁ c₂ (c.pr c.emp a) = c₁ a := by
  refine sel_eq o (Q := fun y => (∃ a', U.mem o a' A ∧ c.pr c.emp a = c.pr c.emp a' ∧ y = c₁ a') ∨
    ∃ b, U.mem o b B' ∧ c.pr c.emp a = c.pr c.one b ∧ y = c₂ b) (Or.inl ⟨a, ha, rfl, rfl⟩) ?_
  rintro y (⟨a', _, e1, e2⟩ | ⟨b, _, e1, _⟩)
  · rw [e2, (prU_inj o c.unb e1).2]
  · exact absurd' (c.one_ne_emp (prU_inj o c.unb e1).1.symm)

theorem TowerCore.case_inr (A B' : U o) (c₁ c₂ : U o → U o) (b : U o) (hb : U.mem o b B') :
    c.caseV A B' c₁ c₂ (c.pr c.one b) = c₂ b := by
  refine sel_eq o (Q := fun y => (∃ a, U.mem o a A ∧ c.pr c.one b = c.pr c.emp a ∧ y = c₁ a) ∨
    ∃ b', U.mem o b' B' ∧ c.pr c.one b = c.pr c.one b' ∧ y = c₂ b') (Or.inr ⟨b, hb, rfl, rfl⟩) ?_
  rintro y (⟨a, _, e1, _⟩ | ⟨b', _, e1, e2⟩)
  · exact absurd' (c.one_ne_emp (prU_inj o c.unb e1).1)
  · rw [e2, (prU_inj o c.unb e1).2]

/-! ## Least elements -/

/-- **The least member of a set**, in the order of least names (`U.lt`). -/
def TowerCore.least (α : U o) : U o := sel o (U.LeastIn o fun x => U.mem o x α) c.emp

theorem TowerCore.least_mem (α : U o) (h : J (∃ a, U.mem o a α)) : U.mem o (c.least α) α := by
  jobtain ⟨x, hx⟩ := U.leastIn_nonempty o (fun x => U.mem o x α) h
  have e : c.least α = x :=
    sel_eq o hx fun x' hx' => U.leastIn_subsingleton o (fun x => U.mem o x α) x' x hx' hx
  rw [e]
  exact hx.1

end Constructive
