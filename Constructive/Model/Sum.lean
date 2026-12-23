/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.GraphOperations

/-!
# The fields of `Σ`, of sums, of `lam` under a binder and of case analysis, from `TowerCore`

* `dt_ext`: a definable term under one binder gives a family with a graph on the set of the pairs `(d, a)`.
* `pr_mem`, `inl_mem`, `inr_mem`: the introduction rules. The class of the former is a set, and its cut by
  `P r` is a set (`cut_any`).
* `dt_lam`, `dt_sg`, `dt_sum`, `dt_case`: the rules of definability. A former under an environment is the
  fibre of one set (`rep_fib`, `rep_cutfib`); case analysis is the application of one set of pairs.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-! ## A term under a binder -/

/-- **A definable term under one binder**: on the set `D'` of the pairs `(d, a)` with `a` in `A (ε d)` there
is a family with a graph whose value at `(d, a)` is `t (ε d) a`. -/
theorem TowerCore.dt_ext {E : Type u} {V : (E → U o) → Prop} {A : E → U o} {t : E → U o → U o}
    (hA : c.DT V A) (ht : c.DT (extV (U.mem o) V A) fun p => t p.1.1 p.1.2)
    (D : U o) (ε : El (U.mem o) D → E) (hv : ∀ v, V v → c.Rep D fun d => v (ε d)) :
    ∃ D' : U o, (∀ p, U.mem o p D' ↔ J (∃ d : El (U.mem o) D, ∃ a, U.mem o a (A (ε d)) ∧ p = c.pr d.1 a)) ∧
      ∃ g : El (U.mem o) D' → U o, c.Rep D' g ∧
        ∀ (d : El (U.mem o) D) (a : U o) (h : U.mem o (c.pr d.1 a) D'), U.mem o a (A (ε d)) →
          g ⟨c.pr d.1 a, h⟩ = t (ε d) a := by
  obtain ⟨D', hD'⟩ := c.sig_ex (hA D ε hv)
  have h1 : ∀ q : El (U.mem o) D', U.mem o (fstU o c.unb q.1) D := fun q => by
    jobtain ⟨d, a, _, e⟩ := (hD' _).1 q.2
    rw [e, fstU_pr]
    exact d.2
  have h2 : ∀ q : El (U.mem o) D', U.mem o (sndU o c.unb q.1) (A (ε ⟨fstU o c.unb q.1, h1 q⟩)) := fun q => by
    jobtain ⟨d, a, ha, e⟩ := (hD' _).1 q.2
    have key : ∀ (x : U o) (hx : U.mem o (fstU o c.unb x) D), x = c.pr d.1 a →
        U.mem o (sndU o c.unb x) (A (ε ⟨fstU o c.unb x, hx⟩)) := by
      intro x hx ex
      subst ex
      have ed : (⟨fstU o c.unb (c.pr d.1 a), hx⟩ : El (U.mem o) D) = d := Subtype.ext (fstU_pr o c.unb _ _)
      rw [ed, sndU_pr]
      exact ha
    exact key q.1 (h1 q) e
  let ε' : El (U.mem o) D' → Ext (U.mem o) A := fun q =>
    ⟨(ε ⟨fstU o c.unb q.1, h1 q⟩, sndU o c.unb q.1), h2 q⟩
  refine ⟨D', hD', fun q => t (ε' q).1.1 (ε' q).1.2, ht D' ε' ?_, ?_⟩
  · rintro v (hv1 | ⟨v0, hV, hv0⟩)
    · have e : (fun q => v (ε' q)) = fun q : El (U.mem o) D' => sndU o c.unb q.1 := funext fun q => hv1 _
      rw [e]
      exact c.rep_snd (c.rep_id D')
    · obtain ⟨G0, hG0⟩ := hv v0 hV
      have e : (fun q => v (ε' q)) = fun q : El (U.mem o) D' => c.app G0 (fstU o c.unb q.1) :=
        funext fun q => by
          rw [hv0]
          exact (c.app_of_fun (fun z' hz' => (c.graph_iff hG0 ⟨_, h1 q⟩ z').1 hz')
            ((c.graph_iff hG0 ⟨_, h1 q⟩ _).2 rfl)).symm
      rw [e]
      exact c.rep_app (c.rep_const D' G0) (c.rep_fst (c.rep_id D'))
  · intro d a h _
    show t (ε ⟨fstU o c.unb (c.pr d.1 a), h1 ⟨_, h⟩⟩) (sndU o c.unb (c.pr d.1 a)) = t (ε d) a
    have ed : (⟨fstU o c.unb (c.pr d.1 a), h1 ⟨_, h⟩⟩ : El (U.mem o) D) = d :=
      Subtype.ext (fstU_pr o c.unb _ _)
    rw [ed, sndU_pr]

/-! ## The introduction rules -/

/-- The class of `Σ` is a set. -/
theorem TowerCore.sg_set {A : U o} {Bf : U o → U o} (h : c.DT (Constructive.base (U.mem o) A) fun a => Bf a.1) :
    ∃ s : U o, ∀ p, U.mem o p s ↔ J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b) := by
  obtain ⟨S, hS⟩ := c.sig_ex (c.dt_rep h)
  exact ⟨S, fun p => (hS p).trans (J_congr
    ⟨fun ⟨d, b, hb, e⟩ => ⟨d.1, b, d.2, hb, e⟩, fun ⟨a, b, ha, hb, e⟩ => ⟨⟨a, ha⟩, b, hb, e⟩⟩)⟩

theorem TowerCore.pr_mem (r : RSh) (A : U o) (Bf : U o → U o) (a b : U o)
    (h : c.DT (Constructive.base (U.mem o) A) fun a => Bf a.1) (ha : U.mem o a A) (hb : U.mem o b (Bf a))
    (hP : P c.base r (c.pr a b)) : U.mem o (c.pr a b) (c.sgV r A Bf) :=
  (c.mem_cut r (ret (c.sg_set h)) _).2 ⟨hP, ret ⟨a, b, ha, hb, rfl⟩⟩

/-- The class of a sum is a set. -/
theorem TowerCore.sum_set (A B' : U o) : ∃ s : U o, ∀ p, U.mem o p s ↔
    J ((∃ a, U.mem o a A ∧ p = c.pr c.emp a) ∨ ∃ b, U.mem o b B' ∧ p = c.pr c.one b) := by
  obtain ⟨I1, h1⟩ := c.img_ex (c.rep_pr (c.rep_const A c.emp) (c.rep_id A))
  obtain ⟨I2, h2⟩ := c.img_ex (c.rep_pr (c.rep_const B' c.one) (c.rep_id B'))
  obtain ⟨s, hs⟩ := c.un_ex I1 I2
  refine ⟨s, fun p => (hs p).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · jcases h with h | h
    · jobtain ⟨d, e⟩ := (h1 p).1 h
      exact ret (Or.inl ⟨d.1, d.2, e⟩)
    · jobtain ⟨d, e⟩ := (h2 p).1 h
      exact ret (Or.inr ⟨d.1, d.2, e⟩)
  · jcases h with h | h
    · obtain ⟨a, ha, e⟩ := h
      exact ret (Or.inl ((h1 p).2 (ret ⟨⟨a, ha⟩, e⟩)))
    · obtain ⟨b, hb, e⟩ := h
      exact ret (Or.inr ((h2 p).2 (ret ⟨⟨b, hb⟩, e⟩)))

theorem TowerCore.inl_mem (r : RSh) (A B' a : U o) (ha : U.mem o a A) (hP : P c.base r (c.pr c.emp a)) :
    U.mem o (c.pr c.emp a) (c.sumV r A B') :=
  (c.mem_cut r (ret (c.sum_set A B')) _).2 ⟨hP, ret (Or.inl ⟨a, ha, rfl⟩)⟩

theorem TowerCore.inr_mem (r : RSh) (A B' b : U o) (hb : U.mem o b B') (hP : P c.base r (c.pr c.one b)) :
    U.mem o (c.pr c.one b) (c.sumV r A B') :=
  (c.mem_cut r (ret (c.sum_set A B')) _).2 ⟨hP, ret (Or.inr ⟨b, hb, rfl⟩)⟩

/-! ## `lam` under an environment -/

theorem TowerCore.dt_lam (l : Nat) {E : Type u} {V : (E → U o) → Prop} {A : E → U o} {b : E → U o → U o}
    (hA : c.DT V A) (hb : c.DT (extV (U.mem o) V A) fun p => b p.1.1 p.1.2) :
    c.DT V fun e => c.lamV l (A e) (b e) := by
  cases l with
  | zero => exact c.dt_const V c.emp
  | succ l =>
    intro D ε hv
    obtain ⟨D', hD', g, hg, hgeq⟩ := c.dt_ext hA hb D ε hv
    obtain ⟨R, hR⟩ := c.img_ex
      (c.rep_pr (c.rep_fst (c.rep_id D')) (c.rep_pr (c.rep_snd (c.rep_id D')) hg))
    have key : ∀ d : El (U.mem o) D, c.lamV (l + 1) (A (ε d)) (b (ε d)) = c.fib R d.1 := fun d =>
      setOr_congr o _ fun p => ⟨fun h => by
        jobtain ⟨a, ha, e⟩ := h
        have hq : U.mem o (c.pr d.1 a) D' := (hD' _).2 (ret ⟨d, a, ha, rfl⟩)
        refine (hR _).2 (ret ⟨⟨c.pr d.1 a, hq⟩, ?_⟩)
        show c.pr d.1 p = c.pr (fstU o c.unb (c.pr d.1 a)) (c.pr (sndU o c.unb (c.pr d.1 a)) (g ⟨c.pr d.1 a, hq⟩))
        rw [fstU_pr, sndU_pr, hgeq d a hq ha, e], fun h => by
        jobtain ⟨q, e⟩ := (hR _).1 h
        obtain ⟨q1, hq⟩ := q
        jobtain ⟨d', a, ha, eq⟩ := (hD' _).1 hq
        subst eq
        have e : c.pr d.1 p =
          c.pr (fstU o c.unb (c.pr d'.1 a)) (c.pr (sndU o c.unb (c.pr d'.1 a)) (g ⟨c.pr d'.1 a, hq⟩)) := e
        rw [fstU_pr, sndU_pr, hgeq d' a hq ha] at e
        obtain ⟨e1, e2⟩ := prU_inj o c.unb e
        have ed : d = d' := Subtype.ext e1
        subst ed
        exact ret ⟨a, ha, e2⟩⟩
    have e : (fun d => c.lamV (l + 1) (A (ε d)) (b (ε d))) = fun d : El (U.mem o) D => c.fib R d.1 :=
      funext key
    rw [e]
    exact c.rep_fib R (c.rep_id D)

/-! ## `Σ` under an environment -/

/-- **The set of the triples `(d, (a, b))`** with `a` in `A (ε d)` and `b` in `Bf (ε d) a`, and the set of the
pairs `(d, a)`. -/
theorem TowerCore.sg_rel {E : Type u} {V : (E → U o) → Prop} {A : E → U o} {Bf : E → U o → U o}
    (hA : c.DT V A) (hB : c.DT (extV (U.mem o) V A) fun p => Bf p.1.1 p.1.2)
    (D : U o) (ε : El (U.mem o) D → E) (hv : ∀ v, V v → c.Rep D fun d => v (ε d)) :
    ∃ D' R : U o,
      (∀ p, U.mem o p D' ↔ J (∃ d : El (U.mem o) D, ∃ a, U.mem o a (A (ε d)) ∧ p = c.pr d.1 a)) ∧
      ∀ (d : El (U.mem o) D) (p : U o), U.mem o (c.pr d.1 p) R ↔
        J (∃ a b, U.mem o a (A (ε d)) ∧ U.mem o b (Bf (ε d) a) ∧ p = c.pr a b) := by
  obtain ⟨D', hD', g, hg, hgeq⟩ := c.dt_ext hA hB D ε hv
  obtain ⟨D'', hD''⟩ := c.sig_ex hg
  obtain ⟨R, hR⟩ := c.img_ex
    (c.rep_pr (c.rep_fst (c.rep_fst (c.rep_id D''))) (c.rep_pr (c.rep_snd (c.rep_fst (c.rep_id D'')))
      (c.rep_snd (c.rep_id D''))))
  refine ⟨D', R, hD', fun d p => Iff.symm ⟨fun h => by
      jobtain ⟨a, b, ha, hb, e⟩ := h
      have hq : U.mem o (c.pr d.1 a) D' := (hD' _).2 (ret ⟨d, a, ha, rfl⟩)
      have ht : U.mem o (c.pr (c.pr d.1 a) b) D'' :=
        (hD'' _).2 (ret ⟨⟨c.pr d.1 a, hq⟩, b, (hgeq d a hq ha).symm ▸ hb, rfl⟩)
      refine (hR _).2 (ret ⟨⟨c.pr (c.pr d.1 a) b, ht⟩, ?_⟩)
      show c.pr d.1 p = c.pr (fstU o c.unb (fstU o c.unb (c.pr (c.pr d.1 a) b)))
        (c.pr (sndU o c.unb (fstU o c.unb (c.pr (c.pr d.1 a) b))) (sndU o c.unb (c.pr (c.pr d.1 a) b)))
      rw [fstU_pr, fstU_pr, sndU_pr, sndU_pr, e], fun h => by
      jobtain ⟨t, e⟩ := (hR _).1 h
      obtain ⟨t1, ht⟩ := t
      jobtain ⟨q, b, hb, et⟩ := (hD'' _).1 ht
      obtain ⟨q1, hq⟩ := q
      jobtain ⟨d', a, ha, eq⟩ := (hD' _).1 hq
      subst eq
      have et : t1 = c.pr (c.pr d'.1 a) b := et
      subst et
      have e : c.pr d.1 p = c.pr (fstU o c.unb (fstU o c.unb (c.pr (c.pr d'.1 a) b)))
        (c.pr (sndU o c.unb (fstU o c.unb (c.pr (c.pr d'.1 a) b))) (sndU o c.unb (c.pr (c.pr d'.1 a) b))) := e
      rw [fstU_pr, fstU_pr, sndU_pr, sndU_pr] at e
      obtain ⟨e1, e2⟩ := prU_inj o c.unb e
      have ed : d = d' := Subtype.ext e1
      subst ed
      rw [hgeq d a hq ha] at hb
      exact ret ⟨a, b, ha, hb, e2⟩⟩⟩

theorem TowerCore.dt_sg (r : RSh) {E : Type u} {V : (E → U o) → Prop} {A : E → U o} {Bf : E → U o → U o}
    (hA : c.DT V A) (hB : c.DT (extV (U.mem o) V A) fun p => Bf p.1.1 p.1.2) :
    c.DT V fun e => c.sgV r (A e) (Bf e) := by
  intro D ε hv
  obtain ⟨_, R, _, hR⟩ := c.sg_rel hA hB D ε hv
  have key : ∀ d : El (U.mem o) D, c.sgV r (A (ε d)) (Bf (ε d)) =
      setOr o (fun p => P c.base r p ∧ U.mem o (c.pr d.1 p) R) c.emp := fun d =>
    setOr_congr o _ fun p => and_congr Iff.rfl (hR d p).symm
  have e : (fun d => c.sgV r (A (ε d)) (Bf (ε d))) =
      fun d : El (U.mem o) D => setOr o (fun p => P c.base r p ∧ U.mem o (c.pr d.1 p) R) c.emp := funext key
  rw [e]
  exact c.rep_cutfib r R (c.rep_id D)

/-! ## Sums under an environment -/

/-- The set of the pairs `(d, (tg, a))` with `a` in `A d`. -/
theorem TowerCore.tag_img (tg : U o) {D : U o} {A : El (U.mem o) D → U o} (hA : c.Rep D A) :
    ∃ R : U o, ∀ (d : El (U.mem o) D) (p : U o),
      U.mem o (c.pr d.1 p) R ↔ J (∃ a, U.mem o a (A d) ∧ p = c.pr tg a) := by
  obtain ⟨S, hS⟩ := c.sig_ex hA
  obtain ⟨R, hR⟩ := c.img_ex
    (c.rep_pr (c.rep_fst (c.rep_id S)) (c.rep_pr (c.rep_const S tg) (c.rep_snd (c.rep_id S))))
  refine ⟨R, fun d p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · jobtain ⟨q, e⟩ := (hR _).1 h
    obtain ⟨q1, hq⟩ := q
    jobtain ⟨d', a, ha, eq⟩ := (hS _).1 hq
    subst eq
    have e : c.pr d.1 p = c.pr (fstU o c.unb (c.pr d'.1 a)) (c.pr tg (sndU o c.unb (c.pr d'.1 a))) := e
    rw [fstU_pr, sndU_pr] at e
    obtain ⟨e1, e2⟩ := prU_inj o c.unb e
    have ed : d = d' := Subtype.ext e1
    subst ed
    exact ret ⟨a, ha, e2⟩
  · jobtain ⟨a, ha, e⟩ := h
    have hq : U.mem o (c.pr d.1 a) S := (hS _).2 (ret ⟨d, a, ha, rfl⟩)
    refine (hR _).2 (ret ⟨⟨c.pr d.1 a, hq⟩, ?_⟩)
    show c.pr d.1 p = c.pr (fstU o c.unb (c.pr d.1 a)) (c.pr tg (sndU o c.unb (c.pr d.1 a)))
    rw [fstU_pr, sndU_pr, e]

theorem TowerCore.dt_sum (r : RSh) {E : Type u} {V : (E → U o) → Prop} {A B' : E → U o} (hA : c.DT V A)
    (hB : c.DT V B') : c.DT V fun e => c.sumV r (A e) (B' e) := by
  intro D ε hv
  obtain ⟨R1, h1⟩ := c.tag_img c.emp (hA D ε hv)
  obtain ⟨R2, h2⟩ := c.tag_img c.one (hB D ε hv)
  obtain ⟨R, hR⟩ := c.un_ex R1 R2
  have key : ∀ d : El (U.mem o) D, c.sumV r (A (ε d)) (B' (ε d)) =
      setOr o (fun p => P c.base r p ∧ U.mem o (c.pr d.1 p) R) c.emp := fun d =>
    setOr_congr o _ fun p => and_congr Iff.rfl ⟨fun h => by
      refine (hR _).2 ?_
      jcases h with h | h
      · exact ret (Or.inl ((h1 d p).2 (ret h)))
      · exact ret (Or.inr ((h2 d p).2 (ret h))), fun h => by
      jcases (hR _).1 h with h | h
      · jobtain h := (h1 d p).1 h
        exact ret (Or.inl h)
      · jobtain h := (h2 d p).1 h
        exact ret (Or.inr h)⟩
  have e : (fun d => c.sumV r (A (ε d)) (B' (ε d))) =
      fun d : El (U.mem o) D => setOr o (fun p => P c.base r p ∧ U.mem o (c.pr d.1 p) R) c.emp := funext key
  rw [e]
  exact c.rep_cutfib r R (c.rep_id D)

/-! ## Case analysis -/

/-- **Case analysis is the application of a set of pairs**, if the values of the set `R` at `k` are the values of
the two branches at `e`. -/
theorem TowerCore.caseV_app {A B' : U o} {c₁ c₂ : U o → U o} {e R k : U o}
    (hQ : ∀ y, U.mem o (c.pr k y) R ↔ J ((∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁ a) ∨
      ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂ b)) : c.caseV A B' c₁ c₂ e = c.app R k := by
  have uniq : ∀ y y', ((∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁ a) ∨
      ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂ b) →
      ((∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y' = c₁ a) ∨
        ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y' = c₂ b) → y = y' := by
    rintro y y' (⟨a, _, e1, e2⟩ | ⟨b, _, e1, e2⟩) (⟨a', _, e1', e2'⟩ | ⟨b', _, e1', e2'⟩)
    · rw [e2, e2', (prU_inj o c.unb (e1.symm.trans e1')).2]
    · exact absurd' (c.one_ne_emp (prU_inj o c.unb (e1.symm.trans e1')).1.symm)
    · exact absurd' (c.one_ne_emp (prU_inj o c.unb (e1.symm.trans e1')).1)
    · rw [e2, e2', (prU_inj o c.unb (e1.symm.trans e1')).2]
  jcases Truth.em (∃ y, (∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁ a) ∨
      ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂ b) with h | hn
  · obtain ⟨y, hy⟩ := h
    have e1 : c.caseV A B' c₁ c₂ e = y :=
      sel_eq o (Q := fun y => (∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁ a) ∨
        ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂ b) hy fun y' hy' => uniq y' y hy' hy
    have e2 : c.app R k = y :=
      c.app_of_fun (fun z' hz' => of_J (map (fun hq => uniq z' y hq hy) ((hQ z').1 hz'))) ((hQ y).2 (ret hy))
    rw [e1, e2]
  · have e1 : c.caseV A B' c₁ c₂ e = c.emp :=
      sel_none o (Q := fun y => (∃ a, U.mem o a A ∧ e = c.pr c.emp a ∧ y = c₁ a) ∨
        ∃ b, U.mem o b B' ∧ e = c.pr c.one b ∧ y = c₂ b) fun y hy => hn ⟨y, hy⟩
    have e2 : c.app R k = c.emp := by
      refine appU_emp o c.unb c.top fun ⟨z, hz⟩ => ?_
      have hq := (hQ z).1 ((val_iff o c.unb R k z).1 hz.1)
      exact of_J (map (fun hq' => hn ⟨z, hq'⟩) hq)
    rw [e1, e2]

/-- The set of the pairs `((d, (tg, a)), t d a)` with `a` in `A d`. -/
theorem TowerCore.tag_rel (tg : U o) {D D' : U o} {A : El (U.mem o) D → U o} {t : El (U.mem o) D → U o → U o}
    (hD' : ∀ p, U.mem o p D' ↔ J (∃ d : El (U.mem o) D, ∃ a, U.mem o a (A d) ∧ p = c.pr d.1 a))
    {g : El (U.mem o) D' → U o} (hg : c.Rep D' g)
    (hgeq : ∀ (d : El (U.mem o) D) (a : U o) (h : U.mem o (c.pr d.1 a) D'), U.mem o a (A d) →
      g ⟨c.pr d.1 a, h⟩ = t d a) :
    ∃ R : U o, ∀ (d : El (U.mem o) D) (k y : U o),
      U.mem o (c.pr (c.pr d.1 k) y) R ↔ J (∃ a, U.mem o a (A d) ∧ k = c.pr tg a ∧ y = t d a) := by
  obtain ⟨R, hR⟩ := c.img_ex (c.rep_pr (c.rep_pr (c.rep_fst (c.rep_id D'))
    (c.rep_pr (c.rep_const D' tg) (c.rep_snd (c.rep_id D')))) hg)
  refine ⟨R, fun d k y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · jobtain ⟨q, e⟩ := (hR _).1 h
    obtain ⟨q1, hq⟩ := q
    jobtain ⟨d', a, ha, eq⟩ := (hD' _).1 hq
    subst eq
    have e : c.pr (c.pr d.1 k) y = c.pr (c.pr (fstU o c.unb (c.pr d'.1 a))
      (c.pr tg (sndU o c.unb (c.pr d'.1 a)))) (g ⟨c.pr d'.1 a, hq⟩) := e
    rw [fstU_pr, sndU_pr, hgeq d' a hq ha] at e
    obtain ⟨e1, e2⟩ := prU_inj o c.unb e
    obtain ⟨e3, e4⟩ := prU_inj o c.unb e1
    have ed : d = d' := Subtype.ext e3
    subst ed
    exact ret ⟨a, ha, e4, e2⟩
  · jobtain ⟨a, ha, ek, ey⟩ := h
    have hq : U.mem o (c.pr d.1 a) D' := (hD' _).2 (ret ⟨d, a, ha, rfl⟩)
    refine (hR _).2 (ret ⟨⟨c.pr d.1 a, hq⟩, ?_⟩)
    show c.pr (c.pr d.1 k) y = c.pr (c.pr (fstU o c.unb (c.pr d.1 a))
      (c.pr tg (sndU o c.unb (c.pr d.1 a)))) (g ⟨c.pr d.1 a, hq⟩)
    rw [fstU_pr, sndU_pr, hgeq d a hq ha, ek, ey]

theorem TowerCore.dt_case {E : Type u} {V : (E → U o) → Prop} {A B' x : E → U o} {c₁ c₂ : E → U o → U o}
    (hA : c.DT V A) (hB : c.DT V B') (hx : c.DT V x)
    (h1 : c.DT (extV (U.mem o) V A) fun p => c₁ p.1.1 p.1.2)
    (h2 : c.DT (extV (U.mem o) V B') fun p => c₂ p.1.1 p.1.2) :
    c.DT V fun e => c.caseV (A e) (B' e) (c₁ e) (c₂ e) (x e) := by
  intro D ε hv
  obtain ⟨D1, hD1, g1, hg1, e1⟩ := c.dt_ext hA h1 D ε hv
  obtain ⟨D2, hD2, g2, hg2, e2⟩ := c.dt_ext hB h2 D ε hv
  obtain ⟨R1, hR1⟩ := c.tag_rel c.emp (A := fun d => A (ε d)) (t := fun d a => c₁ (ε d) a) hD1 hg1 e1
  obtain ⟨R2, hR2⟩ := c.tag_rel c.one (A := fun d => B' (ε d)) (t := fun d a => c₂ (ε d) a) hD2 hg2 e2
  obtain ⟨R, hR⟩ := c.un_ex R1 R2
  have key : ∀ d : El (U.mem o) D, c.caseV (A (ε d)) (B' (ε d)) (c₁ (ε d)) (c₂ (ε d)) (x (ε d)) =
      c.app R (c.pr d.1 (x (ε d))) := fun d =>
    c.caseV_app fun y => (hR _).trans ⟨fun h => by
      jcases h with h | h
      · jobtain h := (hR1 d _ y).1 h
        exact ret (Or.inl h)
      · jobtain h := (hR2 d _ y).1 h
        exact ret (Or.inr h), fun h => by
      jcases h with h | h
      · exact ret (Or.inl ((hR1 d _ y).2 (ret h)))
      · exact ret (Or.inr ((hR2 d _ y).2 (ret h)))⟩
  have e : (fun d => c.caseV (A (ε d)) (B' (ε d)) (c₁ (ε d)) (c₂ (ε d)) (x (ε d))) =
      fun d : El (U.mem o) D => c.app R (c.pr d.1 (x (ε d))) := funext key
  rw [e]
  exact c.rep_app (c.rep_const D R) (c.rep_pr (c.rep_id D) (hx D ε hv))

end Constructive
