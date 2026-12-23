/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Sum

/-!
# The fields of `Π` that need a power set at every stage

`PowS o`: for every stage `w` there is a stage that contains every set whose members lie in the stage `w`.
`TowerCore` gives this for the stages of the data only (field `pow`).

* `fun_rel`: under `PowS o`, the pairs `(d, f)` with `d` in `D` and `f` a functional subset of the fibre of `R0`
  at `d` that has a value at every member of the fibre of `D'` at `d` are a set.
* `TowerCore.lamV_mem`, `TowerCore.dt_pi`: the two fields, from `TowerCore` and `PowS o`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u}

/-- **A power set at every stage.** -/
def PowS (o : WO W) : Prop :=
  ∀ w : HasUC.Val W, J (∃ w' : HasUC.Val W, ∀ x : U o, (∀ z, U.mem o z x → U.stageLt o w z) → U.stageLt o w' x)

variable {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-- `f` is functional and has a value at every member of the fibre of `D'` at `d`, and its members lie in the fibre
of `R0` at `d`. -/
def TowerCore.FunOK (D' R0 d f : U o) : Prop :=
  (∀ p, U.mem o p f → U.mem o (c.pr d p) R0) ∧
    (∀ a, U.mem o (c.pr d a) D' → J (∃ z, U.mem o (c.pr a z) f)) ∧
    ∀ a z z', U.mem o (c.pr a z) f → U.mem o (c.pr a z') f → z = z'

/-- The formula of "`t` is the pair `(d, f)`, `d` is in `D`, and `FunOK D' R0 d f`", with the valuation
`f, d, t, D, D', R0`. -/
def funF : Form :=
  .and (F.kp 2 1 0) (.and (.mem 1 3) (.and (.all (.imp (.mem 0 1) (F.inR 6 2 0)))
    (.and (.all (.imp (F.inR 5 2 0) (.ex (F.inR 2 1 0))))
      (.all (.all (.all (.imp (F.inR 3 2 1) (.imp (F.inR 3 2 0) (.eq 1 0)))))))))

/-- The meaning of the formula `funF` at a stage. -/
theorem TowerCore.sat_funF (v2 : HasUC.Val W) {D D' R0 d f t : U o} (eD' : U.stageLt o v2 D')
    (eR0 : U.stageLt o v2 R0) (ed : U.stageLt o v2 d) (ef : U.stageLt o v2 f) (et : U.stageLt o v2 t) :
    SatR (U.stageLt o v2) (U.mem o) Eq funF (f :: d :: t :: [D, D', R0]) ↔
      t = c.pr d f ∧ U.mem o d D ∧ c.FunOK D' R0 d f := by
  show SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 2 1 0) (f :: d :: t :: [D, D', R0]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (.mem 1 3) (f :: d :: t :: [D, D', R0]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (.all (.imp (.mem 0 1) (F.inR 6 2 0))) (f :: d :: t :: [D, D', R0]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (.all (.imp (F.inR 5 2 0) (.ex (F.inR 2 1 0))))
      (f :: d :: t :: [D, D', R0]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (.all (.all (.all (.imp (F.inR 3 2 1) (.imp (F.inR 3 2 0) (.eq 1 0))))))
      (f :: d :: t :: [D, D', R0]) ↔ _
  rw [sat_prU o c.data v2 c.unb (x := t) (e := d) (y := f) rfl rfl rfl et ed ef,
    SatR_mem_at (a := d) (b := D) rfl rfl]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · rw [SatR_all]
    constructor
    · intro H p hp
      have ep := U.trans_stage o ef hp
      exact (c.sat_inR v2 (f := R0) (y := d) (z := p) rfl rfl rfl eR0 ed ep).1
        ((SatR_imp _ _ _).1 (H p ep) ((SatR_mem_at (a := p) (b := f) rfl rfl).2 hp))
    · intro H p ep
      exact (SatR_imp _ _ _).2 fun hm =>
        (c.sat_inR v2 (f := R0) (y := d) (z := p) rfl rfl rfl eR0 ed ep).2
          (H p ((SatR_mem_at (a := p) (b := f) rfl rfl).1 hm))
  · rw [SatR_all]
    constructor
    · intro H a ha
      have ea : U.stageLt o v2 a := (kp_st o (prU_spec o c.unb d a) (U.trans_stage o eD' ha)).2
      have h := (SatR_imp _ _ _).1 (H a ea)
        ((c.sat_inR v2 (f := D') (y := d) (z := a) rfl rfl rfl eD' ed ea).2 ha)
      have h : J (∃ z, U.stageLt o v2 z ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 2 1 0) (z :: a :: f :: d :: t :: [D, D', R0])) := h
      jobtain ⟨z, ez, hz⟩ := h
      exact ret ⟨z, (c.sat_inR v2 (f := f) (y := a) (z := z) rfl rfl rfl ef ea ez).1 hz⟩
    · intro H a ea
      refine (SatR_imp _ _ _).2 fun hm => ?_
      have ha := (c.sat_inR v2 (f := D') (y := d) (z := a) rfl rfl rfl eD' ed ea).1 hm
      jobtain ⟨z, hz⟩ := H a ha
      have ez : U.stageLt o v2 z := (kp_st o (prU_spec o c.unb a z) (U.trans_stage o ef hz)).2
      show J (∃ z, U.stageLt o v2 z ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 2 1 0) (z :: a :: f :: d :: t :: [D, D', R0]))
      exact ret ⟨z, ez, (c.sat_inR v2 (f := f) (y := a) (z := z) rfl rfl rfl ef ea ez).2 hz⟩
  · constructor
    · intro H a z z' hz hz'
      have ea : U.stageLt o v2 a := (kp_st o (prU_spec o c.unb a z) (U.trans_stage o ef hz)).1
      have ez : U.stageLt o v2 z := (kp_st o (prU_spec o c.unb a z) (U.trans_stage o ef hz)).2
      have ez' : U.stageLt o v2 z' := (kp_st o (prU_spec o c.unb a z') (U.trans_stage o ef hz')).2
      have H1 := (SatR_all _ _).1 H a ea
      have H2 := (SatR_all _ _).1 H1 z ez
      have H3 := (SatR_all _ _).1 H2 z' ez'
      exact (SatR_eq_at (a := z) (b := z') rfl rfl).1 ((SatR_imp _ _ _).1 ((SatR_imp _ _ _).1 H3
        ((c.sat_inR v2 (f := f) (y := a) (z := z) rfl rfl rfl ef ea ez).2 hz))
        ((c.sat_inR v2 (f := f) (y := a) (z := z') rfl rfl rfl ef ea ez').2 hz'))
    · intro H
      refine (SatR_all _ _).2 fun a ea => (SatR_all _ _).2 fun z ez => (SatR_all _ _).2 fun z' ez' =>
        (SatR_imp _ _ _).2 fun h1 => (SatR_imp _ _ _).2 fun h2 =>
          (SatR_eq_at (a := z) (b := z') rfl rfl).2 (H a z z'
            ((c.sat_inR v2 (f := f) (y := a) (z := z) rfl rfl rfl ef ea ez).1 h1)
            ((c.sat_inR v2 (f := f) (y := a) (z := z') rfl rfl rfl ef ea ez').1 h2))

/-- **Under `PowS`, the functions on the fibres are a set.** -/
theorem TowerCore.fun_rel (hP : PowS o) (D D' R0 : U o) :
    ∃ R : U o, ∀ t, U.mem o t R ↔ J (∃ d f, U.mem o d D ∧ c.FunOK D' R0 d f ∧ t = c.pr d f) := by
  apply U.desc o fun t => J (∃ d f, U.mem o d D ∧ c.FunOK D' R0 d f ∧ t = c.pr d f)
  obtain ⟨Wd, hW⟩ := c.img_ex (c.rep_snd (c.rep_id R0))
  jobtain ⟨w, hw⟩ := c.stages [Wd]
  jobtain ⟨w', hw'⟩ := hP w
  jobtain ⟨v0, hv0⟩ := c.stages [D, D', R0]
  jobtain ⟨v, hv1, hv2, _⟩ := o.val.exists_max w' v0
  jobtain ⟨v1, h1⟩ := c.unb v
  jobtain ⟨v2, h2⟩ := c.unb v1
  have up : ∀ {x : U o}, U.stageLt o v x → U.stageLt o v2 x := fun hx => st_lt h2 (st_lt h1 hx)
  have hD : U.stageLt o v D := U.stageLt_mono o hv2 (hv0 D (by simp))
  have hD' : U.stageLt o v D' := U.stageLt_mono o hv2 (hv0 D' (by simp))
  have hR0 : U.stageLt o v R0 := U.stageLt_mono o hv2 (hv0 R0 (by simp))
  have fst : ∀ d f, c.FunOK D' R0 d f → U.stageLt o v f := fun d f hf =>
    U.stageLt_mono o hv1 (hw' f fun p hp => U.trans_stage o (hw Wd (by simp))
      ((hW p).2 (ret ⟨⟨_, hf.1 p hp⟩, (sndU_pr o c.unb _ _).symm⟩)))
  obtain ⟨R, hR⟩ := U.sep o v2 (.ex (.ex funF)) [D, D', R0]
    (all_cons (up hD) (all_cons (up hD') (all_cons (up hR0) all_nil)))
  refine ret ⟨R, fun t => (hR t).trans ⟨fun ⟨et, h⟩ => ?_, fun h => ?_⟩⟩
  · have h : J (∃ d, U.stageLt o v2 d ∧ J (∃ f, U.stageLt o v2 f ∧
        SatR (U.stageLt o v2) (U.mem o) Eq funF (f :: d :: t :: [D, D', R0]))) := h
    jobtain ⟨d, ed, h⟩ := h
    jobtain ⟨f, ef, h⟩ := h
    obtain ⟨e, hd, hF⟩ := (c.sat_funF v2 (up hD') (up hR0) ed ef et).1 h
    exact ret ⟨d, f, hd, hF, e⟩
  · jobtain ⟨d, f, hd, hF, e⟩ := h
    have ed : U.stageLt o v d := U.trans_stage o hD hd
    have ef : U.stageLt o v f := fst d f hF
    have et : U.stageLt o v2 t := by
      rw [e]
      exact c.pr_st h1 h2 ed ef
    refine ⟨et, ?_⟩
    show J (∃ d, U.stageLt o v2 d ∧ J (∃ f, U.stageLt o v2 f ∧
        SatR (U.stageLt o v2) (U.mem o) Eq funF (f :: d :: t :: [D, D', R0])))
    exact ret ⟨d, up ed, ret ⟨f, up ef, (c.sat_funF v2 (up hD') (up hR0) (up ed) (up ef) et).2 ⟨e, hd, hF⟩⟩⟩

/-- `FunOK` at sets whose fibres are `A` and the class of `Σ A Bf`. -/
theorem TowerCore.funOK_iff {A : U o} {Bf : U o → U o} {D' R0 d : U o}
    (h1 : ∀ a, U.mem o (c.pr d a) D' ↔ U.mem o a A)
    (h2 : ∀ p, U.mem o (c.pr d p) R0 ↔ J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b)) (f : U o) :
    c.FunOK D' R0 d f ↔
      ((∀ p, U.mem o p f → J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b)) ∧
        (∀ a, U.mem o a A → J (∃ z, U.mem o (c.pr a z) f)) ∧
        ∀ a z z', U.mem o (c.pr a z) f → U.mem o (c.pr a z') f → z = z') :=
  and_congr (forall_congr' fun p => imp_congr_right fun _ => h2 p)
    (and_congr (forall_congr' fun a => ⟨fun H ha => H ((h1 a).2 ha), fun H ha => H ((h1 a).1 ha)⟩) Iff.rfl)

/-! ## `lamV_mem` -/

/-- **Under `PowS`, the functions on `A` into a definable family are a set.** -/
theorem TowerCore.pi_set (hP : PowS o) {A : U o} {Bf : U o → U o}
    (h : c.DT (Constructive.base (U.mem o) A) fun a => Bf a.1) :
    ∃ s : U o, ∀ f, U.mem o f s ↔
      ((∀ p, U.mem o p f → J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b)) ∧
        (∀ a, U.mem o a A → J (∃ z, U.mem o (c.pr a z) f)) ∧
        ∀ a z z', U.mem o (c.pr a z) f → U.mem o (c.pr a z') f → z = z') := by
  obtain ⟨S, hS⟩ := c.sg_set h
  obtain ⟨D', hD'⟩ := c.img_ex (c.rep_pr (c.rep_const A c.emp) (c.rep_id A))
  obtain ⟨R0, hR0⟩ := c.img_ex (c.rep_pr (c.rep_const S c.emp) (c.rep_id S))
  obtain ⟨R, hR⟩ := c.fun_rel hP c.one D' R0
  have h1 : ∀ a, U.mem o (c.pr c.emp a) D' ↔ U.mem o a A := fun a =>
    ⟨fun ha => by
      jobtain ⟨a', e⟩ := (hD' _).1 ha
      rw [(prU_inj o c.unb e).2]
      exact a'.2, fun ha => (hD' _).2 (ret ⟨⟨a, ha⟩, rfl⟩)⟩
  have h2 : ∀ p, U.mem o (c.pr c.emp p) R0 ↔ J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b) :=
    fun p => ⟨fun hp => by
      jobtain ⟨p', e⟩ := (hR0 _).1 hp
      rw [(prU_inj o c.unb e).2]
      exact (hS _).1 p'.2, fun hp => (hR0 _).2 (ret ⟨⟨p, (hS _).2 hp⟩, rfl⟩)⟩
  refine ⟨c.fib R c.emp, fun f => (c.mem_fib R c.emp f).trans ((hR _).trans ⟨fun hf => ?_, fun hf => ?_⟩)⟩
  · have key : J (c.FunOK D' R0 c.emp f) := by
      jobtain ⟨d, f', _, hF, e⟩ := hf
      obtain ⟨e1, e2⟩ := prU_inj o c.unb e
      rw [e1, e2]
      exact ret hF
    have key2 := map (fun hF => (c.funOK_iff h1 h2 f).1 hF) key
    exact ⟨fun p hp => Truth.bind key2 fun k => k.1 p hp, fun a ha => Truth.bind key2 fun k => k.2.1 a ha,
      fun a z z' hz hz' => of_J (map (fun k => k.2.2 a z z' hz hz') key2)⟩
  · exact ret ⟨c.emp, f, (c.mem_one _).2 rfl, (c.funOK_iff h1 h2 f).2 hf, rfl⟩

/-- **The field `lamV_mem`, from `TowerCore` and `PowS`.** -/
theorem TowerCore.lamV_mem (hP : PowS o) (r : RSh) (l : Nat) (A : U o) (Bf b : U o → U o)
    (hB : c.DT (Constructive.base (U.mem o) A) fun a => Bf a.1)
    (hb : c.DT (Constructive.base (U.mem o) A) fun a => b a.1)
    (hty : ∀ a, U.mem o a A → U.mem o (b a) (Bf a)) (hPr : P c.base r (c.lamV (l + 1) A b)) :
    U.mem o (c.lamV (l + 1) A b) (c.piV r (l + 1) A Bf) := by
  refine (c.mem_cut r (ret (c.pi_set hP hB)) _).2 ⟨hPr, fun p hp => ?_, fun a ha => ?_, fun a z z' hz hz' => ?_⟩
  · jobtain ⟨a, ha, e⟩ := (c.lam_graph l hb p).1 hp
    exact ret ⟨a, b a, ha, hty a ha, e⟩
  · exact ret ⟨b a, (c.lam_graph l hb _).2 (ret ⟨a, ha, rfl⟩)⟩
  · jobtain ⟨a1, _, e1⟩ := (c.lam_graph l hb _).1 hz
    jobtain ⟨a2, _, e2⟩ := (c.lam_graph l hb _).1 hz'
    obtain ⟨e1a, e1b⟩ := prU_inj o c.unb e1
    obtain ⟨e2a, e2b⟩ := prU_inj o c.unb e2
    rw [e1b, e2b, ← e1a, ← e2a]

/-! ## `dt_pi` -/

theorem TowerCore.dt_pi (hP : PowS o) (r : RSh) (l : Nat) {E : Type u} {V : (E → U o) → Prop} {A : E → U o}
    {Bf : E → U o → U o} (hA : c.DT V A) (hB : c.DT (extV (U.mem o) V A) fun p => Bf p.1.1 p.1.2) :
    c.DT V fun e => c.piV r l (A e) (Bf e) := by
  intro D ε hv
  cases l with
  | zero =>
    obtain ⟨D', hD', g, hg, hgeq⟩ := c.dt_ext hA hB D ε hv
    obtain ⟨T, hT⟩ := c.img_ex (c.rep_pr (c.rep_cap c.one hg) (c.rep_id D'))
    have key : ∀ d : El (U.mem o) D, c.piV r 0 (A (ε d)) (Bf (ε d)) =
        c.tv (c.fib (c.fib T c.emp) d.1 = c.emp) := fun d => by
      refine congrArg c.tv (propext ⟨fun H => U.ext o _ _ fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun H a ha => ?_⟩)
      · refine absurd' ?_
        jobtain ⟨q, e⟩ := (hT _).1 ((c.mem_fib T c.emp _).1 ((c.mem_fib _ d.1 a).1 ha))
        obtain ⟨q1, hq⟩ := q
        have e : c.pr c.emp (c.pr d.1 a) = c.pr (c.cap (g ⟨q1, hq⟩) c.one) q1 := e
        obtain ⟨e1, e2⟩ := prU_inj o c.unb e
        subst e2
        jobtain ⟨d', a', ha', eq⟩ := (hD' _).1 hq
        obtain ⟨e3, e4⟩ := prU_inj o c.unb eq
        have ed : d = d' := Subtype.ext e3
        subst ed
        subst e4
        have hm : U.mem o c.emp (c.cap (g ⟨c.pr d.1 a, hq⟩) c.one) :=
          (c.mem_cap _ _ _).2 ⟨(hgeq d a hq ha').symm ▸ H a ha', (c.mem_one _).2 rfl⟩
        rw [← e1] at hm
        exact c.mem_emp _ hm
      · exact absurd' (c.mem_emp _ ha)
      · jcases Truth.em (U.mem o c.emp (Bf (ε d) a)) with h | h
        · exact h
        · refine absurd' ?_
          have hq : U.mem o (c.pr d.1 a) D' := (hD' _).2 (ret ⟨d, a, ha, rfl⟩)
          have e0 : c.cap (g ⟨c.pr d.1 a, hq⟩) c.one = c.emp := U.ext o _ _ fun x =>
            ⟨fun hx => by
              obtain ⟨hx1, hx2⟩ := (c.mem_cap _ _ _).1 hx
              rw [(c.mem_one x).1 hx2, hgeq d a hq ha] at hx1
              exact absurd' (h hx1), fun hx => absurd' (c.mem_emp _ hx)⟩
          have hm : U.mem o a (c.fib (c.fib T c.emp) d.1) :=
            (c.mem_fib _ d.1 a).2 ((c.mem_fib T c.emp _).2 ((hT _).2 (ret ⟨⟨c.pr d.1 a, hq⟩, by
              show c.pr c.emp (c.pr d.1 a) = c.pr (c.cap (g ⟨c.pr d.1 a, hq⟩) c.one) (c.pr d.1 a)
              rw [e0]⟩)))
          rw [H] at hm
          exact c.mem_emp _ hm
    have e : (fun d => c.piV r 0 (A (ε d)) (Bf (ε d))) =
        fun d : El (U.mem o) D => c.tv (c.fib (c.fib T c.emp) d.1 = c.emp) := funext key
    rw [e]
    exact c.rep_tv_eq (c.rep_fib _ (c.rep_id D)) (c.rep_const D c.emp)
  | succ l =>
    obtain ⟨D', R0, hD', hR0⟩ := c.sg_rel hA hB D ε hv
    obtain ⟨R, hR⟩ := c.fun_rel hP D D' R0
    have h1 : ∀ (d : El (U.mem o) D) a, U.mem o (c.pr d.1 a) D' ↔ U.mem o a (A (ε d)) := fun d a =>
      ⟨fun ha => by
        jobtain ⟨d', a', ha', e⟩ := (hD' _).1 ha
        obtain ⟨e1, e2⟩ := prU_inj o c.unb e
        have ed : d = d' := Subtype.ext e1
        subst ed
        rw [e2]
        exact ha', fun ha => (hD' _).2 (ret ⟨d, a, ha, rfl⟩)⟩
    have key : ∀ d : El (U.mem o) D, c.piV r (l + 1) (A (ε d)) (Bf (ε d)) =
        setOr o (fun f => P c.base r f ∧ U.mem o (c.pr d.1 f) R) c.emp := fun d =>
      setOr_congr o _ fun f => and_congr Iff.rfl ⟨fun hf =>
        (hR _).2 (ret ⟨d.1, f, d.2, (c.funOK_iff (h1 d) (hR0 d) f).2 hf, rfl⟩), fun hf => by
        have key : J (c.FunOK D' R0 d.1 f) := by
          jobtain ⟨d', f', _, hF, e⟩ := (hR _).1 hf
          obtain ⟨e1, e2⟩ := prU_inj o c.unb e
          rw [e1, e2]
          exact ret hF
        have key2 := map (fun hF => (c.funOK_iff (h1 d) (hR0 d) f).1 hF) key
        exact ⟨fun p hp => Truth.bind key2 fun k => k.1 p hp,
          fun a ha => Truth.bind key2 fun k => k.2.1 a ha,
          fun a z z' hz hz' => of_J (map (fun k => k.2.2 a z z' hz hz') key2)⟩⟩
    have e : (fun d => c.piV r (l + 1) (A (ε d)) (Bf (ε d))) =
        fun d : El (U.mem o) D => setOr o (fun f => P c.base r f ∧ U.mem o (c.pr d.1 f) R) c.emp := funext key
    rw [e]
    exact c.rep_cutfib r R (c.rep_id D)

end Constructive
