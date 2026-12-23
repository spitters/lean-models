/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Pi

/-!
# The fields of the quotients

`mkV (l+1) A q a` is the set of the members of `A` that lie in every set that contains `a` and is closed under
the relation of `q` on `A`. The quantifier over the closed sets is a quantifier over all of `U o`; under
`PowS o` it may be taken over one stage, and the class is a set.

* without `PowS`: `mk_sound`, `mk_rep` (they compare classes and need no existence).
* `cls_rel`: under `PowS`, the triples `((d, a), y)` with `y` in the class of `a` are a set, for a family of
  relations given by a set. `rel_fam`: the set of the relations, for families `A`, `q` with graphs.
* under `PowS`: `mk_iff`, `mk_self`, `mk_mem`, `lift_mk`, and the rules `dt_mk`, `dt_quot`; without `PowS`: the
  rule `dt_lift`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-! ## Tools -/

theorem sel_default {Q : U o → Prop} {d : U o} (h : ∀ x, Q x → (∀ x', Q x' → x' = x) → J False) :
    sel o Q d = d :=
  (U.the_spec o (SelP o Q d) (sel_ex o Q d) (sel_un o Q d)).2 h

/-- **Unique choice with the default `emp` is the application of a set of pairs**, if the values of the set `R` at
`k` are the elements of `Q`. -/
theorem TowerCore.sel_app {Q : U o → Prop} {R k : U o} (hQ : ∀ y, U.mem o (c.pr k y) R ↔ J (Q y)) :
    sel o Q c.emp = c.app R k := by
  jcases Truth.em (∃ x, Q x ∧ ∀ x', Q x' → x' = x) with h | hn
  · obtain ⟨x, hx, hu⟩ := h
    have e1 : sel o Q c.emp = x := sel_eq o hx hu
    have e2 : c.app R k = x :=
      c.app_of_fun (fun z' hz' => of_J (map (hu z') ((hQ z').1 hz'))) ((hQ x).2 (ret hx))
    rw [e1, e2]
  · have e1 : sel o Q c.emp = c.emp := sel_default fun x hx hu => hn ⟨x, hx, hu⟩
    have e2 : c.app R k = c.emp := by
      refine appU_emp o c.unb c.top fun ⟨z, hz⟩ => ?_
      exact of_J (map (fun hq => hn ⟨z, hq, fun x' hx' =>
        hz.2 x' ((val_iff o c.unb R k x').2 ((hQ x').2 (ret hx')))⟩) ((hQ z).1 ((val_iff o c.unb R k z).1 hz.1)))
    rw [e1, e2]

/-- The value of a graph. -/
theorem TowerCore.app_graph {D G : U o} {g : El (U.mem o) D → U o}
    (hG : ∀ p, U.mem o p G ↔ J (∃ d : El (U.mem o) D, p = c.pr d.1 (g d))) (d : El (U.mem o) D) :
    c.app G d.1 = g d :=
  c.app_of_fun (fun z' hz' => (c.graph_iff hG d z').1 hz') ((c.graph_iff hG d _).2 rfl)

include c in
/-- **The difference of two sets.** -/
theorem TowerCore.diff_ex (A Z : U o) : ∃ s : U o, ∀ z, U.mem o z s ↔ U.mem o z A ∧ (U.mem o z Z → J False) := by
  apply U.desc o fun z => U.mem o z A ∧ (U.mem o z Z → J False)
  jobtain ⟨v, hv⟩ := c.stages [A, Z]
  have hA := hv A (by simp)
  have hZ := hv Z (by simp)
  obtain ⟨s, hs⟩ := U.sep o v (.and (.mem 0 1) (.neg (.mem 0 2))) [A, Z] (all_cons hA (all_cons hZ all_nil))
  refine ret ⟨s, fun z => (hs z).trans ⟨fun ⟨_, h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨U.trans_stage o hA h1, ?_, ?_⟩⟩⟩
  · have h2 : SatR (U.stageLt o v) (U.mem o) Eq (.mem 0 2) (z :: [A, Z]) → J False := h2
    exact ⟨(SatR_mem_at (a := z) (b := A) rfl rfl).1 h1,
      fun hz => h2 ((SatR_mem_at (a := z) (b := Z) rfl rfl).2 hz)⟩
  · exact (SatR_mem_at (a := z) (b := A) rfl rfl).2 h1
  · show SatR (U.stageLt o v) (U.mem o) Eq (.mem 0 2) (z :: [A, Z]) → J False
    exact fun hz => h2 ((SatR_mem_at (a := z) (b := Z) rfl rfl).1 hz)

theorem TowerCore.rep_appV (l₂ : Nat) {D : U o} {f a : El (U.mem o) D → U o} (hf : c.Rep D f) (ha : c.Rep D a) :
    c.Rep D fun d => c.appV l₂ (f d) (a d) := by
  cases l₂ with
  | zero => exact c.rep_const D c.emp
  | succ l₂ => exact c.rep_app hf ha

/-! ## Without `PowS`: classes are compared -/

theorem TowerCore.mk_sound (l : Nat) (A q a b : U o) (ha : U.mem o a A) (hb : U.mem o b A)
    (hr : U.mem o c.emp (c.app (c.app q a) b)) : c.mkV (l + 1) A q a = c.mkV (l + 1) A q b :=
  setOr_congr o _ fun _ => and_congr Iff.rfl (forall_congr' fun _ =>
    ⟨fun H hZ hbZ => H hZ ((hZ a b ha hb hr).2 hbZ), fun H hZ haZ => H hZ ((hZ a b ha hb hr).1 haZ)⟩)

theorem TowerCore.mk_rep (l : Nat) (A q a y : U o) (_ : U.mem o a A) (hy : U.mem o y (c.mkV (l + 1) A q a)) :
    U.mem o y A ∧ c.mkV (l + 1) A q y = c.mkV (l + 1) A q a := by
  have hy' : c.InCls A q a y := setOr_sub o c.mem_emp y hy
  have key : ∀ Z, c.ClQ A q Z → U.mem o y Z → U.mem o a Z := fun Z hZ hyZ => by
    jcases Truth.em (U.mem o a Z) with h | h
    · exact h
    · obtain ⟨Zc, hZc⟩ := c.diff_ex A Z
      have hcl : c.ClQ A q Zc := fun x x' hx hx' hr =>
        ⟨fun h1 => (hZc _).2 ⟨hx', fun h2 => ((hZc _).1 h1).2 ((hZ x x' hx hx' hr).2 h2)⟩,
          fun h1 => (hZc _).2 ⟨hx, fun h2 => ((hZc _).1 h1).2 ((hZ x x' hx hx' hr).1 h2)⟩⟩
      have hyc := hy'.2 Zc hcl ((hZc _).2 ⟨by assumption, h⟩)
      exact absurd' (((hZc _).1 hyc).2 hyZ)
  exact ⟨hy'.1, setOr_congr o _ fun _ => and_congr Iff.rfl (forall_congr' fun Z => imp_congr_right fun hZ =>
    ⟨fun H haZ => H (hy'.2 Z hZ haZ), fun H hyZ => H (key Z hZ hyZ)⟩)⟩

/-! ## The classes as a set, under `PowS` -/

/-- `Z` is closed under the relation that the fibre of `EE` at `d` gives. -/
def TowerCore.ClE (EE d Z : U o) : Prop :=
  ∀ x y, U.mem o (c.pr d (c.pr x y)) EE → (U.mem o x Z ↔ U.mem o y Z)

/-- The formula of the classes, with the valuation `k, y, a, d, t, X, D', EE`. -/
def clsF : Form :=
  .and (F.kp 0 3 2) (.and (F.kp 4 0 1) (.and (.mem 0 5) (.and (F.inR 6 3 1)
    (.all (.imp (.all (.all (.imp (.ex (.and (F.kp 0 2 1) (F.inR 11 7 0))) (.iff (.mem 1 2) (.mem 0 2)))))
      (.imp (.mem 3 0) (.mem 2 0)))))))

theorem TowerCore.sat_clsF (v2 : HasUC.Val W) {X D' EE k y a d t : U o} (eD' : U.stageLt o v2 D')
    (eEE : U.stageLt o v2 EE) (ek : U.stageLt o v2 k) (ey : U.stageLt o v2 y) (ea : U.stageLt o v2 a)
    (ed : U.stageLt o v2 d) (et : U.stageLt o v2 t) :
    SatR (U.stageLt o v2) (U.mem o) Eq clsF (k :: y :: a :: d :: t :: [X, D', EE]) ↔
      k = c.pr d a ∧ t = c.pr k y ∧ U.mem o k X ∧ U.mem o (c.pr d y) D' ∧
        ∀ Z, U.stageLt o v2 Z → c.ClE EE d Z → U.mem o a Z → U.mem o y Z := by
  show SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 0 3 2) (k :: y :: a :: d :: t :: [X, D', EE]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 4 0 1) (k :: y :: a :: d :: t :: [X, D', EE]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (.mem 0 5) (k :: y :: a :: d :: t :: [X, D', EE]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 6 3 1) (k :: y :: a :: d :: t :: [X, D', EE]) ∧
    SatR (U.stageLt o v2) (U.mem o) Eq
      (.all (.imp (.all (.all (.imp (.ex (.and (F.kp 0 2 1) (F.inR 11 7 0))) (.iff (.mem 1 2) (.mem 0 2)))))
        (.imp (.mem 3 0) (.mem 2 0)))) (k :: y :: a :: d :: t :: [X, D', EE]) ↔ _
  rw [sat_prU o c.data v2 c.unb (x := k) (e := d) (y := a) rfl rfl rfl ek ed ea,
    sat_prU o c.data v2 c.unb (x := t) (e := k) (y := y) rfl rfl rfl et ek ey,
    SatR_mem_at (a := k) (b := X) rfl rfl,
    c.sat_inR v2 (f := D') (y := d) (z := y) rfl rfl rfl eD' ed ey, SatR_all]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun Z => imp_congr_right fun eZ => ?_))))
  rw [SatR_imp, SatR_imp, SatR_mem_at (a := a) (b := Z) rfl rfl, SatR_mem_at (a := y) (b := Z) rfl rfl]
  refine imp_congr ⟨fun H x' y' hm => ?_, fun H => ?_⟩ Iff.rfl
  · have em' : U.stageLt o v2 (c.pr x' y') :=
      (kp_st o (prU_spec o c.unb d (c.pr x' y')) (U.trans_stage o eEE hm)).2
    have ex' : U.stageLt o v2 x' := (kp_st o (prU_spec o c.unb x' y') em').1
    have ey' : U.stageLt o v2 y' := (kp_st o (prU_spec o c.unb x' y') em').2
    have H1 := (SatR_all _ _).1 ((SatR_all _ _).1 H x' ex') y' ey'
    have hp : SatR (U.stageLt o v2) (U.mem o) Eq (.ex (.and (F.kp 0 2 1) (F.inR 11 7 0)))
        (y' :: x' :: Z :: k :: y :: a :: d :: t :: [X, D', EE]) := by
      show J (∃ m, U.stageLt o v2 m ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 0 2 1)
            (m :: y' :: x' :: Z :: k :: y :: a :: d :: t :: [X, D', EE]) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 11 7 0)
            (m :: y' :: x' :: Z :: k :: y :: a :: d :: t :: [X, D', EE])))
      exact ret ⟨c.pr x' y', em',
        (sat_prU o c.data v2 c.unb (x := c.pr x' y') (e := x') (y := y') rfl rfl rfl em' ex' ey').2 rfl,
        (c.sat_inR v2 (f := EE) (y := d) (z := c.pr x' y') rfl rfl rfl eEE ed em').2 hm⟩
    have H2 := (SatR_imp _ _ _).1 H1 hp
    rw [SatR_iff, SatR_mem_at (a := x') (b := Z) rfl rfl, SatR_mem_at (a := y') (b := Z) rfl rfl] at H2
    exact H2
  · refine (SatR_all _ _).2 fun x' ex' => (SatR_all _ _).2 fun y' ey' => (SatR_imp _ _ _).2 fun hm => ?_
    have hm : J (∃ m, U.stageLt o v2 m ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 0 2 1)
            (m :: y' :: x' :: Z :: k :: y :: a :: d :: t :: [X, D', EE]) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 11 7 0)
            (m :: y' :: x' :: Z :: k :: y :: a :: d :: t :: [X, D', EE]))) := hm
    have hm' : J (U.mem o (c.pr d (c.pr x' y')) EE) := by
      jobtain ⟨m, em', h1, h2⟩ := hm
      have e := (sat_prU o c.data v2 c.unb (x := m) (e := x') (y := y') rfl rfl rfl em' ex' ey').1 h1
      have h3 := (c.sat_inR v2 (f := EE) (y := d) (z := m) rfl rfl rfl eEE ed em').1 h2
      rw [e] at h3
      exact ret h3
    rw [SatR_iff, SatR_mem_at (a := x') (b := Z) rfl rfl, SatR_mem_at (a := y') (b := Z) rfl rfl]
    exact H x' y' (of_J hm')

/-- **Under `PowS`, the classes are a set.** -/
theorem TowerCore.cls_rel (hP : PowS o) (X D' EE : U o) :
    ∃ CL : U o, ∀ t, U.mem o t CL ↔ J (∃ d a y, U.mem o (c.pr d a) X ∧ U.mem o (c.pr d y) D' ∧
      (∀ Z, c.ClE EE d Z → U.mem o a Z → U.mem o y Z) ∧ t = c.pr (c.pr d a) y) := by
  apply U.desc o fun t => J (∃ d a y, U.mem o (c.pr d a) X ∧ U.mem o (c.pr d y) D' ∧
      (∀ Z, c.ClE EE d Z → U.mem o a Z → U.mem o y Z) ∧ t = c.pr (c.pr d a) y)
  jobtain ⟨w, hw⟩ := c.stages [X, D', EE]
  obtain ⟨Vw, hVw⟩ := U.sep o w (.eq 0 0) [] all_nil
  have hV : ∀ z, U.mem o z Vw ↔ U.stageLt o w z := fun z =>
    (hVw z).trans ⟨fun h => h.1, fun h => ⟨h, (SatR_eq_at (a := z) (b := z) rfl rfl).2 rfl⟩⟩
  jobtain ⟨w', hw'⟩ := hP w
  jobtain ⟨v, hv1, hv2, _⟩ := o.val.exists_max w' w
  jobtain ⟨v1, h1⟩ := c.unb v
  jobtain ⟨v2, h2⟩ := c.unb v1
  have up : ∀ {x : U o}, U.stageLt o v x → U.stageLt o v2 x := fun hx => st_lt h2 (st_lt h1 hx)
  have upw : ∀ {x : U o}, U.stageLt o w x → U.stageLt o v x := fun hx => U.stageLt_mono o hv2 hx
  have hX : U.stageLt o w X := hw X (by simp)
  have hD' : U.stageLt o w D' := hw D' (by simp)
  have hEE : U.stageLt o w EE := hw EE (by simp)
  obtain ⟨CL, hCL⟩ := U.sep o v2 (.ex (.ex (.ex (.ex clsF)))) [X, D', EE]
    (all_cons (up (upw hX)) (all_cons (up (upw hD')) (all_cons (up (upw hEE)) all_nil)))
  refine ret ⟨CL, fun t => (hCL t).trans ⟨fun ⟨et, h⟩ => ?_, fun h => ?_⟩⟩
  · have h : J (∃ d, U.stageLt o v2 d ∧ J (∃ a, U.stageLt o v2 a ∧ J (∃ y, U.stageLt o v2 y ∧
        J (∃ k, U.stageLt o v2 k ∧
          SatR (U.stageLt o v2) (U.mem o) Eq clsF (k :: y :: a :: d :: t :: [X, D', EE]))))) := h
    jobtain ⟨d, ed, h⟩ := h
    jobtain ⟨a, ea, h⟩ := h
    jobtain ⟨y, ey, h⟩ := h
    jobtain ⟨k, ek, h⟩ := h
    obtain ⟨e1, e2, hkX, hDy, HZ⟩ := (c.sat_clsF v2 (up (upw hD')) (up (upw hEE)) ek ey ea ed et).1 h
    subst e1
    have eaw : U.stageLt o w a := (kp_st o (prU_spec o c.unb d a) (U.trans_stage o hX hkX)).2
    refine ret ⟨d, a, y, hkX, hDy, fun Z hZ haZ => ?_, e2⟩
    have hZ' : U.stageLt o v2 (c.cap Z Vw) :=
      up (U.stageLt_mono o hv1 (hw' _ fun z hz => (hV z).1 ((c.mem_cap _ _ z).1 hz).2))
    have hcl : c.ClE EE d (c.cap Z Vw) := fun x x' hm => by
      have em' := (kp_st o (prU_spec o c.unb d (c.pr x x')) (U.trans_stage o hEE hm)).2
      have ex := (kp_st o (prU_spec o c.unb x x') em').1
      have ex' := (kp_st o (prU_spec o c.unb x x') em').2
      exact ⟨fun hx => (c.mem_cap _ _ _).2 ⟨(hZ x x' hm).1 ((c.mem_cap _ _ _).1 hx).1, (hV _).2 ex'⟩,
        fun hx => (c.mem_cap _ _ _).2 ⟨(hZ x x' hm).2 ((c.mem_cap _ _ _).1 hx).1, (hV _).2 ex⟩⟩
    exact ((c.mem_cap _ _ _).1 (HZ _ hZ' hcl ((c.mem_cap _ _ _).2 ⟨haZ, (hV _).2 eaw⟩))).1
  · jobtain ⟨d, a, y, hkX, hDy, HZ, e⟩ := h
    have ekw : U.stageLt o w (c.pr d a) := U.trans_stage o hX hkX
    have edw : U.stageLt o w d := (kp_st o (prU_spec o c.unb d a) ekw).1
    have eaw : U.stageLt o w a := (kp_st o (prU_spec o c.unb d a) ekw).2
    have eyw : U.stageLt o w y := (kp_st o (prU_spec o c.unb d y) (U.trans_stage o hD' hDy)).2
    have et : U.stageLt o v2 t := by
      rw [e]
      exact c.pr_st h1 h2 (upw ekw) (upw eyw)
    refine ⟨et, ?_⟩
    show J (∃ d, U.stageLt o v2 d ∧ J (∃ a, U.stageLt o v2 a ∧ J (∃ y, U.stageLt o v2 y ∧
        J (∃ k, U.stageLt o v2 k ∧
          SatR (U.stageLt o v2) (U.mem o) Eq clsF (k :: y :: a :: d :: t :: [X, D', EE])))))
    exact ret ⟨d, up (upw edw), ret ⟨a, up (upw eaw), ret ⟨y, up (upw eyw), ret ⟨c.pr d a, up (upw ekw),
      (c.sat_clsF v2 (up (upw hD')) (up (upw hEE)) (up (upw ekw)) (up (upw eyw)) (up (upw eaw))
        (up (upw edw)) et).2 ⟨rfl, e, hkX, hDy, fun Z _ => HZ Z⟩⟩⟩⟩⟩

instance (q x y : U o) : Closed (c.RelQ q x y) := inferInstanceAs (Closed (U.mem o c.emp (c.app (c.app q x) y)))

/-- **The relations of a family, as one set**: for families `A`, `q` with graphs, the set of the pairs `(d, a)`
with `a` in `A d`, and the set of the triples `(d, (x, y))` with `x`, `y` in `A d` related by `q d`. -/
theorem TowerCore.rel_fam {D : U o} {A q : El (U.mem o) D → U o} (hA : c.Rep D A) (hq : c.Rep D q) :
    ∃ D' EE : U o, (∀ (d : El (U.mem o) D) a, U.mem o (c.pr d.1 a) D' ↔ U.mem o a (A d)) ∧
      ∀ (d : El (U.mem o) D) x y, U.mem o (c.pr d.1 (c.pr x y)) EE ↔
        (U.mem o x (A d) ∧ U.mem o y (A d) ∧ c.RelQ (q d) x y) := by
  obtain ⟨D', hD'⟩ := c.sig_ex hA
  have h1 : ∀ (d : El (U.mem o) D) a, U.mem o (c.pr d.1 a) D' ↔ U.mem o a (A d) := fun d a =>
    ⟨fun ha => by
      jobtain ⟨d', a', ha', e⟩ := (hD' _).1 ha
      obtain ⟨e1, e2⟩ := prU_inj o c.unb e
      have ed : d = d' := Subtype.ext e1
      subst ed
      rw [e2]
      exact ha', fun ha => (hD' _).2 (ret ⟨d, a, ha, rfl⟩)⟩
  obtain ⟨GA, hGA⟩ := hA
  obtain ⟨Gq, hGq⟩ := hq
  obtain ⟨D2, hD2⟩ := c.sig_ex (c.rep_app (c.rep_const D' GA) (c.rep_fst (c.rep_id D')))
  obtain ⟨T, hT⟩ := c.img_ex (c.rep_pr
    (c.rep_cap c.one (c.rep_app (c.rep_app (c.rep_app (c.rep_const D2 Gq)
      (c.rep_fst (c.rep_fst (c.rep_id D2)))) (c.rep_snd (c.rep_fst (c.rep_id D2)))) (c.rep_snd (c.rep_id D2))))
    (c.rep_pr (c.rep_fst (c.rep_fst (c.rep_id D2)))
      (c.rep_pr (c.rep_snd (c.rep_fst (c.rep_id D2))) (c.rep_snd (c.rep_id D2)))))
  refine ⟨D', c.fib T c.one, h1, fun d x y =>
    (c.mem_fib T c.one _).trans ((hT _).trans ⟨fun h => ?_, fun h => ?_⟩)⟩
  · jobtain ⟨t, e⟩ := h
    obtain ⟨t1, ht⟩ := t
    jobtain ⟨p, y', hy', et⟩ := (hD2 _).1 ht
    obtain ⟨p1, hp⟩ := p
    jobtain ⟨d', a', ha', ep⟩ := (hD' _).1 hp
    subst ep
    have et : t1 = c.pr (c.pr d'.1 a') y' := et
    subst et
    have hyA : U.mem o y' (c.app GA (fstU o c.unb (c.pr d'.1 a'))) := hy'
    have e' : c.pr c.one (c.pr d.1 (c.pr x y)) = c.pr (c.cap (c.app (c.app (c.app Gq
        (fstU o c.unb (fstU o c.unb (c.pr (c.pr d'.1 a') y'))))
        (sndU o c.unb (fstU o c.unb (c.pr (c.pr d'.1 a') y'))))
        (sndU o c.unb (c.pr (c.pr d'.1 a') y'))) c.one)
        (c.pr (fstU o c.unb (fstU o c.unb (c.pr (c.pr d'.1 a') y')))
          (c.pr (sndU o c.unb (fstU o c.unb (c.pr (c.pr d'.1 a') y')))
            (sndU o c.unb (c.pr (c.pr d'.1 a') y')))) := e
    simp only [fstU_pr, sndU_pr] at e' hyA
    obtain ⟨e1, e2⟩ := prU_inj o c.unb e'
    obtain ⟨e3, e4⟩ := prU_inj o c.unb e2
    obtain ⟨e5, e6⟩ := prU_inj o c.unb e4
    have ed : d = d' := Subtype.ext e3
    subst ed
    subst e5
    subst e6
    rw [c.app_graph hGA d] at hyA
    rw [c.app_graph hGq d] at e1
    have hm : U.mem o c.emp (c.cap (c.app (c.app (q d) x) y) c.one) := by
      rw [← e1]
      exact (c.mem_one _).2 rfl
    exact ⟨ha', hyA, ((c.mem_cap _ _ _).1 hm).1⟩
  · obtain ⟨hx, hy, hr⟩ := h
    have hp : U.mem o (c.pr d.1 x) D' := (h1 d x).2 hx
    have ht : U.mem o (c.pr (c.pr d.1 x) y) D2 := (hD2 _).2 (ret ⟨⟨_, hp⟩, y, by
      show U.mem o y (c.app GA (fstU o c.unb (c.pr d.1 x)))
      rw [fstU_pr, c.app_graph hGA d]
      exact hy, rfl⟩)
    refine ret ⟨⟨_, ht⟩, ?_⟩
    show c.pr c.one (c.pr d.1 (c.pr x y)) = c.pr (c.cap (c.app (c.app (c.app Gq
        (fstU o c.unb (fstU o c.unb (c.pr (c.pr d.1 x) y))))
        (sndU o c.unb (fstU o c.unb (c.pr (c.pr d.1 x) y))))
        (sndU o c.unb (c.pr (c.pr d.1 x) y))) c.one)
        (c.pr (fstU o c.unb (fstU o c.unb (c.pr (c.pr d.1 x) y)))
          (c.pr (sndU o c.unb (fstU o c.unb (c.pr (c.pr d.1 x) y)))
            (sndU o c.unb (c.pr (c.pr d.1 x) y))))
    simp only [fstU_pr, sndU_pr]
    rw [c.app_graph hGq d]
    have e0 : c.cap (c.app (c.app (q d) x) y) c.one = c.one := U.ext o _ _ fun z =>
      ⟨fun hz => ((c.mem_cap _ _ _).1 hz).2, fun hz => (c.mem_cap _ _ _).2 ⟨by
        rw [(c.mem_one z).1 hz]
        exact hr, hz⟩⟩
    rw [e0]

/-- **The classes of a family are the fibres of one set.** -/
theorem TowerCore.mk_fam (hP : PowS o) (l : Nat) {D : U o} {A q : El (U.mem o) D → U o} (hA : c.Rep D A)
    (hq : c.Rep D q) (X : U o) :
    ∃ CL : U o, ∀ (d : El (U.mem o) D) (a : U o), U.mem o (c.pr d.1 a) X →
      (∀ y, U.mem o y (c.mkV (l + 1) (A d) (q d) a) ↔ c.InCls (A d) (q d) a y) ∧
        c.mkV (l + 1) (A d) (q d) a = c.fib CL (c.pr d.1 a) := by
  obtain ⟨D', EE, h1, h2⟩ := c.rel_fam hA hq
  obtain ⟨CL, hCL⟩ := c.cls_rel hP X D' EE
  refine ⟨CL, fun d a hX => ?_⟩
  have key : ∀ y, U.mem o y (c.fib CL (c.pr d.1 a)) ↔ c.InCls (A d) (q d) a y := fun y =>
    (c.mem_fib CL _ y).trans ((hCL _).trans ⟨fun h => by
      jobtain ⟨d', a', y', _, hDy, HZ, e⟩ := h
      obtain ⟨e1, e2⟩ := prU_inj o c.unb e
      obtain ⟨e3, e4⟩ := prU_inj o c.unb e1
      subst e3
      subst e4
      subst e2
      exact ⟨(h1 d y).1 hDy, fun Z hZ => HZ Z fun x x' hm =>
        hZ x x' ((h2 d x x').1 hm).1 ((h2 d x x').1 hm).2.1 ((h2 d x x').1 hm).2.2⟩, fun ⟨hy, H⟩ =>
      ret ⟨d.1, a, y, hX, (h1 d y).2 hy,
        fun Z hZ => H Z fun x x' hx hx' hr => hZ x x' ((h2 d x x').2 ⟨hx, hx', hr⟩), rfl⟩⟩)
  have hm : ∀ y, U.mem o y (c.mkV (l + 1) (A d) (q d) a) ↔ c.InCls (A d) (q d) a y :=
    mem_setOr o (ret ⟨_, key⟩)
  exact ⟨hm, U.ext o _ _ fun y => (hm y).trans (key y).symm⟩

/-- **Under `PowS`, the class of `a` is the set of the members of `A` in every closed set that contains `a`.** -/
theorem TowerCore.mk_iff (hP : PowS o) (l : Nat) (A q a y : U o) :
    U.mem o y (c.mkV (l + 1) A q a) ↔ c.InCls A q a y := by
  obtain ⟨X, hX⟩ := c.img_ex (c.rep_const c.one (c.pr c.emp a))
  obtain ⟨CL, hCL⟩ := c.mk_fam hP l (c.rep_const c.one A) (c.rep_const c.one q) X
  exact (hCL ⟨c.emp, (c.mem_one _).2 rfl⟩ a ((hX _).2 (ret ⟨⟨c.emp, (c.mem_one _).2 rfl⟩, rfl⟩))).1 y

theorem TowerCore.mk_self (hP : PowS o) (l : Nat) (A q a : U o) (ha : U.mem o a A) :
    U.mem o a (c.mkV (l + 1) A q a) :=
  (c.mk_iff hP l A q a a).2 ⟨ha, fun _ _ h => h⟩

theorem TowerCore.mk_mem (hP : PowS o) (r : RSh) (l : Nat) (A q a : U o) (ha : U.mem o a A)
    (hPr : P c.base r (c.mkV (l + 1) A q a)) : U.mem o (c.mkV (l + 1) A q a) (c.quotV r (l + 1) A q) := by
  obtain ⟨X, hX⟩ := c.img_ex (c.rep_pr (c.rep_const A c.emp) (c.rep_id A))
  obtain ⟨CL, hCL⟩ := c.mk_fam hP l (c.rep_const c.one A) (c.rep_const c.one q) X
  obtain ⟨I, hI⟩ := c.img_ex (c.rep_fib CL (c.rep_pr (c.rep_const A c.emp) (c.rep_id A)))
  have hmk : ∀ a' : El (U.mem o) A, c.mkV (l + 1) A q a'.1 = c.fib CL (c.pr c.emp a'.1) := fun a' =>
    (hCL ⟨c.emp, (c.mem_one _).2 rfl⟩ a'.1 ((hX _).2 (ret ⟨a', rfl⟩))).2
  refine (c.mem_cut r (ret ⟨I, fun x => (hI x).trans (J_congr ⟨fun ⟨a', e⟩ => ⟨a'.1, a'.2, ?_⟩,
    fun ⟨a', ha', e⟩ => ⟨⟨a', ha'⟩, ?_⟩⟩)⟩) _).2 ⟨hPr, ret ⟨a, ha, rfl⟩⟩
  · rw [hmk a']
    exact e
  · rw [e, hmk ⟨a', ha'⟩]

theorem TowerCore.lift_mk (hP : PowS o) (l l₂ : Nat) (A q f a : U o)
    (H : ∀ a b, U.mem o a A → U.mem o b A → U.mem o c.emp (c.app (c.app q a) b) →
      c.appV l₂ f a = c.appV l₂ f b) (ha : U.mem o a A) :
    c.liftV (l + 1) l₂ f (c.mkV (l + 1) A q a) = c.appV l₂ f a := by
  obtain ⟨T, hT⟩ := c.img_ex (c.rep_pr (c.rep_appV l₂ (c.rep_const A f) (c.rep_id A)) (c.rep_id A))
  have hZ : ∀ z, U.mem o z (c.fib T (c.appV l₂ f a)) ↔ U.mem o z A ∧ c.appV l₂ f z = c.appV l₂ f a :=
    fun z => (c.mem_fib T _ z).trans ((hT _).trans ⟨fun h => by
      jobtain ⟨z', e⟩ := h
      obtain ⟨e1, e2⟩ := prU_inj o c.unb e
      subst e2
      exact ⟨z'.2, e1.symm⟩, fun ⟨hz, e⟩ => ret ⟨⟨z, hz⟩, by rw [e]⟩⟩)
  have hcl : c.ClQ A q (c.fib T (c.appV l₂ f a)) := fun x y hx hy hr =>
    ⟨fun h => (hZ y).2 ⟨hy, (H x y hx hy hr).symm.trans ((hZ x).1 h).2⟩,
      fun h => (hZ x).2 ⟨hx, (H x y hx hy hr).trans ((hZ y).1 h).2⟩⟩
  refine sel_eq o (Q := fun y => ∃ a', U.mem o a' (c.mkV (l + 1) A q a) ∧ y = c.appV l₂ f a')
    ⟨a, c.mk_self hP l A q a ha, rfl⟩ fun y' ⟨a', ha', e⟩ => ?_
  have hin : c.InCls A q a a' := (c.mk_iff hP l A q a a').1 ha'
  rw [e]
  exact ((hZ a').1 (hin.2 _ hcl ((hZ a).2 ⟨ha, rfl⟩))).2

/-! ## The rules of definability -/

theorem TowerCore.dt_mk (hP : PowS o) (l : Nat) {E : Type u} {V : (E → U o) → Prop} {A q a : E → U o}
    (hA : c.DT V A) (hq : c.DT V q) (ha : c.DT V a) : c.DT V fun e => c.mkV l (A e) (q e) (a e) := by
  cases l with
  | zero => exact ha
  | succ l =>
    intro D ε hv
    obtain ⟨X, hX⟩ := c.img_ex (c.rep_pr (c.rep_id D) (ha D ε hv))
    obtain ⟨CL, hCL⟩ := c.mk_fam hP l (hA D ε hv) (hq D ε hv) X
    have e : (fun d => c.mkV (l + 1) (A (ε d)) (q (ε d)) (a (ε d))) =
        fun d : El (U.mem o) D => c.fib CL (c.pr d.1 (a (ε d))) :=
      funext fun d => (hCL d _ ((hX _).2 (ret ⟨d, rfl⟩))).2
    rw [e]
    exact c.rep_fib CL (c.rep_pr (c.rep_id D) (ha D ε hv))

theorem TowerCore.dt_quot (hP : PowS o) (r : RSh) (l : Nat) {E : Type u} {V : (E → U o) → Prop}
    {A q : E → U o} (hA : c.DT V A) (hq : c.DT V q) : c.DT V fun e => c.quotV r l (A e) (q e) := by
  cases l with
  | zero => exact hA
  | succ l =>
    intro D ε hv
    obtain ⟨D', hD'⟩ := c.sig_ex (hA D ε hv)
    obtain ⟨CL, hCL⟩ := c.mk_fam hP l (hA D ε hv) (hq D ε hv) D'
    obtain ⟨R, hR⟩ := c.img_ex (c.rep_pr (c.rep_fst (c.rep_id D')) (c.rep_fib CL (c.rep_id D')))
    have key : ∀ d : El (U.mem o) D, c.quotV r (l + 1) (A (ε d)) (q (ε d)) =
        setOr o (fun x => P c.base r x ∧ U.mem o (c.pr d.1 x) R) c.emp := fun d =>
      setOr_congr o _ fun x => and_congr Iff.rfl ⟨fun h => by
        jobtain ⟨a, ha, e⟩ := h
        have hq' : U.mem o (c.pr d.1 a) D' := (hD' _).2 (ret ⟨d, a, ha, rfl⟩)
        refine (hR _).2 (ret ⟨⟨c.pr d.1 a, hq'⟩, ?_⟩)
        show c.pr d.1 x = c.pr (fstU o c.unb (c.pr d.1 a)) (c.fib CL (c.pr d.1 a))
        rw [fstU_pr, e, (hCL d a hq').2], fun h => by
        jobtain ⟨p, e⟩ := (hR _).1 h
        obtain ⟨p1, hp⟩ := p
        jobtain ⟨d', a, ha, ep⟩ := (hD' _).1 hp
        subst ep
        have e : c.pr d.1 x = c.pr (fstU o c.unb (c.pr d'.1 a)) (c.fib CL (c.pr d'.1 a)) := e
        rw [fstU_pr] at e
        obtain ⟨e1, e2⟩ := prU_inj o c.unb e
        have ed : d = d' := Subtype.ext e1
        subst ed
        exact ret ⟨a, ha, by rw [e2, (hCL d a hp).2]⟩⟩
    have e : (fun d => c.quotV r (l + 1) (A (ε d)) (q (ε d))) =
        fun d : El (U.mem o) D => setOr o (fun x => P c.base r x ∧ U.mem o (c.pr d.1 x) R) c.emp := funext key
    rw [e]
    exact c.rep_cutfib r R (c.rep_id D)

theorem TowerCore.dt_lift (l l₂ : Nat) {E : Type u} {V : (E → U o) → Prop} {f q : E → U o}
    (hf : c.DT V f) (hq : c.DT V q) : c.DT V fun e => c.liftV l l₂ (f e) (q e) := by
  cases l with
  | zero => exact c.dt_app l₂ hf hq
  | succ l =>
    intro D ε hv
    obtain ⟨S, hS⟩ := c.sig_ex (hq D ε hv)
    obtain ⟨Gf, hGf⟩ := hf D ε hv
    obtain ⟨L, hL⟩ := c.img_ex (c.rep_pr (c.rep_fst (c.rep_id S))
      (c.rep_appV l₂ (c.rep_app (c.rep_const S Gf) (c.rep_fst (c.rep_id S))) (c.rep_snd (c.rep_id S))))
    have key : ∀ d : El (U.mem o) D, c.liftV (l + 1) l₂ (f (ε d)) (q (ε d)) = c.app L d.1 := fun d =>
      c.sel_app fun y => (hL _).trans ⟨fun h => by
        jobtain ⟨p, e⟩ := h
        obtain ⟨p1, hp⟩ := p
        jobtain ⟨d', a, ha, ep⟩ := (hS _).1 hp
        subst ep
        have e : c.pr d.1 y = c.pr (fstU o c.unb (c.pr d'.1 a))
          (c.appV l₂ (c.app Gf (fstU o c.unb (c.pr d'.1 a))) (sndU o c.unb (c.pr d'.1 a))) := e
        rw [fstU_pr, sndU_pr] at e
        obtain ⟨e1, e2⟩ := prU_inj o c.unb e
        have ed : d = d' := Subtype.ext e1
        subst ed
        rw [c.app_graph hGf d] at e2
        exact ret ⟨a, ha, e2⟩, fun h => by
        jobtain ⟨a, ha, e⟩ := h
        have hp : U.mem o (c.pr d.1 a) S := (hS _).2 (ret ⟨d, a, ha, rfl⟩)
        refine ret ⟨⟨c.pr d.1 a, hp⟩, ?_⟩
        show c.pr d.1 y = c.pr (fstU o c.unb (c.pr d.1 a))
          (c.appV l₂ (c.app Gf (fstU o c.unb (c.pr d.1 a))) (sndU o c.unb (c.pr d.1 a)))
        rw [fstU_pr, sndU_pr, c.app_graph hGf d, e]⟩
    have e : (fun d => c.liftV (l + 1) l₂ (f (ε d)) (q (ε d))) = fun d : El (U.mem o) D => c.app L d.1 :=
      funext key
    rw [e]
    exact c.rep_app (c.rep_const D L) (c.rep_id D)

end Constructive
