/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Separation

/-!
# Operations on graphs

The sets that the rules of definability of the formers need, each by one separation at a stage:

* `img_ex`: the image of a family with a graph. `sig_ex`: the set of the pairs `(d, a)` with `a` in `A d`.
  `un_ex`: the union of two sets.
* `fib R d`: the fibre `{p | (d, p) ∈ R}`; `cap x C`: the intersection. `rep_fib`, `rep_cap`: they are
  operations on graphs.
* `rep_cutfib`: **the family of the fibres of a set, each cut by `P r`, has a graph.** The cut is not a formula
  of the stages; the cut of the set of all second components (`cut_any`) is a parameter.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-- The formula "`z` is the set of the `w` with `φ`", where `φ` is read at the sets of the stage only. -/
theorem sat_set' (v0 : HasUC.Val W) {v : List (U o)} {i : Nat} {z s : U o} {φ : Form} {Q : U o → Prop}
    (hi : v[i]? = some z) (ez : U.stageLt o v0 z)
    (hφ : ∀ w, U.stageLt o v0 w → (SatR (U.stageLt o v0) (U.mem o) Eq φ (w :: v) ↔ Q w))
    (hQ : ∀ w, Q w → U.stageLt o v0 w) (hs : ∀ w, U.mem o w s ↔ Q w) :
    SatR (U.stageLt o v0) (U.mem o) Eq (.all (.iff (.mem 0 (i + 1)) φ)) v ↔ z = s := by
  have h0 : SatR (U.stageLt o v0) (U.mem o) Eq (.all (.iff (.mem 0 (i + 1)) φ)) v ↔
      ∀ w, U.stageLt o v0 w → (U.mem o w z ↔ Q w) := by
    refine (SatR_all _ _).trans (forall_congr' fun w => imp_congr_right fun ew => ?_)
    rw [SatR_iff, SatR_mem_at (look_z w v) (look_s w hi), hφ w ew]
  refine h0.trans ⟨fun H => U.ext o _ _ fun w =>
    ⟨fun hz => (hs w).2 ((H w (U.trans_stage o ez hz)).1 hz),
      fun hz => (H w (hQ w ((hs w).1 hz))).2 ((hs w).1 hz)⟩, fun e w _ => by rw [e]; exact hs w⟩

/-! ## Image, pairs over a family, union -/

/-- **The image of a family with a graph is a set.** -/
theorem TowerCore.img_ex {D : U o} {g : El (U.mem o) D → U o} (hg : c.Rep D g) :
    ∃ I : U o, ∀ y, U.mem o y I ↔ J (∃ d, y = g d) := by
  obtain ⟨G, hG⟩ := hg
  apply U.desc o fun y => J (∃ d, y = g d)
  jobtain ⟨v, hv⟩ := c.stages [G]
  have hGv := hv G (by simp)
  obtain ⟨I, hI⟩ := U.sep o v (.ex (F.inR 2 0 1)) [G] (all_cons hGv all_nil)
  refine ret ⟨I, fun y => (hI y).trans ⟨fun ⟨ey, h⟩ => ?_, fun h => ?_⟩⟩
  · have h : J (∃ x, U.stageLt o v x ∧ SatR (U.stageLt o v) (U.mem o) Eq (F.inR 2 0 1) (x :: y :: [G])) := h
    jobtain ⟨x, ex, hx⟩ := h
    have hm := (c.sat_inR v (f := G) (y := x) (z := y) rfl rfl rfl hGv ex ey).1 hx
    jobtain ⟨d, e⟩ := (hG _).1 hm
    exact ret ⟨d, (prU_inj o c.unb e).2⟩
  · jobtain ⟨d, e⟩ := h
    have hd := c.graph_st hG hGv d
    have ey : U.stageLt o v y := e ▸ hd.2
    refine ⟨ey, ?_⟩
    show J (∃ x, U.stageLt o v x ∧ SatR (U.stageLt o v) (U.mem o) Eq (F.inR 2 0 1) (x :: y :: [G]))
    exact ret ⟨d.1, hd.1, (c.sat_inR v (f := G) (y := d.1) (z := y) rfl rfl rfl hGv hd.1 ey).2
      ((hG _).2 (ret ⟨d, by rw [e]⟩))⟩

/-- **The pairs `(d, a)` with `a` in `A d` are a set**, for a family `A` with a graph. -/
theorem TowerCore.sig_ex {D : U o} {A : El (U.mem o) D → U o} (hA : c.Rep D A) :
    ∃ S : U o, ∀ p, U.mem o p S ↔ J (∃ d : El (U.mem o) D, ∃ a, U.mem o a (A d) ∧ p = c.pr d.1 a) := by
  obtain ⟨G, hG⟩ := hA
  apply U.desc o fun p => J (∃ d : El (U.mem o) D, ∃ a, U.mem o a (A d) ∧ p = c.pr d.1 a)
  jobtain ⟨v, hv⟩ := c.stages [G]
  jobtain ⟨v1, h1⟩ := c.unb v
  jobtain ⟨v2, h2⟩ := c.unb v1
  have hGv := hv G (by simp)
  have up : ∀ {x : U o}, U.stageLt o v x → U.stageLt o v2 x := fun hx => st_lt h2 (st_lt h1 hx)
  obtain ⟨S, hS⟩ := U.sep o v2 (.ex (.ex (.ex (.and (F.inR 4 2 1) (.and (.mem 0 1) (F.kp 3 2 0)))))) [G]
    (all_cons (up hGv) all_nil)
  refine ret ⟨S, fun p => (hS p).trans ⟨fun ⟨ep, h⟩ => ?_, fun h => ?_⟩⟩
  · have h : J (∃ d, U.stageLt o v2 d ∧ J (∃ y, U.stageLt o v2 y ∧ J (∃ a, U.stageLt o v2 a ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 4 2 1) (a :: y :: d :: p :: [G]) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (.mem 0 1) (a :: y :: d :: p :: [G]) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 3 2 0) (a :: y :: d :: p :: [G]))))) := h
    jobtain ⟨d, ed, h⟩ := h
    jobtain ⟨y, ey, h⟩ := h
    jobtain ⟨a, ea, h1', h2', h3'⟩ := h
    have hm := (c.sat_inR v2 (f := G) (y := d) (z := y) rfl rfl rfl (up hGv) ed ey).1 h1'
    jobtain ⟨d', e⟩ := (hG _).1 hm
    obtain ⟨e1, e2⟩ := prU_inj o c.unb e
    have ha : U.mem o a y := (SatR_mem_at (a := a) (b := y) rfl rfl).1 h2'
    have ep' : p = c.pr d a :=
      (sat_prU o c.data v2 c.unb (x := p) (e := d) (y := a) rfl rfl rfl ep ed ea).1 h3'
    exact ret ⟨d', a, e2 ▸ ha, by rw [ep', e1]⟩
  · jobtain ⟨d, a, ha, e⟩ := h
    have hd := c.graph_st hG hGv d
    have ea : U.stageLt o v a := U.trans_stage o hd.2 ha
    have ep : U.stageLt o v2 p := by
      rw [e]
      exact c.pr_st h1 h2 hd.1 ea
    refine ⟨ep, ?_⟩
    show J (∃ d, U.stageLt o v2 d ∧ J (∃ y, U.stageLt o v2 y ∧ J (∃ a, U.stageLt o v2 a ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 4 2 1) (a :: y :: d :: p :: [G]) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (.mem 0 1) (a :: y :: d :: p :: [G]) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 3 2 0) (a :: y :: d :: p :: [G])))))
    exact ret ⟨d.1, up hd.1, ret ⟨A d, up hd.2, ret ⟨a, up ea,
      (c.sat_inR v2 (f := G) (y := d.1) (z := A d) rfl rfl rfl (up hGv) (up hd.1) (up hd.2)).2
        ((hG _).2 (ret ⟨d, rfl⟩)),
      (SatR_mem_at (a := a) (b := A d) rfl rfl).2 ha,
      (sat_prU o c.data v2 c.unb (x := p) (e := d.1) (y := a) rfl rfl rfl ep (up hd.1) (up ea)).2 e⟩⟩⟩

include c in
/-- **The union of two sets.** -/
theorem TowerCore.un_ex (X Y : U o) : ∃ s : U o, ∀ z, U.mem o z s ↔ J (U.mem o z X ∨ U.mem o z Y) := by
  apply U.desc o fun z => J (U.mem o z X ∨ U.mem o z Y)
  jobtain ⟨v, hv⟩ := c.stages [X, Y]
  have hX := hv X (by simp)
  have hY := hv Y (by simp)
  obtain ⟨s, hs⟩ := U.sep o v (.or (.mem 0 1) (.mem 0 2)) [X, Y] (all_cons hX (all_cons hY all_nil))
  refine ret ⟨s, fun z => (hs z).trans ?_⟩
  rw [SatR_or, SatR_mem_at (a := z) (b := X) rfl rfl, SatR_mem_at (a := z) (b := Y) rfl rfl]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jcases h with e | e
  · exact U.trans_stage o hX e
  · exact U.trans_stage o hY e

/-! ## Fibres -/

/-- **The fibre of `R` at `d`.** -/
def TowerCore.fib (R d : U o) : U o := setOr o (fun p => U.mem o (c.pr d p) R) c.emp

theorem TowerCore.fib_ex {v v' : HasUC.Val W} (h : o.val.lt v v') {R d : U o} (hR : U.stageLt o v R)
    (hd : U.stageLt o v d) : ∃ s : U o, U.stageLt o v' s ∧ ∀ p, U.mem o p s ↔ U.mem o (c.pr d p) R := by
  obtain ⟨s, hs, hs'⟩ := sep_stage v v' h (F.inR 1 2 0) [R, d] (all_cons hR (all_cons hd all_nil))
  refine ⟨s, hs, fun p => (hs' p).trans
    ⟨fun ⟨ep, h⟩ => (c.sat_inR v (f := R) (y := d) (z := p) rfl rfl rfl hR hd ep).1 h, fun h => ?_⟩⟩
  have ep : U.stageLt o v p := (kp_st o (prU_spec o c.unb d p) (U.trans_stage o hR h)).2
  exact ⟨ep, (c.sat_inR v (f := R) (y := d) (z := p) rfl rfl rfl hR hd ep).2 h⟩

theorem TowerCore.mem_fib (R d p : U o) : U.mem o p (c.fib R d) ↔ U.mem o (c.pr d p) R := by
  refine mem_setOr o ?_ p
  jobtain ⟨v, hv⟩ := c.stages [R, d]
  jobtain ⟨v', h⟩ := c.unb v
  obtain ⟨s, _, hs⟩ := c.fib_ex h (hv R (by simp)) (hv d (by simp))
  exact ret ⟨s, hs⟩

theorem TowerCore.fib_st {v v' : HasUC.Val W} (h : o.val.lt v v') {R d : U o} (hR : U.stageLt o v R)
    (hd : U.stageLt o v d) : U.stageLt o v' (c.fib R d) := by
  obtain ⟨s, hs, hs'⟩ := c.fib_ex h hR hd
  have e : c.fib R d = s := U.ext o _ _ fun p => (c.mem_fib R d p).trans (hs' p).symm
  rw [e]
  exact hs

/-- **The fibres of a set at the values of a family with a graph.** -/
theorem TowerCore.rep_fib (R : U o) {D : U o} {g : El (U.mem o) D → U o} (hg : c.Rep D g) :
    c.Rep D fun d => c.fib R (g d) :=
  c.rep_op1 (.all (.iff (.mem 0 2) (F.inR 7 1 0))) (fun x => c.fib R x) [R]
    (fun v0 x y _ _ _ _ hq ex ey =>
      sat_set' v0 (i := 1) (z := y) (s := c.fib R x) (Q := fun w => U.mem o (c.pr x w) R) rfl ey
        (fun w ew => c.sat_inR v0 (f := R) (y := x) (z := w) rfl rfl rfl (hq R (by simp)) ex ew)
        (fun w hw => (kp_st o (prU_spec o c.unb x w) (U.trans_stage o (hq R (by simp)) hw)).2)
        (c.mem_fib R x))
    (fun v0 va vb ha hb hq x ex => st_lt hb (c.fib_st ha (hq R (by simp)) ex)) hg

/-! ## Intersection -/

/-- **The intersection of two sets.** -/
def TowerCore.cap (x C : U o) : U o := setOr o (fun w => U.mem o w x ∧ U.mem o w C) c.emp

include c in
theorem TowerCore.cap_ex {v v' : HasUC.Val W} (h : o.val.lt v v') {x C : U o} (hx : U.stageLt o v x)
    (hC : U.stageLt o v C) : ∃ s : U o, U.stageLt o v' s ∧ ∀ w, U.mem o w s ↔ U.mem o w x ∧ U.mem o w C := by
  obtain ⟨s, hs, hs'⟩ := sep_stage v v' h (.and (.mem 0 1) (.mem 0 2)) [x, C] (all_cons hx (all_cons hC all_nil))
  exact ⟨s, hs, fun w => (hs' w).trans
    ⟨fun ⟨_, h1, h2⟩ => ⟨(SatR_mem_at (a := w) (b := x) rfl rfl).1 h1, (SatR_mem_at (a := w) (b := C) rfl rfl).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨U.trans_stage o hx h1, (SatR_mem_at (a := w) (b := x) rfl rfl).2 h1,
        (SatR_mem_at (a := w) (b := C) rfl rfl).2 h2⟩⟩⟩

theorem TowerCore.mem_cap (x C w : U o) : U.mem o w (c.cap x C) ↔ U.mem o w x ∧ U.mem o w C := by
  refine mem_setOr o ?_ w
  jobtain ⟨v, hv⟩ := c.stages [x, C]
  jobtain ⟨v', h⟩ := c.unb v
  obtain ⟨s, _, hs⟩ := c.cap_ex h (hv x (by simp)) (hv C (by simp))
  exact ret ⟨s, hs⟩

theorem TowerCore.cap_st {v v' : HasUC.Val W} (h : o.val.lt v v') {x C : U o} (hx : U.stageLt o v x)
    (hC : U.stageLt o v C) : U.stageLt o v' (c.cap x C) := by
  obtain ⟨s, hs, hs'⟩ := c.cap_ex h hx hC
  have e : c.cap x C = s := U.ext o _ _ fun w => (c.mem_cap x C w).trans (hs' w).symm
  rw [e]
  exact hs

/-- **The intersections of the values of a family with a set.** -/
theorem TowerCore.rep_cap (C : U o) {D : U o} {g : El (U.mem o) D → U o} (hg : c.Rep D g) :
    c.Rep D fun d => c.cap (g d) C :=
  c.rep_op1 (.all (.iff (.mem 0 2) (.and (.mem 0 1) (.mem 0 7)))) (fun x => c.cap x C) [C]
    (fun v0 x y r1 r2 r3 r4 _ ex ey =>
      sat_set' v0 (i := 1) (z := y) (s := c.cap x C) (Q := fun w => U.mem o w x ∧ U.mem o w C) rfl ey
        (fun w _ => by
          show SatR (U.stageLt o v0) (U.mem o) Eq (.mem 0 1) (w :: x :: y :: r1 :: r2 :: r3 :: r4 :: [C]) ∧
            SatR (U.stageLt o v0) (U.mem o) Eq (.mem 0 7) (w :: x :: y :: r1 :: r2 :: r3 :: r4 :: [C]) ↔ _
          rw [SatR_mem_at (a := w) (b := x) rfl rfl, SatR_mem_at (a := w) (b := C) rfl rfl])
        (fun w hw => U.trans_stage o ex hw.1) (c.mem_cap x C))
    (fun v0 va vb ha hb hq x ex => st_lt hb (c.cap_st ha ex (hq C (by simp)))) hg

/-! ## Fibres cut by `P r` -/

/-- **The fibres of a set, each cut by `P r`, at the values of a family with a graph.** -/
theorem TowerCore.rep_cutfib (r : RSh) (R : U o) {D : U o} {g : El (U.mem o) D → U o} (hg : c.Rep D g) :
    c.Rep D fun d => setOr o (fun p => P c.base r p ∧ U.mem o (c.pr (g d) p) R) c.emp := by
  obtain ⟨Wd, hW⟩ := c.img_ex (c.rep_snd (c.rep_id R))
  obtain ⟨C, hC⟩ := c.cut_any r Wd
  have key : ∀ x, setOr o (fun p => P c.base r p ∧ U.mem o (c.pr x p) R) c.emp = c.cap (c.fib R x) C :=
    fun x => U.ext o _ _ fun p => (c.mem_cut r (ret ⟨c.fib R x, c.mem_fib R x⟩) p).trans
      ((c.mem_cap _ _ p).trans
        ⟨fun ⟨h1, h2⟩ => ⟨((hC p).1 h2).2, (c.mem_fib R x p).1 h1⟩,
          fun ⟨h1, h2⟩ => ⟨(c.mem_fib R x p).2 h2,
            (hC p).2 ⟨(hW p).2 (ret ⟨⟨_, h2⟩, (sndU_pr o c.unb _ _).symm⟩), h1⟩⟩⟩).symm
  have e : (fun d => setOr o (fun p => P c.base r p ∧ U.mem o (c.pr (g d) p) R) c.emp) =
      fun d => c.cap (c.fib R (g d)) C := funext fun d => key (g d)
  rw [e]
  exact c.rep_cap C (c.rep_fib R hg)

end Constructive
