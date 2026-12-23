/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Formers

/-!
# Graphs by separation at a stage, and the first rules of definability

* `TowerCore.stages`: finitely many sets lie in one stage; `pr_st`: the pair of two sets of a stage lies two
  stages higher.
* `rep_sep`: **graphs by separation.** If `D` and the values of `t` on `D` lie in a stage and a formula says
  `y = t d` at a stage two steps higher, the graph of `t` is a set (one separation).
* `rep_op1`, `rep_op2`: the composition of one or two families that have graphs with an operation that a
  formula defines at every stage and that raises the stage by at most two.
* The fields: `dt_const`, `dt_app`, `dt_pr`, `dt_fst`, `dt_snd'`, `dt_suc`, `dt_tv_eq`; `lam_graph` (a definable
  function on a set has its graph as `lamV`), `app_lam`, `lam_dom`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-! ## Stages -/

theorem st_lt {v v' : HasUC.Val W} (h : o.val.lt v v') {x : U o} (hx : U.stageLt o v x) : U.stageLt o v' x :=
  U.stageLt_mono o (o.val.le_of_lt h) hx

include c in
/-- **Finitely many sets lie in one stage.** -/
theorem TowerCore.stages (xs : List (U o)) : J (∃ v, ∀ x ∈ xs, U.stageLt o v x) := by
  induction xs with
  | nil => exact ret ⟨c.top, all_nil⟩
  | cons x xs ih =>
    jobtain ⟨v, hv⟩ := ih
    jobtain ⟨v', hx⟩ := in_stage o c.unb x
    jobtain ⟨m, h1, h2, _⟩ := o.val.exists_max v v'
    exact ret ⟨m, all_cons (U.stageLt_mono o h2 hx) fun y hy => U.stageLt_mono o h1 (hv y hy)⟩

/-- The unordered pair of two sets of a stage lies in every later stage. -/
theorem up_st {v v' : HasUC.Val W} (h : o.val.lt v v') {a b : U o} (ha : U.stageLt o v a)
    (hb : U.stageLt o v b) : ∃ t, U.stageLt o v' t ∧ UpU o t a b := by
  obtain ⟨t, ht, ht'⟩ := sep_stage v v' h (.or (.eq 0 1) (.eq 0 2)) [a, b] (all_cons ha (all_cons hb all_nil))
  refine ⟨t, ht, fun z => (ht' z).trans ?_⟩
  rw [SatR_or, SatR_eq_at (a := z) (b := a) rfl rfl, SatR_eq_at (a := z) (b := b) rfl rfl]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  jcases h with e | e
  · rw [e]; exact ha
  · rw [e]; exact hb

/-- **The pair of two sets of a stage lies two stages higher.** -/
theorem TowerCore.pr_st {v v1 v2 : HasUC.Val W} (h1 : o.val.lt v v1) (h2 : o.val.lt v1 v2) {a b : U o}
    (ha : U.stageLt o v a) (hb : U.stageLt o v b) : U.stageLt o v2 (c.pr a b) := by
  obtain ⟨u, hu, su⟩ := up_st h1 ha ha
  obtain ⟨t, ht, st⟩ := up_st h1 ha hb
  obtain ⟨p, hp, sp⟩ := up_st h2 hu ht
  have su' : SingU o u a := fun z => ⟨fun h => by
    jcases (su z).1 h with e | e
    · exact e
    · exact e, fun e => (su z).2 (ret (Or.inl e))⟩
  have e : p = c.pr a b := eq_prU o c.unb (ret ⟨u, su', ret ⟨t, st, sp⟩⟩)
  rw [← e]
  exact hp

/-! ## Graphs -/

theorem TowerCore.Rep.of_J {D : U o} {g : El (U.mem o) D → U o} (h : J (c.Rep D g)) : c.Rep D g :=
  U.desc o (fun p => J (∃ d : El (U.mem o) D, p = c.pr d.1 (g d))) h

/-- A graph is functional. -/
theorem TowerCore.graph_iff {D : U o} {g : El (U.mem o) D → U o} {G : U o}
    (hG : ∀ p, U.mem o p G ↔ J (∃ d : El (U.mem o) D, p = c.pr d.1 (g d))) (d : El (U.mem o) D) (x : U o) :
    U.mem o (c.pr d.1 x) G ↔ x = g d :=
  ⟨fun h => by
    jobtain ⟨d', e⟩ := (hG _).1 h
    obtain ⟨e1, e2⟩ := prU_inj o c.unb e
    have : d = d' := Subtype.ext e1
    subst this
    exact e2, fun e => (hG _).2 (ret ⟨d, by rw [e]⟩)⟩

/-- The arguments and the values of a graph of a stage are in the stage. -/
theorem TowerCore.graph_st {D : U o} {g : El (U.mem o) D → U o} {G : U o}
    (hG : ∀ p, U.mem o p G ↔ J (∃ d : El (U.mem o) D, p = c.pr d.1 (g d))) {v : HasUC.Val W}
    (hv : U.stageLt o v G) (d : El (U.mem o) D) : U.stageLt o v d.1 ∧ U.stageLt o v (g d) :=
  kp_st o (prU_spec o c.unb d.1 (g d)) (U.trans_stage o hv ((hG _).2 (ret ⟨d, rfl⟩)))

/-- The formula "the pair of `v[j]` and `v[l]` is a member of `v[i]`", at every stage that contains the three
sets. -/
theorem TowerCore.sat_inR (v0 : HasUC.Val W) {v : List (U o)} {i j l : Nat} {f y z : U o}
    (hi : v[i]? = some f) (hj : v[j]? = some y) (hl : v[l]? = some z) (ef : U.stageLt o v0 f)
    (ey : U.stageLt o v0 y) (ez : U.stageLt o v0 z) :
    SatR (U.stageLt o v0) (U.mem o) Eq (F.inR i j l) v ↔ U.mem o (c.pr y z) f :=
  (sat_tval (groundOf c.data) (E := U.stageLt o v0) (fun _ _ hx hz => U.trans_stage o hx hz) hi hj hl
    ef ey ez).trans (val_iff o c.unb f y z)

/-- **Graphs by separation**: if `D` and the values of `t` lie in the stage `v` and `φ` says `y = t d` at the stage
`v2`, two steps above `v`, then `t` has a graph. The valuation of `φ` is `y, d, p, D, ps`; the set `p` is the
variable of the separation and is not to be used by `φ`. -/
theorem TowerCore.rep_sep {D : U o} {t : El (U.mem o) D → U o} (φ : Form) (ps : List (U o))
    {v v1 v2 : HasUC.Val W} (h1 : o.val.lt v v1) (h2 : o.val.lt v1 v2) (hD : U.stageLt o v D)
    (hps : ∀ p ∈ ps, U.stageLt o v2 p) (ht : ∀ d, U.stageLt o v (t d))
    (hφ : ∀ (d : El (U.mem o) D) (y p : U o), U.stageLt o v2 y → U.stageLt o v2 p →
      (SatR (U.stageLt o v2) (U.mem o) Eq φ (y :: d.1 :: p :: D :: ps) ↔ y = t d)) : c.Rep D t := by
  have up : ∀ {x : U o}, U.stageLt o v x → U.stageLt o v2 x := fun hx => st_lt h2 (st_lt h1 hx)
  obtain ⟨G, hG⟩ := U.sep o v2 (.ex (.ex (.and (.mem 1 3) (.and (F.kp 2 1 0) φ)))) (D :: ps)
    (all_cons (up hD) hps)
  refine ⟨G, fun p => (hG p).trans ⟨fun ⟨hp, hs⟩ => ?_, fun h => ?_⟩⟩
  · have hs : J (∃ d, U.stageLt o v2 d ∧ J (∃ y, U.stageLt o v2 y ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (.mem 1 3) (y :: d :: p :: D :: ps) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 2 1 0) (y :: d :: p :: D :: ps) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq φ (y :: d :: p :: D :: ps)))) := hs
    jobtain ⟨d, ed, hs⟩ := hs
    jobtain ⟨y, ey, hm, hk, hf⟩ := hs
    have hd : U.mem o d D := (SatR_mem_at (a := d) (b := D) rfl rfl).1 hm
    have e : p = c.pr d y :=
      (sat_prU o c.data v2 c.unb (x := p) (e := d) (y := y) rfl rfl rfl hp ed ey).1 hk
    exact ret ⟨⟨d, hd⟩, by rw [e, (hφ ⟨d, hd⟩ y p ey hp).1 hf]⟩
  · jobtain ⟨d, e⟩ := h
    have ed := U.trans_stage o hD d.2
    have hp : U.stageLt o v2 p := by
      rw [e]
      exact c.pr_st h1 h2 ed (ht d)
    refine ⟨hp, ?_⟩
    show J (∃ d', U.stageLt o v2 d' ∧ J (∃ y, U.stageLt o v2 y ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (.mem 1 3) (y :: d' :: p :: D :: ps) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.kp 2 1 0) (y :: d' :: p :: D :: ps) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq φ (y :: d' :: p :: D :: ps))))
    exact ret ⟨d.1, up ed, ret ⟨t d, up (ht d), (SatR_mem_at (a := d.1) (b := D) rfl rfl).2 d.2,
      (sat_prU o c.data v2 c.unb (x := p) (e := d.1) (y := t d) rfl rfl rfl hp (up ed) (up (ht d))).2 e,
      (hφ d (t d) p (up (ht d)) hp).2 rfl⟩⟩

/-- The identity has a graph. -/
theorem TowerCore.rep_id (D : U o) : c.Rep D fun d => d.1 := by
  refine TowerCore.Rep.of_J c ?_
  jobtain ⟨v, hv⟩ := c.stages [D]
  jobtain ⟨v1, h1⟩ := c.unb v
  jobtain ⟨v2, h2⟩ := c.unb v1
  have hD := hv D (by simp)
  exact ret (c.rep_sep (.eq 0 1) [] h1 h2 hD all_nil (fun d => U.trans_stage o hD d.2)
    fun d y p _ _ => SatR_eq_at (a := y) (b := d.1) rfl rfl)

/-- A constant has a graph. -/
theorem TowerCore.rep_const (D x : U o) : c.Rep D fun _ => x := by
  refine TowerCore.Rep.of_J c ?_
  jobtain ⟨v, hv⟩ := c.stages [D, x]
  jobtain ⟨v1, h1⟩ := c.unb v
  jobtain ⟨v2, h2⟩ := c.unb v1
  have hD := hv D (by simp)
  have hx := hv x (by simp)
  exact ret (c.rep_sep (.eq 0 4) [x] h1 h2 hD (all_cons (st_lt h2 (st_lt h1 hx)) all_nil) (fun _ => hx)
    fun d y p _ _ => SatR_eq_at (a := y) (b := x) rfl rfl)

theorem TowerCore.dt_const {E : Type u} (V : (E → U o) → Prop) (x : U o) : c.DT V fun _ => x :=
  fun D _ _ => c.rep_const D x

/-! ## Composition with an operation -/

/-- **Composition with an operation of one argument.** The formula `ψ` says `y = F x` at every stage that
contains the parameters `qs`; its valuation is `x, y`, four sets that it is not to use, and `qs`. The
operation raises the stage by at most two. -/
theorem TowerCore.rep_op1 (ψ : Form) (Fn : U o → U o) (qs : List (U o))
    (hψ : ∀ (v0 : HasUC.Val W) (x y r1 r2 r3 r4 : U o), (∀ q ∈ qs, U.stageLt o v0 q) → U.stageLt o v0 x →
      U.stageLt o v0 y → (SatR (U.stageLt o v0) (U.mem o) Eq ψ (x :: y :: r1 :: r2 :: r3 :: r4 :: qs) ↔ y = Fn x))
    (hst : ∀ (v0 va vb : HasUC.Val W), o.val.lt v0 va → o.val.lt va vb → (∀ q ∈ qs, U.stageLt o v0 q) →
      ∀ x, U.stageLt o v0 x → U.stageLt o vb (Fn x))
    {D : U o} {g : El (U.mem o) D → U o} (hg : c.Rep D g) : c.Rep D fun d => Fn (g d) := by
  obtain ⟨G, hG⟩ := hg
  refine TowerCore.Rep.of_J c ?_
  jobtain ⟨v, hv⟩ := c.stages (D :: G :: qs)
  jobtain ⟨va, ha⟩ := c.unb v
  jobtain ⟨vb, hb⟩ := c.unb va
  jobtain ⟨v1, h1⟩ := c.unb vb
  jobtain ⟨v2, h2⟩ := c.unb v1
  have up : ∀ {x : U o}, U.stageLt o v x → U.stageLt o v2 x := fun hx =>
    st_lt h2 (st_lt h1 (st_lt hb (st_lt ha hx)))
  have hD := hv D (by simp)
  have hGv := hv G (by simp)
  have hq : ∀ q ∈ qs, U.stageLt o v q := fun q hq => hv q (by simp [hq])
  have hq2 : ∀ q ∈ qs, U.stageLt o v2 q := fun q h => up (hq q h)
  refine ret (c.rep_sep (.ex (.and (F.inR 5 2 0) ψ)) (G :: qs) h1 h2 (st_lt hb (st_lt ha hD))
    (all_cons (up hGv) hq2) (fun d => hst v va vb ha hb hq _ (c.graph_st hG hGv d).2) ?_)
  intro d y p ey ep
  have ed : U.stageLt o v2 d.1 := up (c.graph_st hG hGv d).1
  constructor
  · intro h
    have h : J (∃ x, U.stageLt o v2 x ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 5 2 0) (x :: y :: d.1 :: p :: D :: G :: qs) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq ψ (x :: y :: d.1 :: p :: D :: G :: qs))) := h
    jobtain ⟨x, ex, hx, hs⟩ := h
    have e1 : x = g d := (c.graph_iff hG d x).1
      ((c.sat_inR v2 (f := G) (y := d.1) (z := x) rfl rfl rfl (up hGv) ed ex).1 hx)
    rw [← e1]
    exact (hψ v2 x y _ _ _ _ hq2 ex ey).1 hs
  · intro e
    show J (∃ x, U.stageLt o v2 x ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 5 2 0) (x :: y :: d.1 :: p :: D :: G :: qs) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq ψ (x :: y :: d.1 :: p :: D :: G :: qs)))
    have ex : U.stageLt o v2 (g d) := up (c.graph_st hG hGv d).2
    exact ret ⟨g d, ex, (c.sat_inR v2 (f := G) (y := d.1) (z := g d) rfl rfl rfl (up hGv) ed ex).2
      ((c.graph_iff hG d _).2 rfl), (hψ v2 (g d) y _ _ _ _ hq2 ex ey).2 e⟩

/-- **Composition with an operation of two arguments.** The valuation of `ψ` is `x2, x1, y`, five sets that
it is not to use, and `qs`. -/
theorem TowerCore.rep_op2 (ψ : Form) (Fn : U o → U o → U o) (qs : List (U o))
    (hψ : ∀ (v0 : HasUC.Val W) (x1 x2 y r1 r2 r3 r4 r5 : U o), (∀ q ∈ qs, U.stageLt o v0 q) →
      U.stageLt o v0 x1 → U.stageLt o v0 x2 → U.stageLt o v0 y →
      (SatR (U.stageLt o v0) (U.mem o) Eq ψ (x2 :: x1 :: y :: r1 :: r2 :: r3 :: r4 :: r5 :: qs) ↔ y = Fn x1 x2))
    (hst : ∀ (v0 va vb : HasUC.Val W), o.val.lt v0 va → o.val.lt va vb → (∀ q ∈ qs, U.stageLt o v0 q) →
      ∀ x1 x2, U.stageLt o v0 x1 → U.stageLt o v0 x2 → U.stageLt o vb (Fn x1 x2))
    {D : U o} {g1 g2 : El (U.mem o) D → U o} (hg1 : c.Rep D g1) (hg2 : c.Rep D g2) :
    c.Rep D fun d => Fn (g1 d) (g2 d) := by
  obtain ⟨G1, hG1⟩ := hg1
  obtain ⟨G2, hG2⟩ := hg2
  refine TowerCore.Rep.of_J c ?_
  jobtain ⟨v, hv⟩ := c.stages (D :: G1 :: G2 :: qs)
  jobtain ⟨va, ha⟩ := c.unb v
  jobtain ⟨vb, hb⟩ := c.unb va
  jobtain ⟨v1, h1⟩ := c.unb vb
  jobtain ⟨v2, h2⟩ := c.unb v1
  have up : ∀ {x : U o}, U.stageLt o v x → U.stageLt o v2 x := fun hx =>
    st_lt h2 (st_lt h1 (st_lt hb (st_lt ha hx)))
  have hD := hv D (by simp)
  have hGv1 := hv G1 (by simp)
  have hGv2 := hv G2 (by simp)
  have hq : ∀ q ∈ qs, U.stageLt o v q := fun q hq => hv q (by simp [hq])
  have hq2 : ∀ q ∈ qs, U.stageLt o v2 q := fun q h => up (hq q h)
  refine ret (c.rep_sep (.ex (.ex (.and (F.inR 6 3 1) (.and (F.inR 7 3 0) ψ)))) (G1 :: G2 :: qs) h1 h2
    (st_lt hb (st_lt ha hD)) (all_cons (up hGv1) (all_cons (up hGv2) hq2))
    (fun d => hst v va vb ha hb hq _ _ (c.graph_st hG1 hGv1 d).2 (c.graph_st hG2 hGv2 d).2) ?_)
  intro d y p ey ep
  have ed : U.stageLt o v2 d.1 := up (c.graph_st hG1 hGv1 d).1
  constructor
  · intro h
    have h : J (∃ x1, U.stageLt o v2 x1 ∧ J (∃ x2, U.stageLt o v2 x2 ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 6 3 1) (x2 :: x1 :: y :: d.1 :: p :: D :: G1 :: G2 :: qs) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 7 3 0) (x2 :: x1 :: y :: d.1 :: p :: D :: G1 :: G2 :: qs) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq ψ (x2 :: x1 :: y :: d.1 :: p :: D :: G1 :: G2 :: qs)))) := h
    jobtain ⟨x1, ex1, h⟩ := h
    jobtain ⟨x2, ex2, hx1, hx2, hs⟩ := h
    have e1 : x1 = g1 d := (c.graph_iff hG1 d x1).1
      ((c.sat_inR v2 (f := G1) (y := d.1) (z := x1) rfl rfl rfl (up hGv1) ed ex1).1 hx1)
    have e2 : x2 = g2 d := (c.graph_iff hG2 d x2).1
      ((c.sat_inR v2 (f := G2) (y := d.1) (z := x2) rfl rfl rfl (up hGv2) ed ex2).1 hx2)
    rw [← e1, ← e2]
    exact (hψ v2 x1 x2 y _ _ _ _ _ hq2 ex1 ex2 ey).1 hs
  · intro e
    show J (∃ x1, U.stageLt o v2 x1 ∧ J (∃ x2, U.stageLt o v2 x2 ∧
        (SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 6 3 1) (x2 :: x1 :: y :: d.1 :: p :: D :: G1 :: G2 :: qs) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq (F.inR 7 3 0) (x2 :: x1 :: y :: d.1 :: p :: D :: G1 :: G2 :: qs) ∧
          SatR (U.stageLt o v2) (U.mem o) Eq ψ (x2 :: x1 :: y :: d.1 :: p :: D :: G1 :: G2 :: qs))))
    have ex1 : U.stageLt o v2 (g1 d) := up (c.graph_st hG1 hGv1 d).2
    have ex2 : U.stageLt o v2 (g2 d) := up (c.graph_st hG2 hGv2 d).2
    exact ret ⟨g1 d, ex1, ret ⟨g2 d, ex2,
      (c.sat_inR v2 (f := G1) (y := d.1) (z := g1 d) rfl rfl rfl (up hGv1) ed ex1).2 ((c.graph_iff hG1 d _).2 rfl),
      (c.sat_inR v2 (f := G2) (y := d.1) (z := g2 d) rfl rfl rfl (up hGv2) ed ex2).2 ((c.graph_iff hG2 d _).2 rfl),
      (hψ v2 (g1 d) (g2 d) y _ _ _ _ _ hq2 ex1 ex2 ey).2 e⟩⟩

/-! ## The rules of the operations -/

theorem TowerCore.rep_app {D : U o} {f a : El (U.mem o) D → U o} (hf : c.Rep D f) (ha : c.Rep D a) :
    c.Rep D fun d => c.app (f d) (a d) :=
  c.rep_op2 (opApp 2 1 0) (fun f a => c.app f a) [c.emp]
    (fun v0 x1 x2 y _ _ _ _ _ _ e1 e2 ey => sat_appU o c.data v0 c.unb (z := y) (f := x1) (y := x2) rfl rfl rfl
      ey e1 e2)
    (fun v0 va vb ha hb hq x1 x2 e1 _ =>
      st_lt hb (st_lt ha (appU_st o c.unb c.top x2 e1 (hq c.emp (by simp))))) hf ha

theorem TowerCore.dt_app (l : Nat) {E : Type u} {V : (E → U o) → Prop} {f a : E → U o} (hf : c.DT V f)
    (ha : c.DT V a) : c.DT V fun e => c.appV l (f e) (a e) := by
  cases l with
  | zero => exact c.dt_const V c.emp
  | succ l => exact fun D ε hv => c.rep_app (hf D ε hv) (ha D ε hv)

theorem TowerCore.rep_pr {D : U o} {a b : El (U.mem o) D → U o} (ha : c.Rep D a) (hb : c.Rep D b) :
    c.Rep D fun d => c.pr (a d) (b d) :=
  c.rep_op2 (F.kp 2 1 0) (fun a b => c.pr a b) []
    (fun v0 x1 x2 y _ _ _ _ _ _ e1 e2 ey => sat_prU o c.data v0 c.unb (x := y) (e := x1) (y := x2) rfl rfl rfl
      ey e1 e2)
    (fun _ _ _ ha hb _ _ _ e1 e2 => c.pr_st ha hb e1 e2) ha hb

theorem TowerCore.dt_pr {E : Type u} {V : (E → U o) → Prop} {a b : E → U o} (ha : c.DT V a) (hb : c.DT V b) :
    c.DT V fun e => c.pr (a e) (b e) :=
  fun D ε hv => c.rep_pr (ha D ε hv) (hb D ε hv)

theorem TowerCore.rep_fst {D : U o} {g : El (U.mem o) D → U o} (hg : c.Rep D g) :
    c.Rep D fun d => fstU o c.unb (g d) :=
  c.rep_op1 (opFst 1 0) (fun x => fstU o c.unb x) [c.emp]
    (fun v0 x y _ _ _ _ _ ex ey => sat_fstU o c.data v0 c.unb (z := y) (x := x) rfl rfl ey ex)
    (fun v0 va vb ha hb hq x ex => st_lt hb (st_lt ha (fstU_st o c.unb c.top ex (hq c.emp (by simp))))) hg

theorem TowerCore.rep_snd {D : U o} {g : El (U.mem o) D → U o} (hg : c.Rep D g) :
    c.Rep D fun d => sndU o c.unb (g d) :=
  c.rep_op1 (opSnd 1 0) (fun x => sndU o c.unb x) [c.emp]
    (fun v0 x y _ _ _ _ _ ex ey => sat_sndU o c.data v0 c.unb (z := y) (x := x) rfl rfl ey ex)
    (fun v0 va vb ha hb hq x ex => st_lt hb (st_lt ha (sndU_st o c.unb c.top ex (hq c.emp (by simp))))) hg

theorem TowerCore.dt_fst {E : Type u} {V : (E → U o) → Prop} {p : E → U o} (hp : c.DT V p) :
    c.DT V fun e => fstU o c.unb (p e) := fun D ε hv => c.rep_fst (hp D ε hv)

theorem TowerCore.dt_snd' {E : Type u} {V : (E → U o) → Prop} {p : E → U o} (hp : c.DT V p) :
    c.DT V fun e => sndU o c.unb (p e) := fun D ε hv => c.rep_snd (hp D ε hv)

theorem TowerCore.dt_suc {E : Type u} {V : (E → U o) → Prop} {n : E → U o} (hn : c.DT V n) :
    c.DT V fun e => c.suc (n e) :=
  fun D ε hv => c.rep_pr (c.rep_const D c.emp) (hn D ε hv)

/-- The truth value of a proposition is `emp` or `one`. -/
theorem TowerCore.tv_cases (p : Prop) : J (c.tv p = c.emp ∨ c.tv p = c.one) :=
  (c.mem_two _).1 (c.tv_mem p)

theorem TowerCore.rep_tv_eq {D : U o} {a b : El (U.mem o) D → U o} (ha : c.Rep D a) (hb : c.Rep D b) :
    c.Rep D fun d => c.tv (a d = b d) := by
  refine c.rep_op2 (.all (.iff (.mem 0 3) (.and (.eq 0 9) (.eq 2 1)))) (fun a b => c.tv (a = b)) [c.emp, c.one]
    ?_ ?_ ha hb
  · intro v0 x1 x2 y r1 r2 r3 r4 r5 hq e1 e2 ey
    have he : U.stageLt o v0 c.emp := hq c.emp (by simp)
    refine sat_setF (groundOf c.data) (E := U.stageLt o v0) (fun _ _ hx hz => U.trans_stage o hx hz)
      (i := 2) (z := y) (s := c.tv (x1 = x2)) (P := fun w => w = c.emp ∧ J (x1 = x2)) rfl ey ?_ ?_
      (c.mem_tv (x1 = x2))
    · intro w
      show SatR (U.stageLt o v0) (U.mem o) Eq (.eq 0 9) (w :: x2 :: x1 :: y :: r1 :: r2 :: r3 :: r4 :: r5 :: [c.emp, c.one]) ∧
        SatR (U.stageLt o v0) (U.mem o) Eq (.eq 2 1) (w :: x2 :: x1 :: y :: r1 :: r2 :: r3 :: r4 :: r5 :: [c.emp, c.one]) ↔ _
      rw [SatR_eq_at (a := w) (b := c.emp) rfl rfl, SatR_eq_at (a := x1) (b := x2) rfl rfl]
      exact and_congr Iff.rfl ⟨ret, of_J⟩
    · rintro w ⟨e, _⟩
      rw [e]
      exact he
  · intro v0 va vb ha' hb' hq x1 x2 _ _
    have he : U.stageLt o v0 c.emp := hq c.emp (by simp)
    have h1 : U.stageLt o v0 c.one := hq c.one (by simp)
    jcases c.tv_cases (x1 = x2) with e | e
    · rw [e]
      exact st_lt hb' (st_lt ha' he)
    · rw [e]
      exact st_lt hb' (st_lt ha' h1)

theorem TowerCore.dt_tv_eq {E : Type u} {V : (E → U o) → Prop} {a b : E → U o} (ha : c.DT V a)
    (hb : c.DT V b) : c.DT V fun e => c.tv (a e = b e) :=
  fun D ε hv => c.rep_tv_eq (ha D ε hv) (hb D ε hv)

/-! ## The graph of a definable function -/

/-- A definable function on a set has a graph. -/
theorem TowerCore.dt_rep {A : U o} {b : U o → U o} (h : c.DT (Constructive.base (U.mem o) A) fun a => b a.1) :
    c.Rep A fun a => b a.1 :=
  h A id fun v hv => by
    have e : (fun d : El (U.mem o) A => v (id d)) = fun d => d.1 := funext hv
    rw [e]
    exact c.rep_id A

/-- **`lamV` of a definable function is its graph.** -/
theorem TowerCore.lam_graph (l : Nat) {A : U o} {b : U o → U o}
    (h : c.DT (Constructive.base (U.mem o) A) fun a => b a.1) (p : U o) :
    U.mem o p (c.lamV (l + 1) A b) ↔ J (∃ a, U.mem o a A ∧ p = c.pr a (b a)) := by
  obtain ⟨G, hG⟩ := c.dt_rep h
  exact mem_setOr o (ret ⟨G, fun p => (hG p).trans
    (J_congr ⟨fun ⟨d, e⟩ => ⟨d.1, d.2, e⟩, fun ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩⟩)⟩) p

theorem TowerCore.app_lam (l : Nat) (A : U o) (b : U o → U o) (a : U o)
    (h : c.DT (Constructive.base (U.mem o) A) fun a => b a.1) (ha : U.mem o a A) : c.app (c.lamV (l + 1) A b) a = b a :=
  c.app_of_fun (fun z' hz' => by
    jobtain ⟨a', _, e⟩ := (c.lam_graph l h _).1 hz'
    obtain ⟨e1, e2⟩ := prU_inj o c.unb e
    rw [e2, e1]) ((c.lam_graph l h _).2 (ret ⟨a, ha, rfl⟩))

theorem TowerCore.lam_dom (l : Nat) (A : U o) (b : U o → U o) (y z : U o)
    (h : c.DT (Constructive.base (U.mem o) A) fun a => b a.1) (hm : U.mem o (c.pr y z) (c.lamV (l + 1) A b)) :
    U.mem o y A := by
  jobtain ⟨a, ha, e⟩ := (c.lam_graph l h _).1 hm
  rw [(prU_inj o c.unb e).1]
  exact ha

end Constructive
