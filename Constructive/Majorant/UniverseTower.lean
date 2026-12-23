/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.UniverseOperations
import Constructive.Majorant.Separation

/-!
# The tower over the universe `U o`, and the cut there

`Tower` of `Constructive.Majorant.Separation` over `U o`: the stages are stages `lev 0 < lev 1 < …` of `U o` above
the stage `top` of `U1`. Its separation is `U.sep` with the stage of the set that it makes (`sep_stage`): the set
`{z ∈ L_w | L_w ⊨ φ}` has a name of the stage `w`, so it is in every later stage. The set of the members of
`U1` is obtained in the same way.

What is left as data (`TowerData`): the increasing sequence of stages, the closure of the stage `lev 0`, and the
formulas of `Dom`, `app`, `fst`, `snd`, `pr`. These depend on how the instance codes pairs and functions.

`cut_set_U`: **over `U o`, the cut of a set of the stage `lev 0` by `P r` is a set, at every shape `r`.**
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W}

/-- **Separation at a stage, with the stage of the set.** -/
theorem sep_stage (w w' : HasUC.Val W) (hlt : o.val.lt w w') (φ : Form) (ps : List (U o))
    (hps : ∀ p ∈ ps, U.stageLt o w p) :
    ∃ x : U o, U.stageLt o w' x ∧
      ∀ z, U.mem o z x ↔ U.stageLt o w z ∧ SatR (U.stageLt o w) (U.mem o) Eq φ (z :: ps) := by
  obtain ⟨x, hx⟩ := U.sep o w φ ps hps
  refine ⟨x, ?_, hx⟩
  jobtain ⟨w0, rfl⟩ := Val.exists_of w
  jobtain ⟨qs, rfl, hq⟩ := U.lift_list o w0 ps hps
  have hwf : Name.WF o (Name.node w0 φ (qs.map Subtype.val)) := by
    rw [Name.WF_node]
    intro p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    exact ⟨hq q hq', q.2⟩
  have e : x = U.mk o ⟨_, hwf⟩ := by
    refine U.ext o _ _ fun z => (hx z).trans ?_
    have := SatR.closed (U.stageLt o (Val.of w0)) (U.mem o) Eq φ (z :: qs.map (U.mk o))
    jobtain ⟨k, rfl⟩ := U.mk_surj o z
    rw [U.mem_mk, Name.mem_node o hwf]
    constructor
    · rintro ⟨h1, h2⟩
      jobtain ⟨y, hy, hlt'⟩ := h1
      rw [← hy] at h2
      exact ret ⟨y.1, ⟨y.2, (o.val_lt _ _).1 hlt'⟩, (U.mk_eq_mk o k y).1 hy.symm,
        (U.satR_transfer o w0 φ (y :: qs)).2 h2⟩
    · intro h
      jobtain ⟨y, hy, hky, hs⟩ := h
      have e : U.mk o k = U.mk o ⟨y, hy.1⟩ := (U.mk_eq_mk o k ⟨y, hy.1⟩).2 hky
      rw [e]
      exact ⟨ret ⟨⟨y, hy.1⟩, rfl, (o.val_lt _ _).2 hy.2⟩, (U.satR_transfer o w0 φ (⟨y, hy.1⟩ :: qs)).1 hs⟩
  rw [e]
  exact ret ⟨⟨_, hwf⟩, rfl, hlt⟩

variable {B : Type w} {d : StageData o B}

/-- **What the instance has to supply for the tower.** -/
structure TowerData (d : StageData o B) where
  /-- The stages. -/
  lev : Nat → HasUC.Val W
  lev_lt : ∀ k, o.val.lt (lev k) (lev (k + 1))
  top_lt : o.val.lt d.top (lev 0)
  dom_St : ∀ f y, U.stageLt o (lev 0) f → Dom (leafGroundOf d).toBase f y → U.stageLt o (lev 0) y
  app_St : ∀ f y, U.stageLt o (lev 0) f → U.stageLt o (lev 0) (d.app f y)
  fst_St : ∀ x, U.stageLt o (lev 0) x → U.stageLt o (lev 0) (d.fst x)
  snd_St : ∀ x, U.stageLt o (lev 0) x → U.stageLt o (lev 0) (d.snd x)
  pr_St : ∀ e y, U.stageLt o (lev 0) (d.pr e y) → U.stageLt o (lev 0) y
  emp_St : U.stageLt o (lev 0) d.emp
  one_St : U.stageLt o (lev 0) d.one
  domF : Nat → Nat → Form
  appF : Nat → Nat → Nat → Form
  fstF : Nat → Nat → Form
  sndF : Nat → Nat → Form
  prF : Nat → Nat → Nat → Form
  dom_sat : ∀ k (v : List (U o)) i j f y, v[i]? = some f → v[j]? = some y → U.stageLt o (lev k) f →
    U.stageLt o (lev k) y →
    (SatR (U.stageLt o (lev k)) (U.mem o) Eq (domF i j) v ↔ Dom (leafGroundOf d).toBase f y)
  app_sat : ∀ k (v : List (U o)) i j l z f y, v[i]? = some z → v[j]? = some f → v[l]? = some y →
    U.stageLt o (lev k) z → U.stageLt o (lev k) f → U.stageLt o (lev k) y →
    (SatR (U.stageLt o (lev k)) (U.mem o) Eq (appF i j l) v ↔ z = d.app f y)
  fst_sat : ∀ k (v : List (U o)) i j z x, v[i]? = some z → v[j]? = some x → U.stageLt o (lev k) z →
    U.stageLt o (lev k) x → (SatR (U.stageLt o (lev k)) (U.mem o) Eq (fstF i j) v ↔ z = d.fst x)
  snd_sat : ∀ k (v : List (U o)) i j z x, v[i]? = some z → v[j]? = some x → U.stageLt o (lev k) z →
    U.stageLt o (lev k) x → (SatR (U.stageLt o (lev k)) (U.mem o) Eq (sndF i j) v ↔ z = d.snd x)
  pr_sat : ∀ k (v : List (U o)) i j l x e y, v[i]? = some x → v[j]? = some e → v[l]? = some y →
    U.stageLt o (lev k) x → U.stageLt o (lev k) e → U.stageLt o (lev k) y →
    (SatR (U.stageLt o (lev k)) (U.mem o) Eq (prF i j l) v ↔ x = d.pr e y)

variable (td : TowerData d)

/-- The stage `top` is a set of the stage `lev 0`. -/
theorem TowerData.top_set :
    ∃ x : U o, U.stageLt o (td.lev 0) x ∧ ∀ z, U.mem o z x ↔ U.stageLt o d.top z := by
  obtain ⟨x, hx, hx'⟩ := sep_stage d.top (td.lev 0) td.top_lt (.eq 0 0) [] (fun _ h => nomatch h)
  refine ⟨x, hx, fun z => (hx' z).trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩
  simp only [SatR]
  exact ret ⟨z, z, rfl, rfl, rfl⟩

/-- The set of the members of `U1`. -/
def TowerData.u1 : U o :=
  (descrOf d).setOf (fun z => U.stageLt o d.top z)
    (by obtain ⟨x, _, hx⟩ := td.top_set; exact ⟨x, hx⟩)

theorem TowerData.u1_iff (z : U o) : U.mem o z td.u1 ↔ U.stageLt o d.top z :=
  (descrOf d).setOf_iff _ _ z

theorem TowerData.u1_St : U.stageLt o (td.lev 0) td.u1 := by
  obtain ⟨x, hx, hx'⟩ := td.top_set
  have e : td.u1 = x := U.ext o _ _ fun z => (td.u1_iff z).trans (hx' z).symm
  rw [e]
  exact hx

/-- **The tower over `U o`.** -/
def towerOf : Tower (leafGroundOf d) where
  St := fun k x => U.stageLt o (td.lev k) x
  st_cl := fun _ _ => inferInstance
  trans := fun _ _ _ hx hz => U.trans_stage o hx hz
  mono := fun k _ hx => U.stageLt_mono o (o.val.le_of_lt (td.lev_lt k)) hx
  base := fun x hx => U.stageLt_mono o (o.val.le_of_lt td.top_lt) ((leafGroundOf_U1 d x).1 hx)
  u1 := td.u1
  u1_iff := fun z => (td.u1_iff z).trans (leafGroundOf_U1 d z).symm
  u1_St := td.u1_St
  sep := fun k φ ps hps => sep_stage (td.lev k) (td.lev (k + 1)) (td.lev_lt k) φ ps hps
  dom_St := td.dom_St
  app_St := td.app_St
  fst_St := td.fst_St
  snd_St := td.snd_St
  pr_St := td.pr_St
  emp_St := td.emp_St
  one_St := td.one_St
  domF := td.domF
  appF := td.appF
  fstF := td.fstF
  sndF := td.sndF
  prF := td.prF
  dom_sat := td.dom_sat
  app_sat := td.app_sat
  fst_sat := td.fst_sat
  snd_sat := td.snd_sat
  pr_sat := td.pr_sat

/-- **Over `U o`, the cut of a set of the stage `lev 0` by `P r` is a set of the tower, at every shape `r`.** The
hypotheses are the data (`StageData`, `TowerData`) and the tables of the syntax (`Tables`, `CNames`, `CTables`). -/
theorem cut_set_U (tb : Tables (leafGroundOf d) Nat) (cn : CNames (leafGroundOf d) tb)
    (ct : CTables (leafGroundOf d) tb cn) (r : RSh) {a : U o} (ha : U.stageLt o (td.lev 0) a) :
    ∃ k c, U.stageLt o (td.lev k) c ∧ ∀ x, U.mem o x c ↔ U.mem o x a ∧ P (leafGroundOf d).toBase r x :=
  cut_set (leafGroundOf d) (towerOf td) tb cn ct (leavesOf d) r ha

end Constructive
