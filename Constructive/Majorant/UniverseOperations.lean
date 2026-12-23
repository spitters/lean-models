/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.BoundedStatement
import Constructive.Majorant.Leaves
import Constructible.Modal.Values

/-!
# The ground operations over the universe `U o`

Over the universe `U o` of `Constructible.Modal.Values` the fields `ext`, `wf`, `sep` and `stS` of `Ground` are
theorems. The remaining operations are the data `StageData`:

* the bounds `B` with their stages `pos b`, and one stage `top` that is the union of these stages
  (`top_iff`); separation over `U1` is then `U.sep` at `top`;
* `nxt` with **`pow` for data**;
* `sup2`, `supN`, a bound;
* pairs, components, application and the two tags (they occur in `Bd` only through `Dom`, `app`, `fst`,
  `snd`, `pr`).

`groundOf` builds the `Ground`. The stage of a bound as a set is obtained by separation at the stage and
unique choice (`U.the`).
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} (o : WO W)

/-- **What the instance has to supply over `U o`.** -/
structure StageData (B : Type w) where
  /-- The stage of a bound. -/
  pos : B → HasUC.Val W
  /-- A stage that is the union of the stages of the bounds. -/
  top : HasUC.Val W
  top_iff : ∀ x : U o, U.stageLt o top x ↔ J (∃ b, U.stageLt o (pos b) x)
  nxt : B → B
  /-- `pow` for data. -/
  pow : ∀ b (x : U o), (∀ z, U.mem o z x → U.stageLt o (pos b) z) → U.stageLt o (pos (nxt b)) x
  sup2 : B → B → B
  sup2_l : ∀ b c (x : U o), U.stageLt o (pos b) x → U.stageLt o (pos (sup2 b c)) x
  sup2_r : ∀ b c (x : U o), U.stageLt o (pos c) x → U.stageLt o (pos (sup2 b c)) x
  supN : (Nat → B) → B
  supN_le : ∀ (g : Nat → B) k (x : U o), U.stageLt o (pos (g k)) x → U.stageLt o (pos (supN g)) x
  b0 : B
  pr : U o → U o → U o
  fst : U o → U o
  snd : U o → U o
  app : U o → U o → U o
  emp : U o
  one : U o

variable {o} {B : Type w} (d : StageData o B)

/-- The stage of a bound is a set: separation at the stage, with a formula that holds. -/
theorem StageData.stage_set (b : B) : ∃ x : U o, ∀ z, U.mem o z x ↔ U.stageLt o (d.pos b) z := by
  obtain ⟨x, hx⟩ := U.sep o (d.pos b) (.eq 0 0) [] (fun _ h => nomatch h)
  refine ⟨x, fun z => (hx z).trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩
  simp only [SatR]
  exact ret ⟨z, z, rfl, rfl, rfl⟩

/-- The stage of a bound, as a set, by unique choice. -/
def StageData.stS (b : B) : U o :=
  U.the o (fun x => ∀ z, U.mem o z x ↔ U.stageLt o (d.pos b) z)
    (by obtain ⟨x, hx⟩ := d.stage_set b; exact ret ⟨x, hx⟩)
    (fun x y hx hy => U.ext o x y fun z => (hx z).trans (hy z).symm)

theorem StageData.stS_iff (b : B) (z : U o) : U.mem o z (d.stS b) ↔ U.stageLt o (d.pos b) z :=
  U.the_spec o (fun x => ∀ z, U.mem o z x ↔ U.stageLt o (d.pos b) z) _ _ z

/-- **The ground operations over `U o`.** -/
def groundOf : Ground (U o) B where
  mem := U.mem o
  mem_cl := fun _ _ => inferInstance
  inSt := fun b x => U.stageLt o (d.pos b) x
  st_cl := fun _ _ => inferInstance
  st_trans := fun _ _ _ hx hz => U.trans_stage o hx hz
  nxt := d.nxt
  pow := d.pow
  sup2 := d.sup2
  sup2_l := d.sup2_l
  sup2_r := d.sup2_r
  supN := d.supN
  supN_le := d.supN_le
  b0 := d.b0
  pr := d.pr
  fst := d.fst
  snd := d.snd
  app := d.app
  emp := d.emp
  one := d.one
  ext := U.ext o
  wf := U.mem_wf o
  sep := by
    intro φ ps hps
    have e : (fun y : U o => J (∃ b, U.stageLt o (d.pos b) y)) = U.stageLt o d.top :=
      funext fun y => propext (d.top_iff y).symm
    rw [e]
    obtain ⟨x, hx⟩ := U.sep o d.top φ ps fun p hp => (d.top_iff p).2 (hps p hp)
    exact ⟨x, fun z => (hx z).trans (and_congr (d.top_iff z) Iff.rfl)⟩
  stS := d.stS
  stS_iff := d.stS_iff

/-- `U1` of this ground structure is the stage `top`. -/
theorem groundOf_U1 (x : U o) : U1 (groundOf d).toBase x ↔ U.stageLt o d.top x := (d.top_iff x).symm

/-- **The description operator over `U o`** is unique choice. -/
def descrOf : Descr (groundOf d) where
  setOf := fun P h =>
    have hc : ∀ z, Closed (P z) := by
      obtain ⟨x0, h0⟩ := h
      exact fun z => Closed.of_iff (h0 z).symm
    U.the o (fun x => ∀ z, U.mem o z x ↔ P z) (by obtain ⟨x, hx⟩ := h; exact ret ⟨x, hx⟩)
      (fun x y hx hy => U.ext o x y fun z => (hx z).trans (hy z).symm)
  setOf_iff := fun P h z =>
    have hc : ∀ z, Closed (P z) := by
      obtain ⟨x0, h0⟩ := h
      exact fun z => Closed.of_iff (h0 z).symm
    U.the_spec o (fun x => ∀ z, U.mem o z x ↔ P z) _ _ z

/-- **The ground structure over `U o` in which `Leaves` holds**: the bounds are the transitive sets inside
the stages of the data. -/
def leafGroundOf : Ground (U o) (LB (groundOf d)) := leafGround (groundOf d) (descrOf d)

def leavesOf : Leaves (leafGroundOf d) := leafGround_leaves (groundOf d) (descrOf d)

/-- **The cut by `P` over `U o`, at every shape**: with the tables of the syntax as sets of the stage `top`,
membership at the shape `r` is the internal statement `BdI`. No hypothesis besides the data and the tables. -/
theorem P_iff_internal_U (tb : Tables (leafGroundOf d) Nat) (cn : CNames (leafGroundOf d) tb)
    (ct : CTables (leafGroundOf d) tb cn) (r : RSh) (x : U o) :
    P (leafGroundOf d).toBase r x ↔
      J (∃ n, U.mem o n (cn.CODE r.m) ∧
        J (∃ V, U1 (leafGroundOf d).toBase V ∧ BdI (leafGroundOf d) tb cn ct r n V x)) :=
  P_iff_internal (leafGroundOf d) tb cn ct (leavesOf d) r x

/-- `U1` of that structure is still the stage `top`. -/
theorem leafGroundOf_U1 (x : U o) : U1 (leafGroundOf d).toBase x ↔ U.stageLt o d.top x :=
  (leafGround_U1 (groundOf d) (descrOf d) x).trans (groundOf_U1 d x)

end Constructive
