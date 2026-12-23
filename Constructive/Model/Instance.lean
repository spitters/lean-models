/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.LeastElement

/-!
# The instance of `GFrame` over `U o`

`TowerCore.frame c hP hC` is the instance of the interface `GFrame` over `U o`, from

* `c : TowerCore o B`,
* `hP : PowS o`: a power set at every stage (`Constructive.Model.Pi`),
* `hC : c.ChS`: a choice function, as a set, for the inhabited sets of the stage `top`
  (`Constructive.Model.LeastElement`).

`PowS` is used by `lamV_mem`, `dt_pi`, `dt_rec` and the fields `mk_mem`, `lift_mk`, `mk_self`, `dt_quot`, `dt_mk` of
the quotients; `ChS` by `least_mem`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

/-- **The instance of the interface `GFrame` over `U o`**, from `TowerCore`, a power set at every stage
(`PowS`), and a choice function for the stage `top` that is a set (`ChS`). -/
def TowerCore.frame (hP : PowS o) (hC : c.ChS) : GFrame (U o) (LB (groundOf c.data)) where
  toBase := c.base
  eq_cl := uEqCl o
  mem_emp := c.mem_emp
  two := c.two
  tv := c.tv
  mem_tv := c.mem_tv
  tv_mem := c.tv_mem
  mem_of_two := c.mem_of_two
  bt := c.full (c.nxt (c.nxt (c.nxt c.b0)))
  two_st := (c.full_iff _ _).2 c.two_pos
  U1 := c.u1
  st_U1 := c.st_u1
  U1_st := c.u1_st
  om := c.om
  suc := c.suc
  bo := c.full c.bom
  om_st := (c.full_iff _ _).2 c.om_pos
  nu_mem := c.nu_mem
  mem_om := c.mem_om
  nu_inj := c.nu_inj
  recV := c.recV
  recV_nu := c.recV_nu
  mem_mem_pr := c.mem_mem_pr
  piV := c.piV
  lamV := c.lamV
  appV := c.appV
  piV_congr := c.piV_congr
  lamV_congr := c.lamV_congr
  DT := c.DT
  appV_zero := fun _ _ => rfl
  appV_succ := fun _ _ _ => rfl
  lamV_zero := fun _ _ => rfl
  mem_pi0 := fun _ A Bf z => (c.mem_tv (∀ a, U.mem o a A → U.mem o c.emp (Bf a)) z).trans
    (and_congr Iff.rfl ⟨of_J, ret⟩)
  pi0_mem := fun _ _ _ => c.tv_mem _
  lamV_mem := c.lamV_mem hP
  app_mem := c.app_mem
  app_lam := c.app_lam
  lam_app := c.lam_app
  pi_P := fun _ _ _ _ _ hf => (c.mem_pi hf).1
  pi_sub := fun _ _ _ _ _ p hf hp => (c.mem_pi hf).2.1 p hp
  pi_dom := fun _ _ _ _ _ a hf ha => (c.mem_pi hf).2.2.1 a ha
  lam_dom := c.lam_dom
  dt_const := c.dt_const
  dt_congr := c.dt_congr
  dt_wk := c.dt_wk
  dt_snd := fun {_ _ s} _ => c.dt_snd s
  dt_base := c.dt_base
  dt_pi := fun r l => c.dt_pi hP r l
  dt_lam := fun l => c.dt_lam l
  dt_app := fun l => c.dt_app l
  dt_suc := c.dt_suc
  dt_tv_eq := c.dt_tv_eq
  dt_rec := c.dt_rec hP
  fst_pr := fstU_pr o c.unb
  snd_pr := sndU_pr o c.unb
  pr_inj := fun _ _ _ _ h => prU_inj o c.unb h
  sgV := c.sgV
  sgV_congr := c.sgV_congr
  sg_sub := fun _ _ _ _ hp => (c.mem_sg hp).2
  pr_mem := c.pr_mem
  sg_P := fun _ _ _ _ hp => (c.mem_sg hp).1
  dt_sg := fun r => c.dt_sg r
  dt_pr := c.dt_pr
  dt_fst := c.dt_fst
  dt_snd' := c.dt_snd'
  mem_one := c.mem_one
  one_two := c.one_two
  one_ne_emp := c.one_ne_emp
  sumV := c.sumV
  sum_sub := fun _ _ _ _ hp => (c.mem_sum hp).2
  inl_mem := c.inl_mem
  inr_mem := c.inr_mem
  sum_P := fun _ _ _ _ hp => (c.mem_sum hp).1
  caseV := c.caseV
  caseV_congr := c.caseV_congr
  case_inl := c.case_inl
  case_inr := c.case_inr
  dt_sum := fun r => c.dt_sum r
  dt_case := c.dt_case
  quotV := c.quotV
  mkV := c.mkV
  liftV := c.liftV
  quot_zero := fun _ _ _ => rfl
  mk_zero := fun _ _ _ => rfl
  lift_zero := fun _ _ _ => rfl
  quot_sub := fun _ _ _ _ _ hc => (c.mem_quot hc).2
  mk_mem := c.mk_mem hP
  quot_P := fun _ _ _ _ _ hc => (c.mem_quot hc).1
  mk_sound := c.mk_sound
  lift_mk := c.lift_mk hP
  mk_self := c.mk_self hP
  mk_rep := c.mk_rep
  dt_quot := fun r l => c.dt_quot hP r l
  dt_mk := fun l => c.dt_mk hP l
  dt_lift := fun l l₂ => c.dt_lift l l₂
  least := c.lst
  least_mem := fun α hU h => c.lst_mem hC α ((c.u1_iff α).1 hU) h
  dt_least := c.dt_lst

/-- The instance extends the base of the core. -/
theorem TowerCore.frame_base (hP : PowS o) (hC : c.ChS) : (c.frame hP hC).toBase = c.base := rfl

end Constructive
