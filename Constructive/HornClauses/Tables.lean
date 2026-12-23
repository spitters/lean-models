/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.HornClauses.DerivableSet
import Constructive.HornClauses.Complete
import Constructive.Majorant.UniverseTower

/-!
# The tables of the syntax as sets of `L`

**Instances of `Tables`, `CNames`, `CTables`** over every ground structure with a description operator
(`tablesOf`, `cnamesOf`, `ctablesOf`), and so over `leafGroundOf d` (`tablesU`, `cnamesU`, `ctablesU`). This
gives the separation without hypotheses on tables: `cut_set_U'`, `P_iff_internal_U'`.

* The name of a state is the code of its tree: `num q = cd (encClo q)`; the name of the leaf `i` is the code of
  the numeral `i`; the name of a closed skeleton `s` with the bound `k` is the code of `node (num k) (encSk s)`.
* Each table is a section of the set of the derivable trees of the program `prog` (`SEC`, `SEC2`): `RED`,
  `NXT`, `BASE` at the tags 14, 15, 16; `CODE σ`, `LO`, `SH` at 17, 18, 19; `TY`, `APP σ τ`, `FST σ τ`, `SND σ τ`
  at 20 to 23.
* The fields that say what the members are come from `der_red`, …, `der_snd` (`Constructive.HornClauses.Complete`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

section Ground

universe v u

variable [Truth] {S : Type v} {B : Type u} (M : Ground S B) (dc : Descr M)

/-- The set that codes a tree. -/
def cdS (t : T) : S := (cd M dc t).1

theorem cdS_U1 (t : T) : U1 M.toBase (cdS M dc t) := (cd M dc t).2

theorem cdS_inj {t t' : T} (e : cdS M dc t = cdS M dc t') : J (t = t') := cd_inj M dc t t' e

theorem kp_cdS {p : S} (hp : U1 M.toBase p) (a b : T) :
    IsKp M p (cdS M dc a) (cdS M dc b) ↔ p = cdS M dc (.node a b) := kp_cd M dc hp a b

/-- **The tables of the states** (`Tables`). -/
def tablesOf : Tables M Nat where
  num q := cdS M dc (encClo q)
  numA i := cdS M dc (T.num i)
  N := TREE M dc
  RED := SEC M dc prog prog_ok (T.num 14)
  NXT := SEC M dc prog prog_ok (T.num 15)
  BASE := SEC M dc prog prog_ok (T.num 16)
  N_U1 := TREE_U1 M dc
  num_N q := cd_TREE M dc _
  numA_U1 i := cdS_U1 M dc _
  RED_U1 := SEC_U1 M dc prog prog_ok _
  NXT_U1 := SEC_U1 M dc prog prog_ok _
  BASE_U1 := SEC_U1 M dc prog prog_ok _
  num_inj q q' e := map (fun h => encClo_inj _ _ h) (cdS_inj M dc e)
  numA_inj a a' e := map (fun h => T.num_inj h) (cdS_inj M dc e)
  red_iff p hp := (mem_SEC M dc prog prog_ok (T.num 14) p).trans
    ⟨fun h => by
      jobtain ⟨t, e, d⟩ := h
      obtain ⟨q, q', rfl, hr⟩ := der_red.1 d
      exact ret ⟨q, q', (kp_cdS M dc hp _ _).2 e, hr⟩,
    fun h => by
      jobtain ⟨q, q', hk, hr⟩ := h
      exact ret ⟨_, (kp_cdS M dc hp _ _).1 hk, der_red.2 ⟨q, q', rfl, hr⟩⟩⟩
  nxt_iff p hp := (mem_SEC M dc prog prog_ok (T.num 15) p).trans
    ⟨fun h => by
      jobtain ⟨t, e, d⟩ := h
      obtain ⟨q, q', rfl, hr⟩ := der_nx.1 d
      exact ret ⟨q, q', (kp_cdS M dc hp _ _).2 e, hr⟩,
    fun h => by
      jobtain ⟨q, q', hk, hr⟩ := h
      exact ret ⟨_, (kp_cdS M dc hp _ _).1 hk, der_nx.2 ⟨q, q', rfl, hr⟩⟩⟩
  base_iff p hp := (mem_SEC M dc prog prog_ok (T.num 16) p).trans
    ⟨fun h => by
      jobtain ⟨t, e, d⟩ := h
      obtain ⟨q, a, rfl, hr⟩ := der_bs.1 d
      exact ret ⟨q, a, (kp_cdS M dc hp _ _).2 e, hr⟩,
    fun h => by
      jobtain ⟨q, a, hk, hr⟩ := h
      exact ret ⟨_, (kp_cdS M dc hp _ _).1 hk, der_bs.2 ⟨q, a, rfl, hr⟩⟩⟩

/-- **The names of the closed skeletons** (`CNames`). -/
def cnamesOf : CNames M (tablesOf M dc) where
  cnum σ k s := cdS M dc (cnumT k s)
  CODE σ := SEC2 M dc prog prog_ok (T.num 17) (encSh σ)
  LO := SEC M dc prog prog_ok (T.num 18)
  SH := SEC M dc prog prog_ok (T.num 19)
  NA := TREE M dc
  cnum_U1 σ k s := cdS_U1 M dc _
  CODE_U1 σ := SEC2_U1 M dc prog prog_ok _ _
  LO_U1 := SEC_U1 M dc prog prog_ok _
  SH_U1 := SEC_U1 M dc prog prog_ok _
  NA_U1 := TREE_U1 M dc
  numA_NA i := cd_TREE M dc _
  cnum_mem σ k s h := (mem_SEC2 M dc prog prog_ok (T.num 17) (encSh σ) _).2
    (ret ⟨_, rfl, der_code.2 ⟨k, s, h, rfl⟩⟩)
  code_iff σ n h := by
    jobtain ⟨t, e, d⟩ := (mem_SEC2 M dc prog prog_ok (T.num 17) (encSh σ) n).1 h
    obtain ⟨k, s, hlt, rfl⟩ := der_code.1 d
    exact ret ⟨k, s, hlt, e⟩
  cnum_k σ k s σ' k' s' e := map (fun h => T.num_inj (T.node.inj h).1) (cdS_inj M dc e)
  cnum_inj σ k s k' s' e := map (fun h => encSk_inj _ _ (T.node.inj h).2) (cdS_inj M dc e)
  lo_iff t ht := (mem_SEC M dc prog prog_ok (T.num 18) t).trans
    ⟨fun h => by
      jobtain ⟨t', e, d⟩ := h
      obtain ⟨σ, k, s, i, hlt, rfl⟩ := der_lo.1 d
      exact ret ⟨σ, k, s, i, hlt, (kp_cdS M dc ht _ _).2 e⟩,
    fun h => by
      jobtain ⟨σ, k, s, i, hlt, hk⟩ := h
      exact ret ⟨_, (kp_cdS M dc ht _ _).1 hk, der_lo.2 ⟨σ, k, s, i, hlt, rfl⟩⟩⟩
  sh_iff t ht := (mem_SEC M dc prog prog_ok (T.num 19) t).trans
    ⟨fun h => by
      jobtain ⟨t', e, d⟩ := h
      obtain ⟨σ, k, s, i, rfl⟩ := der_sh.1 d
      exact ret ⟨σ, k, s, i, cdS M dc (.node (cnumT k s) (T.num i)), cdS_U1 M dc _,
        (kp_cdS M dc (cdS_U1 M dc _) _ _).2 rfl, (kp_cdS M dc ht _ _).2 e⟩,
    fun h => by
      jobtain ⟨σ, k, s, i, pp, hpp, hk1, hk2⟩ := h
      have e1 := (kp_cdS M dc hpp _ _).1 hk1
      subst e1
      exact ret ⟨_, (kp_cdS M dc ht _ _).1 hk2, der_sh.2 ⟨σ, k, s, i, rfl⟩⟩⟩

/-- **The operations on the names** (`CTables`). -/
def ctablesOf : CTables M (tablesOf M dc) (cnamesOf M dc) where
  TY := SEC M dc prog prog_ok (T.num 20)
  APP σ τ := SEC2 M dc prog prog_ok (T.num 21) (.node (encSh σ) (encSh τ))
  FST σ τ := SEC2 M dc prog prog_ok (T.num 22) (.node (encSh σ) (encSh τ))
  SND σ τ := SEC2 M dc prog prog_ok (T.num 23) (.node (encSh σ) (encSh τ))
  TY_U1 := SEC_U1 M dc prog prog_ok _
  APP_U1 σ τ := SEC2_U1 M dc prog prog_ok _ _
  FST_U1 σ τ := SEC2_U1 M dc prog prog_ok _ _
  SND_U1 σ τ := SEC2_U1 M dc prog prog_ok _ _
  ty_iff t ht := (mem_SEC M dc prog prog_ok (T.num 20) t).trans
    ⟨fun h => by
      jobtain ⟨t', e, d⟩ := h
      obtain ⟨k, s, rfl⟩ := der_ty.1 d
      exact ret ⟨k, s, (kp_cdS M dc ht _ _).2 e⟩,
    fun h => by
      jobtain ⟨k, s, hk⟩ := h
      exact ret ⟨_, (kp_cdS M dc ht _ _).1 hk, der_ty.2 ⟨k, s, rfl⟩⟩⟩
  app_iff σ τ t ht := (mem_SEC2 M dc prog prog_ok (T.num 21) (.node (encSh σ) (encSh τ)) t).trans
    ⟨fun h => by
      jobtain ⟨t', e, d⟩ := h
      obtain ⟨k, s, k', s', rfl⟩ := der_app.1 d
      exact ret ⟨k, s, k', s', cdS M dc (.node (cnumT k s) (cnumT k' s')), cdS_U1 M dc _,
        (kp_cdS M dc (cdS_U1 M dc _) _ _).2 rfl, (kp_cdS M dc ht _ _).2 e⟩,
    fun h => by
      jobtain ⟨k, s, k', s', pp, hpp, hk1, hk2⟩ := h
      have e1 := (kp_cdS M dc hpp _ _).1 hk1
      subst e1
      exact ret ⟨_, (kp_cdS M dc ht _ _).1 hk2, der_app.2 ⟨k, s, k', s', rfl⟩⟩⟩
  fst_iff σ τ t ht := (mem_SEC2 M dc prog prog_ok (T.num 22) (.node (encSh σ) (encSh τ)) t).trans
    ⟨fun h => by
      jobtain ⟨t', e, d⟩ := h
      obtain ⟨k, s, rfl⟩ := der_fst.1 d
      exact ret ⟨k, s, (kp_cdS M dc ht _ _).2 e⟩,
    fun h => by
      jobtain ⟨k, s, hk⟩ := h
      exact ret ⟨_, (kp_cdS M dc ht _ _).1 hk, der_fst.2 ⟨k, s, rfl⟩⟩⟩
  snd_iff σ τ t ht := (mem_SEC2 M dc prog prog_ok (T.num 23) (.node (encSh σ) (encSh τ)) t).trans
    ⟨fun h => by
      jobtain ⟨t', e, d⟩ := h
      obtain ⟨k, s, rfl⟩ := der_snd.1 d
      exact ret ⟨k, s, (kp_cdS M dc ht _ _).2 e⟩,
    fun h => by
      jobtain ⟨k, s, hk⟩ := h
      exact ret ⟨_, (kp_cdS M dc ht _ _).1 hk, der_snd.2 ⟨k, s, rfl⟩⟩⟩

/-- The description operator of the ground structure with the bounds `LB`: the same operator. -/
def descrLeaf : Descr (leafGround M dc) where
  setOf := dc.setOf
  setOf_iff := dc.setOf_iff

end Ground

/-! ## Over the universe `U o` -/

section Univ

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (d : StageData o B)

/-- **The tables over `leafGroundOf d`.** -/
def tablesU : Tables (leafGroundOf d) Nat := tablesOf (leafGroundOf d) (descrLeaf (groundOf d) (descrOf d))

def cnamesU : CNames (leafGroundOf d) (tablesU d) := cnamesOf (leafGroundOf d) (descrLeaf (groundOf d) (descrOf d))

def ctablesU : CTables (leafGroundOf d) (tablesU d) (cnamesU d) :=
  ctablesOf (leafGroundOf d) (descrLeaf (groundOf d) (descrOf d))

/-- **The cut by `P` over `U o`, at every shape, as a bounded statement**, with no hypothesis about the
syntax. -/
theorem P_iff_internal_U' (r : RSh) (x : U o) :
    P (leafGroundOf d).toBase r x ↔
      J (∃ n, U.mem o n ((cnamesU d).CODE r.m) ∧
        J (∃ V, U1 (leafGroundOf d).toBase V ∧ BdI (leafGroundOf d) (tablesU d) (cnamesU d) (ctablesU d) r n V x)) :=
  P_iff_internal_U d (tablesU d) (cnamesU d) (ctablesU d) r x

/-- **Over `U o`, the cut of a set by `P r` is a set, at every shape `r`.** The hypotheses are the data
(`StageData`, `TowerData`) only. -/
theorem cut_set_U' (td : TowerData d) (r : RSh) {a : U o} (ha : U.stageLt o (td.lev 0) a) :
    ∃ k c, U.stageLt o (td.lev k) c ∧ ∀ x, U.mem o x c ↔ U.mem o x a ∧ P (leafGroundOf d).toBase r x :=
  cut_set_U td (tablesU d) (cnamesU d) (ctablesU d) r ha

end Univ

end Constructive
