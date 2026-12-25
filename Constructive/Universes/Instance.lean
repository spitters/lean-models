/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Instance
import Constructive.Universes.ClosedStage
import Constructive.Universes.Interface

/-!
# Closed stages give a frame with universes

`o` is a well-order of `Type u`, the sets are `U o`, and `c : TowerCore o B` gives the operations of the interface.

* `ClosedStage.of_bdd`, `stage_lt`, `pr_bdd`, `fam_bdd`: in a closed stage, a set whose members lie in one smaller
  stage is a member; a member lies in a smaller stage; the pairs of the members of a smaller stage lie in one
  smaller stage; a family of members, on a member, lies in one smaller stage. The last is **Collection**, for the
  relation `y = F a`, which need not be a set of the hierarchy.
* `ClosedStage.pi_st`, `sg_st`, `sum_st`, `quot_st`, `om_st`, `two_st`, `one_st`: **the type formers at the shape
  `small`, of members of a closed stage, are members of it.** No definability is used: the members of a product are
  sets of pairs, so they are subsets of one smaller stage.
* `ClosedTower c N`: `N` closed stages `r 0 < … < r (N - 1)` below the top of the core.
* `ClosedTower.frame`: **the frame with universes** over `U o`: `U 0` is the set of truth values and `U (n + 1)` is the
  set of the stage `r n`; the levels `0, …, N` are valid.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W}

/-! ## Pairs in a limit stage -/

/-- **An unordered pair lies in every later stage.** -/
theorem up_stage {v v' : HasUC.Val W} (hlt : o.val.lt v v') {a b x : U o} (ha : U.stageLt o v a)
    (hb : U.stageLt o v b) (hx : UpU o x a b) : U.stageLt o v' x := by
  obtain ⟨y, hy, hy'⟩ := sep_stage v v' hlt (.or (.eq 0 1) (.eq 0 2)) [a, b] (all_cons ha (all_cons hb all_nil))
  have e : x = y := U.ext o _ _ fun z => (hx z).trans (Iff.symm ((hy' z).trans (by
    rw [SatR_or, SatR_eq_at (a := z) (b := a) rfl rfl, SatR_eq_at (a := z) (b := b) rfl rfl]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    jcases h with h | h
    · rw [h]; exact ha
    · rw [h]; exact hb)))
  rw [e]
  exact hy

/-- **An ordered pair of members of a stage below a limit lies in a stage below the limit.** -/
theorem pr_limit (unb : ∀ w : HasUC.Val W, J (∃ w', o.val.lt w w')) {l β : W} (hl : o.IsLimit l)
    (hβ : o.lt β l) {a b : U o} (ha : U.stageLt o (Val.of β) a) (hb : U.stageLt o (Val.of β) b) :
    J (∃ γ, o.lt γ l ∧ U.stageLt o (Val.of γ) (prU o unb a b)) := by
  jobtain ⟨β1, h1, h1'⟩ := hl β hβ
  jobtain ⟨β2, h2, h2'⟩ := hl β1 h1'
  jobtain ⟨u, hu, hw'⟩ := prU_spec o unb a b
  jobtain ⟨w, hw, hp⟩ := hw'
  have hu' : UpU o u a a := fun z => (hu z).trans ⟨fun e => ret (Or.inl e), fun h => by
    have := uEqCl o z a
    jcases h with e | e
    · exact e
    · exact e⟩
  have su : U.stageLt o (Val.of β1) u := up_stage ((o.val_lt _ _).2 h1) ha ha hu'
  have sw : U.stageLt o (Val.of β1) w := up_stage ((o.val_lt _ _).2 h1) ha hb hw
  exact ret ⟨β2, h2', up_stage ((o.val_lt _ _).2 h2) su sw hp⟩

/-- The set of a stage. -/
theorem stage_set (w : HasUC.Val W) : J (∃ s : U o, ∀ z, U.mem o z s ↔ U.stageLt o w z) := by
  obtain ⟨x, hx⟩ := U.sep o w (.eq 0 0) [] (fun _ h => nomatch h)
  refine ret ⟨x, fun z => (hx z).trans ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩
  simp only [SatR]
  exact ret ⟨z, z, rfl, rfl, rfl⟩

end Constructive

namespace Constructible.Modal

open Truth Constructive

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W}

/-! ## Closed stages -/

namespace ClosedStage

variable {R : W} (H : ClosedStage o R)
include H

/-- A member of a closed stage lies in a smaller stage. -/
theorem stage_lt {y : U o} (hy : U.stageLt o (Val.of R) y) : J (∃ γ, o.lt γ R ∧ U.stageLt o (Val.of γ) y) := by
  jobtain ⟨n, rfl, hn⟩ := hy
  jobtain ⟨γ, h1, h2⟩ := H.lim _ ((o.val_lt _ _).1 hn)
  exact ret ⟨γ, h2, ret ⟨n, rfl, (o.val_lt _ _).2 h1⟩⟩

omit H in
theorem lt_stage {α : W} (hα : o.lt α R) {y : U o} (hy : U.stageLt o (Val.of α) y) : U.stageLt o (Val.of R) y :=
  U.stageLt_mono o (o.val.le_of_lt ((o.val_lt _ _).2 hα)) hy

omit H in
theorem le_stage {α β : W} (h : o.le α β) {y : U o} (hy : U.stageLt o (Val.of α) y) : U.stageLt o (Val.of β) y :=
  U.stageLt_mono o ((o.val_le _ _).2 h) hy

/-- **A set whose members lie in one smaller stage is a member of the closed stage.** -/
theorem of_bdd {α : W} (hα : o.lt α R) {x : U o} (h : ∀ z, U.mem o z x → U.stageLt o (Val.of α) z) :
    U.stageLt o (Val.of R) x := by
  jobtain ⟨δ, hδ, hp⟩ := H.pow α hα
  exact lt_stage hδ (hp x h)

/-- A set without members lies in a smaller stage. -/
theorem emp_bdd {x : U o} (hx : ∀ z, U.mem o z x → J False) : J (∃ γ, o.lt γ R ∧ U.stageLt o (Val.of γ) x) := by
  jobtain ⟨v, hv⟩ := H.pos
  jobtain ⟨δ, hδ, hp⟩ := H.pow v hv
  exact ret ⟨δ, hδ, hp x fun z hz => (absurd' (hx z hz) : U.stageLt o (Val.of v) z)⟩

/-- Two members lie in one smaller stage. -/
theorem bdd2 {x y : U o} (hx : U.stageLt o (Val.of R) x) (hy : U.stageLt o (Val.of R) y) :
    J (∃ γ, o.lt γ R ∧ U.stageLt o (Val.of γ) x ∧ U.stageLt o (Val.of γ) y) := by
  jobtain ⟨α, hα, hxα⟩ := H.stage_lt hx
  jobtain ⟨β, hβ, hyβ⟩ := H.stage_lt hy
  jobtain ⟨γ, hγ, h1, h2⟩ := o.exists_max_lt hα hβ
  exact ret ⟨γ, hγ, le_stage h1 hxα, le_stage h2 hyβ⟩

variable {B : Type w} (c : TowerCore o B)

/-- **The pairs of the members of a smaller stage lie in one smaller stage.** -/
theorem pr_bdd {α : W} (hα : o.lt α R) : J (∃ γ, o.lt γ R ∧ ∀ a b, U.stageLt o (Val.of α) a →
    U.stageLt o (Val.of α) b → U.stageLt o (Val.of γ) (c.pr a b)) := by
  jobtain ⟨δ1, h1, p1⟩ := H.pow α hα
  jobtain ⟨δ2, h2, p2⟩ := H.pow δ1 h1
  refine ret ⟨δ2, h2, fun a b ha hb => p2 _ fun z hz => p1 _ fun w hw => ?_⟩
  show U.stageLt o (Val.of α) w
  jcases c.mem_mem_pr a b z w hz hw with e | e
  · rw [e]; exact ha
  · rw [e]; exact hb

/-- **A family of members of a closed stage, on a member, lies in one smaller stage**: Collection for the
relation `y = F a`. -/
theorem fam_bdd {A : U o} (hA : U.stageLt o (Val.of R) A) (F : U o → U o)
    (hF : ∀ a, U.mem o a A → U.stageLt o (Val.of R) (F a)) :
    J (∃ β, o.lt β R ∧ U.stageLt o (Val.of β) A ∧ ∀ a, U.mem o a A → U.stageLt o (Val.of β) (F a)) := by
  jobtain ⟨α, hα, hAα⟩ := H.stage_lt hA
  jobtain ⟨δ, hδ, hr⟩ := H.rep α hα (fun a y => U.mem o a A ∧ y = F a)
  jobtain ⟨β, hβ, h1, h2⟩ := o.exists_max_lt hα hδ
  refine ret ⟨β, hβ, le_stage h1 hAα, fun a ha => ?_⟩
  jobtain ⟨y, hy, _, e⟩ := hr a (U.trans_stage o hAα ha) (ret ⟨F a, hF a ha, ha, rfl⟩)
  rw [← e]
  exact le_stage h2 hy

/-- The pairs of a member of `A` and a member of the family lie in one smaller stage. -/
theorem pairs_bdd {A : U o} (hA : U.stageLt o (Val.of R) A) (F : U o → U o)
    (hF : ∀ a, U.mem o a A → U.stageLt o (Val.of R) (F a)) :
    J (∃ γ, o.lt γ R ∧ ∀ a b, U.mem o a A → U.mem o b (F a) → U.stageLt o (Val.of γ) (c.pr a b)) := by
  jobtain ⟨β, hβ, hAβ, hFβ⟩ := H.fam_bdd hA F hF
  jobtain ⟨γ, hγ, hpr⟩ := H.pr_bdd c hβ
  exact ret ⟨γ, hγ, fun a b ha hb => hpr a b (U.trans_stage o hAβ ha) (U.trans_stage o (hFβ a ha) hb)⟩

/-- **`Π` of members of a closed stage is a member.** -/
theorem pi_st {A : U o} (hA : U.stageLt o (Val.of R) A) (F : U o → U o)
    (hF : ∀ a, U.mem o a A → U.stageLt o (Val.of R) (F a)) (k : Nat) :
    U.stageLt o (Val.of R) (c.piV .small (k + 1) A F) := by
  jobtain ⟨γ, hγ, hpr⟩ := H.pairs_bdd c hA F hF
  jobtain ⟨δ, hδ, hp⟩ := H.pow γ hγ
  refine H.of_bdd hδ fun f hf => hp f fun p hp' => ?_
  show U.stageLt o (Val.of γ) p
  jobtain ⟨a, b, ha, hb, e⟩ := (c.mem_pi hf).2.1 p hp'
  rw [e]
  exact hpr a b ha hb

/-- **`Σ` of members of a closed stage is a member.** -/
theorem sg_st {A : U o} (hA : U.stageLt o (Val.of R) A) (F : U o → U o)
    (hF : ∀ a, U.mem o a A → U.stageLt o (Val.of R) (F a)) : U.stageLt o (Val.of R) (c.sgV .small A F) := by
  jobtain ⟨γ, hγ, hpr⟩ := H.pairs_bdd c hA F hF
  refine H.of_bdd hγ fun p hp' => ?_
  jobtain ⟨a, b, ha, hb, e⟩ := (c.mem_sg hp').2
  rw [e]
  exact hpr a b ha hb

theorem emp_st : U.stageLt o (Val.of R) c.emp := by
  jobtain ⟨γ, hγ, h⟩ := H.emp_bdd c.mem_emp
  exact lt_stage hγ h

theorem one_st : U.stageLt o (Val.of R) c.one := by
  jobtain ⟨γ, hγ, h⟩ := H.emp_bdd c.mem_emp
  refine H.of_bdd hγ fun z hz => ?_
  rw [(c.mem_one z).1 hz]
  exact h

theorem two_st : U.stageLt o (Val.of R) c.two := by
  jobtain ⟨γ, hγ, h0, h1⟩ := H.bdd2 (H.emp_st c) (H.one_st c)
  refine H.of_bdd hγ fun z hz => ?_
  jcases (c.mem_two z).1 hz with e | e
  · rw [e]; exact h0
  · rw [e]; exact h1

/-- **A sum of members of a closed stage is a member.** -/
theorem sum_st {A C : U o} (hA : U.stageLt o (Val.of R) A) (hC : U.stageLt o (Val.of R) C) :
    U.stageLt o (Val.of R) (c.sumV .small A C) := by
  jobtain ⟨α, hα, hAα, hCα⟩ := H.bdd2 hA hC
  jobtain ⟨β, hβ, h0, h1⟩ := H.bdd2 (H.emp_st c) (H.one_st c)
  jobtain ⟨γ, hγ, k1, k2⟩ := o.exists_max_lt hα hβ
  jobtain ⟨δ, hδ, hpr⟩ := H.pr_bdd c hγ
  refine H.of_bdd hδ fun p hp' => ?_
  jcases (c.mem_sum hp').2 with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
  · rw [e]
    exact hpr _ _ (le_stage k2 h0) (le_stage k1 (U.trans_stage o hAα ha))
  · rw [e]
    exact hpr _ _ (le_stage k2 h1) (le_stage k1 (U.trans_stage o hCα hb))

/-- **A quotient of a member of a closed stage is a member.** -/
theorem quot_st {A : U o} (hA : U.stageLt o (Val.of R) A) (q : U o) (l : Nat) :
    U.stageLt o (Val.of R) (c.quotV .small (l + 1) A q) := by
  jobtain ⟨α, hα, hAα⟩ := H.stage_lt hA
  jobtain ⟨δ, hδ, hp⟩ := H.pow α hα
  refine H.of_bdd hδ fun x hx => ?_
  jobtain ⟨a, ha, e⟩ := (c.mem_quot hx).2
  rw [e]
  exact hp _ fun y hy => U.trans_stage o hAα (c.mk_rep l A q a y ha hy).1

/-- The numerals lie below a limit above the stage of the empty set. -/
theorem nu_limit {l β : W} (hl : o.IsLimit l) (hβ : o.lt β l) (h0 : U.stageLt o (Val.of β) c.emp) :
    ∀ k, J (∃ γ, o.lt γ l ∧ U.stageLt o (Val.of γ) (itr c.suc c.emp k))
  | 0 => ret ⟨β, hβ, h0⟩
  | k + 1 => by
    jobtain ⟨γ, hγ, hk⟩ := nu_limit hl hβ h0 k
    jobtain ⟨δ, hδ, k1, k2⟩ := o.exists_max_lt hβ hγ
    exact pr_limit c.unb hl hδ (le_stage k1 h0) (le_stage k2 hk)

/-- **The set of the numbers is a member of a closed stage.** -/
theorem om_st : U.stageLt o (Val.of R) c.om := by
  jobtain ⟨β, hβ, h0⟩ := H.emp_bdd c.mem_emp
  jobtain ⟨l, h1, h2, hl⟩ := H.lims β hβ
  refine H.of_bdd h2 fun z hz => ?_
  jobtain ⟨k, e⟩ := c.mem_om z hz
  jobtain ⟨γ, hγ, hk⟩ := H.nu_limit c hl h1 h0 k
  rw [e]
  exact lt_stage hγ hk

end ClosedStage

/-! ## The frame -/

variable {B : Type w}

/-- **`N` closed stages below the top of the core.** -/
structure ClosedTower (c : TowerCore o B) (N : Nat) where
  /-- The stages. -/
  r : Nat → W
  closed : ∀ n, n < N → ClosedStage o (r n)
  mono : ∀ n, n + 1 < N → o.lt (r n) (r (n + 1))
  below : ∀ n, n < N → o.val.le (Val.of (r n)) c.top
  pos : 0 < N

namespace ClosedTower

variable {c : TowerCore o B} {N : Nat} (un : ClosedTower c N)

theorem mono' : ∀ {m : Nat}, m < N → ∀ {j : Nat}, j ≤ m → o.le (un.r j) (un.r m)
  | 0, _, j, hj => by
    rw [Nat.le_zero.1 hj]
    exact o.le_refl _
  | m + 1, hm, j, hj => by
    rcases Nat.le_or_eq_of_le_succ hj with h | h
    · exact Name.le_trans' o (mono' (Nat.lt_of_succ_lt hm) h) (o.le_of_lt (un.mono m hm))
    · rw [h]
      exact o.le_refl _

/-- The set of a stage. -/
def uS (c : TowerCore o B) (w : HasUC.Val W) : U o := setOr o (fun z => U.stageLt o w z) c.emp

omit un in
theorem mem_uS (w : HasUC.Val W) (z : U o) : U.mem o z (uS c w) ↔ U.stageLt o w z :=
  mem_setOr o (stage_set w) z

/-- **The universes**: the truth values, and the sets of the closed stages. -/
def Uv : Nat → U o
  | 0 => c.two
  | n + 1 => uS c (Val.of (un.r n))

/-- A member of a universe is a member of every later closed stage. -/
theorem Uv_le {l m : Nat} (hl : l ≤ m + 1) (hm : m < N) {x : U o} (hx : U.mem o x (un.Uv l)) :
    U.stageLt o (Val.of (un.r m)) x := by
  cases l with
  | zero => exact U.trans_stage o ((un.closed m hm).two_st c) hx
  | succ j => exact ClosedStage.le_stage (un.mono' hm (Nat.le_of_succ_le_succ hl)) ((mem_uS _ _).1 hx)

/-- **The frame with universes over `U o`**, from `N` closed stages: the levels `0, …, N` are valid. -/
def frame (hP : PowS o) (hC : c.ChS) : Constructive.Universes.UniverseFrame (U o) (LB (groundOf c.data)) where
  toGFrame := c.frame hP hC
  Lv := fun l => l ≤ N
  lv_one := un.pos
  lv_pred := Nat.le_of_succ_le
  U := un.Uv
  U_zero := rfl
  U_mem := fun {l} hl => by
    cases l with
    | zero => exact (mem_uS _ _).2 ((un.closed 0 hl).two_st c)
    | succ j =>
      exact (mem_uS _ _).2 ((un.closed (j + 1) hl).of_bdd (un.mono j hl) fun z hz => (mem_uS _ _).1 hz)
  U_sub := fun {l} hl x hx => by
    refine (c.u1_iff x).2 ?_
    cases l with
    | zero => exact (c.top_iff x).2 (ret ⟨_, U.trans_stage o c.two_pos hx⟩)
    | succ j => exact U.stageLt_mono o (un.below j hl) ((mem_uS _ _).1 hx)
  om_U := (mem_uS _ _).2 ((un.closed 0 un.pos).om_st c)
  one_U := fun {l} h1 hl => by
    cases l with
    | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
    | succ j => exact (mem_uS _ _).2 ((un.closed j hl).one_st c)
  pi_U := fun {l l'} A F hl hl' _ hA hF => by
    obtain ⟨m, hm⟩ := Constructive.imax_succ l l'
    have hm' : max l (l' + 1) = m + 1 := hm
    have hmN' : m + 1 ≤ N := hm' ▸ Nat.max_le.2 ⟨hl, hl'⟩
    have hmN : m < N := hmN'
    have h1 : l ≤ m + 1 := hm' ▸ Nat.le_max_left l (l' + 1)
    have h2 : l' + 1 ≤ m + 1 := hm' ▸ Nat.le_max_right l (l' + 1)
    rw [hm]
    exact (mem_uS _ _).2 ((un.closed m hmN).pi_st c (un.Uv_le h1 hmN hA) F
      (fun a ha => un.Uv_le h2 hmN (hF a ha)) l')
  sg_U := fun {l l'} A F hl hl' _ hA hF => by
    obtain ⟨m, hm⟩ : ∃ m, max 1 (max l l') = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 (max l l')))).symm⟩
    have hmN' : m + 1 ≤ N := hm ▸ Nat.max_le.2 ⟨un.pos, Nat.max_le.2 ⟨hl, hl'⟩⟩
    have hmN : m < N := hmN'
    have h1 : l ≤ m + 1 := hm ▸ Nat.le_trans (Nat.le_max_left l l') (Nat.le_max_right 1 (max l l'))
    have h2 : l' ≤ m + 1 := hm ▸ Nat.le_trans (Nat.le_max_right l l') (Nat.le_max_right 1 (max l l'))
    rw [hm]
    exact (mem_uS _ _).2 ((un.closed m hmN).sg_st c (un.Uv_le h1 hmN hA) F
      (fun a ha => un.Uv_le h2 hmN (hF a ha)))
  sum_U := fun {l} A C h1 hl hA hC => by
    cases l with
    | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
    | succ j => exact (mem_uS _ _).2 ((un.closed j hl).sum_st c ((mem_uS _ _).1 hA) ((mem_uS _ _).1 hC))
  quot_U := fun {l} A q hl hA => (mem_uS _ _).2 ((un.closed l hl).quot_st c ((mem_uS _ _).1 hA) q l)

theorem frame_lv (hP : PowS o) (hC : c.ChS) : (un.frame hP hC).Lv N := Nat.le_refl N

end ClosedTower

end Constructible.Modal
