/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.LeastElement

/-!
# A choice function for the stage `top` from the order of the stage as a set

The least-member principle holds over every `Truth`, with the modality around the hypothesis only
(`TowerCore.least_spec`: `U.leastIn_nonempty` and unique choice for `U o`). What `c.ChS` adds is that some choice
function for the stage `top` is a set of `U o`. Here it is the graph of `α ↦ least α` on that stage.

* `c.OrdS`: **the order `U.lt` of the stage `top` is a set**: some `R` has the pair of `x` and `y` as a member
  exactly when `x` is below `y`, for `x`, `y` of the stage `top`.
* `TowerCore.chS_of_ordS`: `c.OrdS → c.ChS`. The graph is cut out by a formula with the parameter `R`
  (`TowerCore.rep_sep`), and the choice function is that graph.
* `TowerCore.chS_least`: under `c.OrdS` the function `least` itself is the choice function.

`c.OrdS` follows from the definable well-order (`Constructive.Choice.Instance`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

/-- **The order of the stage `top` is a set.** -/
def TowerCore.OrdS : Prop :=
  J (∃ R : U o, ∀ x y, U.stageLt o c.top x → U.stageLt o c.top y → (U.mem o (c.pr x y) R ↔ U.lt o x y))

/-- **The modality around the inhabitedness in `IsCh` can be dropped**: membership is closed. -/
theorem TowerCore.isCh_iff (F : U o) :
    c.IsCh F ↔ ∀ α, U.stageLt o c.top α → ∀ a, U.mem o a α → U.mem o (c.app F α) α :=
  ⟨fun h α hα a ha => h α hα (ret ⟨a, ha⟩), fun h α hα hne => by
    jobtain ⟨a, ha⟩ := hne
    exact h α hα a ha⟩

/-- Where the modality is inconsistent (in the translation of Friedman: where `A` holds), `ChS` holds. -/
theorem TowerCore.chS_of_false (h : J False) : c.ChS := Truth.map False.elim h

/-- **The least-member principle**: an inhabited set has a least member, and `least` is it. The modality is
around the hypothesis only. -/
theorem TowerCore.least_spec (α : U o) (h : J (∃ a, U.mem o a α)) :
    U.LeastIn o (fun x => U.mem o x α) (c.least α) := by
  jobtain ⟨x, hx⟩ := U.leastIn_nonempty o (fun x => U.mem o x α) h
  have e : c.least α = x :=
    sel_eq o hx fun x' hx' => U.leastIn_subsingleton o (fun x => U.mem o x α) x' x hx' hx
  rw [e]
  exact hx

theorem TowerCore.least_none (α : U o) (h : (∃ a, U.mem o a α) → J False) : c.least α = c.emp :=
  sel_none o fun x hx => h ⟨x, hx.1⟩

/-- `y` is `least α`, without the operator. -/
theorem TowerCore.eq_least_iff (α y : U o) :
    y = c.least α ↔ J ((U.mem o y α ∧ ∀ z, U.mem o z α → U.lt o z y → J False) ∨
      (((∃ a, U.mem o a α) → J False) ∧ y = c.emp)) := by
  constructor
  · rintro rfl
    jcases Truth.em (∃ a, U.mem o a α) with h | h
    · exact ret (Or.inl (c.least_spec α (ret h)))
    · exact ret (Or.inr ⟨h, c.least_none α h⟩)
  · intro h
    jcases h with h | ⟨hn, e⟩
    · exact U.leastIn_subsingleton o (fun x => U.mem o x α) _ _ h (c.least_spec α (ret ⟨y, h.1⟩))
    · exact e.trans (c.least_none α hn).symm

/-- Over `y, α, p, D, R, emp`: `y` is a member of `α` with no member of `α` below it in `R`, or `α` has no
member and `y` is `emp`. -/
def leastF : Form :=
  .or (.and (.mem 0 1) (.neg (.ex (.and (.mem 0 2) (F.inR 5 0 1)))))
    (.and (.neg (.ex (.mem 0 2))) (.eq 0 5))

/-- **The formula of `least`**, at a stage that contains the parameters, for a set `α` of the stage `top`. -/
theorem TowerCore.sat_leastF {R : U o}
    (hR : ∀ x y, U.stageLt o c.top x → U.stageLt o c.top y → (U.mem o (c.pr x y) R ↔ U.lt o x y))
    {v : HasUC.Val W} (hRv : U.stageLt o v R) {α y p D : U o} (hα : U.stageLt o c.top α)
    (hαv : U.stageLt o v α) (hy : U.stageLt o v y) :
    SatR (U.stageLt o v) (U.mem o) Eq leastF [y, α, p, D, R, c.emp] ↔ y = c.least α := by
  rw [c.eq_least_iff α y, leastF, SatR_or]
  refine J_congr (or_congr ((and_congr (SatR_mem_at (a := y) (b := α) rfl rfl) Iff.rfl).trans
    (and_congr_right fun hyα => ?_)) (and_congr ?_ ?_))
  · have hyt : U.stageLt o c.top y := U.trans_stage o hα hyα
    constructor
    · intro h z hz hlt
      have hzt : U.stageLt o c.top z := U.trans_stage o hα hz
      have hzv : U.stageLt o v z := U.trans_stage o hαv hz
      refine h (ret ⟨z, hzv, (SatR_mem_at (a := z) (b := α) rfl rfl).2 hz, ?_⟩)
      exact (c.sat_inR v (f := R) (y := z) (z := y) rfl rfl rfl hRv hzv hy).2 ((hR z y hzt hyt).2 hlt)
    · intro h hs
      have hs : J (∃ z, U.stageLt o v z ∧ (SatR (U.stageLt o v) (U.mem o) Eq (.mem 0 2) [z, y, α, p, D, R, c.emp] ∧
          SatR (U.stageLt o v) (U.mem o) Eq (F.inR 5 0 1) [z, y, α, p, D, R, c.emp])) := hs
      jobtain ⟨z, hzv, hm, hi⟩ := hs
      have hz : U.mem o z α := (SatR_mem_at (a := z) (b := α) rfl rfl).1 hm
      exact h z hz ((hR z y (U.trans_stage o hα hz) hyt).1
        ((c.sat_inR v (f := R) (y := z) (z := y) rfl rfl rfl hRv hzv hy).1 hi))
  · constructor
    · intro h ⟨a, ha⟩
      exact h (ret ⟨a, U.trans_stage o hαv ha, (SatR_mem_at (a := a) (b := α) rfl rfl).2 ha⟩)
    · intro h hs
      have hs : J (∃ z, U.stageLt o v z ∧ SatR (U.stageLt o v) (U.mem o) Eq (.mem 0 2) [z, y, α, p, D, R, c.emp]) :=
        hs
      jobtain ⟨z, _, hm⟩ := hs
      exact h ⟨z, (SatR_mem_at (a := z) (b := α) rfl rfl).1 hm⟩
  · exact SatR_eq_at (a := y) (b := c.emp) rfl rfl

/-- **Under `OrdS`, the function `least` on the sets of the stage `top` has a graph that is a set.** -/
theorem TowerCore.rep_least (hO : c.OrdS) : c.Rep c.u1 fun d => c.least d.1 := by
  refine TowerCore.Rep.of_J c ?_
  jobtain ⟨R, hR⟩ := hO
  jobtain ⟨v, hv⟩ := c.stages [c.u1, R, c.emp]
  jobtain ⟨v1, h1⟩ := c.unb v
  jobtain ⟨v2, h2⟩ := c.unb v1
  have hD := hv c.u1 (by simp)
  have hRv := hv R (by simp)
  have hev := hv c.emp (by simp)
  have up : ∀ {x : U o}, U.stageLt o v x → U.stageLt o v2 x := fun hx => st_lt h2 (st_lt h1 hx)
  have ht : ∀ d : El (U.mem o) c.u1, U.stageLt o v (c.least d.1) := fun d => by
    jcases Truth.em (∃ a, U.mem o a d.1) with h | h
    · exact U.trans_stage o (U.trans_stage o hD d.2) (c.least_mem d.1 (ret h))
    · rw [c.least_none d.1 h]
      exact hev
  exact ret (c.rep_sep leastF [R, c.emp] h1 h2 hD (all_cons (up hRv) (all_cons (up hev) all_nil)) ht
    fun d y p hy _ => c.sat_leastF hR (up hRv) ((c.u1_iff d.1).1 d.2) (up (U.trans_stage o hD d.2)) hy)

/-- **A choice function for the stage `top`, from the order of the stage as a set**: the graph of `least`. -/
theorem TowerCore.chS_least (hO : c.OrdS) :
    ∃ F : U o, c.IsCh F ∧ ∀ α, U.stageLt o c.top α → c.app F α = c.least α := by
  obtain ⟨G, hG⟩ := c.rep_least hO
  have e : ∀ α, U.stageLt o c.top α → c.app G α = c.least α := fun α hα =>
    have hd : U.mem o α c.u1 := (c.u1_iff α).2 hα
    c.app_of_fun (fun z' hz' => (c.graph_iff hG ⟨α, hd⟩ z').1 hz') ((c.graph_iff hG ⟨α, hd⟩ _).2 rfl)
  refine ⟨G, fun α hα hne => ?_, e⟩
  rw [e α hα]
  exact c.least_mem α hne

/-- **`OrdS` gives `ChS`.** -/
theorem TowerCore.chS_of_ordS (hO : c.OrdS) : c.ChS :=
  let ⟨F, hF, _⟩ := c.chS_least hO
  ret ⟨F, hF⟩

end Constructive
