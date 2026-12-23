/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.Valuation

/-!
# The condition `Leaves` holds after a change of the bounds

`Leaves` (in `Constructive.Majorant.Valuation`) asks that every transitive class that is a set and lies in a stage
is itself the stage of a bound. It is what makes a valuation of `U1` an assignment of bounds. It is a condition on
the type of the bounds, and it is not known for the data of `Constructive.Bound.Next`.

Here: **from any ground structure with a description operator (`Descr`) one obtains a ground structure, with
the same sets and the same `U1`, in which `Leaves` holds.** A bound of the new structure is a transitive set
`x` with a bound `b` of the old structure such that `x ⊆ St b`; its stage is `x`.

* `nxt (x, b) := (the set of the subsets of x, nxt b)`; `pow` holds by definition of the power set, and the
  power set is a set by separation over `U1` (its members lie in the stage of `nxt b` by `pow` for data).
* `sup2` is the union; `supN` and `b0` use the full stages of the old structure.

The bounds of the model are these pairs.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth] {S : Type v} {B : Type u}

/-- **A description operator**: the set with given members, if there is one. Over `U o` this is unique choice
(`U.the`), see `Constructive.Majorant.UniverseOperations`. -/
structure Descr (M : Ground S B) where
  setOf : (P : S → Prop) → (∃ x, ∀ z, M.mem z x ↔ P z) → S
  setOf_iff : ∀ P h z, M.mem z (setOf P h) ↔ P z

variable (M : Ground S B) (dc : Descr M)

/-- The new bounds: a transitive set inside the stage of a bound. -/
def LB : Type (max v u) :=
  { p : S × B // (∀ u, M.mem u p.1 → ∀ w, M.mem w u → M.mem w p.1) ∧ ∀ z, M.mem z p.1 → M.inSt p.2 z }

/-- A set inside a stage has a power set. -/
theorem exists_pow {x : S} {b : B} (hx : ∀ z, M.mem z x → M.inSt b z) :
    ∃ y, ∀ z, M.mem z y ↔ ∀ w, M.mem w z → M.mem w x := by
  have hxU : U1 M.toBase x := U1.of_sub hx
  obtain ⟨y, hy⟩ := M.sep' (.all (.imp (.mem 0 1) (.mem 0 2))) [x] (all_cons hxU all_nil)
  have h1 : ∀ z, M.mem z y ↔ U1 M.toBase z ∧ ∀ w, U1 M.toBase w → (M.mem w z → M.mem w x) := fun z =>
    (hy z).trans (and_congr Iff.rfl ((SatR_all _ _).trans (forall_congr' fun w => imp_congr Iff.rfl
      ((SatR_imp _ _ _).trans (imp_congr (SatR_mem_at rfl rfl) (SatR_mem_at rfl rfl))))))
  refine ⟨y, fun z => ⟨fun h w hw => ?_, fun h => (h1 z).2 ⟨?_, fun w _ hw => h w hw⟩⟩⟩
  · obtain ⟨hz, h2⟩ := (h1 z).1 h
    exact h2 w (hz.trans hw) hw
  · exact U1.of_sub fun w hw => hx w (h w hw)

/-- Two sets of `U1` have a union. -/
theorem exists_union {x y : S} (hx : U1 M.toBase x) (hy : U1 M.toBase y) :
    ∃ u, ∀ z, M.mem z u ↔ J (M.mem z x ∨ M.mem z y) := by
  obtain ⟨u, hu⟩ := M.sep' (.or (.mem 0 1) (.mem 0 2)) [x, y] (all_cons hx (all_cons hy all_nil))
  have h1 : ∀ z, M.mem z u ↔ U1 M.toBase z ∧ J (M.mem z x ∨ M.mem z y) := fun z =>
    (hu z).trans (and_congr Iff.rfl ((SatR_or _ _ _).trans
      (J_congr (or_congr (SatR_mem_at rfl rfl) (SatR_mem_at rfl rfl)))))
  refine ⟨u, fun z => ⟨fun h => ((h1 z).1 h).2, fun h => (h1 z).2 ⟨?_, h⟩⟩⟩
  jcases h with h | h
  · exact hx.trans h
  · exact hy.trans h

/-- The power set of a new bound. -/
def LB.nxt (p : LB M) : LB M :=
  ⟨(dc.setOf (fun z => ∀ w, M.mem w z → M.mem w p.1.1) (exists_pow M p.2.2), M.nxt p.1.2), by
    refine ⟨fun u hu w hw => ?_, fun z hz => ?_⟩
    · have hu' := (dc.setOf_iff _ _ u).1 hu
      exact (dc.setOf_iff _ _ w).2 fun w' hw' => p.2.1 w (hu' w hw) w' hw'
    · have hz' := (dc.setOf_iff _ _ z).1 hz
      exact M.pow p.1.2 z fun w hw => p.2.2 w (hz' w hw)⟩

/-- The union of two new bounds. -/
def LB.sup2 (p q : LB M) : LB M :=
  ⟨(dc.setOf (fun z => J (M.mem z p.1.1 ∨ M.mem z q.1.1))
      (exists_union M (U1.of_sub p.2.2) (U1.of_sub q.2.2)), M.sup2 p.1.2 q.1.2), by
    refine ⟨fun u hu w hw => ?_, fun z hz => ?_⟩
    · have hu' := (dc.setOf_iff _ _ u).1 hu
      refine (dc.setOf_iff _ _ w).2 ?_
      jcases hu' with h | h
      · exact ret (Or.inl (p.2.1 u h w hw))
      · exact ret (Or.inr (q.2.1 u h w hw))
    · have hz' := (dc.setOf_iff _ _ z).1 hz
      jcases hz' with h | h
      · exact M.sup2_l _ _ _ (p.2.2 z h)
      · exact M.sup2_r _ _ _ (q.2.2 z h)⟩

/-- The full stage of an old bound. -/
def LB.full (b : B) : LB M :=
  ⟨(M.stS b, b), fun u hu w hw => (M.stS_iff b w).2 (M.st_trans b u w ((M.stS_iff b u).1 hu) hw),
    fun z hz => (M.stS_iff b z).1 hz⟩

/-- **The ground structure with the new bounds.** -/
def leafGround : Ground S (LB M) where
  mem := M.mem
  mem_cl := M.mem_cl
  inSt := fun p z => M.mem z p.1.1
  st_cl := fun _ _ => inferInstance
  st_trans := fun p x z hx hz => p.2.1 x hx z hz
  nxt := LB.nxt M dc
  pow := fun p x h => (dc.setOf_iff _ _ x).2 h
  sup2 := LB.sup2 M dc
  sup2_l := fun p q x h => (dc.setOf_iff _ _ x).2 (ret (Or.inl h))
  sup2_r := fun p q x h => (dc.setOf_iff _ _ x).2 (ret (Or.inr h))
  supN := fun g => LB.full M (M.supN fun k => (g k).1.2)
  supN_le := fun g k x h => (M.stS_iff _ x).2 (M.supN_le (fun k => (g k).1.2) k x ((g k).2.2 x h))
  b0 := LB.full M M.b0
  pr := M.pr
  fst := M.fst
  snd := M.snd
  app := M.app
  emp := M.emp
  one := M.one
  ext := M.ext
  wf := M.wf
  sep := by
    intro φ ps hps
    have hU : ∀ y, J (∃ p : LB M, M.mem y p.1.1) ↔ J (∃ b, M.inSt b y) := fun y =>
      ⟨fun h => by jobtain ⟨p, hp⟩ := h; exact ret ⟨p.1.2, p.2.2 y hp⟩,
       fun h => by jobtain ⟨b, hb⟩ := h; exact ret ⟨LB.full M b, (M.stS_iff b y).2 hb⟩⟩
    have e : (fun y => J (∃ p : LB M, M.mem y p.1.1)) = fun y => J (∃ b, M.inSt b y) :=
      funext fun y => propext (hU y)
    obtain ⟨x, hx⟩ := M.sep φ ps fun p hp => (hU p).1 (hps p hp)
    refine ⟨x, fun z => (hx z).trans (and_congr (hU z).symm ?_)⟩
    show SatR (fun y => J (∃ b, M.inSt b y)) M.mem Eq φ (z :: ps) ↔
      SatR (fun y => J (∃ p : LB M, M.mem y p.1.1)) M.mem Eq φ (z :: ps)
    rw [e]
  stS := fun p => p.1.1
  stS_iff := fun _ _ => Iff.rfl

/-- The new structure has the same `U1`. -/
theorem leafGround_U1 (x : S) : U1 (leafGround M dc).toBase x ↔ U1 M.toBase x :=
  ⟨fun h => by jobtain ⟨p, hp⟩ := h; exact ret ⟨p.1.2, p.2.2 x hp⟩,
   fun h => by jobtain ⟨b, hb⟩ := h; exact ret ⟨LB.full M b, (M.stS_iff b x).2 hb⟩⟩

/-- **`Leaves` holds in the new structure.** -/
def leafGround_leaves : Leaves (leafGround M dc) where
  leafOf := fun C p h h' =>
    ⟨(dc.setOf C.P h', p.1.2), fun u hu w hw =>
        (dc.setOf_iff _ _ w).2 (C.trans u w ((dc.setOf_iff _ _ u).1 hu) hw),
      fun z hz => p.2.2 z (h z ((dc.setOf_iff _ _ z).1 hz))⟩
  leafOf_iff := fun C _ _ h' z => dc.setOf_iff C.P h' z

end Constructive
