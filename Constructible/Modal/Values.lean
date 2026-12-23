/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.UniqueChoice
import Constructible.Modal.Instances

/-!
# The values of `L W` as a universe, and the values of the stages

`U o := Val (L o)` is the type of values of `L W` in the sense of `HasUC`: `L W` itself at `J P := P`, its completion at
`J P := (P → A) → A`. `Val W` is the same for the stages.

* `WO.val`: the values of a well-order are a well-order, with closed equality;
* `U.ext`, `U.mem_wf`, `U.trans_stage`, `U.stageLt_mono`: extensionality, well-foundedness and the stages, the stages
  indexed by `Val W`;
* `U.sep`: a formula over a stage `w : Val W`, with parameters in `U o`, defines an element of `U o`; so neither the
  parameters nor the stage of a name have to be known as elements of `L W` or of `W`;
* `U.the`: unique choice for `U o`, and `U.desc`: the set with given members, if there is one;
* `not_complete_L`: at `J P := (P → A) → A`, `L W` itself is not complete for all `A` and `W`;
* `dec_of_complete_nat`: if `Nat` is complete at `J P := (P → A) → A`, then `(p → A) ∨ ((p → A) → A)` for every `p`.

Counterpart: the sheafification of the constructible universe; the sets of the sheaf model are the local sets.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Modal

open Truth

section

variable [Truth] [HasUC.{u}] {W : Type u} (o : WO W)

/-- **The values of a well-order are a well-order.** -/
def WO.val : WO (HasUC.Val W) where
  lt := lift₂ o.lt
  lt_closed _ _ := inferInstance
  wf := o.wf.lift
  trans := by
    intro a b c h1 h2
    jobtain ⟨a, rfl⟩ := Val.exists_of a
    jobtain ⟨b, rfl⟩ := Val.exists_of b
    jobtain ⟨c, rfl⟩ := Val.exists_of c
    rw [lift₂_valOf] at *
    exact o.trans h1 h2
  tri := by
    intro a b
    jobtain ⟨a, rfl⟩ := Val.exists_of a
    jobtain ⟨b, rfl⟩ := Val.exists_of b
    rw [lift₂_valOf, lift₂_valOf]
    exact map (Or.imp_right (Or.imp_left (congrArg Val.of))) (o.tri a b)

@[simp] theorem WO.val_lt (a b : W) : o.val.lt (Val.of a) (Val.of b) ↔ o.lt a b := lift₂_valOf a b

theorem WO.val_le (a b : W) : o.val.le (Val.of a) (Val.of b) ↔ o.le a b := by
  constructor
  · intro h
    jcases h with h | h
    · exact o.le_of_lt ((o.val_lt a b).1 h)
    · exact map Or.inr (Val.of_eq.1 h)
  · exact map (Or.imp (o.val_lt a b).2 (congrArg Val.of))

/-- **The universe**: the values of `L W`. -/
abbrev U : Type u := HasUC.Val (L o)

namespace U

/-- Membership. -/
def mem : U o → U o → Prop := lift₂ (L.mem o)

instance (x y : U o) : Closed (mem o x y) := inferInstanceAs (Closed (lift₂ _ _ _))

@[simp] theorem mem_valOf (x y : L o) : mem o (Val.of x) (Val.of y) ↔ L.mem o x y := lift₂_valOf x y

/-- The set with a given name. -/
def mk (n : WName o) : U o := Val.of (L.mk o n)

/-- Every set has a name, in the sense of the modality. -/
theorem mk_surj (x : U o) : J (∃ n, mk o n = x) := by
  jobtain ⟨y, rfl⟩ := Val.exists_of x
  obtain ⟨n, rfl⟩ := L.mk_surj o y
  exact ret ⟨n, rfl⟩

theorem mem_mk (a b : WName o) : mem o (mk o a) (mk o b) ↔ Name.mem o a.1 b.1 := mem_valOf o _ _

instance (x y : L o) : Closed (x = y) := by
  obtain ⟨a, rfl⟩ := L.mk_surj o x
  obtain ⟨b, rfl⟩ := L.mk_surj o y
  exact Closed.of_iff (L.mk_eq_mk o a b)

theorem mk_eq_mk (a b : WName o) : mk o a = mk o b ↔ Name.eqv o a.1 b.1 :=
  Val.of_eq.trans ⟨fun h => (L.mk_eq_mk o a b).1 (of_J h), fun h => ret ((L.mk_eq_mk o a b).2 h)⟩

/-- **Extensionality.** -/
theorem ext (x y : U o) (h : ∀ z, mem o z x ↔ mem o z y) : x = y := by
  jobtain ⟨x, rfl⟩ := Val.exists_of x
  jobtain ⟨y, rfl⟩ := Val.exists_of y
  exact congrArg Val.of (L.ext o x y fun z => by simpa only [mem_valOf] using h (Val.of z))

/-- **Membership is well founded.** -/
theorem mem_wf : Truth.WF (mem o) := (L.mem_wf o).lift

/-! ## The stages -/

/-- `L_w` for a value `w` of the stages: the sets with a name of stage below `w`. -/
def stageLt (w : HasUC.Val W) (x : U o) : Prop := J (∃ n : WName o, mk o n = x ∧ o.val.lt (Val.of n.1.stage) w)

instance (w : HasUC.Val W) (x : U o) : Closed (stageLt o w x) := inferInstanceAs (Closed (J _))

/-- On elements this is the stage of `L W`. -/
theorem stageLt_valOf (w : W) (x : L o) : stageLt o (Val.of w) (Val.of x) ↔ L.stageLt o w x := by
  constructor
  · intro h
    jobtain ⟨n, hn, hlt⟩ := h
    jobtain hn := Val.of_eq.1 hn
    exact ret ⟨n, hn, (o.val_lt _ _).1 hlt⟩
  · exact map fun ⟨n, hn, hlt⟩ => ⟨n, congrArg Val.of hn, (o.val_lt _ _).2 hlt⟩

theorem mem_stage (x : U o) (n : WName o) (h : mem o x (mk o n)) :
    J (∃ m : WName o, mk o m = x ∧ o.lt m.1.stage n.1.stage) := by
  jobtain ⟨x, rfl⟩ := Val.exists_of x
  exact map (fun ⟨m, hm, hlt⟩ => ⟨m, congrArg Val.of hm, hlt⟩) (L.mem_stage o x n ((mem_valOf o _ _).1 h))

/-- **The stages are transitive.** -/
theorem trans_stage {w : HasUC.Val W} {x y : U o} (hy : stageLt o w y) (h : mem o x y) : stageLt o w x := by
  jobtain ⟨n, rfl, hn⟩ := hy
  jobtain ⟨m, rfl, hm⟩ := mem_stage o x n h
  exact ret ⟨m, rfl, o.val.trans ((o.val_lt _ _).2 hm) hn⟩

/-- The stages are increasing. -/
theorem stageLt_mono {v w : HasUC.Val W} (hvw : o.val.le v w) {x : U o} (h : stageLt o v x) : stageLt o w x := by
  jobtain ⟨n, rfl, hn⟩ := h
  exact ret ⟨n, rfl, o.val.lt_of_lt_of_le hn hvw⟩

/-! ## Unique choice and definable sets -/

/-- **Unique choice for the universe**: a closed predicate with exactly one element gives an element. -/
def the (S : U o → Prop) [hS : ∀ x, Closed (S x)] (ex : J (∃ x, S x)) (un : ∀ x y, S x → S y → x = y) : U o :=
  Complete.the S hS ex un

theorem the_spec (S : U o → Prop) [hS : ∀ x, Closed (S x)] (ex : J (∃ x, S x)) (un : ∀ x y, S x → S y → x = y) :
    S (the o S ex un) := Complete.the_spec S hS ex un

/-- **The set with given members**: if it exists in the sense of the modality, then it exists. -/
theorem desc (P : U o → Prop) [∀ z, Closed (P z)] (h : J (∃ x, ∀ z, mem o z x ↔ P z)) : ∃ x, ∀ z, mem o z x ↔ P z :=
  ⟨the o (fun x => ∀ z, mem o z x ↔ P z) h fun x y hx hy => ext o x y fun z => (hx z).trans (hy z).symm,
    the_spec o (fun x => ∀ z, mem o z x ↔ P z) h _⟩

/-- Names of the parameters, for a list of sets in a stage. -/
theorem lift_list (w : W) (ps : List (U o)) (hps : ∀ p ∈ ps, stageLt o (Val.of w) p) :
    J (∃ qs : List (WName o), qs.map (mk o) = ps ∧ ∀ q ∈ qs, o.lt q.1.stage w) := by
  induction ps with
  | nil => exact ret ⟨[], rfl, fun _ h => by cases h⟩
  | cons p ps ih =>
    jobtain ⟨qs, h1, h2⟩ := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
    jobtain ⟨n, hn, hlt⟩ := hps p List.mem_cons_self
    refine ret ⟨n :: qs, by simp [h1, hn], ?_⟩
    intro q hq
    cases hq with
    | head => exact (o.val_lt _ _).1 hlt
    | tail _ hq => exact h2 q hq

/-- Satisfaction of names at stage `w` is satisfaction in `L_w`, for the values. -/
theorem satR_transfer (w : W) (φ : Form) (env : List (WName o)) :
    SatR (Name.D o w) (Name.mem o) (Name.eqv o) φ (env.map Subtype.val) ↔
      SatR (stageLt o (Val.of w)) (mem o) Eq φ (env.map (mk o)) := by
  have s1 := SatR_map (α := WName o) (D := fun n => o.lt n.1.stage w) (Q := fun _ => True)
    (m := fun a b => Name.mem o a.1 b.1) (e := fun a b => Name.eqv o a.1 b.1)
    (D' := Name.D o w) (m' := Name.mem o) (e' := Name.eqv o) Subtype.val
    (fun _ _ => trivial) (fun x hx => ⟨x.2, hx⟩) (fun y hy => ret ⟨⟨y, hy.1⟩, hy.2, rfl⟩)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) φ env (fun _ _ => trivial)
  have s2 := SatR_map (α := WName o) (D := fun n => o.lt n.1.stage w) (Q := fun _ => True)
    (m := fun a b => Name.mem o a.1 b.1) (e := fun a b => Name.eqv o a.1 b.1)
    (D' := stageLt o (Val.of w)) (m' := mem o) (e' := Eq) (mk o)
    (fun _ _ => trivial) (fun x hx => ret ⟨x, rfl, (o.val_lt _ _).2 hx⟩)
    (fun _ => map fun ⟨n, hn, hs⟩ => ⟨n, (o.val_lt _ _).1 hs, hn⟩)
    (fun a b _ _ => (mem_mk o a b).symm) (fun a b _ _ => (mk_eq_mk o a b).symm) φ env (fun _ _ => trivial)
  exact s1.symm.trans s2

/-- **Separation at a stage given as a value**: a formula over `L_w`, with parameters in `L_w`, defines a set. -/
theorem sep (w : HasUC.Val W) (φ : Form) (ps : List (U o)) (hps : ∀ p ∈ ps, stageLt o w p) :
    ∃ x : U o, ∀ z, mem o z x ↔ stageLt o w z ∧ SatR (stageLt o w) (mem o) Eq φ (z :: ps) := by
  have := fun z : U o => SatR.closed (stageLt o w) (mem o) Eq φ (z :: ps)
  apply desc o
  jobtain ⟨w, rfl⟩ := Val.exists_of w
  jobtain ⟨qs, rfl, hq⟩ := lift_list o w ps hps
  have hwf : Name.WF o (Name.node w φ (qs.map Subtype.val)) := by
    rw [Name.WF_node]
    intro p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    exact ⟨hq q hq', q.2⟩
  refine ret ⟨mk o ⟨_, hwf⟩, fun z => ?_⟩
  jobtain ⟨k, rfl⟩ := mk_surj o z
  rw [mem_mk, Name.mem_node o hwf]
  constructor
  · intro h
    jobtain ⟨y, hy, hky, hs⟩ := h
    have e : mk o k = mk o ⟨y, hy.1⟩ := (mk_eq_mk o k ⟨y, hy.1⟩).2 hky
    rw [e]
    exact ⟨ret ⟨⟨y, hy.1⟩, rfl, (o.val_lt _ _).2 hy.2⟩, (satR_transfer o w φ (⟨y, hy.1⟩ :: qs)).1 hs⟩
  · rintro ⟨h1, h2⟩
    jobtain ⟨y, hy, hlt⟩ := h1
    rw [← hy] at h2
    exact ret ⟨y.1, ⟨y.2, (o.val_lt _ _).1 hlt⟩, (mk_eq_mk o k y).1 hy.symm,
      (satR_transfer o w φ (y :: qs)).2 h2⟩

end U

end

/-! ## `L W` and `W` themselves need not have unique choice -/

/-- **`L W` is not complete for all `A` and `W`, at `J P := (P → A) → A`**: at `A := True` a complete type has an element, and `L W`
has none when there are no stages. -/
theorem not_complete_L : ¬ ∀ (A : Prop) (W : Type u), letI := friedman A
    ∀ o : WO W, Nonempty (Complete (L o)) := by
  intro h
  letI := friedman True
  let o : WO PEmpty.{u + 1} :=
    { lt := fun a => a.elim
      lt_closed := fun a => a.elim
      wf := ⟨fun a => a.elim⟩
      trans := fun {a} => a.elim
      tri := fun a => a.elim }
  obtain ⟨c⟩ := h True PEmpty o
  let x : L o := Complete.the (fun _ => True) (fun _ => inferInstance) (fun _ => trivial)
    fun x y _ _ => (Complete.eq_closed x y).out fun _ => trivial
  obtain ⟨⟨n, _⟩, _⟩ := L.mk_surj o x
  exact n.stage.elim

/-- **If the well-order `Nat` of stages is complete at `J P := (P → A) → A`, then every proposition is decided relative
to `A`.** At `A := False` this is weak excluded middle. -/
theorem dec_of_complete_nat (A : Prop) (c : letI := friedman A; Complete Nat) (p : Prop) :
    (p → A) ∨ ((p → A) → A) := by
  letI := friedman A
  let S : Nat → Prop := fun n => (p → n = 1) ∧ ((p → J False) → n = 0)
  have hS : ∀ n, Closed (S n) := fun n => inferInstanceAs (Closed ((p → n = 1) ∧ ((p → J False) → n = 0)))
  have ex : J (∃ n, S n) := by
    jcases Truth.em p with h | h
    · exact ret ⟨1, fun _ => rfl, fun k => absurd' (k h)⟩
    · exact ret ⟨0, fun k => absurd' (h k), fun _ => rfl⟩
  have un : ∀ x y, S x → S y → x = y := by
    intro x y hx hy
    jcases Truth.em p with h | h
    · rw [hx.1 h, hy.1 h]
    · rw [hx.2 h, hy.2 h]
  have hv := Complete.the_spec S hS ex un
  by_cases h : Complete.the S hS ex un = 1
  · refine Or.inr fun hp => ?_
    have h0 := hv.2 fun k _ => hp k
    rw [h] at h0
    exact absurd h0 (by decide)
  · exact Or.inl fun hp => absurd (hv.1 hp) h

end Constructible.Modal
