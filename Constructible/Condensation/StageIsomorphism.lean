/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.ZF

/-!
# The stages of two universes with similar orders are isomorphic

`M₁` and `M₂` are two universes of constructible sets relative to `[Truth]`, over two orders of stages.

* `SatR_iso`: satisfaction is preserved by an isomorphism, given as a relation total on both sides;
* `Sim M₁ M₂ u z`: `u` and `z` have the same members, hereditarily. It is the least closed relation that
  holds of `u` and `z` when every member of one has a partner in the other;
* `sim_func`, `sim_mem`: `Sim` is functional in both directions and preserves membership;
* `StageSim M₁ M₂ v₁ v₂`: every set of `L_{v₁}` has a partner in `L_{v₂}` and conversely;
* `exists_sim`: if every stage below `v₂` is similar to a stage with `P`, every set of `L_{v₂}` has a partner;
* `stageSim_of`: **stages with similar initial segments are similar**.

Counterpart: Devlin, *Constructibility*, II.2.4 (`L_α` is absolute: it depends on the order type of `α` only).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Rel

open Hierarchy (Form)
open Truth

/-- **Satisfaction is preserved by isomorphisms.** The valuation is a list of partners. -/
theorem SatR_iso [Truth] {α β : Type u} {D₁ : α → Prop} {D₂ : β → Prop} {m₁ : α → α → Prop} {m₂ : β → β → Prop}
    (I : α → β → Prop) (h₁ : ∀ x, D₁ x → J (∃ y, D₂ y ∧ I x y)) (h₂ : ∀ y, D₂ y → J (∃ x, D₁ x ∧ I x y))
    (hm : ∀ x x' y y', I x y → I x' y' → (m₁ x x' ↔ m₂ y y'))
    (he : ∀ x x' y y', I x y → I x' y' → (x = x' ↔ y = y')) (φ : Form) :
    ∀ l : List (α × β), (∀ p ∈ l, I p.1 p.2) →
      (SatR D₁ m₁ Eq φ (l.map Prod.fst) ↔ SatR D₂ m₂ Eq φ (l.map Prod.snd)) := by
  have at_ : ∀ (r₁ : α → α → Prop) (r₂ : β → β → Prop),
      (∀ x x' y y', I x y → I x' y' → (r₁ x x' ↔ r₂ y y')) → ∀ (i j : Nat) (l : List (α × β)), (∀ p ∈ l, I p.1 p.2) →
      (J (∃ x y, (l.map Prod.fst)[i]? = some x ∧ (l.map Prod.fst)[j]? = some y ∧ r₁ x y) ↔
        J (∃ x y, (l.map Prod.snd)[i]? = some x ∧ (l.map Prod.snd)[j]? = some y ∧ r₂ x y)) := by
    intro r₁ r₂ hr i j l hl
    simp only [List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · refine map ?_
      rintro ⟨_, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, h⟩
      exact ⟨_, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩,
        (hr _ _ _ _ (hl p (List.mem_of_getElem? hp)) (hl q (List.mem_of_getElem? hq))).1 h⟩
    · refine map ?_
      rintro ⟨_, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, h⟩
      exact ⟨_, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩,
        (hr _ _ _ _ (hl p (List.mem_of_getElem? hp)) (hl q (List.mem_of_getElem? hq))).2 h⟩
  induction φ with
  | mem i j => exact fun l hl => at_ m₁ m₂ hm i j l hl
  | eq i j => exact fun l hl => at_ Eq Eq he i j l hl
  | neg φ ih => exact fun l hl => imp_congr (ih l hl) Iff.rfl
  | and φ ψ ih₁ ih₂ => exact fun l hl => and_congr (ih₁ l hl) (ih₂ l hl)
  | ex φ ih =>
    intro l hl
    have hl' : ∀ x y, I x y → ∀ p ∈ (x, y) :: l, I p.1 p.2 := by
      intro x y hxy p hp
      cases hp with
      | head => exact hxy
      | tail _ hp => exact hl p hp
    constructor
    · exact fun h => bind h fun ⟨x, hx, hs⟩ => map (fun ⟨y, hy, hxy⟩ => ⟨y, hy, (ih ((x, y) :: l) (hl' x y hxy)).1 hs⟩)
        (h₁ x hx)
    · exact fun h => bind h fun ⟨y, hy, hs⟩ => map (fun ⟨x, hx, hxy⟩ => ⟨x, hx, (ih ((x, y) :: l) (hl' x y hxy)).2 hs⟩)
        (h₂ y hy)

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V₁ S₁ V₂ S₂ : Type u} (M₁ : Univ V₁ S₁) (M₂ : Univ V₂ S₂)

/-! ## Similar sets -/

/-- Every member of `u` has a partner in `z` and conversely. -/
def SimStep (C : S₁ → S₂ → Prop) (u : S₁) (z : S₂) : Prop :=
  (∀ u', M₁.mem u' u → J (∃ z', M₂.mem z' z ∧ C u' z')) ∧ ∀ z', M₂.mem z' z → J (∃ u', M₁.mem u' u ∧ C u' z')

instance (C : S₁ → S₂ → Prop) (u : S₁) (z : S₂) : Closed (SimStep M₁ M₂ C u z) :=
  inferInstanceAs (Closed ((∀ _, _ → J _) ∧ ∀ _, _ → J _))

/-- **`u` and `z` have the same members, hereditarily**: the least closed relation with `SimStep`. -/
def Sim (u : S₁) (z : S₂) : Prop :=
  ∀ C : S₁ → S₂ → Prop, (∀ u z, Closed (C u z)) → (∀ u z, SimStep M₁ M₂ C u z → C u z) → C u z

instance (u : S₁) (z : S₂) : Closed (Sim M₁ M₂ u z) :=
  ⟨fun h C hC hs => (hC u z).out (map (fun h => h C hC hs) h)⟩

variable {M₁ M₂}

theorem SimStep.mono {C C' : S₁ → S₂ → Prop} (h : ∀ u z, C u z → C' u z) {u : S₁} {z : S₂}
    (hs : SimStep M₁ M₂ C u z) : SimStep M₁ M₂ C' u z :=
  ⟨fun u' hu' => map (fun ⟨z', hz', k⟩ => ⟨z', hz', h _ _ k⟩) (hs.1 u' hu'),
    fun z' hz' => map (fun ⟨u', hu', k⟩ => ⟨u', hu', h _ _ k⟩) (hs.2 z' hz')⟩

theorem sim_mk {u : S₁} {z : S₂} (h : SimStep M₁ M₂ (Sim M₁ M₂) u z) : Sim M₁ M₂ u z := fun C hC hs =>
  hs u z (h.mono fun _ _ k => k C hC hs)

theorem sim_inv {u : S₁} {z : S₂} (h : Sim M₁ M₂ u z) : SimStep M₁ M₂ (Sim M₁ M₂) u z :=
  h (SimStep M₁ M₂ (Sim M₁ M₂)) (fun _ _ => inferInstance) fun _ _ k => k.mono fun _ _ => sim_mk

theorem sim_symm {u : S₁} {z : S₂} (h : Sim M₁ M₂ u z) : Sim M₂ M₁ z u :=
  h (fun u z => Sim M₂ M₁ z u) (fun _ _ => inferInstance) fun _ _ k => sim_mk ⟨k.2, k.1⟩

/-- **A set has at most one partner.** -/
theorem sim_func {u : S₁} {z z' : S₂} (h : Sim M₁ M₂ u z) : Sim M₁ M₂ u z' → z = z' := by
  have := M₂.eqS_closed
  refine h (fun u z => ∀ z', Sim M₁ M₂ u z' → z = z') (fun _ _ => inferInstance) (fun u z k z' hz' => ?_) z'
  have hi := sim_inv hz'
  refine M₂.ext _ _ fun t => ⟨fun ht => ?_, fun ht => ?_⟩
  · jobtain ⟨u', hu', hC⟩ := k.2 t ht
    jobtain ⟨t', ht', hs⟩ := hi.1 u' hu'
    exact hC t' hs ▸ ht'
  · jobtain ⟨u', hu', hs⟩ := hi.2 t ht
    jobtain ⟨t', ht', hC⟩ := k.1 u' hu'
    exact hC t hs ▸ ht'

theorem sim_mem {u u' : S₁} {z z' : S₂} (h : Sim M₁ M₂ u z) (h' : Sim M₁ M₂ u' z') :
    M₁.mem u u' ↔ M₂.mem z z' := by
  constructor
  · intro hu
    jobtain ⟨t, ht, hs⟩ := (sim_inv h').1 u hu
    exact sim_func hs h ▸ ht
  · intro hz
    jobtain ⟨t, ht, hs⟩ := (sim_inv h').2 z hz
    exact sim_func (sim_symm hs) (sim_symm h) ▸ ht

theorem sim_eq {u u' : S₁} {z z' : S₂} (h : Sim M₁ M₂ u z) (h' : Sim M₁ M₂ u' z') : u = u' ↔ z = z' :=
  ⟨fun e => sim_func h (e ▸ h'), fun e => sim_func (sim_symm h) (e ▸ sim_symm h')⟩

/-! ## Similar stages -/

variable (M₁ M₂)

/-- Every set of `L_{v₁}` has a partner in `L_{v₂}` and conversely. -/
def StageSim (v₁ : V₁) (v₂ : V₂) : Prop :=
  (∀ u, M₁.stageLt v₁ u → J (∃ z, M₂.stageLt v₂ z ∧ Sim M₁ M₂ u z)) ∧
    ∀ z, M₂.stageLt v₂ z → J (∃ u, M₁.stageLt v₁ u ∧ Sim M₁ M₂ u z)

instance (v₁ : V₁) (v₂ : V₂) : Closed (StageSim M₁ M₂ v₁ v₂) :=
  inferInstanceAs (Closed ((∀ _, _ → J _) ∧ ∀ _, _ → J _))

variable {M₁ M₂}

theorem StageSim.symm {v₁ : V₁} {v₂ : V₂} (h : StageSim M₁ M₂ v₁ v₂) : StageSim M₂ M₁ v₂ v₁ :=
  ⟨fun z hz => map (fun ⟨u, hu, hs⟩ => ⟨u, hu, sim_symm hs⟩) (h.2 z hz),
    fun u hu => map (fun ⟨z, hz, hs⟩ => ⟨z, hz, sim_symm hs⟩) (h.1 u hu)⟩

/-- A list of sets of a similar stage has a list of partners. -/
theorem StageSim.list {v₁ : V₁} {v₂ : V₂} (h : StageSim M₁ M₂ v₁ v₂) : ∀ ps : List S₂, (∀ p ∈ ps, M₂.stageLt v₂ p) →
    J (∃ l : List (S₁ × S₂), l.map Prod.snd = ps ∧ ∀ q ∈ l, M₁.stageLt v₁ q.1 ∧ Sim M₁ M₂ q.1 q.2)
  | [], _ => ret ⟨[], rfl, fun _ h => nomatch h⟩
  | p :: ps, hps => by
    jobtain ⟨u, hu, hs⟩ := h.2 p (hps p List.mem_cons_self)
    jobtain ⟨l, rfl, hl⟩ := StageSim.list h ps fun q hq => hps q (List.mem_cons_of_mem _ hq)
    refine ret ⟨(u, p) :: l, rfl, fun q hq => ?_⟩
    cases hq with
    | head => exact ⟨hu, hs⟩
    | tail _ hq => exact hl q hq

/-- **If every stage below `v₂` is similar to a stage with `P`, every set of `L_{v₂}` has a partner**, defined
over a stage with `P`. -/
theorem exists_sim {P : V₁ → Prop} {v₂ : V₂}
    (h : ∀ w₂, M₂.o.lt w₂ v₂ → J (∃ w₁, P w₁ ∧ StageSim M₁ M₂ w₁ w₂)) {z : S₂} (hz : M₂.stageLt v₂ z) :
    J (∃ u w₁, P w₁ ∧ (∀ v₁, M₁.o.lt w₁ v₁ → M₁.stageLt v₁ u) ∧ Sim M₁ M₂ u z) := by
  jobtain ⟨n, rfl, hn⟩ := hz
  obtain ⟨φ, qs, hnd⟩ := M₂.isNode_exists n
  have hd := M₂.defines_denote hnd
  jobtain ⟨w₁, hP, hI⟩ := h _ hn
  jobtain ⟨l, hl, hl'⟩ := hI.list _ hd.1
  jobtain ⟨u, hu, hust⟩ := M₁.exists_defines w₁ φ (l.map Prod.fst) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hl' q hq).1
  have hsat : ∀ u' z', Sim M₁ M₂ u' z' →
      (M₁.Sat w₁ φ (u' :: l.map Prod.fst) ↔ M₂.Sat (M₂.stage n) φ (z' :: qs.map M₂.denote)) := by
    intro u' z' hs
    rw [← hl]
    exact SatR_iso (Sim M₁ M₂) hI.1 hI.2 (fun _ _ _ _ => sim_mem) (fun _ _ _ _ => sim_eq) φ ((u', z') :: l) (by
      intro p hp
      cases hp with
      | head => exact hs
      | tail _ hp => exact (hl' p hp).2)
  refine ret ⟨u, w₁, hP, hust, sim_mk ⟨fun u' hu' => ?_, fun z' hz' => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hu.2 u').1 hu'
    exact map (fun ⟨z', hz', hs⟩ => ⟨z', (hd.2 z').2 ⟨hz', (hsat u' z' hs).1 h2⟩, hs⟩) (hI.1 u' h1)
  · obtain ⟨h1, h2⟩ := (hd.2 z').1 hz'
    exact map (fun ⟨u', hu', hs⟩ => ⟨u', (hu.2 u').2 ⟨hu', (hsat u' z' hs).2 h2⟩, hs⟩) (hI.2 z' h1)

/-- **Stages with similar initial segments are similar**: `E` relates stages so that the stages below two related
ones are related, in both directions. -/
theorem stageSim_of {E : V₁ → V₂ → Prop}
    (fwd : ∀ v₁ v₂ w₁, E v₁ v₂ → M₁.o.lt w₁ v₁ → J (∃ w₂, M₂.o.lt w₂ v₂ ∧ E w₁ w₂))
    (bwd : ∀ v₁ v₂ w₂, E v₁ v₂ → M₂.o.lt w₂ v₂ → J (∃ w₁, M₁.o.lt w₁ v₁ ∧ E w₁ w₂)) (v₂ : V₂) :
    ∀ v₁, E v₁ v₂ → StageSim M₁ M₂ v₁ v₂ := by
  refine M₂.o.wf.induction (C := fun v₂ => ∀ v₁, E v₁ v₂ → StageSim M₁ M₂ v₁ v₂) v₂ fun v₂ ih v₁ hE => ⟨?_, ?_⟩
  · intro u hu
    refine map (fun ⟨z, w₂, hw₂, hst, hs⟩ => ⟨z, hst v₂ hw₂, sim_symm hs⟩)
      (exists_sim (M₁ := M₂) (M₂ := M₁) (P := fun w₂ => M₂.o.lt w₂ v₂) (fun w₁ hw₁ => ?_) hu)
    exact map (fun ⟨w₂, hw₂, hE'⟩ => ⟨w₂, hw₂, (ih w₂ hw₂ w₁ hE').symm⟩) (fwd v₁ v₂ w₁ hE hw₁)
  · intro z hz
    refine map (fun ⟨u, w₁, hw₁, hst, hs⟩ => ⟨u, hst v₁ hw₁, hs⟩)
      (exists_sim (P := fun w₁ => M₁.o.lt w₁ v₁) (fun w₂ hw₂ => ?_) hz)
    exact map (fun ⟨w₁, hw₁, hE'⟩ => ⟨w₁, hw₁, ih w₂ hw₂ w₁ hE'⟩) (bwd v₁ v₂ w₂ hE hw₂)

end Constructible.Univ
