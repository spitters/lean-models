/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.WellOrder.Canonical
import Constructible.WellOrder.Universe.OverStage
import Constructible.Reflection
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Logic.Small.List

/-!
# The constructible hierarchy along the ordinals of a universe

The well-order of `Ordinal.{u}` satisfies the hypotheses on the stages that the theorems of this library take: the
stages are unbounded, the limit stages are unbounded, every sequence of stages is bounded, and collection holds for
the lists and for the subclasses of a stage. The reason is that each stage is small: `L_w` is the image of the names
over the ordinals below `w`.

* `ordinalWO`: the well-order; `small_stage`: its stages are small;
* `L.collects_ordinal`, `L.collectsPow_ordinal`, `L.seqBounded_ordinal`, `ordinalWO_unbounded`,
  `ordinalWO_limit_unbounded`: the hypotheses;
* `L.condensation_ordinal`, `L.reflection_ordinal`, `L.separation_ordinal`, `L.replacement_ordinal`,
  `L.powerSet_ordinal`, `L.exists_wellOrder_ordinal`, `L.cardSucc_le_power_ordinal`: the theorems at this well-order,
  without hypotheses on the stages;
* `WO.toModal`: a well-order is one relative to every modality;
* `condensation_ordinal_modal`, `exists_orderSet_ordinal_modal`: the theorems on `UnivC` at
  `UnivC.values ordinalWO.toModal`.

This module uses the axiom of choice, through the theory of ordinals in Mathlib and for `em` and `uc`.
-/

set_option linter.concreteInstances false

universe u

open Ordinal

namespace Constructible.Hierarchy

/-! ## Names along a map of the stages -/

namespace Name

variable {V W : Type*} (f : V → W)

mutual
/-- The name with its stages mapped along `f`. -/
def map : Name V → Name W
  | node w φ ps => node (f w) φ (mapL ps)
/-- The names of a list with their stages mapped along `f`. -/
def mapL : List (Name V) → List (Name W)
  | [] => []
  | p :: ps => map p :: mapL ps
end

mutual
/-- A well-formed name of stage below `w` comes from the stages below `w`. -/
theorem exists_map (o : WO W) (w : W) (hf : ∀ v, o.lt v w → ∃ x, f x = v) :
    ∀ n : Name W, WF o n → o.lt n.stage w → ∃ m, map f m = n
  | node v φ ps, h, hv => by
    obtain ⟨x, hx⟩ := hf v hv
    obtain ⟨qs, hq⟩ := exists_mapL o w hf ps v hv ((WF_node o).1 h)
    exact ⟨node x φ qs, by rw [map, hx, hq]⟩
/-- The same for the parameters of a name of stage below `w`. -/
theorem exists_mapL (o : WO W) (w : W) (hf : ∀ v, o.lt v w → ∃ x, f x = v) :
    ∀ (ps : List (Name W)) (v : W), o.lt v w → (∀ p ∈ ps, o.lt p.stage v ∧ WF o p) → ∃ qs, mapL f qs = ps
  | [], _, _, _ => ⟨[], by rw [mapL]⟩
  | p :: ps, v, hv, h => by
    have hp := h p List.mem_cons_self
    obtain ⟨m, hm⟩ := exists_map o w hf p hp.2 (o.trans hp.1 hv)
    obtain ⟨qs, hq⟩ := exists_mapL o w hf ps v hv fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨m :: qs, by rw [mapL, hm, hq]⟩
end

end Name

/-! ## The ordinals as stages -/

/-- The well-order of the ordinals of a universe. -/
def ordinalWO : WO Ordinal.{u} where
  lt := (· < ·)
  wf := wellFounded_lt
  trans := lt_trans
  tri := lt_trichotomy

/-- The stages are unbounded. -/
theorem ordinalWO_unbounded (v : Ordinal.{u}) : ∃ w, ordinalWO.lt v w := ⟨v + 1, lt_add_one v⟩

/-- `v + ω` is a limit stage. -/
theorem ordinalWO_isLimit_add (v : Ordinal.{u}) : ordinalWO.IsLimit (v + ω) := fun a ha =>
  ⟨a + 1, lt_add_one a, (isSuccLimit_add v isSuccLimit_omega0).add_one_lt ha⟩

/-- The limit stages are unbounded. -/
theorem ordinalWO_limit_unbounded (v : Ordinal.{u}) : ∃ μ, ordinalWO.lt v μ ∧ ordinalWO.IsLimit μ :=
  ⟨v + ω, lt_add_of_pos_right v omega0_pos, ordinalWO_isLimit_add v⟩

/-- Between a stage below `ω ^ 2` and `ω ^ 2` lies a limit stage. -/
theorem ordinalWO_limit_lt {v : Ordinal.{u}} (hv : v < ω ^ (2 : Ordinal.{u})) :
    ∃ l, ordinalWO.IsLimit l ∧ v < l ∧ l < ω ^ (2 : Ordinal.{u}) :=
  ⟨v + ω, ordinalWO_isLimit_add v, lt_add_of_pos_right v omega0_pos,
    isPrincipal_add_omega0_opow 2 hv (by
      simpa using (opow_lt_opow_iff_right one_lt_omega0).2 (one_lt_two (α := Ordinal.{u})))⟩

namespace L

/-- **The stages are small.** -/
instance small_stage (w : Ordinal.{u}) : Small.{u} {x : L ordinalWO.{u} // stageLt ordinalWO w x} := by
  let f : Shrink.{u} (Set.Iio w) → Ordinal.{u} := fun x => ((equivShrink _).symm x).1
  have hf : ∀ v, ordinalWO.lt v w → ∃ x, f x = v := fun v hv =>
    ⟨equivShrink _ ⟨v, hv⟩, by simp [f]⟩
  have h1 : Small.{u} {n : WName ordinalWO.{u} // ordinalWO.lt n.1.stage w} := by
    have h0 : Small.{u} {m : Name Ordinal.{u} // ∃ x, Name.map f x = m} :=
      small_of_surjective (f := fun x => ⟨Name.map f x, x, rfl⟩) (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
    exact small_of_injective
      (f := fun n => (⟨n.1.1, Name.exists_map f ordinalWO w hf n.1.1 n.1.2 n.2⟩ : {m // ∃ x, Name.map f x = m}))
      fun n m h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  exact small_of_surjective (f := fun n : {n : WName ordinalWO.{u} // ordinalWO.lt n.1.stage w} =>
    (⟨mk _ n.1, n.1, rfl, n.2⟩ : {x : L ordinalWO.{u} // stageLt ordinalWO w x})) (by
      rintro ⟨x, n, hn, hlt⟩
      exact ⟨⟨n, hlt⟩, Subtype.ext hn⟩)

/-- A family of ordinals over a small type is bounded. -/
theorem exists_bound {ι : Type*} [Small.{u} ι] (f : ι → Ordinal.{u}) : ∃ b, ∀ i, f i ≤ b := by
  obtain ⟨b, hb⟩ := bddAbove_of_small (s := Set.range f)
  exact ⟨b, fun i => hb ⟨i, rfl⟩⟩

/-- The non-strict order of the stages. -/
theorem ordinalWO_le {a b : Ordinal.{u}} : ordinalWO.le a b ↔ a ≤ b := le_iff_lt_or_eq.symm

/-- **Collection** over the lists of a stage. -/
theorem collects_ordinal : Collects ordinalWO.{u} := by
  intro u R h
  have h' : ∀ v : List {x // stageLt ordinalWO u x}, ∃ s, R (v.map Subtype.val) s := fun v =>
    h _ fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact y.2
  choose s hs using h'
  obtain ⟨b, hb⟩ := exists_bound s
  refine ⟨b, fun v hv => ?_⟩
  lift v to List {x // stageLt ordinalWO u x} using hv
  exact ⟨s v, ordinalWO_le.2 (hb v), hs v⟩

/-- **Collection** over the subclasses of a stage. -/
theorem collectsPow_ordinal : CollectsPow ordinalWO.{u} := by
  intro u R h
  choose s hs using h
  obtain ⟨b, hb⟩ := exists_bound fun Q : Set {x // stageLt ordinalWO u x} => s fun z => ∃ h, ⟨z, h⟩ ∈ Q
  refine ⟨b, fun P hP => ⟨s P, ordinalWO_le.2 ?_, hs P⟩⟩
  have e : P = fun z => ∃ h : stageLt ordinalWO u z, P z :=
    funext fun z => propext ⟨fun h => ⟨hP z h, h⟩, fun h => h.2⟩
  rw [e]
  exact hb {x | P x.1}

/-- Every sequence of stages is bounded. -/
theorem seqBounded_ordinal : SeqBounded ordinalWO.{u} := by
  intro f
  obtain ⟨b, hb⟩ := exists_bound f
  exact ⟨b + 1, fun n => lt_of_le_of_lt (hb n) (lt_add_one b)⟩

/-! ## The theorems at the ordinals -/

/-- Unique choice, from the axiom of choice. -/
noncomputable def ucOfChoice (α : Type*) (_ : Subsingleton α) (h : Nonempty α) : α := Classical.choice h

/-- **Condensation** along the ordinals. -/
theorem condensation_ordinal : CondensationIso ordinalWO.{u} :=
  condensation Classical.em ordinalWO_unbounded ucOfChoice

/-- **Reflection** along the ordinals. -/
theorem reflection_ordinal (φ : Form) (w₀ : Ordinal.{u}) :
    ∃ w, ordinalWO.le w₀ w ∧ Reflects ordinalWO φ w :=
  reflection _ Classical.em ucOfChoice ordinalWO_unbounded collects_ordinal seqBounded_ordinal φ w₀

/-- **Separation** for every formula, along the ordinals. -/
theorem separation_ordinal (φ : Form) (a : List (L ordinalWO.{u})) (x : L ordinalWO.{u}) :
    ∃ y, ∀ z, mem _ z y ↔ mem _ z x ∧ SatR (fun _ => True) (mem _) Eq φ (z :: a) :=
  separation _ Classical.em ucOfChoice ordinalWO_unbounded collects_ordinal seqBounded_ordinal φ a x

/-- **Replacement** for every formula, along the ordinals. -/
theorem replacement_ordinal (φ : Form) (a : List (L ordinalWO.{u})) (x : L ordinalWO.{u})
    (hfun : ∀ z y y', mem _ z x → SatR (fun _ => True) (mem _) Eq φ (y :: z :: a) →
      SatR (fun _ => True) (mem _) Eq φ (y' :: z :: a) → y = y') :
    ∃ r, ∀ y, mem _ y r ↔ ∃ z, mem _ z x ∧ SatR (fun _ => True) (mem _) Eq φ (y :: z :: a) :=
  replacement _ Classical.em ucOfChoice ordinalWO_unbounded collects_ordinal seqBounded_ordinal φ a x hfun

/-- **Power set**, along the ordinals. -/
theorem powerSet_ordinal (x : L ordinalWO.{u}) : ∃ p, ∀ y, mem _ y p ↔ Subset _ y x :=
  powerSet _ Classical.em ordinalWO_unbounded collectsPow_ordinal x

/-- **Every set has a well-order in `L`**, along the ordinals. -/
theorem exists_wellOrder_ordinal (x : L ordinalWO.{u}) : ∃ R, IsLtSetOn x R :=
  exists_wellOrder Classical.em ordinalWO_unbounded ucOfChoice ordinalWO_limit_unbounded x

/-- **`κ⁺ ≤ 2^κ` in `L`**, along the ordinals. -/
theorem cardSucc_le_power_ordinal {κ ρ : L ordinalWO.{u}} (h : IsCardSucc κ ρ) : LePow _ ρ κ :=
  cardSucc_le_power Classical.em ordinalWO_unbounded ucOfChoice collects_ordinal collectsPow_ordinal
    ordinalWO_limit_unbounded h

end L

/-! ## Relative to a modality -/

open Truth

/-- **A well-order is one relative to every modality.** -/
def WO.toModal [Truth] {W : Type u} (o : WO W) : Modal.WO W where
  lt a b := J (o.lt a b)
  lt_closed _ _ := inferInstance
  wf := ⟨fun x C hC hs => o.wf.induction (C := C) x fun x ih => hs x fun y hy => by
    have := hC y
    jobtain hy := hy
    exact ih y hy⟩
  trans h1 h2 := bind h1 fun h1 => map (o.trans h1) h2
  tri a b := ret ((o.tri a b).imp ret (Or.imp_right ret))

/-- The stages `ordinalWO.toModal` are unbounded. -/
theorem ordinal_unbounded_modal [Truth] (v : Ordinal.{u}) : J (∃ w, ordinalWO.toModal.lt v w) :=
  ret ((ordinalWO_unbounded v).imp fun _ h => ret h)

/-- `ω ^ 2` is a limit of limit stages, relative to every modality with unique choice. -/
theorem ordinal_isLimitOfLimits_modal [Truth] [HasUC.{u + 1}] :
    (UnivC.values ordinalWO.{u}.toModal).toUniv.IsLimitOfLimits (Val.of (ω ^ (2 : Ordinal.{u}))) := by
  intro w hw
  jobtain ⟨v, rfl⟩ := Val.exists_of w
  jobtain hv := (ordinalWO.{u}.toModal.val_lt _ _).1 hw
  obtain ⟨l, hl, hvl, hl2⟩ := ordinalWO_limit_lt hv
  refine ret ⟨Val.of l, fun a ha => ?_, (ordinalWO.toModal.val_lt _ _).2 (ret hvl),
    (ordinalWO.toModal.val_lt _ _).2 (ret hl2)⟩
  jobtain ⟨a, rfl⟩ := Val.exists_of a
  jobtain ha := (ordinalWO.{u}.toModal.val_lt _ _).1 ha
  obtain ⟨b, hab, hbl⟩ := hl a ha
  exact ret ⟨Val.of b, (ordinalWO.toModal.val_lt _ _).2 (ret hab), (ordinalWO.toModal.val_lt _ _).2 (ret hbl)⟩

/-- **The order of `L_{ω ^ 2}` is a set**, relative to every modality with unique choice. -/
theorem exists_orderSet_ordinal_modal [Truth] [HasUC.{u + 1}] :
    J (∃ R, (UnivC.values ordinalWO.{u}.toModal).toUniv.ExactLt (Val.of (ω ^ (2 : Ordinal.{u}))) R) := by
  refine UnivC.exists_orderSet _ (Modal.val_noLast _ ordinal_unbounded_modal) (fun a ha => ?_)
    ordinal_isLimitOfLimits_modal ⟨Val.of 0, (ordinalWO.toModal.val_lt _ _).2 (ret (opow_pos 2 omega0_pos))⟩
  jobtain ⟨l, _, hal, hl⟩ := ordinal_isLimitOfLimits_modal a ha
  exact ret ⟨l, hal, hl⟩

/-- **Condensation relative to every modality** with unique choice, along the ordinals. -/
theorem condensation_ordinal_modal [Truth] [HasUC.{u + 1}] :
    (UnivC.values ordinalWO.{u}.toModal).CondensationIso :=
  UnivC.condensation_values _ ordinal_unbounded_modal

end Constructible.Hierarchy
