/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Arithmetic

/-!
# Lookup in lists and well-founded recursion without the axiom of choice

In core the element `l[i]?` of a list and `WellFounded.fix` depend on `Classical.choice`. In the namespace
`Constructible` they are replaced:

* `List.lookupNat l i` is the element with index `i`, by recursion on the list, and `l[i]?` is notation for it. It
  is equal to `l[i]?` of core (`List.lookupNat_eq`). The lemmas on it have the names of core, in this namespace;
* `wfInduction`, `wfFix`, `wfFix_eq`: induction and recursion along a well-founded relation, by the recursor
  of `Acc`.
-/

namespace Constructible

universe u v

/-! ## Lookup -/

/-- The element with index `i`. -/
def List.lookupNat {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => List.lookupNat l i

/-- `l[i]?` is `List.lookupNat l i`. -/
@[reducible] scoped instance (priority := high) instLookup {α : Type u} :
    GetElem? (List α) Nat α fun l i => i < l.length where
  toGetElem := List.instGetElemNatLtLength
  getElem? := List.lookupNat
  getElem! l i := match List.lookupNat l i with
    | some a => a
    | none => default

namespace List

variable {α : Type u} {β : Type v}

/-- The lookup is the one of core. -/
theorem lookupNat_eq : ∀ (l : List α) (i : Nat), lookupNat l i = @getElem? _ _ _ _ _root_.List.instGetElem?NatLtLength l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => lookupNat_eq l i

@[simp] theorem getElem?_nil {i : Nat} : ([] : List α)[i]? = none := rfl
@[simp] theorem getElem?_cons_zero {a : α} {l : List α} : (a :: l)[0]? = some a := rfl
@[simp] theorem getElem?_cons_succ {a : α} {l : List α} {i : Nat} : (a :: l)[i + 1]? = l[i]? := rfl

@[simp] theorem getElem?_eq_getElem : ∀ {l : List α} {i : Nat} (h : i < l.length), l[i]? = some (l[i]'h)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, _ + 1, h => getElem?_eq_getElem (l := l) (Nat.lt_of_succ_lt_succ h)

theorem getElem?_eq_none : ∀ {l : List α} {i : Nat}, l.length ≤ i → l[i]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, _ + 1, h => getElem?_eq_none (l := l) (Nat.le_of_succ_le_succ h)

theorem getElem?_eq_some_iff {l : List α} {i : Nat} {a : α} : l[i]? = some a ↔ ∃ h : i < l.length, l[i]'h = a := by
  constructor
  · intro h
    rcases Nat.lt_or_ge i l.length with k | k
    · rw [getElem?_eq_getElem k] at h
      exact ⟨k, Option.some.inj h⟩
    · rw [getElem?_eq_none k] at h
      exact Option.noConfusion rfl (heq_of_eq h)
  · rintro ⟨h, rfl⟩
    exact getElem?_eq_getElem h

@[simp] theorem getElem?_eq_none_iff {l : List α} {i : Nat} : l[i]? = none ↔ l.length ≤ i := by
  refine ⟨fun h => ?_, getElem?_eq_none⟩
  rcases Nat.lt_or_ge i l.length with k | k
  · rw [getElem?_eq_getElem k] at h
    exact Option.noConfusion rfl (heq_of_eq h)
  · exact k

@[simp] theorem getElem?_map {f : α → β} : ∀ {l : List α} {i : Nat}, (l.map f)[i]? = l[i]?.map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => getElem?_map (l := l) (i := i)

theorem getElem?_append_left : ∀ {l l' : List α} {i : Nat}, i < l.length → (l ++ l')[i]? = l[i]?
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, l', _ + 1, h => getElem?_append_left (l := l) (l' := l') (Nat.lt_of_succ_lt_succ h)

theorem getElem?_append_right : ∀ {l l' : List α} {i : Nat}, l.length ≤ i → (l ++ l')[i]? = l'[i - l.length]?
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: l, l', i + 1, h => by
    have e : i + 1 - (a :: l).length = i - l.length := Nat.add_sub_add_right i 1 l.length
    rw [e]
    exact getElem?_append_right (l := l) (l' := l') (Nat.le_of_succ_le_succ h)

theorem getElem?_range : ∀ {n i : Nat}, i < n → (List.range n)[i]? = some i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    rw [_root_.List.range_succ]
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [getElem?_append_left (by rw [_root_.List.length_range]; exact hi)]
      exact getElem?_range hi
    · obtain rfl : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hi
      rw [getElem?_append_right (by rw [_root_.List.length_range]; exact Nat.le_refl _), _root_.List.length_range,
        Nat.sub_self]
      rfl

theorem mem_of_getElem? : ∀ {l : List α} {i : Nat} {a : α}, l[i]? = some a → a ∈ l
  | [], _, _, h => Option.noConfusion rfl (heq_of_eq h)
  | _ :: _, 0, _, h => Option.some.inj h ▸ .head _
  | _ :: l, i + 1, _, h => .tail _ (mem_of_getElem? (l := l) (i := i) h)

theorem mem_iff_getElem? {l : List α} {a : α} : a ∈ l ↔ ∃ i : Nat, l[i]? = some a := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => mem_of_getElem? h⟩
  induction h with
  | head => exact ⟨0, rfl⟩
  | tail _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, hi⟩

/-- Lists with the same elements are equal. -/
theorem ext_getElem? : ∀ {l l' : List α}, (∀ i : Nat, l[i]? = l'[i]?) → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => Option.noConfusion rfl (heq_of_eq (h 0))
  | _ :: _, [], h => Option.noConfusion rfl (heq_of_eq (h 0))
  | a :: l, b :: l', h => by
    rw [Option.some.inj (h 0 : some a = some b), ext_getElem? (l := l) (l' := l') fun i => h (i + 1)]

end List

/-! ## Well-founded recursion -/

section WellFounded

variable {α : Sort u} {r : α → α → Prop}

/-- Induction along a well-founded relation. -/
@[elab_as_elim]
theorem wfInduction (h : WellFounded r) {C : α → Prop} (a : α) (step : ∀ x, (∀ y, r y x → C y) → C x) : C a := by
  induction h.apply a with
  | intro x _ ih => exact step x ih

/-- Recursion along a well-founded relation. -/
noncomputable def wfFix (h : WellFounded r) {C : α → Sort v} (F : ∀ x, (∀ y, r y x → C y) → C x) (a : α) : C a :=
  (h.apply a).rec fun x _ ih => F x ih

/-- The equation of the recursion. -/
theorem wfFix_eq (h : WellFounded r) {C : α → Sort v} (F : ∀ x, (∀ y, r y x → C y) → C x) (a : α) :
    wfFix h F a = F a fun y _ => wfFix h F y := by
  unfold wfFix
  cases h.apply a
  rfl

end WellFounded

end Constructible
