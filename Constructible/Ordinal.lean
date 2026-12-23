/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Nat

/-!
# The von Neumann ordinals of `L W` and the stages indexed by them

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`.

A set `x` is an ordinal (`Univ.IsOrd`) when it is transitive and `∈` restricted to its
members is transitive and trichotomous; well-foundedness holds for every set (`mem_wf`), so these
are the transitive sets well-ordered by `∈`. The formula `fOrd` expresses `IsOrd v₀` with
quantifiers over a stage, and is absolute for every stage because the stages are transitive
(`sat_fOrd_iff`). The ordinal of the stage `w` is `ordL w`, defined over `w` by `fOrd`: the set of
the ordinals in `L_w` (`mem_ordL`). Main results:

* `Univ.ord_iso`: `w ↦ ordL w` is an order isomorphism from the stages onto the ordinals ordered by
  `∈`: it is strictly monotone and reflects the order, and every ordinal is some `ordL w`;
* `UnivC.ordEquiv : V ≃ {x // IsOrd x}` (the inverse by unique choice for the stages), with
  `UnivC.ordEquiv_lt_iff`;
* `stageSet w`, the set `L_w` as an element of the universe (defined over `w` by `v₀ = v₀`), and
  `UnivC.stageOfOrd β`, the stage `L_β` indexed by an ordinal `β`
  (`UnivC.mem_stageOfOrd`, `UnivC.stageOfOrd_ordL`).

The proof is one induction on `w` proving that `ordL w` is an ordinal and that every ordinal of
stage below `w` is `ordL v` for some `v < w`; the second half takes the least `v` with
`ordL v ∉ z` (by excluded middle) and compares by extensionality.

Counterpart: in Gödel's `L`, `L_α ∩ Ord = α` and `L_α ∈ L_{α+1}` (Devlin, *Constructibility*,
II.2; Jech, *Set Theory*, Lemma 13.2); in Isabelle/ZF (Paulson, `L_axioms.thy`, `Normal.thy`)
`Ord(i) ⟹ i ∈ L` is proved inside ZF. Here the ordinals of `W` are a given well-order and the
statement is that the internal ordinals of `L W` recover it.
-/

set_option linter.concreteInstances false

universe u

/-! ## The formula of ordinals -/

namespace Constructible.Rel

open Truth

section Atoms

variable [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop} [∀ x y, Closed (m x y)]

theorem SatR_mem12 (a b c : α) (v : List α) :
    SatR D m e (.mem 1 2) (a :: b :: c :: v) ↔ m b c := SatR_mem_at rfl rfl
theorem SatR_mem10 (a b : α) (v : List α) :
    SatR D m e (.mem 1 0) (a :: b :: v) ↔ m b a := SatR_mem_at rfl rfl
theorem SatR_mem03 (a b c d : α) (v : List α) :
    SatR D m e (.mem 0 3) (a :: b :: c :: d :: v) ↔ m a d := SatR_mem_at rfl rfl
theorem SatR_mem13 (a b c d : α) (v : List α) :
    SatR D m e (.mem 1 3) (a :: b :: c :: d :: v) ↔ m b d := SatR_mem_at rfl rfl
theorem SatR_mem23 (a b c d : α) (v : List α) :
    SatR D m e (.mem 2 3) (a :: b :: c :: d :: v) ↔ m c d := SatR_mem_at rfl rfl
theorem SatR_mem21 (a b c : α) (v : List α) :
    SatR D m e (.mem 2 1) (a :: b :: c :: v) ↔ m c b := SatR_mem_at rfl rfl
theorem SatR_mem20 (a b c : α) (v : List α) :
    SatR D m e (.mem 2 0) (a :: b :: c :: v) ↔ m c a := SatR_mem_at rfl rfl

omit [∀ x y, Closed (m x y)] in
theorem SatR_eq10 [∀ x y, Closed (e x y)] (a b : α) (v : List α) :
    SatR D m e (.eq 1 0) (a :: b :: v) ↔ e b a := SatR_eq_at rfl rfl

end Atoms

end Constructible.Rel

namespace Constructible.Hierarchy

section Atoms

variable {α : Type u} {D : α → Prop} {m e : α → α → Prop}

theorem SatR_mem12 (a b c : α) (v : List α) :
    SatR D m e (.mem 1 2) (a :: b :: c :: v) ↔ m b c := SatR_mem_at rfl rfl
theorem SatR_mem10 (a b : α) (v : List α) :
    SatR D m e (.mem 1 0) (a :: b :: v) ↔ m b a := SatR_mem_at rfl rfl
theorem SatR_eq10 (a b : α) (v : List α) :
    SatR D m e (.eq 1 0) (a :: b :: v) ↔ e b a := SatR_eq_at rfl rfl
theorem SatR_mem03 (a b c d : α) (v : List α) :
    SatR D m e (.mem 0 3) (a :: b :: c :: d :: v) ↔ m a d := SatR_mem_at rfl rfl
theorem SatR_mem13 (a b c d : α) (v : List α) :
    SatR D m e (.mem 1 3) (a :: b :: c :: d :: v) ↔ m b d := SatR_mem_at rfl rfl
theorem SatR_mem23 (a b c d : α) (v : List α) :
    SatR D m e (.mem 2 3) (a :: b :: c :: d :: v) ↔ m c d := SatR_mem_at rfl rfl
theorem SatR_mem21 (a b c : α) (v : List α) :
    SatR D m e (.mem 2 1) (a :: b :: c :: v) ↔ m c b := SatR_mem_at rfl rfl
theorem SatR_mem20 (a b c : α) (v : List α) :
    SatR D m e (.mem 2 0) (a :: b :: c :: v) ↔ m c a := SatR_mem_at rfl rfl

end Atoms

/-- `v₀` is transitive: `∀ a b, b ∈ a → a ∈ v₀ → b ∈ v₀`. -/
def fTrans : Form := .all (.all (.imp (.and (.mem 0 1) (.mem 1 2)) (.mem 0 2)))

/-- `∈` is transitive on the members of `v₀`. -/
def fTransRel : Form :=
  .all (.all (.all (.imp
    (.and (.mem 2 3) (.and (.mem 1 3) (.and (.mem 0 3) (.and (.mem 2 1) (.mem 1 0)))))
    (.mem 2 0))))

/-- `∈` is trichotomous on the members of `v₀`. -/
def fTri : Form :=
  .all (.all (.imp (.and (.mem 1 2) (.mem 0 2)) (.or (.mem 1 0) (.or (.eq 1 0) (.mem 0 1)))))

/-- `v₀` is a von Neumann ordinal. -/
def fOrd : Form := .and fTrans (.and fTransRel fTri)

end Constructible.Hierarchy

namespace Constructible.Univ

open Hierarchy (Form fTrans fTransRel fTri fOrd)
open Truth Rel

section

variable [Truth] {V S : Type u} (M : Univ V S)

/-- `x` is transitive. -/
def IsTrans (x : S) : Prop := ∀ a b, M.mem b a → M.mem a x → M.mem b x

/-- **Von Neumann ordinals**: transitive sets on whose members `∈` is transitive and
trichotomous (it is well founded on every set, `mem_wf`). -/
def IsOrd (x : S) : Prop :=
  M.IsTrans x ∧
    (∀ a b c, M.mem a x → M.mem b x → M.mem c x → M.mem a b → M.mem b c → M.mem a c) ∧
    (∀ a b, M.mem a x → M.mem b x → J (M.mem a b ∨ a = b ∨ M.mem b a))

instance (x : S) : Closed (M.IsTrans x) := inferInstanceAs (Closed (∀ a b, M.mem b a → M.mem a x → M.mem b x))
instance (x : S) : Closed (M.IsOrd x) :=
  inferInstanceAs (Closed (_ ∧ (∀ a b c, M.mem a x → _) ∧ ∀ a b, M.mem a x → _ → J _))

variable {M} in
/-- The members of an ordinal are ordinals. -/
theorem IsOrd.of_mem {x y : S} (hx : M.IsOrd x) (hy : M.mem y x) : M.IsOrd y := by
  obtain ⟨hT, hR, hTri⟩ := hx
  have sub : ∀ a, M.mem a y → M.mem a x := fun a ha => hT y a ha hy
  refine ⟨?_, ?_, ?_⟩
  · intro a b hba hay
    exact hR b a y (hT a b hba (sub a hay)) (sub a hay) hy hba hay
  · intro a b c ha hb hc hab hbc
    exact hR a b c (sub a ha) (sub b hb) (sub c hc) hab hbc
  · intro a b ha hb
    exact hTri a b (sub a ha) (sub b hb)

/-- **Absoluteness of `fOrd`**: in every stage `L_w`, `fOrd` defines the ordinals. -/
theorem sat_fOrd_iff (w : V) {x : S} (hx : M.stageLt w x) : M.Sat w fOrd [x] ↔ M.IsOrd x := by
  have := M.eqS_closed
  simp only [Sat, fOrd, fTrans, fTransRel, fTri, SatR_all, SatR_imp, SatR_or,
    SatR_and, SatR_mem01, SatR_mem02, SatR_mem12, SatR_mem10, SatR_eq10, SatR_mem03, SatR_mem13,
    SatR_mem23, SatR_mem21, SatR_mem20]
  have tr : ∀ {a b : S}, M.stageLt w b → M.mem a b → M.stageLt w a :=
    fun hb h => M.trans_stage hb h
  constructor
  · rintro ⟨hT, hR, hTri⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b hba hax
      have ha := tr hx hax
      exact hT a ha b (tr ha hba) ⟨hba, hax⟩
    · intro a b c ha hb hc hab hbc
      exact hR a (tr hx ha) b (tr hx hb) c (tr hx hc) ⟨ha, hb, hc, hab, hbc⟩
    · intro a b ha hb
      exact bind (hTri a (tr hx ha) b (tr hx hb) ⟨ha, hb⟩) fun h => h.elim (fun h => ret (Or.inl h)) (map Or.inr)
  · rintro ⟨hT, hR, hTri⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a _ b _ ⟨hba, hax⟩
      exact hT a b hba hax
    · intro a _ b _ c _ ⟨ha, hb, hc, hab, hbc⟩
      exact hR a b c ha hb hc hab hbc
    · intro a _ b _ ⟨ha, hb⟩
      exact map (Or.imp_right ret) (hTri a b ha hb)

/-! ## The ordinal of a stage -/

/-- **The ordinal of the stage `w`**: the ordinals of `L_w`. -/
def ordL (w : V) : S := M.defineAt w fOrd

theorem ordL_stage {v w : V} (h : M.o.lt v w) : M.stageLt w (M.ordL v) := M.defineAt_stage h fOrd

/-- **`ordL w = L_w ∩ Ord`.** -/
theorem mem_ordL (w : V) (x : S) : M.mem x (M.ordL w) ↔ M.stageLt w x ∧ M.IsOrd x :=
  (M.mem_defineAt w fOrd x).trans ⟨fun h => ⟨h.1, (M.sat_fOrd_iff w h.1).1 h.2⟩,
    fun h => ⟨h.1, (M.sat_fOrd_iff w h.1).2 h.2⟩⟩

theorem ordL_mem_ordL {v w : V} (h : M.o.lt v w) (hv : M.IsOrd (M.ordL v)) :
    M.mem (M.ordL v) (M.ordL w) :=
  (M.mem_ordL w _).2 ⟨M.ordL_stage h, hv⟩

theorem ordL_ne {v w : V} (h : M.o.lt v w) (hv : M.IsOrd (M.ordL v)) : M.ordL v = M.ordL w → J False := by
  intro heq
  have := M.ordL_mem_ordL h hv
  rw [← heq] at this
  exact M.mem_irrefl _ this

/-- The statement proved by induction on `w`: `ordL w` is an ordinal, and the ordinals of stage
below `w` are the `ordL v` with `v < w`. -/
def OrdAt (w : V) : Prop :=
  M.IsOrd (M.ordL w) ∧ ∀ z, M.IsOrd z → M.stageLt w z → J (∃ v, M.o.lt v w ∧ z = M.ordL v)

instance (w : V) : Closed (M.OrdAt w) := inferInstanceAs (Closed (_ ∧ ∀ z, M.IsOrd z → _ → J _))

/-- An ordinal with a name of stage `u` is `ordL m` for some `m ≤ u`, given the induction
statement up to `u`. -/
theorem ord_eq_ordL_of_name (u : V) (hA : ∀ v, M.o.le v u → M.OrdAt v) (z : S)
    (hz : M.IsOrd z) (n : M.Name) (hn : M.denote n = z) (hnu : M.stage n = u) :
    J (∃ m, M.o.le m u ∧ z = M.ordL m) := by
  have := M.eqV_closed
  have := M.eqS_closed
  have hmem : ∀ y, M.mem y z → J (∃ v, M.o.lt v u ∧ y = M.ordL v) := by
    intro y hy
    refine (hA u (M.o.le_refl u)).2 y (hz.of_mem hy) ?_
    rw [← hn] at hy
    exact hnu ▸ M.mem_stage hy
  have hOrd : ∀ v, M.o.lt v u → M.IsOrd (M.ordL v) := fun v hv => (hA v (M.o.le_of_lt hv)).1
  -- `S v`: `ordL v ∈ z`
  have hSu : ∀ v, M.mem (M.ordL v) z → M.o.lt v u := by
    intro v hS
    jobtain ⟨v', hv'u, heq⟩ := hmem _ hS
    jcases M.o.tri v u with h | h | h
    · exact h
    · subst h
      exact absurd' (M.ordL_ne hv'u (hOrd v' hv'u) heq.symm)
    · exact absurd' (M.ordL_ne (M.o.trans hv'u h) (hOrd v' hv'u) heq.symm)
  have down : ∀ v v', M.o.lt v' v → M.mem (M.ordL v) z → M.mem (M.ordL v') z := by
    intro v v' hlt hS
    have hvu := hSu v hS
    exact hz.1 (M.ordL v) (M.ordL v') (M.ordL_mem_ordL hlt (hOrd v' (M.o.trans hlt hvu))) hS
  jobtain ⟨m, hm, hmin⟩ := Modal.exists_min M.o.lt M.o.wf (fun v => M.mem (M.ordL v) z → J False)
    (ret ⟨u, fun h => M.o.irrefl u (hSu u h)⟩)
  have hbelow : ∀ v, M.o.lt v m → M.mem (M.ordL v) z := by
    intro v hv
    jcases Truth.em (M.mem (M.ordL v) z) with h | h
    · exact h
    · exact absurd' (hmin v h hv)
  have hmu : M.o.le m u := by
    jcases M.o.tri m u with h | h | h
    · exact M.o.le_of_lt h
    · exact ret (Or.inr h)
    · exact absurd' (M.o.irrefl u (hSu u (hbelow u h)))
  refine ret ⟨m, hmu, M.ext _ _ fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · jobtain ⟨v, hvu, rfl⟩ := hmem y hy
    have hvm : M.o.lt v m := by
      jcases M.o.tri v m with h | h | h
      · exact h
      · subst h; exact absurd' (hm hy)
      · exact absurd' (hm (down v m h hy))
    exact M.ordL_mem_ordL hvm (hOrd v hvu)
  · obtain ⟨hyw, hyO⟩ := (M.mem_ordL m y).1 hy
    jobtain ⟨v, hvm, rfl⟩ := (hA m hmu).2 y hyO hyw
    exact hbelow v hvm

theorem ordAt (w : V) : M.OrdAt w := by
  refine M.o.wf.induction (C := fun w => M.OrdAt w) w fun w ih => ?_
  have hQ : ∀ z, M.IsOrd z → M.stageLt w z → J (∃ v, M.o.lt v w ∧ z = M.ordL v) := by
    intro z hz h
    jobtain ⟨n, hn, hlt⟩ := h
    jobtain ⟨m, hm, rfl⟩ := M.ord_eq_ordL_of_name (M.stage n)
      (fun v hv => ih v (M.o.lt_of_le_of_lt hv hlt)) z hz n hn rfl
    exact ret ⟨m, M.o.lt_of_le_of_lt hm hlt, rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, hQ⟩
  · intro a b hba ha
    obtain ⟨haw, haO⟩ := (M.mem_ordL w a).1 ha
    exact (M.mem_ordL w b).2 ⟨M.trans_stage haw hba, haO.of_mem hba⟩
  · intro a b c _ _ hc hab hbc
    exact ((M.mem_ordL w c).1 hc).2.1 b a hab hbc
  · intro a b ha hb
    obtain ⟨haw, haO⟩ := (M.mem_ordL w a).1 ha
    obtain ⟨hbw, hbO⟩ := (M.mem_ordL w b).1 hb
    jobtain ⟨va, hva, rfl⟩ := hQ a haO haw
    jobtain ⟨vb, hvb, rfl⟩ := hQ b hbO hbw
    jcases M.o.tri va vb with h | h | h
    · exact ret (Or.inl (M.ordL_mem_ordL h (ih va hva).1))
    · exact ret (Or.inr (Or.inl (congrArg M.ordL h)))
    · exact ret (Or.inr (Or.inr (M.ordL_mem_ordL h (ih vb hvb).1)))

/-- `ordL w` is an ordinal. -/
theorem isOrd_ordL (w : V) : M.IsOrd (M.ordL w) := (M.ordAt w).1

/-- `ordL` reflects and preserves the order. -/
theorem ordL_mem_iff (v w : V) : M.mem (M.ordL v) (M.ordL w) ↔ M.o.lt v w := by
  constructor
  · intro h
    obtain ⟨hvw, hO⟩ := (M.mem_ordL w _).1 h
    jobtain ⟨v', hv', heq⟩ := (M.ordAt w).2 _ hO hvw
    jcases M.o.tri v v' with h1 | h1 | h1
    · exact absurd' (M.ordL_ne h1 (M.isOrd_ordL v) heq)
    · subst h1; exact hv'
    · exact absurd' (M.ordL_ne h1 (M.isOrd_ordL v') heq.symm)
  · intro h
    exact M.ordL_mem_ordL h (M.isOrd_ordL v)

theorem ordL_injective {v w : V} (h : M.ordL v = M.ordL w) : v = w := by
  have := M.eqV_closed
  jcases M.o.tri v w with h1 | h1 | h1
  · exact absurd' (M.ordL_ne h1 (M.isOrd_ordL v) h)
  · exact h1
  · exact absurd' (M.ordL_ne h1 (M.isOrd_ordL w) h.symm)

/-- Every ordinal is the ordinal of a stage. -/
theorem ordL_surj (z : S) (hz : M.IsOrd z) : J (∃ w, z = M.ordL w) := by
  jobtain ⟨n, hn⟩ := M.denote_surj z
  exact map (fun ⟨m, _, h⟩ => ⟨m, h⟩) (M.ord_eq_ordL_of_name (M.stage n) (fun v _ => M.ordAt v) z hz n hn rfl)

/-- **`ord_iso`: the von Neumann ordinals, ordered by `∈`, are order isomorphic to the stages**,
by `w ↦ ordL w` (the ordinal `L_w ∩ Ord` of the stage `w`). -/
theorem ord_iso :
    (∀ w, M.IsOrd (M.ordL w)) ∧ (∀ v w, M.mem (M.ordL v) (M.ordL w) ↔ M.o.lt v w) ∧
      (∀ z, M.IsOrd z → J (∃ w, z = M.ordL w)) :=
  ⟨M.isOrd_ordL, M.ordL_mem_iff, M.ordL_surj⟩

/-- The ordinal of the stage `w` is not in `L_w`. -/
theorem not_stageLt_ordL (w : V) : M.stageLt w (M.ordL w) → J False := by
  intro h
  jobtain ⟨v, hv, heq⟩ := (M.ordAt w).2 _ (M.isOrd_ordL w) h
  exact M.ordL_ne hv (M.isOrd_ordL v) heq.symm

/-! ## The stages as elements of the universe -/

/-- **`L_w` as an element of the universe**, defined over `w` by `v₀ = v₀`. -/
def stageSet (w : V) : S := M.defineAt w (.eq 0 0)

theorem mem_stageSet (w : V) (x : S) : M.mem x (M.stageSet w) ↔ M.stageLt w x :=
  have := M.eqS_closed
  (M.mem_defineAt w (.eq 0 0) x).trans ⟨fun h => h.1, fun h => ⟨h, (SatR_eq00 x []).2 rfl⟩⟩

theorem stageSet_injective {v w : V} (h : M.stageSet v = M.stageSet w) : v = w := by
  have := M.eqV_closed
  jcases M.o.tri v w with h1 | h1 | h1
  · have := (M.mem_stageSet w (M.ordL v)).2 (M.ordL_stage h1)
    rw [← h, mem_stageSet] at this
    exact absurd' (M.not_stageLt_ordL v this)
  · exact h1
  · have := (M.mem_stageSet v (M.ordL w)).2 (M.ordL_stage h1)
    rw [h, mem_stageSet] at this
    exact absurd' (M.not_stageLt_ordL w this)

/-- The ordinals of the universe. -/
abbrev Ord : Type u := {x : S // M.IsOrd x}

end

end Constructible.Univ

namespace Constructible.UnivC

open Truth

variable [Truth] {V S : Type u} (M : UnivC V S)

/-- **The stages are the ordinals**, `w ↦ ordL w`; the inverse by unique choice for the stages. -/
def ordEquiv : V ≃ M.toUniv.Ord :=
  letI := M.completeV
  letI := M.completeS
  { toFun := fun w => ⟨M.ordL w, M.isOrd_ordL w⟩
    invFun := fun z => Complete.the (fun w => M.ordL w = z.1) (fun _ => inferInstance)
      (map (fun ⟨w, hw⟩ => ⟨w, hw.symm⟩) (M.ordL_surj z.1 z.2)) fun _ _ h h' => M.ordL_injective (h.trans h'.symm)
    left_inv := fun w => M.ordL_injective
      (Complete.the_spec (fun v => M.ordL v = M.ordL w) (fun _ => inferInstance) _ _)
    right_inv := fun z => Subtype.ext (Complete.the_spec (fun w => M.ordL w = z.1) (fun _ => inferInstance) _ _) }

theorem ordEquiv_apply (w : V) : (M.ordEquiv w).1 = M.ordL w := rfl

/-- `ordEquiv` is an order isomorphism. -/
theorem ordEquiv_lt_iff (v w : V) : M.mem (M.ordEquiv v).1 (M.ordEquiv w).1 ↔ M.o.lt v w :=
  M.ordL_mem_iff v w

/-- **`β ↦ L_β`, indexed by the ordinals.** -/
def stageOfOrd (β : M.toUniv.Ord) : S := M.stageSet (M.ordEquiv.symm β)

theorem stageOfOrd_ordL (w : V) : M.stageOfOrd ⟨M.ordL w, M.isOrd_ordL w⟩ = M.stageSet w := by
  unfold stageOfOrd
  rw [show (⟨M.ordL w, M.isOrd_ordL w⟩ : M.toUniv.Ord) = M.ordEquiv w from rfl,
    Equiv.symm_apply_apply]

/-- The members of `L_β` are the sets of stage below the stage of `β`. -/
theorem mem_stageOfOrd (β : M.toUniv.Ord) (x : S) :
    M.mem x (M.stageOfOrd β) ↔ J (∃ w, β.1 = M.ordL w ∧ M.stageLt w x) := by
  jobtain ⟨w, hw⟩ := M.ordL_surj β.1 β.2
  have hβ : β = ⟨M.ordL w, M.isOrd_ordL w⟩ := Subtype.ext hw
  subst hβ
  rw [stageOfOrd_ordL, M.mem_stageSet]
  constructor
  · intro h
    exact ret ⟨w, rfl, h⟩
  · intro h
    jobtain ⟨v, hv, h⟩ := h
    rw [← M.ordL_injective hv] at h
    exact h

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- `x` is transitive. -/
def IsTrans (x : L o) : Prop := ∀ a b, mem o b a → mem o a x → mem o b x

/-- **Von Neumann ordinals of `L W`**: transitive sets on whose members `∈` is transitive and
trichotomous (it is well founded on every set, `L.mem_wf`). -/
def IsOrd (x : L o) : Prop :=
  IsTrans o x ∧
    (∀ a b c, mem o a x → mem o b x → mem o c x → mem o a b → mem o b c → mem o a c) ∧
    (∀ a b, mem o a x → mem o b x → mem o a b ∨ a = b ∨ mem o b a)

/-- The members of an ordinal are ordinals. -/
theorem IsOrd.of_mem {x y : L o} (hx : IsOrd o x) (hy : mem o y x) : IsOrd o y := by
  obtain ⟨hT, hR, hTri⟩ := hx
  have sub : ∀ a, mem o a y → mem o a x := fun a ha => hT y a ha hy
  refine ⟨?_, ?_, ?_⟩
  · intro a b hba hay
    exact hR b a y (hT a b hba (sub a hay)) (sub a hay) hy hba hay
  · intro a b c ha hb hc hab hbc
    exact hR a b c (sub a ha) (sub b hb) (sub c hc) hab hbc
  · intro a b ha hb
    exact hTri a b (sub a ha) (sub b hb)

/-- Satisfaction in the structure `Stage o w` is satisfaction in `L W` with the quantifiers
bounded to `L_w`. -/
theorem sat_stage_iff (w : W) (φ : Form) (b : List (Stage o w)) :
    Sat (Stage o w) (Stage.mem o w) φ b ↔ SatR (stageLt o w) (mem o) Eq φ (b.map Subtype.val) :=
  SatR_map (α := Stage o w) (D := fun _ => True) (Q := fun _ => True)
    (m := Stage.mem o w) (e := Eq)
    (D' := stageLt o w) (m' := L.mem o) (e' := Eq) Subtype.val
    (fun _ _ => trivial) (fun x _ => x.2) (fun y hy => ⟨⟨y, hy⟩, trivial, rfl⟩)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Subtype.ext_iff) φ b (fun _ _ => trivial)

variable (em : ∀ p : Prop, p ∨ ¬ p)

include em in
/-- **Absoluteness of `fOrd`**: in every stage `L_w`, `fOrd` defines the ordinals. -/
theorem sat_fOrd_iff (w : W) (x : Stage o w) :
    Sat (Stage o w) (Stage.mem o w) fOrd [x] ↔ IsOrd o x.1 :=
  (sat_stage_iff o w fOrd [x]).trans (by recover em => (Univ.classic em o).sat_fOrd_iff w x.2)

/-! ### The ordinal of a stage -/

theorem ordN_wf (w : W) :
    Name.WF o (Name.node w fOrd (([] : List (WName o)).map Subtype.val)) := by
  simp [Name.WF, Name.WFL]

/-- **The ordinal of the stage `w`**: the ordinals of `L_w`, named by `node w fOrd []`. -/
def ordL (w : W) : L o := mk o ⟨_, ordN_wf o w⟩

theorem ordL_stage {v w : W} (h : o.lt v w) : stageLt o w (ordL o v) :=
  ⟨⟨_, ordN_wf o v⟩, rfl, h⟩

include em in
/-- **`ordL w = L_w ∩ Ord`.** -/
theorem mem_ordL (w : W) (x : L o) : mem o x (ordL o w) ↔ stageLt o w x ∧ IsOrd o x := by
  recover em => (Univ.classic em o).mem_ordL w x

/-- The statement proved by induction on `w`: `ordL w` is an ordinal, and the ordinals of stage
below `w` are the `ordL v` with `v < w`. -/
def OrdAt (w : W) : Prop :=
  IsOrd o (ordL o w) ∧ ∀ z, IsOrd o z → stageLt o w z → ∃ v, o.lt v w ∧ z = ordL o v

include em in
theorem ordAt (w : W) : OrdAt o w := by
  recover em => (Univ.classic em o).ordAt w

include em in
/-- `ordL w` is an ordinal. -/
theorem isOrd_ordL (w : W) : IsOrd o (ordL o w) := (ordAt o em w).1

include em in
/-- `ordL` reflects and preserves the order. -/
theorem ordL_mem_iff (v w : W) : mem o (ordL o v) (ordL o w) ↔ o.lt v w := by
  recover em => (Univ.classic em o).ordL_mem_iff v w

include em in
theorem ordL_injective {v w : W} (h : ordL o v = ordL o w) : v = w := by
  recover em => (Univ.classic em o).ordL_injective (v := v) (w := w) h

include em in
/-- **`L.ord_iso`: the von Neumann ordinals of `L W`, ordered by `∈`, are order isomorphic to `W`**,
by `w ↦ ordL w` (the ordinal `L_w ∩ Ord` of the stage `w`). -/
theorem ord_iso :
    (∀ w, IsOrd o (ordL o w)) ∧ (∀ v w, mem o (ordL o v) (ordL o w) ↔ o.lt v w) ∧
      (∀ z, IsOrd o z → ∃ w, z = ordL o w) := by
  recover em => (Univ.classic em o).ord_iso

include em in
/-- The ordinal of the stage `w` is not in `L_w`. -/
theorem not_stageLt_ordL (w : W) : ¬ stageLt o w (ordL o w) := by
  recover em => (Univ.classic em o).not_stageLt_ordL w

/-! ### The stages as elements of `L W` -/

theorem stageN_wf (w : W) :
    Name.WF o (Name.node w (.eq 0 0) (([] : List (WName o)).map Subtype.val)) := by
  simp [Name.WF, Name.WFL]

/-- **`L_w` as an element of `L W`**, named by `node w (v₀ = v₀) []`. -/
def stageSet (w : W) : L o := mk o ⟨_, stageN_wf o w⟩

theorem mem_stageSet (w : W) (x : L o) : mem o x (stageSet o w) ↔ stageLt o w x := by
  unfold stageSet
  rw [mem_node_iff o w (.eq 0 0) [] (fun _ h => by cases h) [] rfl (stageN_wf o w) x]
  constructor
  · rintro ⟨y, rfl, _⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl, (SatR_eq00 _ _).2 rfl⟩

end L

end Constructible.Hierarchy
