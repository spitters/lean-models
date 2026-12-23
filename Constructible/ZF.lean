/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.NameOrder

/-!
# The axioms of ZF in `L W`

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`. The classical statements that do not assume `em` have their own proofs, since
the instance `J P := P` needs it.

Each axiom is a theorem about the universe with its membership. Comprehension is available over a
stage: a formula `φ` with parameters in `L_w`, evaluated in `L_w` (`SatR (stageLt w)`), defines a
set that lies in every later stage (`exists_defines`, by the names of `Constructible.Names`). Renaming of the
de Bruijn variables (`Form.rename`, `SatR_rename`) moves parameters into place.

Hypotheses: `noLast : ∀ v, ∃ w, o.lt v w` (no last stage) for pairing and union; stages for the numerals
for infinity.

* Extensionality `Univ.ext`; foundation `Univ.zf_found` (from `mem_wf`);
* pairing `zf_pair`, union `zf_union`, infinity `Univ.NatStages.zf_infinity` (`omega`);
* separation over a stage `zf_sep`; replacement over a stage `zf_repl` (the image of a set
  under a relation defined over `L_w` with values in `L_w`);
* power set relative to a stage `zf_power_stage` (`{y ∈ L_w | y ⊆ x}`), and power set
  `zf_power` when the subsets of `x` are bounded in the stages;
* choice by `lt`: `UnivC.zf_choice` (the restriction of `lt` to the members of any set is a
  well-order, and `eps` selects from every nonempty member of a set).

Separation and replacement for formulas over all of `L W` need the reflection of the formula to a
stage, which holds under closure conditions on `W` (`Constructible.Reflection`). A well-order of a set
as an element of `L W` is in `Constructible.WellOrder.OfSet`.

Counterpart: Gödel, `L ⊨ ZF`; Devlin, *Constructibility*, II.2 (`L_α` for limit `α` satisfies the
bounded axioms; full ZF in `L` uses reflection); Jech, *Set Theory*, Theorem 13.3; Paulson,
Isabelle/ZF `L_axioms.thy` (the axioms of ZF relativized to `L`, with separation through
reflection, `Reflection.thy`).
-/

set_option linter.concreteInstances false

universe u

/-! ## Renaming the variables of a formula -/

namespace Constructible.Hierarchy

/-- Lift a renaming under a binder. -/
def Form.up (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + 1

/-- Rename the variables of a formula: the free variable `i` becomes `f i`. -/
def Form.rename : (Nat → Nat) → Form → Form
  | f, .mem i j => .mem (f i) (f j)
  | f, .eq i j => .eq (f i) (f j)
  | f, .neg φ => .neg (Form.rename f φ)
  | f, .and φ ψ => .and (Form.rename f φ) (Form.rename f ψ)
  | f, .ex φ => .ex (Form.rename (Form.up f) φ)

/-- **Renaming of variables**: if the valuation `v'` holds at `f i` what `v` holds at `i`, the
renamed formula holds at `v'` iff the formula holds at `v`. -/
theorem SatR_rename {α : Type u} {D : α → Prop} {m e : α → α → Prop} :
    ∀ (φ : Form) (f : Nat → Nat) (v v' : List α), (∀ i, v'[f i]? = v[i]?) →
      (SatR D m e (Form.rename f φ) v' ↔ SatR D m e φ v) := by
  intro φ
  induction φ with
  | mem i j =>
    intro f v v' h
    simp only [Form.rename, SatR, h]
  | eq i j =>
    intro f v v' h
    simp only [Form.rename, SatR, h]
  | neg φ ih =>
    intro f v v' h
    simp only [Form.rename, SatR]
    exact not_congr (ih f v v' h)
  | and φ ψ ih₁ ih₂ =>
    intro f v v' h
    simp only [Form.rename, SatR]
    exact and_congr (ih₁ f v v' h) (ih₂ f v v' h)
  | ex φ ih =>
    intro f v v' h
    simp only [Form.rename, SatR]
    have hup : ∀ x : α, ∀ i, (x :: v')[Form.up f i]? = (x :: v)[i]? := by
      intro x i
      cases i with
      | zero => rfl
      | succ i => simp only [Form.up, List.getElem?_cons_succ, h]
    exact exists_congr fun x => and_congr Iff.rfl (ih (Form.up f) (x :: v) (x :: v') (hup x))

/-- Insert one variable after the first: `0 ↦ 0`, `i + 1 ↦ i + 2`. -/
def Form.skip1 : Nat → Nat
  | 0 => 0
  | i + 1 => i + 2

theorem getElem?_skip1 {α : Type u} (z b : α) (a : List α) :
    ∀ i, (z :: b :: a)[Form.skip1 i]? = (z :: a)[i]? := by
  intro i
  cases i <;> rfl

/-- `0 ↦ 1`, `1 ↦ 0`, `i + 2 ↦ i + 3`: swap the first two variables and insert one after them. -/
def Form.swapSkip : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i + 2 => i + 3

theorem getElem?_swapSkip {α : Type u} (z y x : α) (a : List α) :
    ∀ i, (z :: y :: x :: a)[Form.swapSkip i]? = (y :: z :: a)[i]? := by
  intro i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => rfl

end Constructible.Hierarchy

namespace Constructible.Rel

open Hierarchy (Form)
open Truth

/-- **Renaming of variables**: if the valuation `v'` holds at `f i` what `v` holds at `i`, the
renamed formula holds at `v'` iff the formula holds at `v`. -/
theorem SatR_rename [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop} :
    ∀ (φ : Form) (f : Nat → Nat) (v v' : List α), (∀ i, v'[f i]? = v[i]?) →
      (SatR D m e (Form.rename f φ) v' ↔ SatR D m e φ v) := by
  intro φ
  induction φ with
  | mem i j =>
    intro f v v' h
    simp only [Form.rename, SatR, h]
  | eq i j =>
    intro f v v' h
    simp only [Form.rename, SatR, h]
  | neg φ ih => exact fun f v v' h => imp_congr (ih f v v' h) Iff.rfl
  | and φ ψ ih₁ ih₂ => exact fun f v v' h => and_congr (ih₁ f v v' h) (ih₂ f v v' h)
  | ex φ ih =>
    intro f v v' h
    have hup : ∀ x : α, ∀ i, (x :: v')[Form.up f i]? = (x :: v)[i]? := by
      intro x i
      cases i with
      | zero => rfl
      | succ i => simp only [Form.up, List.getElem?_cons_succ, h]
    exact J_congr (exists_congr fun x => and_congr Iff.rfl (ih (Form.up f) (x :: v) (x :: v') (hup x)))

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form getElem?_skip1 getElem?_swapSkip)
open Truth Rel

section

variable [Truth] {V S : Type u} (M : Univ V S)

/-! ## Comprehension over a stage -/

/-- `x ⊆ y`. -/
def Subset (x y : S) : Prop := ∀ z, M.mem z x → M.mem z y

instance (x y : S) : Closed (M.Subset x y) := inferInstanceAs (Closed (∀ z, M.mem z x → M.mem z y))

/-- **Comprehension over a stage**: a formula with parameters in `L_w`, evaluated in `L_w`, defines
a set, which lies in every later stage. -/
theorem exists_defines (w : V) (φ : Form) (a : List S) (ha : ∀ p ∈ a, M.stageLt w p) :
    J (∃ x, M.Defines w φ a x ∧ ∀ w', M.o.lt w w' → M.stageLt w' x) :=
  map (fun ⟨n, hw, hn⟩ => ⟨M.denote n, ⟨ha, hn⟩, fun _ h => ret ⟨n, rfl, hw ▸ h⟩⟩) (M.exists_isNode w φ a ha)

/-- Every set lies in some stage, when there is no last stage. -/
theorem exists_stage (noLast : ∀ v, J (∃ w, M.o.lt v w)) (x : S) : J (∃ w, M.stageLt w x) := by
  jobtain ⟨n, rfl⟩ := M.denote_surj x
  jobtain ⟨w, hw⟩ := noLast (M.stage n)
  exact ret ⟨w, ret ⟨n, rfl, hw⟩⟩

/-- Two sets lie in a common stage, when there is no last stage. -/
theorem exists_stage2 (noLast : ∀ v, J (∃ w, M.o.lt v w)) (x y : S) :
    J (∃ w, M.stageLt w x ∧ M.stageLt w y) := by
  jobtain ⟨a, ha⟩ := M.exists_stage noLast x
  jobtain ⟨b, hb⟩ := M.exists_stage noLast y
  jobtain ⟨c, hac, hbc, _⟩ := M.o.exists_max a b
  exact ret ⟨c, M.stageLt_mono hac ha, M.stageLt_mono hbc hb⟩

/-! ## The axioms -/

/-- **Foundation**: every set with a member has an `∈`-minimal member. -/
theorem zf_found (x : S) (h : J (∃ y, M.mem y x)) :
    J (∃ y, M.mem y x ∧ ∀ z, M.mem z y → M.mem z x → J False) :=
  map (fun ⟨y, hy, hmin⟩ => ⟨y, hy, fun z hz hzx => hmin z hzx hz⟩)
    (Modal.exists_min M.mem M.mem_wf (fun y => M.mem y x) h)

/-- **Separation over a stage**: for `x ∈ L_w` and parameters in `L_w`, the members of `x`
satisfying `φ` in `L_w` form a set. -/
theorem zf_sep (w : V) (φ : Form) (a : List S) (ha : ∀ p ∈ a, M.stageLt w p) (x : S)
    (hx : M.stageLt w x) :
    J (∃ y, ∀ z, M.mem z y ↔ M.mem z x ∧ M.Sat w φ (z :: a)) := by
  jobtain ⟨y, hy, _⟩ := M.exists_defines w (.and (.mem 0 1) (Form.rename Form.skip1 φ)) (x :: a)
    (by
      intro p hp
      cases hp with
      | head => exact hx
      | tail _ hp => exact ha p hp)
  refine ret ⟨y, fun z => ?_⟩
  rw [hy.2 z]
  simp only [Sat, SatR_and]
  rw [SatR_mem01, SatR_rename φ Form.skip1 (z :: a) (z :: x :: a) (getElem?_skip1 z x a)]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨M.trans_stage hx h1, h1, h2⟩

/-- **Pairing.** -/
theorem zf_pair (noLast : ∀ v, J (∃ w, M.o.lt v w)) (x y : S) :
    J (∃ p, ∀ z, M.mem z p ↔ J (z = x ∨ z = y)) := by
  have := M.eqS_closed
  jobtain ⟨w, hx, hy⟩ := M.exists_stage2 noLast x y
  jobtain ⟨p, hp, _⟩ := M.exists_defines w (.or (.eq 0 1) (.eq 0 2)) [x, y]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hx
      · exact hy)
  refine ret ⟨p, fun z => ?_⟩
  rw [hp.2 z, Sat, SatR_or, SatR_eq01, SatR_eq_at (b := y) rfl rfl]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    jcases h with rfl | rfl
    · exact hx
    · exact hy

/-- **Union.** -/
theorem zf_union (noLast : ∀ v, J (∃ w, M.o.lt v w)) (x : S) :
    J (∃ u, ∀ z, M.mem z u ↔ J (∃ y, M.mem z y ∧ M.mem y x)) := by
  jobtain ⟨w, hx⟩ := M.exists_stage noLast x
  jobtain ⟨u, hu, _⟩ := M.exists_defines w (.ex (.and (.mem 1 0) (.mem 0 2))) [x]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact hx)
  refine ret ⟨u, fun z => ?_⟩
  have hs : ∀ y, SatR (M.stageLt w) M.mem Eq (.and (.mem 1 0) (.mem 0 2)) [y, z, x] ↔ M.mem z y ∧ M.mem y x :=
    fun y => and_congr (SatR_mem_at rfl rfl) (SatR_mem_at rfl rfl)
  rw [hu.2 z, Sat, SatR_ex]
  constructor
  · rintro ⟨_, h⟩
    exact map (fun ⟨y, _, h⟩ => ⟨y, (hs y).1 h⟩) h
  · intro h
    jobtain ⟨y, hzy, hyx⟩ := h
    have hyw := M.trans_stage hx hyx
    exact ⟨M.trans_stage hyw hzy, ret ⟨y, hyw, (hs y).2 ⟨hzy, hyx⟩⟩⟩

/-- **Power set relative to a stage**: the subsets of `x` in `L_w` form a set. -/
theorem zf_power_stage (w : V) (x : S) (hx : M.stageLt w x) :
    J (∃ p, ∀ y, M.mem y p ↔ M.stageLt w y ∧ M.Subset y x) := by
  jobtain ⟨p, hp, _⟩ := M.exists_defines w (.all (.imp (.mem 0 1) (.mem 0 2))) [x]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact hx)
  refine ret ⟨p, fun y => ?_⟩
  rw [hp.2 y, Sat, SatR_all]
  simp only [SatR_imp, SatR_mem01, SatR_mem02]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun z hz => h z (M.trans_stage hy hz) hz⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, fun z _ hz => h z hz⟩

/-- **Power set**, when the subsets of `x` are bounded in the stages. -/
theorem zf_power (x : S) (hb : J (∃ w, M.stageLt w x ∧ ∀ y, M.Subset y x → M.stageLt w y)) :
    J (∃ p, ∀ y, M.mem y p ↔ M.Subset y x) := by
  jobtain ⟨w, hx, hw⟩ := hb
  exact map (fun ⟨p, hp⟩ => ⟨p, fun y => (hp y).trans ⟨fun h => h.2, fun h => ⟨hw y h, h⟩⟩⟩)
    (M.zf_power_stage w x hx)

/-- **Replacement over a stage**: the image of `x ∈ L_w` under a relation defined by `φ` over
`L_w` (values `y` in `L_w`, `φ[y, z, a]`) is a set. -/
theorem zf_repl (w : V) (φ : Form) (a : List S) (ha : ∀ p ∈ a, M.stageLt w p) (x : S)
    (hx : M.stageLt w x) :
    J (∃ r, ∀ y, M.mem y r ↔ M.stageLt w y ∧ J (∃ z, M.mem z x ∧ M.Sat w φ (y :: z :: a))) := by
  jobtain ⟨r, hr, _⟩ := M.exists_defines w
    (.ex (.and (.mem 0 2) (Form.rename Form.swapSkip φ))) (x :: a)
    (by
      intro p hp
      cases hp with
      | head => exact hx
      | tail _ hp => exact ha p hp)
  refine ret ⟨r, fun y => ?_⟩
  have hs : ∀ z, SatR (M.stageLt w) M.mem Eq (.and (.mem 0 2) (Form.rename Form.swapSkip φ)) (z :: y :: x :: a) ↔
      M.mem z x ∧ M.Sat w φ (y :: z :: a) :=
    fun z => and_congr (SatR_mem02 _ _ _ _)
      (SatR_rename φ Form.swapSkip (y :: z :: a) (z :: y :: x :: a) (getElem?_swapSkip z y x a))
  rw [hr.2 y, Sat, SatR_ex]
  refine and_congr Iff.rfl (J_congr (exists_congr fun z => ?_))
  rw [hs z]
  exact ⟨fun h => h.2, fun h => ⟨M.trans_stage hx h.1, h⟩⟩

/-- **Infinity**: `ω` contains `∅` and is closed under `y ↦ y ∪ {y}`. -/
theorem NatStages.zf_infinity {M : Univ V S} (N : M.NatStages) :
    J (∃ x, J (∃ e, M.mem e x ∧ ∀ z, M.mem z e → J False) ∧
      ∀ y, M.mem y x → J (∃ y', M.mem y' x ∧ ∀ z, M.mem z y' ↔ J (M.mem z y ∨ z = y))) := by
  refine ret ⟨N.omega, ret ⟨N.numeral 0, (N.mem_omega _).2 (ret ⟨0, rfl⟩), N.numeral_zero⟩, ?_⟩
  intro y hy
  jobtain ⟨k, rfl⟩ := (N.mem_omega y).1 hy
  exact ret ⟨N.numeral (k + 1), (N.mem_omega _).2 (ret ⟨k + 1, rfl⟩), N.numeral_succ k⟩

end

end Constructible.Univ

/-- **Choice by `lt`**: on the members of every set, `lt` is a well-order, and `eps`
chooses a member of every nonempty member. -/
theorem Constructible.UnivC.zf_choice [Truth] {V S : Type u} (M : UnivC V S) (x : S) :
    Truth.WF (fun a b : {y // M.mem y x} => M.lt a.1 b.1) ∧
      (∀ a b c : {y // M.mem y x}, M.lt a.1 b.1 → M.lt b.1 c.1 → M.lt a.1 c.1) ∧
      (∀ a b : {y // M.mem y x}, Truth.J (M.lt a.1 b.1 ∨ a = b ∨ M.lt b.1 a.1)) ∧
      ∀ y, M.mem y x → ∀ hne : Truth.J (∃ z, M.mem z y), M.mem (M.eps (fun z => M.mem z y) hne) y :=
  ⟨M.ltWO.wf.inv fun a : {y // M.mem y x} => a.1, fun _ _ _ => M.ltWO.trans,
    fun a b => Truth.map (Or.imp_right (Or.imp_left Subtype.ext)) (M.ltWO.tri a.1 b.1),
    fun _ _ hne => M.eps_mem _ hne⟩

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- `x ⊆ y`. -/
def Subset (x y : L o) : Prop := ∀ z, mem o z x → mem o z y

/-- Every list of sets of `L_w` has names of stage below `w`. -/
theorem exists_names (w : W) (a : List (L o)) (ha : ∀ p ∈ a, stageLt o w p) :
    ∃ qs : List (WName o), qs.map (mk o) = a ∧ ∀ q ∈ qs, o.lt q.1.stage w := by
  induction a with
  | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons p a ih =>
    obtain ⟨qs, h1, h2⟩ := ih (fun p' hp' => ha p' (List.mem_cons_of_mem _ hp'))
    obtain ⟨m, hm, hmw⟩ := ha p List.mem_cons_self
    refine ⟨m :: qs, by simp [h1, hm], ?_⟩
    intro r hr
    cases hr with
    | head => exact hmw
    | tail _ hr => exact h2 r hr

/-- **Comprehension over a stage**: a formula with parameters in `L_w`, evaluated in `L_w`, defines
a set, which lies in every later stage. -/
theorem exists_defines (w : W) (φ : Form) (a : List (L o)) (ha : ∀ p ∈ a, stageLt o w p) :
    ∃ x, Defines o w φ a x ∧ ∀ w', o.lt w w' → stageLt o w' x := by
  obtain ⟨qs, h1, h2⟩ := exists_names o w a ha
  have hwf := Univ.node_wf o w φ qs h2
  exact ⟨mk o ⟨_, hwf⟩, h1 ▸ defines_mk o w φ qs hwf, fun w' hw' => ⟨⟨_, hwf⟩, rfl, hw'⟩⟩

/-- Every set lies in some stage, when there is no last stage. -/
theorem exists_stage (noLast : ∀ v : W, ∃ w, o.lt v w) (x : L o) : ∃ w, stageLt o w x := by
  obtain ⟨n, rfl⟩ := mk_surj o x
  obtain ⟨w, hw⟩ := noLast n.1.stage
  exact ⟨w, n, rfl, hw⟩

/-- Two sets lie in a common stage, when there is no last stage. -/
theorem exists_stage2 (noLast : ∀ v : W, ∃ w, o.lt v w) (x y : L o) :
    ∃ w, stageLt o w x ∧ stageLt o w y := by
  obtain ⟨a, ha⟩ := exists_stage o noLast x
  obtain ⟨b, hb⟩ := exists_stage o noLast y
  obtain ⟨c, hac, hbc, _⟩ := o.exists_max a b
  exact ⟨c, stageLt_mono o hac ha, stageLt_mono o hbc hb⟩

/-! ### The axioms -/

/-- **Separation over a stage**: for `x ∈ L_w` and parameters in `L_w`, the members of `x`
satisfying `φ` in `L_w` form a set. -/
theorem zf_sep (w : W) (φ : Form) (a : List (L o)) (ha : ∀ p ∈ a, stageLt o w p) (x : L o)
    (hx : stageLt o w x) :
    ∃ y, ∀ z, mem o z y ↔ mem o z x ∧ SatR (stageLt o w) (mem o) Eq φ (z :: a) := by
  obtain ⟨y, hy, _⟩ := exists_defines o w (.and (.mem 0 1) (Form.rename Form.skip1 φ)) (x :: a)
    (by
      intro p hp
      cases hp with
      | head => exact hx
      | tail _ hp => exact ha p hp)
  refine ⟨y, fun z => ?_⟩
  rw [hy.2 z]
  simp only [SatR_and]
  rw [SatR_mem01, SatR_rename φ Form.skip1 (z :: a) (z :: x :: a) (getElem?_skip1 z x a)]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨trans_stage o hx h1, h1, h2⟩

/-- **Pairing.** -/
theorem zf_pair (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (x y : L o) :
    ∃ p, ∀ z, mem o z p ↔ z = x ∨ z = y := by
  recover em => (Univ.classic em o).zf_pair noLast x y

/-- **Union.** -/
theorem zf_union (noLast : ∀ v : W, ∃ w, o.lt v w) (x : L o) :
    ∃ u, ∀ z, mem o z u ↔ ∃ y, mem o z y ∧ mem o y x := by
  obtain ⟨w, hx⟩ := exists_stage o noLast x
  obtain ⟨u, hu, _⟩ := exists_defines o w (.ex (.and (.mem 1 0) (.mem 0 2))) [x]
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact hx)
  refine ⟨u, fun z => ?_⟩
  rw [hu.2 z, SatR_ex]
  constructor
  · rintro ⟨_, y, _, h⟩
    rw [SatR_and, SatR_mem_at (a := z) (b := y) rfl rfl, SatR_mem_at (a := y) (b := x) rfl rfl]
      at h
    exact ⟨y, h.1, h.2⟩
  · rintro ⟨y, hzy, hyx⟩
    have hyw := trans_stage o hx hyx
    refine ⟨trans_stage o hyw hzy, y, hyw, ?_⟩
    rw [SatR_and, SatR_mem_at (a := z) (b := y) rfl rfl, SatR_mem_at (a := y) (b := x) rfl rfl]
    exact ⟨hzy, hyx⟩

/-- **Power set relative to a stage**: the subsets of `x` in `L_w` form a set. -/
theorem zf_power_stage (em : ∀ p : Prop, p ∨ ¬ p) (w : W) (x : L o) (hx : stageLt o w x) :
    ∃ p, ∀ y, mem o y p ↔ stageLt o w y ∧ Subset o y x := by
  recover em => (Univ.classic em o).zf_power_stage w x hx

/-- **Power set**, when the subsets of `x` are bounded in the stages. -/
theorem zf_power (em : ∀ p : Prop, p ∨ ¬ p) (x : L o)
    (hb : ∃ w, stageLt o w x ∧ ∀ y, Subset o y x → stageLt o w y) :
    ∃ p, ∀ y, mem o y p ↔ Subset o y x := by
  recover em => (Univ.classic em o).zf_power x hb

/-- **Replacement over a stage**: the image of `x ∈ L_w` under a relation defined by `φ` over
`L_w` (values `y` in `L_w`, `φ[y, z, a]`) is a set. -/
theorem zf_repl (w : W) (φ : Form) (a : List (L o)) (ha : ∀ p ∈ a, stageLt o w p) (x : L o)
    (hx : stageLt o w x) :
    ∃ r, ∀ y, mem o y r ↔
      stageLt o w y ∧ ∃ z, mem o z x ∧ SatR (stageLt o w) (mem o) Eq φ (y :: z :: a) := by
  obtain ⟨r, hr, _⟩ := exists_defines o w
    (.ex (.and (.mem 0 2) (Form.rename Form.swapSkip φ))) (x :: a)
    (by
      intro p hp
      cases hp with
      | head => exact hx
      | tail _ hp => exact ha p hp)
  refine ⟨r, fun y => ?_⟩
  rw [hr.2 y, SatR_ex]
  constructor
  · rintro ⟨hy, z, _, h⟩
    rw [SatR_and, SatR_mem02,
      SatR_rename φ Form.swapSkip (y :: z :: a) (z :: y :: x :: a) (getElem?_swapSkip z y x a)] at h
    exact ⟨hy, z, h.1, h.2⟩
  · rintro ⟨hy, z, hz, h⟩
    refine ⟨hy, z, trans_stage o hx hz, ?_⟩
    rw [SatR_and, SatR_mem02,
      SatR_rename φ Form.swapSkip (y :: z :: a) (z :: y :: x :: a) (getElem?_swapSkip z y x a)]
    exact ⟨hz, h⟩

/-- **Extensionality.** -/
theorem zf_ext (x y : L o) (h : ∀ z, mem o z x ↔ mem o z y) : x = y := ext o x y h

/-- **Foundation**: every set with a member has an `∈`-minimal member. -/
theorem zf_found (em : ∀ p : Prop, p ∨ ¬ p) (x : L o) (h : ∃ y, mem o y x) :
    ∃ y, mem o y x ∧ ∀ z, mem o z y → ¬ mem o z x := by
  recover em => (Univ.classic em o).zf_found x h

/-- **Infinity**: `ω` contains `∅` and is closed under `y ↦ y ∪ {y}`. -/
theorem zf_infinity {o : WO W} (em : ∀ p : Prop, p ∨ ¬ p) (S : NatStages o) :
    ∃ x, (∃ e, mem o e x ∧ ∀ z, ¬ mem o z e) ∧
      ∀ y, mem o y x → ∃ y', mem o y' x ∧ ∀ z, mem o z y' ↔ mem o z y ∨ z = y := by
  recover em => (S.toUniv em).zf_infinity

/-- **Choice by `L.lt`**: on the members of every set, `L.lt` is a well-order, and `L.eps`
chooses a member of every nonempty member. -/
theorem zf_choice (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)
    (x : L o) :
    WellFounded (fun a b : {y // mem o y x} => lt o a.1 b.1) ∧
      (∀ a b c : {y // mem o y x}, lt o a.1 b.1 → lt o b.1 c.1 → lt o a.1 c.1) ∧
      (∀ a b : {y // mem o y x}, lt o a.1 b.1 ∨ a = b ∨ lt o b.1 a.1) ∧
      ∀ y, mem o y x → ∀ hne : (∃ z, mem o z y),
        mem o (eps o em uc (fun z => mem o z y) hne) y := by
  obtain ⟨hwf, htr, htri⟩ := lt_wellOrder o em
  exact ⟨InvImage.wf (fun a : {y // mem o y x} => a.1) hwf, fun a b c => htr,
    fun a b => (htri a.1 b.1).imp_right (Or.imp_left Subtype.ext), fun y _ hne => eps_mem o em uc _ hne⟩

end L

/-! ## A well-order without a last stage -/

/-- `Nat` with `<`: a witness for the hypothesis `noLast` (no last stage). -/
def natWO : WO Nat where
  lt := (· < ·)
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  tri := Nat.lt_trichotomy

theorem natWO_noLast : ∀ v : Nat, ∃ w, natWO.lt v w := fun v => ⟨v + 1, Nat.lt_succ_self v⟩

end Constructible.Hierarchy
