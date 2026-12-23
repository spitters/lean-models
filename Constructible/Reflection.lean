/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.SatisfactionStage

/-!
# The reflection principle under closure hypotheses on `W`

The reflection of an arbitrary formula to a stage needs two closure properties of the stages `W`,
taken as hypotheses:

* `Collects o`: for a stage `u` and a relation `R` total on the lists of `L_u`, there is one bound `b`
  such that every list has a value at most `b` (collection for `W` over the lists of a stage);
* `SeqBounded o`: every `ℕ`-indexed sequence of stages is bounded.

Results:

* `L.ClosedForWitness`: `L_w` contains a witness for `ψ` whenever `L W` has one, at every valuation in `L_w`;
* `L.exists_closedForWitness`: **for a list of formulas and a stage `w₀`, some stage `w ≥ w₀` is closed
  for all of them** (the union of an `ω`-chain of bounds, built with `uc`);
* `L.reflection`: **every formula reflects to arbitrarily high stages** (Lévy–Montague
  reflection for `L W`, Tarski–Vaught over the subformulas);
* `L.separation`: **separation for every formula** in `L W`;
* `L.replacement`: **replacement for every formula functional on the set**;
* `L.powerSet`: **power set** under collection over the subclasses of a stage
  (`L.CollectsPow`);
* `L.seqBounded_of_collects`: with the numerals, `L.Collects` implies `L.SeqBounded`, so
  `L.reflection_collects` needs collection only.

The hypotheses hold vacuously for an empty `W`. Classically they hold when `W` has the order type of a
regular uncountable cardinal.

Counterpart: the reflection principle (Lévy 1960, Montague 1961); Jech, *Set Theory*,
Theorem 12.14; Devlin, *Constructibility*, I.9 (reflection) and II.2 (separation in `L`).
-/

namespace Constructible.Hierarchy

universe u

variable {W : Type u} (o : WO W)

namespace L

/-- Collection for `W` over the lists of a stage. -/
def Collects : Prop :=
  ∀ (u : W) (R : List (L o) → W → Prop),
    (∀ v : List (L o), (∀ x ∈ v, stageLt o u x) → ∃ s, R v s) →
      ∃ b, ∀ v : List (L o), (∀ x ∈ v, stageLt o u x) → ∃ s, o.le s b ∧ R v s

/-- Every `ℕ`-indexed sequence of stages is bounded. -/
def SeqBounded : Prop := ∀ f : Nat → W, ∃ b, ∀ n, o.lt (f n) b

/-- `L_w` is closed for witnesses of `ψ`. -/
def ClosedForWitness (w : W) (ψ : Form) : Prop :=
  ∀ v : List (L o), (∀ y ∈ v, stageLt o w y) →
    (∃ x, SatR (fun _ => True) (mem o) Eq ψ (x :: v)) →
      ∃ x, stageLt o w x ∧ SatR (fun _ => True) (mem o) Eq ψ (x :: v)

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)
  (noLast : ∀ v : W, ∃ w, o.lt v w)

theorem le_trans_W {a b c : W} (h1 : o.le a b) (h2 : o.le b c) : o.le a c := by
  rcases h1 with h1 | rfl
  · exact o.le_of_lt (o.lt_of_lt_of_le h1 h2)
  · exact h2

/-- The requirement on a bound `s` for the witnesses of `ψ` at `v`. -/
def WitnessBound (ψ : Form) (v : List (L o)) (s : W) : Prop :=
  (∃ x, SatR (fun _ => True) (mem o) Eq ψ (x :: v)) →
    ∃ x, stageLt o s x ∧ SatR (fun _ => True) (mem o) Eq ψ (x :: v)

theorem witnessBound_mono {ψ : Form} {v : List (L o)} {s s' : W} (h : o.le s s') (hs : WitnessBound o ψ v s) :
    WitnessBound o ψ v s' := fun hx => by
  obtain ⟨x, hx1, hx2⟩ := hs hx
  exact ⟨x, stageLt_mono o h hx1, hx2⟩

include em noLast in
theorem exists_witnessBound (ψ : Form) (v : List (L o)) (u : W) : ∃ s, WitnessBound o ψ v s := by
  rcases em (∃ x, SatR (fun _ => True) (mem o) Eq ψ (x :: v)) with ⟨x, hx⟩ | h
  · obtain ⟨s, hs⟩ := exists_stage o noLast x
    exact ⟨s, fun _ => ⟨x, hs, hx⟩⟩
  · exact ⟨u, fun h' => absurd h' h⟩

/-- `b` bounds the witnesses of all `ψ ∈ ψs` at the lists of `L_u`, and `u < b`. -/
def IsWitnessBound (ψs : List Form) (u b : W) : Prop :=
  o.lt u b ∧ ∀ ψ ∈ ψs, ∀ v : List (L o), (∀ x ∈ v, stageLt o u x) → WitnessBound o ψ v b

include em noLast in
theorem exists_isWitnessBound (hC : Collects o) (ψs : List Form) (u : W) : ∃ b, IsWitnessBound o ψs u b := by
  induction ψs with
  | nil =>
    obtain ⟨b, hb⟩ := noLast u
    exact ⟨b, hb, fun ψ hψ => absurd hψ (List.not_mem_nil)⟩
  | cons ψ ψs ih =>
    obtain ⟨b₁, hb₁, hb₁'⟩ := ih
    obtain ⟨b₂, hb₂⟩ := hC u (WitnessBound o ψ) (fun v _ => exists_witnessBound o em noLast ψ v u)
    obtain ⟨b, h1, h2, _⟩ := o.exists_max b₁ b₂
    refine ⟨b, o.lt_of_lt_of_le hb₁ h1, fun χ hχ v hv => ?_⟩
    rcases List.mem_cons.1 hχ with rfl | hχ
    · obtain ⟨s, hs, hR⟩ := hb₂ v hv
      exact witnessBound_mono o (le_trans_W o hs h2) hR
    · exact witnessBound_mono o h1 (hb₁' χ hχ v hv)

/-- The least good bound. -/
def LeastGood (ψs : List Form) (u b : W) : Prop :=
  IsWitnessBound o ψs u b ∧ ∀ b', IsWitnessBound o ψs u b' → ¬ o.lt b' b

theorem leastGood_unique {ψs : List Form} {u b b' : W} (h : LeastGood o ψs u b)
    (h'' : LeastGood o ψs u b') : b = b' := by
  rcases o.tri b b' with h1 | h1 | h1
  · exact absurd h1 (h''.2 b h.1)
  · exact h1
  · exact absurd h1 (h.2 b' h''.1)

include em uc noLast in
/-- **Closure**: for a list of formulas and a stage `w₀`, some stage `w ≥ w₀` is closed for the
witnesses of each of them. -/
theorem exists_closedForWitness (hC : Collects o) (hS : SeqBounded o) (ψs : List Form) (w₀ : W) :
    ∃ w, o.le w₀ w ∧ ∀ ψ ∈ ψs, ClosedForWitness o w ψ := by
  -- the least good bound, as a function
  have hne : ∀ u, ∃ b, LeastGood o ψs u b := fun u => by
    obtain ⟨b, hb, hmin⟩ :=
      exists_min em o.lt o.wf (IsWitnessBound o ψs u) (exists_isWitnessBound o em noLast hC ψs u)
    exact ⟨b, hb, hmin⟩
  let step : W → W := fun u => (uc {b // LeastGood o ψs u b}
    ⟨fun a b => Subtype.ext (leastGood_unique o a.2 b.2)⟩
    (let ⟨b, hb⟩ := hne u; ⟨⟨b, hb⟩⟩)).1
  have hstep : ∀ u, LeastGood o ψs u (step u) := fun u => (uc {b // LeastGood o ψs u b}
    ⟨fun a b => Subtype.ext (leastGood_unique o a.2 b.2)⟩
    (let ⟨b, hb⟩ := hne u; ⟨⟨b, hb⟩⟩)).2
  let f : Nat → W := fun n => Nat.rec w₀ (fun _ u => step u) n
  have hf : ∀ n, f (n + 1) = step (f n) := fun _ => rfl
  have hinc : ∀ n, o.lt (f n) (f (n + 1)) := fun n => by
    rw [hf n]
    exact (hstep (f n)).1.1
  have hmono : ∀ n m, n ≤ m → o.le (f n) (f m) := by
    intro n m hnm
    induction m with
    | zero =>
      rw [Nat.le_zero.1 hnm]
      exact Or.inr rfl
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hnm with h | h
      · exact le_trans_W o (ih (Nat.le_of_lt_succ h)) (o.le_of_lt (hinc m))
      · rw [h]
        exact Or.inr rfl
  -- the least upper bound
  obtain ⟨w, hw, hwmin⟩ := exists_min em o.lt o.wf (fun b => ∀ n, o.lt (f n) b) (hS f)
  have below : ∀ v, o.lt v w → ∃ n, o.lt v (f n) := by
    intro v hv
    rcases em (∃ n, ¬ o.lt (f n) v) with ⟨n, hn⟩ | h
    · refine ⟨n + 1, ?_⟩
      rcases o.tri (f n) v with h1 | h1 | h1
      · exact absurd h1 hn
      · rw [← h1]
        exact hinc n
      · exact o.trans h1 (hinc n)
    · exact absurd hv (hwmin v fun n => by
        rcases em (o.lt (f n) v) with h1 | h1
        · exact h1
        · exact absurd ⟨n, h1⟩ h)
  have stage_below : ∀ x, stageLt o w x → ∃ n, stageLt o (f n) x := by
    rintro x ⟨m, rfl, hm⟩
    obtain ⟨n, hn⟩ := below _ hm
    exact ⟨n, m, rfl, hn⟩
  have list_below : ∀ v : List (L o), (∀ y ∈ v, stageLt o w y) →
      ∃ n, ∀ y ∈ v, stageLt o (f n) y := by
    intro v
    induction v with
    | nil => exact fun _ => ⟨0, fun y hy => absurd hy List.not_mem_nil⟩
    | cons a v ih =>
      intro hv
      obtain ⟨n₁, h₁⟩ := ih fun y hy => hv y (List.mem_cons_of_mem a hy)
      obtain ⟨n₂, h₂⟩ := stage_below a (hv a List.mem_cons_self)
      refine ⟨max n₁ n₂, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact stageLt_mono o (hmono _ _ (Nat.le_max_right _ _)) h₂
      · exact stageLt_mono o (hmono _ _ (Nat.le_max_left _ _)) (h₁ y hy)
  refine ⟨w, o.le_of_lt (hw 0), fun ψ hψ v hv hex => ?_⟩
  obtain ⟨n, hn⟩ := list_below v hv
  have hR := (hstep (f n)).1.2 ψ hψ v hn
  rw [← hf n] at hR
  obtain ⟨x, hx, hsat⟩ := hR hex
  exact ⟨x, stageLt_mono o (o.le_of_lt (hw (n + 1))) hx, hsat⟩

/-- **Tarski–Vaught**: a stage closed for the witnesses of all subformulas of `φ` reflects `φ`. -/
theorem reflects_of_closed {w : W} : ∀ φ : Form, (∀ ψ ∈ φ.subs, ClosedForWitness o w ψ) → Reflects o φ w := by
  intro φ
  induction φ with
  | mem i j => exact fun _ _ _ => Iff.rfl
  | eq i j => exact fun _ _ _ => Iff.rfl
  | neg φ ih =>
    intro hc v hv
    exact not_congr (ih (fun ψ hψ => hc ψ (List.mem_cons_of_mem _ hψ)) v hv)
  | and φ ψ ih ih' =>
    intro hc v hv
    exact and_congr (ih (fun χ hχ => hc χ (List.mem_cons_of_mem _ (List.mem_append_left _ hχ))) v hv)
      (ih' (fun χ hχ => hc χ (List.mem_cons_of_mem _ (List.mem_append_right _ hχ))) v hv)
  | ex φ ih =>
    intro hc v hv
    have hc' : ∀ ψ ∈ φ.subs, ClosedForWitness o w ψ := fun ψ hψ => hc ψ (List.mem_cons_of_mem _ hψ)
    have hcφ : ClosedForWitness o w φ := hc' φ (Form.self_mem_subs φ)
    have hvx : ∀ x, stageLt o w x → ∀ y ∈ x :: v, stageLt o w y := fun x hx y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hv y hy
    constructor
    · rintro ⟨x, hx, hsat⟩
      exact ⟨x, trivial, (ih hc' (x :: v) (hvx x hx)).1 hsat⟩
    · rintro ⟨x, _, hsat⟩
      obtain ⟨x', hx', hsat'⟩ := hcφ v hv ⟨x, hsat⟩
      exact ⟨x', hx', (ih hc' (x' :: v) (hvx x' hx')).2 hsat'⟩

include em uc noLast in
/-- **The reflection principle for `L W`**: under collection for `W` over the lists of a stage
and bounded `ℕ`-sequences of stages, for every formula and every stage `w₀` the formula reflects to
some stage `w ≥ w₀`. -/
theorem reflection (hC : Collects o) (hS : SeqBounded o) (φ : Form) (w₀ : W) :
    ∃ w, o.le w₀ w ∧ Reflects o φ w := by
  obtain ⟨w, hw, hcl⟩ := exists_closedForWitness o em uc noLast hC hS φ.subs w₀
  exact ⟨w, hw, reflects_of_closed o φ hcl⟩

include em uc noLast in
/-- **Separation for every formula** in `L W`, under the hypotheses of `L.reflection`. -/
theorem separation (hC : Collects o) (hS : SeqBounded o) (φ : Form) (a : List (L o)) (x : L o) :
    ∃ y, ∀ z, mem o z y ↔ mem o z x ∧ SatR (fun _ => True) (mem o) Eq φ (z :: a) := by
  -- a stage containing `x` and the parameters
  have hst : ∀ l : List (L o), ∃ w₀, ∀ p ∈ l, stageLt o w₀ p := by
    intro l
    induction l with
    | nil =>
      obtain ⟨w₀, _⟩ := exists_stage o noLast x
      exact ⟨w₀, fun p hp => absurd hp List.not_mem_nil⟩
    | cons q l ih =>
      obtain ⟨w₁, h₁⟩ := ih
      obtain ⟨w₂, h₂⟩ := exists_stage o noLast q
      obtain ⟨w₃, h13, h23, _⟩ := o.exists_max w₁ w₂
      refine ⟨w₃, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact stageLt_mono o h23 h₂
      · exact stageLt_mono o h13 (h₁ p hp)
  obtain ⟨w₀, hw₀⟩ := hst (x :: a)
  obtain ⟨w, hw, hrefl⟩ := reflection o em uc noLast hC hS φ w₀
  exact zf_sep_reflect o w φ hrefl a (fun p hp => stageLt_mono o hw (hw₀ p (List.mem_cons_of_mem _ hp)))
    x (stageLt_mono o hw (hw₀ x List.mem_cons_self))

include em uc noLast in
/-- **Replacement for every formula functional on the set** in `L W`, under the hypotheses of
`L.reflection` (collection bounds the stages of the values). -/
theorem replacement (hC : Collects o) (hS : SeqBounded o) (φ : Form) (a : List (L o)) (x : L o)
    (hfun : ∀ z y y', mem o z x → SatR (fun _ => True) (mem o) Eq φ (y :: z :: a) →
      SatR (fun _ => True) (mem o) Eq φ (y' :: z :: a) → y = y') :
    ∃ r, ∀ y, mem o y r ↔ ∃ z, mem o z x ∧ SatR (fun _ => True) (mem o) Eq φ (y :: z :: a) := by
  -- a stage containing `x` and the parameters
  have hst : ∀ l : List (L o), ∃ w₀, ∀ p ∈ l, stageLt o w₀ p := by
    intro l
    induction l with
    | nil =>
      obtain ⟨w₀, _⟩ := exists_stage o noLast x
      exact ⟨w₀, fun p hp => absurd hp List.not_mem_nil⟩
    | cons q l ih =>
      obtain ⟨w₁, h₁⟩ := ih
      obtain ⟨w₂, h₂⟩ := exists_stage o noLast q
      obtain ⟨w₃, h13, h23, _⟩ := o.exists_max w₁ w₂
      refine ⟨w₃, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact stageLt_mono o h23 h₂
      · exact stageLt_mono o h13 (h₁ p hp)
  obtain ⟨u, hu⟩ := hst (x :: a)
  have hxu : stageLt o u x := hu x List.mem_cons_self
  -- a bound for the stages of the values
  let R : List (L o) → W → Prop := fun l s => ∀ z, l = [z] → mem o z x →
    ∀ y, SatR (fun _ => True) (mem o) Eq φ (y :: z :: a) → stageLt o s y
  obtain ⟨b, hb⟩ := hC u R (fun l _ => by
    rcases em (∃ z y, l = [z] ∧ mem o z x ∧ SatR (fun _ => True) (mem o) Eq φ (y :: z :: a))
      with ⟨z, y, rfl, hz, hy⟩ | h
    · obtain ⟨s, hs⟩ := exists_stage o noLast y
      refine ⟨s, fun z' hz' _ y' hy' => ?_⟩
      cases hz'
      rw [hfun z y' y hz hy' hy]
      exact hs
    · exact ⟨u, fun z hl hz y hy => absurd ⟨z, y, hl, hz, hy⟩ h⟩)
  obtain ⟨w₀, h1, h2, _⟩ := o.exists_max u b
  obtain ⟨w, hw, hrefl⟩ := reflection o em uc noLast hC hS φ w₀
  refine zf_repl_reflect o w φ hrefl a
    (fun p hp => stageLt_mono o (le_trans_W o h1 hw) (hu p (List.mem_cons_of_mem _ hp)))
    x (stageLt_mono o (le_trans_W o h1 hw) hxu) (fun z y hz hy => ?_)
  obtain ⟨s, hs, hR⟩ := hb [z] (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact trans_stage o hxu hz
    · exact absurd hp List.not_mem_nil)
  exact stageLt_mono o (le_trans_W o hs (le_trans_W o h2 hw)) (hR z rfl hz y hy)

/-- Collection for `W` over the subclasses of a stage. -/
def CollectsPow : Prop :=
  ∀ (u : W) (R : (L o → Prop) → W → Prop), (∀ P, ∃ s, R P s) →
    ∃ b, ∀ P : L o → Prop, (∀ z, P z → stageLt o u z) → ∃ s, o.le s b ∧ R P s

include em noLast in
/-- **Power set** in `L W`, under collection for `W` over the subclasses of a stage: the subsets
of `x` in `L W` are bounded in the stages. -/
theorem powerSet (hP : CollectsPow o) (x : L o) :
    ∃ p, ∀ y, mem o y p ↔ Subset o y x := by
  obtain ⟨u, hu⟩ := exists_stage o noLast x
  let R : (L o → Prop) → W → Prop := fun P s => ∀ y, (∀ z, mem o z y ↔ P z) → stageLt o s y
  obtain ⟨b, hb⟩ := hP u R (fun P => by
    rcases em (∃ y, ∀ z, mem o z y ↔ P z) with ⟨y, hy⟩ | h
    · obtain ⟨s, hs⟩ := exists_stage o noLast y
      refine ⟨s, fun y' hy' => ?_⟩
      rw [ext o y' y fun z => (hy' z).trans (hy z).symm]
      exact hs
    · exact ⟨u, fun y hy => absurd ⟨y, hy⟩ h⟩)
  obtain ⟨w, h1, h2, _⟩ := o.exists_max u b
  refine zf_power o em x ⟨w, stageLt_mono o h1 hu, fun y hy => ?_⟩
  obtain ⟨s, hs, hR⟩ := hb (fun z => mem o z y) (fun z hz => trans_stage o hu (hy z hz))
  exact stageLt_mono o (le_trans_W o hs h2) (hR y fun _ => Iff.rfl)

include em noLast in
/-- **Collection bounds the `ℕ`-sequences of stages**: with the numerals of `L W`, `L.Collects`
implies `L.SeqBounded`. -/
theorem seqBounded_of_collects (S : NatStages o) (hC : Collects o) : SeqBounded o := by
  intro f
  obtain ⟨u, hu⟩ := noLast S.om
  let R : List (L o) → W → Prop := fun l s => ∀ k, l = [numeral S k] → o.lt (f k) s
  obtain ⟨b, hb⟩ := hC u R (fun l _ => by
    rcases em (∃ k, l = [numeral S k]) with ⟨k, rfl⟩ | h
    · obtain ⟨s, hs⟩ := noLast (f k)
      refine ⟨s, fun k' hk' => ?_⟩
      have hkk : k = k' := numeral_injective S em (List.head_eq_of_cons_eq hk')
      rw [← hkk]
      exact hs
    · exact ⟨u, fun k hk => absurd ⟨k, hk⟩ h⟩)
  obtain ⟨b', hb'⟩ := noLast b
  refine ⟨b', fun k => ?_⟩
  obtain ⟨s, hs, hR⟩ := hb [numeral S k] (fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact numeral_stage S k (o.trans (S.lt_om k) hu)
    · exact absurd hx List.not_mem_nil)
  exact o.lt_of_lt_of_le (hR k rfl) (le_trans_W o hs (o.le_of_lt hb'))

include em uc noLast in
/-- **Reflection from collection alone** (with the numerals of `L W`). -/
theorem reflection_collects (S : NatStages o) (hC : Collects o) (φ : Form) (w₀ : W) :
    ∃ w, o.le w₀ w ∧ Reflects o φ w :=
  reflection o em uc noLast hC (seqBounded_of_collects o em noLast S hC) φ w₀

end L

end Constructible.Hierarchy
