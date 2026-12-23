/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Cardinal

/-!
# Skolem hulls, the collapse, and the statement of condensation

The statements are relative to `[Truth]` and over a universe `M : UnivC V S`; the classical ones are
recovered at `UnivC.classic em uc o`. The classical hull is a separate inductive predicate.

* `Elem X δ`: the predicate `X` on the sets is an elementary substructure of `(L_δ, ∈)`; `elem_J`: its closure
  `fun x => J (X x)` is one.
* `Hull δ B`: the Skolem hull of `B ∩ L_δ` in `L_δ`, the least predicate containing
  `B ∩ L_δ` and closed under the `lt`-least witnesses (`eps`) of existential formulas with
  parameters in it. `hull_elem` (Tarski–Vaught): **the hull is an elementary substructure of
  `L_δ`**; `hull_base`, `hull_stage`.
* `elem_ext`: an elementary substructure of `L_δ` is extensional. With well-foundedness
  (`mem_wf`), `(X, ∈)` is a well-founded extensional structure: structurally it is its own
  transitive collapse (Osius; Shulman), so the collapse step of condensation is the statement that
  this structure is isomorphic to a stage.
* `CondensationIso`: an elementary substructure of `L_δ` (`δ` a limit) is isomorphic to some
  `(L_γ, ∈)`, `γ ≤ δ` (Devlin's condensation lemma). `L.Condensation`: the form for subsets: for
  `x ∈ L_α` with `α` infinite, every constructible subset of `x` lies in `L_v` for every `v > α` onto
  whose ordinal there is no surjection from the ordinal of `α`. Both are definitions of statements.
  `L.CondensationIso` holds under `em`, `uc` and no last stage (`L.condensation`,
  `Constructible.Condensation.Main`). `L.Condensation` follows from a bound on the height of the collapse
  (`L.condensation_of_height`, `Constructible.Condensation.HullSize`); this bound is a hypothesis there.

`L.Condensation` assumes that the limit stages are unbounded in `W`: the Skolem hull of a subset
of `L_δ` is formed in a later limit stage, and the surjection witnessing the size of the hull lies
in a stage above that limit.

Counterpart: Gödel's condensation; Devlin, *Constructibility*, II.5 (Lemma 5.2, the condensation
lemma, and Theorem 5.5, `L ⊨ GCH`); Jech, *Set Theory*, Lemma 13.17; Kunen, *Set Theory*, VI.4;
Osius, *Categorical set theory* (1974) and Shulman, *Comparing material and structural set
theories* (2019) for the collapse of a well-founded extensional relation.
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Rel

open Truth
open Hierarchy (Form)

/-- Satisfaction does not see the closure of the domain. -/
theorem satR_J [Truth] {α : Type u} {D : α → Prop} {m e : α → α → Prop} (φ : Form) :
    ∀ v : List α, SatR (fun x => J (D x)) m e φ v ↔ SatR D m e φ v := by
  induction φ with
  | mem i j => exact fun v => Iff.rfl
  | eq i j => exact fun v => Iff.rfl
  | neg φ ih => exact fun v => imp_congr (ih v) Iff.rfl
  | and φ ψ ih₁ ih₂ => exact fun v => and_congr (ih₁ v) (ih₂ v)
  | ex φ ih =>
    intro v
    simp only [SatR]
    constructor
    · intro h
      jobtain ⟨x, hx, hs⟩ := h
      jobtain hx := hx
      exact ret ⟨x, hx, (ih _).1 hs⟩
    · exact map fun ⟨x, hx, hs⟩ => ⟨x, ret hx, (ih _).2 hs⟩

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- **Elementary substructure** of `(L_δ, ∈)`. -/
def Elem (X : S → Prop) (δ : V) : Prop :=
  (∀ x, X x → M.stageLt δ x) ∧
    ∀ (φ : Form) (v : List S), (∀ y ∈ v, X y) → (SatR X M.mem Eq φ v ↔ M.Sat δ φ v)

/-- The predicate of the least witness: `x ∈ L_δ` and `L_δ ⊨ φ[x, v]`. -/
def WitP (δ : V) (φ : Form) (v : List S) (x : S) : Prop := M.stageLt δ x ∧ M.Sat δ φ (x :: v)

instance (δ : V) (φ : Form) (v : List S) (x : S) : Closed (M.WitP δ φ v x) := inferInstanceAs (Closed (_ ∧ _))

variable {M}

/-- The closure of an elementary substructure is an elementary substructure. -/
theorem elem_J {X : S → Prop} {δ : V} (hX : M.Elem X δ) : M.Elem (fun x => J (X x)) δ := by
  refine ⟨fun x h => ?_, fun φ v hv => ?_⟩
  · jobtain h := h
    exact hX.1 x h
  · jobtain hv := list_J v hv
    exact (satR_J φ v).trans (hX.2 φ v hv)

/-- **An elementary substructure of `L_δ` is extensional**: the collapse of `(X, ∈)` is `(X, ∈)`
itself, up to extensionality. -/
theorem elem_ext {X : S → Prop} {δ : V} (hX : M.Elem X δ) {x y : S} (hx : X x) (hy : X y)
    (h : ∀ z, X z → (M.mem z x ↔ M.mem z y)) : x = y := by
  -- the formula `∀ z, z ∈ v₀ ↔ z ∈ v₁` holds in `X`, hence in `L_δ`
  have hX' := hX.2 (.all (.iff (.mem 0 1) (.mem 0 2))) [x, y] (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hx
    · exact hy)
  simp only [Sat, SatR_all, SatR_iff, SatR_mem01, SatR_mem02] at hX'
  have hδ := hX'.1 h
  exact M.ext x y fun z => ⟨fun hz => (hδ z (M.trans_stage (hX.1 x hx) hz)).1 hz,
    fun hz => (hδ z (M.trans_stage (hX.1 y hy) hz)).2 hz⟩

variable (M)

/-- `X` and `L_γ` are isomorphic `∈`-structures. -/
def IsoStage (X : S → Prop) (γ : V) : Prop :=
  ∃ (f : S → S → Prop),
    (∀ x, X x → J (∃ y, M.stageLt γ y ∧ f x y)) ∧ (∀ y, M.stageLt γ y → J (∃ x, X x ∧ f x y)) ∧
    (∀ x y y', f x y → f x y' → y = y') ∧ (∀ x x' y, f x y → f x' y → x = x') ∧
    (∀ x x' y y', X x → X x' → f x y → f x' y' → (M.mem x x' ↔ M.mem y y'))

/-- **The condensation lemma, structural form** (statement): every elementary substructure of a
limit stage `L_δ` is isomorphic to a stage `L_γ` with `γ ≤ δ`. -/
def CondensationIso : Prop :=
  ∀ (X : S → Prop) (δ : V), M.o.IsLimit δ → M.Elem X δ → J (∃ γ, M.o.le γ δ ∧ M.IsoStage X γ)

/-- `α` is an infinite stage: some nonzero limit stage is at most `α`. -/
def InfStage (α : V) : Prop := J (∃ u, M.o.le u α ∧ M.o.IsLimit u ∧ J (∃ u₀, M.o.lt u₀ u))

/-- **Condensation for subsets** (statement), as `L.Condensation` below. -/
def Condensation : Prop :=
  (∀ d, J (∃ e, M.o.lt d e ∧ M.o.IsLimit e)) →
    ∀ (α v : V) (x s : S), M.InfStage α → M.o.lt α v → M.stageLt α x → M.Subset s x →
      (∀ f, M.Surj f (M.ordL α) (M.ordL v) → J False) → M.stageLt v s

/-- The statement of `Condensation` without the hypothesis `α < v` (`condensation_noBound_false`). -/
def CondensationNoBound : Prop :=
  (∀ d, J (∃ e, M.o.lt d e ∧ M.o.IsLimit e)) →
    ∀ (α v : V) (x s : S), M.InfStage α → M.stageLt α x → M.Subset s x →
      (∀ f, M.Surj f (M.ordL α) (M.ordL v) → J False) → M.stageLt v s

end Constructible.Univ

namespace Constructible.UnivC

open Hierarchy (Form)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} (M : UnivC V S)

/-- **The Skolem hull** of `B ∩ L_δ` in `L_δ`, with the `lt`-least witnesses as Skolem
functions. A witness is taken as soon as one exists under the modality. -/
inductive Hull (δ : V) (B : S → Prop) : S → Prop
  | base {x : S} : B x → M.stageLt δ x → Hull δ B x
  | wit (φ : Form) (v : List S) (hv : ∀ y ∈ v, Hull δ B y) (h : J (∃ x, M.WitP δ φ v x)) :
      Hull δ B (M.eps (M.WitP δ φ v) h)

theorem hull_stage {δ : V} {B : S → Prop} {x : S} (h : M.Hull δ B x) : M.stageLt δ x := by
  cases h with
  | base _ hx => exact hx
  | wit φ v _ h => exact (M.eps_mem _ h).1

/-- **Tarski–Vaught**: the Skolem hull is an elementary substructure of `L_δ`. -/
theorem hull_elem (δ : V) (B : S → Prop) : M.Elem (M.Hull δ B) δ := by
  refine ⟨fun x h => M.hull_stage h, ?_⟩
  intro φ
  induction φ with
  | mem i j => exact fun v _ => Iff.rfl
  | eq i j => exact fun v _ => Iff.rfl
  | neg φ ih => exact fun v hv => imp_congr (ih v hv) Iff.rfl
  | and φ ψ ih₁ ih₂ => exact fun v hv => and_congr (ih₁ v hv) (ih₂ v hv)
  | ex φ ih =>
    intro v hv
    have hv' : ∀ x, M.Hull δ B x → ∀ y ∈ x :: v, M.Hull δ B y := by
      intro x hx y hy
      cases hy with
      | head => exact hx
      | tail _ hy => exact hv y hy
    constructor
    · exact map fun ⟨x, hx, h⟩ => ⟨x, M.hull_stage hx, (ih (x :: v) (hv' x hx)).1 h⟩
    · intro hex
      have hH : M.Hull δ B (M.eps (M.WitP δ φ v) hex) := .wit φ v hv hex
      exact ret ⟨_, hH, (ih (_ :: v) (hv' _ hH)).2 (M.eps_mem (M.WitP δ φ v) hex).2⟩

end Constructible.UnivC

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- **Elementary substructure** of `(L_δ, ∈)`. -/
def Elem (X : L o → Prop) (δ : W) : Prop :=
  (∀ x, X x → stageLt o δ x) ∧
    ∀ (φ : Form) (v : List (L o)), (∀ y ∈ v, X y) →
      (SatR X (mem o) Eq φ v ↔ SatR (stageLt o δ) (mem o) Eq φ v)

variable (em : ∀ p : Prop, p ∨ ¬ p) (uc : ∀ α : Type u, Subsingleton α → Nonempty α → α)

/-- The predicate of the least witness: `x ∈ L_δ` and `L_δ ⊨ φ[x, v]`. -/
def WitP (δ : W) (φ : Form) (v : List (L o)) (x : L o) : Prop :=
  stageLt o δ x ∧ SatR (stageLt o δ) (mem o) Eq φ (x :: v)

/-- **The Skolem hull** of `B ∩ L_δ` in `L_δ`, with the `L.lt`-least witnesses as Skolem
functions. -/
inductive Hull (δ : W) (B : L o → Prop) : L o → Prop
  | base {x : L o} : B x → stageLt o δ x → Hull δ B x
  | wit (φ : Form) (v : List (L o)) (hv : ∀ y ∈ v, Hull δ B y) (h : ∃ x, WitP o δ φ v x) :
      Hull δ B (eps o em uc (WitP o δ φ v) h)

theorem hull_stage {δ : W} {B : L o → Prop} {x : L o} (h : Hull o em uc δ B x) :
    stageLt o δ x := by
  cases h with
  | base _ hx => exact hx
  | wit φ v _ h => exact (eps_mem o em uc _ h).1

theorem hull_base {δ : W} {B : L o → Prop} {x : L o} (hB : B x) (hx : stageLt o δ x) :
    Hull o em uc δ B x :=
  .base hB hx

/-- **Tarski–Vaught**: the Skolem hull is an elementary substructure of `L_δ`. -/
theorem hull_elem (δ : W) (B : L o → Prop) : Elem o (Hull o em uc δ B) δ := by
  refine ⟨fun x h => hull_stage o em uc h, ?_⟩
  intro φ
  induction φ with
  | mem i j => intro v _; exact Iff.rfl
  | eq i j => intro v _; exact Iff.rfl
  | neg φ ih =>
    intro v hv
    exact not_congr (ih v hv)
  | and φ ψ ih₁ ih₂ =>
    intro v hv
    exact and_congr (ih₁ v hv) (ih₂ v hv)
  | ex φ ih =>
    intro v hv
    simp only [SatR]
    have hv' : ∀ x, Hull o em uc δ B x → ∀ y ∈ x :: v, Hull o em uc δ B y := by
      intro x hx y hy
      cases hy with
      | head => exact hx
      | tail _ hy => exact hv y hy
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hull_stage o em uc hx, (ih (x :: v) (hv' x hx)).1 h⟩
    · rintro ⟨x, hx, h⟩
      have hex : ∃ x, WitP o δ φ v x := ⟨x, hx, h⟩
      have hH : Hull o em uc δ B (eps o em uc (WitP o δ φ v) hex) := .wit φ v hv hex
      exact ⟨_, hH, (ih (_ :: v) (hv' _ hH)).2 (eps_mem o em uc _ hex).2⟩

include em in
/-- **An elementary substructure of `L_δ` is extensional**: the collapse of `(X, ∈)` is `(X, ∈)`
itself, up to `L.ext`. -/
theorem elem_ext {X : L o → Prop} {δ : W} (hX : Elem o X δ) {x y : L o} (hx : X x) (hy : X y)
    (h : ∀ z, X z → (mem o z x ↔ mem o z y)) : x = y := by
  recover em => Univ.elem_ext (M := Univ.classic em o) (X := X) (δ := δ) (by recover hX) hx hy h

/-- `X` and `L_γ` are isomorphic `∈`-structures. -/
def IsoStage (X : L o → Prop) (γ : W) : Prop :=
  ∃ (f : L o → L o → Prop),
    (∀ x, X x → ∃ y, stageLt o γ y ∧ f x y) ∧ (∀ y, stageLt o γ y → ∃ x, X x ∧ f x y) ∧
    (∀ x y y', f x y → f x y' → y = y') ∧ (∀ x x' y, f x y → f x' y → x = x') ∧
    (∀ x x' y y', X x → X x' → f x y → f x' y' → (mem o x x' ↔ mem o y y'))

/-- **The condensation lemma, structural form** (statement): every elementary substructure of a
limit stage `L_δ` is isomorphic to a stage `L_γ` with `γ ≤ δ`. -/
def CondensationIso : Prop :=
  ∀ (X : L o → Prop) (δ : W), o.IsLimit δ → Elem o X δ → ∃ γ, o.le γ δ ∧ IsoStage o X γ

/-- `α` is an infinite stage: some nonzero limit stage is at most `α`. -/
def InfStage (α : W) : Prop := ∃ u, o.le u α ∧ o.IsLimit u ∧ ∃ u₀, o.lt u₀ u

/-- **Condensation for subsets** (statement): when the limit stages are
unbounded, for `x ∈ L_α` with `α` infinite, every constructible subset `s` of `x` lies in `L_v` for
every `v > α` such that no surjection from the ordinal of `α` onto the ordinal of `v` lies in `L W`
(so in `L_{(|α|⁺)^L}`). Without `α < v` the statement is false (`v` the least stage, whose
ordinal is empty: `L.condensation_noBound_false`). -/
def Condensation : Prop :=
  (∀ d : W, ∃ e, o.lt d e ∧ o.IsLimit e) →
    ∀ (α v : W) (x s : L o), InfStage o α → o.lt α v → stageLt o α x → Subset o s x →
      (∀ f, ¬ Surj o f (ordL o α) (ordL o v)) → stageLt o v s

/-- The statement of `L.Condensation` without the hypothesis `α < v` (false:
`L.condensation_noBound_false`). -/
def CondensationNoBound : Prop :=
  (∀ d : W, ∃ e, o.lt d e ∧ o.IsLimit e) →
    ∀ (α v : W) (x s : L o), InfStage o α → stageLt o α x → Subset o s x →
      (∀ f, ¬ Surj o f (ordL o α) (ordL o v)) → stageLt o v s

end L

end Constructible.Hierarchy
