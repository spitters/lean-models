/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Function

/-!
# Relativization of formulas and the absoluteness of `Def_φ`

`Form.relativize k φ` bounds every quantifier of `φ` to the members of the variable `k` (shifted under
binders). It is a `Δ₀` formula (`Form.delta0_relativize`), and at a valuation holding `M` at `k`, it says
that `φ` holds in the `∈`-structure `(M, ∈)` (`SatR_relativize`). Hence, for every formula `φ`:

* `L.exists_defPhi`: the definable subset `Def_φ(M, a) = {x ∈ M | (M, ∈) ⊨ φ[x, a]}` of a set
  `M ∈ L W` is a set of `L W` (by `Δ₀` separation, when there is no last stage);
* `L.defPhi_absolute`: **the absoluteness of `Def_φ`**, for each formula `φ`. For a transitive set `N` of
  `L W` (or any transitive domain) containing `M` and the parameters, `Def_φ(M, a)` computed in `N`
  (the separation formula evaluated with quantifiers over `N`) agrees with `Def_φ(M, a)`. The
  members of the definable power set of `M` are these sets, for all `φ` and all lists `a` of members of `M`.

The uniform version (one formula over all codes of formulas, the internal satisfaction as a set)
is `Constructible.Coding.SatisfactionSet`.

Counterpart: Devlin, *Constructibility*, II.1 (`Def` is `Δ₁^{ZF⁻}` and absolute), Jech, *Set
Theory*, Lemma 13.14; Kunen, *Set Theory*, IV.3 (relativization); Paulson, Isabelle/ZF
`Relative.thy` and `DPow_absolute.thy` (the absoluteness of `DPow`).
-/

set_option linter.concreteInstances false

namespace Constructible.Hierarchy

universe u

/-- **Relativization**: bound every quantifier to the members of the variable `k`. -/
def Form.relativize : Nat → Form → Form
  | _, .mem i j => .mem i j
  | _, .eq i j => .eq i j
  | k, .neg φ => .neg (Form.relativize k φ)
  | k, .and φ ψ => .and (Form.relativize k φ) (Form.relativize k ψ)
  | k, .ex φ => .ex (.and (.mem 0 (k + 1)) (Form.relativize (k + 1) φ))

/-- A relativized formula is `Δ₀`. -/
theorem Form.delta0_relativize : ∀ (φ : Form) (k : Nat), Form.Delta0 (Form.relativize k φ) := by
  intro φ
  induction φ with
  | mem i j => intro k; exact .mem i j
  | eq i j => intro k; exact .eq i j
  | neg φ ih => intro k; exact .neg (ih k)
  | and φ ψ ih₁ ih₂ => intro k; exact .and (ih₁ k) (ih₂ k)
  | ex φ ih => intro k; exact .bex k (ih (k + 1))

/-- **Satisfaction of the relativization** over `D` is satisfaction with the quantifiers over the
elements of `D` that are members of `M`, where `M` is the value of the variable `k`. -/
theorem SatR_relativize {α : Type u} (D : α → Prop) (m : α → α → Prop) (M : α) :
    ∀ (φ : Form) (k : Nat) (v : List α), v[k]? = some M →
      (SatR D m Eq (Form.relativize k φ) v ↔ SatR (fun x => D x ∧ m x M) m Eq φ v) := by
  intro φ
  induction φ with
  | mem i j => intro k v _; exact Iff.rfl
  | eq i j => intro k v _; exact Iff.rfl
  | neg φ ih =>
    intro k v hv
    exact not_congr (ih k v hv)
  | and φ ψ ih₁ ih₂ =>
    intro k v hv
    exact and_congr (ih₁ k v hv) (ih₂ k v hv)
  | ex φ ih =>
    intro k v hv
    simp only [Form.relativize, SatR]
    constructor
    · rintro ⟨x, hx, ⟨a, b, ha, hb, hab⟩, h⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      simp only [List.getElem?_cons_succ, hv, Option.some.injEq] at hb
      subst ha hb
      exact ⟨x, ⟨hx, hab⟩, (ih (k + 1) (x :: v) (by simp [hv])).1 h⟩
    · rintro ⟨x, ⟨hx, hxM⟩, h⟩
      exact ⟨x, hx, ⟨x, M, rfl, by simp [hv], hxM⟩, (ih (k + 1) (x :: v) (by simp [hv])).2 h⟩

/-- The formula of `Def_φ(M, a)`: `v₀ ∈ v₁ ∧ (v₁, ∈) ⊨ φ[v₀, v₂, …]`, where `φ` sees the valuation
`v₀ :: a` (the variable `v₁` holds `M`, and is skipped by the renaming). -/
def Form.defPhi (φ : Form) : Form :=
  .and (.mem 0 1) (Form.relativize 1 (Form.rename Form.skip1 φ))

end Constructible.Hierarchy

/-! ## The statements relative to `[Truth]` -/

namespace Constructible.Rel

open Hierarchy (Form)
open Truth

/-- **Satisfaction of the relativization** over `D` is satisfaction with the quantifiers over the
elements of `D` that are members of `A`, where `A` is the value of the variable `k`. -/
theorem SatR_relativize [Truth] {α : Type u} (D : α → Prop) (m : α → α → Prop) (A : α) :
    ∀ (φ : Form) (k : Nat) (v : List α), v[k]? = some A →
      (SatR D m Eq (Form.relativize k φ) v ↔ SatR (fun x => D x ∧ m x A) m Eq φ v) := by
  intro φ
  induction φ with
  | mem i j => exact fun k v _ => Iff.rfl
  | eq i j => exact fun k v _ => Iff.rfl
  | neg φ ih => exact fun k v hv => imp_congr (ih k v hv) Iff.rfl
  | and φ ψ ih₁ ih₂ => exact fun k v hv => and_congr (ih₁ k v hv) (ih₂ k v hv)
  | ex φ ih =>
    intro k v hv
    simp only [Form.relativize, SatR]
    constructor
    · intro h
      jobtain ⟨x, hx, hab, h⟩ := h
      jobtain ⟨a, b, ha, hb, hab⟩ := hab
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      simp only [List.getElem?_cons_succ, hv, Option.some.injEq] at hb
      subst ha hb
      exact ret ⟨x, ⟨hx, hab⟩, (ih (k + 1) (x :: v) (by simp [hv])).1 h⟩
    · exact map fun ⟨x, ⟨hx, hxA⟩, h⟩ =>
        ⟨x, hx, ret ⟨x, A, rfl, by simp [hv], hxA⟩, (ih (k + 1) (x :: v) (by simp [hv])).2 h⟩

end Constructible.Rel

namespace Constructible.Univ

open Hierarchy (Form getElem?_skip1)
open Truth Rel

variable [Truth] {V S : Type u} (M : Univ V S)

/-- Satisfaction in `(A, ∈)`: quantifiers over the members of `A`. -/
abbrev SatIn (A : S) (φ : Form) (v : List S) : Prop := SatR (fun x => M.mem x A) M.mem Eq φ v

/-- The formula `defPhi φ` at `(x, A, a)` says `x ∈ A ∧ (A, ∈) ⊨ φ[x, a]`, with quantifiers over any
domain `D` containing the members of `A`. -/
theorem sat_defPhi (D : S → Prop) (φ : Form) (A x : S) (a : List S) (hsub : ∀ y, M.mem y A → D y) :
    SatR D M.mem Eq (Form.defPhi φ) (x :: A :: a) ↔ M.mem x A ∧ M.SatIn A φ (x :: a) := by
  refine and_congr (SatR_mem01 _ _ _) ?_
  refine (SatR_relativize D M.mem A _ 1 (x :: A :: a) rfl).trans ?_
  refine (SatR_rename φ Form.skip1 (x :: a) (x :: A :: a) (getElem?_skip1 x A a)).trans ?_
  -- the domains `D ∩ A` and `A` agree
  rw [show (fun y => D y ∧ M.mem y A) = (fun y => M.mem y A) from
    funext fun y => propext ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩]

/-- **`Def_φ(A, a)` is a set.** -/
theorem exists_defPhi (noLast : ∀ v, J (∃ w, M.o.lt v w)) (φ : Form) (A : S) (a : List S) :
    J (∃ d, ∀ x, M.mem x d ↔ M.mem x A ∧ M.SatIn A φ (x :: a)) :=
  map (fun ⟨d, hd⟩ => ⟨d, fun x => (hd x).trans
      ((and_congr Iff.rfl (M.sat_defPhi (fun _ => True) φ A x a fun _ _ => trivial)).trans
        ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩)⟩)
    (M.zf_sep_delta0 noLast (Form.defPhi φ) (.and (.mem 0 1) (Form.delta0_relativize _ 1)) (A :: a) A)

/-- **The absoluteness of `Def_φ`**: for a transitive domain `D` containing `A`, the formula of
`Def_φ(A, a)` evaluated with quantifiers over `D` defines the true `Def_φ(A, a)`. -/
theorem defPhi_absolute (D : S → Prop) (htr : ∀ y z, D y → M.mem z y → D z) (φ : Form)
    (A : S) (hA : D A) (a : List S) (x : S) :
    SatR D M.mem Eq (Form.defPhi φ) (x :: A :: a) ↔ M.mem x A ∧ M.SatIn A φ (x :: a) :=
  M.sat_defPhi D φ A x a fun y hy => htr A y hA hy

/-- The same, for a transitive set `N`. -/
theorem defPhi_absolute_set (N : S) (hN : M.IsTrans N) (φ : Form) (A : S) (hA : M.mem A N)
    (a : List S) (x : S) :
    SatR (fun y => M.mem y N) M.mem Eq (Form.defPhi φ) (x :: A :: a) ↔ M.mem x A ∧ M.SatIn A φ (x :: a) :=
  M.defPhi_absolute (fun y => M.mem y N) (fun y z hy hz => hN y z hz hy) φ A hA a x

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- Satisfaction in `(M, ∈)`: quantifiers over the members of `M`. -/
abbrev SatIn (M : L o) (φ : Form) (v : List (L o)) : Prop :=
  SatR (fun x => mem o x M) (mem o) Eq φ v

/-- The formula `defPhi φ` at `(x, M, a)` says `x ∈ M ∧ (M, ∈) ⊨ φ[x, a]`, with quantifiers over any
domain `D` containing the members of `M`. -/
theorem sat_defPhi (D : L o → Prop) (φ : Form) (M x : L o) (a : List (L o))
    (hsub : ∀ y, mem o y M → D y) :
    SatR D (mem o) Eq (Form.defPhi φ) (x :: M :: a) ↔ mem o x M ∧ SatIn o M φ (x :: a) := by
  simp only [Form.defPhi, SatR_and, SatR_mem01]
  rw [SatR_relativize D (mem o) M _ 1 (x :: M :: a) rfl]
  rw [SatR_rename φ Form.skip1 (x :: a) (x :: M :: a) (getElem?_skip1 x M a)]
  apply and_congr Iff.rfl
  apply SatR_congr (Q := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) φ (x :: a) (fun _ _ => trivial) |>.trans
  -- the domains `D ∩ M` and `M` agree
  have hdom : ∀ y, (D y ∧ mem o y M) ↔ mem o y M := fun y => ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩
  have : (fun y => D y ∧ mem o y M) = (fun y => mem o y M) := funext fun y => propext (hdom y)
  rw [this]

/-- **`Def_φ(M, a)` is a set of `L W`.** -/
theorem exists_defPhi (noLast : ∀ v : W, ∃ w, o.lt v w) (φ : Form) (M : L o) (a : List (L o)) :
    ∃ d, ∀ x, mem o x d ↔ mem o x M ∧ SatIn o M φ (x :: a) := by
  obtain ⟨d, hd⟩ := zf_sep_delta0 o noLast (Form.defPhi φ)
    (.and (.mem 0 1) (Form.delta0_relativize _ 1)) (M :: a) M
  refine ⟨d, fun x => (hd x).trans ?_⟩
  rw [sat_defPhi o (fun _ => True) φ M x a
    (fun _ _ => trivial)]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- **The absoluteness of `Def_φ`**: for a transitive domain `D` of `L W` containing `M` and the
parameters, and for `x` in `D`, the formula of `Def_φ(M, a)` evaluated at `x` with quantifiers over `D`
says that `x` is in the true `Def_φ(M, a)`. -/
theorem defPhi_absolute (D : L o → Prop) (htr : ∀ y z, D y → mem o z y → D z) (φ : Form)
    (M : L o) (hM : D M) (a : List (L o)) (ha : ∀ p ∈ a, D p) (x : L o) (hx : D x) :
    SatR D (mem o) Eq (Form.defPhi φ) (x :: M :: a) ↔ mem o x M ∧ SatIn o M φ (x :: a) := by
  have hv : ∀ y ∈ x :: M :: a, D y := by
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact hx
    · exact hM
    · exact ha y hy
  rw [SatR_delta0_absolute D (mem o) htr
    (show Form.Delta0 (Form.defPhi φ) from .and (.mem 0 1) (Form.delta0_relativize _ 1)) _ hv]
  exact sat_defPhi o (fun _ => True) φ M x a
    (fun _ _ => trivial)

/-- The same, for a transitive set `N` of `L W`. -/
theorem defPhi_absolute_set (N : L o) (hN : IsTrans o N) (φ : Form) (M : L o) (hM : mem o M N)
    (a : List (L o)) (ha : ∀ p ∈ a, mem o p N) (x : L o) (hx : mem o x N) :
    SatR (fun y => mem o y N) (mem o) Eq (Form.defPhi φ) (x :: M :: a) ↔
      mem o x M ∧ SatIn o M φ (x :: a) :=
  defPhi_absolute o (fun y => mem o y N) (fun y z hy hz => hN y z hz hy) φ M hM a ha x hx

end L

end Constructible.Hierarchy
