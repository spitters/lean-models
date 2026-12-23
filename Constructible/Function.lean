/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Delta0

/-!
# Pairs, functions, regular ordinals and cardinals

The statements are relative to `[Truth]` and over a universe `M : Univ V S`; the classical ones are
recovered at `Univ.classic em o`.

The notions are relativized to the universe (quantifiers over its sets, functions as sets given by
their graphs of Kuratowski pairs):

* `IsPair p x y` (`p = {{x}, {x, y}}`), `exists_pair` and `pair_inj` (when there is no last stage: the
  hypothesis `noLast`);
* `Rel f a b` (`(a, b) ∈ f`), `IsFun f x y`, `Surj f x y`, `Cofinal f κ ρ`;
* `IsRegular ρ` (no cofinal map from a smaller ordinal), `IsCard ρ` (no surjection from a
  smaller ordinal).

Facts:

1. `isCard_of_isRegular`: a regular ordinal is a cardinal (a surjection is cofinal);
2. `cofinal_of_surj`: a surjection onto an ordinal is cofinal.

Counterpart: Kunen, *Set Theory*, I.7 and I.10 (cofinality, regular cardinals); Devlin,
*Constructibility*, I.6; Paulson, Isabelle/ZF `Cardinal.thy`, `Cardinal_AC.thy` (relativized in
`Relative.thy`).
-/

set_option linter.concreteInstances false

universe u

namespace Constructible.Univ

open Truth

variable [Truth] {V S : Type u} (M : Univ V S)

/-! ## Kuratowski pairs -/

/-- `z = {x}`. -/
def IsSingle (z x : S) : Prop := ∀ t, M.mem t z ↔ t = x

/-- `z = {x, y}`. -/
def IsDouble (z x y : S) : Prop := ∀ t, M.mem t z ↔ J (t = x ∨ t = y)

/-- `p = (x, y) = {{x}, {x, y}}`. -/
def IsPair (p x y : S) : Prop := ∀ z, M.mem z p ↔ J (M.IsSingle z x ∨ M.IsDouble z x y)

instance (z x : S) : Closed (M.IsSingle z x) :=
  have := M.eqS_closed
  inferInstanceAs (Closed (∀ t, M.mem t z ↔ t = x))
instance (z x y : S) : Closed (M.IsDouble z x y) := inferInstanceAs (Closed (∀ t, M.mem t z ↔ J _))
instance (p x y : S) : Closed (M.IsPair p x y) := inferInstanceAs (Closed (∀ t, M.mem t p ↔ J _))

theorem single_unique {z z' x : S} (h : M.IsSingle z x) (h' : M.IsSingle z' x) : z = z' :=
  M.ext _ _ fun t => (h t).trans (h' t).symm

theorem double_unique {z z' x y : S} (h : M.IsDouble z x y) (h' : M.IsDouble z' x y) : z = z' :=
  M.ext _ _ fun t => (h t).trans (h' t).symm

theorem pair_unique {p p' x y : S} (h : M.IsPair p x y) (h' : M.IsPair p' x y) : p = p' :=
  M.ext _ _ fun z => (h z).trans (h' z).symm

section

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

theorem exists_single (x : S) : J (∃ z, M.IsSingle z x) := by
  have := M.eqS_closed
  jobtain ⟨z, hz⟩ := M.zf_pair noLast x x
  refine ret ⟨z, fun t => (hz t).trans ⟨fun h => ?_, fun h => ret (Or.inl h)⟩⟩
  exact elim h (or_self_iff.1)

/-- **Pairs exist.** -/
theorem exists_pair (x y : S) : J (∃ p, M.IsPair p x y) := by
  jobtain ⟨s, hs⟩ := M.exists_single noLast x
  jobtain ⟨d, hd⟩ := M.zf_pair noLast x y
  jobtain ⟨p, hp⟩ := M.zf_pair noLast s d
  refine ret ⟨p, fun z => (hp z).trans (J_congr ⟨?_, ?_⟩)⟩
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr hd
  · rintro (h | h)
    · exact Or.inl (M.single_unique h hs)
    · exact Or.inr (M.double_unique h hd)

/-- **Kuratowski pairs are injective.** -/
theorem pair_inj {p x y x' y' : S} (h : M.IsPair p x y) (h' : M.IsPair p x' y') : x = x' ∧ y = y' := by
  have := M.eqS_closed
  jobtain ⟨s, hs⟩ := M.exists_single noLast x
  jobtain ⟨d, hd⟩ := M.zf_pair noLast x y
  have hsp : M.mem s p := (h s).2 (ret (Or.inl hs))
  have hdp : M.mem d p := (h d).2 (ret (Or.inr hd))
  -- `x = x'`
  have hxx : x = x' := by
    jcases (h' s).1 hsp with h1 | h1
    · exact ((hs x').1 ((h1 x').2 rfl)).symm
    · exact ((hs x').1 ((h1 x').2 (ret (Or.inl rfl)))).symm
  subst hxx
  refine ⟨rfl, ?_⟩
  jobtain ⟨d', hd'⟩ := M.zf_pair noLast x y'
  have hd'p : M.mem d' p := (h' d').2 (ret (Or.inr hd'))
  jcases (h' d).1 hdp with h1 | h1
  · -- `{x, y} = {x}`: `y = x`, and `{x, y'} ∈ p` is `{x}` or `{x, y}`
    have hyx : y = x := (h1 y).1 ((hd y).2 (ret (Or.inr rfl)))
    subst hyx
    jcases (h d').1 hd'p with h2 | h2
    · exact ((h2 y').1 ((hd' y').2 (ret (Or.inr rfl)))).symm
    · exact (elim ((h2 y').1 ((hd' y').2 (ret (Or.inr rfl)))) or_self_iff.1).symm
  · jcases (h1 y).1 ((hd y).2 (ret (Or.inr rfl))) with h2 | h2
    · -- `y = x`: then `{x, y'} ∈ p` is `{x}` or `{x, x}`
      subst h2
      jcases (h d').1 hd'p with h3 | h3
      · exact ((h3 y').1 ((hd' y').2 (ret (Or.inr rfl)))).symm
      · exact (elim ((h3 y').1 ((hd' y').2 (ret (Or.inr rfl)))) or_self_iff.1).symm
    · exact h2

end

/-! ## Functions and the cardinal notions -/

/-- `(a, b) ∈ f`. -/
def Rel (f a b : S) : Prop := J (∃ p, M.mem p f ∧ M.IsPair p a b)

instance (f a b : S) : Closed (M.Rel f a b) := inferInstanceAs (Closed (J _))

/-- `f` is a function from `x` to `y`. -/
def IsFun (f x y : S) : Prop :=
  (∀ p, M.mem p f → J (∃ a b, M.IsPair p a b ∧ M.mem a x ∧ M.mem b y)) ∧
    (∀ a, M.mem a x → J (∃ b, M.Rel f a b)) ∧ (∀ a b b', M.Rel f a b → M.Rel f a b' → b = b')

instance (f x y : S) : Closed (M.IsFun f x y) :=
  have := M.eqS_closed
  inferInstanceAs (Closed (_ ∧ _ ∧ ∀ a b b', M.Rel f a b → M.Rel f a b' → b = b'))

/-- `f` is a surjection from `x` onto `y`. -/
def Surj (f x y : S) : Prop := M.IsFun f x y ∧ ∀ b, M.mem b y → J (∃ a, M.mem a x ∧ M.Rel f a b)

instance (f x y : S) : Closed (M.Surj f x y) := inferInstanceAs (Closed (_ ∧ _))

/-- `f : κ → ρ` is cofinal: every `α ∈ ρ` is at most some value. -/
def Cofinal (f κ ρ : S) : Prop :=
  M.IsFun f κ ρ ∧ ∀ α, M.mem α ρ → J (∃ β γ, M.mem β κ ∧ M.Rel f β γ ∧ J (M.mem α γ ∨ α = γ))

instance (f x y : S) : Closed (M.Cofinal f x y) := inferInstanceAs (Closed (_ ∧ _))

/-- `ρ` is regular: no `κ ∈ ρ` has a cofinal map to `ρ`. The ordinals `0` and `1` satisfy this. -/
def IsRegular (ρ : S) : Prop := ∀ κ, M.mem κ ρ → ∀ f, M.Cofinal f κ ρ → J False

instance (ρ : S) : Closed (M.IsRegular ρ) := inferInstanceAs (Closed (∀ κ, M.mem κ ρ → ∀ f, M.Cofinal f κ ρ → J False))

/-- `ρ` is a cardinal: no `κ ∈ ρ` has a surjection onto `ρ`. -/
def IsCard (ρ : S) : Prop := ∀ κ, M.mem κ ρ → ∀ f, M.Surj f κ ρ → J False

instance (ρ : S) : Closed (M.IsCard ρ) := inferInstanceAs (Closed (∀ κ, M.mem κ ρ → ∀ f, M.Surj f κ ρ → J False))

variable {M}

/-- **A surjection onto `ρ` is cofinal.** -/
theorem cofinal_of_surj {f κ ρ : S} (h : M.Surj f κ ρ) : M.Cofinal f κ ρ :=
  ⟨h.1, fun α hα => map (fun ⟨β, hβ, hr⟩ => ⟨β, α, hβ, hr, ret (Or.inr rfl)⟩) (h.2 α hα)⟩

/-- **A regular ordinal is a cardinal.** -/
theorem isCard_of_isRegular {ρ : S} (h : M.IsRegular ρ) : M.IsCard ρ :=
  fun κ hκ f hf => h κ hκ f (cofinal_of_surj hf)

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} (o : WO W)

namespace L

/-- `z = {x}`. -/
def IsSingle (z x : L o) : Prop := ∀ t, mem o t z ↔ t = x

/-- `z = {x, y}`. -/
def IsDouble (z x y : L o) : Prop := ∀ t, mem o t z ↔ t = x ∨ t = y

/-- `p = (x, y) = {{x}, {x, y}}`. -/
def IsPair (p x y : L o) : Prop := ∀ z, mem o z p ↔ IsSingle o z x ∨ IsDouble o z x y

theorem exists_single (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (x : L o) :
    ∃ z, IsSingle o z x := by
  recover em => (Univ.classic em o).exists_single noLast x

/-- **Pairs exist.** -/
theorem exists_pair (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (x y : L o) :
    ∃ p, IsPair o p x y := by
  recover em => (Univ.classic em o).exists_pair noLast x y

theorem single_unique {z z' x : L o} (h : IsSingle o z x) (h' : IsSingle o z' x) : z = z' :=
  ext o _ _ fun t => (h t).trans (h' t).symm

theorem double_unique {z z' x y : L o} (h : IsDouble o z x y) (h' : IsDouble o z' x y) : z = z' :=
  ext o _ _ fun t => (h t).trans (h' t).symm

/-- **Kuratowski pairs are injective.** -/
theorem pair_inj (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) {p x y x' y' : L o}
    (h : IsPair o p x y) (h' : IsPair o p x' y') : x = x' ∧ y = y' := by
  recover em => (Univ.classic em o).pair_inj noLast (p := p) (x := x) (y := y) (x' := x') (y' := y')
    (by recover h) (by recover h')

/-- `(a, b) ∈ f`. -/
def Rel (f a b : L o) : Prop := ∃ p, mem o p f ∧ IsPair o p a b

/-- `f` is a function from `x` to `y`. -/
def IsFun (f x y : L o) : Prop :=
  (∀ p, mem o p f → ∃ a b, IsPair o p a b ∧ mem o a x ∧ mem o b y) ∧
    (∀ a, mem o a x → ∃ b, Rel o f a b) ∧ (∀ a b b', Rel o f a b → Rel o f a b' → b = b')

/-- `f` is a surjection from `x` onto `y`. -/
def Surj (f x y : L o) : Prop := IsFun o f x y ∧ ∀ b, mem o b y → ∃ a, mem o a x ∧ Rel o f a b

/-- `f : κ → ρ` is cofinal: every `α ∈ ρ` is at most some value. -/
def Cofinal (f κ ρ : L o) : Prop :=
  IsFun o f κ ρ ∧ ∀ α, mem o α ρ → ∃ β γ, mem o β κ ∧ Rel o f β γ ∧ (mem o α γ ∨ α = γ)

/-- `ρ` is regular: no `κ ∈ ρ` has a cofinal map to `ρ`. The ordinals `0` and `1` satisfy this. -/
def IsRegular (ρ : L o) : Prop := ∀ κ, mem o κ ρ → ∀ f, ¬ Cofinal o f κ ρ

/-- `ρ` is a cardinal: no `κ ∈ ρ` has a surjection onto `ρ`. -/
def IsCard (ρ : L o) : Prop := ∀ κ, mem o κ ρ → ∀ f, ¬ Surj o f κ ρ

/-- **A surjection onto `ρ` is cofinal.** -/
theorem cofinal_of_surj {f κ ρ : L o} (h : Surj o f κ ρ) : Cofinal o f κ ρ := by
  refine ⟨h.1, fun α hα => ?_⟩
  obtain ⟨β, hβ, hr⟩ := h.2 α hα
  exact ⟨β, α, hβ, hr, Or.inr rfl⟩

/-- **A regular ordinal is a cardinal.** -/
theorem isCard_of_isRegular {ρ : L o} (h : IsRegular o ρ) : IsCard o ρ :=
  fun κ hκ f hf => h κ hκ f (cofinal_of_surj o hf)

end L

end Constructible.Hierarchy
