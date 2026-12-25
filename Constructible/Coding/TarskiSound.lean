/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Coding.TarskiClauses

/-!
# Correct satisfaction relations are sound

The statements are relative to `[Truth]` and over a universe `M : Univ V S` with numerals
`N : M.NatStages`; the classical ones are recovered at `Univ.classic em o`.

With `ω`, the numerals `0 … 4`, a set `A`, and the set `X` of the codes of the lists over `A`
(`exists_valSet`), Tarski's clauses at a code `d` of `ψ` and a code `s` of `v` mean
`(A, ∈) ⊨ ψ[v]`, provided the relation `t` is already right at the immediate subformulas
(`clause_iff`). Hence (`correct_sound`): **a relation `t` correct on a code-closed set `C`
(`CorrectSem`) is the satisfaction relation of `(A, ∈)` at every code in `C`.**

Counterpart: Paulson, Isabelle/ZF `Satisfies_absolute.thy` (`sats_iff`); Devlin,
*Constructibility*, I.9.
-/

set_option linter.concreteInstances false

universe u

/-- `χ` is an immediate subformula of `ψ`. -/
def Constructible.Hierarchy.L.IsImmSub (χ : Constructible.Hierarchy.Form) : Constructible.Hierarchy.Form → Prop
  | .neg φ => χ = φ
  | .and φ₁ φ₂ => χ = φ₁ ∨ χ = φ₂
  | .ex φ => χ = φ
  | .mem _ _ => False
  | .eq _ _ => False

namespace Constructible.Univ

open Hierarchy (Form)
open Hierarchy.L (IsImmSub)
open Truth Constructible.Rel

variable [Truth] {V S : Type u} {M : Univ V S}

theorem double_mem_pair (noLast : ∀ v, J (∃ w, M.o.lt v w)) {c a q : S} (h : M.IsPair c a q) :
    J (∃ u, M.mem u c ∧ M.mem q u) :=
  map (fun ⟨u, hu⟩ => ⟨u, (h u).2 (ret (Or.inr hu)), (hu q).2 (ret (Or.inr rfl))⟩) (M.zf_pair noLast a q)

/-- A list over `A` with one more element of `A`. -/
theorem cons_mem {A x : S} {v : List S} (hx : M.mem x A) (hv : ∀ y ∈ v, M.mem y A) :
    ∀ y ∈ x :: v, M.mem y A := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ hy => exact hv y hy

namespace NatStages

variable (N : M.NatStages)

theorem numeral_omega (k : Nat) : M.mem (N.numeral k) N.omega := (N.mem_omega _).2 (ret ⟨k, rfl⟩)

/-- The clauses with the fixed parameters. -/
abbrev ClauseS (A X d s t C : S) : Prop :=
  M.ClauseSem d s t C X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4)

/-- The closedness with the fixed parameters. -/
abbrev ClosedS (C : S) : Prop :=
  M.ClosedSem C N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4)

variable (noLast : ∀ v, J (∃ w, M.o.lt v w))

include noLast

theorem tag_eq {c q q' : S} {k k' : Nat} (h : M.IsPair c (N.numeral k) q) (h' : M.IsPair c (N.numeral k') q') :
    J (k = k') := N.numeral_injective (M.pair_inj noLast h h').1

/-- Pairs with different tags are different. -/
theorem tag_ne {c q q' : S} {k k' : Nat} (h : M.IsPair c (N.numeral k) q) (h' : M.IsPair c (N.numeral k') q')
    (hk : k ≠ k') : J False := map hk (N.tag_eq noLast h h')

section Sound

variable {A X : S} (hX : ∀ s, M.mem s X ↔ J (∃ v : List S, (∀ x ∈ v, M.mem x A) ∧ N.IsValCode s v))
  (hcode : ∀ v : List S, (∀ x ∈ v, M.mem x A) → J (∃ s, N.IsValCode s v))

include hX hcode

/-- **Tarski's clauses mean satisfaction**, when `t` is right at the immediate subformulas. -/
theorem clause_iff {t C : S} (ψ : Form) (d : S) (hd : N.IsCode d ψ)
    (hsub : ∀ χ d', N.IsCode d' χ → IsImmSub χ ψ → M.mem d' C ∧
      ∀ s' v', N.IsValCode s' v' → (∀ x ∈ v', M.mem x A) → (M.Rel t d' s' ↔ M.SatIn A χ v'))
    (s : S) (v : List S) (hs : N.IsValCode s v) (hv : ∀ x ∈ v, M.mem x A) :
    N.ClauseS A X d s t C ↔ M.SatIn A ψ v := by
  have hω := N.numeral_omega
  cases ψ with
  | mem i j =>
    jobtain ⟨q, hdq, hq⟩ := hd
    constructor
    · intro h
      jcases h with ⟨_, _, q', _, i', _, j', _, hdq', hq', x, _, y, _, hsx, hsy, hxy⟩ |
        ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨_, _, hdq', _⟩ | ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨_, _, hdq', _⟩
      · obtain ⟨_, rfl⟩ := M.pair_inj noLast hdq hdq'
        obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hq'
        jobtain h₁ := (N.rel_valCode noLast hs i x).1 hsx
        jobtain h₂ := (N.rel_valCode noLast hs j y).1 hsy
        exact ret ⟨x, y, h₁, h₂, hxy⟩
      all_goals exact absurd' (N.tag_ne noLast hdq hdq' (by decide))
    · intro h
      jobtain ⟨x, y, hx, hy, hxy⟩ := h
      jobtain ⟨u, hu, hqu⟩ := double_mem_pair noLast hdq
      exact ret (Or.inl ⟨u, hu, q, hqu, N.numeral i, hω i, N.numeral j, hω j, hdq, hq, x,
        hv x (List.mem_of_getElem? hx), y, hv y (List.mem_of_getElem? hy),
        (N.rel_valCode noLast hs i x).2 (ret hx), (N.rel_valCode noLast hs j y).2 (ret hy), hxy⟩)
  | eq i j =>
    jobtain ⟨q, hdq, hq⟩ := hd
    constructor
    · intro h
      jcases h with ⟨_, _, q', _, _, _, _, _, hdq', _⟩ |
        ⟨_, _, q', _, i', _, j', _, hdq', hq', x, _, y, _, hsx, hsy, hxy⟩ |
        ⟨_, _, hdq', _⟩ | ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨_, _, hdq', _⟩
      · exact absurd' (N.tag_ne noLast hdq hdq' (by decide))
      · obtain ⟨_, rfl⟩ := M.pair_inj noLast hdq hdq'
        obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hq'
        jobtain h₁ := (N.rel_valCode noLast hs i x).1 hsx
        jobtain h₂ := (N.rel_valCode noLast hs j y).1 hsy
        exact ret ⟨x, y, h₁, h₂, hxy⟩
      all_goals exact absurd' (N.tag_ne noLast hdq hdq' (by decide))
    · intro h
      jobtain ⟨x, y, hx, hy, hxy⟩ := h
      jobtain ⟨u, hu, hqu⟩ := double_mem_pair noLast hdq
      exact ret (Or.inr (Or.inl ⟨u, hu, q, hqu, N.numeral i, hω i, N.numeral j, hω j, hdq, hq, x,
        hv x (List.mem_of_getElem? hx), y, hv y (List.mem_of_getElem? hy),
        (N.rel_valCode noLast hs i x).2 (ret hx), (N.rel_valCode noLast hs j y).2 (ret hy), hxy⟩))
  | neg φ =>
    jobtain ⟨d', hdd', hd'⟩ := hd
    obtain ⟨hd'C, ih⟩ := hsub φ d' hd' rfl
    constructor
    · intro h
      jcases h with ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨_, _, q', _, _, _, _, _, hdq', _⟩ |
        ⟨d'', _, hdd'', hn⟩ | ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨_, _, hdq', _⟩
      · exact absurd' (N.tag_ne noLast hdd' hdq' (by decide))
      · exact absurd' (N.tag_ne noLast hdd' hdq' (by decide))
      · obtain ⟨_, rfl⟩ := M.pair_inj noLast hdd' hdd''
        exact fun h => hn ((ih s v hs hv).2 h)
      all_goals exact absurd' (N.tag_ne noLast hdd' hdq' (by decide))
    · intro h
      exact ret (Or.inr (Or.inr (Or.inl ⟨d', hd'C, hdd', fun h' => h ((ih s v hs hv).1 h')⟩)))
  | and φ₁ φ₂ =>
    jobtain ⟨q, d₁, d₂, hdq, hq, hd₁, hd₂⟩ := hd
    obtain ⟨hd₁C, ih₁⟩ := hsub φ₁ d₁ hd₁ (Or.inl rfl)
    obtain ⟨hd₂C, ih₂⟩ := hsub φ₂ d₂ hd₂ (Or.inr rfl)
    constructor
    · intro h
      jcases h with ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨_, _, q', _, _, _, _, _, hdq', _⟩ |
        ⟨_, _, hdq', _⟩ | ⟨_, _, q', _, e₁, _, e₂, _, hdq', hq', h₁, h₂⟩ | ⟨_, _, hdq', _⟩
      · exact absurd' (N.tag_ne noLast hdq hdq' (by decide))
      · exact absurd' (N.tag_ne noLast hdq hdq' (by decide))
      · exact absurd' (N.tag_ne noLast hdq hdq' (by decide))
      · obtain ⟨_, rfl⟩ := M.pair_inj noLast hdq hdq'
        obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hq'
        exact ⟨(ih₁ s v hs hv).1 h₁, (ih₂ s v hs hv).1 h₂⟩
      · exact absurd' (N.tag_ne noLast hdq hdq' (by decide))
    · rintro ⟨h₁, h₂⟩
      jobtain ⟨u, hu, hqu⟩ := double_mem_pair noLast hdq
      exact ret (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, q, hqu, d₁, hd₁C, d₂, hd₂C, hdq, hq,
        (ih₁ s v hs hv).2 h₁, (ih₂ s v hs hv).2 h₂⟩))))
  | ex φ =>
    jobtain ⟨d', hdd', hd'⟩ := hd
    obtain ⟨hd'C, ih⟩ := hsub φ d' hd' rfl
    constructor
    · intro h
      jcases h with ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨_, _, q', _, _, _, _, _, hdq', _⟩ |
        ⟨_, _, hdq', _⟩ | ⟨_, _, q', _, _, _, _, _, hdq', _⟩ | ⟨d'', _, hdd'', x, hx, s', _, hcons, hrel⟩
      · exact absurd' (N.tag_ne noLast hdd' hdq' (by decide))
      · exact absurd' (N.tag_ne noLast hdd' hdq' (by decide))
      · exact absurd' (N.tag_ne noLast hdd' hdq' (by decide))
      · exact absurd' (N.tag_ne noLast hdd' hdq' (by decide))
      · obtain ⟨_, rfl⟩ := M.pair_inj noLast hdd' hdd''
        exact ret ⟨x, hx, (ih s' (x :: v) ((N.consF_iff noLast hs hv).1 hcons) (cons_mem hx hv)).1 hrel⟩
    · intro h
      jobtain ⟨x, hx, h⟩ := h
      have hv' := cons_mem hx hv
      jobtain ⟨s', hs'⟩ := hcode (x :: v) hv'
      exact ret (Or.inr (Or.inr (Or.inr (Or.inr ⟨d', hd'C, hdd', x, hx, s', (hX s').2 (ret ⟨_, hv', hs'⟩),
        (N.consF_iff noLast hs hv).2 hs', (ih s' (x :: v) hs' hv').2 h⟩))))

omit hX hcode in
/-- In a code-closed set, the immediate subcodes of a code are in the set. -/
theorem closed_sub {C : S} (hC : N.ClosedS C) {d : S} (hdC : M.mem d C) (ψ : Form) (hd : N.IsCode d ψ) :
    ∀ χ d', N.IsCode d' χ → IsImmSub χ ψ → M.mem d' C := by
  intro χ d' hd' hχ
  cases ψ with
  | mem i j => exact absurd hχ id
  | eq i j => exact absurd hχ id
  | neg φ =>
    subst hχ
    jobtain ⟨e, hde, he⟩ := hd
    jcases hC d hdC with ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
      ⟨e', he'C, hde'⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, h⟩
    · exact absurd' (N.tag_ne noLast hde h (by decide))
    · exact absurd' (N.tag_ne noLast hde h (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hde hde'
      rw [N.code_unique χ d' e hd' he]
      exact he'C
    · exact absurd' (N.tag_ne noLast hde h (by decide))
    · exact absurd' (N.tag_ne noLast hde h (by decide))
  | and φ₁ φ₂ =>
    jobtain ⟨q, e₁, e₂, hdq, hq, he₁, he₂⟩ := hd
    jcases hC d hdC with ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, h⟩ | ⟨_, _, q', _, f₁, hf₁, f₂, hf₂, hdq', hq'⟩ | ⟨_, _, h⟩
    · exact absurd' (N.tag_ne noLast hdq h (by decide))
    · exact absurd' (N.tag_ne noLast hdq h (by decide))
    · exact absurd' (N.tag_ne noLast hdq h (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hdq hdq'
      obtain ⟨rfl, rfl⟩ := M.pair_inj noLast hq hq'
      rcases hχ with rfl | rfl
      · rw [N.code_unique χ d' e₁ hd' he₁]
        exact hf₁
      · rw [N.code_unique χ d' e₂ hd' he₂]
        exact hf₂
    · exact absurd' (N.tag_ne noLast hdq h (by decide))
  | ex φ =>
    subst hχ
    jobtain ⟨e, hde, he⟩ := hd
    jcases hC d hdC with ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨e', he'C, hde'⟩
    · exact absurd' (N.tag_ne noLast hde h (by decide))
    · exact absurd' (N.tag_ne noLast hde h (by decide))
    · exact absurd' (N.tag_ne noLast hde h (by decide))
    · exact absurd' (N.tag_ne noLast hde h (by decide))
    · obtain ⟨_, rfl⟩ := M.pair_inj noLast hde hde'
      rw [N.code_unique χ d' e hd' he]
      exact he'C

/-- **A correct relation is the satisfaction relation** at every code of its code-closed set. -/
theorem correct_sound {t C : S}
    (hc : M.CorrectSem t C X A N.omega (N.numeral 0) (N.numeral 1) (N.numeral 2) (N.numeral 3) (N.numeral 4)) :
    ∀ ψ d, N.IsCode d ψ → M.mem d C →
      ∀ s v, N.IsValCode s v → (∀ x ∈ v, M.mem x A) → (M.Rel t d s ↔ M.SatIn A ψ v) := by
  -- the step, from the immediate subformulas
  have step : ∀ ψ, (∀ χ, IsImmSub χ ψ → ∀ d, N.IsCode d χ → M.mem d C →
        ∀ s v, N.IsValCode s v → (∀ x ∈ v, M.mem x A) → (M.Rel t d s ↔ M.SatIn A χ v)) →
      ∀ d, N.IsCode d ψ → M.mem d C →
        ∀ s v, N.IsValCode s v → (∀ x ∈ v, M.mem x A) → (M.Rel t d s ↔ M.SatIn A ψ v) := by
    intro ψ ih d hd hdC s v hs hv
    refine (hc.2 d hdC s ((hX s).2 (ret ⟨v, hv, hs⟩))).trans
      (N.clause_iff noLast hX hcode ψ d hd (fun χ d' hd' hχ => ?_) s v hs hv)
    have hd'C := N.closed_sub noLast hc.1 hdC _ hd χ d' hd' hχ
    exact ⟨hd'C, ih χ hχ d' hd' hd'C⟩
  intro ψ
  induction ψ with
  | mem i j => exact step _ fun _ h => absurd h id
  | eq i j => exact step _ fun _ h => absurd h id
  | neg φ ih => exact step _ fun χ hχ => by subst hχ; exact ih
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine step _ fun χ hχ => ?_
    rcases hχ with rfl | rfl
    · exact ih₁
    · exact ih₂
  | ex φ ih => exact step _ fun χ hχ => by subst hχ; exact ih

end Sound

end NatStages

end Constructible.Univ

/-! ## The classical universe -/

namespace Constructible.Hierarchy

variable {W : Type u} {o : WO W}

namespace L

variable (em : ∀ p : Prop, p ∨ ¬ p) (noLast : ∀ v : W, ∃ w, o.lt v w) (S : NatStages o)

include em noLast in
theorem rel_valCode {s : L o} {v : List (L o)} (hs : IsValCode S s v) (k : Nat) (a : L o) :
    Rel o s (numeral S k) a ↔ v[k]? = some a := by
  recover em => (S.toUniv em).rel_valCode noLast (s := s) (v := v) (by recover hs) k a

include em noLast in
theorem double_mem_pair {c a q : L o} (h : IsPair o c a q) : ∃ u, mem o u c ∧ mem o q u := by
  recover em => Univ.double_mem_pair (M := Univ.classic em o) noLast (c := c) (a := a) (q := q) h

include em noLast in
/-- **A correct relation is the satisfaction relation** at every code of its code-closed set. -/
theorem correct_sound {M V : L o}
    (hV : ∀ s, mem o s V ↔ ∃ v : List (L o), (∀ x ∈ v, mem o x M) ∧ IsValCode S s v)
    (hcode : ∀ v : List (L o), (∀ x ∈ v, mem o x M) → ∃ s, IsValCode S s v) {t C : L o}
    (hc : CorrectSem t C V M (omega S) (numeral S 0) (numeral S 1) (numeral S 2) (numeral S 3) (numeral S 4)) :
    ∀ ψ d, IsCode S d ψ → mem o d C →
      ∀ s v, IsValCode S s v → (∀ x ∈ v, mem o x M) → (Rel o t d s ↔ SatIn o M ψ v) := by
  recover em => (S.toUniv em).correct_sound noLast (A := M) (X := V) (by recover hV) (by recover hcode)
    (t := t) (C := C) (by recover hc)

end L

end Constructible.Hierarchy
