/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Realizability.ApplicativeStructure

/-!
# Partial combinatory algebras

`ApplicativeStructure.PCA A` is the structure of a partial combinatory algebra on a set `D` of values of
the applicative structure `A` (van Oosten, *Realizability: an introduction to its categorical side*,
2008, §1.1): application is deterministic, `D` is closed under application, and there are combinators
`k` and `s` that satisfy their laws on `D`. The laws are asked on `D` only, because in a call-by-value
language they hold for arguments that are values.

Pairing and the projections are fields. They can be derived from `k` and `s`; as fields they let the
realizers of a pair be defined without a choice of a pairing combinator (`PairOf`).

Combinatory completeness (van Oosten, Theorem 1.1.3) is `PCA.abs_spec`: the abstraction `abs e` of
an expression `e` over its first variable evaluates to a value `f`, and `f` applied to a value `a`
returns what `e` returns at `a`. From it follow the combinators that the model uses: the identity
(`ident`), composition (`compose`), pairing of two realizers (`fork`), currying (`curry`) and
application to a pair (`applyPair`).
-/

universe u

namespace ApplicativeStructure

/-- **A partial combinatory algebra** on the values `D` of the application structure `A`. -/
structure PCA (A : ApplicativeStructure.{u}) where
  /-- The values: the elements of the combinatory algebra. -/
  D : A.V → Prop
  /-- Application is deterministic. -/
  det : A.Det
  /-- An application of values returns a value. -/
  app_D : ∀ {f a v : A.V}, D f → D a → A.app f a v → D v
  /-- The combinator `K`. -/
  k : A.V
  /-- The combinator `S`. -/
  s : A.V
  k_D : D k
  s_D : D s
  /-- `K a b = a`. -/
  k_app : ∀ {a b : A.V}, D a → D b → ∃ ka, A.app k a ka ∧ A.app ka b a
  /-- `S f g` is defined, and `S f g a ≃ f a (g a)`. -/
  s_app : ∀ {f g : A.V}, D f → D g → ∃ sf sfg, A.app s f sf ∧ A.app sf g sfg ∧
    ∀ {a v : A.V}, D a → (A.app sfg a v ↔ ∃ fa ga, A.app f a fa ∧ A.app g a ga ∧ A.app fa ga v)
  /-- Pairing. -/
  pr : A.V
  /-- The first projection. -/
  fst : A.V
  /-- The second projection. -/
  snd : A.V
  pr_D : D pr
  fst_D : D fst
  snd_D : D snd
  /-- `pr a b` is defined. -/
  pr_app : ∀ {a b : A.V}, D a → D b → ∃ q p, A.app pr a q ∧ A.app q b p
  /-- `fst (pr a b) = a`. -/
  fst_app : ∀ {a b q p : A.V}, D a → D b → A.app pr a q → A.app q b p → A.app fst p a
  /-- `snd (pr a b) = b`. -/
  snd_app : ∀ {a b q p : A.V}, D a → D b → A.app pr a q → A.app q b p → A.app snd p b

namespace PCA

variable {A : ApplicativeStructure.{u}} (P : PCA A)

/-- `p` is the pair of `a` and `b`: `pr a b` returns `p`. -/
def PairOf (a b p : A.V) : Prop := ∃ q, A.app P.pr a q ∧ A.app q b p

theorem pairOf_exists {a b : A.V} (ha : P.D a) (hb : P.D b) : ∃ p, P.PairOf a b p ∧ P.D p := by
  obtain ⟨q, p, h1, h2⟩ := P.pr_app ha hb
  exact ⟨p, ⟨q, h1, h2⟩, P.app_D (P.app_D P.pr_D ha h1) hb h2⟩

theorem pairOf_D {a b p : A.V} (ha : P.D a) (hb : P.D b) (h : P.PairOf a b p) : P.D p := by
  obtain ⟨q, h1, h2⟩ := h
  exact P.app_D (P.app_D P.pr_D ha h1) hb h2

theorem fst_pair {a b p : A.V} (ha : P.D a) (hb : P.D b) (h : P.PairOf a b p) :
    A.app P.fst p a :=
  let ⟨_, h1, h2⟩ := h
  P.fst_app ha hb h1 h2

theorem snd_pair {a b p : A.V} (ha : P.D a) (hb : P.D b) (h : P.PairOf a b p) :
    A.app P.snd p b :=
  let ⟨_, h1, h2⟩ := h
  P.snd_app ha hb h1 h2

/-! ## Expressions and bracket abstraction -/

/-- Applicative expressions over `A` with `n` variables (de Bruijn indices). -/
inductive Exp (A : ApplicativeStructure.{u}) (n : Nat) : Type u
  | var : Fin n → Exp A n
  | const : A.V → Exp A n
  | app : Exp A n → Exp A n → Exp A n

namespace Exp

/-- The evaluation relation of an expression in an environment. -/
def Ev {n : Nat} : Exp A n → (Fin n → A.V) → A.V → Prop
  | .var i, ρ, v => v = ρ i
  | .const c, _, v => v = c
  | .app e₁ e₂, ρ, v => ∃ f a, e₁.Ev ρ f ∧ e₂.Ev ρ a ∧ A.app f a v

/-- Every constant of the expression satisfies `D`. -/
def ConstsIn (D : A.V → Prop) {n : Nat} : Exp A n → Prop
  | .var _ => True
  | .const c => D c
  | .app e₁ e₂ => ConstsIn D e₁ ∧ ConstsIn D e₂

end Exp

/-- The environment `ρ` extended by `a` as variable `0`. -/
def cons {n : Nat} (a : A.V) (ρ : Fin n → A.V) : Fin (n + 1) → A.V
  | ⟨0, _⟩ => a
  | ⟨j + 1, h⟩ => ρ ⟨j, Nat.lt_of_succ_lt_succ h⟩

theorem cons_D {n : Nat} {a : A.V} {ρ : Fin n → A.V} (ha : P.D a) (hρ : ∀ i, P.D (ρ i)) :
    ∀ i, P.D (cons a ρ i)
  | ⟨0, _⟩ => ha
  | ⟨_ + 1, _⟩ => hρ _

/-- **Bracket abstraction** of variable `0`. -/
def abs {n : Nat} : Exp A (n + 1) → Exp A n
  | .var ⟨0, _⟩ => .app (.app (.const P.s) (.const P.k)) (.const P.k)
  | .var ⟨j + 1, h⟩ => .app (.const P.k) (.var ⟨j, Nat.lt_of_succ_lt_succ h⟩)
  | .const c => .app (.const P.k) (.const c)
  | .app e₁ e₂ => .app (.app (.const P.s) (abs e₁)) (abs e₂)

/-- `K c` is a value that returns `c` on every value. -/
theorem k_const {c : A.V} (hc : P.D c) : ∃ f, A.app P.k c f ∧ P.D f ∧
    ∀ {a v : A.V}, P.D a → (A.app f a v ↔ v = c) := by
  obtain ⟨f, h1, -⟩ := P.k_app hc P.k_D
  refine ⟨f, h1, P.app_D P.k_D hc h1, fun {a v} ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨f', h1', h2'⟩ := P.k_app hc ha
    cases P.det h1 h1'
    exact P.det h h2'
  · subst h
    obtain ⟨f', h1', h2'⟩ := P.k_app hc ha
    cases P.det h1 h1'
    exact h2'

include P in
/-- Evaluation is deterministic. -/
theorem ev_det : ∀ {n : Nat} (e : Exp A n) {ρ : Fin n → A.V} {v v' : A.V},
    e.Ev ρ v → e.Ev ρ v' → v = v'
  | _, .var _, _, _, _, h, h' => h.trans h'.symm
  | _, .const _, _, _, _, h, h' => h.trans h'.symm
  | _, .app e₁ e₂, _, _, _, ⟨_, _, h1, h2, h3⟩, ⟨_, _, h1', h2', h3'⟩ => by
    cases ev_det e₁ h1 h1'
    cases ev_det e₂ h2 h2'
    exact P.det h3 h3'

/-- **Combinatory completeness** (van Oosten, Theorem 1.1.3): the abstraction of `e` evaluates,
in an environment of values, to a value `f` with `f · a ≃ e[a/0]` for every value `a`. -/
theorem abs_spec {n : Nat} : ∀ (e : Exp A (n + 1)), e.ConstsIn P.D → ∀ (ρ : Fin n → A.V),
    (∀ i, P.D (ρ i)) → ∃ f, (P.abs e).Ev ρ f ∧ P.D f ∧
      ∀ {a v : A.V}, P.D a → (A.app f a v ↔ e.Ev (cons a ρ) v)
  | .var ⟨0, _⟩, _, ρ, _ => by
    obtain ⟨sk, skk, h1, h2, h3⟩ := P.s_app P.k_D P.k_D
    refine ⟨skk, ⟨sk, P.k, ⟨P.s, P.k, rfl, rfl, h1⟩, rfl, h2⟩,
      P.app_D (P.app_D P.s_D P.k_D h1) P.k_D h2, fun {a v} ha => ?_⟩
    show A.app skk a v ↔ v = a
    rw [h3 ha]
    constructor
    · rintro ⟨fa, ga, hfa, hga, hv⟩
      have hgaD : P.D ga := P.app_D P.k_D ha hga
      obtain ⟨ka, hka1, hka2⟩ := P.k_app ha hgaD
      cases P.det hfa hka1
      exact P.det hv hka2
    · rintro rfl
      obtain ⟨ka, hka1, -⟩ := P.k_app ha P.k_D
      have hkaD : P.D ka := P.app_D P.k_D ha hka1
      obtain ⟨ka', hka1', hka2'⟩ := P.k_app ha hkaD
      cases P.det hka1 hka1'
      exact ⟨ka, ka, hka1, hka1, hka2'⟩
  | .var ⟨j + 1, h⟩, _, ρ, hρ => by
    obtain ⟨f, h1, hfD, hf⟩ := P.k_const (hρ ⟨j, Nat.lt_of_succ_lt_succ h⟩)
    refine ⟨f, ⟨P.k, _, rfl, rfl, h1⟩, hfD, fun {a v} ha => ?_⟩
    rw [hf ha]
    rfl
  | .const c, hc, ρ, _ => by
    obtain ⟨f, h1, hfD, hf⟩ := P.k_const hc
    refine ⟨f, ⟨P.k, c, rfl, rfl, h1⟩, hfD, fun {a v} ha => ?_⟩
    rw [hf ha]
    rfl
  | .app e₁ e₂, ⟨hc₁, hc₂⟩, ρ, hρ => by
    obtain ⟨f₁, hf₁, hf₁D, hf₁'⟩ := abs_spec e₁ hc₁ ρ hρ
    obtain ⟨f₂, hf₂, hf₂D, hf₂'⟩ := abs_spec e₂ hc₂ ρ hρ
    obtain ⟨sf, sfg, h1, h2, h3⟩ := P.s_app hf₁D hf₂D
    refine ⟨sfg, ⟨sf, f₂, ⟨P.s, f₁, rfl, hf₁, h1⟩, hf₂, h2⟩,
      P.app_D (P.app_D P.s_D hf₁D h1) hf₂D h2, fun {a v} ha => ?_⟩
    rw [h3 ha]
    constructor
    · rintro ⟨fa, ga, hfa, hga, hv⟩
      exact ⟨fa, ga, (hf₁' ha).mp hfa, (hf₂' ha).mp hga, hv⟩
    · rintro ⟨fa, ga, hfa, hga, hv⟩
      exact ⟨fa, ga, (hf₁' ha).mpr hfa, (hf₂' ha).mpr hga, hv⟩

/-! ## Derived combinators -/

/-- **The identity combinator.** -/
theorem ident : ∃ f, P.D f ∧ ∀ {a v : A.V}, P.D a → (A.app f a v ↔ v = a) := by
  obtain ⟨f, -, hfD, hf⟩ := P.abs_spec (n := 0) (.var 0) trivial Fin.elim0 (fun i => i.elim0)
  exact ⟨f, hfD, fun ha => hf ha⟩

/-- **Composition**: `compose r₁ r₂ · a ≃ r₂ (r₁ a)`. -/
theorem compose {r₁ r₂ : A.V} (h₁ : P.D r₁) (h₂ : P.D r₂) : ∃ f, P.D f ∧
    ∀ {a v : A.V}, P.D a → (A.app f a v ↔ ∃ b, A.app r₁ a b ∧ A.app r₂ b v) := by
  obtain ⟨f, -, hfD, hf⟩ := P.abs_spec (n := 0)
    (.app (.const r₂) (.app (.const r₁) (.var 0))) ⟨h₂, h₁, trivial⟩ Fin.elim0 (fun i => i.elim0)
  refine ⟨f, hfD, fun {a v} ha => ?_⟩
  rw [hf ha]
  constructor
  · rintro ⟨_, b, rfl, ⟨_, _, rfl, rfl, hb⟩, hv⟩
    exact ⟨b, hb, hv⟩
  · rintro ⟨b, hb, hv⟩
    exact ⟨r₂, b, rfl, ⟨r₁, a, rfl, rfl, hb⟩, hv⟩

/-- **The fork into a pair**: `fork r₁ r₂ · a ≃ pr (r₁ a) (r₂ a)`. -/
theorem fork {r₁ r₂ : A.V} (h₁ : P.D r₁) (h₂ : P.D r₂) : ∃ f, P.D f ∧
    ∀ {a v : A.V}, P.D a →
      (A.app f a v ↔ ∃ b c, A.app r₁ a b ∧ A.app r₂ a c ∧ P.PairOf b c v) := by
  obtain ⟨f, -, hfD, hf⟩ := P.abs_spec (n := 0)
    (.app (.app (.const P.pr) (.app (.const r₁) (.var 0))) (.app (.const r₂) (.var 0)))
    ⟨⟨P.pr_D, h₁, trivial⟩, h₂, trivial⟩ Fin.elim0 (fun i => i.elim0)
  refine ⟨f, hfD, fun {a v} ha => ?_⟩
  rw [hf ha]
  constructor
  · rintro ⟨q, c, ⟨_, b, rfl, ⟨_, _, rfl, rfl, hb⟩, hq⟩, ⟨_, _, rfl, rfl, hc⟩, hv⟩
    exact ⟨b, c, hb, hc, q, hq, hv⟩
  · rintro ⟨b, c, hb, hc, q, hq, hv⟩
    exact ⟨q, c, ⟨P.pr, b, rfl, ⟨r₁, a, rfl, rfl, hb⟩, hq⟩, ⟨r₂, a, rfl, rfl, hc⟩, hv⟩

/-- **Application of a pair**: `applyPair r · p ≃ r (fst p) (snd p)`. -/
theorem applyPair {r : A.V} (h : P.D r) : ∃ f, P.D f ∧
    ∀ {p v : A.V}, P.D p →
      (A.app f p v ↔ ∃ a b g, A.app P.fst p a ∧ A.app P.snd p b ∧ A.app r a g ∧ A.app g b v) := by
  obtain ⟨f, -, hfD, hf⟩ := P.abs_spec (n := 0)
    (.app (.app (.const r) (.app (.const P.fst) (.var 0))) (.app (.const P.snd) (.var 0)))
    ⟨⟨h, P.fst_D, trivial⟩, P.snd_D, trivial⟩ Fin.elim0 (fun i => i.elim0)
  refine ⟨f, hfD, fun {p v} hp => ?_⟩
  rw [hf hp]
  constructor
  · rintro ⟨g, b, ⟨_, a, rfl, ⟨_, _, rfl, rfl, ha⟩, hg⟩, ⟨_, _, rfl, rfl, hb⟩, hv⟩
    exact ⟨a, b, g, ha, hb, hg, hv⟩
  · rintro ⟨a, b, g, ha, hb, hg, hv⟩
    exact ⟨g, b, ⟨r, a, rfl, ⟨P.fst, p, rfl, rfl, ha⟩, hg⟩, ⟨P.snd, p, rfl, rfl, hb⟩, hv⟩

/-- **Currying through the pair**: `curry r · d` is a value `e` with `e · a ≃ r (pr d a)`. -/
theorem curry {r : A.V} (h : P.D r) : ∃ c, P.D c ∧ ∀ {d : A.V}, P.D d →
    ∃ e, A.app c d e ∧ P.D e ∧
      ∀ {a v : A.V}, P.D a → (A.app e a v ↔ ∃ p, P.PairOf d a p ∧ A.app r p v) := by
  have hρ : ∀ i : Fin 0, P.D (Fin.elim0 i) := fun i => i.elim0
  obtain ⟨c, -, hcD, hc⟩ := P.abs_spec (n := 0)
    (P.abs (n := 1) (.app (.const r) (.app (.app (.const P.pr) (.var 1)) (.var 0))))
    (by
      show Exp.ConstsIn P.D (.app (.app (.const P.s) (P.abs _)) (P.abs _))
      exact ⟨⟨P.s_D, ⟨P.k_D, h⟩⟩, ⟨P.s_D, ⟨⟨P.s_D, P.k_D, P.pr_D⟩, ⟨P.k_D, trivial⟩⟩⟩,
        ⟨⟨P.s_D, P.k_D⟩, P.k_D⟩⟩)
    Fin.elim0 hρ
  refine ⟨c, hcD, fun {d} hd => ?_⟩
  obtain ⟨e, he, heD, he'⟩ := P.abs_spec (n := 1)
    (.app (.const r) (.app (.app (.const P.pr) (.var 1)) (.var 0)))
    ⟨h, ⟨P.pr_D, trivial⟩, trivial⟩ (cons d Fin.elim0) (P.cons_D hd hρ)
  have hce : A.app c d e := by
    obtain ⟨e', he'1⟩ : ∃ e', A.app c d e' := by
      obtain ⟨e', h'⟩ : ∃ e', (P.abs (n := 1)
          (.app (.const r) (.app (.app (.const P.pr) (.var 1)) (.var 0)))).Ev
            (cons d Fin.elim0) e' := ⟨e, he⟩
      exact ⟨e', (hc hd).mpr h'⟩
    have := (hc hd).mp he'1
    cases P.ev_det _ this he
    exact he'1
  refine ⟨e, hce, heD, fun {a v} ha => ?_⟩
  rw [he' ha]
  constructor
  · rintro ⟨_, p, rfl, ⟨q, _, ⟨_, _, rfl, rfl, hq⟩, rfl, hp⟩, hv⟩
    exact ⟨p, ⟨q, hq, hp⟩, hv⟩
  · rintro ⟨p, ⟨q, hq, hp⟩, hv⟩
    exact ⟨r, p, rfl, ⟨q, a, ⟨P.pr, d, rfl, rfl, hq⟩, rfl, hp⟩, hv⟩

/-- The abstraction of an expression with value constants has value constants. -/
theorem abs_consts {n : Nat} : ∀ (e : Exp A (n + 1)), e.ConstsIn P.D → (P.abs e).ConstsIn P.D
  | .var ⟨0, _⟩, _ => ⟨⟨P.s_D, P.k_D⟩, P.k_D⟩
  | .var ⟨_ + 1, _⟩, _ => ⟨P.k_D, trivial⟩
  | .const _, hc => ⟨P.k_D, hc⟩
  | .app e₁ e₂, ⟨h₁, h₂⟩ => ⟨⟨P.s_D, abs_consts e₁ h₁⟩, abs_consts e₂ h₂⟩

/-- **Guarded fixed points** (van Oosten, Proposition 1.1.4, the fixed point `Z` of call-by-value
λ-calculus): for a value `f`, a value `g` with `g · a ≃ f g a` for every value `a`. -/
theorem fixpoint {f : A.V} (hf : P.D f) :
    ∃ g, P.D g ∧ ∀ {a v : A.V}, P.D a → (A.app g a v ↔ ∃ h, A.app f g h ∧ A.app h a v) := by
  have hρ : ∀ i : Fin 0, P.D (Fin.elim0 i) := fun i => i.elim0
  -- `U = λ x. f (λ y. x x y)`
  let inner : Exp A 2 := .app (.app (.var 1) (.var 1)) (.var 0)
  have hinner : inner.ConstsIn P.D := ⟨⟨trivial, trivial⟩, trivial⟩
  have habsInner : (P.abs inner).ConstsIn P.D := P.abs_consts inner hinner
  obtain ⟨U, -, hUD, hU⟩ := P.abs_spec (n := 0) (.app (.const f) (P.abs inner))
    ⟨hf, habsInner⟩ Fin.elim0 hρ
  -- the value of `λ y. U U y`
  obtain ⟨g, hg, hgD, hg'⟩ := P.abs_spec (n := 1) inner hinner (cons U Fin.elim0)
    (P.cons_D hUD hρ)
  refine ⟨g, hgD, fun {a v} ha => ?_⟩
  have hUU : ∀ {w}, A.app U U w ↔ A.app f g w := by
    intro w
    rw [hU hUD]
    constructor
    · rintro ⟨_, g', rfl, hg'', hw⟩
      cases P.ev_det _ hg'' hg
      exact hw
    · intro hw
      exact ⟨f, g, rfl, hg, hw⟩
  rw [hg' ha]
  constructor
  · rintro ⟨uu, _, ⟨_, _, rfl, rfl, huu⟩, rfl, hv⟩
    exact ⟨uu, hUU.mp huu, hv⟩
  · rintro ⟨h, hh, hv⟩
    exact ⟨h, a, ⟨U, U, rfl, rfl, hUU.mpr hh⟩, rfl, hv⟩

/-! ## Evaluation of expressions, by construction -/

theorem ev_var {n : Nat} {ρ : Fin n → A.V} (i : Fin n) : (Exp.var i).Ev ρ (ρ i) := rfl

theorem ev_const {n : Nat} {ρ : Fin n → A.V} (c : A.V) : (Exp.const c).Ev ρ c := rfl

theorem ev_app {n : Nat} {ρ : Fin n → A.V} {e₁ e₂ : Exp A n} {f a v : A.V}
    (h₁ : e₁.Ev ρ f) (h₂ : e₂.Ev ρ a) (h : A.app f a v) : (Exp.app e₁ e₂).Ev ρ v :=
  ⟨f, a, h₁, h₂, h⟩

/-- `pr e₁ e₂`. -/
abbrev pairExp {n : Nat} (e₁ e₂ : Exp A n) : Exp A n := .app (.app (.const P.pr) e₁) e₂

/-- `fst e`. -/
abbrev fstExp {n : Nat} (e : Exp A n) : Exp A n := .app (.const P.fst) e

/-- `snd e`. -/
abbrev sndExp {n : Nat} (e : Exp A n) : Exp A n := .app (.const P.snd) e

theorem ev_pr {n : Nat} {ρ : Fin n → A.V} {e₁ e₂ : Exp A n} {x y v : A.V}
    (h₁ : e₁.Ev ρ x) (h₂ : e₂.Ev ρ y) (h : P.PairOf x y v) : (P.pairExp e₁ e₂).Ev ρ v := by
  obtain ⟨q, hq, hv⟩ := h
  exact ⟨q, y, ⟨P.pr, x, rfl, h₁, hq⟩, h₂, hv⟩

theorem ev_fst {n : Nat} {ρ : Fin n → A.V} {e : Exp A n} {x v : A.V} (h₁ : e.Ev ρ x)
    (h : A.app P.fst x v) : (P.fstExp e).Ev ρ v :=
  ⟨P.fst, x, rfl, h₁, h⟩

theorem ev_snd {n : Nat} {ρ : Fin n → A.V} {e : Exp A n} {x v : A.V} (h₁ : e.Ev ρ x)
    (h : A.app P.snd x v) : (P.sndExp e).Ev ρ v :=
  ⟨P.snd, x, rfl, h₁, h⟩

end PCA

end ApplicativeStructure
