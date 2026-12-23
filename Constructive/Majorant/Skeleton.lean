/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.Bounds

/-!
# The skeleton form of the cut by `P`

`P r x := J (∃ n, G r.m n ∧ Bd r n x)` (`Constructive.Majorant.Bounds`) quantifies over the denotations of all
closed codes. The model separates sets of `L` by it (`piV`, `sgV`, `sumV`, `quotV` in
`Constructive.Model.Formers`), so `P` has to be expressed inside `L`.

A **skeleton** is a code whose leaves `base` carry numbers instead of bounds: `Sk Nat Γ σ`. It does not depend
on the type `B` of bounds or on the model; it is a type of finite trees in `Type`.

* `Sk.map f`: the change of the leaves along `f`. `Sk.abs`: **every code is a skeleton applied to data**,
  `c = s.map bs` with `bs : Nat → B`, and the skeleton uses only the leaves below some `k` (`Sk.Lt k s`).
* `Sk.denS st s δ`: the denotation of a skeleton at the classes `st i`; `Sk.den_map`: the denotation of
  `s.map bs` is the denotation of `s` at the stages `SCls.base (bs i)`. `Sk.denS_congr`: it reads only the
  classes below `k`. So for a fixed skeleton the majorant is one fixed expression in finitely many stages.
* `P_iff_skel`: **`P r x` holds iff, under the modality, there are a closed skeleton `s` of the shape `r.m`,
  a number `k` and bounds `bs` with `s.Lt k` and `Bd r (s.denS (stages of bs) nil) x`.**

Inside `L` the skeletons are coded as finite trees (`Constructive.HornClauses.CodeTree`), and the quantifier over
the tuples of stages is a quantifier over valuations, which are sets (`Constructive.Majorant.Valuation`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u w

/-! ## Skeletons and the change of leaves -/

/-- **The change of the leaves of a code.** -/
def Sk.map {A : Type u} {C : Type w} (f : A → C) : {Γ : List MSh} → {σ : MSh} → Sk A Γ σ → Sk C Γ σ
  | _, _, .var x => .var x
  | _, _, .lam b => .lam (Sk.map f b)
  | _, _, .app g a => .app (Sk.map f g) (Sk.map f a)
  | _, _, .wk c => .wk (Sk.map f c)
  | _, _, .star => .star
  | _, _, .base b => .base (f b)
  | _, _, .nxt c => .nxt (Sk.map f c)
  | _, _, .sup2 a b => .sup2 (Sk.map f a) (Sk.map f b)
  | _, _, .iter z s => .iter (Sk.map f z) (Sk.map f s)
  | _, _, .pair a b => .pair (Sk.map f a) (Sk.map f b)
  | _, _, .fst p => .fst (Sk.map f p)
  | _, _, .snd p => .snd (Sk.map f p)
  | _, _, .bot σ => .bot σ

theorem Sk.map_map {A : Type u} {C : Type w} {D : Type v} (f : A → C) (g : C → D) :
    ∀ {Γ : List MSh} {σ : MSh} (s : Sk A Γ σ), (s.map f).map g = s.map fun a => g (f a)
  | _, _, .var _ => rfl
  | _, _, .lam b => congrArg Sk.lam (Sk.map_map f g b)
  | _, _, .app h a => by simp only [Sk.map, Sk.map_map f g h, Sk.map_map f g a]
  | _, _, .wk c => congrArg Sk.wk (Sk.map_map f g c)
  | _, _, .star => rfl
  | _, _, .base _ => rfl
  | _, _, .nxt c => congrArg Sk.nxt (Sk.map_map f g c)
  | _, _, .sup2 a b => by simp only [Sk.map, Sk.map_map f g a, Sk.map_map f g b]
  | _, _, .iter z s => by simp only [Sk.map, Sk.map_map f g z, Sk.map_map f g s]
  | _, _, .pair a b => by simp only [Sk.map, Sk.map_map f g a, Sk.map_map f g b]
  | _, _, .fst p => congrArg Sk.fst (Sk.map_map f g p)
  | _, _, .snd p => congrArg Sk.snd (Sk.map_map f g p)
  | _, _, .bot _ => rfl

/-- **The leaves of the skeleton are below `k`.** -/
def Sk.Lt (k : Nat) : {Γ : List MSh} → {σ : MSh} → Sk Nat Γ σ → Prop
  | _, _, .var _ => True
  | _, _, .lam b => Sk.Lt k b
  | _, _, .app g a => Sk.Lt k g ∧ Sk.Lt k a
  | _, _, .wk c => Sk.Lt k c
  | _, _, .star => True
  | _, _, .base i => i < k
  | _, _, .nxt c => Sk.Lt k c
  | _, _, .sup2 a b => Sk.Lt k a ∧ Sk.Lt k b
  | _, _, .iter z s => Sk.Lt k z ∧ Sk.Lt k s
  | _, _, .pair a b => Sk.Lt k a ∧ Sk.Lt k b
  | _, _, .fst p => Sk.Lt k p
  | _, _, .snd p => Sk.Lt k p
  | _, _, .bot _ => True

theorem Sk.Lt.mono {k k' : Nat} (h : k ≤ k') : ∀ {Γ : List MSh} {σ : MSh} (s : Sk Nat Γ σ), s.Lt k → s.Lt k'
  | _, _, .var _, _ => trivial
  | _, _, .lam b, hs => Sk.Lt.mono h b hs
  | _, _, .app g a, hs => ⟨Sk.Lt.mono h g hs.1, Sk.Lt.mono h a hs.2⟩
  | _, _, .wk c, hs => Sk.Lt.mono h c hs
  | _, _, .star, _ => trivial
  | _, _, .base _, hs => Nat.lt_of_lt_of_le hs h
  | _, _, .nxt c, hs => Sk.Lt.mono h c hs
  | _, _, .sup2 a b, hs => ⟨Sk.Lt.mono h a hs.1, Sk.Lt.mono h b hs.2⟩
  | _, _, .iter z s, hs => ⟨Sk.Lt.mono h z hs.1, Sk.Lt.mono h s hs.2⟩
  | _, _, .pair a b, hs => ⟨Sk.Lt.mono h a hs.1, Sk.Lt.mono h b hs.2⟩
  | _, _, .fst p, hs => Sk.Lt.mono h p hs
  | _, _, .snd p, hs => Sk.Lt.mono h p hs
  | _, _, .bot _, _ => trivial

/-- If the leaves are below `k`, the leaves shifted by `j` are below `j + k`. -/
theorem Sk.Lt.shift {k : Nat} (j : Nat) : ∀ {Γ : List MSh} {σ : MSh} (s : Sk Nat Γ σ), s.Lt k →
    (s.map fun i => i + j).Lt (j + k)
  | _, _, .var _, _ => trivial
  | _, _, .lam b, hs => Sk.Lt.shift j b hs
  | _, _, .app g a, hs => ⟨Sk.Lt.shift j g hs.1, Sk.Lt.shift j a hs.2⟩
  | _, _, .wk c, hs => Sk.Lt.shift j c hs
  | _, _, .star, _ => trivial
  | _, _, .base i, hs => by
    show i + j < j + k
    rw [Nat.add_comm i j]
    exact Nat.add_lt_add_left hs j
  | _, _, .nxt c, hs => Sk.Lt.shift j c hs
  | _, _, .sup2 a b, hs => ⟨Sk.Lt.shift j a hs.1, Sk.Lt.shift j b hs.2⟩
  | _, _, .iter z s, hs => ⟨Sk.Lt.shift j z hs.1, Sk.Lt.shift j s hs.2⟩
  | _, _, .pair a b, hs => ⟨Sk.Lt.shift j a hs.1, Sk.Lt.shift j b hs.2⟩
  | _, _, .fst p, hs => Sk.Lt.shift j p hs
  | _, _, .snd p, hs => Sk.Lt.shift j p hs
  | _, _, .bot _, _ => trivial

/-- The change of leaves reads only the leaves of the skeleton. -/
theorem Sk.map_congr {C : Type w} {k : Nat} {f g : Nat → C} (h : ∀ i, i < k → f i = g i) :
    ∀ {Γ : List MSh} {σ : MSh} (s : Sk Nat Γ σ), s.Lt k → s.map f = s.map g
  | _, _, .var _, _ => rfl
  | _, _, .lam b, hs => congrArg Sk.lam (Sk.map_congr h b hs)
  | _, _, .app a b, hs => by simp only [Sk.map, Sk.map_congr h a hs.1, Sk.map_congr h b hs.2]
  | _, _, .wk c, hs => congrArg Sk.wk (Sk.map_congr h c hs)
  | _, _, .star, _ => rfl
  | _, _, .base i, hs => congrArg Sk.base (h i hs)
  | _, _, .nxt c, hs => congrArg Sk.nxt (Sk.map_congr h c hs)
  | _, _, .sup2 a b, hs => by simp only [Sk.map, Sk.map_congr h a hs.1, Sk.map_congr h b hs.2]
  | _, _, .iter a b, hs => by simp only [Sk.map, Sk.map_congr h a hs.1, Sk.map_congr h b hs.2]
  | _, _, .pair a b, hs => by simp only [Sk.map, Sk.map_congr h a hs.1, Sk.map_congr h b hs.2]
  | _, _, .fst p, hs => congrArg Sk.fst (Sk.map_congr h p hs)
  | _, _, .snd p, hs => congrArg Sk.snd (Sk.map_congr h p hs)
  | _, _, .bot _, _ => rfl

/-! ## Every code is a skeleton applied to data -/

variable {B : Type u}

/-- The code `c` is a skeleton applied to data. -/
def Sk.IsAbs {Γ : List MSh} {σ : MSh} (c : Sk B Γ σ) : Prop :=
  ∃ (k : Nat) (s : Sk Nat Γ σ) (bs : Nat → B), s.Lt k ∧ s.map bs = c

/-- Two codes are skeletons applied to the same data. -/
theorem Sk.IsAbs.pair {Γ Γ' : List MSh} {σ σ' : MSh} {c : Sk B Γ σ} {c' : Sk B Γ' σ'} (h : c.IsAbs)
    (h' : c'.IsAbs) : ∃ (k : Nat) (s : Sk Nat Γ σ) (s' : Sk Nat Γ' σ') (bs : Nat → B),
      s.Lt k ∧ s'.Lt k ∧ s.map bs = c ∧ s'.map bs = c' := by
  obtain ⟨k, s, bs, hs, e⟩ := h
  obtain ⟨k', s', bs', hs', e'⟩ := h'
  refine ⟨k + k', s, s'.map fun i => i + k, fun i => if i < k then bs i else bs' (i - k),
    Sk.Lt.mono (Nat.le_add_right k k') s hs, Sk.Lt.shift k s' hs', ?_, ?_⟩
  · rw [← e]
    exact Sk.map_congr (fun i hi => ite_eq_left_of_eq_true _ _ (eq_true hi)) s hs
  · rw [Sk.map_map, ← e']
    refine congrArg (fun f => Sk.map f s') (funext fun i => ?_)
    have h1 : ¬ i + k < k := Nat.not_lt.2 (Nat.le_add_left k i)
    show (if i + k < k then bs (i + k) else bs' (i + k - k)) = bs' i
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), Nat.add_sub_cancel]

/-- **Abstraction of the leaves**: every code is a skeleton with leaves below some `k`, applied to data. -/
theorem Sk.abs [Inhabited B] : ∀ {Γ : List MSh} {σ : MSh} (c : Sk B Γ σ), c.IsAbs
  | _, _, .var x => ⟨0, .var x, fun _ => default, trivial, rfl⟩
  | _, _, .lam b => by
    obtain ⟨k, s, bs, hs, e⟩ := Sk.abs b
    exact ⟨k, .lam s, bs, hs, congrArg Sk.lam e⟩
  | _, _, .app f a => by
    obtain ⟨k, s, s', bs, hs, hs', e, e'⟩ := (Sk.abs f).pair (Sk.abs a)
    exact ⟨k, .app s s', bs, ⟨hs, hs'⟩, by simp only [Sk.map, e, e']⟩
  | _, _, .wk c => by
    obtain ⟨k, s, bs, hs, e⟩ := Sk.abs c
    exact ⟨k, .wk s, bs, hs, congrArg Sk.wk e⟩
  | _, _, .star => ⟨0, .star, fun _ => default, trivial, rfl⟩
  | _, _, .base b => ⟨1, .base 0, fun _ => b, Nat.zero_lt_one, rfl⟩
  | _, _, .nxt c => by
    obtain ⟨k, s, bs, hs, e⟩ := Sk.abs c
    exact ⟨k, .nxt s, bs, hs, congrArg Sk.nxt e⟩
  | _, _, .sup2 a b => by
    obtain ⟨k, s, s', bs, hs, hs', e, e'⟩ := (Sk.abs a).pair (Sk.abs b)
    exact ⟨k, .sup2 s s', bs, ⟨hs, hs'⟩, by simp only [Sk.map, e, e']⟩
  | _, _, .iter z t => by
    obtain ⟨k, s, s', bs, hs, hs', e, e'⟩ := (Sk.abs z).pair (Sk.abs t)
    exact ⟨k, .iter s s', bs, ⟨hs, hs'⟩, by simp only [Sk.map, e, e']⟩
  | _, _, .pair a b => by
    obtain ⟨k, s, s', bs, hs, hs', e, e'⟩ := (Sk.abs a).pair (Sk.abs b)
    exact ⟨k, .pair s s', bs, ⟨hs, hs'⟩, by simp only [Sk.map, e, e']⟩
  | _, _, .fst p => by
    obtain ⟨k, s, bs, hs, e⟩ := Sk.abs p
    exact ⟨k, .fst s, bs, hs, congrArg Sk.fst e⟩
  | _, _, .snd p => by
    obtain ⟨k, s, bs, hs, e⟩ := Sk.abs p
    exact ⟨k, .snd s, bs, hs, congrArg Sk.snd e⟩
  | _, _, .bot σ => ⟨0, .bot σ, fun _ => default, trivial, rfl⟩

/-! ## The denotation of a skeleton at classes -/

variable [Truth] {S : Type v} (M : Base S B)

/-- **The denotation of a skeleton**, with the class `st i` at the leaf `i`. -/
def Sk.denS (st : Nat → SCls M) : {Γ : List MSh} → {σ : MSh} → Sk Nat Γ σ → DEnv M Γ → Dm M σ
  | _, _, .var x, δ => δ _ x
  | _, _, .lam b, δ => fun n => Sk.denS st b (δ.cons n)
  | _, _, .app f a, δ => Sk.denS st f δ (Sk.denS st a δ)
  | _, _, .wk c, δ => Sk.denS st c δ.tail
  | _, _, .star, _ => ⟨⟩
  | _, _, .base i, _ => st i
  | _, _, .nxt c, δ => SCls.nxt M (Sk.denS st c δ)
  | _, σ, .sup2 a b, δ => dsup2 M σ (Sk.denS st a δ) (Sk.denS st b δ)
  | _, σ, .iter z s, δ => dsupN M σ (itr (Sk.denS st s δ) (Sk.denS st z δ))
  | _, _, .pair a b, δ => (Sk.denS st a δ, Sk.denS st b δ)
  | _, _, .fst p, δ => (Sk.denS st p δ).1
  | _, _, .snd p, δ => (Sk.denS st p δ).2
  | _, _, .bot σ, _ => dbot M σ

/-- **The denotation of a skeleton applied to data is its denotation at the stages of the data.** -/
theorem Sk.den_map (bs : Nat → B) : ∀ {Γ : List MSh} {σ : MSh} (s : Sk Nat Γ σ) (δ : DEnv M Γ),
    (s.map bs).den M δ = s.denS M (fun i => SCls.base M (bs i)) δ
  | _, _, .var _, _ => rfl
  | _, _, .lam b, δ => funext fun n => Sk.den_map bs b (δ.cons n)
  | _, _, .app f a, δ => by
    show (f.map bs).den M δ ((a.map bs).den M δ) = _
    rw [Sk.den_map bs f δ, Sk.den_map bs a δ]
    rfl
  | _, _, .wk c, δ => Sk.den_map bs c δ.tail
  | _, _, .star, _ => rfl
  | _, _, .base _, _ => rfl
  | _, _, .nxt c, δ => congrArg (SCls.nxt M) (Sk.den_map bs c δ)
  | _, σ, .sup2 a b, δ => by
    show dsup2 M σ ((a.map bs).den M δ) ((b.map bs).den M δ) = _
    rw [Sk.den_map bs a δ, Sk.den_map bs b δ]
    rfl
  | _, σ, .iter z s, δ => by
    show dsupN M σ (itr ((s.map bs).den M δ) ((z.map bs).den M δ)) = _
    rw [Sk.den_map bs z δ, Sk.den_map bs s δ]
    rfl
  | _, _, .pair a b, δ => by
    show ((a.map bs).den M δ, (b.map bs).den M δ) = _
    rw [Sk.den_map bs a δ, Sk.den_map bs b δ]
    rfl
  | _, _, .fst p, δ => congrArg Prod.fst (Sk.den_map bs p δ)
  | _, _, .snd p, δ => congrArg Prod.snd (Sk.den_map bs p δ)
  | _, _, .bot _, _ => rfl

/-- **The denotation of a skeleton reads only the classes at its leaves.** -/
theorem Sk.denS_congr {k : Nat} {st st' : Nat → SCls M} (h : ∀ i, i < k → st i = st' i) :
    ∀ {Γ : List MSh} {σ : MSh} (s : Sk Nat Γ σ), s.Lt k → ∀ δ : DEnv M Γ, s.denS M st δ = s.denS M st' δ
  | _, _, .var _, _, _ => rfl
  | _, _, .lam b, hs, δ => funext fun n => Sk.denS_congr h b hs (δ.cons n)
  | _, _, .app f a, hs, δ => by
    show f.denS M st δ (a.denS M st δ) = f.denS M st' δ (a.denS M st' δ)
    rw [Sk.denS_congr h f hs.1 δ, Sk.denS_congr h a hs.2 δ]
  | _, _, .wk c, hs, δ => Sk.denS_congr h c hs δ.tail
  | _, _, .star, _, _ => rfl
  | _, _, .base i, hs, _ => h i hs
  | _, _, .nxt c, hs, δ => congrArg (SCls.nxt M) (Sk.denS_congr h c hs δ)
  | _, σ, .sup2 a b, hs, δ => by
    show dsup2 M σ (a.denS M st δ) (b.denS M st δ) = dsup2 M σ (a.denS M st' δ) (b.denS M st' δ)
    rw [Sk.denS_congr h a hs.1 δ, Sk.denS_congr h b hs.2 δ]
  | _, σ, .iter z s, hs, δ => by
    show dsupN M σ (itr (s.denS M st δ) (z.denS M st δ)) = dsupN M σ (itr (s.denS M st' δ) (z.denS M st' δ))
    rw [Sk.denS_congr h z hs.1 δ, Sk.denS_congr h s hs.2 δ]
  | _, _, .pair a b, hs, δ => by
    show (a.denS M st δ, b.denS M st δ) = (a.denS M st' δ, b.denS M st' δ)
    rw [Sk.denS_congr h a hs.1 δ, Sk.denS_congr h b hs.2 δ]
  | _, _, .fst p, hs, δ => congrArg Prod.fst (Sk.denS_congr h p hs δ)
  | _, _, .snd p, hs, δ => congrArg Prod.snd (Sk.denS_congr h p hs δ)
  | _, _, .bot _, _, _ => rfl

/-! ## The skeleton form of `G` and of `P` -/

/-- The stages of a sequence of bounds. -/
def stages (bs : Nat → B) : Nat → SCls M := fun i => SCls.base M (bs i)

/-- **The majorants that codes denote are the denotations of closed skeletons at stages of data.** -/
theorem G_iff_skel (σ : MSh) (n : Dm M σ) :
    G M σ n ↔ J (∃ (k : Nat) (s : Sk Nat [] σ) (bs : Nat → B), s.Lt k ∧ n = s.denS M (stages M bs) DEnv.nil) := by
  have : Inhabited B := ⟨M.b0⟩
  constructor
  · intro h
    have h : J (∃ c : Sk B [] σ, n = c.den M DEnv.nil) := h
    jobtain ⟨c, e⟩ := h
    obtain ⟨k, s, bs, hs, e'⟩ := Sk.abs c
    refine ret ⟨k, s, bs, hs, ?_⟩
    rw [e, ← e']
    exact Sk.den_map M bs s DEnv.nil
  · intro h
    show J (∃ c : Sk B [] σ, n = c.den M DEnv.nil)
    jobtain ⟨_, s, bs, _, e⟩ := h
    exact ret ⟨s.map bs, e.trans (Sk.den_map M bs s DEnv.nil).symm⟩

/-- **The skeleton form of `P`**: a set is a member at the shape `r` iff a closed skeleton of the shape `r.m`,
at the stages of finitely many bounds, bounds it. -/
theorem P_iff_skel (r : RSh) (x : S) :
    P M r x ↔ J (∃ (k : Nat) (s : Sk Nat [] r.m) (bs : Nat → B), s.Lt k ∧
      Bd M r (s.denS M (stages M bs) DEnv.nil) x) := by
  constructor
  · intro h
    have h : J (∃ n, G M r.m n ∧ Bd M r n x) := h
    jobtain ⟨n, hn, hb⟩ := h
    jobtain ⟨k, s, bs, hs, e⟩ := (G_iff_skel M r.m n).1 hn
    exact ret ⟨k, s, bs, hs, e ▸ hb⟩
  · intro h
    show J (∃ n, G M r.m n ∧ Bd M r n x)
    jobtain ⟨k, s, bs, hs, hb⟩ := h
    exact ret ⟨_, (G_iff_skel M r.m _).2 (ret ⟨k, s, bs, hs, rfl⟩), hb⟩

/-- The bound of `P_iff_skel` depends only on the first `k` bounds. -/
theorem Bd_skel_congr (r : RSh) (x : S) {k : Nat} {s : Sk Nat [] r.m} (hs : s.Lt k) {bs bs' : Nat → B}
    (h : ∀ i, i < k → bs i = bs' i) :
    Bd M r (s.denS M (stages M bs) DEnv.nil) x ↔ Bd M r (s.denS M (stages M bs') DEnv.nil) x := by
  have e : s.denS M (stages M bs) DEnv.nil = s.denS M (stages M bs') DEnv.nil :=
    Sk.denS_congr M (fun i hi => congrArg (SCls.base M) (h i hi)) s hs DEnv.nil
  rw [e]

end Constructive
