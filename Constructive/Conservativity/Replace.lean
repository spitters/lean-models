/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Conservativity.Levels

/-!
# The types of unusable variables may be replaced

A variable whose type has a product of a high level does not occur in a bounded derivation
(`Der.lowPi_of_bounded`). So its type does not matter.

* `Ctx.SameUsable N Γ Γ'`: the contexts differ only in the types of such variables of `Γ`.
* `Der.replaceTypes`: a derivation with `Bounded N` in `Γ` gives one with the same sides and type in `Γ'`, with every
  bound `N' ≥ N`.
-/

set_option autoImplicit false

namespace TypeTheory

/-- `Γ'` is `Γ` with other types at some variables whose types have a product of a level above the bound. -/
inductive Ctx.SameUsable (N : Nat) : {n : Nat} → Ctx n → Ctx n → Prop
  | nil : SameUsable N .nil .nil
  | snoc {n : Nat} {Γ Γ' : Ctx n} (A : Tm n) : SameUsable N Γ Γ' → SameUsable N (Γ.snoc A) (Γ'.snoc A)
  | bad {n : Nat} {Γ Γ' : Ctx n} (A A' : Tm n) :
      ¬ A.LowPi N (fun _ => True) → SameUsable N Γ Γ' → SameUsable N (Γ.snoc A) (Γ'.snoc A')

theorem Ctx.SameUsable.get {N n : Nat} {Γ Γ' : Ctx n} (h : Γ.SameUsable N Γ') :
    ∀ i, Γ.LowVar N i → Γ'.get i = Γ.get i := by
  induction h with
  | nil => exact fun i => i.elim0
  | @snoc n Γ Γ' A _ ih =>
    exact fcases (α := fun i => (Γ.snoc A).LowVar N i → (Γ'.snoc A).get i = (Γ.snoc A).get i) (fun _ => rfl)
      fun i h => congrArg Tm.wk (ih i ((Γ.lowVar_succ A i).mp h))
  | @bad n Γ Γ' A A' hA _ ih =>
    exact fcases (α := fun i => (Γ.snoc A).LowVar N i → (Γ'.snoc A').get i = (Γ.snoc A).get i)
      (fun h => absurd ((Γ.lowVar_fz A).mp h) hA)
      fun i h => congrArg Tm.wk (ih i ((Γ.lowVar_succ A i).mp h))

theorem Ctx.SameUsable.refl {N : Nat} : ∀ {n : Nat} (Γ : Ctx n), Γ.SameUsable N Γ
  | _, .nil => .nil
  | _, .snoc Γ A => .snoc A (SameUsable.refl Γ)

theorem Ctx.SameUsable.inv {N n : Nat} {Γ : Ctx n} {A : Tm n} {Γ' : Ctx (n + 1)} (hA : A.LowPi N (fun _ => True))
    (h : (Γ.snoc A).SameUsable N Γ') : ∃ Γ₁, Γ' = Γ₁.snoc A ∧ Γ.SameUsable N Γ₁ := by
  cases h with
  | snoc _ h => exact ⟨_, rfl, h⟩
  | bad _ _ hn _ => exact absurd hA hn

/-- A choice function on finitely many variables, without axioms. -/
private theorem exists_forall_fin : ∀ {n : Nat} {β : Fin n → Type} {p : ∀ i, β i → Prop}, (∀ i, ∃ b, p i b) →
    ∃ f : ∀ i, β i, ∀ i, p i (f i)
  | 0, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, β, p, h => by
    obtain ⟨b, hb⟩ := h fz
    obtain ⟨f, hf⟩ := exists_forall_fin (β := fun i => β i.succ) (p := fun i => p i.succ) fun i => h i.succ
    exact ⟨fcases b f, fcases (α := fun i => p i (fcases (α := β) b f i)) hb hf⟩

private theorem bounded_var {N n l : Nat} (hl : l + 2 < N) {Γ : Ctx n} {i : Fin n} : ∀ (T : Tm n), Γ.get i = T →
    (∃ d : Der Γ T T (.sort l), d.Bounded N) → ∃ d : Der Γ (.var i) (.var i) T, d.Bounded N := by
  rintro _ rfl ⟨d, h⟩
  exact ⟨.var i l d, hl, h⟩

open Ctx in
/-- **A bounded derivation does not depend on the types of the unusable variables**, and bounds may grow. -/
theorem Der.replaceTypes {N N' : Nat} (hN : N ≤ N') {n : Nat} {Γ : Ctx n} {x y t : Tm n} (d : Der Γ x y t) :
    d.Bounded N → ∀ {Γ' : Ctx n}, Γ.SameUsable N Γ' → ∃ d' : Der Γ' x y t, d'.Bounded N' := by
  have L : ∀ {l : Nat}, l + 2 < N → l + 2 < N' := fun h => Nat.lt_of_lt_of_le h hN
  induction d with
  | @var n Γ i l d ih =>
    rintro ⟨h, hd⟩ Γ' s
    exact bounded_var (L h) _ (s.get i (d.lowPi_of_bounded hd).1.true) (ih hd s)
  | symm _ i0 => intro h0 Γ' s; obtain ⟨d0, e0⟩ := i0 h0 s; exact ⟨.symm d0, e0⟩
  | trans _ _ i0 i1 =>
    rintro ⟨h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.trans d0 d1, e0, e1⟩
  | sortDF l => intro h Γ' s; exact ⟨.sortDF l, L h⟩
  | piDF l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    exact ⟨.piDF l l' d0 d1 d2, L a, L b, e0, e1, e2⟩
  | lamDF l l' _ _ _ _ _ i0 i1 i2 i3 i4 =>
    rintro ⟨a, b, h0, h1, h2, h3, h4⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 (s.snoc _)
    obtain ⟨d4, e4⟩ := i4 h4 (s.snoc _)
    exact ⟨.lamDF l l' d0 d1 d2 d3 d4, L a, L b, e0, e1, e2, e3, e4⟩
  | appDF l l' _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.appDF l l' d0 d1 d2 d3, L a, L b, e0, e1, e2, e3⟩
  | defeqDF l _ _ i0 i1 =>
    rintro ⟨a, h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.defeqDF l d0 d1, L a, e0, e1⟩
  | beta l l' _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.beta l l' d0 d1 d2 d3, L a, L b, e0, e1, e2, e3⟩
  | eta l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.eta l l' d0 d1 d2, L a, L b, e0, e1, e2⟩
  | proofIrrel _ _ _ i0 i1 i2 =>
    rintro ⟨a, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.proofIrrel d0 d1 d2, Nat.lt_of_lt_of_le a hN, e0, e1, e2⟩
  | zeta l l' _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.zeta l l' d0 d1 d2 d3, L a, L b, e0, e1, e2, e3⟩
  | eqDF l _ _ _ i0 i1 i2 =>
    rintro ⟨a, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.eqDF l d0 d1 d2, L a, e0, e1, e2⟩
  | reflDF l _ _ i0 i1 =>
    rintro ⟨a, h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.reflDF l d0 d1, L a, e0, e1⟩
  | eqRecDF l l' _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 =>
    rintro ⟨a, b, h0, h1, h2, h3, h4, h5⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 ((s.snoc _).snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 s
    obtain ⟨d4, e4⟩ := i4 h4 s
    obtain ⟨d5, e5⟩ := i5 h5 s
    exact ⟨.eqRecDF l l' d0 d1 d2 d3 d4 d5, L a, L b, e0, e1, e2, e3, e4, e5⟩
  | eqIota l l' _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 ((s.snoc _).snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.eqIota l l' d0 d1 d2 d3, L a, L b, e0, e1, e2, e3⟩
  | sigDF l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, c, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    exact ⟨.sigDF l l' d0 d1 d2, L a, L b, L c, e0, e1, e2⟩
  | pairDF l l' _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, c, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.pairDF l l' d0 d1 d2 d3, L a, L b, L c, e0, e1, e2, e3⟩
  | fstDF l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, c, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.fstDF l l' d0 d1 d2, L a, L b, L c, e0, e1, e2⟩
  | sndDF l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, c, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.sndDF l l' d0 d1 d2, L a, L b, L c, e0, e1, e2⟩
  | fstBeta l l' _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, c, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.fstBeta l l' d0 d1 d2 d3, L a, L b, L c, e0, e1, e2, e3⟩
  | sndBeta l l' _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, c, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.sndBeta l l' d0 d1 d2 d3, L a, L b, L c, e0, e1, e2, e3⟩
  | sigEta l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, c, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.sigEta l l' d0 d1 d2, L a, L b, L c, e0, e1, e2⟩
  | quotDF l _ _ i0 i1 =>
    rintro ⟨a, b, h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.quotDF l d0 d1, L a, L b, e0, e1⟩
  | quotMkDF l _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.quotMkDF l d0 d1 d2, L a, L b, e0, e1, e2⟩
  | quotSoundDF l _ _ _ _ _ i0 i1 i2 i3 i4 =>
    rintro ⟨a, b, h0, h1, h2, h3, h4⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    obtain ⟨d4, e4⟩ := i4 h4 s
    exact ⟨.quotSoundDF l d0 d1 d2 d3 d4, L a, L b, e0, e1, e2, e3, e4⟩
  | quotLiftDF l l' _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 =>
    rintro ⟨a, b, c, h0, h1, h2, h3, h4, h5⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    obtain ⟨d4, e4⟩ := i4 h4 s
    obtain ⟨d5, e5⟩ := i5 h5 s
    exact ⟨.quotLiftDF l l' d0 d1 d2 d3 d4 d5, L a, L b, L c, e0, e1, e2, e3, e4, e5⟩
  | quotIndDF l _ _ _ _ _ i0 i1 i2 i3 i4 =>
    rintro ⟨a, b, h0, h1, h2, h3, h4⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 s
    obtain ⟨d4, e4⟩ := i4 h4 s
    exact ⟨.quotIndDF l d0 d1 d2 d3 d4, L a, L b, e0, e1, e2, e3, e4⟩
  | quotLiftIota l l' _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 =>
    rintro ⟨a, b, c, h0, h1, h2, h3, h4, h5⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    obtain ⟨d3, e3⟩ := i3 h3 s
    obtain ⟨d4, e4⟩ := i4 h4 s
    obtain ⟨d5, e5⟩ := i5 h5 s
    exact ⟨.quotLiftIota l l' d0 d1 d2 d3 d4 d5, L a, L b, L c, e0, e1, e2, e3, e4, e5⟩
  | natDF => intro h Γ' s; exact ⟨.natDF, L h⟩
  | zeroDF => intro h Γ' s; exact ⟨.zeroDF, L h⟩
  | succDF _ i0 => rintro ⟨a, h0⟩ Γ' s; obtain ⟨d0, e0⟩ := i0 h0 s; exact ⟨.succDF d0, L a, e0⟩
  | recDF l _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 (s.snoc _)
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 ((s.snoc _).snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.recDF l d0 d1 d2 d3, L a, L b, e0, e1, e2, e3⟩
  | iotaZero l _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 (s.snoc _)
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 ((s.snoc _).snoc _)
    exact ⟨.iotaZero l d0 d1 d2, L a, L b, e0, e1, e2⟩
  | iotaSucc l _ _ _ _ i0 i1 i2 i3 =>
    rintro ⟨a, b, h0, h1, h2, h3⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 (s.snoc _)
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 ((s.snoc _).snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 s
    exact ⟨.iotaSucc l d0 d1 d2 d3, L a, L b, e0, e1, e2, e3⟩
  | sumDF l hl _ _ i0 i1 =>
    rintro ⟨a, h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.sumDF l hl d0 d1, L a, e0, e1⟩
  | inlDF l hl _ _ _ i0 i1 i2 =>
    rintro ⟨a, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.inlDF l hl d0 d1 d2, L a, e0, e1, e2⟩
  | inrDF l hl _ _ _ i0 i1 i2 =>
    rintro ⟨a, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.inrDF l hl d0 d1 d2, L a, e0, e1, e2⟩
  | sumRecDF l l' hl _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 =>
    rintro ⟨a, b, h0, h1, h2, h3, h4, h5⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 (s.snoc _)
    obtain ⟨d4, e4⟩ := i4 h4 (s.snoc _)
    obtain ⟨d5, e5⟩ := i5 h5 s
    exact ⟨.sumRecDF l l' hl d0 d1 d2 d3 d4 d5, L a, L b, e0, e1, e2, e3, e4, e5⟩
  | iotaInl l l' hl _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 =>
    rintro ⟨a, b, h0, h1, h2, h3, h4, h5⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 (s.snoc _)
    obtain ⟨d4, e4⟩ := i4 h4 (s.snoc _)
    obtain ⟨d5, e5⟩ := i5 h5 s
    exact ⟨.iotaInl l l' hl d0 d1 d2 d3 d4 d5, L a, L b, e0, e1, e2, e3, e4, e5⟩
  | iotaInr l l' hl _ _ _ _ _ _ i0 i1 i2 i3 i4 i5 =>
    rintro ⟨a, b, h0, h1, h2, h3, h4, h5⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 (s.snoc _)
    obtain ⟨d3, e3⟩ := i3 h3 (s.snoc _)
    obtain ⟨d4, e4⟩ := i4 h4 (s.snoc _)
    obtain ⟨d5, e5⟩ := i5 h5 s
    exact ⟨.iotaInr l l' hl d0 d1 d2 d3 d4 d5, L a, L b, e0, e1, e2, e3, e4, e5⟩
  | unitDF l hl => intro h Γ' s; exact ⟨.unitDF l hl, L h⟩
  | starDF l hl => intro h Γ' s; exact ⟨.starDF l hl, L h⟩
  | unitEta l hl _ i0 =>
    rintro ⟨a, h0⟩ Γ' s; obtain ⟨d0, e0⟩ := i0 h0 s; exact ⟨.unitEta l hl d0, L a, e0⟩
  | appAnn l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.appAnn l l' d0 d1 d2, L a, L b, e0, e1, e2⟩
  | lamAnn l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.lamAnn l l' d0 d1 d2, L a, L b, e0, e1, e2⟩
  | sumRecAnn l l' _ _ _ i0 i1 i2 =>
    rintro ⟨a, b, h0, h1, h2⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    obtain ⟨d2, e2⟩ := i2 h2 s
    exact ⟨.sumRecAnn l l' d0 d1 d2, L a, L b, e0, e1, e2⟩
  | annCoh x y z _ _ i0 i1 =>
    rintro ⟨h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.annCoh x y z d0 d1, e0, e1⟩
  | annCohSig x y z _ _ i0 i1 =>
    rintro ⟨h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.annCohSig x y z d0 d1, e0, e1⟩
  | annCohQ x y z _ _ i0 i1 =>
    rintro ⟨h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.annCohQ x y z d0 d1, e0, e1⟩
  | instDF _ _ i0 i1 =>
    rintro ⟨h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    exact ⟨.instDF d0 d1, e0, e1⟩
  | wkDF l dA _ i0 i1 =>
    rintro ⟨a, h0, h1⟩ Γ' s'
    obtain ⟨Γ₁, rfl, s⟩ := s'.inv (dA.lowPi_of_bounded h0).1.true
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 s
    exact ⟨.wkDF l d0 d1, L a, e0, e1⟩
  | ctxConv l dA _ i0 i1 =>
    rintro ⟨a, h0, h1⟩ Γ' s'
    obtain ⟨Γ₁, rfl, s⟩ := s'.inv (dA.lowPi_of_bounded h0).2.1.true
    obtain ⟨d0, e0⟩ := i0 h0 s
    obtain ⟨d1, e1⟩ := i1 h1 (s.snoc _)
    exact ⟨.ctxConv l d0 d1, L a, e0, e1⟩
  | substDF σ _ _ i0 i1 =>
    rintro ⟨h0, h1⟩ Γ' s
    obtain ⟨d0, e0⟩ := exists_forall_fin fun i => i0 i (h0 i) s
    obtain ⟨d1, e1⟩ := i1 h1 (SameUsable.refl _)
    exact ⟨.substDF σ d0 d1, e0, e1⟩

end TypeTheory
