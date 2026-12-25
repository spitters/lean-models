/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullWithin
import Constructive.TypeTheory.Shape

/-!
# A bounded derivation is within a model with one universe fewer

`Der.Bounded N d` bounds every level `l` that a rule of the derivation `d` writes by `l + 2 < N`. `Der.Within N d`
names what `d` asks of a full model with `N` universes. This file relates them, by three inductions on the derivation
(no model is used):

* `Der.Bounded.subject`: a subject of a bounded derivation that is a sort `Sort l` has `l + 2 < N`
  (`Der.Bounded.subject_sort` is the same statement with a disjunction);
* `Der.Bounded.type`: the type of a bounded derivation, when it is a sort `Sort l`, has `l + 1 < N`
  (`Der.Bounded.type_sort`);
* `Der.Bounded.within`: **a derivation bounded by `N` is within `N - 1` universes**.

The sorts in question are tracked through substitution by the inversion lemmas of `Constructive.TypeTheory.Shape`:
a substitution instance is a sort only when the term is that sort, or a variable whose image is that sort. The image
is then a subject of a bounded premise.

All statements are free of axioms.
-/

set_option autoImplicit false

namespace TypeTheory

/-- The term, when it is a sort `Sort l`, has `l + k < N`. -/
@[reducible] def Tm.Below (k N : Nat) {n : Nat} (e : Tm n) : Prop := ∀ l, e = .sort l → l + k < N

namespace Tm.Below

variable {k N n m : Nat}

/-- A sort of a level `l` with `l + k < N`. -/
theorem sort {l : Nat} (h : l + k < N) : (Tm.sort l : Tm n).Below k N := fun _ e => by
  cases e
  exact h

/-- From the bound `l + 2 < N` to the bound `l + 1 < N`. -/
theorem weaken {e : Tm n} (h : e.Below 2 N) : e.Below 1 N := fun l e => Nat.lt_of_succ_lt (h l e)

/-- A renaming of a term is a sort only when the term is. -/
theorem ren {r : Fin n → Fin m} {x : Tm n} (h : x.Below k N) : (x.ren r).Below k N :=
  fun l e => h l (Shape.ren_eq_sort e)

/-- A substitution instance is a sort only when the term is, or when the image of a variable is. -/
theorem subst {σ : Fin n → Tm m} {x : Tm n} (h : x.Below k N) (hσ : ∀ i, (σ i).Below k N) :
    (x.subst σ).Below k N := fun l e =>
  match Shape.subst_eq_sort e with
  | .inl e' => h l e'
  | .inr ⟨i, _, e'⟩ => hσ i l e'

/-- An instance of the innermost variable is a sort only when the term or the argument is. -/
theorem inst {b : Tm (n + 1)} {a : Tm n} (hb : b.Below k N) (ha : a.Below k N) : (b.inst a).Below k N :=
  fun l e =>
  match Shape.inst_eq_sort e with
  | .inl e' => hb l e'
  | .inr ⟨_, e'⟩ => ha l e'

/-- An instance of the two innermost variables is a sort only when the term or an argument is. -/
theorem inst2 {x : Tm (n + 2)} {a b : Tm n} (hx : x.Below k N) (ha : a.Below k N) (hb : b.Below k N) :
    (x.inst2 a b).Below k N := fun l e =>
  match Shape.inst2_eq_sort e with
  | .inl e' => hx l e'
  | .inr (.inl e') => ha l e'
  | .inr (.inr e') => hb l e'

end Tm.Below

/-- A property of both branches of a conditional holds of the conditional. -/
private theorem ite_pred {P : Nat → Prop} {c : Prop} [d : Decidable c] {x y : Nat} (hx : P x) (hy : P y) :
    P (if c then x else y) := by
  cases d with
  | isTrue _ => exact hx
  | isFalse _ => exact hy

/-- A property of two numbers holds of their maximum. -/
private theorem natMax_pred {P : Nat → Prop} {a b : Nat} (ha : P a) (hb : P b) : P (Nat.max a b) :=
  ite_pred (P := P) (c := a ≤ b) hb ha

/-- A property of two numbers holds of their maximum. -/
private theorem max_pred {P : Nat → Prop} {a b : Nat} (ha : P a) (hb : P b) : P (max a b) :=
  ite_pred (P := P) (c := a ≤ b) hb ha

/-- The level of a `Π`-type of two bounded levels. -/
private theorem imax_lt {N l₁ l₂ : Nat} (h₁ : l₁ + 2 < N) (h₂ : l₂ + 2 < N) : TypeTheory.imax l₁ l₂ + 1 < N :=
  ite_pred (P := fun m => m + 1 < N) (c := l₂ = 0)
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le (l₁ + 1))) h₁)
    (natMax_pred (P := fun m => m + 1 < N) (Nat.lt_of_succ_lt h₁) (Nat.lt_of_succ_lt h₂))

/-- The level of a `Σ`-type of two bounded levels. -/
private theorem sigMax_lt {N l₁ l₂ : Nat} (h₁ : l₁ + 2 < N) (h₂ : l₂ + 2 < N) (h : 1 + 2 < N) :
    max 1 (max l₁ l₂) + 1 < N :=
  max_pred (P := fun m => m + 1 < N) (Nat.lt_of_succ_lt h)
    (max_pred (P := fun m => m + 1 < N) (Nat.lt_of_succ_lt h₁) (Nat.lt_of_succ_lt h₂))

/-- `l + 1 < N` gives `l < N - 1`. -/
private theorem lt_pred_of_succ_lt {l N : Nat} (h : l + 1 < N) : l < N - 1 := by
  cases N with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k => exact Nat.lt_of_succ_lt_succ h

/-- `l + 2 < N` gives `0 < N - 1`. -/
private theorem pos_pred_of_lt {l N : Nat} (h : l + 2 < N) : 0 < N - 1 :=
  lt_pred_of_succ_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le (l + 1))) h)

/-- The term is a former that is not a sort. -/
local macro "ns" : term => `(fun _ e => nomatch e)

/-- **The subjects of a bounded derivation**: a side that is a sort `Sort l` has `l + 2 < N`. -/
theorem Der.Bounded.subject {N : Nat} : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} →
    (d : Der Γ e₁ e₂ t) → d.Bounded N → e₁.Below 2 N ∧ e₂.Below 2 N
  | _, _, _, _, _, .var _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .symm d, h => ⟨(subject d h).2, (subject d h).1⟩
  | _, _, _, _, _, .trans d₁ d₂, h => ⟨(subject d₁ h.1).1, (subject d₂ h.2).2⟩
  | _, _, _, _, _, .sortDF _, h => ⟨.sort h, .sort h⟩
  | _, _, _, _, _, .piDF _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .lamDF _ _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .appDF _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .defeqDF _ _ d, h => subject d h.2.2
  | _, _, _, _, _, .beta _ _ _ _ db da, h =>
      ⟨ns, .inst (subject db h.2.2.2.2.1).1 (subject da h.2.2.2.2.2).1⟩
  | _, _, _, _, _, .eta _ _ _ _ df, h => ⟨ns, (subject df h.2.2.2.2).1⟩
  | _, _, _, _, _, .proofIrrel _ d₁ d₂, h => ⟨(subject d₁ h.2.2.1).1, (subject d₂ h.2.2.2).1⟩
  | _, _, _, _, _, .zeta _ _ _ _ _ db, h => ⟨ns, (subject db h.2.2.2.2.2).1⟩
  | _, _, _, _, _, .eqDF _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .reflDF _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .eqRecDF _ _ _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .eqIota _ _ _ _ _ dr, h => ⟨ns, (subject dr h.2.2.2.2.2).1⟩
  | _, _, _, _, _, .sigDF _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .pairDF _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .fstDF _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .sndDF _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .fstBeta _ _ _ _ da _, h => ⟨ns, (subject da h.2.2.2.2.2.1).1⟩
  | _, _, _, _, _, .sndBeta _ _ _ _ _ db, h => ⟨ns, (subject db h.2.2.2.2.2.2).1⟩
  | _, _, _, _, _, .sigEta _ _ _ _ dp, h => ⟨ns, (subject dp h.2.2.2.2.2).1⟩
  | _, _, _, _, _, .quotDF _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .quotMkDF _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .quotSoundDF _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .quotLiftDF _ _ _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .quotIndDF _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .quotLiftIota _ _ _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .natDF, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .zeroDF, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .succDF _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .recDF _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .iotaZero _ _ dz _, h => ⟨ns, (subject dz h.2.2.2.1).1⟩
  | _, _, _, _, _, .iotaSucc _ _ _ ds de, h =>
      ⟨ns, .inst2 (subject ds h.2.2.2.2.1).1 (subject de h.2.2.2.2.2).1 ns⟩
  | _, _, _, _, _, .sumDF _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .inlDF _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .inrDF _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .sumRecDF _ _ _ _ _ _ _ _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .iotaInl _ _ _ _ _ _ dc₁ _ da, h =>
      ⟨ns, .inst (subject dc₁ h.2.2.2.2.2.1).1 (subject da h.2.2.2.2.2.2.2).1⟩
  | _, _, _, _, _, .iotaInr _ _ _ _ _ _ _ dc₂ db, h =>
      ⟨ns, .inst (subject dc₂ h.2.2.2.2.2.2.1).1 (subject db h.2.2.2.2.2.2.2).1⟩
  | _, _, _, _, _, .unitDF _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .starDF _ _, _ => ⟨ns, ns⟩
  | _, _, _, _, _, .unitEta _ _ d, h => ⟨(subject d h.2).1, ns⟩
  | _, _, _, _, _, .appAnn _ _ _ _ d, h => ⟨(subject d h.2.2.2.2).1, ns⟩
  | _, _, _, _, _, .lamAnn _ _ _ _ d, h => ⟨(subject d h.2.2.2.2).1, ns⟩
  | _, _, _, _, _, .sumRecAnn _ _ _ _ d, h => ⟨(subject d h.2.2.2.2).1, ns⟩
  | _, _, _, _, _, .annCoh _ _ _ dx dy, h => ⟨(subject dx h.1).1, (subject dy h.2).1⟩
  | _, _, _, _, _, .annCohSig _ _ _ dx dy, h => ⟨(subject dx h.1).1, (subject dy h.2).1⟩
  | _, _, _, _, _, .annCohQ _ _ _ dx dy, h => ⟨(subject dx h.1).1, (subject dy h.2).1⟩
  | _, _, _, _, _, .wkDF _ _ d, h => ⟨.ren (subject d h.2.2).1, .ren (subject d h.2.2).2⟩
  | _, _, _, _, _, .instDF da d, h =>
      ⟨.inst (subject d h.2).1 (subject da h.1).1, .inst (subject d h.2).2 (subject da h.1).1⟩
  | _, _, _, _, _, .ctxConv _ _ d, h => subject d h.2.2
  | _, _, _, _, _, .substDF _ dσ d, h =>
      ⟨.subst (subject d h.2).1 (fun i => (subject (dσ i) (h.1 i)).1),
        .subst (subject d h.2).2 (fun i => (subject (dσ i) (h.1 i)).1)⟩

/-- **The type of a bounded derivation**, when it is a sort `Sort l`, has `l + 1 < N`. -/
theorem Der.Bounded.type {N : Nat} : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} →
    (d : Der Γ e₁ e₂ t) → d.Bounded N → t.Below 1 N
  | _, _, _, _, _, .var _ _ d, h => .weaken (subject d h.2).1
  | _, _, _, _, _, .symm d, h => type d h
  | _, _, _, _, _, .trans d₁ _, h => type d₁ h.1
  | _, _, _, _, _, .sortDF _, h => .sort h
  | _, _, _, _, _, .piDF _ _ _ _ _, h => .sort (imax_lt h.1 h.2.1)
  | _, _, _, _, _, .lamDF _ _ _ _ _ _ _, _ => ns
  | _, _, _, _, _, .appDF _ _ _ dB _ da, h =>
      .weaken (.inst (subject dB h.2.2.2.1).1 (subject da h.2.2.2.2.2).1)
  | _, _, _, _, _, .defeqDF _ dt _, h => .weaken (subject dt h.2.1).2
  | _, _, _, _, _, .beta _ _ _ dB _ da, h =>
      .weaken (.inst (subject dB h.2.2.2.1).1 (subject da h.2.2.2.2.2).1)
  | _, _, _, _, _, .eta _ _ _ _ _, _ => ns
  | _, _, _, _, _, .proofIrrel dp _ _, h => .weaken (subject dp h.2.1).1
  | _, _, _, _, _, .zeta _ _ _ _ dr _, h => .weaken (subject dr h.2.2.2.2.1).1
  | _, _, _, _, _, .eqDF l _ _ _, h =>
      .sort (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le (l + 1))) h.1)
  | _, _, _, _, _, .reflDF _ _ _, _ => ns
  | _, _, _, _, _, .eqRecDF _ _ _ _ dC _ db dp, h =>
      .weaken (.inst2 (subject dC h.2.2.2.2.1).1 (subject db h.2.2.2.2.2.2.1).1 (subject dp h.2.2.2.2.2.2.2).1)
  | _, _, _, _, _, .eqIota _ _ _ da dC _, h =>
      .weaken (.inst2 (subject dC h.2.2.2.2.1).1 (subject da h.2.2.2.1).1 ns)
  | _, _, _, _, _, .sigDF _ _ _ _ _, h => .sort (sigMax_lt h.1 h.2.1 h.2.2.1)
  | _, _, _, _, _, .pairDF _ _ _ _ _ _, _ => ns
  | _, _, _, _, _, .fstDF _ _ dA _ _, h => .weaken (subject dA h.2.2.2.1).1
  | _, _, _, _, _, .sndDF _ _ _ dB _, h => .weaken (.inst (subject dB h.2.2.2.2.1).1 ns)
  | _, _, _, _, _, .fstBeta _ _ dA _ _ _, h => .weaken (subject dA h.2.2.2.1).1
  | _, _, _, _, _, .sndBeta _ _ _ dB da _, h =>
      .weaken (.inst (subject dB h.2.2.2.2.1).1 (subject da h.2.2.2.2.2.1).1)
  | _, _, _, _, _, .sigEta _ _ _ _ _, _ => ns
  | _, _, _, _, _, .quotDF _ _ _, h => .sort (Nat.lt_of_succ_lt h.1)
  | _, _, _, _, _, .quotMkDF _ _ _ _, _ => ns
  | _, _, _, _, _, .quotSoundDF _ _ _ _ _ _, _ => ns
  | _, _, _, _, _, .quotLiftDF _ _ _ _ dB _ _ _, h => .weaken (subject dB h.2.2.2.2.2.1).1
  | _, _, _, _, _, .quotIndDF _ _ _ dβ _ dq, h =>
      .weaken (.inst (subject dβ h.2.2.2.2.1).1 (subject dq h.2.2.2.2.2.2).1)
  | _, _, _, _, _, .quotLiftIota _ _ _ _ dB _ _ _, h => .weaken (subject dB h.2.2.2.2.2.1).1
  | _, _, _, _, _, .natDF, h => .sort (Nat.lt_of_succ_lt h)
  | _, _, _, _, _, .zeroDF, _ => ns
  | _, _, _, _, _, .succDF _, _ => ns
  | _, _, _, _, _, .recDF _ dC _ _ de, h =>
      .weaken (.inst (subject dC h.2.2.1).1 (subject de h.2.2.2.2.2).1)
  | _, _, _, _, _, .iotaZero _ dC _ _, h => .weaken (.inst (subject dC h.2.2.1).1 ns)
  | _, _, _, _, _, .iotaSucc _ dC _ _ _, h => .weaken (.inst (subject dC h.2.2.1).1 ns)
  | _, _, _, _, _, .sumDF _ _ _ _, h => .sort (Nat.lt_of_succ_lt h.1)
  | _, _, _, _, _, .inlDF _ _ _ _ _, _ => ns
  | _, _, _, _, _, .inrDF _ _ _ _ _, _ => ns
  | _, _, _, _, _, .sumRecDF _ _ _ _ _ dC _ _ de, h =>
      .weaken (.inst (subject dC h.2.2.2.2.1).1 (subject de h.2.2.2.2.2.2.2).1)
  | _, _, _, _, _, .iotaInl _ _ _ _ _ dC _ _ _, h => .weaken (.inst (subject dC h.2.2.2.2.1).1 ns)
  | _, _, _, _, _, .iotaInr _ _ _ _ _ dC _ _ _, h => .weaken (.inst (subject dC h.2.2.2.2.1).1 ns)
  | _, _, _, _, _, .unitDF _ _, h => .sort (Nat.lt_of_succ_lt h)
  | _, _, _, _, _, .starDF _ _, _ => ns
  | _, _, _, _, _, .unitEta _ _ _, _ => ns
  | _, _, _, _, _, .appAnn _ _ _ _ d, h => type d h.2.2.2.2
  | _, _, _, _, _, .lamAnn _ _ _ _ d, h => type d h.2.2.2.2
  | _, _, _, _, _, .sumRecAnn _ _ _ _ d, h => type d h.2.2.2.2
  | _, _, _, _, _, .annCoh _ _ _ dx _, h => type dx h.1
  | _, _, _, _, _, .annCohSig _ _ _ dx _, h => type dx h.1
  | _, _, _, _, _, .annCohQ _ _ _ dx _, h => type dx h.1
  | _, _, _, _, _, .wkDF _ _ d, h => .ren (type d h.2.2)
  | _, _, _, _, _, .instDF da d, h => .inst (type d h.2) (.weaken (subject da h.1).1)
  | _, _, _, _, _, .ctxConv _ _ d, h => type d h.2.2
  | _, _, _, _, _, .substDF _ dσ d, h =>
      .subst (type d h.2) (fun i => .weaken (subject (dσ i) (h.1 i)).1)

/-- The subject lemma with a disjunction: a side of a bounded derivation that is `Sort l` has `l + 2 < N`. -/
theorem Der.Bounded.subject_sort {N n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (h : d.Bounded N)
    {l : Nat} (he : e₁ = .sort l ∨ e₂ = .sort l) : l + 2 < N :=
  he.elim ((Der.Bounded.subject d h).1 l) ((Der.Bounded.subject d h).2 l)

/-- The type lemma: the type `Sort l` of a bounded derivation has `l + 1 < N`. -/
theorem Der.Bounded.type_sort {N n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (h : d.Bounded N)
    {l : Nat} (ht : t = .sort l) : l + 1 < N :=
  Der.Bounded.type d h l ht

/-- **The bridge**: a derivation bounded by `N` is within a model with `N - 1` universes. -/
theorem Der.Bounded.within {N : Nat} : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} →
    (d : Der Γ e₁ e₂ t) → d.Bounded N → d.Within (N - 1)
  | _, _, _, _, _, .var _ _ d, h => within d h.2
  | _, _, _, _, _, .symm d, h => within d h
  | _, _, _, _, _, .trans d₁ d₂, h => ⟨within d₁ h.1, within d₂ h.2⟩
  | _, _, _, _, _, .sortDF _, h => lt_pred_of_succ_lt (Nat.lt_of_succ_lt h)
  | _, _, _, _, _, .piDF _ _ dA dB₁ dB₂, h => ⟨within dA h.2.2.1, within dB₁ h.2.2.2.1, within dB₂ h.2.2.2.2⟩
  | _, _, _, _, _, .lamDF _ _ dA dB₁ dB₂ db₁ db₂, h =>
      ⟨within dA h.2.2.1, within dB₁ h.2.2.2.1, within dB₂ h.2.2.2.2.1, within db₁ h.2.2.2.2.2.1,
        within db₂ h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .appDF _ _ dA dB df da, h =>
      ⟨within dA h.2.2.1, within dB h.2.2.2.1, within df h.2.2.2.2.1, within da h.2.2.2.2.2⟩
  | _, _, _, _, _, .defeqDF _ dt d, h => ⟨within dt h.2.1, within d h.2.2⟩
  | _, _, _, _, _, .beta _ _ dA dB db da, h =>
      ⟨within dA h.2.2.1, within dB h.2.2.2.1, within db h.2.2.2.2.1, within da h.2.2.2.2.2⟩
  | _, _, _, _, _, .eta _ _ dA dB df, h => ⟨within dA h.2.2.1, within dB h.2.2.2.1, within df h.2.2.2.2⟩
  | _, _, _, _, _, .proofIrrel dp d₁ d₂, h => ⟨within dp h.2.1, within d₁ h.2.2.1, within d₂ h.2.2.2⟩
  | _, _, _, _, _, .zeta _ _ dA dv dr db, h =>
      ⟨within dA h.2.2.1, within dv h.2.2.2.1, within dr h.2.2.2.2.1, within db h.2.2.2.2.2⟩
  | _, _, _, _, _, .eqDF _ dA da db, h => ⟨within dA h.2.1, within da h.2.2.1, within db h.2.2.2⟩
  | _, _, _, _, _, .reflDF _ dA da, h => ⟨within dA h.2.1, within da h.2.2⟩
  | _, _, _, _, _, .eqRecDF _ _ dA da dC dr db dp, h =>
      ⟨within dA h.2.2.1, within da h.2.2.2.1, within dC h.2.2.2.2.1, within dr h.2.2.2.2.2.1,
        within db h.2.2.2.2.2.2.1, within dp h.2.2.2.2.2.2.2⟩
  | _, _, _, _, _, .eqIota _ _ dA da dC dr, h =>
      ⟨within dA h.2.2.1, within da h.2.2.2.1, within dC h.2.2.2.2.1, within dr h.2.2.2.2.2⟩
  | _, _, _, _, _, .sigDF _ _ dA dB₁ dB₂, h =>
      ⟨within dA h.2.2.2.1, within dB₁ h.2.2.2.2.1, within dB₂ h.2.2.2.2.2⟩
  | _, _, _, _, _, .pairDF _ _ dA dB da db, h =>
      ⟨within dA h.2.2.2.1, within dB h.2.2.2.2.1, within da h.2.2.2.2.2.1, within db h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .fstDF _ _ dA dB dp, h =>
      ⟨within dA h.2.2.2.1, within dB h.2.2.2.2.1, within dp h.2.2.2.2.2⟩
  | _, _, _, _, _, .sndDF _ _ dA dB dp, h =>
      ⟨within dA h.2.2.2.1, within dB h.2.2.2.2.1, within dp h.2.2.2.2.2⟩
  | _, _, _, _, _, .fstBeta _ _ dA dB da db, h =>
      ⟨within dA h.2.2.2.1, within dB h.2.2.2.2.1, within da h.2.2.2.2.2.1, within db h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .sndBeta _ _ dA dB da db, h =>
      ⟨within dA h.2.2.2.1, within dB h.2.2.2.2.1, within da h.2.2.2.2.2.1, within db h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .sigEta _ _ dA dB dp, h =>
      ⟨within dA h.2.2.2.1, within dB h.2.2.2.2.1, within dp h.2.2.2.2.2⟩
  | _, _, _, _, _, .quotDF _ dA dr, h => ⟨pos_pred_of_lt h.2.1, within dA h.2.2.1, within dr h.2.2.2⟩
  | _, _, _, _, _, .quotMkDF _ dA dr da, h =>
      ⟨pos_pred_of_lt h.2.1, within dA h.2.2.1, within dr h.2.2.2.1, within da h.2.2.2.2⟩
  | _, _, _, _, _, .quotSoundDF _ dA dr da db dp, h =>
      ⟨pos_pred_of_lt h.2.1, within dA h.2.2.1, within dr h.2.2.2.1, within da h.2.2.2.2.1,
        within db h.2.2.2.2.2.1, within dp h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .quotLiftDF _ _ dA dr dB df dh dq, h =>
      ⟨pos_pred_of_lt h.2.1, within dA h.2.2.2.1, within dr h.2.2.2.2.1, within dB h.2.2.2.2.2.1,
        within df h.2.2.2.2.2.2.1, within dh h.2.2.2.2.2.2.2.1, within dq h.2.2.2.2.2.2.2.2⟩
  | _, _, _, _, _, .quotIndDF _ dA dr dβ dh dq, h =>
      ⟨pos_pred_of_lt h.2.1, within dA h.2.2.1, within dr h.2.2.2.1, within dβ h.2.2.2.2.1,
        within dh h.2.2.2.2.2.1, within dq h.2.2.2.2.2.2⟩
  | _, _, _, _, _, .quotLiftIota _ _ dA dr dB df dh da, h =>
      ⟨pos_pred_of_lt h.2.1, within dA h.2.2.2.1, within dr h.2.2.2.2.1, within dB h.2.2.2.2.2.1,
        within df h.2.2.2.2.2.2.1, within dh h.2.2.2.2.2.2.2.1, within da h.2.2.2.2.2.2.2.2⟩
  | _, _, _, _, _, .natDF, _ => trivial
  | _, _, _, _, _, .zeroDF, _ => trivial
  | _, _, _, _, _, .succDF d, h => within d h.2
  | _, _, _, _, _, .recDF _ dC dz ds de, h =>
      ⟨within dC h.2.2.1, within dz h.2.2.2.1, within ds h.2.2.2.2.1, within de h.2.2.2.2.2⟩
  | _, _, _, _, _, .iotaZero _ dC dz ds, h => ⟨within dC h.2.2.1, within dz h.2.2.2.1, within ds h.2.2.2.2⟩
  | _, _, _, _, _, .iotaSucc _ dC dz ds de, h =>
      ⟨within dC h.2.2.1, within dz h.2.2.2.1, within ds h.2.2.2.2.1, within de h.2.2.2.2.2⟩
  | _, _, _, _, _, .sumDF _ _ dA dB, h => ⟨within dA h.2.1, within dB h.2.2⟩
  | _, _, _, _, _, .inlDF _ _ dA dB da, h => ⟨within dA h.2.1, within dB h.2.2.1, within da h.2.2.2⟩
  | _, _, _, _, _, .inrDF _ _ dA dB db, h => ⟨within dA h.2.1, within dB h.2.2.1, within db h.2.2.2⟩
  | _, _, _, _, _, .sumRecDF _ _ _ dA dB dC dc₁ dc₂ de, h =>
      ⟨within dA h.2.2.1, within dB h.2.2.2.1, within dC h.2.2.2.2.1, within dc₁ h.2.2.2.2.2.1,
        within dc₂ h.2.2.2.2.2.2.1, within de h.2.2.2.2.2.2.2⟩
  | _, _, _, _, _, .iotaInl _ _ _ dA dB dC dc₁ dc₂ da, h =>
      ⟨within dA h.2.2.1, within dB h.2.2.2.1, within dC h.2.2.2.2.1, within dc₁ h.2.2.2.2.2.1,
        within dc₂ h.2.2.2.2.2.2.1, within da h.2.2.2.2.2.2.2⟩
  | _, _, _, _, _, .iotaInr _ _ _ dA dB dC dc₁ dc₂ db, h =>
      ⟨within dA h.2.2.1, within dB h.2.2.2.1, within dC h.2.2.2.2.1, within dc₁ h.2.2.2.2.2.1,
        within dc₂ h.2.2.2.2.2.2.1, within db h.2.2.2.2.2.2.2⟩
  | _, _, _, _, _, .unitDF _ _, _ => trivial
  | _, _, _, _, _, .starDF _ _, _ => trivial
  | _, _, _, _, _, .unitEta _ _ d, h => within d h.2
  | _, _, _, _, _, .appAnn _ _ dA dB d, h => ⟨within dA h.2.2.1, within dB h.2.2.2.1, within d h.2.2.2.2⟩
  | _, _, _, _, _, .lamAnn _ _ dA dB d, h => ⟨within dA h.2.2.1, within dB h.2.2.2.1, within d h.2.2.2.2⟩
  | _, _, _, _, _, .sumRecAnn _ _ dA dB d, h => ⟨within dA h.2.2.1, within dB h.2.2.2.1, within d h.2.2.2.2⟩
  | _, _, _, _, _, .annCoh _ _ _ dx dy, h => ⟨within dx h.1, within dy h.2⟩
  | _, _, _, _, _, .annCohSig _ _ _ dx dy, h => ⟨within dx h.1, within dy h.2⟩
  | _, _, _, _, _, .annCohQ _ _ _ dx dy, h => ⟨within dx h.1, within dy h.2⟩
  | _, _, _, _, _, .wkDF _ dA d, h => ⟨within dA h.2.1, within d h.2.2⟩
  | _, _, _, _, _, .instDF da d, h =>
      ⟨fun l e => lt_pred_of_succ_lt (Der.Bounded.type da h.1 l e), within da h.1, within d h.2⟩
  | _, _, _, _, _, .ctxConv _ dA d, h => ⟨within dA h.2.1, within d h.2.2⟩
  | _, _, _, _, _, .substDF _ dσ d, h =>
      ⟨fun i l e => lt_pred_of_succ_lt (Der.Bounded.type (dσ i) (h.1 i) l e), fun i => within (dσ i) (h.1 i),
        within d h.2⟩

/-- info: 'TypeTheory.Der.Bounded.subject' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.Bounded.subject

/-- info: 'TypeTheory.Der.Bounded.type' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.Bounded.type

/-- info: 'TypeTheory.Der.Bounded.subject_sort' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.Bounded.subject_sort

/-- info: 'TypeTheory.Der.Bounded.type_sort' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.Bounded.type_sort

/-- info: 'TypeTheory.Der.Bounded.within' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.Bounded.within

end TypeTheory
