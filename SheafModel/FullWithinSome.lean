/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import SheafModel.FullWithin

/-!
# The number of universes of a derivation

Every condition of `Der.Within N d` holds from some `N` on: `l < N` for a sort `Sort l`, `0 < N` for a quotient. So a
derivation has a least number of universes.

* `Der.universes d`: this number, by recursion on the derivation.
* `Der.within_iff`: `d` is within `N` universes exactly when `d.universes ≤ N`.
* `Der.within_some`: **every derivation is within some number of universes**.
-/

set_option autoImplicit false

namespace TypeTheory

/-- A statement about a number that holds from a least number on. -/
structure Least (P : Nat → Prop) : Type where
  /-- The least number. -/
  num : Nat
  /-- The statement holds exactly from this number on. -/
  iff : ∀ N : Nat, P N ↔ num ≤ N

namespace Least

/-- A property of both branches of a conditional, each under its condition. -/
private theorem ite_case {P : Nat → Prop} {c : Prop} [d : Decidable c] {x y : Nat} (hx : c → P x) (hy : ¬ c → P y) :
    P (if c then x else y) := by
  cases d with
  | isTrue h => exact hx h
  | isFalse h => exact hy h

/-- A maximum is at most `N` when both numbers are. -/
theorem max_le_iff (a b N : Nat) : max a b ≤ N ↔ a ≤ N ∧ b ≤ N :=
  ite_case (P := fun m => m ≤ N ↔ a ≤ N ∧ b ≤ N) (c := a ≤ b)
    (fun h => ⟨fun k => ⟨Nat.le_trans h k, k⟩, fun k => k.2⟩)
    (fun h => ⟨fun k => ⟨k, Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_le h)) k⟩, fun k => k.1⟩)

/-- A conjunction: from the maximum of the two numbers on. -/
def and {P Q : Nat → Prop} (hP : Least P) (hQ : Least Q) : Least (fun N => P N ∧ Q N) :=
  ⟨max hP.num hQ.num, fun N =>
    ⟨fun h => (max_le_iff _ _ N).2 ⟨(hP.iff N).1 h.1, (hQ.iff N).1 h.2⟩,
      fun h => ⟨(hP.iff N).2 ((max_le_iff _ _ N).1 h).1, (hQ.iff N).2 ((max_le_iff _ _ N).1 h).2⟩⟩⟩

/-- The true statement: from `0` on. -/
def true : Least (fun _ => True) := ⟨0, fun N => ⟨fun _ => Nat.zero_le N, fun _ => trivial⟩⟩

/-- `l < N` holds from `l + 1` on. -/
def lt (l : Nat) : Least (fun N => l < N) := ⟨l + 1, fun _ => Iff.rfl⟩

/-- A term is a sort of a level below `N`, or not a sort: from `l + 1` on for the sort `Sort l`, else from `0` on. -/
def sort {n : Nat} (A : Tm n) : Least (fun N => ∀ l, A = .sort l → l < N) := by
  cases A
  case sort l => exact ⟨l + 1, fun N => ⟨fun h => h l rfl, fun h l' e => by cases e; exact h⟩⟩
  all_goals exact ⟨0, fun N => ⟨fun _ => Nat.zero_le N, fun _ _ e => nomatch e⟩⟩

/-- A statement about all elements of `Fin n`: from the maximum of the numbers on. -/
def forallFin : {n : Nat} → {P : Fin n → Nat → Prop} → (∀ i, Least (P i)) → Least (fun N => ∀ i, P i N)
  | 0, _, _ => ⟨0, fun N => ⟨fun _ => Nat.zero_le N, fun _ i => i.elim0⟩⟩
  | n + 1, P, H =>
    let r : Least (fun N => ∀ i : Fin n, P i.succ N) := forallFin (fun i => H i.succ)
    ⟨max (H ⟨0, Nat.succ_pos n⟩).num r.num, fun N =>
      ⟨fun h => (max_le_iff _ _ N).2 ⟨((H _).iff N).1 (h _), (r.iff N).1 (fun i => h i.succ)⟩,
        fun h i => by
          cases i with
          | mk k hk =>
            cases k with
            | zero => exact ((H ⟨0, hk⟩).iff N).2 ((max_le_iff _ _ N).1 h).1
            | succ k => exact (r.iff N).2 ((max_le_iff _ _ N).1 h).2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩⟩

end Least

@[inherit_doc] local infixr:35 " ⊓ " => Least.and

/-- The least number of universes that a derivation is within. -/
def Der.withinLeast : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} → (d : Der Γ e₁ e₂ t) →
    Least (fun N => d.Within N)
  | _, _, _, _, _, .var _ _ d => d.withinLeast
  | _, _, _, _, _, .symm d => d.withinLeast
  | _, _, _, _, _, .trans d₁ d₂ => d₁.withinLeast ⊓ d₂.withinLeast
  | _, _, _, _, _, .sortDF l => .lt l
  | _, _, _, _, _, .piDF _ _ dA dB₁ dB₂ => dA.withinLeast ⊓ dB₁.withinLeast ⊓ dB₂.withinLeast
  | _, _, _, _, _, .lamDF _ _ dA dB₁ dB₂ db₁ db₂ =>
      dA.withinLeast ⊓ dB₁.withinLeast ⊓ dB₂.withinLeast ⊓ db₁.withinLeast ⊓ db₂.withinLeast
  | _, _, _, _, _, .appDF _ _ dA dB df da => dA.withinLeast ⊓ dB.withinLeast ⊓ df.withinLeast ⊓ da.withinLeast
  | _, _, _, _, _, .defeqDF _ dt d => dt.withinLeast ⊓ d.withinLeast
  | _, _, _, _, _, .beta _ _ dA dB db da => dA.withinLeast ⊓ dB.withinLeast ⊓ db.withinLeast ⊓ da.withinLeast
  | _, _, _, _, _, .eta _ _ dA dB df => dA.withinLeast ⊓ dB.withinLeast ⊓ df.withinLeast
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ => dp.withinLeast ⊓ d₁.withinLeast ⊓ d₂.withinLeast
  | _, _, _, _, _, .zeta _ _ dA dv dr db => dA.withinLeast ⊓ dv.withinLeast ⊓ dr.withinLeast ⊓ db.withinLeast
  | _, _, _, _, _, .eqDF _ dA da db => dA.withinLeast ⊓ da.withinLeast ⊓ db.withinLeast
  | _, _, _, _, _, .reflDF _ dA da => dA.withinLeast ⊓ da.withinLeast
  | _, _, _, _, _, .eqRecDF _ _ dA da dC dr db dp =>
      dA.withinLeast ⊓ da.withinLeast ⊓ dC.withinLeast ⊓ dr.withinLeast ⊓ db.withinLeast ⊓ dp.withinLeast
  | _, _, _, _, _, .eqIota _ _ dA da dC dr => dA.withinLeast ⊓ da.withinLeast ⊓ dC.withinLeast ⊓ dr.withinLeast
  | _, _, _, _, _, .sigDF _ _ dA dB₁ dB₂ => dA.withinLeast ⊓ dB₁.withinLeast ⊓ dB₂.withinLeast
  | _, _, _, _, _, .pairDF _ _ dA dB da db => dA.withinLeast ⊓ dB.withinLeast ⊓ da.withinLeast ⊓ db.withinLeast
  | _, _, _, _, _, .fstDF _ _ dA dB dp => dA.withinLeast ⊓ dB.withinLeast ⊓ dp.withinLeast
  | _, _, _, _, _, .sndDF _ _ dA dB dp => dA.withinLeast ⊓ dB.withinLeast ⊓ dp.withinLeast
  | _, _, _, _, _, .fstBeta _ _ dA dB da db => dA.withinLeast ⊓ dB.withinLeast ⊓ da.withinLeast ⊓ db.withinLeast
  | _, _, _, _, _, .sndBeta _ _ dA dB da db => dA.withinLeast ⊓ dB.withinLeast ⊓ da.withinLeast ⊓ db.withinLeast
  | _, _, _, _, _, .sigEta _ _ dA dB dp => dA.withinLeast ⊓ dB.withinLeast ⊓ dp.withinLeast
  | _, _, _, _, _, .quotDF _ dA dr => .lt 0 ⊓ dA.withinLeast ⊓ dr.withinLeast
  | _, _, _, _, _, .quotMkDF _ dA dr da => .lt 0 ⊓ dA.withinLeast ⊓ dr.withinLeast ⊓ da.withinLeast
  | _, _, _, _, _, .quotSoundDF _ dA dr da db dp =>
      .lt 0 ⊓ dA.withinLeast ⊓ dr.withinLeast ⊓ da.withinLeast ⊓ db.withinLeast ⊓ dp.withinLeast
  | _, _, _, _, _, .quotLiftDF _ _ dA dr dB df dh dq =>
      .lt 0 ⊓ dA.withinLeast ⊓ dr.withinLeast ⊓ dB.withinLeast ⊓ df.withinLeast ⊓ dh.withinLeast ⊓ dq.withinLeast
  | _, _, _, _, _, .quotIndDF _ dA dr dβ dh dq =>
      .lt 0 ⊓ dA.withinLeast ⊓ dr.withinLeast ⊓ dβ.withinLeast ⊓ dh.withinLeast ⊓ dq.withinLeast
  | _, _, _, _, _, .quotLiftIota _ _ dA dr dB df dh da =>
      .lt 0 ⊓ dA.withinLeast ⊓ dr.withinLeast ⊓ dB.withinLeast ⊓ df.withinLeast ⊓ dh.withinLeast ⊓ da.withinLeast
  | _, _, _, _, _, .natDF => .true
  | _, _, _, _, _, .zeroDF => .true
  | _, _, _, _, _, .succDF d => d.withinLeast
  | _, _, _, _, _, .recDF _ dC dz ds de => dC.withinLeast ⊓ dz.withinLeast ⊓ ds.withinLeast ⊓ de.withinLeast
  | _, _, _, _, _, .iotaZero _ dC dz ds => dC.withinLeast ⊓ dz.withinLeast ⊓ ds.withinLeast
  | _, _, _, _, _, .iotaSucc _ dC dz ds de => dC.withinLeast ⊓ dz.withinLeast ⊓ ds.withinLeast ⊓ de.withinLeast
  | _, _, _, _, _, .sumDF _ _ dA dB => dA.withinLeast ⊓ dB.withinLeast
  | _, _, _, _, _, .inlDF _ _ dA dB da => dA.withinLeast ⊓ dB.withinLeast ⊓ da.withinLeast
  | _, _, _, _, _, .inrDF _ _ dA dB db => dA.withinLeast ⊓ dB.withinLeast ⊓ db.withinLeast
  | _, _, _, _, _, .sumRecDF _ _ _ dA dB dC dc₁ dc₂ de =>
      dA.withinLeast ⊓ dB.withinLeast ⊓ dC.withinLeast ⊓ dc₁.withinLeast ⊓ dc₂.withinLeast ⊓ de.withinLeast
  | _, _, _, _, _, .iotaInl _ _ _ dA dB dC dc₁ dc₂ da =>
      dA.withinLeast ⊓ dB.withinLeast ⊓ dC.withinLeast ⊓ dc₁.withinLeast ⊓ dc₂.withinLeast ⊓ da.withinLeast
  | _, _, _, _, _, .iotaInr _ _ _ dA dB dC dc₁ dc₂ db =>
      dA.withinLeast ⊓ dB.withinLeast ⊓ dC.withinLeast ⊓ dc₁.withinLeast ⊓ dc₂.withinLeast ⊓ db.withinLeast
  | _, _, _, _, _, .unitDF _ _ => .true
  | _, _, _, _, _, .starDF _ _ => .true
  | _, _, _, _, _, .unitEta _ _ d => d.withinLeast
  | _, _, _, _, _, .appAnn _ _ dA dB d => dA.withinLeast ⊓ dB.withinLeast ⊓ d.withinLeast
  | _, _, _, _, _, .lamAnn _ _ dA dB d => dA.withinLeast ⊓ dB.withinLeast ⊓ d.withinLeast
  | _, _, _, _, _, .sumRecAnn _ _ dA dB d => dA.withinLeast ⊓ dB.withinLeast ⊓ d.withinLeast
  | _, _, _, _, _, .annCoh _ _ _ dx dy => dx.withinLeast ⊓ dy.withinLeast
  | _, _, _, _, _, .annCohSig _ _ _ dx dy => dx.withinLeast ⊓ dy.withinLeast
  | _, _, _, _, _, .annCohQ _ _ _ dx dy => dx.withinLeast ⊓ dy.withinLeast
  | _, _, _, _, _, .wkDF _ dA d => dA.withinLeast ⊓ d.withinLeast
  | _, _, _, _, _, .instDF (A := A) da d => .sort A ⊓ da.withinLeast ⊓ d.withinLeast
  | _, _, _, _, _, .ctxConv _ dA d => dA.withinLeast ⊓ d.withinLeast
  | _, _, _, _, _, .substDF (Γ := Γ) σ dσ d =>
      .forallFin (fun i => .sort ((Γ.get i).subst σ)) ⊓ .forallFin (fun i => (dσ i).withinLeast) ⊓ d.withinLeast

/-- **The number of universes of a derivation**: the least `N` such that the derivation is within `N` universes. -/
def Der.universes {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) : Nat := d.withinLeast.num

/-- **A derivation is within `N` universes exactly when `N` is at least its number of universes.** -/
theorem Der.within_iff {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) (N : Nat) :
    d.Within N ↔ d.universes ≤ N :=
  d.withinLeast.iff N

/-- **Every derivation is within some number of universes.** -/
theorem Der.within_some {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) : ∃ N : Nat, d.Within N :=
  ⟨d.universes, (d.within_iff d.universes).2 (Nat.le_refl d.universes)⟩

/-! ## Tests -/

/-- The sort `Sort l` as a term needs `l + 1` universes. -/
example (l : Nat) : (Der.sortDF (Γ := Ctx.nil) l).universes = l + 1 := rfl

/-- The natural numbers, sums and unit types need none. -/
example : (Der.sumDF (Γ := Ctx.nil) 1 (Nat.le_refl 1) .natDF (.unitDF 1 (Nat.le_refl 1))).universes = 0 := rfl

/-- `∀ P : Sort 0, P` needs one universe, `∀ P : Sort 3, P` four. -/
example : (Der.piDF (Γ := Ctx.nil) 1 0 (.sortDF 0) (.var fz 1 (.sortDF 0)) (.var fz 1 (.sortDF 0))).universes = 1 := rfl

example : (Der.piDF (Γ := Ctx.nil) 4 3 (.sortDF 3) (.var fz 4 (.sortDF 3)) (.var fz 4 (.sortDF 3))).universes = 4 := rfl

/-- The instantiation of a variable of the type `Sort 1` needs two universes, although no rule `sortDF 1` occurs. -/
example : (Der.instDF (Γ := Ctx.nil) (A := .sort 1) (a := .nat) (x := .zero) (y := .zero) (t := .nat)
    .natDF .zeroDF).universes = 2 := rfl

/-- The same through the substitution rule. -/
example : (Der.substDF (Γ := Ctx.nil.snoc (.sort 1)) (Δ := Ctx.nil) (x := .zero) (y := .zero) (t := .nat)
    (fun _ => .nat) (fcases .natDF (fun i => i.elim0)) .zeroDF).universes = 2 := rfl

/-- info: 'TypeTheory.Der.universes' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.universes

/-- info: 'TypeTheory.Der.within_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.within_iff

/-- info: 'TypeTheory.Der.within_some' does not depend on any axioms -/
#guard_msgs in
#print axioms TypeTheory.Der.within_some

end TypeTheory
