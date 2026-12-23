/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.DoubleNegation

/-!
# Lawvere–Tierney topologies

A Lawvere–Tierney topology (`Topology`) is a closure operator `j` on the sieves of each stage that commutes with restriction,
is monotone, inflationary and idempotent, and preserves binary meets. A sieve is dense (`Sieve.Dense`) when its closure
contains the largest stage. Dense sieves are stable under restriction, closed upwards and under binary meets, and local: a
sieve that is dense on every stage of a dense sieve is dense (`Sieve.Dense.local`).

* `Ty.omegaClosed`: the type of the closed sieves, with its inclusion `Tm.ofClosed` into `Ty.omega`.
* `Topology.exist`: the dense topology in its form with `∃`.
* `Topology.nn`: the double-negation topology.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}}

/-! ## Topologies -/

/-- The intersection of two sieves. -/
def Sieve.and {p : K.P} (S T : Sieve K p) : Sieve K p :=
  ⟨fun q h => S.1 q h ∧ T.1 q h, fun _ _ h₁ h₂ x => ⟨S.2 _ _ h₁ h₂ x.1, T.2 _ _ h₁ h₂ x.2⟩⟩

/-- The maximal sieve. -/
abbrev Sieve.top (p : K.P) : Sieve K p := ⟨fun _ _ => True, fun _ _ _ _ x => x⟩

/-- A Lawvere–Tierney topology on the presheaf of sieves, as a closure operator. -/
class Topology (K : BasePreorder.{u}) : Type u where
  /-- The closure of a sieve. -/
  j : ∀ {p : K.P}, Sieve K p → Sieve K p
  /-- Naturality: closure commutes with restriction. -/
  j_res : ∀ {p q s : K.P} (h : K.le q p) (k : K.le s q) (S : Sieve K p),
    (j (Sieve.res h S)).1 s k ↔ (j S).1 s (K.trans k h)
  /-- Monotonicity. -/
  mono : ∀ {p : K.P} (S T : Sieve K p), (∀ q h, S.1 q h → T.1 q h) →
    ∀ q h, (j S).1 q h → (j T).1 q h
  /-- A sieve is contained in its closure. -/
  unit : ∀ {p : K.P} (S : Sieve K p) q h, S.1 q h → (j S).1 q h
  /-- Idempotence. -/
  idem : ∀ {p : K.P} (S : Sieve K p) q h, (j (j S)).1 q h → (j S).1 q h
  /-- Preservation of binary meets. -/
  meet : ∀ {p : K.P} (S T : Sieve K p) q h, (j S).1 q h → (j T).1 q h →
    (j (Sieve.and S T)).1 q h

section Dense

variable [J : Topology K]

/-- A sieve is `j`-dense when its closure contains the stage itself. -/
abbrev Sieve.Dense {p : K.P} (S : Sieve K p) : Prop := (Topology.j S).1 p (K.refl p)

/-- Membership in the closure at `q` is density of the restriction to `q`. -/
theorem Topology.j_iff_dense {p q : K.P} (h : K.le q p) (S : Sieve K p) :
    (Topology.j S).1 q h ↔ (Sieve.res h S).Dense :=
  (Topology.j_res h (K.refl q) S).symm

/-- Density is stable under restriction. -/
theorem Sieve.Dense.res {p q : K.P} {S : Sieve K p} (hS : S.Dense) (h : K.le q p) :
    (Sieve.res h S).Dense :=
  (Topology.j_iff_dense h S).mp ((Topology.j S).2 p q (K.refl p) h hS)

/-- The maximal sieve is dense. -/
theorem Sieve.top_dense (p : K.P) : (Sieve.top p : Sieve K p).Dense :=
  Topology.unit _ p (K.refl p) trivial

/-- A sieve containing a dense sieve is dense. -/
theorem Sieve.Dense.mono {p : K.P} {S T : Sieve K p} (hS : S.Dense)
    (H : ∀ q h, S.1 q h → T.1 q h) : T.Dense :=
  Topology.mono S T H p (K.refl p) hS

/-- The meet of two dense sieves is dense. -/
theorem Sieve.Dense.and {p : K.P} {S T : Sieve K p} (hS : S.Dense) (hT : T.Dense) :
    (Sieve.and S T).Dense :=
  Topology.meet S T p (K.refl p) hS hT

/-- Local character: a sieve whose restriction to every stage of a dense sieve is dense is
dense. -/
theorem Sieve.Dense.local {p : K.P} {S T : Sieve K p} (hS : S.Dense)
    (H : ∀ q (h : K.le q p), S.1 q h → (Sieve.res h T).Dense) : T.Dense :=
  Topology.idem T p (K.refl p)
    (Topology.mono S (Topology.j T) (fun q h m => (Topology.j_iff_dense h T).mpr (H q h m)) p (K.refl p) hS)

/-! ## The closed sieves -/

section Terms

variable {Γ Δ : Ctx K}

/-- The `j`-closed sieves. -/
def Ty.omegaClosed (Γ : Ctx K) : Ty Γ where
  V := fun p _ => {S : Sieve K p // ∀ q (h : K.le q p), (Topology.j S).1 q h → S.1 q h}
  R := fun r S T => (Ty.omega Γ).R r S.1 T.1
  R_refl := fun p γ S => (Ty.omega Γ).R_refl p γ S.1
  R_symm := fun e => (Ty.omega Γ).R_symm e
  R_trans := fun e e' => (Ty.omega Γ).R_trans e e'
  res := fun {_ _ h _ _} _ S => ⟨Sieve.res h S.1, fun q h' x =>
    S.2 q (K.trans h' h) ((Topology.j_res h h' S.1).mp x)⟩
  res_R := fun r S => (Ty.omega Γ).res_R r S.1
  R_func := fun e e' => (Ty.omega Γ).R_func e e'

/-- The inclusion of the closed sieves into `Ω`. -/
def Tm.ofClosed (P : Tm Γ (Ty.omegaClosed Γ)) : Tm Γ (Ty.omega Γ) where
  V := fun p γ => (P.V p γ).1
  R := fun r => P.R r

end Terms

end Dense

/-! ## The existential form -/

/-- The meet law of the existential form. -/
theorem Sieve.j_meet {p : K.P} (S T : Sieve K p) (q : K.P) (h : K.le q p)
    (x : (Sieve.j S).1 q h) (y : (Sieve.j T).1 q h) : (Sieve.j (Sieve.and S T)).1 q h :=
  fun s h' => Sieve.j_and S T h x y s h'

/-- The dense topology `Sieve.j`. Not an instance: the sheaf modules
are instantiated with it by `attribute [local instance]`. -/
@[reducible] def Topology.exist : Topology K where
  j := Sieve.j
  j_res := fun _ _ _ => Iff.rfl
  mono := fun _ _ H _ _ x s h' => by
    obtain ⟨t, k, m⟩ := x s h'
    exact ⟨t, k, H _ _ m⟩
  unit := fun S _ h x => Sieve.le_j S h x
  idem := fun S _ h x => Sieve.j_j S h x
  meet := fun S T q h x y => Sieve.j_meet S T q h x y

/-! ## The double-negation form -/

/-- The double-negation form of the closure: `q` is in it when no stage below `q` has only
later stages outside `S`. -/
def Sieve.doubleNeg {p : K.P} (S : Sieve K p) : Sieve K p := Sieve.neg (Sieve.neg S)

/-- Triple Kripke negation is single negation. -/
theorem Sieve.neg_nn {p : K.P} (S : Sieve K p) (q : K.P) (h : K.le q p)
    (x : (Sieve.neg (Sieve.neg (Sieve.neg S))).1 q h) : (Sieve.neg S).1 q h :=
  fun s h' m => x s h' fun t k n => n t (K.refl t) (S.2 _ _ _ k m)

/-- The double-negation form as a topology; its laws need no excluded middle. Not an instance. -/
@[reducible] def Topology.nn : Topology K where
  j := Sieve.doubleNeg
  j_res := fun _ _ _ => Iff.rfl
  mono := fun _ _ H _ _ x s h' n => x s h' fun t k m => n t k (H _ _ m)
  unit := fun S _ _ x s h' n => n s (K.refl s) (S.2 _ _ _ h' x)
  idem := fun S q h x => Sieve.neg_nn (Sieve.neg S) q h x
  meet := fun S _ _ _ x y s h' n =>
    x s h' fun t k ms => y t (K.trans k h') fun u k' mt =>
      n u (K.trans k' k) ⟨S.2 _ _ _ k' ms, mt⟩

end Sheaf
