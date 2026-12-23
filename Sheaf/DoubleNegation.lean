/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Sheaf.PresheafProposition

/-!
# The dense topology

For a sieve `S` on `p`, a stage `q ≤ p` is in `Sieve.j S` when below every `s ≤ q` there is a `t ≤ s` in `S`. This closure
implies the double negation of `S` for the negation of the presheaf model, `Sieve.neg` (`Sieve.j_imp_nn`), and is implied by
it under excluded middle. It is stated with `∃`, so that its laws need no excluded middle: `S ⊆ j S`, `j (j S) = j S` and
`j (S ∧ T) = j S ∧ j T` (`Sieve.le_j`, `Sieve.j_j`, `Sieve.j_and`).

* `Ty.omegaDense`: the type of the sieves closed for this topology.
-/

set_option autoImplicit false

universe u

namespace Sheaf

open Sheaf.Setoid (Proof SmallSetoid)

variable {K : BasePreorder.{u}}

/-- The Kripke double negation (dense closure) of a sieve. -/
def Sieve.j {p : K.P} (S : Sieve K p) : Sieve K p :=
  ⟨fun q h => ∀ s (h' : K.le s q), ∃ t, ∃ h'' : K.le t s,
      S.1 t (K.trans h'' (K.trans h' h)),
    fun _ _ _ h₂ x s h' => x s (K.trans h' h₂)⟩

/-- Kripke negation of a sieve: no later stage is in it. -/
def Sieve.neg {p : K.P} (S : Sieve K p) : Sieve K p :=
  ⟨fun q h => ∀ s (h' : K.le s q), ¬ S.1 s (K.trans h' h),
    fun _ _ _ h₂ x s h' => x s (K.trans h' h₂)⟩

/-- The dense closure implies the double Kripke negation. -/
theorem Sieve.j_imp_nn {p : K.P} (S : Sieve K p) {q : K.P} (h : K.le q p) :
    (Sieve.j S).1 q h → (Sieve.neg (Sieve.neg S)).1 q h :=
  fun x s h' n => by
    obtain ⟨t, h'', stable⟩ := x s h'
    exact n t h'' stable

/-- A sieve is contained in its closure. -/
theorem Sieve.le_j {p : K.P} (S : Sieve K p) {q : K.P} (h : K.le q p) (x : S.1 q h) :
    (Sieve.j S).1 q h :=
  fun s h' => ⟨s, K.refl s, S.2 q s h h' x⟩

/-- The closure is idempotent. -/
theorem Sieve.j_j {p : K.P} (S : Sieve K p) {q : K.P} (h : K.le q p)
    (x : (Sieve.j (Sieve.j S)).1 q h) : (Sieve.j S).1 q h := by
  intro s h'
  obtain ⟨t, h'', y⟩ := x s h'
  obtain ⟨t', h''', z⟩ := y t (K.refl t)
  exact ⟨t', K.trans h''' h'', z⟩

/-- The closure commutes with meets. -/
theorem Sieve.j_and {p : K.P} (S T : Sieve K p) {q : K.P} (h : K.le q p)
    (x : (Sieve.j S).1 q h) (y : (Sieve.j T).1 q h) (s : K.P) (h' : K.le s q) :
    ∃ t, ∃ h'' : K.le t s, S.1 t (K.trans h'' (K.trans h' h)) ∧
      T.1 t (K.trans h'' (K.trans h' h)) := by
  obtain ⟨t, h'', stable⟩ := x s h'
  obtain ⟨t', h''', tt'⟩ := y t (K.trans h'' h')
  exact ⟨t', K.trans h''' h'', S.2 _ _ _ h''' stable, tt'⟩

section Terms

variable {Γ Δ : Ctx K}

/-- The `j`-closed sieves: the propositions of the ¬¬-sheaves. -/
def Ty.omegaDense (Γ : Ctx K) : Ty Γ where
  V := fun p _ => {S : Sieve K p // ∀ q (h : K.le q p), (Sieve.j S).1 q h → S.1 q h}
  R := fun r S T => (Ty.omega Γ).R r S.1 T.1
  R_refl := fun p γ S => (Ty.omega Γ).R_refl p γ S.1
  R_symm := fun e => (Ty.omega Γ).R_symm e
  R_trans := fun e e' => (Ty.omega Γ).R_trans e e'
  res := fun {_ _ h _ _} _ S => ⟨Sieve.res h S.1, fun q h' x => S.2 q (K.trans h' h)
    (fun s h'' => x s h'')⟩
  res_R := fun r S => (Ty.omega Γ).res_R r S.1
  R_func := fun e e' => (Ty.omega Γ).R_func e e'

end Terms

end Sheaf
