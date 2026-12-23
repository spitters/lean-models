/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Interface

/-!
# The coherence rules

The value of a term depends only on its skeleton (`den_skel`, `den_skelSig`, `den_skelQ`): the skeletons erase
annotations that the value does not read, and they keep the shape (`Shape.sh_skel`), which the values of `Π`, `Σ`,
sums and quotients read. So the rules `annCoh`, `annCohSig`, `annCohQ` are valid (`Sem.coh`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {B : Type u} (M : GFrame S B)

theorem rsh_skel {n : Nat} (e : Tm n) : rsh e.skel = rsh e := congrArg toR (sh_skel e)

theorem rsh_skelSig {n : Nat} (e : Tm n) : rsh e.skelSig = rsh e := congrArg toR (sh_skelSig e)

theorem rsh_skelQ {n : Nat} (e : Tm n) : rsh e.skelQ = rsh e := congrArg toR (sh_skelQ e)

/-- **The value depends only on the skeleton.** -/
theorem den_skel {n : Nat} (e : Tm n) : ∀ ρ : Env S n, den M e.skel ρ = den M e ρ := by
  induction e with
  | pi l₁ l₂ A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.pi l₁ l₂ A.skel B.skel) = rsh (Tm.pi l₁ l₂ A B) := rsh_skel (Tm.pi l₁ l₂ A B)
    simp only [Tm.skel, den, ihA, ihB, h]
  | sum l A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.sum l A.skel B.skel) = rsh (Tm.sum l A B) := rsh_skel (Tm.sum l A B)
    simp only [Tm.skel, den, ihA, ihB, h]
  | _ => intro ρ; simp only [Tm.skel, den, *]

theorem den_skelSig {n : Nat} (e : Tm n) : ∀ ρ : Env S n, den M e.skelSig ρ = den M e ρ := by
  induction e with
  | pi l₁ l₂ A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.pi l₁ l₂ A.skelSig B.skelSig) = rsh (Tm.pi l₁ l₂ A B) := rsh_skelSig (Tm.pi l₁ l₂ A B)
    simp only [Tm.skelSig, den, ihA, ihB, h]
  | sig l₁ l₂ A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.sig l₁ l₂ A.skelSig B.skelSig) = rsh (Tm.sig l₁ l₂ A B) := rsh_skelSig (Tm.sig l₁ l₂ A B)
    simp only [Tm.skelSig, den, ihA, ihB, h]
  | sum l A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.sum l A.skelSig B.skelSig) = rsh (Tm.sum l A B) := rsh_skelSig (Tm.sum l A B)
    simp only [Tm.skelSig, den, ihA, ihB, h]
  | _ => intro ρ; simp only [Tm.skelSig, den, *]

theorem den_skelQ {n : Nat} (e : Tm n) : ∀ ρ : Env S n, den M e.skelQ ρ = den M e ρ := by
  induction e with
  | pi l₁ l₂ A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.pi l₁ l₂ A.skelQ B.skelQ) = rsh (Tm.pi l₁ l₂ A B) := rsh_skelQ (Tm.pi l₁ l₂ A B)
    simp only [Tm.skelQ, den, ihA, ihB, h]
  | sig l₁ l₂ A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.sig l₁ l₂ A.skelQ B.skelQ) = rsh (Tm.sig l₁ l₂ A B) := rsh_skelQ (Tm.sig l₁ l₂ A B)
    simp only [Tm.skelQ, den, ihA, ihB, h]
  | quot l A q ihA ihq =>
    intro ρ
    have h : rsh (Tm.quot l A.skelQ q.skelQ) = rsh (Tm.quot l A q) := rsh_skelQ (Tm.quot l A q)
    simp only [Tm.skelQ, den, ihA, ihq, h]
  | sum l A B ihA ihB =>
    intro ρ
    have h : rsh (Tm.sum l A.skelQ B.skelQ) = rsh (Tm.sum l A B) := rsh_skelQ (Tm.sum l A B)
    simp only [Tm.skelQ, den, ihA, ihB, h]
  | _ => intro ρ; simp only [Tm.skelQ, den, *]

variable {M}

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-- **Coherence**: a valid term is equal, at its type, to every term with the same value at every valuation. -/
theorem coh {x y t : Tm n} (h : ∀ ρ : Env S n, den M x ρ = den M y ρ) (sx : Sem M Γ x x t) : Sem M Γ x y t :=
  ⟨fun ρ _ => h ρ, sx.mem, sx.dt, sx.maj⟩

theorem annCoh {x y t : Tm n} (hs : x.skel = y.skel) (sx : Sem M Γ x x t) : Sem M Γ x y t :=
  sx.coh fun ρ => by rw [← den_skel M x, hs, den_skel]

theorem annCohSig {x y t : Tm n} (hs : x.skelSig = y.skelSig) (sx : Sem M Γ x x t) : Sem M Γ x y t :=
  sx.coh fun ρ => by rw [← den_skelSig M x, hs, den_skelSig]

theorem annCohQ {x y t : Tm n} (hs : x.skelQ = y.skelQ) (sx : Sem M Γ x x t) : Sem M Γ x y t :=
  sx.coh fun ρ => by rw [← den_skelQ M x, hs, den_skelQ]

end Sem

end Constructive
