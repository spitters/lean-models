/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Interface

/-!
# Simultaneous substitution

* `Sk.csub`: simultaneous substitution of codes for the variables of a code, built from `lam` and `app`, with
  `Sk.csub_den`: its denotation is the denotation in the environment of the denotations;
* `Sem.subst`: the rule `substDF`, for substituents of the shape `small`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {B : Type u}

/-- A closed code in a context. -/
def Sk.close : (Δ : List MSh) → {σ : MSh} → Sk B [] σ → Sk B Δ σ
  | [], _, c => c
  | _ :: Δ, _, c => .wk (Sk.close Δ c)

theorem Sk.close_den (Mb : Base S B) : ∀ (Δ : List MSh) {σ : MSh} (c : Sk B [] σ) (δ : DEnv Mb Δ),
    (Sk.close Δ c).den Mb δ = c.den Mb DEnv.nil
  | [], _, c, _ => congrArg (c.den Mb) (funext fun _ => funext fun x => nomatch x)
  | _ :: Δ, _, c, δ => Sk.close_den Mb Δ c δ.tail

/-- **Simultaneous substitution of codes.** -/
def Sk.csub : (Γs : List MSh) → {Δs : List MSh} → {σ : MSh} → (∀ τ, Var Γs τ → Sk B Δs τ) → Sk B Γs σ →
    Sk B Δs σ
  | [], _, _, _, c => Sk.close _ c
  | τ :: Γs, _, _, θ, c => .app (Sk.csub Γs (fun τ' x => θ τ' (.s x)) (.lam c)) (θ τ .z)

theorem Sk.csub_den (Mb : Base S B) : ∀ (Γs : List MSh) {Δs : List MSh} {σ : MSh}
    (θ : ∀ τ, Var Γs τ → Sk B Δs τ) (c : Sk B Γs σ) (δ : DEnv Mb Δs),
    (Sk.csub Γs θ c).den Mb δ = c.den Mb fun τ x => (θ τ x).den Mb δ
  | [], _, _, θ, c, δ => (Sk.close_den Mb _ c δ).trans
      (congrArg (c.den Mb) (funext fun _ => funext fun x => nomatch x))
  | τ :: Γs, _, _, θ, c, δ => by
    show (Sk.csub Γs (fun τ' x => θ τ' (.s x)) (.lam c)).den Mb δ ((θ τ .z).den Mb δ) = _
    rw [Sk.csub_den Mb Γs]
    show c.den Mb (DEnv.cons (fun τ' x => (θ τ' (.s x)).den Mb δ) ((θ τ .z).den Mb δ)) = _
    refine congrArg (c.den Mb) (funext fun _ => funext fun x => ?_)
    cases x with
    | z => rfl
    | s x => rfl

variable {M : GFrame S B}

/-- The environment of the majorants of the substituents bounds the valuation of their values. -/
theorem envBd_subst {m : Nat} {Δ : Ctx m} : ∀ {n : Nat} (Γ : Ctx n) (σ : Fin n → Tm m),
    (∀ i, Maj M Δ (rsh (Γ.get i)) (den M (σ i))) →
    ∃ θ : ∀ τ, Var (csh Γ) τ → Sk B (csh Δ) τ, ∀ (ρ : Env S m) (δ : DEnv M.toBase (csh Δ)),
      Valid M Δ ρ ∧ EnvBd M Δ ρ δ →
        EnvBd M Γ (fun i => den M (σ i) ρ) (fun τ x => (θ τ x).den M.toBase δ)
  | _, .nil, _, _ => ⟨fun _ x => (nomatch x), fun _ _ _ => trivial⟩
  | _, .snoc Γ A, σ, h => by
    obtain ⟨θ, hθ⟩ := envBd_subst Γ (fun i => σ i.succ) fun i =>
      Maj.cast (rsh_ren (Γ.get i) Fin.succ) (h i.succ)
    obtain ⟨c, hc⟩ := Maj.cast (rsh_ren A Fin.succ) (h fz)
    refine ⟨fun τ x => match x with
      | .z => c
      | .s x => θ _ x, fun ρ δ k => ⟨?_, hc ρ δ k, hθ ρ δ k⟩⟩
    exact envBd_den k.2 c

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-- **Simultaneous substitution**, for substituents of the shape `small` whose types are not sorts from `Sort 2`
on. -/
theorem subst {m : Nat} {Δ : Ctx m} (σ : Fin n → Tm m) {x y t : Tm n} (hs : ∀ i, sh (σ i) = .small)
    (ht : ∀ i k, (Γ.get i).subst σ ≠ .sort (k + 2))
    (hσ : ∀ i, Sem M Δ (σ i) (σ i) ((Γ.get i).subst σ)) (s : Sem M Γ x y t) :
    Sem M Δ (x.subst σ) (y.subst σ) (t.subst σ) := by
  have hv : ∀ ρ, Valid M Δ ρ → Valid M Γ fun i => den M (σ i) ρ := fun ρ h i => by
    have := (hσ i).mem' (ht i) ρ h
    rwa [den_subst M _ σ hs] at this
  refine ⟨fun ρ h => ?_, fun ρ h hk => ?_, fun ρ hd h => ?_, ?_⟩
  · rw [den_subst M _ σ hs, den_subst M _ σ hs]
    exact s.eq _ (hv ρ h)
  · rw [den_subst M _ σ hs, den_subst M _ σ hs]
    refine s.mem _ (hv ρ h) fun k e => hk k ?_
    rw [e]
    rfl
  · exact M.dt_congr (s.dt (fun e i => den M (σ i) (ρ e)) (fun i => (hσ i).dt ρ hd h) fun e => hv _ (h e))
      fun e => den_subst M x σ hs (ρ e)
  · obtain ⟨c, hc⟩ := s.maj
    obtain ⟨θ, hθ⟩ := envBd_subst (M := M) Γ σ fun i => Maj.cast (rsh_subst _ σ hs) (hσ i).maj
    refine Maj.cast (rsh_subst t σ hs).symm ⟨Sk.csub _ θ c, fun ρ δ k => ?_⟩
    rw [Sk.csub_den, den_subst M _ σ hs]
    exact hc _ _ ⟨hv ρ k.1, hθ ρ δ k⟩

end Sem

end Constructive
