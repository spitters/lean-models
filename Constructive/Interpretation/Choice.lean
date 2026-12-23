/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Interface
import Constructive.TypeTheory.Axioms

/-!
# `choice` and the arithmetical statements over the interface

* `nonempty_iff`: the value of `Nonempty A` holds exactly when `A` has a member, under the modality;
* `choice_valid`: **the type of `choice` at `Type` has a member**, from the least elements of the interface. Its
  shape is `ty ⇒ small`, so every function is majorized and no bound is needed;
* `ctxChoice_valid`: the context of `choice` has a valuation;
* `exEq_holds`: if the value of `∃ y, a y = b y` holds, then under the modality the values of `a` and `b` agree at
  a numeral;
* `den_numeral`: the value of a numeral.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {B : Type u} {M : GFrame S B}

/-- **The value of `Nonempty A`** holds exactly when `A` has a member under the modality. -/
theorem nonempty_iff {n : Nat} (u : Nat) (A : Tm n) (ρ : Env S n) :
    M.mem M.emp (den M (TypeTheory.nonemptyTm u A) ρ) ↔ J (∃ a, M.mem a (den M A ρ)) := by
  constructor
  · intro h
    have h1 := ((M.mem_pi0 _ _ _ _).1 h).2 (M.tv (∃ a, M.mem a (den M A ρ))) (M.tv_mem _)
    have h2 := ((M.mem_pi0 _ _ _ _).1 h1).2 M.emp ((M.mem_pi0 _ _ _ _).2 ⟨rfl, fun a ha =>
      M.emp_mem_tv.2 (ret ⟨a, by rwa [den_wk] at ha⟩)⟩)
    exact M.emp_mem_tv.1 h2
  · intro h
    refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun Pv hP => (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun f hf => ?_⟩⟩
    jobtain ⟨a, ha⟩ := h
    exact ((M.mem_pi0 _ _ _ _).1 hf).2 a (by rwa [den_wk])

/-- If the value of `Nonempty A` has a member, then `A` has a member under the modality. -/
theorem nonempty_mem {n : Nat} (u : Nat) (A : Tm n) (ρ : Env S n) {p : S}
    (h : M.mem p (den M (TypeTheory.nonemptyTm u A) ρ)) : J (∃ a, M.mem a (den M A ρ)) :=
  (nonempty_iff u A ρ).1 (((M.mem_pi0 _ _ _ _).1 h).1 ▸ h)

/-- The value of `Nonempty α` is definable when `α` is. -/
theorem nonempty_dt {E : Type v} {V : (E → S) → Prop} {α : E → S} (hα : M.DT V α) :
    M.DT V fun e => den M (TypeTheory.nonemptyTm 1 (.var fz) : Tm 1) (ext Fin.elim0 (α e)) := by
  refine M.dt_pi _ 0 (M.dt_const _ _) (M.dt_pi _ 0 (M.dt_pi _ 0 ?_ ?_) ?_)
  · exact M.dt_wk hα _
  · exact M.dt_wk (M.dt_snd (M.dt_const _ M.two)) _
  · exact M.dt_wk (M.dt_snd (M.dt_const _ M.two)) _

/-- **The type of `choice` at `Type` has a member.** -/
theorem choice_valid (ρ : Env S 0) : ∃ c, M.mem c (den M (TypeTheory.choiceTy 1) ρ) := by
  have eρ : ρ = Fin.elim0 := funext fun i => i.elim0
  subst eρ
  let ne : S → S := fun α => den M (TypeTheory.nonemptyTm 1 (.var fz) : Tm 1) (ext Fin.elim0 α)
  have hα : M.DT (base M.mem M.U1) fun α : El M.mem M.U1 => α.1 := M.dt_base _
  have hne : M.DT (base M.mem M.U1) fun α : El M.mem M.U1 => ne α.1 := nonempty_dt hα
  have hm : ∀ α, M.mem α M.U1 → ∀ p, M.mem p (ne α) → M.mem (M.least α) α := fun α h p hp =>
    M.least_mem α h (by
      have := nonempty_mem (M := M) 1 (.var fz : Tm 1) (ext Fin.elim0 α) hp
      exact this)
  refine ⟨M.lamV 1 M.U1 fun α => M.lamV 1 (ne α) fun _ => M.least α, ?_⟩
  show M.mem _ (M.piV (.arr .ty .small) 1 M.U1 fun α => M.piV .small 1 (ne α) fun _ => α)
  refine M.lamV_mem _ 0 _ _ _ ?_ ?_ (fun α h => ?_) ?_
  · exact M.dt_pi _ 1 hne (M.dt_wk hα _)
  · exact M.dt_lam 1 hne (M.dt_wk (M.dt_least hα) _)
  · exact M.lamV_mem _ 0 _ _ _ (M.dt_const _ α) (M.dt_const _ _) (hm α h) (P_small _ _)
  · exact ret ⟨dbot M.toBase _, G.closed M.toBase (.bot _), fun _ _ _ _ _ => trivial⟩

/-- The context of `choice` at `Type` has a valuation. -/
theorem ctxChoice_valid : ∃ ρ : Env S 1, Valid M TypeTheory.ctxChoice ρ := by
  obtain ⟨c, hc⟩ := choice_valid (M := M) Fin.elim0
  exact ⟨ext Fin.elim0 c, valid_ext (valid_nil _) hc⟩

/-- **The value of a numeral.** -/
theorem den_numeral {n : Nat} (k : Nat) (ρ : Env S n) : den M (numeral k) ρ = M.nu k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg M.suc ih

theorem sh_numeral {n : Nat} (k : Nat) : sh (numeral k : Tm n) = .small := by
  cases k with
  | zero => rfl
  | succ k => rfl

/-- **If the value of `∃ y, a y = b y` holds, the values of `a` and `b` agree at a numeral**, under the
modality. -/
theorem exEq_holds {n : Nat} (a b : Tm (n + 1)) (ρ : Env S n)
    (h : M.mem M.emp (den M (TypeTheory.exEqTy a b) ρ)) :
    J (∃ j, den M a (ext ρ (M.nu j)) = den M b (ext ρ (M.nu j))) := by
  have hr : ∀ (c : Tm (n + 1)) (Pv y : S),
      den M (c.ren (Tm.liftR Fin.succ)) (ext (ext ρ Pv) y) = den M c (ext ρ y) := fun c Pv y => by
    rw [den_ren, ext_liftR]
    rfl
  let Q : Prop := ∃ j, den M a (ext ρ (M.nu j)) = den M b (ext ρ (M.nu j))
  have h1 := ((M.mem_pi0 _ _ _ _).1 h).2 (M.tv Q) (M.tv_mem _)
  refine M.emp_mem_tv.1 (((M.mem_pi0 _ _ _ _).1 h1).2 M.emp ((M.mem_pi0 _ _ _ _).2 ⟨rfl, fun y hy =>
    (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun p hp => ?_⟩⟩))
  have hp' := ((M.mem_tv _ p).1 hp).2
  refine M.emp_mem_tv.2 ?_
  jobtain ⟨j, rfl⟩ := M.mem_om y hy
  jobtain hp'' := hp'
  rw [hr, hr] at hp''
  exact ret ⟨j, hp''⟩

end Constructive
