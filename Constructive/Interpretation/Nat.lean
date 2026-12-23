/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Interface

/-!
# The rules of the natural numbers over the interface

The rules `natDF`, `zeroDF`, `succDF`, `recDF`, `iotaZero`, `iotaSucc` of `TypeTheory.Der` for `Sem` of
`Constructive.Interpretation.Interface`.

In `Sem.natRec` the motive may be a type of `Sort 2`. Write `e*` for the majorant of a term `e`. The majorant of
the recursion is the code `iter z* (lam ih. s*[pred := bot])`, the supremum of the iterates of the majorant of the
step at the majorant of the start. The `k`-th iterate bounds the `k`-th value (`rec_bd`), by induction on the
numeral `k`; the number is a numeral under the modality, and bounding is closed and upward closed (`Bd_supN`).
No supremum of a family that is not a sequence given as a function is used.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {B : Type u}

/-! ## The recursion on `om` -/

namespace GFrame

variable (M : GFrame S B)

/-- The recursion stays in a family. -/
theorem recN_mem {z : S} {s : S → S → S} {C : S → S} (hz : M.mem z (C M.emp))
    (hs : ∀ m, M.mem m M.om → ∀ v, M.mem v (C m) → M.mem (s m v) (C (M.suc m))) :
    ∀ k, M.mem (recN (itr M.suc M.emp) z s k) (C (itr M.suc M.emp k))
  | 0 => hz
  | k + 1 => hs _ (M.nu_mem k) _ (recN_mem hz hs k)

theorem recV_mem {z : S} {s : S → S → S} {C : S → S} (hz : M.mem z (C M.emp))
    (hs : ∀ m, M.mem m M.om → ∀ v, M.mem v (C m) → M.mem (s m v) (C (M.suc m)))
    {n : S} (hn : M.mem n M.om) : M.mem (M.recV z s n) (C n) := by
  jobtain ⟨k, hk⟩ := M.mem_om n hn
  rw [hk, M.recV_nu]
  exact M.recN_mem hz hs k

/-- Only the values of the step at members of the family matter. -/
theorem recN_congr {z : S} {s s' : S → S → S} {C : S → S} (hz : M.mem z (C M.emp))
    (hs : ∀ m, M.mem m M.om → ∀ v, M.mem v (C m) → M.mem (s m v) (C (M.suc m)))
    (hss : ∀ m, M.mem m M.om → ∀ v, M.mem v (C m) → s m v = s' m v) :
    ∀ k, recN (itr M.suc M.emp) z s k = recN (itr M.suc M.emp) z s' k
  | 0 => rfl
  | k + 1 => (hss _ (M.nu_mem k) _ (M.recN_mem hz hs k)).trans
      (congrArg (s' (itr M.suc M.emp k)) (recN_congr hz hs hss k))

theorem recV_congr {z z' : S} {s s' : S → S → S} {C : S → S} (h : z = z') (hz : M.mem z (C M.emp))
    (hs : ∀ m, M.mem m M.om → ∀ v, M.mem v (C m) → M.mem (s m v) (C (M.suc m)))
    (hss : ∀ m, M.mem m M.om → ∀ v, M.mem v (C m) → s m v = s' m v)
    {n : S} (hn : M.mem n M.om) : M.recV z s n = M.recV z' s' n := by
  subst h
  have := M.eq_cl (M.recV z s n) (M.recV z s' n)
  jobtain ⟨k, hk⟩ := M.mem_om n hn
  rw [hk, M.recV_nu, M.recV_nu]
  exact M.recN_congr hz hs hss k

theorem recV_succ (z : S) (s : S → S → S) {n : S} (hn : M.mem n M.om) :
    M.recV z s (M.suc n) = s n (M.recV z s n) := by
  have := M.eq_cl (M.recV z s (M.suc n)) (s n (M.recV z s n))
  jobtain ⟨k, hk⟩ := M.mem_om n hn
  rw [hk, M.recV_nu]
  exact M.recV_nu z s (k + 1)

theorem suc_mem {n : S} (hn : M.mem n M.om) : M.mem (M.suc n) M.om := by
  jobtain ⟨k, hk⟩ := M.mem_om n hn
  rw [hk]
  exact M.nu_mem (k + 1)

end GFrame

/-! ## Substitution does not produce a sort from `Sort 2` on -/

theorem subst_ne_sort {n m : Nat} {σ : Fin n → Tm m} {C : Tm n} (hσ : ∀ i k, σ i ≠ .sort (k + 2))
    (hC : ∀ k, C ≠ .sort (k + 2)) : ∀ k, C.subst σ ≠ .sort (k + 2) := fun k e => by
  rcases subst_eq_sort e with h | ⟨i, _, h⟩
  · exact hC k h
  · exact hσ i k h

theorem inst_ne_sort {n : Nat} {C : Tm (n + 1)} {a : Tm n} (ha : ∀ k, a ≠ .sort (k + 2))
    (hC : ∀ k, C ≠ .sort (k + 2)) : ∀ k, C.inst a ≠ .sort (k + 2) :=
  subst_ne_sort (fcases ha fun _ _ e => by cases e) hC

theorem instSucc_ne_sort {n : Nat} {C : Tm (n + 1)} (hC : ∀ k, C ≠ .sort (k + 2)) :
    ∀ k, C.instSucc ≠ .sort (k + 2) :=
  subst_ne_sort (fcases (fun _ e => by cases e) fun _ _ e => by cases e) hC

variable {M : GFrame S B}

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-! ## The numbers -/

theorem nat : Sem M Γ .nat .nat (.sort 1) :=
  ⟨fun _ _ => rfl, fun _ _ ht => absurd rfl (ht 0), fun _ _ _ => M.dt_const _ _,
    ⟨.base M.bo, fun _ _ _ => M.om_st⟩⟩

theorem zero : Sem M Γ .zero .zero .nat :=
  ⟨fun _ _ => rfl, fun _ _ _ => M.nu_mem 0, fun _ _ _ => M.dt_const _ _, Maj.small rfl⟩

/-- The value of a number is a member of `om`. -/
theorem mem_om {e₁ e₂ : Tm n} (s : Sem M Γ e₁ e₂ .nat) (ρ : Env S n) (h : Valid M Γ ρ) :
    M.mem (den M e₁ ρ) M.om := s.mem ρ h fun _ e => by cases e

theorem succ {e₁ e₂ : Tm n} (s : Sem M Γ e₁ e₂ .nat) : Sem M Γ (.succ e₁) (.succ e₂) .nat :=
  ⟨fun ρ h => congrArg M.suc (s.eq ρ h), fun ρ h _ => M.suc_mem (s.mem_om ρ h),
    fun ρ hd h => M.dt_suc (s.dt ρ hd h), Maj.small rfl⟩

/-! ## The recursion -/

section Rec

variable {l : Nat} {C : Tm (n + 1)} {z z' : Tm n} {s s' : Tm (n + 2)} (hC : ∀ k, C ≠ .sort (k + 2))
  (sz : Sem M Γ z z' (C.inst .zero)) (ss : Sem M ((Γ.snoc .nat).snoc C) s s' C.instSucc)
include hC sz ss

omit ss in
theorem rec_start (ρ : Env S n) (h : Valid M Γ ρ) : M.mem (den M z ρ) (den M C (ext ρ M.emp)) := by
  have := sz.mem' (inst_ne_sort (fun _ e => by cases e) hC) ρ h
  rwa [den_inst M C .zero rfl] at this

omit sz in
theorem rec_step (ρ : Env S n) (h : Valid M Γ ρ) (m : S) (hm : M.mem m M.om) (x : S)
    (hx : M.mem x (den M C (ext ρ m))) :
    M.mem (den M s (ext (ext ρ m) x)) (den M C (ext ρ (M.suc m))) := by
  have := ss.mem' (instSucc_ne_sort hC) _ (valid_ext (valid_ext (A := .nat) h hm) hx)
  rwa [den_instSucc] at this

/-- The values of the recursion are members of the motive. -/
theorem rec_mem (ρ : Env S n) (h : Valid M Γ ρ) (k : Nat) :
    M.mem (recN (itr M.suc M.emp) (den M z ρ) (fun m v => den M s (ext (ext ρ m) v)) k)
      (den M C (ext ρ (itr M.suc M.emp k))) :=
  M.recN_mem (C := fun m => den M C (ext ρ m)) (rec_start hC sz ρ h) (rec_step hC ss ρ h) k

/-- **The iterates of the majorant of the step bound the values of the recursion**: for the code `cz` of the
start and the code `cs` of the step, the `k`-th iterate of `fun n => cs.den ((δ.cons bot).cons n)` at `cz.den δ`
is denoted by a code and bounds the `k`-th value, at the shape of the motive. -/
theorem rec_bd (cz : Sk B (csh Γ) (rsh C).m)
    (hcz : ∀ ρ δ, Valid M Γ ρ ∧ EnvBd M Γ ρ δ → Bd M.toBase (rsh C) (cz.den M.toBase δ) (den M z ρ))
    (cs : Sk B ((rsh C).m :: (rsh (Tm.nat : Tm n)).m :: csh Γ) (rsh C).m)
    (hcs : ∀ ρ δ, Valid M ((Γ.snoc .nat).snoc C) ρ ∧ EnvBd M ((Γ.snoc .nat).snoc C) ρ δ →
      Bd M.toBase (rsh C) (cs.den M.toBase δ) (den M s ρ))
    (ρ : Env S n) (δ : DEnv M.toBase (csh Γ)) (h : Valid M Γ ρ) (hδ : EnvBd M Γ ρ δ) :
    ∀ k, G M.toBase (rsh C).m
        (itr (fun m => cs.den M.toBase ((δ.cons (dbot M.toBase (rsh (Tm.nat : Tm n)).m)).cons m))
          (cz.den M.toBase δ) k) ∧
      Bd M.toBase (rsh C)
        (itr (fun m => cs.den M.toBase ((δ.cons (dbot M.toBase (rsh (Tm.nat : Tm n)).m)).cons m))
          (cz.den M.toBase δ) k)
        (recN (itr M.suc M.emp) (den M z ρ) (fun m v => den M s (ext (ext ρ m) v)) k)
  | 0 => ⟨envBd_den hδ cz, hcz ρ δ ⟨h, hδ⟩⟩
  | k + 1 => by
    obtain ⟨ihG, ihB⟩ := rec_bd cz hcz cs hcs ρ δ h hδ k
    have hbot : G M.toBase (rsh (Tm.nat : Tm n)).m (dbot M.toBase (rsh (Tm.nat : Tm n)).m) :=
      G.closed M.toBase (.bot _)
    have h1 : EnvBd M (Γ.snoc .nat) (ext ρ (itr M.suc M.emp k)) (δ.cons (dbot M.toBase _)) :=
      envBd_ext (A := .nat) hδ hbot (Bd_small rfl _ _)
    have h2 := envBd_ext (A := C) h1 ihG ihB
    have hv := valid_ext (valid_ext (A := .nat) h (M.nu_mem k)) (rec_mem hC sz ss ρ h k)
    refine ⟨?_, hcs _ _ ⟨hv, h2⟩⟩
    exact envBd_den h2 cs

theorem natRec {C₂ : Tm (n + 1)} (sC : Sem M (Γ.snoc .nat) C C₂ (.sort l)) {e e' : Tm n}
    (he : sh e = .small) (se : Sem M Γ e e' .nat) :
    Sem M Γ (.natRec l C z s e) (.natRec l C₂ z' s' e') (C.inst e) := by
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun {E V} ρ hd h => ?_, ?_⟩
  · show M.recV (den M z ρ) _ (den M e ρ) = M.recV (den M z' ρ) _ (den M e' ρ)
    rw [← se.eq ρ h]
    exact M.recV_congr (C := fun m => den M C (ext ρ m)) (sz.eq ρ h) (rec_start hC sz ρ h)
      (rec_step hC ss ρ h) (fun m hm x hx => ss.eq _ (valid_ext (valid_ext (A := .nat) h hm) hx))
      (se.mem_om ρ h)
  · rw [den_inst M C e he]
    exact M.recV_mem (C := fun m => den M C (ext ρ m)) (rec_start hC sz ρ h) (rec_step hC ss ρ h)
      (se.mem_om ρ h)
  · have hC' := sC.under hd h (M.dt_const V M.om)
    refine M.dt_rec (C := fun e m => den M C (ext (ρ e) m))
      (s := fun e m x => den M s (ext (ext (ρ e) m) x)) (sz.dt ρ hd h) (se.dt ρ hd h)
      (fun e => se.mem_om _ (h e)) hC' ?_ (fun e => rec_start hC sz _ (h e)) fun e => rec_step hC ss _ (h e)
    exact ss.under (ρ := fun p : Ext M.mem fun _ : E => M.om => ext (ρ p.1.1) p.1.2)
      (fcases (M.dt_snd (M.dt_const V M.om)) fun i => M.dt_wk (hd i) _)
      (fun p => valid_ext (A := .nat) (h _) p.2) hC'
  · obtain ⟨cz, hcz⟩ := Maj.cast (rsh_inst C .zero rfl) sz.maj
    obtain ⟨cs, hcs⟩ := Maj.cast (rsh_instSucc C) ss.maj
    have cs' : Sk B ((rsh C).m :: (rsh (Tm.nat : Tm n)).m :: csh Γ) (rsh C).m := cs
    refine Maj.cast (rsh_inst C e he).symm
      ⟨.iter cz (.lam (.app (.app (.wk (.lam (.lam cs))) (.bot _)) (.var .z))), fun ρ δ k => ?_⟩
    have hn := se.mem_om ρ k.1
    show Bd M.toBase (rsh C) _ (M.recV (den M z ρ) (fun m v => den M s (ext (ext ρ m) v)) (den M e ρ))
    jobtain ⟨j, hj⟩ := M.mem_om _ hn
    rw [hj, M.recV_nu]
    exact Bd_supN M.toBase (rsh C) _ j _ (rec_bd hC sz ss cz hcz cs hcs ρ δ k.1 k.2 j).2

omit ss hC in
theorem iotaZero : Sem M Γ (.natRec l C z s .zero) z (C.inst .zero) :=
  (sz.trans sz.symm).of_eq fun ρ _ => M.recV_nu (den M z ρ) (fun m v => den M s (ext (ext ρ m) v)) 0

theorem iotaSucc {C₁ : Tm (n + 1)} (sC : Sem M (Γ.snoc .nat) C C₁ (.sort l)) {e : Tm n}
    (he : sh e = .small) (se : Sem M Γ e e .nat) :
    Sem M Γ (.natRec l C z s (.succ e)) (s.inst2 e (.natRec l C z s e)) (C.inst (.succ e)) := by
  have h1 := natRec hC sz ss sC (e := .succ e) rfl se.succ
  refine ⟨fun ρ h => ?_, h1.mem, h1.dt, h1.maj⟩
  rw [den_inst2 M s e _ he rfl]
  exact M.recV_succ _ _ (se.mem_om ρ h)

end Rec

end Sem

end Constructive
