/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Universes.Interface

/-!
# Soundness in a frame with universes, over the modality

`sound`: **every derivation whose levels are bounded by the levels of the frame is valid**: `Der Γ e₁ e₂ t` gives
`Sem M Γ e₁ e₂ t` for a frame `M : UniverseFrame S B` over a modality. All rules of `TypeTheory.Der` are treated.
The derivations carry no side condition on shapes; compare `Constructive.sound`, which is for `Der.Bounded 5`.

The laws of the operations are the fields of `GFrame` at the shape `small`. Existence under the modality
(`sg_sub`, `sum_sub`, `quot_sub`, `mem_om`) is eliminated at closed statements: membership and equality.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive.Universes

open Constructible Constructible.Modal
open Truth
open TypeTheory

universe v u

variable [Truth] {S : Type v} {B : Type u} {M : UniverseFrame S B}

namespace Sem

variable {n : Nat} {Γ : Ctx n}

theorem mem₂ {e₁ e₂ t : Tm n} (s : Sem M Γ e₁ e₂ t) (ρ : Env S n) (h : Valid M Γ ρ) :
    M.mem (den M e₂ ρ) (den M t ρ) := s.eq ρ h ▸ s.mem ρ h

/-- The value of a term in the context extended by `A`. -/
theorem under {A : Tm n} {b b' B' : Tm (n + 1)} (s : Sem M (Γ.snoc A) b b' B') {E : Type v}
    {V : (E → S) → Prop} {ρ : E → Env S n} (hd : ∀ i, M.DT V fun e => ρ e i) (hv : ∀ e, Valid M Γ (ρ e))
    (hA : M.DT V fun e => den M A (ρ e)) :
    M.DT (extV M.mem V fun e => den M A (ρ e)) fun p => den M b (ext (ρ p.1.1) p.1.2) :=
  s.dt (fun p : Ext M.mem fun e => den M A (ρ e) => ext (ρ p.1.1) p.1.2)
    (fcases (M.dt_snd hA) fun i => M.dt_wk (hd i) _) fun p => valid_ext (hv _) p.2

theorem base {A : Tm n} {b b' B' : Tm (n + 1)} (s : Sem M (Γ.snoc A) b b' B') {ρ : Env S n}
    (hv : Valid M Γ ρ) : M.DT (Constructive.base M.mem (den M A ρ)) fun a => den M b (ext ρ a.1) :=
  s.dt (fun a : El M.mem (den M A ρ) => ext ρ a.1) (fcases (M.dt_base _) fun _ => M.dt_const _ _)
    fun a => valid_ext hv a.2

/-! ## The structural rules -/

theorem var (i : Fin n) : Sem M Γ (.var i) (.var i) (Γ.get i) :=
  ⟨fun _ _ => rfl, fun _ h => h i, fun _ hd _ => hd i⟩

theorem symm {e₁ e₂ t : Tm n} (s : Sem M Γ e₁ e₂ t) : Sem M Γ e₂ e₁ t :=
  ⟨fun ρ h => (s.eq ρ h).symm, s.mem₂,
    fun ρ hd hv => M.dt_congr (s.dt ρ hd hv) fun e => (s.eq _ (hv e)).symm⟩

theorem trans {e₁ e₂ e₃ t : Tm n} (s : Sem M Γ e₁ e₂ t) (s' : Sem M Γ e₂ e₃ t) : Sem M Γ e₁ e₃ t :=
  ⟨fun ρ h => (s.eq ρ h).trans (s'.eq ρ h), s.mem, s.dt⟩

/-- A term with the value of a valid term. -/
theorem of_eq {e₁ e₂ e t : Tm n} (s : Sem M Γ e₁ e₂ t) (h : ∀ ρ, Valid M Γ ρ → den M e ρ = den M e₁ ρ) :
    Sem M Γ e e₁ t :=
  ⟨h, fun ρ hv => h ρ hv ▸ s.mem ρ hv, fun ρ hd hv => M.dt_congr (s.dt ρ hd hv) fun e => h _ (hv e)⟩

/-- The second subject replaced by a term with the same value. -/
theorem eq_right {e e' e'' t : Tm n} (s : Sem M Γ e e' t) (h : ∀ ρ, Valid M Γ ρ → den M e' ρ = den M e'' ρ) :
    Sem M Γ e e'' t :=
  ⟨fun ρ hv => (s.eq ρ hv).trans (h ρ hv), s.mem, s.dt⟩

theorem conv {e₁ e₂ t₁ t₂ : Tm n} (s : Sem M Γ e₁ e₂ t₁)
    (h : ∀ ρ, Valid M Γ ρ → den M t₁ ρ = den M t₂ ρ) : Sem M Γ e₁ e₂ t₂ :=
  ⟨s.eq, fun ρ hv => h ρ hv ▸ s.mem ρ hv, s.dt⟩

theorem sort {l : Nat} (hl : M.Lv (l + 1)) : Sem M Γ (.sort l) (.sort l) (.sort (l + 1)) :=
  ⟨fun _ _ => rfl, fun _ _ => M.U_mem hl, fun _ _ _ => M.dt_const _ _⟩

theorem subst {m : Nat} {Δ : Ctx m} (σ : Fin n → Tm m) {x y t : Tm n}
    (hσ : ∀ i, Sem M Δ (σ i) (σ i) ((Γ.get i).subst σ)) (s : Sem M Γ x y t) :
    Sem M Δ (x.subst σ) (y.subst σ) (t.subst σ) := by
  have hv : ∀ ρ, Valid M Δ ρ → Valid M Γ fun i => den M (σ i) ρ := fun ρ h i => by
    have := (hσ i).mem ρ h
    rwa [den_subst] at this
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => ?_⟩
  · rw [den_subst, den_subst]
    exact s.eq _ (hv ρ h)
  · rw [den_subst, den_subst]
    exact s.mem _ (hv ρ h)
  · exact M.dt_congr (s.dt (fun e i => den M (σ i) (ρ e)) (fun i => (hσ i).dt ρ hd h) fun e => hv _ (h e))
      fun e => den_subst M x σ (ρ e)

theorem inst {A a : Tm n} {x y t : Tm (n + 1)} (sa : Sem M Γ a a A) (s : Sem M (Γ.snoc A) x y t) :
    Sem M Γ (x.inst a) (y.inst a) (t.inst a) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => ?_⟩
  · rw [den_inst, den_inst]
    exact s.eq _ (valid_ext h (sa.mem ρ h))
  · rw [den_inst, den_inst]
    exact s.mem _ (valid_ext h (sa.mem ρ h))
  · exact M.dt_congr (s.dt (fun e => ext (ρ e) (den M a (ρ e))) (fcases (sa.dt ρ hd h) hd)
      fun e => valid_ext (h e) (sa.mem _ (h e))) fun e => den_inst M x a (ρ e)

theorem wk {A x y t : Tm n} (s : Sem M Γ x y t) : Sem M (Γ.snoc A) x.wk y.wk t.wk := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => ?_⟩
  · rw [den_ren, den_ren]
    exact s.eq _ (valid_tail h)
  · rw [den_ren, den_ren]
    exact s.mem _ (valid_tail h)
  · exact M.dt_congr (s.dt (fun e i => ρ e i.succ) (fun i => hd i.succ) fun e => valid_tail (h e))
      fun e => den_ren M x _ (ρ e)

theorem ctxConv {A₁ A₂ : Tm n} {l : Nat} {x y t : Tm (n + 1)} (sA : Sem M Γ A₁ A₂ (.sort l))
    (s : Sem M (Γ.snoc A₁) x y t) : Sem M (Γ.snoc A₂) x y t := by
  have hv : ∀ ρ, Valid M (Γ.snoc A₂) ρ → Valid M (Γ.snoc A₁) ρ := fun ρ h => by
    have h1 := valid_head h
    rw [← sA.eq _ (valid_tail h)] at h1
    have := valid_ext (valid_tail h) h1
    rwa [ext_eta] at this
  exact ⟨fun ρ h => s.eq ρ (hv ρ h), fun ρ h => s.mem ρ (hv ρ h), fun ρ hd h => s.dt ρ hd fun e => hv _ (h e)⟩

/-- The value of a type of `Sort 0` is a truth value. -/
theorem two {A A' : Tm n} (sA : Sem M Γ A A' (.sort 0)) (ρ : Env S n) (h : Valid M Γ ρ) :
    M.mem (den M A ρ) M.two := M.mem_two (sA.mem ρ h)

/-! ## `Π` -/

theorem pi {l₁ l₂ : Nat} (h₁ : M.Lv l₁) (h₂ : M.Lv l₂) {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)}
    (sA : Sem M Γ A₁ A₂ (.sort l₁)) (sB : Sem M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) :
    Sem M Γ (.pi l₁ l₂ A₁ B₁) (.pi l₁ l₂ A₂ B₂) (.sort (TypeTheory.imax l₁ l₂)) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => ?_⟩
  · show M.piV .small l₂ (den M A₁ ρ) (fun a => den M B₁ (ext ρ a)) =
      M.piV .small l₂ (den M A₂ ρ) (fun a => den M B₂ (ext ρ a))
    rw [← sA.eq ρ h]
    exact M.piV_congr _ _ _ _ _ fun a ha => sB.eq _ (valid_ext h ha)
  · cases l₂ with
    | zero =>
      show M.mem (M.piV .small 0 (den M A₁ ρ) fun a => den M B₁ (ext ρ a)) (M.U 0)
      rw [M.U_zero]
      exact M.pi0_mem _ _ _
    | succ k =>
      exact M.pi_U _ (fun a => den M B₁ (ext ρ a)) h₁ h₂ (sB.base h) (sA.mem ρ h)
        fun a ha => sB.mem _ (valid_ext h ha)
  · exact (M.dt_pi _ l₂ (sA.dt ρ hd h) (sB.under hd h (sA.dt ρ hd h)) :
      M.DT _ fun e => M.piV _ l₂ (den M A₁ (ρ e)) fun a => den M B₁ (ext (ρ e) a))

theorem lam {l₁ l₂ : Nat} {A₁ A₂ : Tm n} {B' B'' b₁ b₂ : Tm (n + 1)} (sA : Sem M Γ A₁ A₂ (.sort l₁))
    (sB : Sem M (Γ.snoc A₁) B' B' (.sort l₂)) (sb : Sem M (Γ.snoc A₁) b₁ b₂ B') :
    Sem M Γ (.lam l₁ l₂ A₁ B' b₁) (.lam l₁ l₂ A₂ B'' b₂) (.pi l₁ l₂ A₁ B') := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => ?_⟩
  · show M.lamV l₂ (den M A₁ ρ) (fun a => den M b₁ (ext ρ a)) =
      M.lamV l₂ (den M A₂ ρ) (fun a => den M b₂ (ext ρ a))
    rw [← sA.eq ρ h]
    exact M.lamV_congr _ _ _ _ fun a ha => sb.eq _ (valid_ext h ha)
  · cases l₂ with
    | zero =>
      show M.mem (M.lamV 0 (den M A₁ ρ) fun a => den M b₁ (ext ρ a))
        (M.piV .small 0 (den M A₁ ρ) fun a => den M B' (ext ρ a))
      rw [M.lamV_zero]
      refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun a ha => ?_⟩
      have h1 := sb.mem _ (valid_ext h ha)
      have h2 : M.mem (den M B' (ext ρ a)) M.two := sB.two _ (valid_ext h ha)
      rw [M.mem_of_two _ _ h2 h1] at h1
      exact h1
    | succ k =>
      exact M.lamV_mem .small k _ (fun a => den M B' (ext ρ a)) (fun a => den M b₁ (ext ρ a)) (sB.base h)
        (sb.base h) (fun a ha => sb.mem _ (valid_ext h ha)) (P_small _ _)
  · exact (M.dt_lam l₂ (sA.dt ρ hd h) (sb.under hd h (sA.dt ρ hd h)) :
      M.DT _ fun e => M.lamV l₂ (den M A₁ (ρ e)) fun a => den M b₁ (ext (ρ e) a))

/-- A member of the value of `Π`. -/
theorem mem_pi {l₁ l₂ : Nat} {A f f' : Tm n} {B' : Tm (n + 1)} (sf : Sem M Γ f f' (.pi l₁ l₂ A B'))
    (ρ : Env S n) (h : Valid M Γ ρ) :
    M.mem (den M f ρ) (M.piV .small l₂ (den M A ρ) fun a => den M B' (ext ρ a)) := sf.mem ρ h

theorem app {l₁ l₂ : Nat} {A : Tm n} {B' : Tm (n + 1)} {f₁ f₂ a₁ a₂ : Tm n}
    (sf : Sem M Γ f₁ f₂ (.pi l₁ l₂ A B')) (sa : Sem M Γ a₁ a₂ A) :
    Sem M Γ (.app l₁ l₂ A B' f₁ a₁) (.app l₁ l₂ A B' f₂ a₂) (B'.inst a₁) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => M.dt_app l₂ (sf.dt ρ hd h) (sa.dt ρ hd h)⟩
  · show M.appV l₂ (den M f₁ ρ) (den M a₁ ρ) = M.appV l₂ (den M f₂ ρ) (den M a₂ ρ)
    rw [sf.eq ρ h, sa.eq ρ h]
  · rw [den_inst]
    cases l₂ with
    | zero =>
      show M.mem (M.appV 0 (den M f₁ ρ) (den M a₁ ρ)) _
      rw [M.appV_zero]
      exact ((M.mem_pi0 _ _ _ _).1 (sf.mem_pi ρ h)).2 _ (sa.mem ρ h)
    | succ k =>
      show M.mem (M.appV (k + 1) (den M f₁ ρ) (den M a₁ ρ)) _
      rw [M.appV_succ]
      exact M.app_mem _ k _ (fun a => den M B' (ext ρ a)) _ _ (sf.mem_pi ρ h) (sa.mem ρ h)

theorem beta {l₁ l₂ : Nat} {A a : Tm n} {B' b : Tm (n + 1)} (sB : Sem M (Γ.snoc A) B' B' (.sort l₂))
    (sb : Sem M (Γ.snoc A) b b B') (sa : Sem M Γ a a A) :
    Sem M Γ (.app l₁ l₂ A B' (.lam l₁ l₂ A B' b) a) (b.inst a) (B'.inst a) :=
  (sa.inst sb).of_eq fun ρ h => by
    rw [den_inst]
    have hm := sa.mem ρ h
    cases l₂ with
    | zero =>
      show M.appV 0 _ _ = _
      rw [M.appV_zero]
      have h1 := sb.mem _ (valid_ext h hm)
      have h2 : M.mem (den M B' (ext ρ (den M a ρ))) M.two := sB.two _ (valid_ext h hm)
      exact (M.mem_of_two _ _ h2 h1).symm
    | succ k =>
      show M.appV (k + 1) (M.lamV (k + 1) (den M A ρ) fun x => den M b (ext ρ x)) (den M a ρ) = _
      rw [M.appV_succ]
      exact M.app_lam k _ (fun x => den M b (ext ρ x)) _ (sb.base h) hm

theorem eta {l₁ l₂ : Nat} {A f : Tm n} {B' B'' : Tm (n + 1)} {A' : Tm (n + 1)} {B₃ : Tm (n + 2)}
    (sf : Sem M Γ f f (.pi l₁ l₂ A B')) :
    Sem M Γ (.lam l₁ l₂ A B'' (.app l₁ l₂ A' B₃ f.wk (.var fz))) f (.pi l₁ l₂ A B') :=
  sf.of_eq fun ρ h => by
    have hf := sf.mem_pi ρ h
    cases l₂ with
    | zero =>
      show M.lamV 0 _ _ = _
      rw [M.lamV_zero]
      exact ((M.mem_pi0 _ _ _ _).1 hf).1.symm
    | succ k =>
      refine Eq.trans (M.lamV_congr _ _ _ _ fun a _ => ?_) (M.lam_app _ k _ _ _ hf)
      show M.appV (k + 1) (den M f.wk (ext ρ a)) a = M.app (den M f ρ) a
      rw [M.appV_succ, den_wk]

theorem proofIrrel {p h₁ h₂ : Tm n} (sp : Sem M Γ p p (.sort 0)) (s₁ : Sem M Γ h₁ h₁ p)
    (s₂ : Sem M Γ h₂ h₂ p) : Sem M Γ h₁ h₂ p :=
  ⟨fun ρ h => (M.mem_of_two _ _ (sp.two ρ h) (s₁.mem ρ h)).trans
      (M.mem_of_two _ _ (sp.two ρ h) (s₂.mem ρ h)).symm, s₁.mem, s₁.dt⟩

theorem zeta {A v r : Tm n} {b : Tm (n + 1)} (s : Sem M Γ (b.inst v) (b.inst v) r) :
    Sem M Γ (.letE A v b) (b.inst v) r := s.of_eq fun ρ _ => (den_inst M b v ρ).symm

/-! ## Equality -/

/-- A term with the value `∅`, of a true proposition. -/
theorem prf {e e' t : Tm n} (h : ∀ ρ, den M e ρ = M.emp) (h' : ∀ ρ, den M e' ρ = M.emp)
    (ht : ∀ ρ, Valid M Γ ρ → M.mem M.emp (den M t ρ)) : Sem M Γ e e' t :=
  ⟨fun ρ _ => (h ρ).trans (h' ρ).symm, fun ρ hv => (h ρ).symm ▸ ht ρ hv,
    fun _ _ _ => M.dt_congr (M.dt_const _ M.emp) fun _ => h _⟩

theorem eqTy {l : Nat} {A₁ A₂ a₁ a₂ b₁ b₂ : Tm n} (sa : Sem M Γ a₁ a₂ A₁) (sb : Sem M Γ b₁ b₂ A₁) :
    Sem M Γ (.eq l A₁ a₁ b₁) (.eq l A₂ a₂ b₂) (.sort 0) :=
  ⟨fun ρ h => by
      show M.tv (den M a₁ ρ = den M b₁ ρ) = M.tv (den M a₂ ρ = den M b₂ ρ)
      rw [sa.eq ρ h, sb.eq ρ h],
    fun ρ _ => by
      show M.mem (M.tv (den M a₁ ρ = den M b₁ ρ)) (M.U 0)
      rw [M.U_zero]
      exact M.tv_mem _,
    fun ρ hd h => M.dt_tv_eq (sa.dt ρ hd h) (sb.dt ρ hd h)⟩

theorem refl {l : Nat} {A₁ A₂ a₁ a₂ : Tm n} : Sem M Γ (.refl l A₁ a₁) (.refl l A₂ a₂) (.eq l A₁ a₁ a₁) :=
  prf (fun _ => rfl) (fun _ => rfl) fun _ _ => M.emp_mem_tv.2 (ret rfl)

theorem eqRec {l₁ l : Nat} {A a : Tm n} {C₁ C₂ : Tm (n + 2)} {r₁ r₂ b₁ b₂ p₁ p₂ : Tm n}
    (sr : Sem M Γ r₁ r₂ (C₁.inst2 a (.refl l₁ A a))) (sp : Sem M Γ p₁ p₂ (.eq l₁ A a b₁)) :
    Sem M Γ (.eqRec l₁ l A a C₁ r₁ b₁ p₁) (.eqRec l₁ l A a C₂ r₂ b₂ p₂) (C₁.inst2 b₁ p₁) := by
  refine ⟨sr.eq, fun ρ h => ?_, sr.dt⟩
  have hm : M.mem (den M p₁ ρ) (M.tv (den M a ρ = den M b₁ ρ)) := sp.mem ρ h
  obtain ⟨h1, h2⟩ := (M.mem_tv _ _).1 hm
  have := M.eq_cl (den M a ρ) (den M b₁ ρ)
  have h2 : den M a ρ = den M b₁ ρ := of_J h2
  have h3 := sr.mem ρ h
  rw [den_inst2] at h3
  rw [den_inst2, ← h2, h1]
  exact h3

/-! ## `Σ` -/

theorem sig {l₁ l₂ : Nat} (h₁ : M.Lv l₁) (h₂ : M.Lv l₂) {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)}
    (sA : Sem M Γ A₁ A₂ (.sort l₁)) (sB : Sem M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) :
    Sem M Γ (.sig l₁ l₂ A₁ B₁) (.sig l₁ l₂ A₂ B₂) (.sort (max 1 (max l₁ l₂))) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => ?_⟩
  · show M.sgV .small (den M A₁ ρ) (fun a => den M B₁ (ext ρ a)) =
      M.sgV .small (den M A₂ ρ) (fun a => den M B₂ (ext ρ a))
    rw [← sA.eq ρ h]
    exact M.sgV_congr _ _ _ _ fun a ha => sB.eq _ (valid_ext h ha)
  · exact M.sg_U _ (fun a => den M B₁ (ext ρ a)) h₁ h₂ (sB.base h) (sA.mem ρ h)
      fun a ha => sB.mem _ (valid_ext h ha)
  · exact (M.dt_sg _ (sA.dt ρ hd h) (sB.under hd h (sA.dt ρ hd h)) :
      M.DT _ fun e => M.sgV _ (den M A₁ (ρ e)) fun a => den M B₁ (ext (ρ e) a))

/-- A member of the value of `Σ`. -/
theorem mem_sg {l₁ l₂ : Nat} {A p p' : Tm n} {B' : Tm (n + 1)} (sp : Sem M Γ p p' (.sig l₁ l₂ A B'))
    (ρ : Env S n) (h : Valid M Γ ρ) :
    M.mem (den M p ρ) (M.sgV .small (den M A ρ) fun a => den M B' (ext ρ a)) := sp.mem ρ h

theorem pair {l₁ l₂ : Nat} {A a₁ a₂ b₁ b₂ : Tm n} {B' : Tm (n + 1)} (sB : Sem M (Γ.snoc A) B' B' (.sort l₂))
    (sa : Sem M Γ a₁ a₂ A) (sb : Sem M Γ b₁ b₂ (B'.inst a₁)) :
    Sem M Γ (.pair l₁ l₂ A B' a₁ b₁) (.pair l₁ l₂ A B' a₂ b₂) (.sig l₁ l₂ A B') :=
  ⟨fun ρ h => by
      show M.pr (den M a₁ ρ) (den M b₁ ρ) = M.pr (den M a₂ ρ) (den M b₂ ρ)
      rw [sa.eq ρ h, sb.eq ρ h],
    fun ρ h => M.pr_mem .small _ (fun a => den M B' (ext ρ a)) _ _ (sB.base h) (sa.mem ρ h) (by
      have := sb.mem ρ h
      rwa [den_inst] at this) (P_small _ _),
    fun ρ hd h => M.dt_pr (sa.dt ρ hd h) (sb.dt ρ hd h)⟩

theorem fst {l₁ l₂ : Nat} {A p₁ p₂ : Tm n} {B' : Tm (n + 1)} (sp : Sem M Γ p₁ p₂ (.sig l₁ l₂ A B')) :
    Sem M Γ (.fst l₁ l₂ A B' p₁) (.fst l₁ l₂ A B' p₂) A :=
  ⟨fun ρ h => congrArg M.fst (sp.eq ρ h), fun ρ h => by
      show M.mem (M.fst (den M p₁ ρ)) (den M A ρ)
      jobtain ⟨a, b, ha, hb, e⟩ := M.sg_sub _ _ _ _ (sp.mem_sg ρ h)
      rw [e, M.fst_pr]
      exact ha,
    fun ρ hd h => M.dt_fst (sp.dt ρ hd h)⟩

theorem snd {l₁ l₂ : Nat} {A p₁ p₂ : Tm n} {B' : Tm (n + 1)} (sp : Sem M Γ p₁ p₂ (.sig l₁ l₂ A B')) :
    Sem M Γ (.snd l₁ l₂ A B' p₁) (.snd l₁ l₂ A B' p₂) (B'.inst (.fst l₁ l₂ A B' p₁)) :=
  ⟨fun ρ h => congrArg M.snd (sp.eq ρ h), fun ρ h => by
      rw [den_inst]
      show M.mem (M.snd (den M p₁ ρ)) (den M B' (ext ρ (M.fst (den M p₁ ρ))))
      jobtain ⟨a, b, ha, hb, e⟩ := M.sg_sub _ _ _ _ (sp.mem_sg ρ h)
      rw [e, M.snd_pr, M.fst_pr]
      exact hb,
    fun ρ hd h => M.dt_snd' (sp.dt ρ hd h)⟩

theorem fstBeta {l₁ l₂ : Nat} {A a b : Tm n} {B' : Tm (n + 1)} (sa : Sem M Γ a a A) :
    Sem M Γ (.fst l₁ l₂ A B' (.pair l₁ l₂ A B' a b)) a A := sa.of_eq fun _ _ => M.fst_pr _ _

theorem sndBeta {l₁ l₂ : Nat} {A a b t : Tm n} {B' : Tm (n + 1)} (sb : Sem M Γ b b t) :
    Sem M Γ (.snd l₁ l₂ A B' (.pair l₁ l₂ A B' a b)) b t := sb.of_eq fun _ _ => M.snd_pr _ _

theorem sigEta {l₁ l₂ : Nat} {A p : Tm n} {B' : Tm (n + 1)} (sp : Sem M Γ p p (.sig l₁ l₂ A B')) :
    Sem M Γ (.pair l₁ l₂ A B' (.fst l₁ l₂ A B' p) (.snd l₁ l₂ A B' p)) p (.sig l₁ l₂ A B') :=
  sp.of_eq fun ρ h => by
    show M.pr (M.fst (den M p ρ)) (M.snd (den M p ρ)) = den M p ρ
    have := M.eq_cl (M.pr (M.fst (den M p ρ)) (M.snd (den M p ρ))) (den M p ρ)
    jobtain ⟨a, b, ha, hb, e⟩ := M.sg_sub _ _ _ _ (sp.mem_sg ρ h)
    rw [e, M.fst_pr, M.snd_pr]

/-! ## Quotients -/

/-- The value of a relation at two members is a truth value. -/
theorem rel_two {l : Nat} {A r r' : Tm n} (sr : Sem M Γ r r' (Tm.relTy l A)) (ρ : Env S n)
    (h : Valid M Γ ρ) {a b : S} (ha : M.mem a (den M A ρ)) (hb : M.mem b (den M A ρ)) :
    M.mem (M.app (M.app (den M r ρ) a) b) M.two := by
  obtain ⟨j, hj⟩ := imax_succ l 0
  have hj : TypeTheory.imax l 1 = j + 1 := hj
  have h1 : M.mem (den M r ρ) (M.piV .small (TypeTheory.imax l 1) (den M A ρ) fun a =>
      M.piV .small (0 + 1) (den M A.wk (ext ρ a)) fun _ => M.U 0) := sr.mem ρ h
  rw [hj] at h1
  have h2 : M.mem (M.app (den M r ρ) a)
      (M.piV .small (0 + 1) (den M A.wk (ext ρ a)) fun _ => M.U 0) :=
    M.app_mem _ j _ (fun a => M.piV .small (0 + 1) (den M A.wk (ext ρ a)) fun _ => M.U 0) _ _ h1 ha
  rw [den_wk] at h2
  exact M.mem_two (M.app_mem _ 0 _ (fun _ => M.U 0) _ _ h2 hb)

/-- The hypothesis of `Quot.lift` in the model. -/
theorem resp {l l₂ : Nat} {A r B' f h : Tm n} (sh : Sem M Γ h h (Tm.respTy l l₂ A r B' f)) (ρ : Env S n)
    (hv : Valid M Γ ρ) : ∀ a b, M.mem a (den M A ρ) → M.mem b (den M A ρ) →
      M.mem M.emp (M.app (M.app (den M r ρ) a) b) →
      M.appV l₂ (den M f ρ) a = M.appV l₂ (den M f ρ) b := by
  intro a b ha hb hab
  have h1 := sh.mem ρ hv
  have h2 := ((M.mem_pi0 _ _ _ _).1 h1).2 a ha
  have h3 := ((M.mem_pi0 _ _ _ _).1 h2).2 b (by rw [den_wk]; exact hb)
  have h4 := ((M.mem_pi0 _ _ _ _).1 h3).2 M.emp (by
    rw [den_relApp, den_wk, den_wk]
    exact hab)
  have h5 : J (M.appV l₂ (den M f.wk.wk.wk (ext (ext (ext ρ a) b) M.emp)) a =
      M.appV l₂ (den M f.wk.wk.wk (ext (ext (ext ρ a) b) M.emp)) b) := M.emp_mem_tv.1 h4
  rw [den_wk, den_wk, den_wk] at h5
  have := M.eq_cl (M.appV l₂ (den M f ρ) a) (M.appV l₂ (den M f ρ) b)
  exact of_J h5

/-- The application of `f` in the type of `Quot.lift`. -/
theorem lift_app {l l₂ : Nat} {A B' f f' : Tm n} (sf : Sem M Γ f f' (.pi l l₂ A B'.wk)) (ρ : Env S n)
    (h : Valid M Γ ρ) {a : S} (ha : M.mem a (den M A ρ)) : M.mem (M.appV l₂ (den M f ρ) a) (den M B' ρ) := by
  have h1 := sf.mem_pi ρ h
  cases l₂ with
  | zero =>
    rw [M.appV_zero]
    have h2 : M.mem M.emp (den M B'.wk (ext ρ a)) := ((M.mem_pi0 _ _ _ _).1 h1).2 a ha
    rwa [den_wk] at h2
  | succ k =>
    rw [M.appV_succ]
    have h2 : M.mem (M.app (den M f ρ) a) (den M B'.wk (ext ρ a)) :=
      M.app_mem _ k _ (fun a => den M B'.wk (ext ρ a)) _ _ h1 ha
    rwa [den_wk] at h2

/-- A member of the value of a quotient. -/
theorem mem_quot {l : Nat} {A r q q' : Tm n} (sq : Sem M Γ q q' (.quot l A r)) (ρ : Env S n)
    (h : Valid M Γ ρ) : M.mem (den M q ρ) (M.quotV .small l (den M A ρ) (den M r ρ)) := sq.mem ρ h

/-- `Quot.lift f h q` is `f y` at a member `y` of `A`. -/
theorem lift_ex {l l₂ : Nat} {A r B' f h q q' : Tm n} (sh : Sem M Γ h h (Tm.respTy l l₂ A r B' f))
    (sq : Sem M Γ q q' (.quot l A r)) (ρ : Env S n) (hv : Valid M Γ ρ) :
    J (∃ y, M.mem y (den M A ρ) ∧ M.liftV l l₂ (den M f ρ) (den M q ρ) = M.appV l₂ (den M f ρ) y) := by
  have hq := sq.mem_quot ρ hv
  cases l with
  | zero =>
    rw [M.quot_zero] at hq
    exact ret ⟨_, hq, M.lift_zero _ _ _⟩
  | succ k =>
    jobtain ⟨a, ha, e⟩ := M.quot_sub _ _ _ _ _ hq
    refine ret ⟨a, ha, ?_⟩
    rw [e]
    exact M.lift_mk k l₂ _ _ _ _ (sh.resp ρ hv) ha

theorem quot {l : Nat} (hl : M.Lv l) {A₁ A₂ r₁ r₂ t : Tm n} (sA : Sem M Γ A₁ A₂ (.sort l))
    (sr : Sem M Γ r₁ r₂ t) : Sem M Γ (.quot l A₁ r₁) (.quot l A₂ r₂) (.sort l) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => M.dt_quot _ l (sA.dt ρ hd h) (sr.dt ρ hd h)⟩
  · show M.quotV .small l (den M A₁ ρ) (den M r₁ ρ) = M.quotV .small l (den M A₂ ρ) (den M r₂ ρ)
    rw [sA.eq ρ h, sr.eq ρ h]
  · cases l with
    | zero =>
      show M.mem (M.quotV .small 0 (den M A₁ ρ) (den M r₁ ρ)) (M.U 0)
      rw [M.quot_zero]
      exact sA.mem ρ h
    | succ k => exact M.quot_U _ _ hl (sA.mem ρ h)

theorem quotMk {l : Nat} {A₁ A₂ r₁ r₂ a₁ a₂ t : Tm n} (sA : Sem M Γ A₁ A₂ (.sort l))
    (sr : Sem M Γ r₁ r₂ t) (sa : Sem M Γ a₁ a₂ A₁) :
    Sem M Γ (.quotMk l A₁ r₁ a₁) (.quotMk l A₂ r₂ a₂) (.quot l A₁ r₁) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_,
    fun ρ hd h => M.dt_mk l (sA.dt ρ hd h) (sr.dt ρ hd h) (sa.dt ρ hd h)⟩
  · show M.mkV l (den M A₁ ρ) (den M r₁ ρ) (den M a₁ ρ) = M.mkV l (den M A₂ ρ) (den M r₂ ρ) (den M a₂ ρ)
    rw [sA.eq ρ h, sr.eq ρ h, sa.eq ρ h]
  · cases l with
    | zero =>
      show M.mem (M.mkV 0 (den M A₁ ρ) (den M r₁ ρ) (den M a₁ ρ))
        (M.quotV .small 0 (den M A₁ ρ) (den M r₁ ρ))
      rw [M.mk_zero, M.quot_zero]
      exact sa.mem ρ h
    | succ k => exact M.mk_mem .small k _ _ _ (sa.mem ρ h) (P_small _ _)

theorem quotSound {l : Nat} {A r a b p : Tm n} (sA : Sem M Γ A A (.sort l))
    (sr : Sem M Γ r r (Tm.relTy l A)) (sa : Sem M Γ a a A) (sb : Sem M Γ b b A)
    (sp : Sem M Γ p p (Tm.relApp l A r a b)) :
    Sem M Γ (.quotSound l A r a b p) (.quotSound l A r a b p)
      (.eq l (.quot l A r) (.quotMk l A r a) (.quotMk l A r b)) :=
  prf (fun _ => rfl) (fun _ => rfl) fun ρ h => by
    refine M.emp_mem_tv.2 ?_
    have ha := sa.mem ρ h
    have hb := sb.mem ρ h
    show J (M.mkV l (den M A ρ) (den M r ρ) (den M a ρ) = M.mkV l (den M A ρ) (den M r ρ) (den M b ρ))
    cases l with
    | zero =>
      have h2 : M.mem (den M A ρ) M.two := sA.two ρ h
      rw [M.mk_zero, M.mk_zero, M.mem_of_two _ _ h2 ha, M.mem_of_two _ _ h2 hb]
      exact ret rfl
    | succ k =>
      have h1 := sp.mem ρ h
      rw [den_relApp] at h1
      rw [M.mem_of_two _ _ (rel_two sr ρ h ha hb) h1] at h1
      exact ret (M.mk_sound k _ _ _ _ ha hb h1)

theorem quotLift {l l₂ : Nat} {A₁ A₂ r₁ r₂ B₁ B₂ f₁ f₂ h q₁ q₂ : Tm n}
    (sf : Sem M Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk)) (sh : Sem M Γ h h (Tm.respTy l l₂ A₁ r₁ B₁ f₁))
    (sq : Sem M Γ q₁ q₂ (.quot l A₁ r₁)) :
    Sem M Γ (.quotLift l l₂ A₁ r₁ B₁ f₁ h q₁) (.quotLift l l₂ A₂ r₂ B₂ f₂ h q₂) B₁ := by
  refine ⟨fun ρ hv => ?_, fun ρ hv => ?_, fun ρ hd hv => M.dt_lift l l₂ (sf.dt ρ hd hv) (sq.dt ρ hd hv)⟩
  · show M.liftV l l₂ (den M f₁ ρ) (den M q₁ ρ) = M.liftV l l₂ (den M f₂ ρ) (den M q₂ ρ)
    rw [sf.eq ρ hv, sq.eq ρ hv]
  · show M.mem (M.liftV l l₂ (den M f₁ ρ) (den M q₁ ρ)) (den M B₁ ρ)
    jobtain ⟨y, hy, e⟩ := lift_ex sh sq ρ hv
    rw [e]
    exact lift_app sf ρ hv hy

theorem quotLiftIota {l l₂ : Nat} {A r B' f h a t : Tm n} {B'' : Tm (n + 1)}
    (sA : Sem M Γ A A (.sort l)) (sr : Sem M Γ r r t) (sf : Sem M Γ f f (.pi l l₂ A B'.wk))
    (sh : Sem M Γ h h (Tm.respTy l l₂ A r B' f)) (sa : Sem M Γ a a A) :
    Sem M Γ (.quotLift l l₂ A r B' f h (.quotMk l A r a)) (.app l l₂ A B'' f a) B' :=
  (quotLift (A₂ := A) (r₂ := r) (B₂ := B') sf sh (quotMk sA sr sa)).eq_right fun ρ hv => by
    show M.liftV l l₂ (den M f ρ) (M.mkV l (den M A ρ) (den M r ρ) (den M a ρ)) =
      M.appV l₂ (den M f ρ) (den M a ρ)
    cases l with
    | zero => rw [M.lift_zero, M.mk_zero]
    | succ k => exact M.lift_mk k l₂ _ _ _ _ (sh.resp ρ hv) (sa.mem ρ hv)

theorem quotInd {l : Nat} {A r h q : Tm n} {β : Tm (n + 1)}
    (sh : Sem M Γ h h (.pi l 0 A (Tm.instMk l A r β))) (sq : Sem M Γ q q (.quot l A r)) :
    Sem M Γ (.quotInd l A r β h q) (.quotInd l A r β h q) (β.inst q) :=
  prf (fun _ => rfl) (fun _ => rfl) fun ρ hv => by
    rw [den_inst]
    have h2 : ∀ a, M.mem a (den M A ρ) → M.mem M.emp (den M (Tm.instMk l A r β) (ext ρ a)) :=
      ((M.mem_pi0 _ _ _ _).1 (sh.mem_pi ρ hv)).2
    have hq' := sq.mem_quot ρ hv
    cases l with
    | zero =>
      rw [M.quot_zero] at hq'
      have h3 := h2 _ hq'
      rw [den_instMk, M.mk_zero] at h3
      exact h3
    | succ k =>
      jobtain ⟨a, ha, e⟩ := M.quot_sub _ _ _ _ _ hq'
      have h3 := h2 a ha
      rw [den_instMk] at h3
      rw [e]
      exact h3

/-! ## Natural numbers -/

theorem nat : Sem M Γ .nat .nat (.sort 1) :=
  ⟨fun _ _ => rfl, fun _ _ => M.om_U, fun _ _ _ => M.dt_const _ _⟩

theorem zero : Sem M Γ .zero .zero .nat :=
  ⟨fun _ _ => rfl, fun _ _ => M.nu_mem 0, fun _ _ _ => M.dt_const _ _⟩

/-- The value of a number is a member of `om`. -/
theorem mem_om {e₁ e₂ : Tm n} (s : Sem M Γ e₁ e₂ .nat) (ρ : Env S n) (h : Valid M Γ ρ) :
    M.mem (den M e₁ ρ) M.om := s.mem ρ h

theorem succ {e₁ e₂ : Tm n} (s : Sem M Γ e₁ e₂ .nat) : Sem M Γ (.succ e₁) (.succ e₂) .nat :=
  ⟨fun ρ h => congrArg M.suc (s.eq ρ h), fun ρ h => M.suc_mem (s.mem_om ρ h),
    fun ρ hd h => M.dt_suc (s.dt ρ hd h)⟩

section Rec

variable {l : Nat} {C : Tm (n + 1)} {z z' : Tm n} {s s' : Tm (n + 2)}
  (sz : Sem M Γ z z' (C.inst .zero)) (ss : Sem M ((Γ.snoc .nat).snoc C) s s' C.instSucc)
include sz ss

omit ss in
theorem rec_start (ρ : Env S n) (h : Valid M Γ ρ) : M.mem (den M z ρ) (den M C (ext ρ M.emp)) := by
  have := sz.mem ρ h
  rwa [den_inst] at this

omit sz in
theorem rec_step (ρ : Env S n) (h : Valid M Γ ρ) (m : S) (hm : M.mem m M.om) (x : S)
    (hx : M.mem x (den M C (ext ρ m))) :
    M.mem (den M s (ext (ext ρ m) x)) (den M C (ext ρ (M.suc m))) := by
  have := ss.mem _ (valid_ext (valid_ext (A := .nat) h hm) hx)
  rwa [den_instSucc] at this

theorem natRec {C₁ C₂ : Tm (n + 1)} (sC : Sem M (Γ.snoc .nat) C C₁ (.sort l)) {e e' : Tm n}
    (se : Sem M Γ e e' .nat) :
    Sem M Γ (.natRec l C z s e) (.natRec l C₂ z' s' e') (C.inst e) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun {E V} ρ hd h => ?_⟩
  · show M.recV (den M z ρ) _ (den M e ρ) = M.recV (den M z' ρ) _ (den M e' ρ)
    rw [← se.eq ρ h]
    exact M.recV_congr (C := fun m => den M C (ext ρ m)) (sz.eq ρ h) (rec_start sz ρ h)
      (rec_step ss ρ h) (fun m hm x hx => ss.eq _ (valid_ext (valid_ext (A := .nat) h hm) hx))
      (se.mem_om ρ h)
  · rw [den_inst]
    exact M.recV_mem (C := fun m => den M C (ext ρ m)) (rec_start sz ρ h) (rec_step ss ρ h)
      (se.mem_om ρ h)
  · have hC' := sC.under hd h (M.dt_const V M.om)
    refine M.dt_rec (C := fun e m => den M C (ext (ρ e) m))
      (s := fun e m x => den M s (ext (ext (ρ e) m) x)) (sz.dt ρ hd h) (se.dt ρ hd h)
      (fun e => se.mem_om _ (h e)) hC' ?_ (fun e => rec_start sz _ (h e)) fun e => rec_step ss _ (h e)
    exact ss.under (ρ := fun p : Ext M.mem fun _ : E => M.om => ext (ρ p.1.1) p.1.2)
      (fcases (M.dt_snd (M.dt_const V M.om)) fun i => M.dt_wk (hd i) _)
      (fun p => valid_ext (A := .nat) (h _) p.2) hC'

omit ss in
theorem iotaZero : Sem M Γ (.natRec l C z s .zero) z (C.inst .zero) :=
  (sz.trans sz.symm).of_eq fun ρ _ => M.recV_nu (den M z ρ) (fun m v => den M s (ext (ext ρ m) v)) 0

theorem iotaSucc {C₁ : Tm (n + 1)} (sC : Sem M (Γ.snoc .nat) C C₁ (.sort l)) {e : Tm n}
    (se : Sem M Γ e e .nat) :
    Sem M Γ (.natRec l C z s (.succ e)) (s.inst2 e (.natRec l C z s e)) (C.inst (.succ e)) := by
  have h1 := natRec sz ss sC (C₂ := C) (e := .succ e) se.succ
  refine ⟨fun ρ h => ?_, h1.mem, h1.dt⟩
  rw [den_inst2]
  exact M.recV_succ _ _ (se.mem_om ρ h)

end Rec

/-! ## Sums and the unit type -/

theorem sum {l : Nat} (h1 : 1 ≤ l) (hl : M.Lv l) {A₁ A₂ B₁ B₂ : Tm n} (sA : Sem M Γ A₁ A₂ (.sort l))
    (sB : Sem M Γ B₁ B₂ (.sort l)) : Sem M Γ (.sum l A₁ B₁) (.sum l A₂ B₂) (.sort l) :=
  ⟨fun ρ h => by
      show M.sumV .small (den M A₁ ρ) (den M B₁ ρ) = M.sumV .small (den M A₂ ρ) (den M B₂ ρ)
      rw [sA.eq ρ h, sB.eq ρ h],
    fun ρ h => M.sum_U _ _ h1 hl (sA.mem ρ h) (sB.mem ρ h),
    fun ρ hd h => M.dt_sum _ (sA.dt ρ hd h) (sB.dt ρ hd h)⟩

theorem inl {l : Nat} {A₁ A₂ B₁ B₂ a₁ a₂ : Tm n} (sa : Sem M Γ a₁ a₂ A₁) :
    Sem M Γ (.inl l A₁ B₁ a₁) (.inl l A₂ B₂ a₂) (.sum l A₁ B₁) :=
  ⟨fun ρ h => congrArg (M.pr M.emp) (sa.eq ρ h),
    fun ρ h => M.inl_mem .small _ _ _ (sa.mem ρ h) (P_small _ _),
    fun ρ hd h => M.dt_pr (M.dt_const _ _) (sa.dt ρ hd h)⟩

theorem inr {l : Nat} {A₁ A₂ B₁ B₂ b₁ b₂ : Tm n} (sb : Sem M Γ b₁ b₂ B₁) :
    Sem M Γ (.inr l A₁ B₁ b₁) (.inr l A₂ B₂ b₂) (.sum l A₁ B₁) :=
  ⟨fun ρ h => congrArg (M.pr M.one) (sb.eq ρ h),
    fun ρ h => M.inr_mem .small _ _ _ (sb.mem ρ h) (P_small _ _),
    fun ρ hd h => M.dt_pr (M.dt_const _ _) (sb.dt ρ hd h)⟩

section Sum

variable {l l' : Nat} {A B' : Tm n} {C c₁ c₁' c₂ c₂' : Tm (n + 1)}
  (sA : Sem M Γ A A (.sort l)) (sB : Sem M Γ B' B' (.sort l))
  (s₁ : Sem M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B' C))
  (s₂ : Sem M (Γ.snoc B') c₂ c₂' (Tm.instInr l A B' C))
include sA sB s₁ s₂

theorem sumRec {C' : Tm (n + 1)} {e e' : Tm n} (se : Sem M Γ e e' (.sum l A B')) :
    Sem M Γ (.sumRec l l' A B' C c₁ c₂ e) (.sumRec l l' A B' C' c₁' c₂' e') (C.inst e) := by
  refine ⟨fun ρ h => ?_, fun ρ h => ?_, fun ρ hd h => ?_⟩
  · show M.caseV (den M A ρ) (den M B' ρ) (fun a => den M c₁ (ext ρ a)) (fun b => den M c₂ (ext ρ b))
        (den M e ρ) =
      M.caseV (den M A ρ) (den M B' ρ) (fun a => den M c₁' (ext ρ a)) (fun b => den M c₂' (ext ρ b))
        (den M e' ρ)
    rw [← se.eq ρ h]
    exact M.caseV_congr _ _ _ _ _ _ _ (fun a ha => s₁.eq _ (valid_ext h ha))
      fun b hb => s₂.eq _ (valid_ext h hb)
  · rw [den_inst]
    show M.mem (M.caseV (den M A ρ) (den M B' ρ) (fun a => den M c₁ (ext ρ a))
      (fun b => den M c₂ (ext ρ b)) (den M e ρ)) _
    have hm : M.mem (den M e ρ) (M.sumV .small (den M A ρ) (den M B' ρ)) := se.mem ρ h
    jcases M.sum_sub _ _ _ _ hm with ⟨a, ha, e1⟩ | ⟨b, hb, e1⟩
    · rw [e1, M.case_inl _ _ _ _ _ ha]
      have := s₁.mem _ (valid_ext h ha)
      rwa [den_instInl] at this
    · rw [e1, M.case_inr _ _ _ _ _ hb]
      have := s₂.mem _ (valid_ext h hb)
      rwa [den_instInr] at this
  · exact M.dt_case (c₁ := fun e a => den M c₁ (ext (ρ e) a)) (c₂ := fun e b => den M c₂ (ext (ρ e) b))
      (sA.dt ρ hd h) (sB.dt ρ hd h) (se.dt ρ hd h) (s₁.under hd h (sA.dt ρ hd h))
      (s₂.under hd h (sB.dt ρ hd h))

theorem iotaInl {a : Tm n} (sa : Sem M Γ a a A) :
    Sem M Γ (.sumRec l l' A B' C c₁ c₂ (.inl l A B' a)) (c₁.inst a) (C.inst (.inl l A B' a)) := by
  have h := sumRec (l' := l') sA sB s₁ s₂ (C' := C) (inl (l := l) (A₂ := A) (B₁ := B') (B₂ := B') sa)
  refine ⟨fun ρ hv => ?_, h.mem, h.dt⟩
  rw [den_inst]
  exact M.case_inl _ _ _ _ _ (sa.mem ρ hv)

theorem iotaInr {b : Tm n} (sb : Sem M Γ b b B') :
    Sem M Γ (.sumRec l l' A B' C c₁ c₂ (.inr l A B' b)) (c₂.inst b) (C.inst (.inr l A B' b)) := by
  have h := sumRec (l' := l') sA sB s₁ s₂ (C' := C) (inr (l := l) (A₁ := A) (A₂ := A) (B₂ := B') sb)
  refine ⟨fun ρ hv => ?_, h.mem, h.dt⟩
  rw [den_inst]
  exact M.case_inr _ _ _ _ _ (sb.mem ρ hv)

end Sum

theorem unit {l : Nat} (h1 : 1 ≤ l) (hl : M.Lv l) : Sem M Γ (.unit l) (.unit l) (.sort l) :=
  ⟨fun _ _ => rfl, fun _ _ => M.one_U h1 hl, fun _ _ _ => M.dt_const _ _⟩

theorem star {l : Nat} : Sem M Γ (.star l) (.star l) (.unit l) :=
  prf (fun _ => rfl) (fun _ => rfl) fun _ _ => (M.mem_one _).2 rfl

theorem unitEta {l : Nat} {e : Tm n} (s : Sem M Γ e e (.unit l)) : Sem M Γ e (.star l) (.unit l) :=
  ⟨fun ρ h => (M.mem_one _).1 (s.mem ρ h), s.mem, s.dt⟩

end Sem

/-! ## Soundness -/

/-- **Soundness of the core in a frame with universes, over the modality**: a derivation whose levels `l` satisfy
`l + 2 < N` is valid in every frame in which the levels `l + 1` with `l + 2 < N` are valid. -/
theorem sound {N : Nat} (hN : ∀ l, l + 2 < N → M.Lv (l + 1)) {n : Nat} {Γ : Ctx n}
    {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) : d.Bounded N → Sem M Γ e₁ e₂ t := by
  have hN' : ∀ {l}, l + 2 < N → M.Lv l := fun h => M.lv_pred (hN _ h)
  induction d with
  | var i l d _ => intro _; exact Sem.var i
  | symm d ih => intro h; exact (ih h).symm
  | trans d₁ d₂ ih₁ ih₂ => intro h; exact (ih₁ h.1).trans (ih₂ h.2)
  | sortDF l => intro h; exact Sem.sort (hN l h)
  | piDF l₁ l₂ dA dB₁ dB₂ ihA ihB _ =>
    rintro ⟨h₁, h₂, hA, hB, _⟩
    exact Sem.pi (hN' h₁) (hN' h₂) (ihA hA) (ihB hB)
  | lamDF l₁ l₂ dA dB₁ dB₂ db₁ db₂ ihA ihB _ ihb _ =>
    rintro ⟨h₁, h₂, hA, hB, _, hb, _⟩
    exact Sem.lam (ihA hA) (ihB hB) (ihb hb)
  | appDF l₁ l₂ dA dB df da ihA ihB ihf iha =>
    rintro ⟨h₁, h₂, hA, hB, hf, ha⟩
    exact Sem.app (ihf hf) (iha ha)
  | defeqDF l dt d iht ih =>
    rintro ⟨_, ht, h⟩
    exact (ih h).conv (iht ht).eq
  | beta l₁ l₂ dA dB db da _ ihB ihb iha =>
    rintro ⟨_, h₂, _, hB, hb, ha⟩
    exact Sem.beta (ihB hB) (ihb hb) (iha ha)
  | eta l₁ l₂ dA dB df ihA ihB ihf =>
    rintro ⟨h₁, h₂, hA, hB, hf⟩
    exact Sem.eta (ihf hf)
  | proofIrrel dp d₁ d₂ ihp ih₁ ih₂ =>
    rintro ⟨_, hp, h₁, h₂⟩
    exact Sem.proofIrrel (ihp hp) (ih₁ h₁) (ih₂ h₂)
  | zeta l₁ l₂ dA dv dr db _ _ _ ihb =>
    rintro ⟨_, _, _, _, _, hb⟩
    exact Sem.zeta (ihb hb)
  | eqDF l dA da db _ iha ihb =>
    rintro ⟨_, _, ha, hb⟩
    exact Sem.eqTy (iha ha) (ihb hb)
  | reflDF l dA da _ _ => intro _; exact Sem.refl
  | eqRecDF l₁ l dA da dC dr db dp _ _ _ ihr _ ihp =>
    rintro ⟨_, _, _, _, _, hr, _, hp⟩
    exact Sem.eqRec (ihr hr) (ihp hp)
  | eqIota l₁ l dA da dC dr _ _ _ ihr =>
    rintro ⟨_, _, _, _, _, hr⟩
    exact (ihr hr).of_eq fun _ _ => rfl
  | sigDF l₁ l₂ dA dB₁ dB₂ ihA ihB _ =>
    rintro ⟨h₁, h₂, _, hA, hB, _⟩
    exact Sem.sig (hN' h₁) (hN' h₂) (ihA hA) (ihB hB)
  | pairDF l₁ l₂ dA dB da db _ ihB iha ihb =>
    rintro ⟨_, _, _, _, hB, ha, hb⟩
    exact Sem.pair (ihB hB) (iha ha) (ihb hb)
  | fstDF l₁ l₂ dA dB dp _ ihB ihp =>
    rintro ⟨_, _, _, _, hB, hp⟩
    exact Sem.fst (ihp hp)
  | sndDF l₁ l₂ dA dB dp _ ihB ihp =>
    rintro ⟨_, _, _, _, hB, hp⟩
    exact Sem.snd (ihp hp)
  | fstBeta l₁ l₂ dA dB da db _ _ iha _ =>
    rintro ⟨_, _, _, _, _, ha, _⟩
    exact Sem.fstBeta (iha ha)
  | sndBeta l₁ l₂ dA dB da db _ _ _ ihb =>
    rintro ⟨_, _, _, _, _, _, hb⟩
    exact Sem.sndBeta (ihb hb)
  | sigEta l₁ l₂ dA dB dp _ ihB ihp =>
    rintro ⟨_, _, _, _, hB, hp⟩
    exact Sem.sigEta (ihp hp)
  | quotDF l dA dr ihA ihr =>
    rintro ⟨h, _, hA, hr⟩
    exact Sem.quot (hN' h) (ihA hA) (ihr hr)
  | quotMkDF l dA dr da ihA ihr iha =>
    rintro ⟨h, _, hA, hr, ha⟩
    exact Sem.quotMk (ihA hA) (ihr hr) (iha ha)
  | quotSoundDF l dA dr da db dp ihA ihr iha ihb ihp =>
    rintro ⟨h, _, hA, hr, ha, hb, hp⟩
    exact Sem.quotSound (ihA hA) (ihr hr) (iha ha) (ihb hb) (ihp hp)
  | quotLiftDF l l₂ dA dr dB df dh dq ihA _ ihB ihf ihh ihq =>
    rintro ⟨h, _, h₂, hA, _, hB, hf, hh, hq⟩
    exact Sem.quotLift (ihf hf) (ihh hh) (ihq hq)
  | quotIndDF l dA dr dβ dh dq ihA _ _ ihh ihq =>
    rintro ⟨h, _, hA, _, _, hh, hq⟩
    exact Sem.quotInd (ihh hh) (ihq hq)
  | quotLiftIota l l₂ dA dr dB df dh da ihA ihr ihB ihf ihh iha =>
    rintro ⟨h, _, h₂, hA, hr, hB, hf, hh, ha⟩
    exact Sem.quotLiftIota (ihA hA) (ihr hr) (ihf hf) (ihh hh) (iha ha)
  | natDF => intro _; exact Sem.nat
  | zeroDF => intro _; exact Sem.zero
  | succDF d ih => intro h; exact (ih h.2).succ
  | recDF l dC dz ds de ihC ihz ihs ihe =>
    rintro ⟨_, h, hC, hz, hs, he⟩
    exact Sem.natRec (ihz hz) (ihs hs) (ihC hC) (ihe he)
  | iotaZero l dC dz ds _ ihz _ =>
    rintro ⟨_, _, _, hz, _⟩
    exact Sem.iotaZero (ihz hz)
  | iotaSucc l dC dz ds de ihC ihz ihs ihe =>
    rintro ⟨_, h, hC, hz, hs, he⟩
    exact Sem.iotaSucc (ihz hz) (ihs hs) (ihC hC) (ihe he)
  | sumDF l h1 dA dB ihA ihB =>
    rintro ⟨h, hA, hB⟩
    exact Sem.sum h1 (hN' h) (ihA hA) (ihB hB)
  | inlDF l _ dA dB da _ _ iha =>
    rintro ⟨_, _, _, ha⟩
    exact Sem.inl (iha ha)
  | inrDF l _ dA dB db _ _ ihb =>
    rintro ⟨_, _, _, hb⟩
    exact Sem.inr (ihb hb)
  | sumRecDF l l' _ dA dB dC dc₁ dc₂ de ihA ihB _ ih₁ ih₂ ihe =>
    rintro ⟨_, _, hA, hB, _, h₁, h₂, he⟩
    exact Sem.sumRec (ihA hA) (ihB hB) (ih₁ h₁) (ih₂ h₂) (ihe he)
  | iotaInl l l' _ dA dB dC dc₁ dc₂ da ihA ihB _ ih₁ ih₂ iha =>
    rintro ⟨_, _, hA, hB, _, h₁, h₂, ha⟩
    exact Sem.iotaInl (ihA hA) (ihB hB) (ih₁ h₁) (ih₂ h₂) (iha ha)
  | iotaInr l l' _ dA dB dC dc₁ dc₂ db ihA ihB _ ih₁ ih₂ ihb =>
    rintro ⟨_, _, hA, hB, _, h₁, h₂, hb⟩
    exact Sem.iotaInr (ihA hA) (ihB hB) (ih₁ h₁) (ih₂ h₂) (ihb hb)
  | unitDF l h1 => intro h; exact Sem.unit h1 (hN' h)
  | starDF l _ => intro _; exact Sem.star
  | unitEta l _ d ih => intro h; exact (ih h.2).unitEta
  | appAnn l₁ l₂ dA dB d _ _ ih =>
    rintro ⟨_, _, _, _, h⟩
    exact (ih h).eq_right fun _ _ => rfl
  | lamAnn l₁ l₂ dA dB d ihA _ ih =>
    rintro ⟨_, _, hA, _, h⟩
    exact (ih h).eq_right fun ρ hv => by simp only [den, (ihA hA).eq ρ hv]
  | sumRecAnn l l' dA dB d ihA ihB ih =>
    rintro ⟨_, _, hA, hB, h⟩
    exact (ih h).eq_right fun ρ hv => by simp only [den, (ihA hA).eq ρ hv, (ihB hB).eq ρ hv]
  | annCoh hx hy hs dx dy ihx _ =>
    rintro ⟨h, _⟩
    exact ⟨fun ρ _ => (den_skel M _ ρ).symm.trans ((congrArg (fun e => den M e ρ) hs).trans (den_skel M _ ρ)),
      (ihx h).mem, (ihx h).dt⟩
  | annCohSig hx hy hs dx dy ihx _ =>
    rintro ⟨h, _⟩
    exact ⟨fun ρ _ => (den_skelSig M _ ρ).symm.trans
      ((congrArg (fun e => den M e ρ) hs).trans (den_skelSig M _ ρ)), (ihx h).mem, (ihx h).dt⟩
  | annCohQ hx hy hs dx dy ihx _ =>
    rintro ⟨h, _⟩
    exact ⟨fun ρ _ => (den_skelQ M _ ρ).symm.trans
      ((congrArg (fun e => den M e ρ) hs).trans (den_skelQ M _ ρ)), (ihx h).mem, (ihx h).dt⟩
  | wkDF l dA d _ ih => intro h; exact (ih h.2.2).wk
  | instDF da d iha ih => intro h; exact (iha h.1).inst (ih h.2)
  | ctxConv l dA d ihA ih => intro h; exact (ihA h.2.1).ctxConv (ih h.2.2)
  | substDF σ dσ d ihσ ih => intro h; exact Sem.subst σ (fun i => ihσ i (h.1 i)) (ih h.2)

end Constructive.Universes
