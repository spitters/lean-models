/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Pi

/-!
# The rules of the quotients over the interface

The rule lemmas of `Sem` (equal values, membership, definability, **majorant**) for `quotDF`, `quotMkDF`,
`quotSoundDF`, `quotLiftDF`, `quotIndDF`, `quotLiftIota`. Write `e*` for the majorant of a term `e`.

* `Sem.quot`: the majorant of `Quot r` at `Type` is `nxt² A*` (a class is a subset of `A`).
* `Sem.quotMk`: the majorant of `Quot.mk r a` at the shape `quot ρ` is the majorant of `a`, which is a member of
  its class.
* `Sem.quotLift`: the majorant of `Quot.lift f h q` into a type of level `2` is `f* q*`: the majorant of `q`
  bounds a member `y` of the class `q`, and `Quot.lift f h q` is `f y`. Below level `2` of `A` the majorant of
  the argument is `bot`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {Bt : Type u} {M : GFrame S Bt}

/-! ## The shape of a quotient -/

theorem rsh_quot_small {n : Nat} {l : Nat} {A r : Tm n} (h : l ≠ 2) : rsh (.quot l A r) = .small := by
  show toR (if l = 2 then Sh.quot (sh A) else Sh.small) = .small
  split
  · exact absurd ‹_› h
  · rfl

theorem rsh_quot2 {n : Nat} {A r : Tm n} : rsh (.quot 2 A r) = .quot (rsh A) := rfl

theorem rsh_quot_congr {n : Nat} {l : Nat} {A₁ A₂ r₁ r₂ : Tm n} (hA : sh A₁ = sh A₂) :
    rsh (.quot l A₁ r₁) = rsh (.quot l A₂ r₂) := by
  show toR (sh (.quot l A₁ r₁)) = toR (sh (.quot l A₂ r₂))
  rw [sh_quot, sh_quot, hA]

/-! ## The values of the auxiliary terms -/

/-- The value of `r a b`. -/
theorem den_relApp {n : Nat} {l : Nat} (A r a b : Tm n) (ρ : Env S n) :
    den M (Tm.relApp l A r a b) ρ = M.app (M.app (den M r ρ) (den M a ρ)) (den M b ρ) := by
  obtain ⟨j, hj⟩ := imax_succ l 0
  have hj : TypeTheory.imax l 1 = j + 1 := hj
  show M.appV (0 + 1) (M.appV (TypeTheory.imax l 1) (den M r ρ) (den M a ρ)) (den M b ρ) = _
  rw [hj, M.appV_succ, M.appV_succ]

/-- The value of a motive at the class of the variable. -/
theorem den_instMk {n : Nat} {l : Nat} (A r : Tm n) (β : Tm (n + 1)) (ρ : Env S n) (a : S) :
    den M (Tm.instMk l A r β) (ext ρ a) = den M β (ext ρ (M.mkV l (den M A ρ) (den M r ρ) a)) :=
  (den_subst M β _ (fcases rfl fun _ => rfl) _).trans (congrArg (den M β) (env_eq (by
    show M.mkV l (den M A.wk (ext ρ a)) (den M r.wk (ext ρ a)) a = _
    rw [den_wk, den_wk]
    rfl) fun _ => rfl))

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-- The value of a relation at two members is a truth value. -/
theorem rel_two {l : Nat} {A r r' : Tm n} (sr : Sem M Γ r r' (Tm.relTy l A)) (ρ : Env S n)
    (h : Valid M Γ ρ) {a b : S} (ha : M.mem a (den M A ρ)) (hb : M.mem b (den M A ρ)) :
    M.mem (M.app (M.app (den M r ρ) a) b) M.two := by
  obtain ⟨j, hj⟩ := imax_succ l 0
  have hj : TypeTheory.imax l 1 = j + 1 := hj
  have h1 : M.mem (den M r ρ) (M.piV (rsh (Tm.relTy l A)) (TypeTheory.imax l 1) (den M A ρ) fun a =>
      M.piV (rsh (.pi l 1 A.wk (.sort 0))) (0 + 1) (den M A.wk (ext ρ a)) fun _ => M.two) :=
    sr.mem ρ h fun k e => by cases e
  rw [hj] at h1
  have h2 : M.mem (M.app (den M r ρ) a)
      (M.piV (rsh (.pi l 1 A.wk (.sort 0))) (0 + 1) (den M A.wk (ext ρ a)) fun _ => M.two) :=
    M.app_mem _ j _ (fun a => M.piV (rsh (.pi l 1 A.wk (.sort 0))) (0 + 1) (den M A.wk (ext ρ a))
      fun _ => M.two) _ _ h1 ha
  rw [den_wk] at h2
  exact M.app_mem _ 0 _ (fun _ => M.two) _ _ h2 hb

/-- The hypothesis of `Quot.lift` in the model: `f` has equal values at related members of `A`. -/
theorem resp {l l₂ : Nat} {A r B f h : Tm n} (sh : Sem M Γ h h (Tm.respTy l l₂ A r B f)) (ρ : Env S n)
    (hv : Valid M Γ ρ) : ∀ a b, M.mem a (den M A ρ) → M.mem b (den M A ρ) →
      M.mem M.emp (M.app (M.app (den M r ρ) a) b) →
      M.appV l₂ (den M f ρ) a = M.appV l₂ (den M f ρ) b := by
  intro a b ha hb hab
  have h1 := sh.mem ρ hv fun k e => by cases e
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

/-- The value of `f : A → B` at a member of `A` is a member of `B`. -/
theorem lift_app {l l₂ : Nat} {A B f f' : Tm n} (sf : Sem M Γ f f' (.pi l l₂ A B.wk)) (ρ : Env S n)
    (h : Valid M Γ ρ) {a : S} (ha : M.mem a (den M A ρ)) : M.mem (M.appV l₂ (den M f ρ) a) (den M B ρ) := by
  have h1 : M.mem (den M f ρ) (M.piV (rsh (.pi l l₂ A B.wk)) l₂ (den M A ρ) fun a => den M B.wk (ext ρ a)) :=
    sf.mem ρ h fun k e => by cases e
  cases l₂ with
  | zero =>
    rw [M.appV_zero]
    have h2 : M.mem M.emp (den M B.wk (ext ρ a)) := ((M.mem_pi0 _ _ _ _).1 h1).2 a ha
    rwa [den_wk] at h2
  | succ k =>
    rw [M.appV_succ]
    have h2 : M.mem (M.app (den M f ρ) a) (den M B.wk (ext ρ a)) :=
      M.app_mem _ k _ (fun a => den M B.wk (ext ρ a)) _ _ h1 ha
    rwa [den_wk] at h2

/-- From level `1` on: a member `y` of the class `q` is a member of `A`, and `Quot.lift f h q` is `f y`, under the
modality. -/
theorem lift_rep {l l₂ : Nat} {A r B f h q q' : Tm n} (sh : Sem M Γ h h (Tm.respTy (l + 1) l₂ A r B f))
    (sq : Sem M Γ q q' (.quot (l + 1) A r)) (ρ : Env S n) (hv : Valid M Γ ρ) {y : S}
    (hy : M.mem y (den M q ρ)) :
    J (M.mem y (den M A ρ) ∧ M.liftV (l + 1) l₂ (den M f ρ) (den M q ρ) = M.appV l₂ (den M f ρ) y) := by
  have hq : M.mem (den M q ρ) (M.quotV (rsh (.quot (l + 1) A r)) (l + 1) (den M A ρ) (den M r ρ)) :=
    sq.mem ρ hv fun k e => by cases e
  jobtain ⟨a, ha, e⟩ := M.quot_sub _ _ _ _ _ hq
  rw [e] at hy
  obtain ⟨hyA, e'⟩ := M.mk_rep _ _ _ _ _ ha hy
  refine ret ⟨hyA, ?_⟩
  rw [e, ← e']
  exact M.lift_mk l l₂ _ _ _ _ (sh.resp ρ hv) hyA

/-- `Quot.lift f h q` is `f y` for some member `y` of `A`, under the modality. -/
theorem lift_ex {l l₂ : Nat} {A r B f h q q' : Tm n} (sh : Sem M Γ h h (Tm.respTy l l₂ A r B f))
    (sq : Sem M Γ q q' (.quot l A r)) (ρ : Env S n) (hv : Valid M Γ ρ) :
    J (∃ y, M.mem y (den M A ρ) ∧ M.liftV l l₂ (den M f ρ) (den M q ρ) = M.appV l₂ (den M f ρ) y) := by
  have hq : M.mem (den M q ρ) (M.quotV (rsh (.quot l A r)) l (den M A ρ) (den M r ρ)) :=
    sq.mem ρ hv fun k e => by cases e
  cases l with
  | zero =>
    rw [M.quot_zero] at hq
    exact ret ⟨_, hq, M.lift_zero _ _ _⟩
  | succ k =>
    jobtain ⟨a, ha, e⟩ := M.quot_sub _ _ _ _ _ hq
    refine ret ⟨a, ha, ?_⟩
    rw [e]
    exact M.lift_mk k l₂ _ _ _ _ (sh.resp ρ hv) ha

/-! ## The rules -/

/-- **`quotDF`.** -/
theorem quot {l : Nat} {A₁ A₂ r₁ r₂ t : Tm n} (hA : sh A₁ = sh A₂) (sA : Sem M Γ A₁ A₂ (.sort l))
    (sr : Sem M Γ r₁ r₂ t) : Sem M Γ (.quot l A₁ r₁) (.quot l A₂ r₂) (.sort l) := by
  refine ⟨fun ρ h => ?_, fun ρ h ht => ?_, fun ρ hd h => ?_, ?_⟩
  · show M.quotV (rsh (.quot l A₁ r₁)) l (den M A₁ ρ) (den M r₁ ρ) =
      M.quotV (rsh (.quot l A₂ r₂)) l (den M A₂ ρ) (den M r₂ ρ)
    rw [rsh_quot_congr (r₁ := r₁) (r₂ := r₂) hA, sA.eq ρ h, sr.eq ρ h]
  · cases l with
    | zero =>
      show M.mem (M.quotV (rsh (.quot 0 A₁ r₁)) 0 (den M A₁ ρ) (den M r₁ ρ)) M.two
      rw [M.quot_zero]
      exact sA.mem ρ h ht
    | succ k => exact absurd rfl (ht k)
  · exact M.dt_quot _ l (sA.dt ρ hd h) (sr.dt ρ hd h)
  · cases Nat.decEq l 1 with
    | isFalse h1 => exact Maj.small (rsh_sort_ne h1)
    | isTrue h1 =>
      subst h1
      obtain ⟨cA, hcA⟩ : ∃ cA : Sk Bt (csh Γ) .ty, ∀ ρ δ, Valid M Γ ρ ∧ EnvBd M Γ ρ δ →
          (cA.den M.toBase δ).P (den M A₁ ρ) := sA.maj
      refine Maj.cast (show RSh.ty = rsh (.sort 1) from rfl) ⟨.nxt (.nxt cA), fun ρ δ k => ?_⟩
      intro c hc y hy
      show (cA.den M.toBase δ).P y
      have := (cA.den M.toBase δ).cl y
      have hc : M.mem c (M.quotV (rsh (.quot 1 A₁ r₁)) (0 + 1) (den M A₁ ρ) (den M r₁ ρ)) := hc
      jobtain ⟨a, ha, e⟩ := M.quot_sub _ _ _ _ _ hc
      rw [e] at hy
      exact (cA.den M.toBase δ).trans _ _ (hcA ρ δ k) (M.mk_rep _ _ _ _ _ ha hy).1

/-- **`quotMkDF`.** -/
theorem quotMk {l : Nat} {A₁ A₂ r₁ r₂ a₁ a₂ t : Tm n} (hA : ∀ k, A₁ ≠ .sort (k + 2))
    (sA : Sem M Γ A₁ A₂ (.sort l)) (sr : Sem M Γ r₁ r₂ t) (sa : Sem M Γ a₁ a₂ A₁) :
    Sem M Γ (.quotMk l A₁ r₁ a₁) (.quotMk l A₂ r₂ a₂) (.quot l A₁ r₁) := by
  have hmaj : Maj M Γ (rsh (.quot l A₁ r₁)) (den M (.quotMk l A₁ r₁ a₁)) := by
    cases Nat.decEq l 2 with
    | isFalse h2 => exact Maj.small (rsh_quot_small h2)
    | isTrue h2 =>
      subst h2
      obtain ⟨ca, hca⟩ := sa.maj
      refine Maj.cast (show RSh.quot (rsh A₁) = rsh (.quot 2 A₁ r₁) from rfl) ⟨ca, fun ρ δ k => ?_⟩
      show J (∃ y, M.mem y (M.mkV (1 + 1) (den M A₁ ρ) (den M r₁ ρ) (den M a₁ ρ)) ∧
        Bd M.toBase (rsh A₁) (ca.den M.toBase δ) y)
      exact ret ⟨_, M.mk_self _ _ _ _ (sa.mem' hA ρ k.1), hca ρ δ k⟩
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_,
    fun ρ hd h => M.dt_mk l (sA.dt ρ hd h) (sr.dt ρ hd h) (sa.dt ρ hd h), hmaj⟩
  · show M.mkV l (den M A₁ ρ) (den M r₁ ρ) (den M a₁ ρ) = M.mkV l (den M A₂ ρ) (den M r₂ ρ) (den M a₂ ρ)
    rw [sA.eq ρ h, sr.eq ρ h, sa.eq ρ h]
  · cases l with
    | zero =>
      show M.mem (M.mkV 0 (den M A₁ ρ) (den M r₁ ρ) (den M a₁ ρ))
        (M.quotV (rsh (.quot 0 A₁ r₁)) 0 (den M A₁ ρ) (den M r₁ ρ))
      rw [M.mk_zero, M.quot_zero]
      exact sa.mem' hA ρ h
    | succ k =>
      refine M.mk_mem _ k _ _ _ (sa.mem' hA ρ h) ?_
      obtain ⟨c, hc⟩ := hmaj
      show J (∃ m, G M.toBase _ m ∧ Bd M.toBase _ m _)
      jobtain ⟨δ, hδ⟩ := valid_env Γ ρ h
      exact ret ⟨_, envBd_den hδ c, hc ρ δ ⟨h, hδ⟩⟩

/-- **`quotSoundDF`.** -/
theorem quotSound {l : Nat} {A r a b p : Tm n} (hA : ∀ k, A ≠ .sort (k + 2)) (sA : Sem M Γ A A (.sort l))
    (sr : Sem M Γ r r (Tm.relTy l A)) (sa : Sem M Γ a a A) (sb : Sem M Γ b b A)
    (sp : Sem M Γ p p (Tm.relApp l A r a b)) :
    Sem M Γ (.quotSound l A r a b p) (.quotSound l A r a b p)
      (.eq l (.quot l A r) (.quotMk l A r a) (.quotMk l A r b)) :=
  prf (fun _ => rfl) (fun _ => rfl) rfl fun ρ h => by
    refine M.emp_mem_tv.2 ?_
    have ha := sa.mem' hA ρ h
    have hb := sb.mem' hA ρ h
    show J (M.mkV l (den M A ρ) (den M r ρ) (den M a ρ) = M.mkV l (den M A ρ) (den M r ρ) (den M b ρ))
    cases l with
    | zero =>
      have h2 : M.mem (den M A ρ) M.two := sA.mem ρ h fun k e => by cases e
      rw [M.mk_zero, M.mk_zero, M.mem_of_two _ _ h2 ha, M.mem_of_two _ _ h2 hb]
      exact ret rfl
    | succ k =>
      have h1 := sp.mem ρ h fun k e => by cases e
      rw [den_relApp] at h1
      rw [M.mem_of_two _ _ (rel_two sr ρ h ha hb) h1] at h1
      exact ret (M.mk_sound k _ _ _ _ ha hb h1)

/-- **`quotLiftDF`.** -/
theorem quotLift {l l₂ : Nat} {A₁ A₂ r₁ r₂ B₁ B₂ f₁ f₂ h q₁ q₂ : Tm n} (hAs : l ≠ 2 → sh A₁ = .small)
    (hBs : l₂ ≠ 2 → sh B₁ = .small) (hl : l ≤ 2) (sf : Sem M Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk))
    (sh : Sem M Γ h h (Tm.respTy l l₂ A₁ r₁ B₁ f₁)) (sq : Sem M Γ q₁ q₂ (.quot l A₁ r₁)) :
    Sem M Γ (.quotLift l l₂ A₁ r₁ B₁ f₁ h q₁) (.quotLift l l₂ A₂ r₂ B₂ f₂ h q₂) B₁ := by
  refine ⟨fun ρ hv => ?_, fun ρ hv _ => ?_, fun ρ hd hv => M.dt_lift l l₂ (sf.dt ρ hd hv) (sq.dt ρ hd hv), ?_⟩
  · show M.liftV l l₂ (den M f₁ ρ) (den M q₁ ρ) = M.liftV l l₂ (den M f₂ ρ) (den M q₂ ρ)
    rw [sf.eq ρ hv, sq.eq ρ hv]
  · show M.mem (M.liftV l l₂ (den M f₁ ρ) (den M q₁ ρ)) (den M B₁ ρ)
    jobtain ⟨y, hy, e⟩ := lift_ex sh sq ρ hv
    rw [e]
    exact lift_app sf ρ hv hy
  · cases Nat.decEq l₂ 2 with
    | isFalse h2 => exact Maj.small (congrArg toR (hBs h2))
    | isTrue h2 =>
      subst h2
      have h2 : TypeTheory.imax l 2 = 2 := Nat.max_eq_right hl
      obtain ⟨cf, hcf⟩ := sf.maj.cast ((rsh_pi2 h2 hAs fun h => absurd rfl h).trans
        (congrArg (RSh.arr (rsh A₁)) (rsh_ren B₁ Fin.succ)))
      -- the majorant of a member of the class
      have hq : ∃ cq : Sk Bt (csh Γ) (rsh A₁).m, ∀ ρ δ, Valid M Γ ρ ∧ EnvBd M Γ ρ δ →
          J (∃ y, M.mem y (den M A₁ ρ) ∧
            M.liftV l 2 (den M f₁ ρ) (den M q₁ ρ) = M.appV 2 (den M f₁ ρ) y ∧
            Bd M.toBase (rsh A₁) (cq.den M.toBase δ) y) := by
        cases Nat.decEq l 2 with
        | isFalse hl2 =>
          have hsm : rsh A₁ = .small := congrArg toR (hAs hl2)
          refine ⟨.bot _, fun ρ δ k => ?_⟩
          jobtain ⟨y, hy, e⟩ := lift_ex sh sq ρ k.1
          exact ret ⟨y, hy, e, Bd_small hsm _ _⟩
        | isTrue hl2 =>
          subst hl2
          obtain ⟨cq, hcq⟩ := sq.maj.cast (show rsh (.quot 2 A₁ r₁) = RSh.quot (rsh A₁) from rfl)
          refine ⟨cq, fun ρ δ k => ?_⟩
          have hb : J (∃ y, M.mem y (den M q₁ ρ) ∧ Bd M.toBase (rsh A₁) (cq.den M.toBase δ) y) := hcq ρ δ k
          jobtain ⟨y, hy, hb⟩ := hb
          jobtain ⟨hyA, e⟩ := lift_rep sh sq ρ k.1 hy
          exact ret ⟨y, hyA, e, hb⟩
      obtain ⟨cq, hcq⟩ := hq
      refine ⟨.app cf cq, fun ρ δ k => ?_⟩
      have := Bd.cl M.toBase (rsh B₁) ((Sk.app cf cq).den M.toBase δ) (den M (.quotLift l 2 A₁ r₁ B₁ f₁ h q₁) ρ)
      jobtain ⟨y, hyA, e, hb⟩ := hcq ρ δ k
      have e' : den M (.quotLift l 2 A₁ r₁ B₁ f₁ h q₁) ρ = M.app (den M f₁ ρ) y := e.trans (M.appV_succ 1 _ _)
      rw [e']
      have hf : M.mem (den M f₁ ρ)
          (M.piV (rsh (.pi l 2 A₁ B₁.wk)) (1 + 1) (den M A₁ ρ) fun a => den M B₁.wk (ext ρ a)) :=
        sf.mem ρ k.1 fun k e => by cases e
      exact hcf ρ δ k _ (envBd_den k.2 cq) _
        (M.pi_dom _ 1 _ (fun a => den M B₁.wk (ext ρ a)) _ _ hf hyA) hb

/-- **`quotLiftIota`.** -/
theorem quotLiftIota {l l₂ : Nat} {A r B f h a t : Tm n} {B' : Tm (n + 1)} (hA : ∀ k, A ≠ .sort (k + 2))
    (hAs : l ≠ 2 → sh A = .small) (hBs : l₂ ≠ 2 → sh B = .small) (hl : l ≤ 2)
    (sA : Sem M Γ A A (.sort l)) (sr : Sem M Γ r r t) (sf : Sem M Γ f f (.pi l l₂ A B.wk))
    (sh : Sem M Γ h h (Tm.respTy l l₂ A r B f)) (sa : Sem M Γ a a A) :
    Sem M Γ (.quotLift l l₂ A r B f h (.quotMk l A r a)) (.app l l₂ A B' f a) B :=
  (quotLift (A₂ := A) (r₂ := r) (B₂ := B) hAs hBs hl sf sh (quotMk hA sA sr sa)).eq_right fun ρ hv => by
    show M.liftV l l₂ (den M f ρ) (M.mkV l (den M A ρ) (den M r ρ) (den M a ρ)) =
      M.appV l₂ (den M f ρ) (den M a ρ)
    cases l with
    | zero => rw [M.lift_zero, M.mk_zero]
    | succ k => exact M.lift_mk k l₂ _ _ _ _ (sh.resp ρ hv) (sa.mem' hA ρ hv)

/-- **`quotIndDF`.** -/
theorem quotInd {l : Nat} {A r h q : Tm n} {β : Tm (n + 1)} (hβ : sh β = .small) (hq : sh q = .small)
    (sh : Sem M Γ h h (.pi l 0 A (Tm.instMk l A r β))) (sq : Sem M Γ q q (.quot l A r)) :
    Sem M Γ (.quotInd l A r β h q) (.quotInd l A r β h q) (β.inst q) :=
  prf (fun _ => rfl) (fun _ => rfl) ((rsh_inst β q hq).trans (congrArg toR hβ)) fun ρ hv => by
    rw [den_inst M β q hq]
    have h1 : M.mem (den M h ρ) (M.piV (rsh (.pi l 0 A (Tm.instMk l A r β))) 0 (den M A ρ)
        fun a => den M (Tm.instMk l A r β) (ext ρ a)) := sh.mem ρ hv fun k e => by cases e
    have h2 : ∀ a, M.mem a (den M A ρ) → M.mem M.emp (den M (Tm.instMk l A r β) (ext ρ a)) :=
      ((M.mem_pi0 _ _ _ _).1 h1).2
    have hq' : M.mem (den M q ρ) (M.quotV (rsh (.quot l A r)) l (den M A ρ) (den M r ρ)) :=
      sq.mem ρ hv fun k e => by cases e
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

end Sem

end Constructive
