/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Interface

/-!
# The rules of `Π`, of equality and of annotations over the interface

The rule lemmas of `Sem` (equal values, membership, definability, **majorant**) for `piDF`, `lamDF`, `appDF`,
`beta`, `eta`, `proofIrrel`, `zeta`, `eqDF`, `reflDF`, `eqRecDF`, `eqIota`, `appAnn`, `lamAnn`. The side hypotheses
on shapes (`sh a = .small`, `l ≠ 2 → sh A = .small`, `t ≠ .sort (k + 2)`) are facts about bounded derivations
(`Constructive.TypeTheory.Shape`). Write `e*` for the majorant of a term `e`.

* `Sem.pi`: the majorant of `Π x : A, B` at `Type` is `nxt⁴ (sup2 A* (B*[x := bot]))`.
* `Sem.lam`: the majorant is `lam b*`; that the value is a member of `Π` at level `2` uses this majorant.
* `Sem.app`: the majorant is `app f* a*`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {Bt : Type u} {M : GFrame S Bt}

/-! ## The shape of `Π` -/

theorem shl_eq {l : Nat} {s : Sh} (h : l ≠ 2 → s = .small) : shl l s = s := by
  unfold shl
  split
  · rfl
  · exact (h ‹_›).symm

theorem rsh_pi_small {n : Nat} {l₁ l₂ : Nat} {A : Tm n} {B : Tm (n + 1)} (h : TypeTheory.imax l₁ l₂ ≠ 2) :
    rsh (.pi l₁ l₂ A B) = .small := by
  show toR (if TypeTheory.imax l₁ l₂ = 2 then Sh.arr (shl l₁ (sh A)) (shl l₂ (sh B)) else Sh.small) = .small
  split
  · exact absurd ‹_› h
  · rfl

theorem rsh_pi2 {n : Nat} {l₁ l₂ : Nat} {A : Tm n} {B : Tm (n + 1)} (h : TypeTheory.imax l₁ l₂ = 2)
    (hA : l₁ ≠ 2 → sh A = .small) (hB : l₂ ≠ 2 → sh B = .small) :
    rsh (.pi l₁ l₂ A B) = .arr (rsh A) (rsh B) := by
  show toR (if TypeTheory.imax l₁ l₂ = 2 then Sh.arr (shl l₁ (sh A)) (shl l₂ (sh B)) else Sh.small) = _
  split
  · rw [shl_eq hA, shl_eq hB]
    rfl
  · exact absurd h ‹_›

theorem rsh_pi_congr {n : Nat} {l₁ l₂ : Nat} {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)} (hA : sh A₁ = sh A₂)
    (hB : sh B₁ = sh B₂) : rsh (.pi l₁ l₂ A₁ B₁) = rsh (.pi l₁ l₂ A₂ B₂) := by
  show toR (sh (.pi l₁ l₂ A₁ B₁)) = toR (sh (.pi l₁ l₂ A₂ B₂))
  rw [sh_pi, sh_pi, hA, hB]

/-- `imax` with a successor is a successor. -/
theorem imax_succ (l₁ k : Nat) : ∃ j, TypeTheory.imax l₁ (k + 1) = j + 1 := by
  have h : 0 < max l₁ (k + 1) := Nat.lt_of_lt_of_le (Nat.succ_pos k) (Nat.le_max_right _ _)
  exact ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-- The second subject replaced by a term with the same value. -/
theorem eq_right {e e' e'' t : Tm n} (s : Sem M Γ e e' t) (h : ∀ ρ, Valid M Γ ρ → den M e' ρ = den M e'' ρ) :
    Sem M Γ e e'' t :=
  ⟨fun ρ hv => (s.eq ρ hv).trans (h ρ hv), s.mem, s.dt, s.maj⟩

/-! ## `Π` -/

/-- **`piDF`.** -/
theorem pi {l₁ l₂ : Nat} {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)} (hA : sh A₁ = sh A₂) (hB : sh B₁ = sh B₂)
    (hAs : l₁ ≠ 2 → sh A₁ = .small) (sA : Sem M Γ A₁ A₂ (.sort l₁))
    (sB : Sem M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) :
    Sem M Γ (.pi l₁ l₂ A₁ B₁) (.pi l₁ l₂ A₂ B₂) (.sort (TypeTheory.imax l₁ l₂)) := by
  refine ⟨fun ρ h => ?_, fun ρ h ht => ?_, fun ρ hd h => ?_, ?_⟩
  · show M.piV (rsh (.pi l₁ l₂ A₁ B₁)) l₂ (den M A₁ ρ) (fun a => den M B₁ (ext ρ a)) =
      M.piV (rsh (.pi l₁ l₂ A₂ B₂)) l₂ (den M A₂ ρ) (fun a => den M B₂ (ext ρ a))
    rw [← rsh_pi_congr hA hB, ← sA.eq ρ h]
    exact M.piV_congr _ _ _ _ _ fun a ha => sB.eq _ (valid_ext h ha)
  · cases l₂ with
    | zero => exact M.pi0_mem _ _ _
    | succ k =>
      obtain ⟨j, hj⟩ := imax_succ l₁ k
      exact absurd (congrArg Tm.sort hj) (ht j)
  · exact (M.dt_pi _ l₂ (sA.dt ρ hd h) (sB.under hd h (sA.dt ρ hd h)) :
      M.DT _ fun e => M.piV _ l₂ (den M A₁ (ρ e)) fun a => den M B₁ (ext (ρ e) a))
  · cases Nat.decEq (TypeTheory.imax l₁ l₂) 1 with
    | isFalse h1 => exact Maj.small (rsh_sort_ne h1)
    | isTrue h1 =>
      cases l₂ with
      | zero =>
        have h' : 0 = 1 := h1
        cases h'
      | succ k =>
        have h' : max l₁ (k + 1) = 1 := h1
        have hk : k + 1 ≤ 1 := Nat.le_trans (Nat.le_max_right l₁ (k + 1)) (Nat.le_of_eq h')
        have hl₁ : l₁ ≤ 1 := Nat.le_trans (Nat.le_max_left l₁ (k + 1)) (Nat.le_of_eq h')
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
        subst hk0
        have hne : l₁ ≠ 2 := fun e => by
          rw [e] at hl₁
          exact absurd hl₁ (by decide)
        have hsm : rsh A₁ = .small := congrArg toR (hAs hne)
        have hA' : ∃ cA : Sk Bt (csh Γ) .ty, ∀ ρ δ, Valid M Γ ρ ∧ EnvBd M Γ ρ δ →
            (cA.den M.toBase δ).P (den M A₁ ρ) := by
          match l₁, sA, hl₁ with
          | 0, sA, _ =>
            exact ⟨.base M.bt, fun ρ δ k =>
              M.st_trans _ _ _ M.two_st (sA.mem_srt (Nat.zero_le 1) ρ k.1)⟩
          | 1, sA, _ => exact sA.maj
          | j + 2, _, hl => exact absurd (Nat.le_of_succ_le_succ hl) (Nat.not_succ_le_zero _)
        obtain ⟨cA, hcA⟩ := hA'
        obtain ⟨cB, hcB⟩ : ∃ cB : Sk Bt ((rsh A₁).m :: csh Γ) .ty, ∀ ρ δ,
            Valid M (Γ.snoc A₁) ρ ∧ EnvBd M (Γ.snoc A₁) ρ δ → (cB.den M.toBase δ).P (den M B₁ ρ) := sB.maj
        refine Maj.cast (show RSh.ty = rsh (.sort (TypeTheory.imax l₁ (0 + 1))) from by rw [h1]; rfl)
          ⟨.nxt (.nxt (.nxt (.nxt (.sup2 cA (.app (.lam cB) (.bot (rsh A₁).m)))))), fun ρ δ k => ?_⟩
        intro f hf p hp q hq w hw
        show J ((cA.den M.toBase δ).P w ∨ (cB.den M.toBase (δ.cons (dbot M.toBase _))).P w)
        have hf : M.mem f (M.piV (rsh (.pi l₁ (0 + 1) A₁ B₁)) (0 + 1) (den M A₁ ρ)
            fun a => den M B₁ (ext ρ a)) := hf
        jobtain ⟨a, b, ha, hb, e⟩ := M.pi_sub _ _ _ _ _ _ hf hp
        subst e
        jcases M.mem_mem_pr a b q w hq hw with e | e
        · subst e
          exact ret (Or.inl ((cA.den M.toBase δ).trans _ _ (hcA ρ δ k) ha))
        · subst e
          have hB' := hcB (ext ρ a) (δ.cons (dbot M.toBase _))
            ⟨valid_ext k.1 ha, envBd_ext k.2 (G.closed M.toBase (.bot (rsh A₁).m)) (Bd_small hsm _ _)⟩
          exact ret (Or.inr ((cB.den M.toBase (δ.cons (dbot M.toBase _))).trans _ _ hB' hb))

/-- **`lamDF`.** -/
theorem lam {l₁ l₂ : Nat} {A₁ A₂ : Tm n} {B b₁ b₂ : Tm (n + 1)} (hAs : l₁ ≠ 2 → sh A₁ = .small)
    (hBs : l₂ ≠ 2 → sh B = .small) (hB : ∀ k, B ≠ .sort (k + 2)) (sA : Sem M Γ A₁ A₂ (.sort l₁))
    (sB : Sem M (Γ.snoc A₁) B B (.sort l₂)) (sb : Sem M (Γ.snoc A₁) b₁ b₂ B) :
    Sem M Γ (.lam l₁ l₂ A₁ B b₁) (.lam l₁ l₂ A₂ B b₂) (.pi l₁ l₂ A₁ B) := by
  have hmaj : Maj M Γ (rsh (.pi l₁ l₂ A₁ B)) (den M (.lam l₁ l₂ A₁ B b₁)) := by
    cases Nat.decEq (TypeTheory.imax l₁ l₂) 2 with
    | isFalse h2 => exact Maj.small (rsh_pi_small h2)
    | isTrue h2 =>
      cases l₂ with
      | zero =>
        have h' : 0 = 2 := h2
        cases h'
      | succ k =>
        obtain ⟨cb, hcb⟩ := sb.maj
        refine Maj.cast (rsh_pi2 h2 hAs hBs).symm ⟨.lam cb, fun ρ δ kk => ?_⟩
        intro m hm y hdom hbd
        have hdom : J (∃ z, M.mem (M.pr y z) (den M (.lam l₁ (k + 1) A₁ B b₁) ρ)) := hdom
        jobtain ⟨z, hz⟩ := hdom
        have hy : M.mem y (den M A₁ ρ) := M.lam_dom k _ (fun a => den M b₁ (ext ρ a)) y z (sb.base kk.1) hz
        have e : M.app (den M (.lam l₁ (k + 1) A₁ B b₁) ρ) y = den M b₁ (ext ρ y) :=
          M.app_lam k _ (fun a => den M b₁ (ext ρ a)) y (sb.base kk.1) hy
        have := hcb (ext ρ y) (δ.cons m) ⟨valid_ext kk.1 hy, envBd_ext kk.2 hm hbd⟩
        rw [← e] at this
        exact this
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun ρ hd h => ?_, hmaj⟩
  · show M.lamV l₂ (den M A₁ ρ) (fun a => den M b₁ (ext ρ a)) =
      M.lamV l₂ (den M A₂ ρ) (fun a => den M b₂ (ext ρ a))
    rw [← sA.eq ρ h]
    exact M.lamV_congr _ _ _ _ fun a ha => sb.eq _ (valid_ext h ha)
  · cases l₂ with
    | zero =>
      show M.mem (M.lamV 0 (den M A₁ ρ) fun a => den M b₁ (ext ρ a))
        (M.piV (rsh (.pi l₁ 0 A₁ B)) 0 (den M A₁ ρ) fun a => den M B (ext ρ a))
      rw [M.lamV_zero]
      refine (M.mem_pi0 _ _ _ _).2 ⟨rfl, fun a ha => ?_⟩
      have h1 := sb.mem' hB _ (valid_ext h ha)
      have h2 : M.mem (den M B (ext ρ a)) M.two := sB.mem_srt (Nat.zero_le 1) _ (valid_ext h ha)
      rw [M.mem_of_two _ _ h2 h1] at h1
      exact h1
    | succ k =>
      refine M.lamV_mem _ k _ (fun a => den M B (ext ρ a)) (fun a => den M b₁ (ext ρ a)) (sB.base h)
        (sb.base h) (fun a ha => sb.mem' hB _ (valid_ext h ha)) ?_
      obtain ⟨c, hc⟩ := hmaj
      show J (∃ m, G M.toBase _ m ∧ Bd M.toBase _ m _)
      jobtain ⟨δ, hδ⟩ := valid_env Γ ρ h
      exact ret ⟨_, envBd_den hδ c, hc ρ δ ⟨h, hδ⟩⟩
  · exact (M.dt_lam l₂ (sA.dt ρ hd h) (sb.under hd h (sA.dt ρ hd h)) :
      M.DT _ fun e => M.lamV l₂ (den M A₁ (ρ e)) fun a => den M b₁ (ext (ρ e) a))

/-- **`appDF`.** -/
theorem app {l₁ l₂ : Nat} {A : Tm n} {B : Tm (n + 1)} {f₁ f₂ a₁ a₂ : Tm n} (hAs : l₁ ≠ 2 → sh A = .small)
    (hBs : l₂ ≠ 2 → sh B = .small) (ha : sh a₁ = .small) (hA : ∀ k, A ≠ .sort (k + 2)) (hl₁ : l₁ ≤ 2)
    (sf : Sem M Γ f₁ f₂ (.pi l₁ l₂ A B)) (sa : Sem M Γ a₁ a₂ A) :
    Sem M Γ (.app l₁ l₂ A B f₁ a₁) (.app l₁ l₂ A B f₂ a₂) (B.inst a₁) := by
  have hf : ∀ ρ, Valid M Γ ρ → M.mem (den M f₁ ρ)
      (M.piV (rsh (.pi l₁ l₂ A B)) l₂ (den M A ρ) fun a => den M B (ext ρ a)) :=
    fun ρ h => sf.mem ρ h fun k e => by cases e
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun ρ hd h => M.dt_app l₂ (sf.dt ρ hd h) (sa.dt ρ hd h), ?_⟩
  · show M.appV l₂ (den M f₁ ρ) (den M a₁ ρ) = M.appV l₂ (den M f₂ ρ) (den M a₂ ρ)
    rw [sf.eq ρ h, sa.eq ρ h]
  · rw [den_inst M B a₁ ha]
    cases l₂ with
    | zero =>
      show M.mem (M.appV 0 (den M f₁ ρ) (den M a₁ ρ)) _
      rw [M.appV_zero]
      exact ((M.mem_pi0 _ _ _ _).1 (hf ρ h)).2 _ (sa.mem' hA ρ h)
    | succ k =>
      show M.mem (M.appV (k + 1) (den M f₁ ρ) (den M a₁ ρ)) _
      rw [M.appV_succ]
      exact M.app_mem _ k _ (fun a => den M B (ext ρ a)) _ _ (hf ρ h) (sa.mem' hA ρ h)
  · refine Maj.cast (rsh_inst B a₁ ha).symm ?_
    cases Nat.decEq l₂ 2 with
    | isFalse h2 => exact Maj.small (congrArg toR (hBs h2))
    | isTrue h2 =>
      subst h2
      have h2 : TypeTheory.imax l₁ 2 = 2 := Nat.max_eq_right hl₁
      obtain ⟨cf, hcf⟩ := sf.maj.cast (rsh_pi2 h2 hAs hBs)
      obtain ⟨ca, hca⟩ := sa.maj
      refine ⟨.app cf ca, fun ρ δ k => ?_⟩
      have e : den M (.app l₁ 2 A B f₁ a₁) ρ = M.app (den M f₁ ρ) (den M a₁ ρ) := M.appV_succ 1 _ _
      rw [e]
      exact hcf ρ δ k _ (envBd_den k.2 ca) _
        (M.pi_dom _ 1 _ (fun a => den M B (ext ρ a)) _ _ (hf ρ k.1) (sa.mem' hA ρ k.1)) (hca ρ δ k)

/-- **`beta`.** -/
theorem beta {l₁ l₂ : Nat} {A a : Tm n} {B b : Tm (n + 1)} (ha : sh a = .small)
    (hA : ∀ k, A ≠ .sort (k + 2)) (hB : ∀ k, B ≠ .sort (k + 2)) (sB : Sem M (Γ.snoc A) B B (.sort l₂))
    (sb : Sem M (Γ.snoc A) b b B) (sa : Sem M Γ a a A) :
    Sem M Γ (.app l₁ l₂ A B (.lam l₁ l₂ A B b) a) (b.inst a) (B.inst a) :=
  (Sem.inst ha hA sa sb).of_eq fun ρ h => by
    rw [den_inst M b a ha]
    have hm := sa.mem' hA ρ h
    cases l₂ with
    | zero =>
      show M.appV 0 _ _ = _
      rw [M.appV_zero]
      have h1 := sb.mem' hB _ (valid_ext h hm)
      have h2 : M.mem (den M B (ext ρ (den M a ρ))) M.two :=
        sB.mem_srt (Nat.zero_le 1) _ (valid_ext h hm)
      exact (M.mem_of_two _ _ h2 h1).symm
    | succ k =>
      show M.appV (k + 1) (M.lamV (k + 1) (den M A ρ) fun x => den M b (ext ρ x)) (den M a ρ) = _
      rw [M.appV_succ]
      exact M.app_lam k _ (fun x => den M b (ext ρ x)) _ (sb.base h) hm

/-- **`eta`.** -/
theorem eta {l₁ l₂ : Nat} {A f : Tm n} {B B' : Tm (n + 1)} {A' : Tm (n + 1)} {B'' : Tm (n + 2)}
    (sf : Sem M Γ f f (.pi l₁ l₂ A B)) :
    Sem M Γ (.lam l₁ l₂ A B' (.app l₁ l₂ A' B'' f.wk (.var fz))) f (.pi l₁ l₂ A B) :=
  sf.of_eq fun ρ h => by
    have hf : M.mem (den M f ρ) (M.piV (rsh (.pi l₁ l₂ A B)) l₂ (den M A ρ) fun a => den M B (ext ρ a)) :=
      sf.mem ρ h fun k e => by cases e
    cases l₂ with
    | zero =>
      show M.lamV 0 _ _ = _
      rw [M.lamV_zero]
      exact ((M.mem_pi0 _ _ _ _).1 hf).1.symm
    | succ k =>
      refine Eq.trans (M.lamV_congr _ _ _ _ fun a _ => ?_) (M.lam_app _ k _ _ _ hf)
      show M.appV (k + 1) (den M f.wk (ext ρ a)) a = M.app (den M f ρ) a
      rw [M.appV_succ, den_wk]

/-- **`proofIrrel`.** -/
theorem proofIrrel {p h₁ h₂ : Tm n} (hp : ∀ k, p ≠ .sort (k + 2)) (sp : Sem M Γ p p (.sort 0))
    (s₁ : Sem M Γ h₁ h₁ p) (s₂ : Sem M Γ h₂ h₂ p) : Sem M Γ h₁ h₂ p :=
  ⟨fun ρ h => (M.mem_of_two _ _ (sp.mem_srt (Nat.zero_le 1) ρ h) (s₁.mem' hp ρ h)).trans
      (M.mem_of_two _ _ (sp.mem_srt (Nat.zero_le 1) ρ h) (s₂.mem' hp ρ h)).symm,
    s₁.mem, s₁.dt, s₁.maj⟩

/-- **`zeta`.** -/
theorem zeta {A v r : Tm n} {b : Tm (n + 1)} (hv : sh v = .small) (s : Sem M Γ (b.inst v) (b.inst v) r) :
    Sem M Γ (.letE A v b) (b.inst v) r := s.of_eq fun ρ _ => (den_inst M b v hv ρ).symm

/-! ## Equality -/

/-- Two terms with the value `∅` are equal at every type of the shape `small` whose value has the member `∅`. -/
theorem prf {e e' t : Tm n} (h : ∀ ρ, den M e ρ = M.emp) (h' : ∀ ρ, den M e' ρ = M.emp) (hs : rsh t = .small)
    (ht : ∀ ρ, Valid M Γ ρ → M.mem M.emp (den M t ρ)) : Sem M Γ e e' t :=
  ⟨fun ρ _ => (h ρ).trans (h' ρ).symm, fun ρ hv _ => (h ρ).symm ▸ ht ρ hv,
    fun _ _ _ => M.dt_congr (M.dt_const _ M.emp) fun _ => h _, Maj.small hs⟩

/-- **`eqDF`.** -/
theorem eqTy {l : Nat} {A₁ A₂ a₁ a₂ b₁ b₂ : Tm n} (sa : Sem M Γ a₁ a₂ A₁) (sb : Sem M Γ b₁ b₂ A₁) :
    Sem M Γ (.eq l A₁ a₁ b₁) (.eq l A₂ a₂ b₂) (.sort 0) :=
  ⟨fun ρ h => by
      show M.tv (den M a₁ ρ = den M b₁ ρ) = M.tv (den M a₂ ρ = den M b₂ ρ)
      rw [sa.eq ρ h, sb.eq ρ h],
    fun _ _ _ => M.tv_mem _, fun ρ hd h => M.dt_tv_eq (sa.dt ρ hd h) (sb.dt ρ hd h),
    Maj.small (rsh_sort_ne Nat.zero_ne_one)⟩

/-- **`reflDF`.** -/
theorem refl {l : Nat} {A₁ A₂ a₁ a₂ : Tm n} : Sem M Γ (.refl l A₁ a₁) (.refl l A₂ a₂) (.eq l A₁ a₁ a₁) :=
  prf (fun _ => rfl) (fun _ => rfl) rfl fun _ _ => M.emp_mem_tv.2 (ret rfl)

/-- **`eqRecDF`.** -/
theorem eqRec {l₁ l : Nat} {A a : Tm n} {C₁ C₂ : Tm (n + 2)} {r₁ r₂ b₁ b₂ p₁ p₂ : Tm n}
    (ha : sh a = .small) (hb : sh b₁ = .small) (hp : sh p₁ = .small)
    (hC : ∀ k, C₁.inst2 a (.refl l₁ A a) ≠ .sort (k + 2))
    (sr : Sem M Γ r₁ r₂ (C₁.inst2 a (.refl l₁ A a))) (sp : Sem M Γ p₁ p₂ (.eq l₁ A a b₁)) :
    Sem M Γ (.eqRec l₁ l A a C₁ r₁ b₁ p₁) (.eqRec l₁ l A a C₂ r₂ b₂ p₂) (C₁.inst2 b₁ p₁) := by
  refine ⟨sr.eq, fun ρ h _ => ?_, sr.dt,
    (sr.maj.cast ((rsh_inst2 C₁ a _ ha rfl).trans (rsh_inst2 C₁ b₁ p₁ hb hp).symm)).congr fun _ _ => rfl⟩
  have hm : M.mem (den M p₁ ρ) (M.tv (den M a ρ = den M b₁ ρ)) := sp.mem ρ h fun k e => by cases e
  obtain ⟨h1, h2⟩ := (M.mem_tv _ _).1 hm
  have := M.eq_cl (den M a ρ) (den M b₁ ρ)
  have h2 : den M a ρ = den M b₁ ρ := of_J h2
  have h3 := sr.mem' hC ρ h
  rw [den_inst2 M C₁ a _ ha rfl] at h3
  rw [den_inst2 M C₁ b₁ p₁ hb hp, ← h2, h1]
  exact h3

/-- **`eqIota`.** -/
theorem eqIota {l₁ l : Nat} {A a r t : Tm n} {C : Tm (n + 2)} (sr : Sem M Γ r r t) :
    Sem M Γ (.eqRec l₁ l A a C r a (.refl l₁ A a)) r t := sr.of_eq fun _ _ => rfl

/-! ## Annotations -/

/-- **`appAnn`.** -/
theorem appAnn {l₁ l₂ : Nat} {A A' : Tm n} {B B' : Tm (n + 1)} {f a e t : Tm n}
    (s : Sem M Γ e (.app l₁ l₂ A B f a) t) : Sem M Γ e (.app l₁ l₂ A' B' f a) t :=
  s.eq_right fun _ _ => rfl

/-- **`lamAnn`.** -/
theorem lamAnn {l₁ l₂ : Nat} {A A' : Tm n} {B B' b : Tm (n + 1)} {e t : Tm n}
    (sA : Sem M Γ A A' (.sort l₁)) (s : Sem M Γ e (.lam l₁ l₂ A B b) t) :
    Sem M Γ e (.lam l₁ l₂ A' B' b) t :=
  s.eq_right fun ρ hv => by
    show M.lamV l₂ (den M A ρ) (fun a => den M b (ext ρ a)) = M.lamV l₂ (den M A' ρ) fun a => den M b (ext ρ a)
    rw [sA.eq ρ hv]


end Sem

end Constructive
