/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Pi
import Constructive.Interpretation.Nat

/-!
# The rules of the sum over the interface

The rule lemmas of `Sem` (equal values, membership, definability, **majorant**) for `sumDF`, `inlDF`, `inrDF`,
`sumRecDF`, `iotaInl`, `iotaInr`, `sumRecAnn` of `TypeTheory.Der`. Write `e*` for the majorant of a term `e`.

* `Sem.sum`: the majorant of `A ⊕ B` at `Type` is `nxt³ (sup2 (sup2 A* B*) (base bt))`: a member is a pair of a
  tag (`emp` or `one`, both in the stage of the truth values) and a member of a summand.
* `Sem.inl`, `Sem.inr`: the majorant at level `2` is `pair a* bot`, `pair bot b*`.
* `Sem.sumRec`: the motive may have any shape. The majorant is the supremum `sup2` of the majorants of the two
  branches at the two components of the majorant of the scrutinee (at level `2`), or at `bot` (below, where the
  summands have the shape `small`).
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {Bt : Type u} {M : GFrame S Bt}

/-! ## The shape of the sum, and the motive at the injections -/

theorem rsh_sum_small {n : Nat} {l : Nat} {A B : Tm n} (h : l ≠ 2) : rsh (.sum l A B) = .small := by
  show toR (if l = 2 then Sh.sum (sh A) (sh B) else Sh.small) = .small
  split
  · exact absurd ‹_› h
  · rfl

theorem rsh_sum2 {n : Nat} {A B : Tm n} : rsh (.sum 2 A B) = .sum (rsh A) (rsh B) := rfl

theorem rsh_sum_congr {n : Nat} {l : Nat} {A₁ A₂ B₁ B₂ : Tm n} (hA : sh A₁ = sh A₂) (hB : sh B₁ = sh B₂) :
    rsh (.sum l A₁ B₁) = rsh (.sum l A₂ B₂) := by
  show toR (sh (.sum l A₁ B₁)) = toR (sh (.sum l A₂ B₂))
  rw [sh_sum, sh_sum, hA, hB]

theorem sh_instInl {n : Nat} (l : Nat) (A B : Tm n) (i : Fin (n + 1)) :
    sh ((fcases (Tm.inl l A.wk B.wk (.var fz)) (fun i => .var i.succ) : Fin (n + 1) → Tm (n + 1)) i) = .small := by
  revert i
  exact fcases rfl fun _ => rfl

theorem sh_instInr {n : Nat} (l : Nat) (A B : Tm n) (i : Fin (n + 1)) :
    sh ((fcases (Tm.inr l A.wk B.wk (.var fz)) (fun i => .var i.succ) : Fin (n + 1) → Tm (n + 1)) i) = .small := by
  revert i
  exact fcases rfl fun _ => rfl

theorem rsh_instInl {n : Nat} (l : Nat) (A B : Tm n) (C : Tm (n + 1)) : rsh (Tm.instInl l A B C) = rsh C :=
  rsh_subst C _ (sh_instInl l A B)

theorem rsh_instInr {n : Nat} (l : Nat) (A B : Tm n) (C : Tm (n + 1)) : rsh (Tm.instInr l A B C) = rsh C :=
  rsh_subst C _ (sh_instInr l A B)

/-- The value of the motive at the left injection of the variable. -/
theorem den_instInl {n : Nat} (l : Nat) (A B : Tm n) (C : Tm (n + 1)) (ρ : Env S n) (a : S) :
    den M (Tm.instInl l A B C) (ext ρ a) = den M C (ext ρ (M.pr M.emp a)) :=
  (den_subst M C _ (sh_instInl l A B) _).trans (congrArg (den M C) (env_eq rfl fun _ => rfl))

/-- The value of the motive at the right injection of the variable. -/
theorem den_instInr {n : Nat} (l : Nat) (A B : Tm n) (C : Tm (n + 1)) (ρ : Env S n) (b : S) :
    den M (Tm.instInr l A B C) (ext ρ b) = den M C (ext ρ (M.pr M.one b)) :=
  (den_subst M C _ (sh_instInr l A B) _).trans (congrArg (den M C) (env_eq rfl fun _ => rfl))

theorem instInl_ne_sort {n : Nat} {l : Nat} {A B : Tm n} {C : Tm (n + 1)} (hC : ∀ k, C ≠ .sort (k + 2)) :
    ∀ k, Tm.instInl l A B C ≠ .sort (k + 2) :=
  subst_ne_sort (fcases (fun _ e => by cases e) fun _ _ e => by cases e) hC

theorem instInr_ne_sort {n : Nat} {l : Nat} {A B : Tm n} {C : Tm (n + 1)} (hC : ∀ k, C ≠ .sort (k + 2)) :
    ∀ k, Tm.instInr l A B C ≠ .sort (k + 2) :=
  subst_ne_sort (fcases (fun _ e => by cases e) fun _ _ e => by cases e) hC

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-- A majorant of the value of a type of level `1` as a class. -/
theorem ty_code {A A' : Tm n} (sA : Sem M Γ A A' (.sort 1)) :
    ∃ cA : Sk Bt (csh Γ) .ty, ∀ ρ δ, Valid M Γ ρ ∧ EnvBd M Γ ρ δ → (cA.den M.toBase δ).P (den M A ρ) :=
  sA.maj

/-! ## The sum -/

/-- **`sumDF`.** -/
theorem sum {l : Nat} {A₁ A₂ B₁ B₂ : Tm n} (hl : 1 ≤ l) (hA : sh A₁ = sh A₂) (hB : sh B₁ = sh B₂)
    (sA : Sem M Γ A₁ A₂ (.sort l)) (sB : Sem M Γ B₁ B₂ (.sort l)) :
    Sem M Γ (.sum l A₁ B₁) (.sum l A₂ B₂) (.sort l) := by
  refine ⟨fun ρ h => ?_, fun ρ h ht => ?_, fun ρ hd h => ?_, ?_⟩
  · show M.sumV (rsh (.sum l A₁ B₁)) (den M A₁ ρ) (den M B₁ ρ) =
      M.sumV (rsh (.sum l A₂ B₂)) (den M A₂ ρ) (den M B₂ ρ)
    rw [← rsh_sum_congr hA hB, ← sA.eq ρ h, ← sB.eq ρ h]
  · cases l with
    | zero => exact absurd hl (Nat.not_succ_le_zero 0)
    | succ j => exact absurd rfl (ht j)
  · exact (M.dt_sum _ (sA.dt ρ hd h) (sB.dt ρ hd h) :
      M.DT _ fun e => M.sumV _ (den M A₁ (ρ e)) (den M B₁ (ρ e)))
  · cases Nat.decEq l 1 with
    | isFalse h1 => exact Maj.small (rsh_sort_ne h1)
    | isTrue h1 =>
      subst h1
      obtain ⟨cA, hcA⟩ := sA.ty_code
      obtain ⟨cB, hcB⟩ := sB.ty_code
      refine Maj.cast (show RSh.ty = rsh (.sort 1) from rfl)
        ⟨.nxt (.nxt (.nxt (.sup2 (.sup2 cA cB) (.base M.bt)))), fun ρ δ k => ?_⟩
      intro p hp q hq w hw
      show J (J ((cA.den M.toBase δ).P w ∨ (cB.den M.toBase δ).P w) ∨ M.inSt M.bt w)
      have hp : M.mem p (M.sumV (rsh (.sum 1 A₁ B₁)) (den M A₁ ρ) (den M B₁ ρ)) := hp
      have hone : M.inSt M.bt M.one := M.st_trans _ _ _ M.two_st M.one_two
      have hemp : M.inSt M.bt M.emp := M.st_trans _ _ _ hone ((M.mem_one _).2 rfl)
      jcases M.sum_sub _ _ _ _ hp with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
      · subst e
        jcases M.mem_mem_pr _ _ q w hq hw with e | e
        · subst e
          exact ret (Or.inr hemp)
        · subst e
          exact ret (Or.inl (ret (Or.inl ((cA.den M.toBase δ).trans _ _ (hcA ρ δ k) ha))))
      · subst e
        jcases M.mem_mem_pr _ _ q w hq hw with e | e
        · subst e
          exact ret (Or.inr hone)
        · subst e
          exact ret (Or.inl (ret (Or.inr ((cB.den M.toBase δ).trans _ _ (hcB ρ δ k) hb))))

/-- If a family of values has a majorant of the shape `r`, then its value at every valuation satisfies `P r`. -/
theorem P_of_maj {r : RSh} {f : Env S n → S} (m : Maj M Γ r f) (ρ : Env S n) (h : Valid M Γ ρ) :
    P M.toBase r (f ρ) := by
  obtain ⟨c, hc⟩ := m
  show J (∃ m, G M.toBase _ m ∧ Bd M.toBase _ m _)
  jobtain ⟨δ, hδ⟩ := valid_env Γ ρ h
  exact ret ⟨_, envBd_den hδ c, hc ρ δ ⟨h, hδ⟩⟩

/-- **`inlDF`.** -/
theorem inl {l : Nat} {A₁ A₂ B₁ B₂ a₁ a₂ : Tm n} (hA : ∀ k, A₁ ≠ .sort (k + 2)) (sa : Sem M Γ a₁ a₂ A₁) :
    Sem M Γ (.inl l A₁ B₁ a₁) (.inl l A₂ B₂ a₂) (.sum l A₁ B₁) := by
  have hmaj : Maj M Γ (rsh (.sum l A₁ B₁)) (den M (.inl l A₁ B₁ a₁)) := by
    cases Nat.decEq l 2 with
    | isFalse h2 => exact Maj.small (rsh_sum_small h2)
    | isTrue h2 =>
      subst h2
      obtain ⟨ca, hca⟩ := sa.maj
      refine Maj.cast rsh_sum2.symm ⟨.pair ca (.bot _), fun ρ δ k => ⟨fun y e => ?_, fun y e => ?_⟩⟩
      · have e : M.pr M.emp (den M a₁ ρ) = M.pr M.emp y := e
        rw [← (M.pr_inj _ _ _ _ e).2]
        exact hca ρ δ k
      · have e : M.pr M.emp (den M a₁ ρ) = M.pr M.one y := e
        have := Bd.cl M.toBase (rsh B₁) (dbot M.toBase _) y
        exact absurd' (M.one_ne_emp (M.pr_inj _ _ _ _ e).1.symm)
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun ρ hd h => ?_, hmaj⟩
  · show M.pr M.emp (den M a₁ ρ) = M.pr M.emp (den M a₂ ρ)
    rw [sa.eq ρ h]
  · exact M.inl_mem _ _ _ _ (sa.mem' hA ρ h) (P_of_maj hmaj ρ h)
  · exact M.dt_pr (M.dt_const _ M.emp) (sa.dt ρ hd h)

/-- **`inrDF`.** -/
theorem inr {l : Nat} {A₁ A₂ B₁ B₂ b₁ b₂ : Tm n} (hB : ∀ k, B₁ ≠ .sort (k + 2)) (sb : Sem M Γ b₁ b₂ B₁) :
    Sem M Γ (.inr l A₁ B₁ b₁) (.inr l A₂ B₂ b₂) (.sum l A₁ B₁) := by
  have hmaj : Maj M Γ (rsh (.sum l A₁ B₁)) (den M (.inr l A₁ B₁ b₁)) := by
    cases Nat.decEq l 2 with
    | isFalse h2 => exact Maj.small (rsh_sum_small h2)
    | isTrue h2 =>
      subst h2
      obtain ⟨cb, hcb⟩ := sb.maj
      refine Maj.cast rsh_sum2.symm ⟨.pair (.bot _) cb, fun ρ δ k => ⟨fun y e => ?_, fun y e => ?_⟩⟩
      · have e : M.pr M.one (den M b₁ ρ) = M.pr M.emp y := e
        have := Bd.cl M.toBase (rsh A₁) (dbot M.toBase _) y
        exact absurd' (M.one_ne_emp (M.pr_inj _ _ _ _ e).1)
      · have e : M.pr M.one (den M b₁ ρ) = M.pr M.one y := e
        rw [← (M.pr_inj _ _ _ _ e).2]
        exact hcb ρ δ k
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun ρ hd h => ?_, hmaj⟩
  · show M.pr M.one (den M b₁ ρ) = M.pr M.one (den M b₂ ρ)
    rw [sb.eq ρ h]
  · exact M.inr_mem _ _ _ _ (sb.mem' hB ρ h) (P_of_maj hmaj ρ h)
  · exact M.dt_pr (M.dt_const _ M.one) (sb.dt ρ hd h)

/-! ## Case analysis -/

/-- The value of a member of a sum is a member of the value of the sum. -/
theorem mem_sum {l : Nat} {A B e e' : Tm n} (se : Sem M Γ e e' (.sum l A B)) (ρ : Env S n)
    (h : Valid M Γ ρ) : M.mem (den M e ρ) (M.sumV (rsh (.sum l A B)) (den M A ρ) (den M B ρ)) :=
  se.mem ρ h fun k e => by cases e

/-- **The components of the majorant of a member of a sum**: codes that bound the member under each of the two
injections. Below level `2` the summands have the shape `small`. -/
theorem sum_codes {l : Nat} {A B e e' : Tm n} (hAs : l ≠ 2 → sh A = .small) (hBs : l ≠ 2 → sh B = .small)
    (se : Sem M Γ e e' (.sum l A B)) :
    ∃ (ma : Sk Bt (csh Γ) (rsh A).m) (mb : Sk Bt (csh Γ) (rsh B).m), ∀ ρ δ, Valid M Γ ρ ∧ EnvBd M Γ ρ δ →
      (∀ y, den M e ρ = M.pr M.emp y → Bd M.toBase (rsh A) (ma.den M.toBase δ) y) ∧
      (∀ y, den M e ρ = M.pr M.one y → Bd M.toBase (rsh B) (mb.den M.toBase δ) y) := by
  cases Nat.decEq l 2 with
  | isFalse h2 =>
    exact ⟨.bot _, .bot _, fun ρ δ _ => ⟨fun y _ => Bd_small (congrArg toR (hAs h2)) _ _,
      fun y _ => Bd_small (congrArg toR (hBs h2)) _ _⟩⟩
  | isTrue h2 =>
    subst h2
    obtain ⟨ce, hce⟩ : ∃ ce : Sk Bt (csh Γ) (.prod (rsh A).m (rsh B).m), ∀ ρ δ,
        Valid M Γ ρ ∧ EnvBd M Γ ρ δ →
          Bd M.toBase (.sum (rsh A) (rsh B)) (ce.den M.toBase δ) (den M e ρ) := se.maj
    exact ⟨.fst ce, .snd ce, fun ρ δ k => hce ρ δ k⟩

section Rec

variable {l l' : Nat} {A B : Tm n} {C : Tm (n + 1)} {c₁ c₁' c₂ c₂' : Tm (n + 1)}
  (hC : ∀ k, C ≠ .sort (k + 2))
  (sc₁ : Sem M (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C)) (sc₂ : Sem M (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C))
include hC sc₁ sc₂

omit sc₂ in
theorem case_left (ρ : Env S n) (h : Valid M Γ ρ) (a : S) (ha : M.mem a (den M A ρ)) :
    M.mem (den M c₁ (ext ρ a)) (den M C (ext ρ (M.pr M.emp a))) := by
  have := sc₁.mem' (instInl_ne_sort hC) _ (valid_ext h ha)
  rwa [den_instInl] at this

omit sc₁ in
theorem case_right (ρ : Env S n) (h : Valid M Γ ρ) (b : S) (hb : M.mem b (den M B ρ)) :
    M.mem (den M c₂ (ext ρ b)) (den M C (ext ρ (M.pr M.one b))) := by
  have := sc₂.mem' (instInr_ne_sort hC) _ (valid_ext h hb)
  rwa [den_instInr] at this

/-- **`sumRecDF`.** -/
theorem sumRec {C₂ : Tm (n + 1)} {e₁ e₂ : Tm n} (hAs : l ≠ 2 → sh A = .small)
    (hBs : l ≠ 2 → sh B = .small) (he : sh e₁ = .small) (sA : Sem M Γ A A (.sort l))
    (sB : Sem M Γ B B (.sort l)) (se : Sem M Γ e₁ e₂ (.sum l A B)) :
    Sem M Γ (.sumRec l l' A B C c₁ c₂ e₁) (.sumRec l l' A B C₂ c₁' c₂' e₂) (C.inst e₁) := by
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun {E V} ρ hd h => ?_, ?_⟩
  · show M.caseV (den M A ρ) (den M B ρ) (fun a => den M c₁ (ext ρ a)) (fun b => den M c₂ (ext ρ b))
        (den M e₁ ρ) =
      M.caseV (den M A ρ) (den M B ρ) (fun a => den M c₁' (ext ρ a)) (fun b => den M c₂' (ext ρ b))
        (den M e₂ ρ)
    rw [← se.eq ρ h]
    exact M.caseV_congr _ _ _ _ _ _ _ (fun a ha => sc₁.eq _ (valid_ext h ha))
      fun b hb => sc₂.eq _ (valid_ext h hb)
  · rw [den_inst M C e₁ he]
    show M.mem (M.caseV (den M A ρ) (den M B ρ) (fun a => den M c₁ (ext ρ a))
      (fun b => den M c₂ (ext ρ b)) (den M e₁ ρ)) _
    jcases M.sum_sub _ _ _ _ (se.mem_sum ρ h) with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
    · rw [e, M.case_inl _ _ _ _ _ ha]
      exact case_left hC sc₁ ρ h a ha
    · rw [e, M.case_inr _ _ _ _ _ hb]
      exact case_right hC sc₂ ρ h b hb
  · exact (M.dt_case (sA.dt ρ hd h) (sB.dt ρ hd h) (se.dt ρ hd h) (sc₁.under hd h (sA.dt ρ hd h))
      (sc₂.under hd h (sB.dt ρ hd h)) :
      M.DT V fun e => M.caseV (den M A (ρ e)) (den M B (ρ e)) (fun a => den M c₁ (ext (ρ e) a))
        (fun b => den M c₂ (ext (ρ e) b)) (den M e₁ (ρ e)))
  · obtain ⟨k₁, hk₁⟩ := Maj.cast (rsh_instInl l A B C) sc₁.maj
    obtain ⟨k₂, hk₂⟩ := Maj.cast (rsh_instInr l A B C) sc₂.maj
    obtain ⟨ma, mb, hm⟩ := sum_codes hAs hBs se
    refine Maj.cast (rsh_inst C e₁ he).symm
      ⟨.sup2 (.app (.lam k₁) ma) (.app (.lam k₂) mb), fun ρ δ k => ?_⟩
    show Bd M.toBase (rsh C) (dsup2 M.toBase _ (k₁.den M.toBase (δ.cons (ma.den M.toBase δ)))
        (k₂.den M.toBase (δ.cons (mb.den M.toBase δ))))
      (M.caseV (den M A ρ) (den M B ρ) (fun a => den M c₁ (ext ρ a)) (fun b => den M c₂ (ext ρ b))
        (den M e₁ ρ))
    have := Bd.cl M.toBase (rsh C) (dsup2 M.toBase _ (k₁.den M.toBase (δ.cons (ma.den M.toBase δ)))
        (k₂.den M.toBase (δ.cons (mb.den M.toBase δ))))
      (M.caseV (den M A ρ) (den M B ρ) (fun a => den M c₁ (ext ρ a)) (fun b => den M c₂ (ext ρ b))
        (den M e₁ ρ))
    jcases M.sum_sub _ _ _ _ (se.mem_sum ρ k.1) with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
    · have hb1 := hk₁ (ext ρ a) (δ.cons (ma.den M.toBase δ))
        ⟨valid_ext k.1 ha, envBd_ext k.2 (envBd_den k.2 ma) ((hm ρ δ k).1 a e)⟩
      rw [e, M.case_inl _ _ _ _ _ ha]
      exact Bd_sup2_l M.toBase (rsh C) _ _ _ hb1
    · have hb2 := hk₂ (ext ρ b) (δ.cons (mb.den M.toBase δ))
        ⟨valid_ext k.1 hb, envBd_ext k.2 (envBd_den k.2 mb) ((hm ρ δ k).2 b e)⟩
      rw [e, M.case_inr _ _ _ _ _ hb]
      exact Bd_sup2_r M.toBase (rsh C) _ _ _ hb2

/-- **`iotaInl`.** -/
theorem iotaInl {a : Tm n} (hAs : l ≠ 2 → sh A = .small) (hBs : l ≠ 2 → sh B = .small)
    (ha : sh a = .small) (hA : ∀ k, A ≠ .sort (k + 2)) (sA : Sem M Γ A A (.sort l))
    (sB : Sem M Γ B B (.sort l)) (sa : Sem M Γ a a A) :
    Sem M Γ (.sumRec l l' A B C c₁ c₂ (.inl l A B a)) (c₁.inst a) (C.inst (.inl l A B a)) := by
  have h1 := sumRec (C₂ := C) (l' := l') hC (sc₁.trans sc₁.symm) (sc₂.trans sc₂.symm) hAs hBs
    (e₁ := .inl l A B a) rfl sA sB (inl (A₂ := A) (B₂ := B) hA sa)
  refine ⟨fun ρ h => ?_, h1.mem, h1.dt, h1.maj⟩
  rw [den_inst M c₁ a ha]
  exact M.case_inl _ _ _ _ _ (sa.mem' hA ρ h)

/-- **`iotaInr`.** -/
theorem iotaInr {b : Tm n} (hAs : l ≠ 2 → sh A = .small) (hBs : l ≠ 2 → sh B = .small)
    (hb : sh b = .small) (hB : ∀ k, B ≠ .sort (k + 2)) (sA : Sem M Γ A A (.sort l))
    (sB : Sem M Γ B B (.sort l)) (sb : Sem M Γ b b B) :
    Sem M Γ (.sumRec l l' A B C c₁ c₂ (.inr l A B b)) (c₂.inst b) (C.inst (.inr l A B b)) := by
  have h1 := sumRec (C₂ := C) (l' := l') hC (sc₁.trans sc₁.symm) (sc₂.trans sc₂.symm) hAs hBs
    (e₁ := .inr l A B b) rfl sA sB (inr (A₂ := A) (B₂ := B) hB sb)
  refine ⟨fun ρ h => ?_, h1.mem, h1.dt, h1.maj⟩
  rw [den_inst M c₂ b hb]
  exact M.case_inr _ _ _ _ _ (sb.mem' hB ρ h)

end Rec

/-- **`sumRecAnn`.** -/
theorem sumRecAnn {l l' : Nat} {A A' B B' : Tm n} {C c₁ c₂ : Tm (n + 1)} {x e t : Tm n}
    (sA : Sem M Γ A A' (.sort l)) (sB : Sem M Γ B B' (.sort l))
    (s : Sem M Γ x (.sumRec l l' A B C c₁ c₂ e) t) : Sem M Γ x (.sumRec l l' A' B' C c₁ c₂ e) t :=
  s.eq_right fun ρ h => by
    show M.caseV (den M A ρ) (den M B ρ) _ _ _ = M.caseV (den M A' ρ) (den M B' ρ) _ _ _
    rw [sA.eq ρ h, sB.eq ρ h]

end Sem

end Constructive
