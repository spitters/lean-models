/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Pi

/-!
# The rules of `Σ` and of `PUnit` over the interface

The rule lemmas of `Sem` (equal values, membership, definability, **majorant**) for `sigDF`, `pairDF`, `fstDF`,
`sndDF`, `fstBeta`, `sndBeta`, `sigEta`, `unitDF`, `starDF`, `unitEta`. The side hypotheses on shapes are those of
`Constructive.Interpretation.Pi`. Write `e*` for the majorant of a term `e`.

* `Sem.sig`: the majorant of `Σ x : A, B` at `Type` is `nxt³ (sup2 A* (B*[x := bot]))`.
* `Sem.pair`: the majorant is `pair a* b*`; that the value is a member of `Σ` uses this majorant.
* `Sem.fst`, `Sem.snd`: the majorants are `fst p*`, `snd p*`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {Bt : Type u} {M : GFrame S Bt}

/-! ## The shape of `Σ` -/

theorem rsh_sig_small {n : Nat} {l₁ l₂ : Nat} {A : Tm n} {B : Tm (n + 1)} (h : max 1 (max l₁ l₂) ≠ 2) :
    rsh (.sig l₁ l₂ A B) = .small := by
  show toR (if max 1 (max l₁ l₂) = 2 then Sh.prod (shl l₁ (sh A)) (shl l₂ (sh B)) else Sh.small) = .small
  split
  · exact absurd ‹_› h
  · rfl

theorem rsh_sig2 {n : Nat} {l₁ l₂ : Nat} {A : Tm n} {B : Tm (n + 1)} (h : max 1 (max l₁ l₂) = 2)
    (hA : l₁ ≠ 2 → sh A = .small) (hB : l₂ ≠ 2 → sh B = .small) :
    rsh (.sig l₁ l₂ A B) = .prod (rsh A) (rsh B) := by
  show toR (if max 1 (max l₁ l₂) = 2 then Sh.prod (shl l₁ (sh A)) (shl l₂ (sh B)) else Sh.small) = _
  split
  · rw [shl_eq hA, shl_eq hB]
    rfl
  · exact absurd h ‹_›

theorem rsh_sig_congr {n : Nat} {l₁ l₂ : Nat} {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)} (hA : sh A₁ = sh A₂)
    (hB : sh B₁ = sh B₂) : rsh (.sig l₁ l₂ A₁ B₁) = rsh (.sig l₁ l₂ A₂ B₂) := by
  show toR (sh (.sig l₁ l₂ A₁ B₁)) = toR (sh (.sig l₁ l₂ A₂ B₂))
  rw [sh_sig, sh_sig, hA, hB]

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-- A code of a class that holds the value of a type of level at most `1`. -/
theorem tyCode {l : Nat} {A A' : Tm n} (hl : l ≤ 1) (sA : Sem M Γ A A' (.sort l)) :
    ∃ cA : Sk Bt (csh Γ) .ty, ∀ ρ δ, Valid M Γ ρ ∧ EnvBd M Γ ρ δ → (cA.den M.toBase δ).P (den M A ρ) := by
  match l, sA, hl with
  | 0, sA, _ =>
    exact ⟨.base M.bt, fun ρ δ k => M.st_trans _ _ _ M.two_st (sA.mem_srt (Nat.zero_le 1) ρ k.1)⟩
  | 1, sA, _ => exact sA.maj
  | j + 2, _, hl => exact absurd (Nat.le_of_succ_le_succ hl) (Nat.not_succ_le_zero _)

/-! ## `Σ` -/

/-- **`sigDF`.** -/
theorem sig {l₁ l₂ : Nat} {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)} (hA : sh A₁ = sh A₂) (hB : sh B₁ = sh B₂)
    (hAs : l₁ ≠ 2 → sh A₁ = .small) (sA : Sem M Γ A₁ A₂ (.sort l₁))
    (sB : Sem M (Γ.snoc A₁) B₁ B₂ (.sort l₂)) :
    Sem M Γ (.sig l₁ l₂ A₁ B₁) (.sig l₁ l₂ A₂ B₂) (.sort (max 1 (max l₁ l₂))) := by
  refine ⟨fun ρ h => ?_, fun ρ h ht => ?_, fun ρ hd h => ?_, ?_⟩
  · show M.sgV (rsh (.sig l₁ l₂ A₁ B₁)) (den M A₁ ρ) (fun a => den M B₁ (ext ρ a)) =
      M.sgV (rsh (.sig l₁ l₂ A₂ B₂)) (den M A₂ ρ) (fun a => den M B₂ (ext ρ a))
    rw [← rsh_sig_congr hA hB, ← sA.eq ρ h]
    exact M.sgV_congr _ _ _ _ fun a ha => sB.eq _ (valid_ext h ha)
  · have hp : 0 < max 1 (max l₁ l₂) := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
    exact absurd (congrArg Tm.sort (Nat.succ_pred_eq_of_pos hp).symm) (ht _)
  · exact (M.dt_sg _ (sA.dt ρ hd h) (sB.under hd h (sA.dt ρ hd h)) :
      M.DT _ fun e => M.sgV _ (den M A₁ (ρ e)) fun a => den M B₁ (ext (ρ e) a))
  · cases Nat.decEq (max 1 (max l₁ l₂)) 1 with
    | isFalse h1 => exact Maj.small (rsh_sort_ne h1)
    | isTrue h1 =>
      have hm : max l₁ l₂ ≤ 1 := Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_of_eq h1)
      have hl₁ : l₁ ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) hm
      have hl₂ : l₂ ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) hm
      have hne : l₁ ≠ 2 := fun e => by
        rw [e] at hl₁
        exact absurd hl₁ (by decide)
      have hsm : rsh A₁ = .small := congrArg toR (hAs hne)
      obtain ⟨cA, hcA⟩ := tyCode hl₁ sA
      obtain ⟨cB, hcB⟩ := tyCode hl₂ sB
      refine Maj.cast (show RSh.ty = rsh (.sort (max 1 (max l₁ l₂))) from by rw [h1]; rfl)
        ⟨.nxt (.nxt (.nxt (.sup2 cA (.app (.lam cB) (.bot (rsh A₁).m))))), fun ρ δ k => ?_⟩
      intro p hp q hq w hw
      show J ((cA.den M.toBase δ).P w ∨ (cB.den M.toBase (δ.cons (dbot M.toBase _))).P w)
      have hp : M.mem p (M.sgV (rsh (.sig l₁ l₂ A₁ B₁)) (den M A₁ ρ) fun a => den M B₁ (ext ρ a)) := hp
      jobtain ⟨a, b, ha, hb, e⟩ := M.sg_sub _ _ _ _ hp
      subst e
      jcases M.mem_mem_pr a b q w hq hw with e | e
      · subst e
        exact ret (Or.inl ((cA.den M.toBase δ).trans _ _ (hcA ρ δ k) ha))
      · subst e
        have hB' := hcB (ext ρ a) (δ.cons (dbot M.toBase _))
          ⟨valid_ext k.1 ha, envBd_ext k.2 (G.closed M.toBase (.bot (rsh A₁).m)) (Bd_small hsm _ _)⟩
        exact ret (Or.inr ((cB.den M.toBase (δ.cons (dbot M.toBase _))).trans _ _ hB' hb))

/-- **`pairDF`.** -/
theorem pair {l₁ l₂ : Nat} {A a₁ a₂ b₁ b₂ : Tm n} {B : Tm (n + 1)} (hAs : l₁ ≠ 2 → sh A = .small)
    (hBs : l₂ ≠ 2 → sh B = .small) (ha : sh a₁ = .small) (hA : ∀ k, A ≠ .sort (k + 2))
    (hBi : ∀ k, B.inst a₁ ≠ .sort (k + 2)) (sB : Sem M (Γ.snoc A) B B (.sort l₂))
    (sa : Sem M Γ a₁ a₂ A) (sb : Sem M Γ b₁ b₂ (B.inst a₁)) :
    Sem M Γ (.pair l₁ l₂ A B a₁ b₁) (.pair l₁ l₂ A B a₂ b₂) (.sig l₁ l₂ A B) := by
  have hmaj : Maj M Γ (rsh (.sig l₁ l₂ A B)) (den M (.pair l₁ l₂ A B a₁ b₁)) := by
    cases Nat.decEq (max 1 (max l₁ l₂)) 2 with
    | isFalse h2 => exact Maj.small (rsh_sig_small h2)
    | isTrue h2 =>
      obtain ⟨ca, hca⟩ := sa.maj
      obtain ⟨cb, hcb⟩ := sb.maj.cast (rsh_inst B a₁ ha)
      refine Maj.cast (rsh_sig2 h2 hAs hBs).symm ⟨.pair ca cb, fun ρ δ k => ?_⟩
      refine ⟨?_, ?_⟩
      · show Bd M.toBase (rsh A) (ca.den M.toBase δ) (M.fst (M.pr (den M a₁ ρ) (den M b₁ ρ)))
        rw [M.fst_pr]
        exact hca ρ δ k
      · show Bd M.toBase (rsh B) (cb.den M.toBase δ) (M.snd (M.pr (den M a₁ ρ) (den M b₁ ρ)))
        rw [M.snd_pr]
        exact hcb ρ δ k
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun ρ hd h => M.dt_pr (sa.dt ρ hd h) (sb.dt ρ hd h), hmaj⟩
  · show M.pr (den M a₁ ρ) (den M b₁ ρ) = M.pr (den M a₂ ρ) (den M b₂ ρ)
    rw [sa.eq ρ h, sb.eq ρ h]
  · have hb := sb.mem' hBi ρ h
    rw [den_inst M B a₁ ha] at hb
    refine M.pr_mem _ _ (fun a => den M B (ext ρ a)) _ _ (sB.base h) (sa.mem' hA ρ h) hb ?_
    obtain ⟨c, hc⟩ := hmaj
    show J (∃ m, G M.toBase _ m ∧ Bd M.toBase _ m _)
    jobtain ⟨δ, hδ⟩ := valid_env Γ ρ h
    exact ret ⟨_, envBd_den hδ c, hc ρ δ ⟨h, hδ⟩⟩

/-- The value of a term of a `Σ` is a pair of members. -/
theorem sig_mem {l₁ l₂ : Nat} {A p₁ p₂ : Tm n} {B : Tm (n + 1)} (sp : Sem M Γ p₁ p₂ (.sig l₁ l₂ A B))
    (ρ : Env S n) (h : Valid M Γ ρ) :
    J (∃ a b, M.mem a (den M A ρ) ∧ M.mem b (den M B (ext ρ a)) ∧ den M p₁ ρ = M.pr a b) :=
  M.sg_sub _ _ _ _ (sp.mem ρ h fun k e => by cases e)

/-- **`fstDF`.** -/
theorem fst {l₁ l₂ : Nat} {A p₁ p₂ : Tm n} {B : Tm (n + 1)} (hAs : l₁ ≠ 2 → sh A = .small)
    (hBs : l₂ ≠ 2 → sh B = .small) (hl₂ : l₂ ≤ 2) (sp : Sem M Γ p₁ p₂ (.sig l₁ l₂ A B)) :
    Sem M Γ (.fst l₁ l₂ A B p₁) (.fst l₁ l₂ A B p₂) A := by
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun ρ hd h => M.dt_fst (sp.dt ρ hd h), ?_⟩
  · show M.fst (den M p₁ ρ) = M.fst (den M p₂ ρ)
    rw [sp.eq ρ h]
  · show M.mem (M.fst (den M p₁ ρ)) (den M A ρ)
    jobtain ⟨a, b, ha, hb, e⟩ := sp.sig_mem ρ h
    rw [e, M.fst_pr]
    exact ha
  · cases Nat.decEq l₁ 2 with
    | isFalse h2 => exact Maj.small (congrArg toR (hAs h2))
    | isTrue h2 =>
      subst h2
      have h2 : max 1 (max 2 l₂) = 2 := by rw [Nat.max_eq_left hl₂]; rfl
      obtain ⟨cp, hcp⟩ := sp.maj.cast (rsh_sig2 h2 hAs hBs)
      exact ⟨.fst cp, fun ρ δ k => (hcp ρ δ k).1⟩

/-- **`sndDF`.** -/
theorem snd {l₁ l₂ : Nat} {A p₁ p₂ : Tm n} {B : Tm (n + 1)} (hAs : l₁ ≠ 2 → sh A = .small)
    (hBs : l₂ ≠ 2 → sh B = .small) (hl₁ : l₁ ≤ 2) (sp : Sem M Γ p₁ p₂ (.sig l₁ l₂ A B)) :
    Sem M Γ (.snd l₁ l₂ A B p₁) (.snd l₁ l₂ A B p₂) (B.inst (.fst l₁ l₂ A B p₁)) := by
  have hs : sh (Tm.fst l₁ l₂ A B p₁) = .small := rfl
  refine ⟨fun ρ h => ?_, fun ρ h _ => ?_, fun ρ hd h => M.dt_snd' (sp.dt ρ hd h), ?_⟩
  · show M.snd (den M p₁ ρ) = M.snd (den M p₂ ρ)
    rw [sp.eq ρ h]
  · rw [den_inst M B _ hs]
    show M.mem (M.snd (den M p₁ ρ)) (den M B (ext ρ (M.fst (den M p₁ ρ))))
    jobtain ⟨a, b, ha, hb, e⟩ := sp.sig_mem ρ h
    rw [e, M.fst_pr, M.snd_pr]
    exact hb
  · refine Maj.cast (rsh_inst B _ hs).symm ?_
    cases Nat.decEq l₂ 2 with
    | isFalse h2 => exact Maj.small (congrArg toR (hBs h2))
    | isTrue h2 =>
      subst h2
      have h2 : max 1 (max l₁ 2) = 2 := by rw [Nat.max_eq_right hl₁]; rfl
      obtain ⟨cp, hcp⟩ := sp.maj.cast (rsh_sig2 h2 hAs hBs)
      exact ⟨.snd cp, fun ρ δ k => (hcp ρ δ k).2⟩

/-- **`fstBeta`.** -/
theorem fstBeta {l₁ l₂ : Nat} {A a b : Tm n} {B : Tm (n + 1)} (sa : Sem M Γ a a A) :
    Sem M Γ (.fst l₁ l₂ A B (.pair l₁ l₂ A B a b)) a A := sa.of_eq fun _ _ => M.fst_pr _ _

/-- **`sndBeta`.** -/
theorem sndBeta {l₁ l₂ : Nat} {A a b : Tm n} {B : Tm (n + 1)} (sb : Sem M Γ b b (B.inst a)) :
    Sem M Γ (.snd l₁ l₂ A B (.pair l₁ l₂ A B a b)) b (B.inst a) := sb.of_eq fun _ _ => M.snd_pr _ _

/-- **`sigEta`.** -/
theorem sigEta {l₁ l₂ : Nat} {A p : Tm n} {B : Tm (n + 1)} (sp : Sem M Γ p p (.sig l₁ l₂ A B)) :
    Sem M Γ (.pair l₁ l₂ A B (.fst l₁ l₂ A B p) (.snd l₁ l₂ A B p)) p (.sig l₁ l₂ A B) :=
  sp.of_eq fun ρ h => by
    show M.pr (M.fst (den M p ρ)) (M.snd (den M p ρ)) = den M p ρ
    have := M.eq_cl (M.pr (M.fst (den M p ρ)) (M.snd (den M p ρ))) (den M p ρ)
    jobtain ⟨a, b, ha, hb, e⟩ := sp.sig_mem ρ h
    rw [e, M.fst_pr, M.snd_pr]

/-! ## `PUnit` -/

/-- **`unitDF`.** -/
theorem unit (l : Nat) : Sem M Γ (.unit l) (.unit l) (.sort l) := by
  refine ⟨fun _ _ => rfl, fun ρ h ht => ?_, fun _ _ _ => M.dt_const _ _, ?_⟩
  · cases l with
    | zero => exact M.one_two
    | succ k => exact absurd rfl (ht k)
  · cases Nat.decEq l 1 with
    | isFalse h1 => exact Maj.small (rsh_sort_ne h1)
    | isTrue h1 =>
      subst h1
      exact ⟨.base M.bt, fun _ _ _ => M.st_trans _ _ _ M.two_st M.one_two⟩

/-- **`starDF`.** -/
theorem star (l : Nat) : Sem M Γ (.star l) (.star l) (.unit l) :=
  ⟨fun _ _ => rfl, fun _ _ _ => (M.mem_one _).2 rfl, fun _ _ _ => M.dt_const _ _, Maj.small rfl⟩

/-- **`unitEta`.** -/
theorem unitEta {l : Nat} {e : Tm n} (s : Sem M Γ e e (.unit l)) : Sem M Γ e (.star l) (.unit l) :=
  s.eq_right fun ρ h => (M.mem_one _).1 (s.mem ρ h fun k e => by cases e)

end Sem

end Constructive
