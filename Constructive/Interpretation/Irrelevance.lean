/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.LargeVariables
import Constructive.Interpretation.Substitution
import Constructive.Interpretation.Nat

/-!
# The value does not read the variables that do not occur

`Tm.hasBad b e = false` says that no variable marked by `b` occurs in `e` at a place that the value reads.

* `sh_subst_bad`, `den_subst_bad`: the shape and the value of a substituted term, when the substituents of the
  unmarked variables have the shape `small` and no marked variable occurs (nothing is asked of the other
  substituents);
* `den_congr_bad`: the value depends only on the unmarked variables, when no marked variable occurs;
* `get_fix`, `get_fix_bad`: the types of the variables of `Ctx.fix`;
* `Sem.of_den`: validity reads its terms through the value, the shape of the type, and whether the type is a
  sort from `Sort 1` on;
* `Sem.instB`, `Sem.substB`: the rules `instDF` and `substDF` over `Ctx.fix`, without a condition on the
  substituents of the bad variables.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth] {S : Type v} {B : Type u}

namespace BD

theorem or_false : ∀ {a b : Bool}, (a || b) = false → a = false ∧ b = false
  | false, false, _ => ⟨rfl, rfl⟩
  | false, true, h => nomatch h
  | true, false, h => nomatch h
  | true, true, h => nomatch h

/-- The hypothesis on the substituents, under a binder. -/
theorem lift_sh {n m : Nat} {b : Fin n → Bool} {σ : Fin n → Tm m} (h : ∀ i, b i = false → sh (σ i) = .small) :
    ∀ i, liftB b i = false → sh (Tm.liftS σ i) = .small :=
  fcases (α := fun i => liftB b i = false → sh (Tm.liftS σ i) = .small) (fun _ => rfl)
    fun i hi => (sh_ren (σ i) Fin.succ).trans (h i hi)

/-- If two substitutions agree on the unmarked variables and one sends the term to a sort, so does the other. -/
theorem subst_sort_tr {n m : Nat} {b : Fin n → Bool} {σ₁ σ₂ : Fin n → Tm m} (hag : ∀ i, b i = false → σ₁ i = σ₂ i)
    {e : Tm n} (he : e.hasBad b = false) {l : Nat} (h : e.subst σ₁ = .sort l) : e.subst σ₂ = .sort l := by
  rcases subst_eq_sort h with e' | ⟨i, e', hi⟩
  · subst e'
    rfl
  · subst e'
    have : σ₁ i = σ₂ i := hag i he
    show σ₂ i = _
    rw [← this]
    exact hi

end BD

/-- **The shape of a substituted term**, when the substituents of the unmarked variables have the shape
`small` and no marked variable occurs. -/
theorem sh_subst_bad {n : Nat} (e : Tm n) : ∀ {m : Nat} (b : Fin n → Bool) (σ : Fin n → Tm m),
    (∀ i, b i = false → sh (σ i) = .small) → e.hasBad b = false → sh (e.subst σ) = sh e := by
  induction e with
  | var i => intro m b σ h he; exact h i he
  | sort l => intro m b σ h he; rfl
  | pi l₁ l₂ A B ihA ihB =>
    intro m b σ h he
    have he := BD.or_false he
    simp only [Tm.subst, sh, ihA b σ h he.1, ihB _ _ (BD.lift_sh h) he.2]
  | lam l₁ l₂ A B b _ _ _ => intro m b σ h he; rfl
  | app l₁ l₂ A B f a _ _ _ _ => intro m b σ h he; rfl
  | nat => intro m b σ h he; rfl
  | zero => intro m b σ h he; rfl
  | succ e _ => intro m b σ h he; rfl
  | natRec l C z s e _ _ _ _ => intro m b σ h he; rfl
  | letE A v b _ _ _ => intro m b σ h he; rfl
  | eq l A a b _ _ _ => intro m b σ h he; rfl
  | refl l A a _ _ => intro m b σ h he; rfl
  | eqRec l₁ l A a C x b p _ _ _ _ _ _ => intro m b σ h he; rfl
  | sig l₁ l₂ A B ihA ihB =>
    intro m b σ h he
    have he := BD.or_false he
    simp only [Tm.subst, sh, ihA b σ h he.1, ihB _ _ (BD.lift_sh h) he.2]
  | pair l₁ l₂ A B a b _ _ _ _ => intro m b σ h he; rfl
  | fst l₁ l₂ A B p _ _ _ => intro m b σ h he; rfl
  | snd l₁ l₂ A B p _ _ _ => intro m b σ h he; rfl
  | quot l A q ihA _ =>
    intro m b σ h he
    have he := BD.or_false he
    simp only [Tm.subst, sh, ihA b σ h he.1]
  | quotMk l A q a _ _ _ => intro m b σ h he; rfl
  | quotSound l A q a b p _ _ _ _ _ => intro m b σ h he; rfl
  | quotLift l l₂ A q B f h e _ _ _ _ _ _ => intro m b σ h he; rfl
  | quotInd l A q β h e _ _ _ _ _ => intro m b σ h he; rfl
  | sum l A B ihA ihB =>
    intro m b σ h he
    have he := BD.or_false he
    simp only [Tm.subst, sh, ihA b σ h he.1, ihB b σ h he.2]
  | inl l A B a _ _ _ => intro m b σ h he; rfl
  | inr l A B b _ _ _ => intro m b σ h he; rfl
  | sumRec l l' A B C c₁ c₂ e _ _ _ _ _ _ => intro m b σ h he; rfl
  | unit l => intro m b σ h he; rfl
  | star l => intro m b σ h he; rfl

section den

variable (M : GFrame S B)

/-- **The value of a substituted term**, when the substituents of the unmarked variables have the shape `small`
and no marked variable occurs. -/
theorem den_subst_bad {n : Nat} (e : Tm n) : ∀ {m : Nat} (b : Fin n → Bool) (σ : Fin n → Tm m),
    (∀ i, b i = false → sh (σ i) = .small) → e.hasBad b = false →
    ∀ ρ : Env S m, den M (e.subst σ) ρ = den M e fun i => den M (σ i) ρ := by
  induction e with
  | var i => intro m b σ hσ he ρ; rfl
  | sort l => intro m b σ hσ he ρ; rfl
  | pi l₁ l₂ A B ihA ihB =>
    intro m b σ hσ he ρ
    have h : rsh (Tm.pi l₁ l₂ (A.subst σ) (B.subst (Tm.liftS σ))) = rsh (Tm.pi l₁ l₂ A B) :=
      congrArg toR (sh_subst_bad (Tm.pi l₁ l₂ A B) b σ hσ he)
    have he := BD.or_false he
    simp only [Tm.subst, den, ihA b σ hσ he.1, ihB _ _ (BD.lift_sh hσ) he.2, ext_liftS, h]
  | lam l₁ l₂ A B e ihA _ ihe =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    simp only [Tm.subst, den, ihA b σ hσ he.1, ihe _ _ (BD.lift_sh hσ) he.2, ext_liftS]
  | app l₁ l₂ A B f a _ _ ihf iha =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    simp only [Tm.subst, den, ihf b σ hσ he.1, iha b σ hσ he.2]
  | nat => intro m b σ hσ he ρ; rfl
  | zero => intro m b σ hσ he ρ; rfl
  | succ e ih => intro m b σ hσ he ρ; simp only [Tm.subst, den, ih b σ hσ he]
  | natRec l C z s e _ ihz ihs ihe =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    have he' := BD.or_false he.1
    simp only [Tm.subst, den, ihz b σ hσ he'.1, ihs _ _ (BD.lift_sh (BD.lift_sh hσ)) he'.2, ihe b σ hσ he.2,
      ext_liftS]
  | letE A v e _ ihv ihe =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    simp only [Tm.subst, den, ihv b σ hσ he.1, ihe _ _ (BD.lift_sh hσ) he.2, ext_liftS]
  | eq l A x y _ ihx ihy =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    simp only [Tm.subst, den, ihx b σ hσ he.1, ihy b σ hσ he.2]
  | refl l A a => intro m b σ hσ he ρ; rfl
  | eqRec l₁ l A a C x y p _ _ _ ihx => intro m b σ hσ he ρ; simp only [Tm.subst, den, ihx b σ hσ he]
  | sig l₁ l₂ A B ihA ihB =>
    intro m b σ hσ he ρ
    have h : rsh (Tm.sig l₁ l₂ (A.subst σ) (B.subst (Tm.liftS σ))) = rsh (Tm.sig l₁ l₂ A B) :=
      congrArg toR (sh_subst_bad (Tm.sig l₁ l₂ A B) b σ hσ he)
    have he := BD.or_false he
    simp only [Tm.subst, den, ihA b σ hσ he.1, ihB _ _ (BD.lift_sh hσ) he.2, ext_liftS, h]
  | pair l₁ l₂ A B x y _ _ ihx ihy =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    simp only [Tm.subst, den, ihx b σ hσ he.1, ihy b σ hσ he.2]
  | fst l₁ l₂ A B p _ _ ihp => intro m b σ hσ he ρ; simp only [Tm.subst, den, ihp b σ hσ he]
  | snd l₁ l₂ A B p _ _ ihp => intro m b σ hσ he ρ; simp only [Tm.subst, den, ihp b σ hσ he]
  | quot l A q ihA ihq =>
    intro m b σ hσ he ρ
    have h : rsh (Tm.quot l (A.subst σ) (q.subst σ)) = rsh (Tm.quot l A q) :=
      congrArg toR (sh_subst_bad (Tm.quot l A q) b σ hσ he)
    have he := BD.or_false he
    simp only [Tm.subst, den, ihA b σ hσ he.1, ihq b σ hσ he.2, h]
  | quotMk l A q a ihA ihq iha =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    have he' := BD.or_false he.1
    simp only [Tm.subst, den, ihA b σ hσ he'.1, ihq b σ hσ he'.2, iha b σ hσ he.2]
  | quotSound l A q a x p => intro m b σ hσ he ρ; rfl
  | quotLift l l₂ A q C f h e _ _ _ ihf _ ihe =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    simp only [Tm.subst, den, ihf b σ hσ he.1, ihe b σ hσ he.2]
  | quotInd l A q β h e => intro m b σ hσ he ρ; rfl
  | sum l A C ihA ihC =>
    intro m b σ hσ he ρ
    have h : rsh (Tm.sum l (A.subst σ) (C.subst σ)) = rsh (Tm.sum l A C) :=
      congrArg toR (sh_subst_bad (Tm.sum l A C) b σ hσ he)
    have he := BD.or_false he
    simp only [Tm.subst, den, ihA b σ hσ he.1, ihC b σ hσ he.2, h]
  | inl l A C a _ _ iha => intro m b σ hσ he ρ; simp only [Tm.subst, den, iha b σ hσ he]
  | inr l A C a _ _ iha => intro m b σ hσ he ρ; simp only [Tm.subst, den, iha b σ hσ he]
  | sumRec l l' A C D c₁ c₂ e ihA ihC _ ih₁ ih₂ ihe =>
    intro m b σ hσ he ρ
    have he := BD.or_false he
    have h4 := BD.or_false he.1
    have h3 := BD.or_false h4.1
    have h2 := BD.or_false h3.1
    simp only [Tm.subst, den, ihA b σ hσ h2.1, ihC b σ hσ h2.2, ih₁ _ _ (BD.lift_sh hσ) h3.2,
      ih₂ _ _ (BD.lift_sh hσ) h4.2, ihe b σ hσ he.2, ext_liftS]
  | unit l => intro m b σ hσ he ρ; rfl
  | star l => intro m b σ hσ he ρ; rfl

/-- Two valuations that agree on the unmarked variables, under a binder. -/
theorem BD.lift_env {n : Nat} {b : Fin n → Bool} {ρ ρ' : Env S n} (h : ∀ i, b i = false → ρ i = ρ' i) (a : S) :
    ∀ i, liftB b i = false → ext ρ a i = ext ρ' a i :=
  fcases (α := fun i => liftB b i = false → ext ρ a i = ext ρ' a i) (fun _ => rfl) fun i hi => h i hi

/-- **The value depends only on the unmarked variables**, when no marked variable occurs. -/
theorem den_congr_bad {n : Nat} (e : Tm n) : ∀ (b : Fin n → Bool), e.hasBad b = false → ∀ {ρ ρ' : Env S n},
    (∀ i, b i = false → ρ i = ρ' i) → den M e ρ = den M e ρ' := by
  induction e with
  | var i => intro b he ρ ρ' h; exact h i he
  | sort l => intro b he ρ ρ' h; rfl
  | pi l₁ l₂ A C ihA ihC =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    have e : (fun a => den M C (ext ρ a)) = fun a => den M C (ext ρ' a) :=
      funext fun a => ihC _ he.2 (BD.lift_env h a)
    simp only [den, ihA b he.1 h, e]
  | lam l₁ l₂ A C x ihA _ ihx =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    have e : (fun a => den M x (ext ρ a)) = fun a => den M x (ext ρ' a) :=
      funext fun a => ihx _ he.2 (BD.lift_env h a)
    simp only [den, ihA b he.1 h, e]
  | app l₁ l₂ A C f a _ _ ihf iha =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    simp only [den, ihf b he.1 h, iha b he.2 h]
  | nat => intro b he ρ ρ' h; rfl
  | zero => intro b he ρ ρ' h; rfl
  | succ e ih => intro b he ρ ρ' h; simp only [den, ih b he h]
  | natRec l C z s e _ ihz ihs ihe =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    have he' := BD.or_false he.1
    have e : (fun m x => den M s (ext (ext ρ m) x)) = fun m x => den M s (ext (ext ρ' m) x) :=
      funext fun m => funext fun x => ihs _ he'.2 (BD.lift_env (BD.lift_env h m) x)
    simp only [den, ihz b he'.1 h, ihe b he.2 h, e]
  | letE A v x _ ihv ihx =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    simp only [den, ihv b he.1 h]
    exact ihx _ he.2 (BD.lift_env h _)
  | eq l A x y _ ihx ihy =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    simp only [den, ihx b he.1 h, ihy b he.2 h]
  | refl l A a => intro b he ρ ρ' h; rfl
  | eqRec l₁ l A a C x y p _ _ _ ihx => intro b he ρ ρ' h; simp only [den, ihx b he h]
  | sig l₁ l₂ A C ihA ihC =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    have e : (fun a => den M C (ext ρ a)) = fun a => den M C (ext ρ' a) :=
      funext fun a => ihC _ he.2 (BD.lift_env h a)
    simp only [den, ihA b he.1 h, e]
  | pair l₁ l₂ A C x y _ _ ihx ihy =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    simp only [den, ihx b he.1 h, ihy b he.2 h]
  | fst l₁ l₂ A C p _ _ ihp => intro b he ρ ρ' h; simp only [den, ihp b he h]
  | snd l₁ l₂ A C p _ _ ihp => intro b he ρ ρ' h; simp only [den, ihp b he h]
  | quot l A q ihA ihq =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    simp only [den, ihA b he.1 h, ihq b he.2 h]
  | quotMk l A q a ihA ihq iha =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    have he' := BD.or_false he.1
    simp only [den, ihA b he'.1 h, ihq b he'.2 h, iha b he.2 h]
  | quotSound l A q a x p => intro b he ρ ρ' h; rfl
  | quotLift l l₂ A q C f k e _ _ _ ihf _ ihe =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    simp only [den, ihf b he.1 h, ihe b he.2 h]
  | quotInd l A q β k e => intro b he ρ ρ' h; rfl
  | sum l A C ihA ihC =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    simp only [den, ihA b he.1 h, ihC b he.2 h]
  | inl l A C a _ _ iha => intro b he ρ ρ' h; simp only [den, iha b he h]
  | inr l A C a _ _ iha => intro b he ρ ρ' h; simp only [den, iha b he h]
  | sumRec l l' A C D c₁ c₂ e ihA ihC _ ih₁ ih₂ ihe =>
    intro b he ρ ρ' h
    have he := BD.or_false he
    have h4 := BD.or_false he.1
    have h3 := BD.or_false h4.1
    have h2 := BD.or_false h3.1
    have e₁ : (fun a => den M c₁ (ext ρ a)) = fun a => den M c₁ (ext ρ' a) :=
      funext fun a => ih₁ _ h3.2 (BD.lift_env h a)
    have e₂ : (fun a => den M c₂ (ext ρ a)) = fun a => den M c₂ (ext ρ' a) :=
      funext fun a => ih₂ _ h4.2 (BD.lift_env h a)
    simp only [den, ihA b h2.1 h, ihC b h2.2 h, ihe b he.2 h, e₁, e₂]
  | unit l => intro b he ρ ρ' h; rfl
  | star l => intro b he ρ ρ' h; rfl

end den

/-! ## The fixed context -/

/-- The type of a good variable is not changed. -/
theorem get_fix : ∀ {n : Nat} {Γ : Ctx n} {i : Fin n}, Γ.bad i = false → Γ.fix.get i = Γ.get i
  | _, .nil, i, _ => i.elim0
  | _, .snoc Γ A, ⟨0, _⟩, h => by
    have h : (A.big || A.hasBad Γ.bad) = false := h
    rw [Ctx.fix_snoc_good h]
    rfl
  | _, .snoc Γ A, ⟨i + 1, hi⟩, h => by
    have h : Γ.bad ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = false := h
    show (Γ.fix.get ⟨i, _⟩).wk = (Γ.get ⟨i, _⟩).wk
    rw [get_fix h]

/-- The type of a bad variable is `Nat`. -/
theorem get_fix_bad : ∀ {n : Nat} {Γ : Ctx n} {i : Fin n}, Γ.bad i = true → Γ.fix.get i = .nat
  | _, .nil, i, _ => i.elim0
  | _, .snoc Γ A, ⟨0, _⟩, h => by
    have h : (A.big || A.hasBad Γ.bad) = true := h
    rw [Ctx.fix_snoc_bad h]
    rfl
  | _, .snoc Γ A, ⟨i + 1, hi⟩, h => by
    have h : Γ.bad ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = true := h
    show (Γ.fix.get ⟨i, _⟩).wk = .nat
    rw [get_fix_bad h]
    rfl

variable {M : GFrame S B}

namespace Sem

variable {n : Nat}

/-- **Validity reads its terms only through the value, the shape of the type, and whether the type is a
sort from `Sort 1` on.** -/
theorem of_den {Γ : Ctx n} {x y t x' y' t' : Tm n} (hx : ∀ ρ, den M x ρ = den M x' ρ)
    (hy : ∀ ρ, den M y ρ = den M y' ρ) (ht : ∀ ρ, den M t ρ = den M t' ρ) (hr : rsh t = rsh t')
    (hs : (∀ k, t' ≠ .sort (k + 1)) → ∀ k, t ≠ .sort (k + 1)) (s : Sem M Γ x y t) : Sem M Γ x' y' t' := by
  have ex : den M x = den M x' := funext hx
  refine ⟨fun ρ h => ?_, fun ρ h hk => ?_, fun ρ hd h => ?_, ?_⟩
  · rw [← hx, ← hy]
    exact s.eq ρ h
  · rw [← hx, ← ht]
    exact s.mem ρ h (hs hk)
  · have := s.dt ρ hd h
    rw [ex] at this
    exact this
  · rw [← hr, ← ex]
    exact s.maj

/-- The value of an instance does not depend on the term, when the variable does not occur. -/
theorem den_inst_irrel {b : Fin (n + 1) → Bool} (hb : b fz = true) {e : Tm (n + 1)} (he : e.hasBad b = false)
    (a a' : Tm n) (ρ : Env S n) : den M (e.inst a) ρ = den M (e.inst a') ρ := by
  have hσ : ∀ c : Tm n, ∀ i, b i = false → sh ((fcases c .var : Fin (n + 1) → Tm n) i) = .small := fun c =>
    fcases (α := fun i => b i = false → sh ((fcases c .var : Fin (n + 1) → Tm n) i) = .small)
      (fun h => absurd (hb.symm.trans h) (by decide)) fun _ _ => rfl
  have e₁ := den_subst_bad M e b _ (hσ a) he ρ
  have e₂ := den_subst_bad M e b _ (hσ a') he ρ
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine den_congr_bad M e b he ?_
  exact fcases (α := fun i => b i = false → den M ((fcases a .var : Fin (n + 1) → Tm n) i) ρ =
    den M ((fcases a' .var : Fin (n + 1) → Tm n) i) ρ)
    (fun h => absurd (hb.symm.trans h) (by decide)) fun _ _ => rfl

theorem sh_inst_irrel {b : Fin (n + 1) → Bool} (hb : b fz = true) {e : Tm (n + 1)} (he : e.hasBad b = false)
    (a a' : Tm n) : sh (e.inst a) = sh (e.inst a') := by
  have hσ : ∀ c : Tm n, ∀ i, b i = false → sh ((fcases c .var : Fin (n + 1) → Tm n) i) = .small := fun c =>
    fcases (α := fun i => b i = false → sh ((fcases c .var : Fin (n + 1) → Tm n) i) = .small)
      (fun h => absurd (hb.symm.trans h) (by decide)) fun _ _ => rfl
  exact (sh_subst_bad e b _ (hσ a) he).trans (sh_subst_bad e b _ (hσ a') he).symm

/-- **Instantiation over the fixed contexts**: the conditions on the substituent and on its type are asked only when
the variable is good. -/
theorem instB {Γ : Ctx n} {A a : Tm n} {x y t : Tm (n + 1)}
    (hx : x.hasBad (Γ.snoc A).bad = false) (hy : y.hasBad (Γ.snoc A).bad = false)
    (ht : t.hasBad (Γ.snoc A).bad = false)
    (hg : (A.big || A.hasBad Γ.bad) = false → sh a = .small ∧ ∀ k, A ≠ .sort (k + 2))
    (sa : Sem M Γ.fix a a A) (s : Sem M (Γ.snoc A).fix x y t) :
    Sem M Γ.fix (x.inst a) (y.inst a) (t.inst a) := by
  cases hc : (A.big || A.hasBad Γ.bad) with
  | false =>
    rw [Ctx.fix_snoc_good hc] at s
    exact Sem.inst (hg hc).1 (hg hc).2 sa s
  | true =>
    rw [Ctx.fix_snoc_bad hc] at s
    have s0 : Sem M Γ.fix (x.inst .zero) (y.inst .zero) (t.inst .zero) :=
      Sem.inst (a := .zero) rfl (fun k e => by cases e) Sem.zero s
    have hb : (Γ.snoc A).bad fz = true := hc
    refine of_den (fun ρ => den_inst_irrel hb hx _ _ ρ) (fun ρ => den_inst_irrel hb hy _ _ ρ)
      (fun ρ => den_inst_irrel hb ht _ _ ρ) (congrArg toR (sh_inst_irrel hb ht _ _)) (fun hk k e => ?_) s0
    rcases subst_eq_sort e with e' | ⟨i, e', hi⟩
    · subst e'
      exact hk k rfl
    · subst e'
      exact fcases (α := fun i => (Tm.var i).hasBad (Γ.snoc A).bad = false →
          (fcases Tm.zero .var : Fin (n + 1) → Tm n) i = .sort (k + 1) → False)
        (fun _ h => by cases h) (fun _ _ h => by cases h) i ht hi

/-- **Substitution from the fixed context**: the conditions on the substituents are asked only at the good
variables. -/
theorem substB {m : Nat} {Γ : Ctx n} {Δ' : Ctx m} (σ : Fin n → Tm m) {x y t : Tm n}
    (hx : x.hasBad Γ.bad = false) (hy : y.hasBad Γ.bad = false) (ht : t.hasBad Γ.bad = false)
    (hs : ∀ i, Γ.bad i = false → sh (σ i) = .small)
    (hbig : ∀ i, Γ.bad i = false → ∀ k, (Γ.get i).subst σ ≠ .sort (k + 2))
    (hΓ : ∀ i, Γ.bad i = false → (Γ.get i).hasBad Γ.bad = false)
    (hσ : ∀ i, Γ.bad i = false → Sem M Δ' (σ i) (σ i) ((Γ.get i).subst σ))
    (s : Sem M Γ.fix x y t) : Sem M Δ' (x.subst σ) (y.subst σ) (t.subst σ) := by
  let σ' : Fin n → Tm m := fun i => cond (Γ.bad i) .zero (σ i)
  have hg : ∀ i, Γ.bad i = false → σ' i = σ i := fun i h => by
    show cond (Γ.bad i) .zero (σ i) = σ i
    rw [h]
    rfl
  have hbd : ∀ i, Γ.bad i = true → σ' i = .zero := fun i h => by
    show cond (Γ.bad i) .zero (σ i) = .zero
    rw [h]
    rfl
  have hs' : ∀ i, sh (σ' i) = .small := fun i => by
    cases hb : Γ.bad i with
    | false => rw [hg i hb]; exact hs i hb
    | true => rw [hbd i hb]; rfl
  -- the two substitutions give the same value, shape and sorts on terms without bad variables
  have dn : ∀ e : Tm n, e.hasBad Γ.bad = false → ∀ ρ, den M (e.subst σ) ρ = den M (e.subst σ') ρ := fun e he ρ => by
    rw [den_subst_bad M e Γ.bad σ hs he ρ, den_subst_bad M e Γ.bad σ' (fun i _ => hs' i) he ρ]
    exact den_congr_bad M e Γ.bad he fun i h => by rw [hg i h]
  have shq : ∀ e : Tm n, e.hasBad Γ.bad = false → sh (e.subst σ) = sh (e.subst σ') := fun e he =>
    (sh_subst_bad e Γ.bad σ hs he).trans (sh_subst_bad e Γ.bad σ' (fun i _ => hs' i) he).symm
  have ht' : ∀ i k, (Γ.fix.get i).subst σ' ≠ .sort (k + 2) := fun i k e => by
    cases hb : Γ.bad i with
    | false =>
      rw [get_fix hb] at e
      exact hbig i hb k (BD.subst_sort_tr (fun j h => hg j h) (hΓ i hb) e)
    | true =>
      rw [get_fix_bad hb] at e
      cases e
  have hσ' : ∀ i, Sem M Δ' (σ' i) (σ' i) ((Γ.fix.get i).subst σ') := fun i => by
    cases hb : Γ.bad i with
    | false =>
      rw [get_fix hb, hg i hb]
      exact of_den (fun _ => rfl) (fun _ => rfl) (dn _ (hΓ i hb)) (congrArg toR (shq _ (hΓ i hb)))
        (fun hk k e => hk k (BD.subst_sort_tr (fun j h => (hg j h).symm) (hΓ i hb) e)) (hσ i hb)
    | true =>
      rw [get_fix_bad hb, hbd i hb]
      exact Sem.zero
  have s' := Sem.subst σ' hs' ht' hσ' s
  exact of_den (fun ρ => (dn x hx ρ).symm) (fun ρ => (dn y hy ρ).symm) (fun ρ => (dn t ht ρ).symm)
    (congrArg toR (shq t ht).symm) (fun hk k e => hk k (BD.subst_sort_tr (fun j h => hg j h) ht e)) s'

end Sem

end Constructive
