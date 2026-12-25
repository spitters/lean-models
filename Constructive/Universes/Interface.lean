/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Interpretation.Nat
import Constructive.Interpretation.Pi

/-!
# Frames with universes over the modality, and the value of a term

The interface `GFrame` has the sorts `Sort 0`, `Sort 1`, `Sort 2`: `Type` is the union of the stages of the data, and
the types of `Sort 2` are cut by shapes. With closed stages no cut is needed: a universe is the set of a
closed stage, and the products, sums and quotients of its members are members.

* `UniverseFrame S B`: an instance of `GFrame` with valid levels `Lv`, sets `U l`, and the closure of `U l` under
  the type formers at the shape `small`, where the cut is trivially true. No field mentions an ordinal.
* `den`: the value of a term, by recursion on the term: `Sort l` is `U l`, and every former is taken at the shape
  `small`.
* `den_ren`, `den_subst` (for all substitutions); `den_skel`, `den_skelSig`, `den_skelQ`: the value depends
  only on the skeleton.
* `Valid`, `Sem`: validity of a judgement: equal values, membership, definability. There is no majorant.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive.Universes

open Constructible Constructible.Modal
open Truth
open TypeTheory

universe v u

variable [Truth]

/-- **A frame with universes over the modality**: the interface `GFrame`, valid levels, a set `U l` for each
level, and the closure of the universes under the formers at the shape `small`. -/
structure UniverseFrame (S : Type v) (B : Type u) extends GFrame S B where
  /-- The valid levels. -/
  Lv : Nat → Prop
  lv_one : Lv 1
  lv_pred : ∀ {n}, Lv (n + 1) → Lv n
  /-- The universes. -/
  U : Nat → S
  U_zero : U 0 = two
  U_mem : ∀ {l}, Lv (l + 1) → mem (U l) (U (l + 1))
  /-- The members of a universe lie in a stage of a datum. -/
  U_sub : ∀ {l}, Lv l → ∀ x, mem x (U l) → mem x U1
  om_U : mem om (U 1)
  one_U : ∀ {l}, 1 ≤ l → Lv l → mem one (U l)
  pi_U : ∀ {l l' : Nat} (A : S) (F : S → S), Lv l → Lv (l' + 1) →
    DT (Constructive.base mem A) (fun a : El mem A => F a.1) → mem A (U l) →
    (∀ a, mem a A → mem (F a) (U (l' + 1))) → mem (piV .small (l' + 1) A F) (U (TypeTheory.imax l (l' + 1)))
  sg_U : ∀ {l l' : Nat} (A : S) (F : S → S), Lv l → Lv l' →
    DT (Constructive.base mem A) (fun a : El mem A => F a.1) → mem A (U l) →
    (∀ a, mem a A → mem (F a) (U l')) → mem (sgV .small A F) (U (max 1 (max l l')))
  sum_U : ∀ {l : Nat} (A C : S), 1 ≤ l → Lv l → mem A (U l) → mem C (U l) → mem (sumV .small A C) (U l)
  quot_U : ∀ {l : Nat} (A q : S), Lv (l + 1) → mem A (U (l + 1)) → mem (quotV .small (l + 1) A q) (U (l + 1))

variable {S : Type v} {B : Type u}

namespace UniverseFrame

variable (M : UniverseFrame S B)

theorem lv_le {m n : Nat} (h : m ≤ n) (hn : M.Lv n) : M.Lv m := by
  induction n with
  | zero => rwa [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h1 | h1
    · rwa [Nat.le_antisymm h h1]
    · exact ih h1 (M.lv_pred hn)

theorem lv_zero : M.Lv 0 := M.lv_pred M.lv_one

/-- A member of `U 0` is a truth value. -/
theorem mem_two {x : S} (h : M.mem x (M.U 0)) : M.mem x M.two := M.U_zero ▸ h

end UniverseFrame

variable (M : UniverseFrame S B)

/-- **The value of a term.** -/
def den : {n : Nat} → Tm n → Env S n → S
  | _, .var i, ρ => ρ i
  | _, .sort l, _ => M.U l
  | _, .pi _ l₂ A B, ρ => M.piV .small l₂ (den A ρ) fun a => den B (ext ρ a)
  | _, .lam _ l₂ A _ b, ρ => M.lamV l₂ (den A ρ) fun a => den b (ext ρ a)
  | _, .app _ l₂ _ _ f a, ρ => M.appV l₂ (den f ρ) (den a ρ)
  | _, .nat, _ => M.om
  | _, .zero, _ => M.emp
  | _, .succ e, ρ => M.suc (den e ρ)
  | _, .natRec _ _ z s e, ρ => M.recV (den z ρ) (fun m v => den s (ext (ext ρ m) v)) (den e ρ)
  | _, .letE _ v b, ρ => den b (ext ρ (den v ρ))
  | _, .eq _ _ a b, ρ => M.tv (den a ρ = den b ρ)
  | _, .refl _ _ _, _ => M.emp
  | _, .eqRec _ _ _ _ _ r _ _, ρ => den r ρ
  | _, .sig _ _ A B, ρ => M.sgV .small (den A ρ) fun a => den B (ext ρ a)
  | _, .pair _ _ _ _ a b, ρ => M.pr (den a ρ) (den b ρ)
  | _, .fst _ _ _ _ p, ρ => M.fst (den p ρ)
  | _, .snd _ _ _ _ p, ρ => M.snd (den p ρ)
  | _, .quot l A r, ρ => M.quotV .small l (den A ρ) (den r ρ)
  | _, .quotMk l A r a, ρ => M.mkV l (den A ρ) (den r ρ) (den a ρ)
  | _, .quotSound _ _ _ _ _ _, _ => M.emp
  | _, .quotLift l l₂ _ _ _ f _ q, ρ => M.liftV l l₂ (den f ρ) (den q ρ)
  | _, .quotInd _ _ _ _ _ _, _ => M.emp
  | _, .sum _ A B, ρ => M.sumV .small (den A ρ) (den B ρ)
  | _, .inl _ _ _ a, ρ => M.pr M.emp (den a ρ)
  | _, .inr _ _ _ b, ρ => M.pr M.one (den b ρ)
  | _, .sumRec _ _ A B _ c₁ c₂ e, ρ => M.caseV (den A ρ) (den B ρ) (fun a => den c₁ (ext ρ a))
      (fun b => den c₂ (ext ρ b)) (den e ρ)
  | _, .unit _, _ => M.one
  | _, .star _, _ => M.emp

/-- **Renaming.** -/
theorem den_ren {n : Nat} (e : Tm n) : ∀ {m : Nat} (r : Fin n → Fin m) (ρ : Env S m),
    den M (e.ren r) ρ = den M e fun i => ρ (r i) := by
  induction e with
  | var i => intro m r ρ; rfl
  | sort l => intro m r ρ; rfl
  | pi l₁ l₂ A B ihA ihB => intro m r ρ; simp only [Tm.ren, den, ihA, ihB, ext_liftR]
  | lam l₁ l₂ A B b ihA _ ihb => intro m r ρ; simp only [Tm.ren, den, ihA, ihb, ext_liftR]
  | app l₁ l₂ A B f a _ _ ihf iha => intro m r ρ; simp only [Tm.ren, den, ihf, iha]
  | nat => intro m r ρ; rfl
  | zero => intro m r ρ; rfl
  | succ e ih => intro m r ρ; simp only [Tm.ren, den, ih]
  | natRec l C z s e _ ihz ihs ihe => intro m r ρ; simp only [Tm.ren, den, ihz, ihs, ihe, ext_liftR]
  | letE A v b _ ihv ihb => intro m r ρ; simp only [Tm.ren, den, ihv, ihb, ext_liftR]
  | eq l A a b _ iha ihb => intro m r ρ; simp only [Tm.ren, den, iha, ihb]
  | refl l A a => intro m r ρ; rfl
  | eqRec l₁ l A a C x b p _ _ _ ihx => intro m r ρ; simp only [Tm.ren, den, ihx]
  | sig l₁ l₂ A B ihA ihB => intro m r ρ; simp only [Tm.ren, den, ihA, ihB, ext_liftR]
  | pair l₁ l₂ A B a b _ _ iha ihb => intro m r ρ; simp only [Tm.ren, den, iha, ihb]
  | fst l₁ l₂ A B p _ _ ihp => intro m r ρ; simp only [Tm.ren, den, ihp]
  | snd l₁ l₂ A B p _ _ ihp => intro m r ρ; simp only [Tm.ren, den, ihp]
  | quot l A q ihA ihq => intro m r ρ; simp only [Tm.ren, den, ihA, ihq]
  | quotMk l A q a ihA ihq iha => intro m r ρ; simp only [Tm.ren, den, ihA, ihq, iha]
  | quotSound l A q a b p => intro m r ρ; rfl
  | quotLift l l₂ A q B f h e _ _ _ ihf _ ihe => intro m r ρ; simp only [Tm.ren, den, ihf, ihe]
  | quotInd l A q β h e => intro m r ρ; rfl
  | sum l A B ihA ihB => intro m r ρ; simp only [Tm.ren, den, ihA, ihB]
  | inl l A B a _ _ iha => intro m r ρ; simp only [Tm.ren, den, iha]
  | inr l A B b _ _ ihb => intro m r ρ; simp only [Tm.ren, den, ihb]
  | sumRec l l' A B C c₁ c₂ e ihA ihB _ ih₁ ih₂ ihe =>
    intro m r ρ; simp only [Tm.ren, den, ihA, ihB, ih₁, ih₂, ihe, ext_liftR]
  | unit l => intro m r ρ; rfl
  | star l => intro m r ρ; rfl

@[simp] theorem den_wk {n : Nat} (e : Tm n) (ρ : Env S n) (a : S) : den M e.wk (ext ρ a) = den M e ρ :=
  den_ren M e Fin.succ (ext ρ a)

theorem ext_liftS {n m : Nat} (σ : Fin n → Tm m) (ρ : Env S m) (a : S) :
    (fun i => den M (Tm.liftS σ i) (ext ρ a)) = ext (fun i => den M (σ i) ρ) a :=
  env_eq rfl fun i => den_wk M (σ i) ρ a

/-- **Substitution**, for all substitutions. -/
theorem den_subst {n : Nat} (e : Tm n) : ∀ {m : Nat} (σ : Fin n → Tm m) (ρ : Env S m),
    den M (e.subst σ) ρ = den M e fun i => den M (σ i) ρ := by
  induction e with
  | var i => intro m σ ρ; rfl
  | sort l => intro m σ ρ; rfl
  | pi l₁ l₂ A B ihA ihB => intro m σ ρ; simp only [Tm.subst, den, ihA, ihB, ext_liftS]
  | lam l₁ l₂ A B b ihA _ ihb => intro m σ ρ; simp only [Tm.subst, den, ihA, ihb, ext_liftS]
  | app l₁ l₂ A B f a _ _ ihf iha => intro m σ ρ; simp only [Tm.subst, den, ihf, iha]
  | nat => intro m σ ρ; rfl
  | zero => intro m σ ρ; rfl
  | succ e ih => intro m σ ρ; simp only [Tm.subst, den, ih]
  | natRec l C z s e _ ihz ihs ihe => intro m σ ρ; simp only [Tm.subst, den, ihz, ihs, ihe, ext_liftS]
  | letE A v b _ ihv ihb => intro m σ ρ; simp only [Tm.subst, den, ihv, ihb, ext_liftS]
  | eq l A a b _ iha ihb => intro m σ ρ; simp only [Tm.subst, den, iha, ihb]
  | refl l A a => intro m σ ρ; rfl
  | eqRec l₁ l A a C x b p _ _ _ ihx => intro m σ ρ; simp only [Tm.subst, den, ihx]
  | sig l₁ l₂ A B ihA ihB => intro m σ ρ; simp only [Tm.subst, den, ihA, ihB, ext_liftS]
  | pair l₁ l₂ A B a b _ _ iha ihb => intro m σ ρ; simp only [Tm.subst, den, iha, ihb]
  | fst l₁ l₂ A B p _ _ ihp => intro m σ ρ; simp only [Tm.subst, den, ihp]
  | snd l₁ l₂ A B p _ _ ihp => intro m σ ρ; simp only [Tm.subst, den, ihp]
  | quot l A q ihA ihq => intro m σ ρ; simp only [Tm.subst, den, ihA, ihq]
  | quotMk l A q a ihA ihq iha => intro m σ ρ; simp only [Tm.subst, den, ihA, ihq, iha]
  | quotSound l A q a b p => intro m σ ρ; rfl
  | quotLift l l₂ A q B f h e _ _ _ ihf _ ihe => intro m σ ρ; simp only [Tm.subst, den, ihf, ihe]
  | quotInd l A q β h e => intro m σ ρ; rfl
  | sum l A B ihA ihB => intro m σ ρ; simp only [Tm.subst, den, ihA, ihB]
  | inl l A B a _ _ iha => intro m σ ρ; simp only [Tm.subst, den, iha]
  | inr l A B b _ _ ihb => intro m σ ρ; simp only [Tm.subst, den, ihb]
  | sumRec l l' A B C c₁ c₂ e ihA ihB _ ih₁ ih₂ ihe =>
    intro m σ ρ; simp only [Tm.subst, den, ihA, ihB, ih₁, ih₂, ihe, ext_liftS]
  | unit l => intro m σ ρ; rfl
  | star l => intro m σ ρ; rfl

theorem den_inst {n : Nat} (e : Tm (n + 1)) (a : Tm n) (ρ : Env S n) :
    den M (e.inst a) ρ = den M e (ext ρ (den M a ρ)) :=
  (den_subst M e _ ρ).trans (congrArg (den M e) (env_eq rfl fun _ => rfl))

theorem den_inst2 {n : Nat} (e : Tm (n + 2)) (a b : Tm n) (ρ : Env S n) :
    den M (e.inst2 a b) ρ = den M e (ext (ext ρ (den M a ρ)) (den M b ρ)) :=
  (den_subst M e _ ρ).trans
    (congrArg (den M e) (env_eq rfl fun i => by revert i; exact fcases rfl fun _ => rfl))

theorem den_instSucc {n : Nat} (C : Tm (n + 1)) (ρ : Env S n) (m x : S) :
    den M C.instSucc (ext (ext ρ m) x) = den M C (ext ρ (M.suc m)) :=
  (den_subst M C _ _).trans (congrArg (den M C) (env_eq rfl fun _ => rfl))

theorem den_instMk {n : Nat} (l : Nat) (A r : Tm n) (β : Tm (n + 1)) (ρ : Env S n) (a : S) :
    den M (Tm.instMk l A r β) (ext ρ a) = den M β (ext ρ (M.mkV l (den M A ρ) (den M r ρ) a)) :=
  (den_subst M β _ _).trans (congrArg (den M β) (env_eq (by
    show M.mkV l (den M A.wk (ext ρ a)) (den M r.wk (ext ρ a)) a = _
    rw [den_wk, den_wk]
    rfl) fun _ => rfl))

theorem den_instInl {n : Nat} (l : Nat) (A B' : Tm n) (C : Tm (n + 1)) (ρ : Env S n) (a : S) :
    den M (Tm.instInl l A B' C) (ext ρ a) = den M C (ext ρ (M.pr M.emp a)) :=
  (den_subst M C _ _).trans (congrArg (den M C) (env_eq rfl fun _ => rfl))

theorem den_instInr {n : Nat} (l : Nat) (A B' : Tm n) (C : Tm (n + 1)) (ρ : Env S n) (b : S) :
    den M (Tm.instInr l A B' C) (ext ρ b) = den M C (ext ρ (M.pr M.one b)) :=
  (den_subst M C _ _).trans (congrArg (den M C) (env_eq rfl fun _ => rfl))

/-- The value of `r a b`. -/
theorem den_relApp {n : Nat} {l : Nat} (A r a b : Tm n) (ρ : Env S n) :
    den M (Tm.relApp l A r a b) ρ = M.app (M.app (den M r ρ) (den M a ρ)) (den M b ρ) := by
  obtain ⟨j, hj⟩ := imax_succ l 0
  have hj : TypeTheory.imax l 1 = j + 1 := hj
  show M.appV (0 + 1) (M.appV (TypeTheory.imax l 1) (den M r ρ) (den M a ρ)) (den M b ρ) = _
  rw [hj, M.appV_succ, M.appV_succ]

/-! ## Skeletons -/

/-- **The value depends only on the skeleton.** -/
theorem den_skelQ {n : Nat} (e : Tm n) : ∀ ρ : Env S n, den M e.skelQ ρ = den M e ρ := by
  induction e <;> intro ρ <;> simp only [Tm.skelQ, den, *]

theorem den_skelSig {n : Nat} (e : Tm n) : ∀ ρ : Env S n, den M e.skelSig ρ = den M e ρ := by
  induction e <;> intro ρ <;> simp only [Tm.skelSig, den, *]

theorem den_skel {n : Nat} (e : Tm n) : ∀ ρ : Env S n, den M e.skel ρ = den M e ρ := by
  induction e <;> intro ρ <;> simp only [Tm.skel, den, *]

/-! ## Validity -/

/-- `ρ` is a valuation of the context `Γ`. -/
def Valid {n : Nat} (Γ : Ctx n) (ρ : Env S n) : Prop := ∀ i, M.mem (ρ i) (den M (Γ.get i) ρ)

/-- **Validity of a judgement.** -/
structure Sem {n : Nat} (Γ : Ctx n) (e₁ e₂ t : Tm n) : Prop where
  /-- The values are equal. -/
  eq : ∀ ρ, Valid M Γ ρ → den M e₁ ρ = den M e₂ ρ
  /-- The value is a member of the value of the type. -/
  mem : ∀ ρ, Valid M Γ ρ → M.mem (den M e₁ ρ) (den M t ρ)
  /-- The value is definable. -/
  dt : ∀ {E : Type v} {V : (E → S) → Prop} (ρ : E → Env S n), (∀ i, M.DT V fun e => ρ e i) →
    (∀ e, Valid M Γ (ρ e)) → M.DT V fun e => den M e₁ (ρ e)

variable {M}

theorem valid_nil (ρ : Env S 0) : Valid M .nil ρ := fun i => i.elim0

section

variable {n : Nat} {Γ : Ctx n} {A : Tm n}

theorem valid_ext {ρ : Env S n} (h : Valid M Γ ρ) {a : S} (ha : M.mem a (den M A ρ)) :
    Valid M (Γ.snoc A) (ext ρ a) := by
  refine fcases ?_ fun i => ?_
  · show M.mem a (den M A.wk (ext ρ a))
    rwa [den_wk]
  · show M.mem (ρ i) (den M (Γ.get i).wk (ext ρ a))
    rw [den_wk]
    exact h i

theorem valid_tail {ρ : Env S (n + 1)} (h : Valid M (Γ.snoc A) ρ) : Valid M Γ fun i => ρ i.succ :=
  fun i => by
    have := h i.succ
    rwa [show (Γ.snoc A).get i.succ = (Γ.get i).wk from rfl, den_ren] at this

theorem valid_head {ρ : Env S (n + 1)} (h : Valid M (Γ.snoc A) ρ) :
    M.mem (ρ fz) (den M A fun i => ρ i.succ) := by
  have := h fz
  rwa [show (Γ.snoc A).get fz = A.wk from rfl, den_ren] at this

end

end Constructive.Universes
