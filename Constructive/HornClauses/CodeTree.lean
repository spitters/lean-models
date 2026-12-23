/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.HeadReduction
import Constructive.HornClauses.Rules

/-!
# The syntax as trees

The codes of shapes, contexts, variables, skeletons, closures and environments as binary trees. No model.

A constructor with the number `n` and the arguments `x` is the tree `node (num n) x`. The shapes that the type
of a skeleton or of a closure does not determine are written in the code (`app`, `fst`, `snd` of
skeletons; the context of `Clo.mk`; `app`, `fst`, `snd` of closures), so that the codes are injective at a
given type (`encSk_inj`, `encClo_inj`). The codes of `iter` and `bot` contain the shape of the skeleton itself. The erasure of the types is not injective: `app (lam (wk c)) a` has the
same erasure at every type of `a`.
-/

set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

@[simp] theorem T.num_eq_iff {n m : Nat} : T.num n = T.num m ↔ n = m := ⟨T.num_inj, fun h => h ▸ rfl⟩

theorem T.num_succ (n : Nat) : T.num (n + 1) = .node .leaf (T.num n) := rfl

/-! ## Shapes, contexts, variables -/

def encSh : MSh → T
  | .small => .node (T.num 0) .leaf
  | .ty => .node (T.num 1) .leaf
  | .arr σ τ => .node (T.num 2) (.node (encSh σ) (encSh τ))
  | .prod σ τ => .node (T.num 3) (.node (encSh σ) (encSh τ))

theorem encSh_inj : ∀ {σ τ : MSh}, encSh σ = encSh τ → σ = τ := by
  intro σ
  induction σ with
  | small => intro τ h; cases τ <;> simp [encSh] at h ⊢
  | ty => intro τ h; cases τ <;> simp [encSh] at h ⊢
  | arr a b iha ihb =>
    intro τ h
    cases τ <;> simp [encSh] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | prod a b iha ihb =>
    intro τ h
    cases τ <;> simp [encSh] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩

@[simp] theorem encSh_eq_iff {σ τ : MSh} : encSh σ = encSh τ ↔ σ = τ := ⟨encSh_inj, fun h => h ▸ rfl⟩

def encCtx : List MSh → T
  | [] => .leaf
  | σ :: Γ => .node (encSh σ) (encCtx Γ)

theorem encCtx_inj : ∀ {Γ Δ : List MSh}, encCtx Γ = encCtx Δ → Γ = Δ
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | σ :: Γ, τ :: Δ, h => by
    simp only [encCtx, T.node.injEq] at h
    rw [encSh_inj h.1, encCtx_inj h.2]

@[simp] theorem encCtx_eq_iff {Γ Δ : List MSh} : encCtx Γ = encCtx Δ ↔ Γ = Δ := ⟨encCtx_inj, fun h => h ▸ rfl⟩

/-- The number of a variable. -/
def Var.idx : {Γ : List MSh} → {σ : MSh} → Var Γ σ → Nat
  | _, _, .z => 0
  | _, _, .s x => x.idx + 1

theorem Var.idx_inj : ∀ {Γ : List MSh} {σ : MSh} (x y : Var Γ σ), x.idx = y.idx → x = y := by
  intro Γ σ x
  induction x with
  | z => intro y h; cases y with
    | z => rfl
    | s y => exact absurd h.symm (Nat.succ_ne_zero _)
  | s x ih => intro y h; cases y with
    | z => exact absurd h (Nat.succ_ne_zero _)
    | s y => rw [ih y (Nat.succ.inj h)]

/-! ## Skeletons -/

def encSk : {Γ : List MSh} → {σ : MSh} → Sk Nat Γ σ → T
  | _, _, .var x => .node (T.num 0) (T.num x.idx)
  | _, _, .lam b => .node (T.num 1) (encSk b)
  | _, _, .app (σ := σ) f a => .node (T.num 2) (.node (encSh σ) (.node (encSk f) (encSk a)))
  | _, _, .wk c => .node (T.num 3) (encSk c)
  | _, _, .star => .node (T.num 4) .leaf
  | _, _, .base i => .node (T.num 5) (T.num i)
  | _, _, .nxt c => .node (T.num 6) (encSk c)
  | _, _, .sup2 a b => .node (T.num 7) (.node (encSk a) (encSk b))
  | _, σ, .iter z s => .node (T.num 8) (.node (encSh σ) (.node (encSk z) (encSk s)))
  | _, _, .pair a b => .node (T.num 9) (.node (encSk a) (encSk b))
  | _, _, .fst (τ := τ) p => .node (T.num 10) (.node (encSh τ) (encSk p))
  | _, _, .snd (σ := σ) p => .node (T.num 11) (.node (encSh σ) (encSk p))
  | _, _, .bot σ => .node (T.num 12) (encSh σ)

theorem encSk_inj : ∀ {Γ : List MSh} {σ : MSh} (c c' : Sk Nat Γ σ), encSk c = encSk c' → c = c' := by
  intro Γ σ c
  induction c with
  | var x => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact Var.idx_inj _ _ h
  | lam b ih => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact ih _ h
  | app f a ihf iha =>
    intro c' h
    cases c' <;> simp [encSk] at h ⊢
    obtain ⟨rfl, h1, h2⟩ := h
    exact ⟨rfl, heq_of_eq (ihf _ h1), heq_of_eq (iha _ h2)⟩
  | wk c ih => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact ih _ h
  | star => intro c' h; cases c' <;> simp [encSk] at h ⊢
  | base i => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact h
  | nxt c ih => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact ih _ h
  | sup2 a b iha ihb => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact ⟨iha _ h.1, ihb _ h.2⟩
  | iter z s ihz ihs => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact ⟨ihz _ h.1, ihs _ h.2⟩
  | pair a b iha ihb => intro c' h; cases c' <;> simp [encSk] at h ⊢; exact ⟨iha _ h.1, ihb _ h.2⟩
  | fst p ih =>
    intro c' h
    cases c' <;> simp [encSk] at h ⊢
    obtain ⟨rfl, h1⟩ := h
    exact ⟨rfl, heq_of_eq (ih _ h1)⟩
  | snd p ih =>
    intro c' h
    cases c' <;> simp [encSk] at h ⊢
    obtain ⟨rfl, h1⟩ := h
    exact ⟨rfl, heq_of_eq (ih _ h1)⟩
  | bot σ => intro c' h; cases c' <;> simp [encSk] at h ⊢

/-! ## Closures and environments -/

/-- The list of the values of a function on the variables of a context. -/
def encEnvT : (Γ : List MSh) → (∀ τ, Var Γ τ → T) → T
  | [], _ => .leaf
  | σ :: Γ, f => .node (f σ .z) (encEnvT Γ fun τ x => f τ (.s x))

theorem encEnvT_inj : ∀ (Γ : List MSh) (f g : ∀ τ, Var Γ τ → T), encEnvT Γ f = encEnvT Γ g →
    ∀ τ x, f τ x = g τ x
  | [], _, _, _, _, x => nomatch x
  | σ :: Γ, f, g, h, τ, x => by
    simp only [encEnvT, T.node.injEq] at h
    cases x with
    | z => exact h.1
    | s x => exact encEnvT_inj Γ _ _ h.2 τ x

def encClo : {σ : MSh} → Clo Nat σ → T
  | _, .mk (Γ := Γ) c θ =>
    .node (T.num 0) (.node (encCtx Γ) (.node (encSk c) (encEnvT Γ fun τ x => encClo (θ τ x))))
  | _, .app (σ := σ) f a => .node (T.num 1) (.node (encSh σ) (.node (encClo f) (encClo a)))
  | _, .fst (τ := τ) p => .node (T.num 2) (.node (encSh τ) (encClo p))
  | _, .snd (σ := σ) p => .node (T.num 3) (.node (encSh σ) (encClo p))

/-- The code of an environment. -/
def encEnv {Γ : List MSh} (θ : CEnv Nat Γ) : T := encEnvT Γ fun τ x => encClo (θ τ x)

theorem encEnv_cons {Γ : List MSh} {σ : MSh} (θ : CEnv Nat Γ) (a : Clo Nat σ) :
    encEnv (θ.cons a) = .node (encClo a) (encEnv θ) := rfl

theorem encEnv_eq {Γ : List MSh} {σ : MSh} (θ : CEnv Nat (σ :: Γ)) :
    encEnv θ = .node (encClo (θ σ .z)) (encEnv θ.tail) := rfl

theorem encEnv_nil (θ : CEnv Nat []) : encEnv θ = .leaf := rfl

theorem encClo_mk {Γ : List MSh} {σ : MSh} (c : Sk Nat Γ σ) (θ : CEnv Nat Γ) :
    encClo (.mk c θ) = .node (T.num 0) (.node (encCtx Γ) (.node (encSk c) (encEnv θ))) := rfl

theorem encClo_inj : ∀ {σ : MSh} (q q' : Clo Nat σ), encClo q = encClo q' → q = q' := by
  intro σ q
  induction q with
  | mk c θ ih =>
    intro q' h
    cases q' with
    | mk c' θ' =>
      simp only [encClo, T.node.injEq, true_and] at h
      obtain ⟨h1, h2, h3⟩ := h
      cases encCtx_inj h1
      cases encSk_inj _ _ h2
      have e : θ = θ' := funext fun τ => funext fun x => ih τ x _ (encEnvT_inj _ _ _ h3 τ x)
      rw [e]
    | app f a => simp [encClo] at h
    | fst p => simp [encClo] at h
    | snd p => simp [encClo] at h
  | app f a ihf iha =>
    intro q' h
    cases q' with
    | mk c' θ' => simp [encClo] at h
    | app f' a' =>
      simp only [encClo, T.node.injEq, true_and, encSh_eq_iff] at h
      obtain ⟨rfl, h1, h2⟩ := h
      rw [ihf _ h1, iha _ h2]
    | fst p => simp [encClo] at h
    | snd p => simp [encClo] at h
  | fst p ih =>
    intro q' h
    cases q' with
    | mk c' θ' => simp [encClo] at h
    | app f' a' => simp [encClo] at h
    | fst p' =>
      simp only [encClo, T.node.injEq, true_and, encSh_eq_iff] at h
      obtain ⟨rfl, h1⟩ := h
      rw [ih _ h1]
    | snd p => simp [encClo] at h
  | snd p ih =>
    intro q' h
    cases q' with
    | mk c' θ' => simp [encClo] at h
    | app f' a' => simp [encClo] at h
    | fst p => simp [encClo] at h
    | snd p' =>
      simp only [encClo, T.node.injEq, true_and, encSh_eq_iff] at h
      obtain ⟨rfl, h1⟩ := h
      rw [ih _ h1]

end Constructive
