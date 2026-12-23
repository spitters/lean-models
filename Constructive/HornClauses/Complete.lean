/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.HornClauses.Sound

/-!
# Every true fact of the tables is derivable

By induction on the syntax, one case per constructor, each case one rule of `prog`. With `prog_sound` this
gives the derivable facts of each table exactly (`der_red`, …, `der_snd`).
-/

set_option linter.unusedVariables false

namespace Constructive

open Constructible Constructible.Modal

open Pg

/-- The premises are derivable. -/
def AllDer (ts : List T) : List Pat → Prop
  | [] => True
  | p :: ps => Der prog (p.inst ts) ∧ AllDer ts ps

theorem allDer_mem {ts : List T} : ∀ {ps : List Pat}, AllDer ts ps → ∀ p ∈ ps, Der prog (p.inst ts)
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h1, h2⟩, q, hq => by
    cases hq with
    | head => exact h1
    | tail _ hq => exact allDer_mem h2 q hq

/-- The application of a rule of the program. -/
theorem Der.of (r : Rule) (ts : List T) (hp : AllDer ts r.prem) (hr : r ∈ prog := by simp [prog])
    (hl : ts.length = r.nv := by rfl) : Der prog (r.concl.inst ts) :=
  Der.mk r ts hr hl (allDer_mem hp)

/-! ## Numerals, shapes, contexts, variables -/

theorem c_nat : ∀ n : Nat, Der prog (T.fact 0 (T.num n))
  | 0 => Der.of nat0 [] trivial
  | n + 1 => Der.of nat1 [T.num n] (And.intro (c_nat n) trivial)

theorem c_lt : ∀ {i k : Nat}, i < k → Der prog (T.fact 1 (.node (T.num i) (T.num k)))
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, k + 1, _ => Der.of lt0 [T.num k] (And.intro (c_nat k) trivial)
  | i + 1, k + 1, h =>
    Der.of lt1 [T.num i, T.num k] (And.intro (c_lt (i := i) (k := k) (Nat.lt_of_succ_lt_succ h)) trivial)

theorem c_add (a : Nat) : ∀ b : Nat, Der prog (T.fact 2 (.node (T.num a) (.node (T.num b) (T.num (a + b)))))
  | 0 => Der.of add0 [T.num a] (And.intro (c_nat a) trivial)
  | b + 1 => Der.of add1 [T.num a, T.num b, T.num (a + b)] (And.intro (c_add a b) trivial)

theorem c_sh : ∀ σ : MSh, Der prog (T.fact 3 (encSh σ))
  | .small => Der.of shSmall [] trivial
  | .ty => Der.of shTy [] trivial
  | .arr σ τ => Der.of shArr [encSh σ, encSh τ] (And.intro (c_sh σ) (And.intro (c_sh τ) trivial))
  | .prod σ τ => Der.of shProd [encSh σ, encSh τ] (And.intro (c_sh σ) (And.intro (c_sh τ) trivial))

theorem c_ctx : ∀ Γ : List MSh, Der prog (T.fact 4 (encCtx Γ))
  | [] => Der.of ctx0 [] trivial
  | σ :: Γ => Der.of ctx1 [encSh σ, encCtx Γ] (And.intro (c_sh σ) (And.intro (c_ctx Γ) trivial))

theorem c_var : ∀ {Γ : List MSh} {σ : MSh} (x : Var Γ σ),
    Der prog (T.fact 5 (.node (encCtx Γ) (.node (encSh σ) (T.num x.idx))))
  | _, _, .z (Γ := Γ) (σ := σ) =>
    Der.of var0 [encSh σ, encCtx Γ] (And.intro (c_sh σ) (And.intro (c_ctx Γ) trivial))
  | _, _, .s (Γ := Γ) (σ := σ) (τ := τ) x =>
    Der.of var1 [encCtx Γ, encSh σ, T.num x.idx, encSh τ] (And.intro (c_var x) (And.intro (c_sh τ) trivial))

/-! ## Skeletons -/

theorem c_sk : ∀ {Γ : List MSh} {σ : MSh} (c : Sk Nat Γ σ),
    Der prog (T.fact 6 (.node (encCtx Γ) (.node (encSh σ) (encSk c))))
  | Γ, σ, .var x => Der.of skVar [encCtx Γ, encSh σ, T.num x.idx] (And.intro (c_var x) trivial)
  | Γ, _, .lam (σ := σ) (τ := τ) b =>
    Der.of skLam [encCtx Γ, encSh σ, encSh τ, encSk b] (And.intro (c_sk b) trivial)
  | Γ, τ, .app (σ := σ) f a =>
    Der.of skApp [encCtx Γ, encSh σ, encSh τ, encSk f, encSk a] (And.intro (c_sk f) (And.intro (c_sk a) trivial))
  | _, τ, .wk (Γ := Γ) (σ := σ) c =>
    Der.of skWk [encCtx Γ, encSh σ, encSh τ, encSk c] (And.intro (c_sk c) (And.intro (c_sh σ) trivial))
  | Γ, _, .star => Der.of skStar [encCtx Γ] (And.intro (c_ctx Γ) trivial)
  | Γ, _, .base i => Der.of skBase [encCtx Γ, T.num i] (And.intro (c_ctx Γ) (And.intro (c_nat i) trivial))
  | Γ, _, .nxt c => Der.of skNxt [encCtx Γ, encSk c] (And.intro (c_sk c) trivial)
  | Γ, σ, .sup2 a b =>
    Der.of skSup2 [encCtx Γ, encSh σ, encSk a, encSk b] (And.intro (c_sk a) (And.intro (c_sk b) trivial))
  | Γ, σ, .iter z s =>
    Der.of skIter [encCtx Γ, encSh σ, encSk z, encSk s] (And.intro (c_sk z) (And.intro (c_sk s) trivial))
  | Γ, _, .pair (σ := σ) (τ := τ) a b =>
    Der.of skPair [encCtx Γ, encSh σ, encSh τ, encSk a, encSk b]
      (And.intro (c_sk a) (And.intro (c_sk b) trivial))
  | Γ, σ, .fst (τ := τ) p => Der.of skFst [encCtx Γ, encSh σ, encSh τ, encSk p] (And.intro (c_sk p) trivial)
  | Γ, τ, .snd (σ := σ) p => Der.of skSnd [encCtx Γ, encSh σ, encSh τ, encSk p] (And.intro (c_sk p) trivial)
  | Γ, _, .bot σ => Der.of skBot [encCtx Γ, encSh σ] (And.intro (c_ctx Γ) (And.intro (c_sh σ) trivial))

theorem c_sklt : ∀ {Γ : List MSh} {σ : MSh} (c : Sk Nat Γ σ) (k : Nat), c.Lt k →
    Der prog (T.fact 7 (.node (T.num k) (encSk c)))
  | _, _, .var x, k, _ => Der.of ltVar [T.num k, T.num x.idx] trivial
  | _, _, .lam b, k, h => Der.of ltLam [T.num k, encSk b] (And.intro (c_sklt b k h) trivial)
  | _, _, .app (σ := σ) f a, k, h =>
    Der.of ltApp [T.num k, encSh σ, encSk f, encSk a]
      (And.intro (c_sklt f k h.1) (And.intro (c_sklt a k h.2) trivial))
  | _, _, .wk c, k, h => Der.of ltWk [T.num k, encSk c] (And.intro (c_sklt c k h) trivial)
  | _, _, .star, k, _ => Der.of ltStar [T.num k] trivial
  | _, _, .base i, k, h => Der.of ltBase [T.num k, T.num i] (And.intro (c_lt h) trivial)
  | _, _, .nxt c, k, h => Der.of ltNxt [T.num k, encSk c] (And.intro (c_sklt c k h) trivial)
  | _, _, .sup2 a b, k, h =>
    Der.of ltSup2 [T.num k, encSk a, encSk b] (And.intro (c_sklt a k h.1) (And.intro (c_sklt b k h.2) trivial))
  | _, σ, .iter z s, k, h =>
    Der.of ltIter [T.num k, encSh σ, encSk z, encSk s]
      (And.intro (c_sklt z k h.1) (And.intro (c_sklt s k h.2) trivial))
  | _, _, .pair a b, k, h =>
    Der.of ltPair [T.num k, encSk a, encSk b] (And.intro (c_sklt a k h.1) (And.intro (c_sklt b k h.2) trivial))
  | _, _, .fst (τ := τ) p, k, h => Der.of ltFst [T.num k, encSh τ, encSk p] (And.intro (c_sklt p k h) trivial)
  | _, _, .snd (σ := σ) p, k, h => Der.of ltSnd [T.num k, encSh σ, encSk p] (And.intro (c_sklt p k h) trivial)
  | _, _, .bot σ, k, _ => Der.of ltBot [T.num k, encSh σ] trivial

theorem c_shift : ∀ {Γ : List MSh} {σ : MSh} (c : Sk Nat Γ σ) (k : Nat),
    Der prog (T.fact 8 (.node (T.num k) (.node (encSk c) (encSk (c.map fun i => i + k)))))
  | _, _, .var x, k => Der.of shVar [T.num k, T.num x.idx] trivial
  | _, _, .lam b, k =>
    Der.of shLam [T.num k, encSk b, encSk (b.map fun i => i + k)] (And.intro (c_shift b k) trivial)
  | _, _, .app (σ := σ) f a, k =>
    Der.of shApp [T.num k, encSh σ, encSk f, encSk (f.map fun i => i + k), encSk a, encSk (a.map fun i => i + k)]
      (And.intro (c_shift f k) (And.intro (c_shift a k) trivial))
  | _, _, .wk c, k =>
    Der.of shWk [T.num k, encSk c, encSk (c.map fun i => i + k)] (And.intro (c_shift c k) trivial)
  | _, _, .star, k => Der.of shStar [T.num k] trivial
  | _, _, .base i, k => Der.of shBase [T.num k, T.num i, T.num (i + k)] (And.intro (c_add i k) trivial)
  | _, _, .nxt c, k =>
    Der.of shNxt [T.num k, encSk c, encSk (c.map fun i => i + k)] (And.intro (c_shift c k) trivial)
  | _, _, .sup2 a b, k =>
    Der.of shSup2 [T.num k, encSk a, encSk (a.map fun i => i + k), encSk b, encSk (b.map fun i => i + k)]
      (And.intro (c_shift a k) (And.intro (c_shift b k) trivial))
  | _, σ, .iter z s, k =>
    Der.of shIter [T.num k, encSh σ, encSk z, encSk (z.map fun i => i + k), encSk s, encSk (s.map fun i => i + k)]
      (And.intro (c_shift z k) (And.intro (c_shift s k) trivial))
  | _, _, .pair a b, k =>
    Der.of shPair [T.num k, encSk a, encSk (a.map fun i => i + k), encSk b, encSk (b.map fun i => i + k)]
      (And.intro (c_shift a k) (And.intro (c_shift b k) trivial))
  | _, _, .fst (τ := τ) p, k =>
    Der.of shFst [T.num k, encSh τ, encSk p, encSk (p.map fun i => i + k)] (And.intro (c_shift p k) trivial)
  | _, _, .snd (σ := σ) p, k =>
    Der.of shSnd [T.num k, encSh σ, encSk p, encSk (p.map fun i => i + k)] (And.intro (c_shift p k) trivial)
  | _, _, .bot σ, k => Der.of shBot [T.num k, encSh σ] trivial

/-! ## Environments and closures -/

theorem c_envT : ∀ (Γ : List MSh) (θ : CEnv Nat Γ),
    (∀ τ x, Der prog (T.fact 10 (.node (encSh τ) (encClo (θ τ x))))) →
    Der prog (T.fact 9 (.node (encCtx Γ) (encEnv θ)))
  | [], _, _ => Der.of env0 [] trivial
  | σ :: Γ, θ, h =>
    Der.of env1 [encSh σ, encCtx Γ, encClo (θ σ .z), encEnv (CEnv.tail θ)]
      (And.intro (h σ .z) (And.intro (c_envT Γ (CEnv.tail θ) fun τ x => h τ (.s x)) trivial))

theorem c_clo : ∀ {σ : MSh} (q : Clo Nat σ), Der prog (T.fact 10 (.node (encSh σ) (encClo q)))
  | σ, .mk (Γ := Γ) c θ =>
    Der.of cloMk [encCtx Γ, encSh σ, encSk c, encEnv θ]
      (And.intro (c_sk c) (And.intro (c_envT Γ θ fun τ x => c_clo (θ τ x)) trivial))
  | τ, .app (σ := σ) f a =>
    Der.of cloApp [encSh σ, encSh τ, encClo f, encClo a] (And.intro (c_clo f) (And.intro (c_clo a) trivial))
  | σ, .fst (τ := τ) p => Der.of cloFst [encSh σ, encSh τ, encClo p] (And.intro (c_clo p) trivial)
  | τ, .snd (σ := σ) p => Der.of cloSnd [encSh σ, encSh τ, encClo p] (And.intro (c_clo p) trivial)

theorem c_env {Γ : List MSh} (θ : CEnv Nat Γ) : Der prog (T.fact 9 (.node (encCtx Γ) (encEnv θ))) :=
  c_envT Γ θ fun τ x => c_clo (θ τ x)

theorem c_look : ∀ {Γ : List MSh} {σ : MSh} (θ : CEnv Nat Γ) (x : Var Γ σ),
    Der prog (T.fact 11 (.node (encEnv θ) (.node (T.num x.idx) (encClo (θ σ x)))))
  | _, _, θ, .z => Der.of look0 [encClo (θ _ .z), encEnv (CEnv.tail θ)] trivial
  | _, _, θ, .s x =>
    Der.of look1 [encEnv (CEnv.tail θ), T.num x.idx, encClo (θ _ (.s x)), encClo (θ _ .z)]
      (And.intro (c_look (CEnv.tail θ) x) trivial)

theorem c_itr {σ : MSh} (f : Clo Nat (.arr σ σ)) (z : Clo Nat σ) : ∀ k : Nat,
    Der prog (T.fact 12 (.node (encSh σ) (.node (encClo f) (.node (encClo z) (encClo (itr (Clo.app f) z k))))))
  | 0 => Der.of itr0 [encSh σ, encClo f, encClo z] trivial
  | k + 1 =>
    Der.of itr1 [encSh σ, encClo f, encClo z, encClo (itr (Clo.app f) z k)] (And.intro (c_itr f z k) trivial)

/-! ## The head steps and the tables of `Tables` -/

theorem c_step : ∀ {σ : MSh} {q q' : Clo Nat σ}, Step q q' → Der prog (T.fact 13 (.node (encClo q) (encClo q')))
  | _, _, _, .var (Γ := Γ) x θ =>
    Der.of stVar [encCtx Γ, encEnv θ, T.num x.idx, encClo (θ _ x)] (And.intro (c_look θ x) trivial)
  | _, _, _, .app (Γ := Γ) (σ := σ) f a θ =>
    Der.of stApp [encCtx Γ, encEnv θ, encSh σ, encSk f, encSk a] trivial
  | _, _, _, .wk (Γ := Γ) (σ := σ) c θ =>
    Der.of stWk [encCtx Γ, encEnv (CEnv.tail θ), encSh σ, encSk c, encClo (θ σ .z)] trivial
  | _, _, _, .beta (Γ := Γ) (σ := σ) b θ a =>
    Der.of stBeta [encCtx Γ, encEnv θ, encSh σ, encSk b, encClo a] trivial
  | _, _, _, .sup2l (Γ := Γ) a b θ => Der.of stSup2l [encCtx Γ, encEnv θ, encSk a, encSk b] trivial
  | _, _, _, .sup2r (Γ := Γ) a b θ => Der.of stSup2r [encCtx Γ, encEnv θ, encSk a, encSk b] trivial
  | _, _, _, .iter (Γ := Γ) (σ := σ) z s θ k =>
    Der.of stIter [encCtx Γ, encEnv θ, encSh σ, encSk z, encSk s, encClo (itr (Clo.app (.mk s θ)) (.mk z θ) k)]
      (And.intro (c_itr (.mk s θ) (.mk z θ) k) trivial)
  | _, _, _, .fst (Γ := Γ) (τ := τ) p θ => Der.of stFst [encCtx Γ, encEnv θ, encSh τ, encSk p] trivial
  | _, _, _, .snd (Γ := Γ) (σ := σ) p θ => Der.of stSnd [encCtx Γ, encEnv θ, encSh σ, encSk p] trivial
  | _, _, _, .pairl (Γ := Γ) (τ := τ) a b θ =>
    Der.of stPairl [encCtx Γ, encEnv θ, encSh τ, encSk a, encSk b] trivial
  | _, _, _, .pairr (Γ := Γ) (σ := σ) a b θ =>
    Der.of stPairr [encCtx Γ, encEnv θ, encSh σ, encSk a, encSk b] trivial
  | _, _, _, .appc (σ := σ) (f := f) (f' := f') a h =>
    Der.of stAppc [encClo f, encClo f', encSh σ, encClo a] (And.intro (c_step h) trivial)
  | _, _, _, .fstc (τ := τ) (p := p) (p' := p') h =>
    Der.of stFstc [encClo p, encClo p', encSh τ] (And.intro (c_step h) trivial)
  | _, _, _, .sndc (σ := σ) (p := p) (p' := p') h =>
    Der.of stSndc [encClo p, encClo p', encSh σ] (And.intro (c_step h) trivial)

theorem c_red : ∀ {σ : MSh} {q q' : Clo Nat σ}, Red q q' → σ = .ty →
    Der prog (T.fact 14 (.node (encClo q) (encClo q'))) := by
  intro σ q q' h
  induction h with
  | refl q =>
    intro e
    subst e
    exact Der.of red0 [encClo q] (And.intro (c_clo q) trivial)
  | @step q q' q'' h hr ih =>
    intro e
    subst e
    exact Der.of red1 [encClo q, encClo q', encClo q'']
      (And.intro (c_clo q) (And.intro (c_step h) (And.intro (ih rfl) trivial)))

theorem c_nx : ∀ {q q' : Clo Nat .ty}, Nx q q' → Der prog (T.fact 15 (.node (encClo q) (encClo q')))
  | _, _, .mk (Γ := Γ) c θ =>
    Der.of nx [encCtx Γ, encSk c, encEnv θ] (And.intro (c_clo (.mk (.nxt c) θ)) trivial)

theorem c_bs : ∀ {q : Clo Nat .ty} {a : Nat}, Bs q a → Der prog (T.fact 16 (.node (encClo q) (T.num a)))
  | _, _, .mk (Γ := Γ) a θ =>
    Der.of bs [encCtx Γ, T.num a, encEnv θ] (And.intro (c_clo (.mk (.base a) θ)) trivial)

/-! ## The tables of `CNames` and of `CTables` -/

theorem c_code {σ : MSh} (k : Nat) (s : Sk Nat [] σ) (h : s.Lt k) :
    Der prog (T.fact 17 (.node (encSh σ) (cnumT k s))) :=
  Der.of Pg.code [encSh σ, T.num k, encSk s]
    (And.intro (c_sk s) (And.intro (c_sklt s k h) (And.intro (c_nat k) trivial)))

theorem c_lo {σ : MSh} (k : Nat) (s : Sk Nat [] σ) {i : Nat} (h : i < k) :
    Der prog (T.fact 18 (.node (cnumT k s) (T.num i))) :=
  Der.of lo [encSh σ, T.num k, encSk s, T.num i] (And.intro (c_sk s) (And.intro (c_lt h) trivial))

theorem c_sh' {σ : MSh} (k : Nat) (s : Sk Nat [] σ) (i : Nat) :
    Der prog (T.fact 19 (.node (.node (cnumT k s) (T.num i)) (T.num (i + k)))) :=
  Der.of Pg.sh [encSh σ, T.num k, encSk s, T.num i, T.num (i + k)]
    (And.intro (c_sk s) (And.intro (c_add i k) trivial))

theorem c_ty (k : Nat) (s : Sk Nat [] .ty) :
    Der prog (T.fact 20 (.node (cnumT k s) (encClo (.mk s CEnv.nil)))) :=
  Der.of Pg.ty [T.num k, encSk s] (And.intro (c_sk s) (And.intro (c_nat k) trivial))

theorem c_app {σ τ : MSh} (k : Nat) (s : Sk Nat [] (.arr σ τ)) (k' : Nat) (s' : Sk Nat [] σ) :
    Der prog (T.fact 21 (.node (.node (encSh σ) (encSh τ)) (.node (.node (cnumT k s) (cnumT k' s'))
      (cnumT (k + k') (.app s (s'.map fun i => i + k)))))) :=
  Der.of Pg.app [encSh σ, encSh τ, T.num k, encSk s, T.num k', encSk s', encSk (s'.map fun i => i + k),
      T.num (k + k')]
    (And.intro (c_sk s) (And.intro (c_sk s') (And.intro (c_shift s' k) (And.intro (c_add k k') trivial))))

theorem c_fst {σ τ : MSh} (k : Nat) (s : Sk Nat [] (.prod σ τ)) :
    Der prog (T.fact 22 (.node (.node (encSh σ) (encSh τ)) (.node (cnumT k s) (cnumT k (.fst s))))) :=
  Der.of Pg.fst [encSh σ, encSh τ, T.num k, encSk s] (And.intro (c_sk s) (And.intro (c_nat k) trivial))

theorem c_snd {σ τ : MSh} (k : Nat) (s : Sk Nat [] (.prod σ τ)) :
    Der prog (T.fact 23 (.node (.node (encSh σ) (encSh τ)) (.node (cnumT k s) (cnumT k (.snd s))))) :=
  Der.of Pg.snd [encSh σ, encSh τ, T.num k, encSk s] (And.intro (c_sk s) (And.intro (c_nat k) trivial))

/-! ## The derivable facts of each table -/

theorem der_red {t : T} :
    Der prog (T.fact 14 t) ↔ ∃ q q' : Clo Nat .ty, t = .node (encClo q) (encClo q') ∧ Red q q' := by
  constructor
  · intro d
    have h := prog_sound d
    cases t with
    | leaf => exact h.elim
    | node a b =>
      obtain ⟨q, q', rfl, rfl, hr⟩ := h
      exact ⟨q, q', rfl, hr⟩
  · rintro ⟨q, q', rfl, hr⟩
    exact c_red hr rfl

theorem der_nx {t : T} :
    Der prog (T.fact 15 t) ↔ ∃ q q' : Clo Nat .ty, t = .node (encClo q) (encClo q') ∧ Nx q q' := by
  constructor
  · intro d
    have h := prog_sound d
    cases t with
    | leaf => exact h.elim
    | node a b =>
      obtain ⟨q, q', rfl, rfl, hr⟩ := h
      exact ⟨q, q', rfl, hr⟩
  · rintro ⟨q, q', rfl, hr⟩
    exact c_nx hr

theorem der_bs {t : T} :
    Der prog (T.fact 16 t) ↔ ∃ (q : Clo Nat .ty) (a : Nat), t = .node (encClo q) (T.num a) ∧ Bs q a := by
  constructor
  · intro d
    have h := prog_sound d
    cases t with
    | leaf => exact h.elim
    | node a b =>
      obtain ⟨q, a, rfl, rfl, hr⟩ := h
      exact ⟨q, a, rfl, hr⟩
  · rintro ⟨q, a, rfl, hr⟩
    exact c_bs hr

theorem der_code {σ : MSh} {t : T} :
    Der prog (T.fact 17 (.node (encSh σ) t)) ↔ ∃ k, ∃ s : Sk Nat [] σ, s.Lt k ∧ t = cnumT k s := by
  constructor
  · intro d
    obtain ⟨σ', k, s, hlt, e, rfl⟩ := prog_sound d
    cases encSh_inj e
    exact ⟨k, s, hlt, rfl⟩
  · rintro ⟨k, s, hlt, rfl⟩
    exact c_code k s hlt

theorem der_lo {t : T} :
    Der prog (T.fact 18 t) ↔
      ∃ σ k, ∃ s : Sk Nat [] σ, ∃ i, i < k ∧ t = .node (cnumT k s) (T.num i) := by
  constructor
  · intro d
    have h := prog_sound d
    cases t with
    | leaf => exact h.elim
    | node a b =>
      obtain ⟨σ, k, s, i, hlt, rfl, rfl⟩ := h
      exact ⟨σ, k, s, i, hlt, rfl⟩
  · rintro ⟨σ, k, s, i, hlt, rfl⟩
    exact c_lo k s hlt

theorem der_sh {t : T} :
    Der prog (T.fact 19 t) ↔
      ∃ σ k, ∃ s : Sk Nat [] σ, ∃ i, t = .node (.node (cnumT k s) (T.num i)) (T.num (i + k)) := by
  constructor
  · intro d
    have h := prog_sound d
    match t, h with
    | .node (.node a b) c, h =>
      obtain ⟨σ, k, s, i, rfl, rfl, rfl⟩ := h
      exact ⟨σ, k, s, i, rfl⟩
  · rintro ⟨σ, k, s, i, rfl⟩
    exact c_sh' k s i

theorem der_ty {t : T} :
    Der prog (T.fact 20 t) ↔ ∃ k, ∃ s : Sk Nat [] .ty, t = .node (cnumT k s) (encClo (.mk s CEnv.nil)) := by
  constructor
  · intro d
    have h := prog_sound d
    cases t with
    | leaf => exact h.elim
    | node a b =>
      obtain ⟨k, s, rfl, rfl⟩ := h
      exact ⟨k, s, rfl⟩
  · rintro ⟨k, s, rfl⟩
    exact c_ty k s

theorem der_app {σ τ : MSh} {t : T} :
    Der prog (T.fact 21 (.node (.node (encSh σ) (encSh τ)) t)) ↔
      ∃ k, ∃ s : Sk Nat [] (.arr σ τ), ∃ k', ∃ s' : Sk Nat [] σ,
        t = .node (.node (cnumT k s) (cnumT k' s')) (cnumT (k + k') (.app s (s'.map fun i => i + k))) := by
  constructor
  · intro d
    have h := prog_sound d
    match t, h with
    | .node (.node a b) c, h =>
      obtain ⟨σ', τ', k, s, k', s', e1, e2, rfl, rfl, rfl⟩ := h
      cases encSh_inj e1
      cases encSh_inj e2
      exact ⟨k, s, k', s', rfl⟩
  · rintro ⟨k, s, k', s', rfl⟩
    exact c_app k s k' s'

theorem der_fst {σ τ : MSh} {t : T} :
    Der prog (T.fact 22 (.node (.node (encSh σ) (encSh τ)) t)) ↔
      ∃ k, ∃ s : Sk Nat [] (.prod σ τ), t = .node (cnumT k s) (cnumT k (.fst s)) := by
  constructor
  · intro d
    have h := prog_sound d
    cases t with
    | leaf => exact h.elim
    | node a b =>
      obtain ⟨σ', τ', k, s, e1, e2, rfl, rfl⟩ := h
      cases encSh_inj e1
      cases encSh_inj e2
      exact ⟨k, s, rfl⟩
  · rintro ⟨k, s, rfl⟩
    exact c_fst k s

theorem der_snd {σ τ : MSh} {t : T} :
    Der prog (T.fact 23 (.node (.node (encSh σ) (encSh τ)) t)) ↔
      ∃ k, ∃ s : Sk Nat [] (.prod σ τ), t = .node (cnumT k s) (cnumT k (.snd s)) := by
  constructor
  · intro d
    have h := prog_sound d
    cases t with
    | leaf => exact h.elim
    | node a b =>
      obtain ⟨σ', τ', k, s, e1, e2, rfl, rfl⟩ := h
      cases encSh_inj e1
      cases encSh_inj e2
      exact ⟨k, s, rfl⟩
  · rintro ⟨k, s, rfl⟩
    exact c_snd k s

end Constructive
