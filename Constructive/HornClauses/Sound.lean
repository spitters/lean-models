/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.HornClauses.Program

/-!
# The rules of the program preserve the meaning of the facts

`RuleSound r` for each of the 88 rules of `prog`, and `prog_sound : Der prog t → SemT t`.
-/

set_option linter.unusedVariables false

namespace Constructive

open Constructible Constructible.Modal

open Pg

theorem sem0 (I : T) : SemT (.node (T.num 0) I) = SemNat I := rfl
theorem sem1 (I K : T) : SemT (.node (T.num 1) (.node I K)) = SemLt I K := rfl
theorem sem2 (A B C : T) : SemT (.node (T.num 2) (.node A (.node B C))) = SemAdd A B C := rfl
theorem sem3 (S : T) : SemT (.node (T.num 3) S) = SemSh S := rfl
theorem sem4 (G : T) : SemT (.node (T.num 4) G) = SemCtx G := rfl
theorem sem5 (G S I : T) : SemT (.node (T.num 5) (.node G (.node S I))) = SemVar G S I := rfl
theorem sem6 (G S C : T) : SemT (.node (T.num 6) (.node G (.node S C))) = SemSk G S C := rfl
theorem sem7 (K C : T) : SemT (.node (T.num 7) (.node K C)) = SemSkLt K C := rfl
theorem sem8 (K C C' : T) : SemT (.node (T.num 8) (.node K (.node C C'))) = SemShift K C C' := rfl
theorem sem9 (G Θ : T) : SemT (.node (T.num 9) (.node G Θ)) = SemEnv G Θ := rfl
theorem sem10 (S Q : T) : SemT (.node (T.num 10) (.node S Q)) = SemClo S Q := rfl
theorem sem11 (Θ I A : T) : SemT (.node (T.num 11) (.node Θ (.node I A))) = SemLook Θ I A := rfl
theorem sem12 (S F Z R : T) : SemT (.node (T.num 12) (.node S (.node F (.node Z R)))) = SemItr S F Z R := rfl
theorem sem13 (Q Q' : T) : SemT (.node (T.num 13) (.node Q Q')) = SemStep Q Q' := rfl
theorem sem14 (Q Q' : T) : SemT (.node (T.num 14) (.node Q Q')) = SemRed Q Q' := rfl
theorem sem15 (Q Q' : T) : SemT (.node (T.num 15) (.node Q Q')) = SemNx Q Q' := rfl
theorem sem16 (Q I : T) : SemT (.node (T.num 16) (.node Q I)) = SemBs Q I := rfl
theorem sem17 (S N : T) : SemT (.node (T.num 17) (.node S N)) = SemCODE S N := rfl
theorem sem18 (N I : T) : SemT (.node (T.num 18) (.node N I)) = SemLO N I := rfl
theorem sem19 (N I J : T) : SemT (.node (T.num 19) (.node (.node N I) J)) = SemSH N I J := rfl
theorem sem20 (N Q : T) : SemT (.node (T.num 20) (.node N Q)) = SemTY N Q := rfl
theorem sem21 (S U N N' N'' : T) :
    SemT (.node (T.num 21) (.node (.node S U) (.node (.node N N') N''))) = SemAPP S U N N' N'' := rfl
theorem sem22 (S U N N' : T) : SemT (.node (T.num 22) (.node (.node S U) (.node N N'))) = SemFST S U N N' := rfl
theorem sem23 (S U N N' : T) : SemT (.node (T.num 23) (.node (.node S U) (.node N N'))) = SemSND S U N N' := rfl

set_option hygiene false in
/-- Unfold a rule: the premises as hypotheses about trees `x0, x1, …`, the conclusion as the goal. -/
macro "rule_intro " r:ident : tactic => `(tactic| (
  intro ts hp
  simp only [$r:ident, AllSem, Pat.inst, Pat.inst_num, sem0, sem1, sem2, sem3, sem4, sem5, sem6, sem7, sem8,
    sem9, sem10, sem11, sem12, sem13, sem14, sem15, sem16, sem17, sem18, sem19, sem20, sem21, sem22, sem23,
    and_true] at hp ⊢
  try generalize List.getD ts 0 T.leaf = x0 at hp ⊢
  try generalize List.getD ts 1 T.leaf = x1 at hp ⊢
  try generalize List.getD ts 2 T.leaf = x2 at hp ⊢
  try generalize List.getD ts 3 T.leaf = x3 at hp ⊢
  try generalize List.getD ts 4 T.leaf = x4 at hp ⊢
  try generalize List.getD ts 5 T.leaf = x5 at hp ⊢
  try generalize List.getD ts 6 T.leaf = x6 at hp ⊢
  try generalize List.getD ts 7 T.leaf = x7 at hp ⊢))


theorem fc {Q : Rule → Prop} {a : Rule} {l : List Rule} (ha : Q a) (h : ∀ p ∈ l, Q p) : ∀ p ∈ a :: l, Q p :=
  fun p hp => by
    cases hp with
    | head => exact ha
    | tail _ h' => exact h p h'

theorem fn {Q : Rule → Prop} : ∀ p ∈ ([] : List Rule), Q p := fun _ h => nomatch h

/-! ## Numerals -/

theorem s_nat0 : RuleSound nat0 := by
  rule_intro nat0
  exact ⟨0, rfl⟩

theorem s_nat1 : RuleSound nat1 := by
  rule_intro nat1
  obtain ⟨n, rfl⟩ := hp
  exact ⟨n + 1, rfl⟩

theorem s_lt0 : RuleSound lt0 := by
  rule_intro lt0
  obtain ⟨n, rfl⟩ := hp
  exact ⟨0, n + 1, rfl, rfl, Nat.succ_pos n⟩

theorem s_lt1 : RuleSound lt1 := by
  rule_intro lt1
  obtain ⟨i, k, rfl, rfl, h⟩ := hp
  exact ⟨i + 1, k + 1, rfl, rfl, Nat.succ_lt_succ h⟩

theorem s_add0 : RuleSound add0 := by
  rule_intro add0
  obtain ⟨n, rfl⟩ := hp
  exact ⟨n, 0, rfl, rfl, rfl⟩

theorem s_add1 : RuleSound add1 := by
  rule_intro add1
  obtain ⟨a, b, rfl, rfl, rfl⟩ := hp
  exact ⟨a, b + 1, rfl, rfl, rfl⟩

/-! ## Shapes, contexts, variables -/

theorem s_shSmall : RuleSound shSmall := by
  rule_intro shSmall
  exact ⟨.small, rfl⟩

theorem s_shTy : RuleSound shTy := by
  rule_intro shTy
  exact ⟨.ty, rfl⟩

theorem s_shArr : RuleSound shArr := by
  rule_intro shArr
  obtain ⟨⟨σ, rfl⟩, τ, rfl⟩ := hp
  exact ⟨.arr σ τ, rfl⟩

theorem s_shProd : RuleSound shProd := by
  rule_intro shProd
  obtain ⟨⟨σ, rfl⟩, τ, rfl⟩ := hp
  exact ⟨.prod σ τ, rfl⟩

theorem s_ctx0 : RuleSound ctx0 := by
  rule_intro ctx0
  exact ⟨[], rfl⟩

theorem s_ctx1 : RuleSound ctx1 := by
  rule_intro ctx1
  obtain ⟨⟨σ, rfl⟩, Γ, rfl⟩ := hp
  exact ⟨σ :: Γ, rfl⟩

theorem s_var0 : RuleSound var0 := by
  rule_intro var0
  obtain ⟨⟨σ, rfl⟩, Γ, rfl⟩ := hp
  exact ⟨σ :: Γ, σ, .z, rfl, rfl, rfl⟩

theorem s_var1 : RuleSound var1 := by
  rule_intro var1
  obtain ⟨⟨Γ, σ, x, rfl, rfl, rfl⟩, τ, rfl⟩ := hp
  exact ⟨τ :: Γ, σ, .s x, rfl, rfl, rfl⟩

/-! ## Skeletons -/

theorem s_skVar : RuleSound skVar := by
  rule_intro skVar
  obtain ⟨Γ, σ, x, rfl, rfl, rfl⟩ := hp
  exact ⟨Γ, σ, .var x, rfl, rfl, rfl⟩

theorem s_skLam : RuleSound skLam := by
  rule_intro skLam
  obtain ⟨Γ, τ, b, hG, rfl, rfl⟩ := hp
  cases Γ with
  | nil => simp [encCtx] at hG
  | cons σ Γ =>
    simp [encCtx] at hG
    obtain ⟨rfl, rfl⟩ := hG
    exact ⟨Γ, .arr σ τ, .lam b, rfl, rfl, rfl⟩

theorem s_skApp : RuleSound skApp := by
  rule_intro skApp
  obtain ⟨⟨Γ, σ0, f, rfl, hS, rfl⟩, Γ', σ', a, hG, rfl, rfl⟩ := hp
  cases encCtx_inj hG
  cases σ0 <;> simp [encSh] at hS
  obtain ⟨rfl, rfl⟩ := hS
  exact ⟨_, _, .app f a, rfl, rfl, rfl⟩

theorem s_skWk : RuleSound skWk := by
  rule_intro skWk
  obtain ⟨⟨Γ, τ, c, rfl, rfl, rfl⟩, σ, rfl⟩ := hp
  exact ⟨σ :: Γ, τ, .wk c, rfl, rfl, rfl⟩

theorem s_skStar : RuleSound skStar := by
  rule_intro skStar
  obtain ⟨Γ, rfl⟩ := hp
  exact ⟨Γ, .small, .star, rfl, rfl, rfl⟩

theorem s_skBase : RuleSound skBase := by
  rule_intro skBase
  obtain ⟨⟨Γ, rfl⟩, n, rfl⟩ := hp
  exact ⟨Γ, .ty, .base n, rfl, rfl, rfl⟩

theorem s_skNxt : RuleSound skNxt := by
  rule_intro skNxt
  obtain ⟨Γ, σ, c, rfl, hS, rfl⟩ := hp
  cases σ <;> simp [encSh] at hS
  exact ⟨Γ, .ty, .nxt c, rfl, rfl, rfl⟩

theorem s_skSup2 : RuleSound skSup2 := by
  rule_intro skSup2
  obtain ⟨⟨Γ, σ, a, rfl, rfl, rfl⟩, Γ', σ', b, hG, hS, rfl⟩ := hp
  cases encCtx_inj hG
  cases encSh_inj hS
  exact ⟨Γ, σ, .sup2 a b, rfl, rfl, rfl⟩

theorem s_skIter : RuleSound skIter := by
  rule_intro skIter
  obtain ⟨⟨Γ, σ, z, rfl, rfl, rfl⟩, Γ', σ', s, hG, hS, rfl⟩ := hp
  cases encCtx_inj hG
  cases σ' <;> simp [encSh] at hS
  obtain ⟨rfl, rfl⟩ := hS
  exact ⟨Γ, _, .iter z s, rfl, rfl, rfl⟩

theorem s_skPair : RuleSound skPair := by
  rule_intro skPair
  obtain ⟨⟨Γ, σ, a, rfl, rfl, rfl⟩, Γ', τ, b, hG, rfl, rfl⟩ := hp
  cases encCtx_inj hG
  exact ⟨Γ, .prod σ τ, .pair a b, rfl, rfl, rfl⟩

theorem s_skFst : RuleSound skFst := by
  rule_intro skFst
  obtain ⟨Γ, σ0, p, rfl, hS, rfl⟩ := hp
  cases σ0 <;> simp [encSh] at hS
  obtain ⟨rfl, rfl⟩ := hS
  exact ⟨Γ, _, .fst p, rfl, rfl, rfl⟩

theorem s_skSnd : RuleSound skSnd := by
  rule_intro skSnd
  obtain ⟨Γ, σ0, p, rfl, hS, rfl⟩ := hp
  cases σ0 <;> simp [encSh] at hS
  obtain ⟨rfl, rfl⟩ := hS
  exact ⟨Γ, _, .snd p, rfl, rfl, rfl⟩

theorem s_skBot : RuleSound skBot := by
  rule_intro skBot
  obtain ⟨⟨Γ, rfl⟩, σ, rfl⟩ := hp
  exact ⟨Γ, σ, .bot σ, rfl, rfl, rfl⟩

/-! ## The bound of the leaves -/

theorem s_ltVar : RuleSound ltVar := by
  rule_intro ltVar
  intro Γ σ c k hK hC
  cases c with
  | var x => trivial
  | _ => simp [encSk] at hC

theorem s_ltLam : RuleSound ltLam := by
  rule_intro ltLam
  intro Γ σ c k hK hC
  cases c with
  | lam b =>
    simp [encSk] at hC
    exact hp _ _ b k hK hC
  | _ => simp [encSk] at hC

theorem s_ltApp : RuleSound ltApp := by
  rule_intro ltApp
  intro Γ σ c k hK hC
  cases c with
  | app f a =>
    simp [encSk] at hC
    exact ⟨hp.1 _ _ f k hK hC.2.1, hp.2 _ _ a k hK hC.2.2⟩
  | _ => simp [encSk] at hC

theorem s_ltWk : RuleSound ltWk := by
  rule_intro ltWk
  intro Γ σ c k hK hC
  cases c with
  | wk c =>
    simp [encSk] at hC
    exact hp _ _ c k hK hC
  | _ => simp [encSk] at hC

theorem s_ltStar : RuleSound ltStar := by
  rule_intro ltStar
  intro Γ σ c k hK hC
  cases c with
  | star => trivial
  | _ => simp [encSk] at hC

theorem s_ltBase : RuleSound ltBase := by
  rule_intro ltBase
  intro Γ σ c k hK hC
  cases c with
  | base i =>
    simp [encSk] at hC
    obtain ⟨i', k', h1, h2, hlt⟩ := hp
    subst hC hK
    cases T.num_inj h1
    cases T.num_inj h2
    exact hlt
  | _ => simp [encSk] at hC

theorem s_ltNxt : RuleSound ltNxt := by
  rule_intro ltNxt
  intro Γ σ c k hK hC
  cases c with
  | nxt c =>
    simp [encSk] at hC
    exact hp _ _ c k hK hC
  | _ => simp [encSk] at hC

theorem s_ltSup2 : RuleSound ltSup2 := by
  rule_intro ltSup2
  intro Γ σ c k hK hC
  cases c with
  | sup2 a b =>
    simp [encSk] at hC
    exact ⟨hp.1 _ _ a k hK hC.1, hp.2 _ _ b k hK hC.2⟩
  | _ => simp [encSk] at hC

theorem s_ltIter : RuleSound ltIter := by
  rule_intro ltIter
  intro Γ σ c k hK hC
  cases c with
  | iter z s =>
    simp [encSk] at hC
    exact ⟨hp.1 _ _ z k hK hC.2.1, hp.2 _ _ s k hK hC.2.2⟩
  | _ => simp [encSk] at hC

theorem s_ltPair : RuleSound ltPair := by
  rule_intro ltPair
  intro Γ σ c k hK hC
  cases c with
  | pair a b =>
    simp [encSk] at hC
    exact ⟨hp.1 _ _ a k hK hC.1, hp.2 _ _ b k hK hC.2⟩
  | _ => simp [encSk] at hC

theorem s_ltFst : RuleSound ltFst := by
  rule_intro ltFst
  intro Γ σ c k hK hC
  cases c with
  | fst p =>
    simp [encSk] at hC
    exact hp _ _ p k hK hC.2
  | _ => simp [encSk] at hC

theorem s_ltSnd : RuleSound ltSnd := by
  rule_intro ltSnd
  intro Γ σ c k hK hC
  cases c with
  | snd p =>
    simp [encSk] at hC
    exact hp _ _ p k hK hC.2
  | _ => simp [encSk] at hC

theorem s_ltBot : RuleSound ltBot := by
  rule_intro ltBot
  intro Γ σ c k hK hC
  cases c with
  | bot σ => trivial
  | _ => simp [encSk] at hC

/-! ## The shift of the leaves -/

theorem s_shVar : RuleSound shVar := by
  rule_intro shVar
  intro Γ σ c k hK hC
  cases c with
  | var x =>
    simp [encSk] at hC
    subst hC
    rfl
  | _ => simp [encSk] at hC

theorem s_shLam : RuleSound shLam := by
  rule_intro shLam
  intro Γ σ c k hK hC
  cases c with
  | lam b =>
    simp [encSk] at hC
    have e := hp _ _ b k hK hC
    subst e
    rfl
  | _ => simp [encSk] at hC

theorem s_shApp : RuleSound shApp := by
  rule_intro shApp
  intro Γ σ c k hK hC
  cases c with
  | app f a =>
    simp [encSk] at hC
    obtain ⟨rfl, h1, h2⟩ := hC
    have e1 := hp.1 _ _ f k hK h1
    have e2 := hp.2 _ _ a k hK h2
    subst e1 e2
    rfl
  | _ => simp [encSk] at hC

theorem s_shWk : RuleSound shWk := by
  rule_intro shWk
  intro Γ σ c k hK hC
  cases c with
  | wk c =>
    simp [encSk] at hC
    have e := hp _ _ c k hK hC
    subst e
    rfl
  | _ => simp [encSk] at hC

theorem s_shStar : RuleSound shStar := by
  rule_intro shStar
  intro Γ σ c k hK hC
  cases c with
  | star => rfl
  | _ => simp [encSk] at hC

theorem s_shBase : RuleSound shBase := by
  rule_intro shBase
  intro Γ σ c k hK hC
  cases c with
  | base i =>
    simp [encSk] at hC
    obtain ⟨a, b, h1, h2, rfl⟩ := hp
    subst hC hK
    cases T.num_inj h1
    cases T.num_inj h2
    rfl
  | _ => simp [encSk] at hC

theorem s_shNxt : RuleSound shNxt := by
  rule_intro shNxt
  intro Γ σ c k hK hC
  cases c with
  | nxt c =>
    simp [encSk] at hC
    have e := hp _ _ c k hK hC
    subst e
    rfl
  | _ => simp [encSk] at hC

theorem s_shSup2 : RuleSound shSup2 := by
  rule_intro shSup2
  intro Γ σ c k hK hC
  cases c with
  | sup2 a b =>
    simp [encSk] at hC
    have e1 := hp.1 _ _ a k hK hC.1
    have e2 := hp.2 _ _ b k hK hC.2
    subst e1 e2
    rfl
  | _ => simp [encSk] at hC

theorem s_shIter : RuleSound shIter := by
  rule_intro shIter
  intro Γ σ c k hK hC
  cases c with
  | iter z s =>
    simp [encSk] at hC
    obtain ⟨rfl, h1, h2⟩ := hC
    have e1 := hp.1 _ _ z k hK h1
    have e2 := hp.2 _ _ s k hK h2
    subst e1 e2
    rfl
  | _ => simp [encSk] at hC

theorem s_shPair : RuleSound shPair := by
  rule_intro shPair
  intro Γ σ c k hK hC
  cases c with
  | pair a b =>
    simp [encSk] at hC
    have e1 := hp.1 _ _ a k hK hC.1
    have e2 := hp.2 _ _ b k hK hC.2
    subst e1 e2
    rfl
  | _ => simp [encSk] at hC

theorem s_shFst : RuleSound shFst := by
  rule_intro shFst
  intro Γ σ c k hK hC
  cases c with
  | fst p =>
    simp [encSk] at hC
    obtain ⟨rfl, h1⟩ := hC
    have e := hp _ _ p k hK h1
    subst e
    rfl
  | _ => simp [encSk] at hC

theorem s_shSnd : RuleSound shSnd := by
  rule_intro shSnd
  intro Γ σ c k hK hC
  cases c with
  | snd p =>
    simp [encSk] at hC
    obtain ⟨rfl, h1⟩ := hC
    have e := hp _ _ p k hK h1
    subst e
    rfl
  | _ => simp [encSk] at hC

theorem s_shBot : RuleSound shBot := by
  rule_intro shBot
  intro Γ σ c k hK hC
  cases c with
  | bot σ =>
    simp [encSk] at hC
    subst hC
    rfl
  | _ => simp [encSk] at hC

/-! ## Environments and closures -/

theorem s_env0 : RuleSound env0 := by
  rule_intro env0
  exact ⟨[], CEnv.nil, rfl, rfl⟩

theorem s_env1 : RuleSound env1 := by
  rule_intro env1
  obtain ⟨⟨σ, a, rfl, rfl⟩, Γ, θ, rfl, rfl⟩ := hp
  exact ⟨σ :: Γ, CEnv.cons θ a, rfl, rfl⟩

theorem s_cloMk : RuleSound cloMk := by
  rule_intro cloMk
  obtain ⟨⟨Γ, σ, c, rfl, rfl, rfl⟩, Γ', θ, hG, rfl⟩ := hp
  cases encCtx_inj hG
  exact ⟨σ, .mk c θ, rfl, rfl⟩

theorem s_cloApp : RuleSound cloApp := by
  rule_intro cloApp
  obtain ⟨⟨σ0, f, hS, rfl⟩, σ', a, rfl, rfl⟩ := hp
  cases σ0 <;> simp [encSh] at hS
  obtain ⟨rfl, rfl⟩ := hS
  exact ⟨_, .app f a, rfl, rfl⟩

theorem s_cloFst : RuleSound cloFst := by
  rule_intro cloFst
  obtain ⟨σ0, p, hS, rfl⟩ := hp
  cases σ0 <;> simp [encSh] at hS
  obtain ⟨rfl, rfl⟩ := hS
  exact ⟨_, .fst p, rfl, rfl⟩

theorem s_cloSnd : RuleSound cloSnd := by
  rule_intro cloSnd
  obtain ⟨σ0, p, hS, rfl⟩ := hp
  cases σ0 <;> simp [encSh] at hS
  obtain ⟨rfl, rfl⟩ := hS
  exact ⟨_, .snd p, rfl, rfl⟩

/-! ## The value of a variable, the iterates -/

theorem s_look0 : RuleSound look0 := by
  rule_intro look0
  intro Γ θ σ x hΘ hI
  cases x with
  | z => exact (T.node.inj hΘ).1
  | s x => simp [Var.idx, T.num_succ] at hI

theorem s_look1 : RuleSound look1 := by
  rule_intro look1
  intro Γ θ σ x hΘ hI
  cases x with
  | z => simp [Var.idx, T.num] at hI
  | s x => exact hp _ (CEnv.tail θ) σ x (T.node.inj hΘ).2 (T.node.inj hI).2

theorem s_itr0 : RuleSound itr0 := by
  rule_intro itr0
  intro σ f z hS hF hZ
  exact ⟨0, hZ⟩

theorem s_itr1 : RuleSound itr1 := by
  rule_intro itr1
  intro σ f z hS hF hZ
  obtain ⟨k, rfl⟩ := hp σ f z hS hF hZ
  subst hS hF
  exact ⟨k + 1, rfl⟩

/-! ## The head steps -/

theorem s_stVar : RuleSound stVar := by
  rule_intro stVar
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | var x =>
      simp [encSk] at hc
      exact ⟨θ _ x, hp _ θ _ x rfl hc, Step.var x θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stApp : RuleSound stApp := by
  rule_intro stApp
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | app f a =>
      simp [encSk] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact ⟨_, rfl, Step.app f a θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stWk : RuleSound stWk := by
  rule_intro stWk
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨hG, hc, hθ⟩ := hq
    cases c with
    | wk c =>
      simp [encSk] at hc
      subst hc
      simp [encCtx] at hG
      obtain ⟨rfl, rfl⟩ := hG
      have h2 := (T.node.inj hθ).2
      subst h2
      exact ⟨_, rfl, Step.wk c θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stBeta : RuleSound stBeta := by
  rule_intro stBeta
  intro σ q hq
  cases q with
  | app f a =>
    simp [encClo] at hq
    obtain ⟨rfl, hf, rfl⟩ := hq
    cases f with
    | mk c θ =>
      simp [encClo] at hf
      obtain ⟨rfl, hc, rfl⟩ := hf
      cases c with
      | lam b =>
        simp [encSk] at hc
        subst hc
        exact ⟨.mk b (CEnv.cons θ a), rfl, Step.beta b θ a⟩
      | _ => simp [encSk] at hc
    | _ => simp [encClo] at hf
  | _ => simp [encClo] at hq

theorem s_stSup2l : RuleSound stSup2l := by
  rule_intro stSup2l
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | sup2 a b =>
      simp [encSk] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, rfl, Step.sup2l a b θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stSup2r : RuleSound stSup2r := by
  rule_intro stSup2r
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | sup2 a b =>
      simp [encSk] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, rfl, Step.sup2r a b θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stIter : RuleSound stIter := by
  rule_intro stIter
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | iter z s =>
      simp [encSk] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨k, rfl⟩ := hp _ (.mk s θ) (.mk z θ) rfl rfl rfl
      exact ⟨_, rfl, Step.iter z s θ k⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stFst : RuleSound stFst := by
  rule_intro stFst
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | fst p =>
      simp [encSk] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, rfl, Step.fst p θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stSnd : RuleSound stSnd := by
  rule_intro stSnd
  intro σ q hq
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | snd p =>
      simp [encSk] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, rfl, Step.snd p θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_stPairl : RuleSound stPairl := by
  rule_intro stPairl
  intro σ q hq
  cases q with
  | fst p =>
    simp [encClo] at hq
    obtain ⟨rfl, hq⟩ := hq
    cases p with
    | mk c θ =>
      simp [encClo] at hq
      obtain ⟨rfl, hc, rfl⟩ := hq
      cases c with
      | pair a b =>
        simp [encSk] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨_, rfl, Step.pairl a b θ⟩
      | _ => simp [encSk] at hc
    | _ => simp [encClo] at hq
  | _ => simp [encClo] at hq

theorem s_stPairr : RuleSound stPairr := by
  rule_intro stPairr
  intro σ q hq
  cases q with
  | snd p =>
    simp [encClo] at hq
    obtain ⟨rfl, hq⟩ := hq
    cases p with
    | mk c θ =>
      simp [encClo] at hq
      obtain ⟨rfl, hc, rfl⟩ := hq
      cases c with
      | pair a b =>
        simp [encSk] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨_, rfl, Step.pairr a b θ⟩
      | _ => simp [encSk] at hc
    | _ => simp [encClo] at hq
  | _ => simp [encClo] at hq

theorem s_stAppc : RuleSound stAppc := by
  rule_intro stAppc
  intro σ q hq
  cases q with
  | app f a =>
    simp [encClo] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    obtain ⟨f', rfl, hs⟩ := hp _ f rfl
    exact ⟨.app f' a, rfl, Step.appc a hs⟩
  | _ => simp [encClo] at hq

theorem s_stFstc : RuleSound stFstc := by
  rule_intro stFstc
  intro σ q hq
  cases q with
  | fst p =>
    simp [encClo] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨p', rfl, hs⟩ := hp _ p rfl
    exact ⟨.fst p', rfl, Step.fstc hs⟩
  | _ => simp [encClo] at hq

theorem s_stSndc : RuleSound stSndc := by
  rule_intro stSndc
  intro σ q hq
  cases q with
  | snd p =>
    simp [encClo] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨p', rfl, hs⟩ := hp _ p rfl
    exact ⟨.snd p', rfl, Step.sndc hs⟩
  | _ => simp [encClo] at hq

/-! ## The tables of `Tables` -/

theorem s_red0 : RuleSound red0 := by
  rule_intro red0
  obtain ⟨σ, q, hS, rfl⟩ := hp
  cases σ <;> simp [encSh] at hS
  exact ⟨q, q, rfl, rfl, Red.refl q⟩

theorem s_red1 : RuleSound red1 := by
  rule_intro red1
  obtain ⟨⟨σ, q, hS, rfl⟩, hst, q1, q2, rfl, rfl, hr⟩ := hp
  cases σ <;> simp [encSh] at hS
  obtain ⟨q', e, hs⟩ := hst _ q rfl
  cases encClo_inj _ _ e
  exact ⟨q, q2, rfl, rfl, Red.step hs hr⟩

theorem s_nx : RuleSound nx := by
  rule_intro nx
  obtain ⟨σ, q, hS, hq⟩ := hp
  cases σ <;> simp [encSh] at hS
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | nxt c =>
      simp [encSk] at hc
      subst hc
      exact ⟨.mk (.nxt c) θ, .mk c θ, rfl, rfl, Nx.mk c θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

theorem s_bs : RuleSound bs := by
  rule_intro bs
  obtain ⟨σ, q, hS, hq⟩ := hp
  cases σ <;> simp [encSh] at hS
  cases q with
  | mk c θ =>
    simp [encClo] at hq
    obtain ⟨rfl, hc, rfl⟩ := hq
    cases c with
    | base i =>
      simp [encSk] at hc
      subst hc
      exact ⟨.mk (.base i) θ, i, rfl, rfl, Bs.mk i θ⟩
    | _ => simp [encSk] at hc
  | _ => simp [encClo] at hq

/-! ## The tables of `CNames` and of `CTables` -/

theorem s_code : RuleSound Pg.code := by
  rule_intro Pg.code
  obtain ⟨⟨Γ, σ, c, hG, rfl, rfl⟩, hlt, k, rfl⟩ := hp
  cases Γ with
  | nil => exact ⟨σ, k, c, hlt _ _ c k rfl rfl, rfl, rfl⟩
  | cons _ _ => simp [encCtx] at hG

theorem s_lo : RuleSound lo := by
  rule_intro lo
  obtain ⟨⟨Γ, σ, c, hG, rfl, rfl⟩, i, k, rfl, rfl, hlt⟩ := hp
  cases Γ with
  | nil => exact ⟨σ, k, c, i, hlt, rfl, rfl⟩
  | cons _ _ => simp [encCtx] at hG

theorem s_sh : RuleSound sh := by
  rule_intro sh
  obtain ⟨⟨Γ, σ, c, hG, rfl, rfl⟩, i, k, rfl, rfl, rfl⟩ := hp
  cases Γ with
  | nil => exact ⟨σ, k, c, i, rfl, rfl, rfl⟩
  | cons _ _ => simp [encCtx] at hG

theorem s_ty : RuleSound ty := by
  rule_intro ty
  obtain ⟨⟨Γ, σ, c, hG, hS, rfl⟩, k, rfl⟩ := hp
  cases Γ with
  | nil =>
    cases σ <;> simp [encSh] at hS
    exact ⟨k, c, rfl, rfl⟩
  | cons _ _ => simp [encCtx] at hG

theorem s_app : RuleSound app := by
  rule_intro app
  obtain ⟨⟨Γ, σ0, s, hG, hS, rfl⟩, ⟨Γ', σ', s', hG', rfl, rfl⟩, hsh, k, k', rfl, rfl, rfl⟩ := hp
  cases Γ with
  | nil =>
    cases Γ' with
    | nil =>
      cases σ0 <;> simp [encSh] at hS
      obtain ⟨rfl, rfl⟩ := hS
      have e := hsh _ _ s' k rfl rfl
      subst e
      exact ⟨_, _, k, s, k', s', rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp [encCtx] at hG'
  | cons _ _ => simp [encCtx] at hG

theorem s_fst : RuleSound fst := by
  rule_intro fst
  obtain ⟨⟨Γ, σ0, s, hG, hS, rfl⟩, k, rfl⟩ := hp
  cases Γ with
  | nil =>
    cases σ0 <;> simp [encSh] at hS
    obtain ⟨rfl, rfl⟩ := hS
    exact ⟨_, _, k, s, rfl, rfl, rfl, rfl⟩
  | cons _ _ => simp [encCtx] at hG

theorem s_snd : RuleSound snd := by
  rule_intro snd
  obtain ⟨⟨Γ, σ0, s, hG, hS, rfl⟩, k, rfl⟩ := hp
  cases Γ with
  | nil =>
    cases σ0 <;> simp [encSh] at hS
    obtain ⟨rfl, rfl⟩ := hS
    exact ⟨_, _, k, s, rfl, rfl, rfl, rfl⟩
  | cons _ _ => simp [encCtx] at hG

/-! ## The program -/

/-- **Every rule of the program preserves the meaning.** -/
theorem prog_rules_sound : ∀ r ∈ prog, RuleSound r :=
  fc s_nat0 <| fc s_nat1 <| fc s_lt0 <| fc s_lt1 <| fc s_add0 <| fc s_add1 <| fc s_shSmall <| fc s_shTy <|
  fc s_shArr <| fc s_shProd <| fc s_ctx0 <| fc s_ctx1 <| fc s_var0 <| fc s_var1 <|
  fc s_skVar <| fc s_skLam <| fc s_skApp <| fc s_skWk <| fc s_skStar <| fc s_skBase <| fc s_skNxt <|
  fc s_skSup2 <| fc s_skIter <| fc s_skPair <| fc s_skFst <| fc s_skSnd <| fc s_skBot <|
  fc s_ltVar <| fc s_ltLam <| fc s_ltApp <| fc s_ltWk <| fc s_ltStar <| fc s_ltBase <| fc s_ltNxt <|
  fc s_ltSup2 <| fc s_ltIter <| fc s_ltPair <| fc s_ltFst <| fc s_ltSnd <| fc s_ltBot <|
  fc s_shVar <| fc s_shLam <| fc s_shApp <| fc s_shWk <| fc s_shStar <| fc s_shBase <| fc s_shNxt <|
  fc s_shSup2 <| fc s_shIter <| fc s_shPair <| fc s_shFst <| fc s_shSnd <| fc s_shBot <|
  fc s_env0 <| fc s_env1 <| fc s_cloMk <| fc s_cloApp <| fc s_cloFst <| fc s_cloSnd <| fc s_look0 <|
  fc s_look1 <| fc s_itr0 <| fc s_itr1 <|
  fc s_stVar <| fc s_stApp <| fc s_stWk <| fc s_stBeta <| fc s_stSup2l <| fc s_stSup2r <| fc s_stIter <|
  fc s_stFst <| fc s_stSnd <| fc s_stPairl <| fc s_stPairr <| fc s_stAppc <| fc s_stFstc <| fc s_stSndc <|
  fc s_red0 <| fc s_red1 <| fc s_nx <| fc s_bs <| fc s_code <| fc s_lo <| fc s_sh <| fc s_ty <| fc s_app <|
  fc s_fst <| fc s_snd <| fn

/-- **A derivable fact is true.** -/
theorem prog_sound {t : T} (d : Der prog t) : SemT t := d.sem prog_rules_sound

end Constructive
