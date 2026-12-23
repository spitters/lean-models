/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.CodeSyntax

/-!
# The evaluation at the shape `ty` is a finite head reduction

The class that a closed code of the shape `ty` denotes is defined through functions on classes (`Sk.den`). Here
it is computed on syntax.

* `Clo A σ`: **closures**, the states of the evaluation: a code in a context with a closure for every variable,
  an application, a projection. `A` is the type of the leaves. A closed code `c` is the state `Clo.mk c nil`.
* `Clo.den st q`: the denotation, with the class `st a` at the leaf `a` (the class version, as `Sk.den`).
* `Step q q'`: one head step. It does not mention the model. The steps are: look up a variable, drop
  the innermost variable at a weakening, push an application or a projection inside, β
  (`app (mk (lam b) θ) a ⟶ mk b (θ, a)`, no substitution), a projection of a pair, **one side of `sup2`**,
  **the `k`-th iterate of `iter`**, and the same steps in the head of an application or of a projection. `Red` is the reflexive and transitive closure.
* `Step.le`, `Red.le`: a step does not enlarge the denotation.
* `Comp`, `comp_all`: every state is computable (Tait's method). The steps for `sup2`, `iter` and `bot` at a
  higher shape are covered by one lemma, `Comp.of_sup`: a state whose denotation is below the
  supremum of the denotations of a family of successors is computable if they are.
* `den_iff_fin`: **`x ∈ den q` iff, under the modality, `q` reduces to a leaf `a` with `x ∈ st a`, or to
  `nxt` of a state `t'` with `z ∈ den t'` for every `z ∈ x`.**
* `Cons g`: the relation `g` between states and sets is consistent: each `g q x` is justified by such a
  reduction, with `g` in place of the denotation. `cons_sound`: a consistent relation is below the evaluation
  (`∈`-induction); `cons_den`: the evaluation is consistent. So the evaluation is the union of the consistent
  relations, and this is the form that a formula of `L` can say.

`J` is never moved across `∀ z ∈ x` or `∀ k`: the modality stands in front of the reduction of each pair.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u w

/-- **Closures**: the states of the evaluation. -/
inductive Clo (A : Type w) : MSh → Type w
  | mk {Γ : List MSh} {σ : MSh} (c : Sk A Γ σ) (θ : ∀ τ, Var Γ τ → Clo A τ) : Clo A σ
  | app {σ τ : MSh} (f : Clo A (.arr σ τ)) (a : Clo A σ) : Clo A τ
  | fst {σ τ : MSh} (p : Clo A (.prod σ τ)) : Clo A σ
  | snd {σ τ : MSh} (p : Clo A (.prod σ τ)) : Clo A τ

/-- Environments of closures. -/
abbrev CEnv (A : Type w) (Γ : List MSh) : Type w := ∀ τ, Var Γ τ → Clo A τ

section Syntax

variable {A : Type w}

def CEnv.cons {Γ : List MSh} {σ : MSh} (θ : CEnv A Γ) (a : Clo A σ) : CEnv A (σ :: Γ) := fun _ v =>
  match v with
  | .z => a
  | .s v => θ _ v

def CEnv.tail {Γ : List MSh} {σ : MSh} (θ : CEnv A (σ :: Γ)) : CEnv A Γ := fun _ v => θ _ (.s v)

def CEnv.nil : CEnv A [] := fun _ v => nomatch v

/-- **One head step.** -/
inductive Step : {σ : MSh} → Clo A σ → Clo A σ → Prop
  | var {Γ : List MSh} {σ : MSh} (x : Var Γ σ) (θ : CEnv A Γ) : Step (.mk (.var x) θ) (θ σ x)
  | app {Γ : List MSh} {σ τ : MSh} (f : Sk A Γ (.arr σ τ)) (a : Sk A Γ σ) (θ : CEnv A Γ) :
      Step (.mk (.app f a) θ) (.app (.mk f θ) (.mk a θ))
  | wk {Γ : List MSh} {σ τ : MSh} (c : Sk A Γ τ) (θ : CEnv A (σ :: Γ)) : Step (.mk (.wk c) θ) (.mk c θ.tail)
  | beta {Γ : List MSh} {σ τ : MSh} (b : Sk A (σ :: Γ) τ) (θ : CEnv A Γ) (a : Clo A σ) :
      Step (.app (.mk (.lam b) θ) a) (.mk b (θ.cons a))
  | sup2l {Γ : List MSh} {σ : MSh} (a b : Sk A Γ σ) (θ : CEnv A Γ) : Step (.mk (.sup2 a b) θ) (.mk a θ)
  | sup2r {Γ : List MSh} {σ : MSh} (a b : Sk A Γ σ) (θ : CEnv A Γ) : Step (.mk (.sup2 a b) θ) (.mk b θ)
  | iter {Γ : List MSh} {σ : MSh} (z : Sk A Γ σ) (s : Sk A Γ (.arr σ σ)) (θ : CEnv A Γ) (k : Nat) :
      Step (.mk (.iter z s) θ) (itr (Clo.app (.mk s θ)) (.mk z θ) k)
  | fst {Γ : List MSh} {σ τ : MSh} (p : Sk A Γ (.prod σ τ)) (θ : CEnv A Γ) :
      Step (.mk (.fst p) θ) (.fst (.mk p θ))
  | snd {Γ : List MSh} {σ τ : MSh} (p : Sk A Γ (.prod σ τ)) (θ : CEnv A Γ) :
      Step (.mk (.snd p) θ) (.snd (.mk p θ))
  | pairl {Γ : List MSh} {σ τ : MSh} (a : Sk A Γ σ) (b : Sk A Γ τ) (θ : CEnv A Γ) :
      Step (.fst (.mk (.pair a b) θ)) (.mk a θ)
  | pairr {Γ : List MSh} {σ τ : MSh} (a : Sk A Γ σ) (b : Sk A Γ τ) (θ : CEnv A Γ) :
      Step (.snd (.mk (.pair a b) θ)) (.mk b θ)
  | appc {σ τ : MSh} {f f' : Clo A (.arr σ τ)} (a : Clo A σ) : Step f f' → Step (.app f a) (.app f' a)
  | fstc {σ τ : MSh} {p p' : Clo A (.prod σ τ)} : Step p p' → Step (.fst p) (.fst p')
  | sndc {σ τ : MSh} {p p' : Clo A (.prod σ τ)} : Step p p' → Step (.snd p) (.snd p')

/-- **Reduction**: finitely many head steps. -/
inductive Red : {σ : MSh} → Clo A σ → Clo A σ → Prop
  | refl {σ : MSh} (q : Clo A σ) : Red q q
  | step {σ : MSh} {q q' q'' : Clo A σ} : Step q q' → Red q' q'' → Red q q''

/-- The state is the leaf `a`. -/
inductive Bs : Clo A .ty → A → Prop
  | mk {Γ : List MSh} (a : A) (θ : CEnv A Γ) : Bs (.mk (.base a) θ) a

/-- The state is `nxt` of the state `t'`. -/
inductive Nx : Clo A .ty → Clo A .ty → Prop
  | mk {Γ : List MSh} (c : Sk A Γ .ty) (θ : CEnv A Γ) : Nx (.mk (.nxt c) θ) (.mk c θ)

end Syntax

variable [Truth] {S : Type v} {B : Type u} (M : Base S B) {A : Type w} (st : A → SCls M)

/-- **The denotation of a code with the class `st a` at the leaf `a`.** -/
def Sk.denA : {Γ : List MSh} → {σ : MSh} → Sk A Γ σ → DEnv M Γ → Dm M σ
  | _, _, .var x, δ => δ _ x
  | _, _, .lam b, δ => fun n => Sk.denA b (δ.cons n)
  | _, _, .app f a, δ => Sk.denA f δ (Sk.denA a δ)
  | _, _, .wk c, δ => Sk.denA c δ.tail
  | _, _, .star, _ => ⟨⟩
  | _, _, .base a, _ => st a
  | _, _, .nxt c, δ => SCls.nxt M (Sk.denA c δ)
  | _, σ, .sup2 a b, δ => dsup2 M σ (Sk.denA a δ) (Sk.denA b δ)
  | _, σ, .iter z s, δ => dsupN M σ (itr (Sk.denA s δ) (Sk.denA z δ))
  | _, _, .pair a b, δ => (Sk.denA a δ, Sk.denA b δ)
  | _, _, .fst p, δ => (Sk.denA p δ).1
  | _, _, .snd p, δ => (Sk.denA p δ).2
  | _, _, .bot σ, _ => dbot M σ

/-- The denotation of a code is its denotation at the stages of its leaves. -/
theorem Sk.den_eq_denA : ∀ {Γ : List MSh} {σ : MSh} (c : Sk B Γ σ) (δ : DEnv M Γ),
    c.den M δ = c.denA M (SCls.base M) δ
  | _, _, .var _, _ => rfl
  | _, _, .lam b, δ => funext fun n => Sk.den_eq_denA b (δ.cons n)
  | _, _, .app f a, δ => by
    show f.den M δ (a.den M δ) = _
    rw [Sk.den_eq_denA f δ, Sk.den_eq_denA a δ]
    rfl
  | _, _, .wk c, δ => Sk.den_eq_denA c δ.tail
  | _, _, .star, _ => rfl
  | _, _, .base _, _ => rfl
  | _, _, .nxt c, δ => congrArg (SCls.nxt M) (Sk.den_eq_denA c δ)
  | _, σ, .sup2 a b, δ => by
    show dsup2 M σ (a.den M δ) (b.den M δ) = _
    rw [Sk.den_eq_denA a δ, Sk.den_eq_denA b δ]
    rfl
  | _, σ, .iter z s, δ => by
    show dsupN M σ (itr (s.den M δ) (z.den M δ)) = _
    rw [Sk.den_eq_denA z δ, Sk.den_eq_denA s δ]
    rfl
  | _, _, .pair a b, δ => by
    show (a.den M δ, b.den M δ) = _
    rw [Sk.den_eq_denA a δ, Sk.den_eq_denA b δ]
    rfl
  | _, _, .fst p, δ => congrArg Prod.fst (Sk.den_eq_denA p δ)
  | _, _, .snd p, δ => congrArg Prod.snd (Sk.den_eq_denA p δ)
  | _, _, .bot _, _ => rfl

/-- **The denotation of a state.** -/
def Clo.den : {σ : MSh} → Clo A σ → Dm M σ
  | _, .mk c θ => c.denA M st fun τ x => Clo.den (θ τ x)
  | _, .app f a => Clo.den f (Clo.den a)
  | _, .fst p => (Clo.den p).1
  | _, .snd p => (Clo.den p).2

theorem Clo.den_cons {Γ : List MSh} {σ : MSh} (θ : CEnv A Γ) (a : Clo A σ) :
    (fun τ x => Clo.den M st (θ.cons a τ x)) = DEnv.cons (fun τ x => Clo.den M st (θ τ x)) (Clo.den M st a) :=
  funext fun _ => funext fun x => by
    cases x with
    | z => rfl
    | s x => rfl

theorem Clo.den_itr {σ : MSh} (s : Clo A (.arr σ σ)) (z : Clo A σ) : ∀ k,
    Clo.den M st (itr (Clo.app s) z k) = itr (Clo.den M st s) (Clo.den M st z) k
  | 0 => rfl
  | k + 1 => congrArg (Clo.den M st s) (Clo.den_itr s z k)

/-- The denotation of the closed code `c` as a state is the denotation of `c`. -/
theorem Clo.den_closed (c : Sk A [] σ) : Clo.den M st (.mk c CEnv.nil) = c.denA M st DEnv.nil := by
  show c.denA M st (fun τ x => Clo.den M st (CEnv.nil τ x)) = _
  have e : (fun τ x => Clo.den M st ((CEnv.nil : CEnv A []) τ x)) = (DEnv.nil : DEnv M []) :=
    funext fun _ => funext fun x => nomatch x
  rw [e]

/-! ## The order of the majorants, and suprema -/

/-- The pointwise order. -/
def DLe : (σ : MSh) → Dm M σ → Dm M σ → Prop
  | .small, _, _ => True
  | .ty, D, E => ∀ x, D.P x → E.P x
  | .arr _ τ, f, g => ∀ n, DLe τ (f n) (g n)
  | .prod σ τ, p, q => DLe σ p.1 q.1 ∧ DLe τ p.2 q.2

theorem DLe.refl : ∀ (σ : MSh) (d : Dm M σ), DLe M σ d d
  | .small, _ => trivial
  | .ty, _ => fun _ h => h
  | .arr _ τ, f => fun n => DLe.refl τ (f n)
  | .prod σ τ, p => ⟨DLe.refl σ p.1, DLe.refl τ p.2⟩

theorem DLe.trans : ∀ (σ : MSh) {d d' d'' : Dm M σ}, DLe M σ d d' → DLe M σ d' d'' → DLe M σ d d''
  | .small, _, _, _, _, _ => trivial
  | .ty, _, _, _, h, h' => fun x hx => h' x (h x hx)
  | .arr _ τ, _, _, _, h, h' => fun n => DLe.trans τ (h n) (h' n)
  | .prod σ τ, _, _, _, h, h' => ⟨DLe.trans σ h.1 h'.1, DLe.trans τ h.2 h'.2⟩

theorem DLe.sup2_l : ∀ (σ : MSh) (d d' : Dm M σ), DLe M σ d (dsup2 M σ d d')
  | .small, _, _ => trivial
  | .ty, _, _ => fun _ h => ret (Or.inl h)
  | .arr _ τ, f, g => fun n => DLe.sup2_l τ (f n) (g n)
  | .prod σ τ, p, q => ⟨DLe.sup2_l σ p.1 q.1, DLe.sup2_l τ p.2 q.2⟩

theorem DLe.sup2_r : ∀ (σ : MSh) (d d' : Dm M σ), DLe M σ d' (dsup2 M σ d d')
  | .small, _, _ => trivial
  | .ty, _, _ => fun _ h => ret (Or.inr h)
  | .arr _ τ, f, g => fun n => DLe.sup2_r τ (f n) (g n)
  | .prod σ τ, p, q => ⟨DLe.sup2_r σ p.1 q.1, DLe.sup2_r τ p.2 q.2⟩

theorem DLe.supN : ∀ (σ : MSh) (g : Nat → Dm M σ) (k : Nat), DLe M σ (g k) (dsupN M σ g)
  | .small, _, _ => trivial
  | .ty, _, k => fun _ h => ret ⟨k, h⟩
  | .arr _ τ, g, k => fun n => DLe.supN τ (fun k => g k n) k
  | .prod σ τ, g, k => ⟨DLe.supN σ (fun k => (g k).1) k, DLe.supN τ (fun k => (g k).2) k⟩

/-- **`d` is below the supremum of the family `e`**: at the shape `ty`, a member of `d` is a member of some
`e k`, under the modality; pointwise above. -/
def IsSup : (σ : MSh) → {K : Type} → Dm M σ → (K → Dm M σ) → Prop
  | .small, _, _, _ => True
  | .ty, _, D, E => ∀ x, D.P x → J (∃ k, (E k).P x)
  | .arr _ τ, _, f, g => ∀ n, IsSup τ (f n) fun k => g k n
  | .prod σ τ, _, p, q => IsSup σ p.1 (fun k => (q k).1) ∧ IsSup τ p.2 fun k => (q k).2

theorem IsSup.one : ∀ (σ : MSh) (d : Dm M σ) (e : Unit → Dm M σ), e () = d → IsSup M σ d e
  | .small, _, _, _ => trivial
  | .ty, _, _, h => fun _ hx => ret ⟨(), h ▸ hx⟩
  | .arr _ τ, f, e, h => fun n => IsSup.one τ (f n) (fun k => e k n) (congrFun h n)
  | .prod σ τ, p, e, h =>
    ⟨IsSup.one σ p.1 (fun k => (e k).1) (congrArg Prod.fst h),
      IsSup.one τ p.2 (fun k => (e k).2) (congrArg Prod.snd h)⟩

theorem IsSup.two : ∀ (σ : MSh) (d d' : Dm M σ) (e : Bool → Dm M σ), e true = d → e false = d' →
    IsSup M σ (dsup2 M σ d d') e
  | .small, _, _, _, _, _ => trivial
  | .ty, D, D', e, h, h' => fun x hx => by
    have hx : J (D.P x ∨ D'.P x) := hx
    jcases hx with hx | hx
    · exact ret ⟨true, h ▸ hx⟩
    · exact ret ⟨false, h' ▸ hx⟩
  | .arr _ τ, f, g, e, h, h' => fun n =>
    IsSup.two τ (f n) (g n) (fun k => e k n) (congrFun h n) (congrFun h' n)
  | .prod σ τ, p, q, e, h, h' =>
    ⟨IsSup.two σ p.1 q.1 (fun k => (e k).1) (congrArg Prod.fst h) (congrArg Prod.fst h'),
      IsSup.two τ p.2 q.2 (fun k => (e k).2) (congrArg Prod.snd h) (congrArg Prod.snd h')⟩

theorem IsSup.nat : ∀ (σ : MSh) (g : Nat → Dm M σ), IsSup M σ (dsupN M σ g) g
  | .small, _ => trivial
  | .ty, _ => fun _ hx => hx
  | .arr _ τ, g => fun n => IsSup.nat τ fun k => g k n
  | .prod σ τ, g => ⟨IsSup.nat σ fun k => (g k).1, IsSup.nat τ fun k => (g k).2⟩

theorem IsSup.bot : ∀ (σ : MSh) (e : Empty → Dm M σ), IsSup M σ (dbot M σ) e
  | .small, _ => trivial
  | .ty, _ => fun _ hx => absurd' hx
  | .arr _ τ, e => fun n => IsSup.bot τ fun k => e k n
  | .prod σ τ, e => ⟨IsSup.bot σ fun k => (e k).1, IsSup.bot τ fun k => (e k).2⟩

/-! ## A step does not enlarge the denotation -/

theorem Step.le : ∀ {σ : MSh} {q q' : Clo A σ}, Step q q' → DLe M σ (q'.den M st) (q.den M st) := by
  intro σ q q' h
  induction h with
  | var x θ => exact DLe.refl M _ _
  | app f a θ => exact DLe.refl M _ _
  | wk c θ => exact DLe.refl M _ _
  | @beta Γ σ τ b θ a =>
    have e : Clo.den M st (.mk b (θ.cons a)) = Clo.den M st (.app (.mk (.lam b) θ) a) :=
      congrArg (b.denA M st) (Clo.den_cons M st θ a)
    rw [e]
    exact DLe.refl M _ _
  | sup2l a b θ => exact DLe.sup2_l M _ _ _
  | sup2r a b θ => exact DLe.sup2_r M _ _ _
  | @iter Γ σ z s θ k =>
    rw [Clo.den_itr]
    exact DLe.supN M σ _ k
  | fst p θ => exact DLe.refl M _ _
  | snd p θ => exact DLe.refl M _ _
  | pairl a b θ => exact DLe.refl M _ _
  | pairr a b θ => exact DLe.refl M _ _
  | appc a _ ih => exact ih _
  | fstc _ ih => exact ih.1
  | sndc _ ih => exact ih.2

theorem Red.le : ∀ {σ : MSh} {q q' : Clo A σ}, Red q q' → DLe M σ (q'.den M st) (q.den M st) := by
  intro σ q q' h
  induction h with
  | refl q => exact DLe.refl M _ _
  | step h _ ih => exact DLe.trans M _ ih (h.le M st)

/-! ## Computability -/

/-- **The justification of `x ∈ q` by a reduction**, with the relation `g` for the members of `x`. -/
def Fin1 (g : Clo A .ty → S → Prop) (q : Clo A .ty) (x : S) : Prop :=
  J (∃ t, Red q t ∧ ((∃ a, Bs t a ∧ (st a).P x) ∨ ∃ t', Nx t t' ∧ ∀ z, M.mem z x → g t' z))

instance (g : Clo A .ty → S → Prop) (q : Clo A .ty) (x : S) : Closed (Fin1 M st g q x) :=
  inferInstanceAs (Closed (J _))

/-- The evaluation: the members of the denotation of a state. -/
def EvC (q : Clo A .ty) (x : S) : Prop := (q.den M st).P x

instance (q : Clo A .ty) (x : S) : Closed (EvC M st q x) := (q.den M st).cl x

/-- **A state is computable**: at the shape `ty`, every member of its denotation is justified by a reduction. -/
def Comp : (σ : MSh) → Clo A σ → Prop
  | .small, _ => True
  | .ty, q => ∀ x, EvC M st q x → Fin1 M st (EvC M st) q x
  | .arr σ τ, q => ∀ a, Comp σ a → Comp τ (.app q a)
  | .prod σ τ, q => Comp σ (.fst q) ∧ Comp τ (.snd q)

/-- **A state below the supremum of computable successors is computable.** -/
theorem Comp.of_sup : ∀ (σ : MSh) {K : Type} (q : Clo A σ) (e : K → Clo A σ),
    IsSup M σ (q.den M st) (fun k => (e k).den M st) → (∀ k, Step q (e k)) → (∀ k, Comp M st σ (e k)) →
    Comp M st σ q
  | .small, _, _, _, _, _, _ => trivial
  | .ty, _, q, e, hs, hst, hc => fun x hx => by
    jobtain ⟨k, hk⟩ := hs x hx
    jobtain ⟨t, hr, ht⟩ := hc k x hk
    exact ret ⟨t, Red.step (hst k) hr, ht⟩
  | .arr _ τ, _, q, e, hs, hst, hc => fun a ha =>
    Comp.of_sup τ (.app q a) (fun k => .app (e k) a) (hs (a.den M st)) (fun k => Step.appc a (hst k))
      fun k => hc k a ha
  | .prod σ τ, _, q, e, hs, hst, hc =>
    ⟨Comp.of_sup σ (.fst q) (fun k => .fst (e k)) hs.1 (fun k => Step.fstc (hst k)) fun k => (hc k).1,
      Comp.of_sup τ (.snd q) (fun k => .snd (e k)) hs.2 (fun k => Step.sndc (hst k)) fun k => (hc k).2⟩

/-- A state with a computable successor of the same denotation is computable. -/
theorem Comp.of_step {σ : MSh} {q q' : Clo A σ} (h : Step q q') (e : q'.den M st = q.den M st)
    (hc : Comp M st σ q') : Comp M st σ q :=
  Comp.of_sup M st σ q (fun _ : Unit => q') (IsSup.one M σ _ _ e) (fun _ => h) fun _ => hc

theorem Comp.of_itr {σ : MSh} {s : Clo A (.arr σ σ)} {z : Clo A σ} (hs : Comp M st (.arr σ σ) s)
    (hz : Comp M st σ z) : ∀ k, Comp M st σ (itr (Clo.app s) z k)
  | 0 => hz
  | k + 1 => hs _ (Comp.of_itr hs hz k)

/-- **A code in an environment of computable states is computable.** -/
theorem Comp.mk : ∀ {Γ : List MSh} {σ : MSh} (c : Sk A Γ σ) (θ : CEnv A Γ),
    (∀ τ x, Comp M st τ (θ τ x)) → Comp M st σ (.mk c θ)
  | _, _, .var x, θ, h => Comp.of_step M st (Step.var x θ) rfl (h _ x)
  | _, _, .lam b, θ, h => fun a ha =>
    Comp.of_step M st (Step.beta b θ a) (congrArg (b.denA M st) (Clo.den_cons M st θ a))
      (Comp.mk b (θ.cons a) fun τ x => by
        cases x with
        | z => exact ha
        | s x => exact h τ x)
  | _, _, .app f a, θ, h => Comp.of_step M st (Step.app f a θ) rfl (Comp.mk f θ h _ (Comp.mk a θ h))
  | _, _, .wk c, θ, h => Comp.of_step M st (Step.wk c θ) rfl (Comp.mk c θ.tail fun τ x => h τ (.s x))
  | _, _, .star, _, _ => trivial
  | _, _, .base a, θ, _ => fun x hx => ret ⟨_, Red.refl _, Or.inl ⟨a, Bs.mk a θ, hx⟩⟩
  | _, _, .nxt c, θ, _ => fun x hx => ret ⟨_, Red.refl _, Or.inr ⟨_, Nx.mk c θ, hx⟩⟩
  | _, σ, .sup2 a b, θ, h =>
    Comp.of_sup M st σ _ (fun k : Bool => bif k then .mk a θ else .mk b θ)
      (IsSup.two M σ _ _ _ rfl rfl)
      (fun k => by
        cases k with
        | true => exact Step.sup2l a b θ
        | false => exact Step.sup2r a b θ)
      fun k => by
        cases k with
        | true => exact Comp.mk a θ h
        | false => exact Comp.mk b θ h
  | _, σ, .iter z s, θ, h =>
    Comp.of_sup M st σ _ (fun k : Nat => itr (Clo.app (.mk s θ)) (.mk z θ) k)
      (by
        have e : (fun k : Nat => Clo.den M st (itr (Clo.app (.mk s θ)) (.mk z θ) k)) =
            itr (Clo.den M st (.mk s θ)) (Clo.den M st (.mk z θ)) :=
          funext fun k => Clo.den_itr M st _ _ k
        rw [e]
        exact IsSup.nat M σ _)
      (fun k => Step.iter z s θ k) (Comp.of_itr M st (Comp.mk s θ h) (Comp.mk z θ h))
  | _, _, .pair a b, θ, h =>
    ⟨Comp.of_step M st (Step.pairl a b θ) rfl (Comp.mk a θ h),
      Comp.of_step M st (Step.pairr a b θ) rfl (Comp.mk b θ h)⟩
  | _, _, .fst p, θ, h => Comp.of_step M st (Step.fst p θ) rfl (Comp.mk p θ h).1
  | _, _, .snd p, θ, h => Comp.of_step M st (Step.snd p θ) rfl (Comp.mk p θ h).2
  | _, σ, .bot _, θ, _ =>
    Comp.of_sup M st σ _ (fun k : Empty => nomatch k) (IsSup.bot M σ _) (fun k => nomatch k) fun k => nomatch k

/-- **Every state is computable.** -/
theorem comp_all : ∀ {σ : MSh} (q : Clo A σ), Comp M st σ q
  | _, .mk c θ => Comp.mk M st c θ fun τ x => comp_all (θ τ x)
  | _, .app f a => comp_all f a (comp_all a)
  | _, .fst p => (comp_all p).1
  | _, .snd p => (comp_all p).2

/-! ## The evaluation is the finite reduction -/

/-- **The evaluation by reduction.** `x` is a member of the class of the state `q` iff, under the modality, `q`
reduces to a leaf whose class contains `x`, or to `nxt` of a state whose class contains every member of `x`. -/
theorem den_iff_fin (q : Clo A .ty) (x : S) : EvC M st q x ↔ Fin1 M st (EvC M st) q x := by
  constructor
  · exact comp_all M st q x
  · intro h
    jobtain ⟨t, hr, ht⟩ := h
    refine hr.le M st x ?_
    rcases ht with ⟨a, hb, hx⟩ | ⟨t', hn, hx⟩
    · cases hb with
      | mk a θ => exact hx
    · cases hn with
      | mk c θ => exact hx

/-- **The relation `g` is consistent.** -/
def Cons (g : Clo A .ty → S → Prop) : Prop := ∀ q x, g q x → Fin1 M st g q x

/-- **The evaluation is consistent.** -/
theorem cons_den : Cons M st (EvC M st) := fun q x h => (den_iff_fin M st q x).1 h

/-- **A consistent relation is below the evaluation**, by induction on `∈`. -/
theorem cons_sound (hwf : Truth.WF M.mem) {g : Clo A .ty → S → Prop} (hg : Cons M st g) (x : S) :
    ∀ q, g q x → EvC M st q x := by
  refine hwf.induction (C := fun x => ∀ q, g q x → EvC M st q x) x ?_
  intro x ih q h
  refine (den_iff_fin M st q x).2 ?_
  jobtain ⟨t, hr, ht⟩ := hg q x h
  refine ret ⟨t, hr, ?_⟩
  rcases ht with ⟨a, hb, hx⟩ | ⟨t', hn, hx⟩
  · exact Or.inl ⟨a, hb, hx⟩
  · exact Or.inr ⟨t', hn, fun z hz => ih z hz t' (hx z hz)⟩

/-- **The evaluation is the union of the consistent relations.** -/
theorem ev_iff_cons (hwf : Truth.WF M.mem) (q : Clo A .ty) (x : S) :
    EvC M st q x ↔ ∃ g : Clo A .ty → S → Prop, Cons M st g ∧ g q x :=
  ⟨fun h => ⟨EvC M st, cons_den M st, h⟩, fun ⟨_, hg, h⟩ => cons_sound M st hwf hg x q h⟩

/-! ## The closed codes of `Constructive.Majorant.Bounds` as states -/

/-- The evaluation of a closed code is the evaluation of its state, at the stages of its leaves. -/
theorem Ev_iff_clo (c : Sk B [] .ty) (x : S) : Ev M c x ↔ EvC M (SCls.base M) (.mk c CEnv.nil) x := by
  show (c.den M DEnv.nil).P x ↔ (Clo.den M (SCls.base M) (.mk c CEnv.nil)).P x
  rw [Clo.den_closed, Sk.den_eq_denA]

/-- **`den_iff_fin` for the closed codes of `Constructive.Majorant.Bounds`.** -/
theorem Ev_iff_fin (c : Sk B [] .ty) (x : S) :
    Ev M c x ↔ Fin1 M (SCls.base M) (EvC M (SCls.base M)) (.mk c CEnv.nil) x :=
  (Ev_iff_clo M c x).trans (den_iff_fin M (SCls.base M) _ x)

end Constructive
