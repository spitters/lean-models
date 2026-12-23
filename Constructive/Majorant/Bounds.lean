/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Modal.UniqueChoice

/-!
# Majorants over an abstract set structure

The part of the bounding argument that does not mention the type theory. `L Θ` is the constructible hierarchy
along the well-order `Θ` (`theta` in `Constructive.Bound.Next`). `Base S B` is what is used of it: membership on a
carrier `S`, and **stages indexed by data**: a type `B` of bounds (in the model, data that denote well-orders in
`Type i`), a closed transitive class `inSt b` of `S` for each bound, and three operations on bounds, none of
which takes a family that is given by a proposition:

* `nxt b` with `pow`: a set whose members lie in the stage of `b` lies in the stage of `nxt b`;
* `sup2 b c` and `supN g` for `g : Nat → B`, a sequence that is a Lean function.

Over it:

* `Dm σ`: the internal majorants of shape `σ`. At the shape `ty` a majorant is a closed transitive class of `S`
  (a stage, or a union of stages that may be unbounded); at an arrow a function.
* `Sk B Γ σ`: codes, the syntax of majorants; `Sk.den` their internal denotation and `Sk.maj` the datum.
* `R_den`: **the datum bounds the internal denotation**. So a closed code of shape `ty` denotes a
  class inside one stage (`G_small`): this is the only place where data enter.
* `G σ n`: `n` is the denotation of a closed code, under the modality. `G_den`: closed under the codes.
* `Bd ρ n x`: the internal majorant `n` bounds the set `x`, by recursion on the refined shape `ρ`; at an arrow it
  quantifies over the majorants in `G` only. `Bd_supN`, `Bd_sup2_l`, `Bd_sup2_r`: if a member of a sequence or of
  a pair bounds `x`, then its supremum bounds `x`.

No statement here has a hypothesis about regularity, and none uses a supremum of bounds over a family that is not
a datum.
-/

set_option linter.concreteInstances false

namespace Constructive

open Constructible Constructible.Modal

open Truth

universe v u

variable [Truth]

/-- **What the majorants use of `L Θ`.** `S` is the carrier, `B` the type of bounds. -/
structure Base (S : Type v) (B : Type u) where
  /-- Membership. -/
  mem : S → S → Prop
  mem_cl : ∀ x y, Closed (mem x y)
  /-- `x` lies in the stage of the bound `b`. -/
  inSt : B → S → Prop
  st_cl : ∀ b x, Closed (inSt b x)
  /-- Stages are transitive. -/
  st_trans : ∀ b x z, inSt b x → mem z x → inSt b z
  /-- The bound of the subsets. -/
  nxt : B → B
  /-- **`pow` for data**: a set whose members lie in the stage of `b` lies in the stage of `nxt b`. -/
  pow : ∀ b x, (∀ z, mem z x → inSt b z) → inSt (nxt b) x
  /-- The supremum of two bounds. -/
  sup2 : B → B → B
  sup2_l : ∀ b c x, inSt b x → inSt (sup2 b c) x
  sup2_r : ∀ b c x, inSt c x → inSt (sup2 b c) x
  /-- The supremum of a sequence of bounds that is a function. -/
  supN : (Nat → B) → B
  supN_le : ∀ (g : Nat → B) k x, inSt (g k) x → inSt (supN g) x
  /-- A bound. -/
  b0 : B
  /-- Pairs, components, application of a set to a set, the two tags of a sum. -/
  pr : S → S → S
  fst : S → S
  snd : S → S
  app : S → S → S
  emp : S
  one : S

attribute [instance] Base.mem_cl Base.st_cl

/-- The shapes of majorants. -/
inductive MSh : Type
  | small : MSh
  | ty : MSh
  | arr : MSh → MSh → MSh
  | prod : MSh → MSh → MSh
  deriving DecidableEq

/-- The refined shapes: the shapes of majorants, with sums and quotients kept apart from products. -/
inductive RSh : Type
  | small : RSh
  | ty : RSh
  | arr : RSh → RSh → RSh
  | prod : RSh → RSh → RSh
  | sum : RSh → RSh → RSh
  | quot : RSh → RSh
  deriving DecidableEq

/-- The shape of the majorants of a refined shape. -/
def RSh.m : RSh → MSh
  | .small => .small
  | .ty => .ty
  | .arr a b => .arr a.m b.m
  | .prod a b => .prod a.m b.m
  | .sum a b => .prod a.m b.m
  | .quot a => a.m

/-- Variables. -/
inductive Var : List MSh → MSh → Type
  | z {Γ : List MSh} {σ : MSh} : Var (σ :: Γ) σ
  | s {Γ : List MSh} {σ τ : MSh} : Var Γ σ → Var (τ :: Γ) σ

/-- Iteration. -/
def itr {α : Sort _} (s : α → α) (z : α) : Nat → α
  | 0 => z
  | k + 1 => s (itr s z k)

variable {S : Type v} {B : Type u}

/-- A closed transitive class of `S`: the internal majorant of a type. It stands for a stage of `L`, or for a
union of stages, which need not lie in the stage of a bound. -/
structure SCls (M : Base S B) : Type v where
  /-- The members. -/
  P : S → Prop
  cl : ∀ x, Closed (P x)
  trans : ∀ x z, P x → M.mem z x → P z

attribute [instance] SCls.cl

variable (M : Base S B)

/-- The stage of a bound. -/
def SCls.base (b : B) : SCls M := ⟨M.inSt b, fun _ => inferInstance, M.st_trans b⟩

/-- The class of the subsets. -/
def SCls.nxt (D : SCls M) : SCls M :=
  ⟨fun x => ∀ z, M.mem z x → D.P z, fun _ => inferInstance, fun _ z hx hz w hw => D.trans z w (hx z hz) hw⟩

/-- The union of two classes. -/
def SCls.sup2 (D E : SCls M) : SCls M :=
  ⟨fun x => J (D.P x ∨ E.P x), fun _ => inferInstance, fun x z hx hz => by
    jcases hx with hx | hx
    · exact ret (Or.inl (D.trans x z hx hz))
    · exact ret (Or.inr (E.trans x z hx hz))⟩

/-- The union of a sequence of classes. -/
def SCls.supN (D : Nat → SCls M) : SCls M :=
  ⟨fun x => J (∃ k, (D k).P x), fun _ => inferInstance, fun x z hx hz => by
    jobtain ⟨k, hk⟩ := hx
    exact ret ⟨k, (D k).trans x z hk hz⟩⟩

/-- The empty class. -/
def SCls.bot : SCls M := ⟨fun _ => J False, fun _ => inferInstance, fun _ _ h _ => h⟩

/-- **The internal majorants.** -/
def Dm : MSh → Type v
  | .small => PUnit
  | .ty => SCls M
  | .arr σ τ => Dm σ → Dm τ
  | .prod σ τ => Dm σ × Dm τ

/-- **The data.** -/
def MV (B : Type u) : MSh → Type u
  | .small => PUnit
  | .ty => B
  | .arr σ τ => MV B σ → MV B τ
  | .prod σ τ => MV B σ × MV B τ

/-- Suprema of internal majorants, pointwise. -/
def dsup2 : (σ : MSh) → Dm M σ → Dm M σ → Dm M σ
  | .small, _, _ => ⟨⟩
  | .ty, D, E => SCls.sup2 M D E
  | .arr _ τ, f, g => fun n => dsup2 τ (f n) (g n)
  | .prod σ τ, p, q => (dsup2 σ p.1 q.1, dsup2 τ p.2 q.2)

def dsupN : (σ : MSh) → (Nat → Dm M σ) → Dm M σ
  | .small, _ => ⟨⟩
  | .ty, D => SCls.supN M D
  | .arr _ τ, f => fun n => dsupN τ fun k => f k n
  | .prod σ τ, p => (dsupN σ fun k => (p k).1, dsupN τ fun k => (p k).2)

def dbot : (σ : MSh) → Dm M σ
  | .small => ⟨⟩
  | .ty => SCls.bot M
  | .arr _ τ => fun _ => dbot τ
  | .prod σ τ => (dbot σ, dbot τ)

/-- Suprema of data, pointwise. -/
def msup2 : (σ : MSh) → MV B σ → MV B σ → MV B σ
  | .small, _, _ => ⟨⟩
  | .ty, b, c => M.sup2 b c
  | .arr _ τ, f, g => fun n => msup2 τ (f n) (g n)
  | .prod σ τ, p, q => (msup2 σ p.1 q.1, msup2 τ p.2 q.2)

def msupN : (σ : MSh) → (Nat → MV B σ) → MV B σ
  | .small, _ => ⟨⟩
  | .ty, g => M.supN g
  | .arr _ τ, f => fun n => msupN τ fun k => f k n
  | .prod σ τ, p => (msupN σ fun k => (p k).1, msupN τ fun k => (p k).2)

def mbot : (σ : MSh) → MV B σ
  | .small => ⟨⟩
  | .ty => M.b0
  | .arr _ τ => fun _ => mbot τ
  | .prod σ τ => (mbot σ, mbot τ)

/-- **Codes**: the syntax of majorants. The leaves that are not syntax are bounds. -/
inductive Sk (B : Type u) : List MSh → MSh → Type u
  | var {Γ : List MSh} {σ : MSh} (x : Var Γ σ) : Sk B Γ σ
  | lam {Γ : List MSh} {σ τ : MSh} (b : Sk B (σ :: Γ) τ) : Sk B Γ (.arr σ τ)
  | app {Γ : List MSh} {σ τ : MSh} (f : Sk B Γ (.arr σ τ)) (a : Sk B Γ σ) : Sk B Γ τ
  /-- Weakening. -/
  | wk {Γ : List MSh} {σ τ : MSh} (c : Sk B Γ τ) : Sk B (σ :: Γ) τ
  /-- The majorant of an element of a small type. -/
  | star {Γ : List MSh} : Sk B Γ .small
  /-- A bound. -/
  | base {Γ : List MSh} (b : B) : Sk B Γ .ty
  /-- The bound of the subsets. -/
  | nxt {Γ : List MSh} (c : Sk B Γ .ty) : Sk B Γ .ty
  /-- The supremum of two. -/
  | sup2 {Γ : List MSh} {σ : MSh} (a b : Sk B Γ σ) : Sk B Γ σ
  /-- The supremum of the iterates. -/
  | iter {Γ : List MSh} {σ : MSh} (z : Sk B Γ σ) (s : Sk B Γ (.arr σ σ)) : Sk B Γ σ
  | pair {Γ : List MSh} {σ τ : MSh} (a : Sk B Γ σ) (b : Sk B Γ τ) : Sk B Γ (.prod σ τ)
  | fst {Γ : List MSh} {σ τ : MSh} (p : Sk B Γ (.prod σ τ)) : Sk B Γ σ
  | snd {Γ : List MSh} {σ τ : MSh} (p : Sk B Γ (.prod σ τ)) : Sk B Γ τ
  /-- The least majorant. -/
  | bot {Γ : List MSh} (σ : MSh) : Sk B Γ σ

/-- Environments of internal majorants and of data. -/
def DEnv (Γ : List MSh) : Type v := ∀ σ, Var Γ σ → Dm M σ

def MEnv (B : Type u) (Γ : List MSh) : Type u := ∀ σ, Var Γ σ → MV B σ

variable {M}

def DEnv.cons {Γ : List MSh} {σ : MSh} (δ : DEnv M Γ) (n : Dm M σ) : DEnv M (σ :: Γ) := fun _ v =>
  match v with
  | .z => n
  | .s v => δ _ v

def DEnv.tail {Γ : List MSh} {σ : MSh} (δ : DEnv M (σ :: Γ)) : DEnv M Γ := fun _ v => δ _ (.s v)

def DEnv.nil : DEnv M [] := fun _ v => nomatch v

def MEnv.cons {Γ : List MSh} {σ : MSh} (μ : MEnv B Γ) (m : MV B σ) : MEnv B (σ :: Γ) := fun _ v =>
  match v with
  | .z => m
  | .s v => μ _ v

def MEnv.tail {Γ : List MSh} {σ : MSh} (μ : MEnv B (σ :: Γ)) : MEnv B Γ := fun _ v => μ _ (.s v)

def MEnv.nil : MEnv B [] := fun _ v => nomatch v

theorem DEnv.cons_tail {Γ : List MSh} {σ : MSh} (δ : DEnv M (σ :: Γ)) : δ.tail.cons (δ _ .z) = δ :=
  funext fun _ => funext fun v => by
    cases v with
    | z => rfl
    | s v => rfl

variable (M)

/-- **The internal denotation of a code.** -/
def Sk.den : {Γ : List MSh} → {σ : MSh} → Sk B Γ σ → DEnv M Γ → Dm M σ
  | _, _, .var x, δ => δ _ x
  | _, _, .lam b, δ => fun n => Sk.den b (δ.cons n)
  | _, _, .app f a, δ => Sk.den f δ (Sk.den a δ)
  | _, _, .wk c, δ => Sk.den c δ.tail
  | _, _, .star, _ => ⟨⟩
  | _, _, .base b, _ => SCls.base M b
  | _, _, .nxt c, δ => SCls.nxt M (Sk.den c δ)
  | _, σ, .sup2 a b, δ => dsup2 M σ (Sk.den a δ) (Sk.den b δ)
  | _, σ, .iter z s, δ => dsupN M σ (itr (Sk.den s δ) (Sk.den z δ))
  | _, _, .pair a b, δ => (Sk.den a δ, Sk.den b δ)
  | _, _, .fst p, δ => (Sk.den p δ).1
  | _, _, .snd p, δ => (Sk.den p δ).2
  | _, _, .bot σ, _ => dbot M σ

/-- **The datum of a code.** -/
def Sk.maj : {Γ : List MSh} → {σ : MSh} → Sk B Γ σ → MEnv B Γ → MV B σ
  | _, _, .var x, μ => μ _ x
  | _, _, .lam b, μ => fun n => Sk.maj b (μ.cons n)
  | _, _, .app f a, μ => Sk.maj f μ (Sk.maj a μ)
  | _, _, .wk c, μ => Sk.maj c μ.tail
  | _, _, .star, _ => ⟨⟩
  | _, _, .base b, _ => b
  | _, _, .nxt c, μ => M.nxt (Sk.maj c μ)
  | _, σ, .sup2 a b, μ => msup2 M σ (Sk.maj a μ) (Sk.maj b μ)
  | _, σ, .iter z s, μ => msupN M σ (itr (Sk.maj s μ) (Sk.maj z μ))
  | _, _, .pair a b, μ => (Sk.maj a μ, Sk.maj b μ)
  | _, _, .fst p, μ => (Sk.maj p μ).1
  | _, _, .snd p, μ => (Sk.maj p μ).2
  | _, _, .bot σ, _ => mbot M σ

/-! ## The datum bounds the internal denotation -/

/-- **A datum bounds an internal majorant**: at `ty`, the class lies in the stage of the bound. -/
def R : (σ : MSh) → MV B σ → Dm M σ → Prop
  | .small, _, _ => True
  | .ty, b, D => ∀ x, D.P x → M.inSt b x
  | .arr σ τ, m, d => ∀ ν n, R σ ν n → R τ (m ν) (d n)
  | .prod σ τ, m, d => R σ m.1 d.1 ∧ R τ m.2 d.2

theorem R_sup2 : ∀ (σ : MSh) {m m' : MV B σ} {d d' : Dm M σ}, R M σ m d → R M σ m' d' →
    R M σ (msup2 M σ m m') (dsup2 M σ d d')
  | .small, _, _, _, _, _, _ => trivial
  | .ty, _, _, _, _, h, h' => fun x hx => by
    have hx : J (_ ∨ _) := hx
    show M.inSt (M.sup2 _ _) x
    jcases hx with hx | hx
    · exact M.sup2_l _ _ x (h x hx)
    · exact M.sup2_r _ _ x (h' x hx)
  | .arr _ τ, _, _, _, _, h, h' => fun ν n hn => R_sup2 τ (h ν n hn) (h' ν n hn)
  | .prod σ τ, _, _, _, _, h, h' => ⟨R_sup2 σ h.1 h'.1, R_sup2 τ h.2 h'.2⟩

theorem R_supN : ∀ (σ : MSh) {m : Nat → MV B σ} {d : Nat → Dm M σ}, (∀ k, R M σ (m k) (d k)) →
    R M σ (msupN M σ m) (dsupN M σ d)
  | .small, _, _, _ => trivial
  | .ty, _, _, h => fun x hx => by
    have hx : J (∃ k, _) := hx
    show M.inSt (M.supN _) x
    jobtain ⟨k, hk⟩ := hx
    exact M.supN_le _ k x (h k x hk)
  | .arr _ τ, _, _, h => fun ν n hn => R_supN τ fun k => h k ν n hn
  | .prod σ τ, _, _, h => ⟨R_supN σ fun k => (h k).1, R_supN τ fun k => (h k).2⟩

theorem R_bot : ∀ σ : MSh, R M σ (mbot M σ) (dbot M σ)
  | .small => trivial
  | .ty => fun x hx => show M.inSt M.b0 x from absurd' hx
  | .arr _ τ => fun _ _ _ => R_bot τ
  | .prod σ τ => ⟨R_bot σ, R_bot τ⟩

theorem R_itr {σ : MSh} {ms : MV B (.arr σ σ)} {mz : MV B σ} {ds : Dm M (.arr σ σ)} {dz : Dm M σ}
    (hs : R M (.arr σ σ) ms ds) (hz : R M σ mz dz) : ∀ k, R M σ (itr ms mz k) (itr ds dz k)
  | 0 => hz
  | k + 1 => hs _ _ (R_itr hs hz k)

/-- **The datum of a code bounds its internal denotation**, in related environments. -/
theorem R_den : ∀ {Γ : List MSh} {σ : MSh} (c : Sk B Γ σ) (μ : MEnv B Γ) (δ : DEnv M Γ),
    (∀ τ (x : Var Γ τ), R M τ (μ τ x) (δ τ x)) → R M σ (c.maj M μ) (c.den M δ)
  | _, _, .var x, _, _, h => h _ x
  | _, _, .lam b, μ, δ, h => fun ν n hn => R_den b (μ.cons ν) (δ.cons n) fun τ x => by
    cases x with
    | z => exact hn
    | s x => exact h τ x
  | _, _, .app f a, μ, δ, h => R_den f μ δ h _ _ (R_den a μ δ h)
  | _, _, .wk c, μ, δ, h => R_den c μ.tail δ.tail fun τ x => h τ (.s x)
  | _, _, .star, _, _, _ => trivial
  | _, _, .base _, _, _, _ => fun _ hx => hx
  | _, _, .nxt c, μ, δ, h => fun x hx => M.pow _ x fun z hz => R_den c μ δ h z (hx z hz)
  | _, σ, .sup2 a b, μ, δ, h => R_sup2 M σ (R_den a μ δ h) (R_den b μ δ h)
  | _, σ, .iter z s, μ, δ, h => R_supN M σ (R_itr M (R_den s μ δ h) (R_den z μ δ h))
  | _, _, .pair a b, μ, δ, h => ⟨R_den a μ δ h, R_den b μ δ h⟩
  | _, _, .fst p, μ, δ, h => (R_den p μ δ h).1
  | _, _, .snd p, μ, δ, h => (R_den p μ δ h).2
  | _, _, .bot σ, _, _, _ => R_bot M σ

/-! ## The majorants that codes denote -/

/-- **`n` is the denotation of a closed code**, under the modality. -/
def G (σ : MSh) (n : Dm M σ) : Prop := J (∃ s : Sk B [] σ, n = s.den M DEnv.nil)

theorem G.app {σ τ : MSh} {f : Dm M (.arr σ τ)} {n : Dm M σ} (hf : G M (.arr σ τ) f) (hn : G M σ n) :
    G M τ (f n) := by
  show J (∃ s : Sk B [] τ, f n = s.den M DEnv.nil)
  have hf : J (∃ s : Sk B [] (.arr σ τ), f = s.den M DEnv.nil) := hf
  have hn : J (∃ s : Sk B [] σ, n = s.den M DEnv.nil) := hn
  jobtain ⟨s, rfl⟩ := hf
  jobtain ⟨r, rfl⟩ := hn
  exact ret ⟨.app s r, rfl⟩

theorem G.closed {σ : MSh} (s : Sk B [] σ) : G M σ (s.den M DEnv.nil) := ret ⟨s, rfl⟩

/-- **A majorant of shape `ty` that a code denotes lies in one stage**, the stage of a bound. -/
theorem G_small {D : SCls M} (h : G M .ty D) : J (∃ b : B, ∀ x, D.P x → M.inSt b x) := by
  have h : J (∃ s : Sk B [] .ty, D = s.den M DEnv.nil) := h
  jobtain ⟨s, rfl⟩ := h
  exact ret ⟨s.maj M MEnv.nil, R_den M s MEnv.nil DEnv.nil fun _ x => nomatch x⟩

/-- **The denotation of a code at majorants that codes denote is one.** -/
theorem G_den : ∀ (Γ : List MSh) {σ : MSh} (c : Sk B Γ σ) (δ : DEnv M Γ),
    (∀ τ (x : Var Γ τ), G M τ (δ τ x)) → G M σ (c.den M δ)
  | [], _, c, δ, _ => by
    have e : δ = DEnv.nil := funext fun _ => funext fun x => nomatch x
    subst e
    exact G.closed M c
  | τ :: Γ, _, c, δ, h => by
    have h1 : G M _ ((Sk.lam c).den M δ.tail (δ τ .z)) :=
      G.app M (G_den Γ (.lam c) δ.tail fun σ' x => h σ' (.s x)) (h τ .z)
    have h2 : (Sk.lam c).den M δ.tail (δ τ .z) = c.den M δ := congrArg (c.den M) δ.cons_tail
    exact h2 ▸ h1

/-! ## An internal majorant bounds a set -/

/-- `y` is in the domain of the function `f`. -/
def Dom (f y : S) : Prop := J (∃ z, M.mem (M.pr y z) f)

/-- **The internal majorant `n` bounds the set `x`**, by recursion on the refined shape. At an arrow the
majorants of the argument are those that codes denote. -/
def Bd : (ρ : RSh) → Dm M ρ.m → S → Prop
  | .small, _, _ => True
  | .ty, D, x => D.P x
  | .arr a b, m, f => ∀ n, G M a.m n → ∀ y, Dom M f y → Bd a n y → Bd b (m n) (M.app f y)
  | .prod a b, m, x => Bd a m.1 (M.fst x) ∧ Bd b m.2 (M.snd x)
  | .sum a b, m, x => (∀ y, x = M.pr M.emp y → Bd a m.1 y) ∧ (∀ y, x = M.pr M.one y → Bd b m.2 y)
  | .quot a, m, x => J (∃ y, M.mem y x ∧ Bd a m y)

theorem Bd.cl : ∀ (ρ : RSh) (n : Dm M ρ.m) (x : S), Closed (Bd M ρ n x)
  | .small, _, _ => inferInstanceAs (Closed True)
  | .ty, D, x => D.cl x
  | .arr a b, m, f =>
    have : ∀ n y, Closed (Bd M b (m n) (M.app f y)) := fun _ _ => Bd.cl b _ _
    inferInstanceAs (Closed (∀ n, G M a.m n → ∀ y, Dom M f y → Bd M a n y → Bd M b (m n) (M.app f y)))
  | .prod a b, m, x =>
    have := Bd.cl a m.1 (M.fst x)
    have := Bd.cl b m.2 (M.snd x)
    inferInstanceAs (Closed (_ ∧ _))
  | .sum a b, m, x =>
    have : ∀ y, Closed (Bd M a m.1 y) := fun _ => Bd.cl a _ _
    have : ∀ y, Closed (Bd M b m.2 y) := fun _ => Bd.cl b _ _
    inferInstanceAs (Closed ((∀ y, x = M.pr M.emp y → Bd M a m.1 y) ∧ (∀ y, x = M.pr M.one y → Bd M b m.2 y)))
  | .quot _, _, _ => inferInstanceAs (Closed (J _))

instance (ρ : RSh) (n : Dm M ρ.m) (x : S) : Closed (Bd M ρ n x) := Bd.cl M ρ n x

/-- **Bounding passes to suprema**: if a member of a sequence of majorants bounds `x`, the supremum bounds `x`. -/
theorem Bd_supN : ∀ (ρ : RSh) (g : Nat → Dm M ρ.m) (k : Nat) (x : S), Bd M ρ (g k) x → Bd M ρ (dsupN M ρ.m g) x
  | .small, _, _, _, _ => trivial
  | .ty, _, k, _, h => ret ⟨k, h⟩
  | .arr a b, g, k, f, h => fun n hn y hy hb => Bd_supN b (fun k => g k n) k _ (h n hn y hy hb)
  | .prod a b, g, k, x, h => ⟨Bd_supN a (fun k => (g k).1) k _ h.1, Bd_supN b (fun k => (g k).2) k _ h.2⟩
  | .sum a b, g, k, x, h => ⟨fun y e => Bd_supN a (fun k => (g k).1) k _ (h.1 y e),
      fun y e => Bd_supN b (fun k => (g k).2) k _ (h.2 y e)⟩
  | .quot a, g, k, x, h => by
    have h : J (∃ y, M.mem y x ∧ Bd M a (g k) y) := h
    show J (∃ y, M.mem y x ∧ Bd M a (dsupN M a.m g) y)
    jobtain ⟨y, hy, hb⟩ := h
    exact ret ⟨y, hy, Bd_supN a g k y hb⟩

theorem Bd_sup2_l : ∀ (ρ : RSh) (m m' : Dm M ρ.m) (x : S), Bd M ρ m x → Bd M ρ (dsup2 M ρ.m m m') x
  | .small, _, _, _, _ => trivial
  | .ty, _, _, _, h => ret (Or.inl h)
  | .arr a b, m, m', f, h => fun n hn y hy hb => Bd_sup2_l b (m n) (m' n) _ (h n hn y hy hb)
  | .prod a b, m, m', x, h => ⟨Bd_sup2_l a m.1 m'.1 _ h.1, Bd_sup2_l b m.2 m'.2 _ h.2⟩
  | .sum a b, m, m', x, h => ⟨fun y e => Bd_sup2_l a m.1 m'.1 _ (h.1 y e),
      fun y e => Bd_sup2_l b m.2 m'.2 _ (h.2 y e)⟩
  | .quot a, m, m', x, h => by
    have h : J (∃ y, M.mem y x ∧ Bd M a m y) := h
    show J (∃ y, M.mem y x ∧ Bd M a (dsup2 M a.m m m') y)
    jobtain ⟨y, hy, hb⟩ := h
    exact ret ⟨y, hy, Bd_sup2_l a m m' y hb⟩

theorem Bd_sup2_r : ∀ (ρ : RSh) (m m' : Dm M ρ.m) (x : S), Bd M ρ m' x → Bd M ρ (dsup2 M ρ.m m m') x
  | .small, _, _, _, _ => trivial
  | .ty, _, _, _, h => ret (Or.inr h)
  | .arr a b, m, m', f, h => fun n hn y hy hb => Bd_sup2_r b (m n) (m' n) _ (h n hn y hy hb)
  | .prod a b, m, m', x, h => ⟨Bd_sup2_r a m.1 m'.1 _ h.1, Bd_sup2_r b m.2 m'.2 _ h.2⟩
  | .sum a b, m, m', x, h => ⟨fun y e => Bd_sup2_r a m.1 m'.1 _ (h.1 y e),
      fun y e => Bd_sup2_r b m.2 m'.2 _ (h.2 y e)⟩
  | .quot a, m, m', x, h => by
    have h : J (∃ y, M.mem y x ∧ Bd M a m' y) := h
    show J (∃ y, M.mem y x ∧ Bd M a (dsup2 M a.m m m') y)
    jobtain ⟨y, hy, hb⟩ := h
    exact ret ⟨y, hy, Bd_sup2_r a m m' y hb⟩

/-- **The members of a type of the refined shape `ρ`**: the sets that a code bounds, under the modality. -/
def P (ρ : RSh) (x : S) : Prop := J (∃ n, G M ρ.m n ∧ Bd M ρ n x)

/-- A member of shape `ty` lies in the stage of a bound, under the modality. The converse is `P_of_inSt`. -/
theorem P_ty {x : S} (h : P M .ty x) : J (∃ b : B, M.inSt b x) := by
  have h : J (∃ D : SCls M, G M .ty D ∧ D.P x) := h
  jobtain ⟨D, hD, hx⟩ := h
  jobtain ⟨b, hb⟩ := G_small M hD
  exact ret ⟨b, hb x hx⟩

theorem P_of_inSt {b : B} {x : S} (h : M.inSt b x) : P M .ty x :=
  ret ⟨SCls.base M b, G.closed M (.base b), h⟩

/-- Every set is a member at the shape `small`. -/
theorem P_small (x : S) : P M .small x := ret ⟨⟨⟩, G.closed M .star, trivial⟩

end Constructive
