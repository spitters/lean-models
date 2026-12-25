/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructible.Imports

/-!
# A type theory with annotated terms

A core of Lean's type theory whose terms carry the levels and types that Lean's terms leave implicit
(fully annotated syntax, as in T. Streicher, *Semantics of Type Theory*, 1991).

* `Tm n`: terms with `n` free variables: variables, sorts `Sort l` (`l = 0` is `Prop`), `Π`, `λ` and
  application carrying the levels and the types of the domain and of the codomain, `let`, the natural numbers
  with their recursor (`Nat.rec`), equality (`Eq`, `Eq.refl`, `Eq.rec`), `Σ`, quotients (`Quot`, `Quot.mk`,
  `Quot.sound`, `Quot.lift`, `Quot.ind`), binary sums of two types of one level `≥ 1` (`sum`, `inl`, `inr`, the
  case analysis `sumRec`) and the unit type of every level `≥ 1` (`unit`, `star`, with η), so that finite
  enumerations are iterated sums of unit types.
* `Der Γ e₁ e₂ t`: the judgement `Γ ⊢ e₁ ≡ e₂ : t`, with values in `Type`. Typing is the case `e₁ = e₂`. The rules:
  variables, symmetry, transitivity, conversion, congruence for every former, β, `let`, η for `Π`, `Σ` and the unit
  type, definitional proof irrelevance, the computation rules of the recursors, `Quot.sound`, the replacement of
  annotations by equal ones (`appAnn`, `lamAnn`, `sumRecAnn`), and the coherence
  rules `annCoh`, `annCohSig`, `annCohQ`: terms with the same skeleton (`Tm.skel`, `Tm.skelSig`, `Tm.skelQ`), that is,
  equal up to annotations, are equal. Weakening, instantiation, substitution and the conversion of the type of the
  innermost variable are rules. The rules of sums and of the unit type, except the change of annotations, have the premise
  `1 ≤ l`; what goes wrong without it is in `Constructive/TypeTheory/LevelZero.lean`.
* `Der.Bounded N`: the levels of the derivation are below `N`, in the numbering in which `Sort l` counts as
  `l + 2`; it is decidable (`Der.decBounded`). `Der.Bounded 5` allows
  the sorts `Sort 0`, `Sort 1`, `Sort 2`.
* `numeral`, `propextTy`: the numerals and the type of `propext`.

The rules follow the definitional equality of M. Carneiro, *The Type Theory of Lean* (2019). The names and
the premises of many of them follow the judgement `Defeq` of Metalean (Copyright (c) 2026 Jeremy Chen, Apache License
2.0).
-/

set_option autoImplicit false

namespace TypeTheory

universe u

/-- The first element of `Fin (n + 1)`. -/
def fz {n : Nat} : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- Case analysis on `Fin (n + 1)`, by pattern matching. -/
def fcases {n : Nat} {α : Fin (n + 1) → Sort u} (z : α fz) (s : ∀ i : Fin n, α i.succ) :
    ∀ i, α i
  | ⟨0, _⟩ => z
  | ⟨k + 1, h⟩ => s ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- The level of a `Π`-type: `imax l₁ 0 = 0` (a product of propositions is a proposition), and
`imax l₁ l₂ = max l₁ l₂` for `l₂ ≠ 0`. -/
def imax (l₁ l₂ : Nat) : Nat := if l₂ = 0 then 0 else Nat.max l₁ l₂

/-! ## Syntax -/

/-- Terms of the level-annotated core with `n` free variables (de Bruijn indices, `0` the
innermost). -/
inductive Tm : Nat → Type
  | var {n : Nat} (i : Fin n) : Tm n
  | sort {n : Nat} (l : Nat) : Tm n
  | pi {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) : Tm n
  | lam {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) (b : Tm (n + 1)) : Tm n
  | app {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) (f a : Tm n) : Tm n
  /-- The natural numbers. -/
  | nat {n : Nat} : Tm n
  | zero {n : Nat} : Tm n
  | succ {n : Nat} (e : Tm n) : Tm n
  /-- The recursor of the natural numbers, into the motive `C` of level `l`, with the minor
  premises `z` and `s` (`s` in the context of the predecessor and the induction hypothesis). -/
  | natRec {n : Nat} (l : Nat) (C : Tm (n + 1)) (z : Tm n) (s : Tm (n + 2)) (e : Tm n) : Tm n
  /-- A local definition `let x : A := v; b`. -/
  | letE {n : Nat} (A v : Tm n) (b : Tm (n + 1)) : Tm n
  /-- Equality `@Eq A a b`, for `A : Sort l`. -/
  | eq {n : Nat} (l : Nat) (A a b : Tm n) : Tm n
  /-- `@Eq.refl A a`. -/
  | refl {n : Nat} (l : Nat) (A a : Tm n) : Tm n
  /-- `@Eq.rec A a C r b p`, for `A : Sort l₁` and the motive `C` (in the context of `b` and of a
  proof of `a = b`) into `Sort l`. -/
  | eqRec {n : Nat} (l₁ l : Nat) (A a : Tm n) (C : Tm (n + 2)) (r b p : Tm n) : Tm n
  /-- `Σ` (`PSigma`), its pairs and projections. -/
  | sig {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) : Tm n
  | pair {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) (a b : Tm n) : Tm n
  | fst {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) (p : Tm n) : Tm n
  | snd {n : Nat} (l₁ l₂ : Nat) (A : Tm n) (B : Tm (n + 1)) (p : Tm n) : Tm n
  /-- The quotient `@Quot A r` (`A : Sort l`), the class `Quot.mk r a`, and `Quot.sound` for a
  proof `p` of `r a b`. -/
  | quot {n : Nat} (l : Nat) (A r : Tm n) : Tm n
  | quotMk {n : Nat} (l : Nat) (A r a : Tm n) : Tm n
  | quotSound {n : Nat} (l : Nat) (A r a b p : Tm n) : Tm n
  /-- `@Quot.lift A r B f h q` (`A : Sort l`, `B : Sort l₂`), for a proof `h` that `f`
  respects `r`. -/
  | quotLift {n : Nat} (l l₂ : Nat) (A r B f h q : Tm n) : Tm n
  /-- `@Quot.ind A r β h q` for a motive `β : Quot r → Prop` and `h : ∀ a, β (Quot.mk r a)`. -/
  | quotInd {n : Nat} (l : Nat) (A r : Tm n) (β : Tm (n + 1)) (h q : Tm n) : Tm n
  /-- The sum `A ⊕ B` of two types of `Sort l` (`1 ≤ l`), its injections, and the case analysis
`sumRec` into the motive `C` of level `l'` with the branches `c₁` (in the context of `a : A`) and
`c₂` (in the context of `b : B`). -/
  | sum {n : Nat} (l : Nat) (A B : Tm n) : Tm n
  | inl {n : Nat} (l : Nat) (A B a : Tm n) : Tm n
  | inr {n : Nat} (l : Nat) (A B b : Tm n) : Tm n
  | sumRec {n : Nat} (l l' : Nat) (A B : Tm n) (C c₁ c₂ : Tm (n + 1)) (e : Tm n) : Tm n
  /-- The unit type `PUnit` of `Sort l` (`1 ≤ l`) and its element. -/
  | unit {n : Nat} (l : Nat) : Tm n
  | star {n : Nat} (l : Nat) : Tm n

namespace Tm

/-- The lift of a renaming under a binder. -/
def liftR {n m : Nat} (r : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  fcases fz (fun i => (r i).succ)

/-- Renaming. -/
def ren : {n m : Nat} → (Fin n → Fin m) → Tm n → Tm m
  | _, _, r, .var i => .var (r i)
  | _, _, _, .sort l => .sort l
  | _, _, r, .pi l₁ l₂ A B => .pi l₁ l₂ (ren r A) (ren (liftR r) B)
  | _, _, r, .lam l₁ l₂ A B b => .lam l₁ l₂ (ren r A) (ren (liftR r) B) (ren (liftR r) b)
  | _, _, r, .app l₁ l₂ A B f a => .app l₁ l₂ (ren r A) (ren (liftR r) B) (ren r f) (ren r a)
  | _, _, _, .nat => .nat
  | _, _, _, .zero => .zero
  | _, _, r, .succ e => .succ (ren r e)
  | _, _, r, .natRec l C z s e =>
    .natRec l (ren (liftR r) C) (ren r z) (ren (liftR (liftR r)) s) (ren r e)
  | _, _, r, .letE A v b => .letE (ren r A) (ren r v) (ren (liftR r) b)
  | _, _, r, .eq l A a b => .eq l (ren r A) (ren r a) (ren r b)
  | _, _, r, .refl l A a => .refl l (ren r A) (ren r a)
  | _, _, r, .eqRec l₁ l A a C x b p =>
    .eqRec l₁ l (ren r A) (ren r a) (ren (liftR (liftR r)) C) (ren r x) (ren r b) (ren r p)
  | _, _, r, .sig l₁ l₂ A B => .sig l₁ l₂ (ren r A) (ren (liftR r) B)
  | _, _, r, .pair l₁ l₂ A B a b => .pair l₁ l₂ (ren r A) (ren (liftR r) B) (ren r a) (ren r b)
  | _, _, r, .fst l₁ l₂ A B p => .fst l₁ l₂ (ren r A) (ren (liftR r) B) (ren r p)
  | _, _, r, .snd l₁ l₂ A B p => .snd l₁ l₂ (ren r A) (ren (liftR r) B) (ren r p)
  | _, _, r, .quot l A q => .quot l (ren r A) (ren r q)
  | _, _, r, .quotMk l A q a => .quotMk l (ren r A) (ren r q) (ren r a)
  | _, _, r, .quotSound l A q a b p =>
    .quotSound l (ren r A) (ren r q) (ren r a) (ren r b) (ren r p)
  | _, _, r, .quotLift l l₂ A q B f h e =>
    .quotLift l l₂ (ren r A) (ren r q) (ren r B) (ren r f) (ren r h) (ren r e)
  | _, _, r, .quotInd l A q β h e =>
    .quotInd l (ren r A) (ren r q) (ren (liftR r) β) (ren r h) (ren r e)
  | _, _, r, .sum l A B => .sum l (ren r A) (ren r B)
  | _, _, r, .inl l A B a => .inl l (ren r A) (ren r B) (ren r a)
  | _, _, r, .inr l A B b => .inr l (ren r A) (ren r B) (ren r b)
  | _, _, r, .sumRec l l' A B C c₁ c₂ e =>
    .sumRec l l' (ren r A) (ren r B) (ren (liftR r) C) (ren (liftR r) c₁) (ren (liftR r) c₂)
      (ren r e)
  | _, _, _, .unit l => .unit l
  | _, _, _, .star l => .star l

/-- Weakening by one variable. -/
abbrev wk {n : Nat} (e : Tm n) : Tm (n + 1) := ren Fin.succ e

/-- The lift of a substitution under a binder. -/
def liftS {n m : Nat} (σ : Fin n → Tm m) : Fin (n + 1) → Tm (m + 1) :=
  fcases (.var fz) (fun i => wk (σ i))

/-- Substitution. -/
def subst : {n m : Nat} → (Fin n → Tm m) → Tm n → Tm m
  | _, _, σ, .var i => σ i
  | _, _, _, .sort l => .sort l
  | _, _, σ, .pi l₁ l₂ A B => .pi l₁ l₂ (subst σ A) (subst (liftS σ) B)
  | _, _, σ, .lam l₁ l₂ A B b => .lam l₁ l₂ (subst σ A) (subst (liftS σ) B) (subst (liftS σ) b)
  | _, _, σ, .app l₁ l₂ A B f a =>
    .app l₁ l₂ (subst σ A) (subst (liftS σ) B) (subst σ f) (subst σ a)
  | _, _, _, .nat => .nat
  | _, _, _, .zero => .zero
  | _, _, σ, .succ e => .succ (subst σ e)
  | _, _, σ, .natRec l C z s e =>
    .natRec l (subst (liftS σ) C) (subst σ z) (subst (liftS (liftS σ)) s) (subst σ e)
  | _, _, σ, .letE A v b => .letE (subst σ A) (subst σ v) (subst (liftS σ) b)
  | _, _, σ, .eq l A a b => .eq l (subst σ A) (subst σ a) (subst σ b)
  | _, _, σ, .refl l A a => .refl l (subst σ A) (subst σ a)
  | _, _, σ, .eqRec l₁ l A a C x b p =>
    .eqRec l₁ l (subst σ A) (subst σ a) (subst (liftS (liftS σ)) C) (subst σ x) (subst σ b)
      (subst σ p)
  | _, _, σ, .sig l₁ l₂ A B => .sig l₁ l₂ (subst σ A) (subst (liftS σ) B)
  | _, _, σ, .pair l₁ l₂ A B a b =>
    .pair l₁ l₂ (subst σ A) (subst (liftS σ) B) (subst σ a) (subst σ b)
  | _, _, σ, .fst l₁ l₂ A B p => .fst l₁ l₂ (subst σ A) (subst (liftS σ) B) (subst σ p)
  | _, _, σ, .snd l₁ l₂ A B p => .snd l₁ l₂ (subst σ A) (subst (liftS σ) B) (subst σ p)
  | _, _, σ, .quot l A q => .quot l (subst σ A) (subst σ q)
  | _, _, σ, .quotMk l A q a => .quotMk l (subst σ A) (subst σ q) (subst σ a)
  | _, _, σ, .quotSound l A q a b p =>
    .quotSound l (subst σ A) (subst σ q) (subst σ a) (subst σ b) (subst σ p)
  | _, _, σ, .quotLift l l₂ A q B f h e =>
    .quotLift l l₂ (subst σ A) (subst σ q) (subst σ B) (subst σ f) (subst σ h) (subst σ e)
  | _, _, σ, .quotInd l A q β h e =>
    .quotInd l (subst σ A) (subst σ q) (subst (liftS σ) β) (subst σ h) (subst σ e)
  | _, _, σ, .sum l A B => .sum l (subst σ A) (subst σ B)
  | _, _, σ, .inl l A B a => .inl l (subst σ A) (subst σ B) (subst σ a)
  | _, _, σ, .inr l A B b => .inr l (subst σ A) (subst σ B) (subst σ b)
  | _, _, σ, .sumRec l l' A B C c₁ c₂ e =>
    .sumRec l l' (subst σ A) (subst σ B) (subst (liftS σ) C) (subst (liftS σ) c₁)
      (subst (liftS σ) c₂) (subst σ e)
  | _, _, _, .unit l => .unit l
  | _, _, _, .star l => .star l

/-- Instantiation of the innermost variable. -/
abbrev inst {n : Nat} (e : Tm (n + 1)) (a : Tm n) : Tm n := subst (fcases a .var) e

/-- The type of relations on `A : Sort l`, `A → A → Prop`. -/
abbrev relTy {n : Nat} (l : Nat) (A : Tm n) : Tm n := .pi l (TypeTheory.imax l 1) A (.pi l 1 A.wk (.sort 0))

/-- Instantiation of the two innermost variables (`b` for the innermost). -/
abbrev inst2 {n : Nat} (e : Tm (n + 2)) (a b : Tm n) : Tm n := subst (fcases b (fcases a .var)) e

/-- The motive at the successor of the predecessor, in the context of the predecessor and the
induction hypothesis. -/
abbrev instSucc {n : Nat} (C : Tm (n + 1)) : Tm (n + 2) :=
  subst (fcases (.succ (.var (Fin.succ fz))) (fun i => .var i.succ.succ)) C

/-- The proposition `r a b`, for `r : A → A → Prop`, with the annotations of application. -/
abbrev relApp {n : Nat} (l : Nat) (A r a b : Tm n) : Tm n :=
  .app l 1 (A.wk.inst a) (.sort 0) (.app l (TypeTheory.imax l 1) A (.pi l 1 A.wk (.sort 0)) r a) b

/-- The type of the hypothesis of `Quot.lift` (`f : A → B` respects `r`):
`∀ a b : A, r a b → f a = f b`. -/
abbrev respTy {n : Nat} (l l₂ : Nat) (A r B f : Tm n) : Tm n :=
  .pi l 0 A (.pi l 0 A.wk (.pi 0 0 (relApp l A.wk.wk r.wk.wk (.var (Fin.succ fz)) (.var fz))
    (.eq l₂ B.wk.wk.wk
      (.app l l₂ A.wk.wk.wk B.wk.wk.wk.wk f.wk.wk.wk (.var (Fin.succ (Fin.succ fz))))
      (.app l l₂ A.wk.wk.wk B.wk.wk.wk.wk f.wk.wk.wk (.var (Fin.succ fz))))))

/-- A motive over `Quot r` at the class of the variable: `β (Quot.mk r a)` in the context of
`a : A`. -/
abbrev instMk {n : Nat} (l : Nat) (A r : Tm n) (β : Tm (n + 1)) : Tm (n + 1) :=
  subst (fcases (.quotMk l A.wk r.wk (.var fz)) (fun i => .var i.succ)) β

/-- A motive over `A ⊕ B` at the left injection of the variable, in the context of `a : A`. -/
abbrev instInl {n : Nat} (l : Nat) (A B : Tm n) (C : Tm (n + 1)) : Tm (n + 1) :=
  subst (fcases (.inl l A.wk B.wk (.var fz)) (fun i => .var i.succ)) C

/-- A motive over `A ⊕ B` at the right injection of the variable, in the context of `b : B`. -/
abbrev instInr {n : Nat} (l : Nat) (A B : Tm n) (C : Tm (n + 1)) : Tm (n + 1) :=
  subst (fcases (.inr l A.wk B.wk (.var fz)) (fun i => .var i.succ)) C

end Tm

/-- Contexts: a type for each variable, in the context of the variables before it. -/
inductive Ctx : Nat → Type
  | nil : Ctx 0
  | snoc {n : Nat} (Γ : Ctx n) (A : Tm n) : Ctx (n + 1)

/-- The type of a variable, weakened to the whole context. -/
def Ctx.get : {n : Nat} → Ctx n → Fin n → Tm n
  | _, .snoc _ A, ⟨0, _⟩ => A.wk
  | _, .snoc Γ _, ⟨i + 1, h⟩ => (Γ.get ⟨i, Nat.lt_of_succ_lt_succ h⟩).wk

theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **Pure terms**: built from variables, sorts, `Π`, `λ`, application, `let`, the natural numbers
with their recursor, equality with its recursor, sums and the unit type only (the images of
Lean's terms over `Nat`, `Eq` and enumerations). Nothing is asked of the type and the left side written on
`Eq.rec`. -/
def Tm.pure : {n : Nat} → Tm n → Bool
  | _, .var _ => true
  | _, .sort _ => true
  | _, .pi _ _ A B => A.pure && B.pure
  | _, .lam _ _ A B b => A.pure && B.pure && b.pure
  | _, .app _ _ A B f a => A.pure && B.pure && f.pure && a.pure
  | _, .letE A v b => A.pure && v.pure && b.pure
  | _, .nat => true
  | _, .zero => true
  | _, .succ e => e.pure
  | _, .natRec _ C z s e => C.pure && z.pure && s.pure && e.pure
  | _, .eq _ A a b => A.pure && a.pure && b.pure
  | _, .refl _ A a => A.pure && a.pure
  | _, .eqRec _ _ _ _ C r b p => C.pure && r.pure && b.pure && p.pure
  | _, .sig _ _ _ _ => false
  | _, .pair _ _ _ _ _ _ => false
  | _, .fst _ _ _ _ _ => false
  | _, .snd _ _ _ _ _ => false
  | _, .quot _ _ _ => false
  | _, .quotMk _ _ _ _ => false
  | _, .quotSound _ _ _ _ _ _ => false
  | _, .quotLift _ _ _ _ _ _ _ _ => false
  | _, .quotInd _ _ _ _ _ _ => false
  | _, .sum _ A B => A.pure && B.pure
  | _, .inl _ A B a => A.pure && B.pure && a.pure
  | _, .inr _ A B b => A.pure && B.pure && b.pure
  | _, .sumRec _ _ A B C c₁ c₂ e => A.pure && B.pure && C.pure && c₁.pure && c₂.pure && e.pure
  | _, .unit _ => true
  | _, .star _ => true

/-- **The skeleton of a term**: the type annotations that Lean's terms do not have
(domain and codomain of an application, codomain of a `λ`) and the type and left side written on
`Eq.rec` replaced by `Sort 0`; the levels are kept. Two annotations of one raw term with the same levels have the
same skeleton. `Σ`, its pairs and projections, and the quotient formers are left unchanged. -/
def Tm.skel : {n : Nat} → Tm n → Tm n
  | _, .var i => .var i
  | _, .sort l => .sort l
  | _, .pi l₁ l₂ A B => .pi l₁ l₂ A.skel B.skel
  | _, .lam l₁ l₂ A _ b => .lam l₁ l₂ A.skel (.sort 0) b.skel
  | _, .app l₁ l₂ _ _ f a => .app l₁ l₂ (.sort 0) (.sort 0) f.skel a.skel
  | _, .letE A v b => .letE A.skel v.skel b.skel
  | _, .nat => .nat
  | _, .zero => .zero
  | _, .succ e => .succ e.skel
  | _, .natRec l C z s e => .natRec l C.skel z.skel s.skel e.skel
  | _, .eq l A a b => .eq l A.skel a.skel b.skel
  | _, .refl l A a => .refl l A.skel a.skel
  | _, .eqRec l₁ l _ _ C r b p => .eqRec l₁ l (.sort 0) (.sort 0) C.skel r.skel b.skel p.skel
  | _, e@(.sig _ _ _ _) => e
  | _, e@(.pair _ _ _ _ _ _) => e
  | _, e@(.fst _ _ _ _ _) => e
  | _, e@(.snd _ _ _ _ _) => e
  | _, e@(.quot _ _ _) => e
  | _, e@(.quotMk _ _ _ _) => e
  | _, e@(.quotSound _ _ _ _ _ _) => e
  | _, e@(.quotLift _ _ _ _ _ _ _ _) => e
  | _, e@(.quotInd _ _ _ _ _ _) => e
  | _, .sum l A B => .sum l A.skel B.skel
  | _, .inl l A B a => .inl l A.skel B.skel a.skel
  | _, .inr l A B b => .inr l A.skel B.skel b.skel
  | _, .sumRec l l' A B C c₁ c₂ e => .sumRec l l' A.skel B.skel C.skel c₁.skel c₂.skel e.skel
  | _, .unit l => .unit l
  | _, .star l => .star l

/-- **Pure terms with `Σ`**: `Tm.pure` together with `Σ`, its pairs and its projections. -/
def Tm.pureSig : {n : Nat} → Tm n → Bool
  | _, .var _ => true
  | _, .sort _ => true
  | _, .pi _ _ A B => A.pureSig && B.pureSig
  | _, .lam _ _ A B b => A.pureSig && B.pureSig && b.pureSig
  | _, .app _ _ A B f a => A.pureSig && B.pureSig && f.pureSig && a.pureSig
  | _, .letE A v b => A.pureSig && v.pureSig && b.pureSig
  | _, .nat => true
  | _, .zero => true
  | _, .succ e => e.pureSig
  | _, .natRec _ C z s e => C.pureSig && z.pureSig && s.pureSig && e.pureSig
  | _, .eq _ A a b => A.pureSig && a.pureSig && b.pureSig
  | _, .refl _ A a => A.pureSig && a.pureSig
  | _, .eqRec _ _ _ _ C r b p => C.pureSig && r.pureSig && b.pureSig && p.pureSig
  | _, .sig _ _ A B => A.pureSig && B.pureSig
  | _, .pair _ _ A B a b => A.pureSig && B.pureSig && a.pureSig && b.pureSig
  | _, .fst _ _ A B p => A.pureSig && B.pureSig && p.pureSig
  | _, .snd _ _ A B p => A.pureSig && B.pureSig && p.pureSig
  | _, .quot _ _ _ => false
  | _, .quotMk _ _ _ _ => false
  | _, .quotSound _ _ _ _ _ _ => false
  | _, .quotLift _ _ _ _ _ _ _ _ => false
  | _, .quotInd _ _ _ _ _ _ => false
  | _, .sum _ A B => A.pureSig && B.pureSig
  | _, .inl _ A B a => A.pureSig && B.pureSig && a.pureSig
  | _, .inr _ A B b => A.pureSig && B.pureSig && b.pureSig
  | _, .sumRec _ _ A B C c₁ c₂ e =>
    A.pureSig && B.pureSig && C.pureSig && c₁.pureSig && c₂.pureSig && e.pureSig
  | _, .unit _ => true
  | _, .star _ => true

/-- **The skeleton with `Σ`**: `Tm.skel`, recursing into `Σ`, its pairs and its projections. -/
def Tm.skelSig : {n : Nat} → Tm n → Tm n
  | _, .var i => .var i
  | _, .sort l => .sort l
  | _, .pi l₁ l₂ A B => .pi l₁ l₂ A.skelSig B.skelSig
  | _, .lam l₁ l₂ A _ b => .lam l₁ l₂ A.skelSig (.sort 0) b.skelSig
  | _, .app l₁ l₂ _ _ f a => .app l₁ l₂ (.sort 0) (.sort 0) f.skelSig a.skelSig
  | _, .letE A v b => .letE A.skelSig v.skelSig b.skelSig
  | _, .nat => .nat
  | _, .zero => .zero
  | _, .succ e => .succ e.skelSig
  | _, .natRec l C z s e => .natRec l C.skelSig z.skelSig s.skelSig e.skelSig
  | _, .eq l A a b => .eq l A.skelSig a.skelSig b.skelSig
  | _, .refl l A a => .refl l A.skelSig a.skelSig
  | _, .eqRec l₁ l _ _ C r b p =>
    .eqRec l₁ l (.sort 0) (.sort 0) C.skelSig r.skelSig b.skelSig p.skelSig
  | _, .sig l₁ l₂ A B => .sig l₁ l₂ A.skelSig B.skelSig
  | _, .pair l₁ l₂ A B a b =>
    .pair l₁ l₂ A.skelSig B.skelSig a.skelSig b.skelSig
  | _, .fst l₁ l₂ A B p => .fst l₁ l₂ A.skelSig B.skelSig p.skelSig
  | _, .snd l₁ l₂ A B p => .snd l₁ l₂ A.skelSig B.skelSig p.skelSig
  | _, e@(.quot _ _ _) => e
  | _, e@(.quotMk _ _ _ _) => e
  | _, e@(.quotSound _ _ _ _ _ _) => e
  | _, e@(.quotLift _ _ _ _ _ _ _ _) => e
  | _, e@(.quotInd _ _ _ _ _ _) => e
  | _, .sum l A B => .sum l A.skelSig B.skelSig
  | _, .inl l A B a => .inl l A.skelSig B.skelSig a.skelSig
  | _, .inr l A B b => .inr l A.skelSig B.skelSig b.skelSig
  | _, .sumRec l l' A B C c₁ c₂ e =>
    .sumRec l l' A.skelSig B.skelSig C.skelSig c₁.skelSig c₂.skelSig e.skelSig
  | _, .unit l => .unit l
  | _, .star l => .star l

/-- **Pure terms with `Σ` and quotients**: `Tm.pureSig` together with the quotient formers. -/
def Tm.pureQ : {n : Nat} → Tm n → Bool
  | _, .var _ => true
  | _, .sort _ => true
  | _, .pi _ _ A B => A.pureQ && B.pureQ
  | _, .lam _ _ A B b => A.pureQ && B.pureQ && b.pureQ
  | _, .app _ _ A B f a => A.pureQ && B.pureQ && f.pureQ && a.pureQ
  | _, .letE A v b => A.pureQ && v.pureQ && b.pureQ
  | _, .nat => true
  | _, .zero => true
  | _, .succ e => e.pureQ
  | _, .natRec _ C z s e => C.pureQ && z.pureQ && s.pureQ && e.pureQ
  | _, .eq _ A a b => A.pureQ && a.pureQ && b.pureQ
  | _, .refl _ A a => A.pureQ && a.pureQ
  | _, .eqRec _ _ _ _ C r b p => C.pureQ && r.pureQ && b.pureQ && p.pureQ
  | _, .sig _ _ A B => A.pureQ && B.pureQ
  | _, .pair _ _ A B a b => A.pureQ && B.pureQ && a.pureQ && b.pureQ
  | _, .fst _ _ A B p => A.pureQ && B.pureQ && p.pureQ
  | _, .snd _ _ A B p => A.pureQ && B.pureQ && p.pureQ
  | _, .quot _ A r => A.pureQ && r.pureQ
  | _, .quotMk _ A r a => A.pureQ && r.pureQ && a.pureQ
  | _, .quotSound _ A r a b p => A.pureQ && r.pureQ && a.pureQ && b.pureQ && p.pureQ
  | _, .quotLift _ _ A r B f h q =>
    A.pureQ && r.pureQ && B.pureQ && f.pureQ && h.pureQ && q.pureQ
  | _, .quotInd _ A r β h q => A.pureQ && r.pureQ && β.pureQ && h.pureQ && q.pureQ
  | _, .sum _ A B => A.pureQ && B.pureQ
  | _, .inl _ A B a => A.pureQ && B.pureQ && a.pureQ
  | _, .inr _ A B b => A.pureQ && B.pureQ && b.pureQ
  | _, .sumRec _ _ A B C c₁ c₂ e =>
    A.pureQ && B.pureQ && C.pureQ && c₁.pureQ && c₂.pureQ && e.pureQ
  | _, .unit _ => true
  | _, .star _ => true

/-- **The skeleton with `Σ` and quotients**: `Tm.skelSig`, recursing into the quotient formers. -/
def Tm.skelQ : {n : Nat} → Tm n → Tm n
  | _, .var i => .var i
  | _, .sort l => .sort l
  | _, .pi l₁ l₂ A B => .pi l₁ l₂ A.skelQ B.skelQ
  | _, .lam l₁ l₂ A _ b => .lam l₁ l₂ A.skelQ (.sort 0) b.skelQ
  | _, .app l₁ l₂ _ _ f a => .app l₁ l₂ (.sort 0) (.sort 0) f.skelQ a.skelQ
  | _, .letE A v b => .letE A.skelQ v.skelQ b.skelQ
  | _, .nat => .nat
  | _, .zero => .zero
  | _, .succ e => .succ e.skelQ
  | _, .natRec l C z s e => .natRec l C.skelQ z.skelQ s.skelQ e.skelQ
  | _, .eq l A a b => .eq l A.skelQ a.skelQ b.skelQ
  | _, .refl l A a => .refl l A.skelQ a.skelQ
  | _, .eqRec l₁ l _ _ C r b p =>
    .eqRec l₁ l (.sort 0) (.sort 0) C.skelQ r.skelQ b.skelQ p.skelQ
  | _, .sig l₁ l₂ A B => .sig l₁ l₂ A.skelQ B.skelQ
  | _, .pair l₁ l₂ A B a b => .pair l₁ l₂ A.skelQ B.skelQ a.skelQ b.skelQ
  | _, .fst l₁ l₂ A B p => .fst l₁ l₂ A.skelQ B.skelQ p.skelQ
  | _, .snd l₁ l₂ A B p => .snd l₁ l₂ A.skelQ B.skelQ p.skelQ
  | _, .quot l A r => .quot l A.skelQ r.skelQ
  | _, .quotMk l A r a => .quotMk l A.skelQ r.skelQ a.skelQ
  | _, .quotSound l A r a b p => .quotSound l A.skelQ r.skelQ a.skelQ b.skelQ p.skelQ
  | _, .quotLift l l₂ A r B f h q =>
    .quotLift l l₂ A.skelQ r.skelQ B.skelQ f.skelQ h.skelQ q.skelQ
  | _, .quotInd l A r β h q => .quotInd l A.skelQ r.skelQ β.skelQ h.skelQ q.skelQ
  | _, .sum l A B => .sum l A.skelQ B.skelQ
  | _, .inl l A B a => .inl l A.skelQ B.skelQ a.skelQ
  | _, .inr l A B b => .inr l A.skelQ B.skelQ b.skelQ
  | _, .sumRec l l' A B C c₁ c₂ e =>
    .sumRec l l' A.skelQ B.skelQ C.skelQ c₁.skelQ c₂.skelQ e.skelQ
  | _, .unit l => .unit l
  | _, .star l => .star l

/-- Pure terms with `Σ` are pure terms with `Σ` and quotients. -/
theorem pureQ_of_pureSig {n : Nat} (x : Tm n) : x.pureSig = true → x.pureQ = true := by
  induction x <;> intro h <;> simp_all [Tm.pureSig, Tm.pureQ]

/-- On terms pure with `Σ` the skeleton with quotients is the skeleton with `Σ`. -/
theorem skelQ_of_pureSig {n : Nat} (x : Tm n) : x.pureSig = true → x.skelQ = x.skelSig := by
  induction x <;> intro h <;> simp_all [Tm.pureSig, Tm.skelQ, Tm.skelSig]

/-- Pure terms are pure terms with `Σ`. -/
theorem pureSig_of_pure {n : Nat} (x : Tm n) : x.pure = true → x.pureSig = true := by
  induction x with
  | var i => intro _; rfl
  | sort l => intro _; rfl
  | pi l₁ l₂ A B ih_A ih_B =>
    intro h
    have hp : (A.pure && B.pure) = true := h
    show (A.pureSig && B.pureSig) = true
    rw [ih_A (band_left hp), ih_B (band_right hp)]
    rfl
  | lam l₁ l₂ A B b ih_A ih_B ih_b =>
    intro h
    have hp : (A.pure && B.pure && b.pure) = true := h
    show (A.pureSig && B.pureSig && b.pureSig) = true
    rw [ih_A (band_left (band_left hp)), ih_B (band_right (band_left hp)), ih_b (band_right hp)]
    rfl
  | app l₁ l₂ A B f a ih_A ih_B ih_f ih_a =>
    intro h
    have hp : (A.pure && B.pure && f.pure && a.pure) = true := h
    show (A.pureSig && B.pureSig && f.pureSig && a.pureSig) = true
    rw [ih_A (band_left (band_left (band_left hp))), ih_B (band_right (band_left (band_left hp))), ih_f (band_right (band_left hp)), ih_a (band_right hp)]
    rfl
  | nat  => intro _; rfl
  | zero  => intro _; rfl
  | succ e ih_e =>
    intro h
    exact ih_e h
  | natRec l C z s e ih_C ih_z ih_s ih_e =>
    intro h
    have hp : (C.pure && z.pure && s.pure && e.pure) = true := h
    show (C.pureSig && z.pureSig && s.pureSig && e.pureSig) = true
    rw [ih_C (band_left (band_left (band_left hp))), ih_z (band_right (band_left (band_left hp))), ih_s (band_right (band_left hp)), ih_e (band_right hp)]
    rfl
  | letE A v b ih_A ih_v ih_b =>
    intro h
    have hp : (A.pure && v.pure && b.pure) = true := h
    show (A.pureSig && v.pureSig && b.pureSig) = true
    rw [ih_A (band_left (band_left hp)), ih_v (band_right (band_left hp)), ih_b (band_right hp)]
    rfl
  | eq l A a b ih_A ih_a ih_b =>
    intro h
    have hp : (A.pure && a.pure && b.pure) = true := h
    show (A.pureSig && a.pureSig && b.pureSig) = true
    rw [ih_A (band_left (band_left hp)), ih_a (band_right (band_left hp)), ih_b (band_right hp)]
    rfl
  | refl l A a ih_A ih_a =>
    intro h
    have hp : (A.pure && a.pure) = true := h
    show (A.pureSig && a.pureSig) = true
    rw [ih_A (band_left hp), ih_a (band_right hp)]
    rfl
  | eqRec l₁ l A a C r b p ih_A ih_a ih_C ih_r ih_b ih_p =>
    intro h
    have hp : (C.pure && r.pure && b.pure && p.pure) = true := h
    show (C.pureSig && r.pureSig && b.pureSig && p.pureSig) = true
    rw [ih_C (band_left (band_left (band_left hp))), ih_r (band_right (band_left (band_left hp))), ih_b (band_right (band_left hp)), ih_p (band_right hp)]
    rfl
  | sig l₁ l₂ A B ih_A ih_B => intro h; exact absurd h Bool.false_ne_true
  | pair l₁ l₂ A B a b ih_A ih_B ih_a ih_b => intro h; exact absurd h Bool.false_ne_true
  | fst l₁ l₂ A B p ih_A ih_B ih_p => intro h; exact absurd h Bool.false_ne_true
  | snd l₁ l₂ A B p ih_A ih_B ih_p => intro h; exact absurd h Bool.false_ne_true
  | quot l A r ih_A ih_r => intro h; exact absurd h Bool.false_ne_true
  | quotMk l A r a ih_A ih_r ih_a => intro h; exact absurd h Bool.false_ne_true
  | quotSound l A r a b p ih_A ih_r ih_a ih_b ih_p => intro h; exact absurd h Bool.false_ne_true
  | quotLift l l₂ A r B f h q ih_A ih_r ih_B ih_f ih_h ih_q => intro h; exact absurd h Bool.false_ne_true
  | quotInd l A r β h q ih_A ih_r ih_β ih_h ih_q => intro h; exact absurd h Bool.false_ne_true
  | sum l A B ih_A ih_B =>
    intro h
    have hp : (A.pure && B.pure) = true := h
    show (A.pureSig && B.pureSig) = true
    rw [ih_A (band_left hp), ih_B (band_right hp)]
    rfl
  | inl l A B a ih_A ih_B ih_a =>
    intro h
    have hp : (A.pure && B.pure && a.pure) = true := h
    show (A.pureSig && B.pureSig && a.pureSig) = true
    rw [ih_A (band_left (band_left hp)), ih_B (band_right (band_left hp)), ih_a (band_right hp)]
    rfl
  | inr l A B b ih_A ih_B ih_b =>
    intro h
    have hp : (A.pure && B.pure && b.pure) = true := h
    show (A.pureSig && B.pureSig && b.pureSig) = true
    rw [ih_A (band_left (band_left hp)), ih_B (band_right (band_left hp)), ih_b (band_right hp)]
    rfl
  | sumRec l l' A B C c₁ c₂ e ih_A ih_B ih_C ih_c₁ ih_c₂ ih_e =>
    intro h
    have hp : (A.pure && B.pure && C.pure && c₁.pure && c₂.pure && e.pure) = true := h
    show (A.pureSig && B.pureSig && C.pureSig && c₁.pureSig && c₂.pureSig && e.pureSig) = true
    rw [ih_A (band_left (band_left (band_left (band_left (band_left hp))))), ih_B (band_right (band_left (band_left (band_left (band_left hp))))), ih_C (band_right (band_left (band_left (band_left hp)))), ih_c₁ (band_right (band_left (band_left hp))), ih_c₂ (band_right (band_left hp)), ih_e (band_right hp)]
    rfl
  | unit l => intro _; rfl
  | star l => intro _; rfl

/-- On pure terms the skeleton with `Σ` is the skeleton. -/
theorem skelSig_of_pure {n : Nat} (x : Tm n) : x.pure = true → x.skelSig = x.skel := by
  induction x with
  | var i => intro _; rfl
  | sort l => intro _; rfl
  | pi l₁ l₂ A B ih_A ih_B =>
    intro h
    have hp : (A.pure && B.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left hp), ih_B (band_right hp)]
  | lam l₁ l₂ A B b ih_A ih_B ih_b =>
    intro h
    have hp : (A.pure && B.pure && b.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left (band_left hp)), ih_b (band_right hp)]
  | app l₁ l₂ A B f a ih_A ih_B ih_f ih_a =>
    intro h
    have hp : (A.pure && B.pure && f.pure && a.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_f (band_right (band_left hp)), ih_a (band_right hp)]
  | nat  => intro _; rfl
  | zero  => intro _; rfl
  | succ e ih_e =>
    intro h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_e h]
  | natRec l C z s e ih_C ih_z ih_s ih_e =>
    intro h
    have hp : (C.pure && z.pure && s.pure && e.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_C (band_left (band_left (band_left hp))), ih_z (band_right (band_left (band_left hp))), ih_s (band_right (band_left hp)), ih_e (band_right hp)]
  | letE A v b ih_A ih_v ih_b =>
    intro h
    have hp : (A.pure && v.pure && b.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left (band_left hp)), ih_v (band_right (band_left hp)), ih_b (band_right hp)]
  | eq l A a b ih_A ih_a ih_b =>
    intro h
    have hp : (A.pure && a.pure && b.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left (band_left hp)), ih_a (band_right (band_left hp)), ih_b (band_right hp)]
  | refl l A a ih_A ih_a =>
    intro h
    have hp : (A.pure && a.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left hp), ih_a (band_right hp)]
  | eqRec l₁ l A a C r b p ih_A ih_a ih_C ih_r ih_b ih_p =>
    intro h
    have hp : (C.pure && r.pure && b.pure && p.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_C (band_left (band_left (band_left hp))), ih_r (band_right (band_left (band_left hp))), ih_b (band_right (band_left hp)), ih_p (band_right hp)]
  | sig l₁ l₂ A B ih_A ih_B => intro h; exact absurd h Bool.false_ne_true
  | pair l₁ l₂ A B a b ih_A ih_B ih_a ih_b => intro h; exact absurd h Bool.false_ne_true
  | fst l₁ l₂ A B p ih_A ih_B ih_p => intro h; exact absurd h Bool.false_ne_true
  | snd l₁ l₂ A B p ih_A ih_B ih_p => intro h; exact absurd h Bool.false_ne_true
  | quot l A r ih_A ih_r => intro h; exact absurd h Bool.false_ne_true
  | quotMk l A r a ih_A ih_r ih_a => intro h; exact absurd h Bool.false_ne_true
  | quotSound l A r a b p ih_A ih_r ih_a ih_b ih_p => intro h; exact absurd h Bool.false_ne_true
  | quotLift l l₂ A r B f h q ih_A ih_r ih_B ih_f ih_h ih_q => intro h; exact absurd h Bool.false_ne_true
  | quotInd l A r β h q ih_A ih_r ih_β ih_h ih_q => intro h; exact absurd h Bool.false_ne_true
  | sum l A B ih_A ih_B =>
    intro h
    have hp : (A.pure && B.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left hp), ih_B (band_right hp)]
  | inl l A B a ih_A ih_B ih_a =>
    intro h
    have hp : (A.pure && B.pure && a.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left (band_left hp)), ih_B (band_right (band_left hp)), ih_a (band_right hp)]
  | inr l A B b ih_A ih_B ih_b =>
    intro h
    have hp : (A.pure && B.pure && b.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left (band_left hp)), ih_B (band_right (band_left hp)), ih_b (band_right hp)]
  | sumRec l l' A B C c₁ c₂ e ih_A ih_B ih_C ih_c₁ ih_c₂ ih_e =>
    intro h
    have hp : (A.pure && B.pure && C.pure && c₁.pure && c₂.pure && e.pure) = true := h
    simp only [Tm.skelSig, Tm.skel]
    rw [ih_A (band_left (band_left (band_left (band_left (band_left hp))))), ih_B (band_right (band_left (band_left (band_left (band_left hp))))), ih_C (band_right (band_left (band_left (band_left hp)))), ih_c₁ (band_right (band_left (band_left hp))), ih_c₂ (band_right (band_left hp)), ih_e (band_right hp)]
  | unit l => intro _; rfl
  | star l => intro _; rfl

/-- The hypotheses of the coherence rule `Der.annCoh` give those of the coherence
with `Σ`: the latter extends the former. -/
theorem cohSig_of_coh {n : Nat} {x y : Tm n} (hx : x.pure = true) (hy : y.pure = true)
    (hs : x.skel = y.skel) : x.pureSig = true ∧ y.pureSig = true ∧ x.skelSig = y.skelSig :=
  ⟨pureSig_of_pure x hx, pureSig_of_pure y hy,
    (skelSig_of_pure x hx).trans (hs.trans (skelSig_of_pure y hy).symm)⟩


open Tm in
/-- **The judgement of the core**, `Type`-valued: `Der Γ e₁ e₂ t` is a derivation of
`Γ ⊢ e₁ ≡ e₂ : t`. The rules `var`, `symm`, `trans`, `sortDF`, `piDF`,
`lamDF`, `appDF`, `defeqDF`, `beta`, `eta`, `proofIrrel` are those of the definitional equality of Lean, with
the levels and types that Lean's terms leave implicit written on `Π`, `λ` and application. These rules and `zeta`
follow the judgement `Defeq` of Metalean (Jeremy Chen, Apache License 2.0) in their names and premises. -/
inductive Der : {n : Nat} → Ctx n → Tm n → Tm n → Tm n → Type
  | var {n : Nat} {Γ : Ctx n} (i : Fin n) (l : Nat) (d : Der Γ (Γ.get i) (Γ.get i) (.sort l)) :
      Der Γ (.var i) (.var i) (Γ.get i)
  | symm {n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) : Der Γ e₂ e₁ t
  | trans {n : Nat} {Γ : Ctx n} {e₁ e₂ e₃ t : Tm n} (d₁ : Der Γ e₁ e₂ t) (d₂ : Der Γ e₂ e₃ t) :
      Der Γ e₁ e₃ t
  | sortDF {n : Nat} {Γ : Ctx n} (l : Nat) : Der Γ (.sort l) (.sort l) (.sort (l + 1))
  | piDF {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)}
      (dA : Der Γ A₁ A₂ (.sort l₁)) (dB₁ : Der (Γ.snoc A₁) B₁ B₂ (.sort l₂))
      (dB₂ : Der (Γ.snoc A₂) B₁ B₂ (.sort l₂)) :
      Der Γ (.pi l₁ l₂ A₁ B₁) (.pi l₁ l₂ A₂ B₂) (.sort (TypeTheory.imax l₁ l₂))
  | lamDF {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A₁ A₂ : Tm n} {B b₁ b₂ : Tm (n + 1)}
      (dA : Der Γ A₁ A₂ (.sort l₁)) (dB₁ : Der (Γ.snoc A₁) B B (.sort l₂))
      (dB₂ : Der (Γ.snoc A₂) B B (.sort l₂)) (db₁ : Der (Γ.snoc A₁) b₁ b₂ B)
      (db₂ : Der (Γ.snoc A₂) b₁ b₂ B) :
      Der Γ (.lam l₁ l₂ A₁ B b₁) (.lam l₁ l₂ A₂ B b₂) (.pi l₁ l₂ A₁ B)
  | appDF {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A : Tm n} {B : Tm (n + 1)} {f₁ f₂ a₁ a₂ : Tm n}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂))
      (df : Der Γ f₁ f₂ (.pi l₁ l₂ A B)) (da : Der Γ a₁ a₂ A) :
      Der Γ (.app l₁ l₂ A B f₁ a₁) (.app l₁ l₂ A B f₂ a₂) (B.inst a₁)
  | defeqDF {n : Nat} {Γ : Ctx n} (l : Nat) {e₁ e₂ t₁ t₂ : Tm n} (dt : Der Γ t₁ t₂ (.sort l))
      (d : Der Γ e₁ e₂ t₁) : Der Γ e₁ e₂ t₂
  | beta {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A a : Tm n} {B b : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂)) (db : Der (Γ.snoc A) b b B)
      (da : Der Γ a a A) :
      Der Γ (.app l₁ l₂ A B (.lam l₁ l₂ A B b) a) (b.inst a) (B.inst a)
  | eta {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A f : Tm n} {B : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂))
      (df : Der Γ f f (.pi l₁ l₂ A B)) :
      Der Γ (.lam l₁ l₂ A B (.app l₁ l₂ A.wk (B.ren (liftR Fin.succ)) f.wk (.var fz))) f
        (.pi l₁ l₂ A B)
  | proofIrrel {n : Nat} {Γ : Ctx n} {p h₁ h₂ : Tm n} (dp : Der Γ p p (.sort 0))
      (d₁ : Der Γ h₁ h₁ p) (d₂ : Der Γ h₂ h₂ p) : Der Γ h₁ h₂ p
  | zeta {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A v r : Tm n} {b : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dv : Der Γ v v A) (dr : Der Γ r r (.sort l₂))
      (db : Der Γ (b.inst v) (b.inst v) r) : Der Γ (.letE A v b) (b.inst v) r
  | eqDF {n : Nat} {Γ : Ctx n} (l : Nat) {A₁ A₂ a₁ a₂ b₁ b₂ : Tm n} (dA : Der Γ A₁ A₂ (.sort l))
      (da : Der Γ a₁ a₂ A₁) (db : Der Γ b₁ b₂ A₁) :
      Der Γ (.eq l A₁ a₁ b₁) (.eq l A₂ a₂ b₂) (.sort 0)
  | reflDF {n : Nat} {Γ : Ctx n} (l : Nat) {A₁ A₂ a₁ a₂ : Tm n} (dA : Der Γ A₁ A₂ (.sort l))
      (da : Der Γ a₁ a₂ A₁) : Der Γ (.refl l A₁ a₁) (.refl l A₂ a₂) (.eq l A₁ a₁ a₁)
  | eqRecDF {n : Nat} {Γ : Ctx n} (l₁ l : Nat) {A a : Tm n} {C₁ C₂ : Tm (n + 2)}
      {r₁ r₂ b₁ b₂ p₁ p₂ : Tm n} (dA : Der Γ A A (.sort l₁)) (da : Der Γ a a A)
      (dC : Der ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C₁ C₂ (.sort l))
      (dr : Der Γ r₁ r₂ (C₁.inst2 a (.refl l₁ A a))) (db : Der Γ b₁ b₂ A)
      (dp : Der Γ p₁ p₂ (.eq l₁ A a b₁)) :
      Der Γ (.eqRec l₁ l A a C₁ r₁ b₁ p₁) (.eqRec l₁ l A a C₂ r₂ b₂ p₂) (C₁.inst2 b₁ p₁)
  | eqIota {n : Nat} {Γ : Ctx n} (l₁ l : Nat) {A a r : Tm n} {C : Tm (n + 2)}
      (dA : Der Γ A A (.sort l₁)) (da : Der Γ a a A)
      (dC : Der ((Γ.snoc A).snoc (.eq l₁ A.wk a.wk (.var fz))) C C (.sort l))
      (dr : Der Γ r r (C.inst2 a (.refl l₁ A a))) :
      Der Γ (.eqRec l₁ l A a C r a (.refl l₁ A a)) r (C.inst2 a (.refl l₁ A a))
  | sigDF {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A₁ A₂ : Tm n} {B₁ B₂ : Tm (n + 1)}
      (dA : Der Γ A₁ A₂ (.sort l₁)) (dB₁ : Der (Γ.snoc A₁) B₁ B₂ (.sort l₂))
      (dB₂ : Der (Γ.snoc A₂) B₁ B₂ (.sort l₂)) :
      Der Γ (.sig l₁ l₂ A₁ B₁) (.sig l₁ l₂ A₂ B₂) (.sort (max 1 (max l₁ l₂)))
  | pairDF {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A a₁ a₂ b₁ b₂ : Tm n} {B : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂)) (da : Der Γ a₁ a₂ A)
      (db : Der Γ b₁ b₂ (B.inst a₁)) :
      Der Γ (.pair l₁ l₂ A B a₁ b₁) (.pair l₁ l₂ A B a₂ b₂) (.sig l₁ l₂ A B)
  | fstDF {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A p₁ p₂ : Tm n} {B : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂))
      (dp : Der Γ p₁ p₂ (.sig l₁ l₂ A B)) : Der Γ (.fst l₁ l₂ A B p₁) (.fst l₁ l₂ A B p₂) A
  | sndDF {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A p₁ p₂ : Tm n} {B : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂))
      (dp : Der Γ p₁ p₂ (.sig l₁ l₂ A B)) :
      Der Γ (.snd l₁ l₂ A B p₁) (.snd l₁ l₂ A B p₂) (B.inst (.fst l₁ l₂ A B p₁))
  | fstBeta {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A a b : Tm n} {B : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂)) (da : Der Γ a a A)
      (db : Der Γ b b (B.inst a)) : Der Γ (.fst l₁ l₂ A B (.pair l₁ l₂ A B a b)) a A
  | sndBeta {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A a b : Tm n} {B : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂)) (da : Der Γ a a A)
      (db : Der Γ b b (B.inst a)) : Der Γ (.snd l₁ l₂ A B (.pair l₁ l₂ A B a b)) b (B.inst a)
  | sigEta {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A p : Tm n} {B : Tm (n + 1)}
      (dA : Der Γ A A (.sort l₁)) (dB : Der (Γ.snoc A) B B (.sort l₂))
      (dp : Der Γ p p (.sig l₁ l₂ A B)) :
      Der Γ (.pair l₁ l₂ A B (.fst l₁ l₂ A B p) (.snd l₁ l₂ A B p)) p (.sig l₁ l₂ A B)
  | quotDF {n : Nat} {Γ : Ctx n} (l : Nat) {A₁ A₂ r₁ r₂ : Tm n} (dA : Der Γ A₁ A₂ (.sort l))
      (dr : Der Γ r₁ r₂ (Tm.relTy l A₁)) : Der Γ (.quot l A₁ r₁) (.quot l A₂ r₂) (.sort l)
  | quotMkDF {n : Nat} {Γ : Ctx n} (l : Nat) {A₁ A₂ r₁ r₂ a₁ a₂ : Tm n}
      (dA : Der Γ A₁ A₂ (.sort l)) (dr : Der Γ r₁ r₂ (Tm.relTy l A₁)) (da : Der Γ a₁ a₂ A₁) :
      Der Γ (.quotMk l A₁ r₁ a₁) (.quotMk l A₂ r₂ a₂) (.quot l A₁ r₁)
  | quotSoundDF {n : Nat} {Γ : Ctx n} (l : Nat) {A r a b p : Tm n} (dA : Der Γ A A (.sort l))
      (dr : Der Γ r r (Tm.relTy l A)) (da : Der Γ a a A) (db : Der Γ b b A)
      (dp : Der Γ p p (Tm.relApp l A r a b)) :
      Der Γ (.quotSound l A r a b p) (.quotSound l A r a b p)
        (.eq l (.quot l A r) (.quotMk l A r a) (.quotMk l A r b))
  | quotLiftDF {n : Nat} {Γ : Ctx n} (l l₂ : Nat) {A₁ A₂ r₁ r₂ B₁ B₂ f₁ f₂ h q₁ q₂ : Tm n}
      (dA : Der Γ A₁ A₂ (.sort l)) (dr : Der Γ r₁ r₂ (Tm.relTy l A₁))
      (dB : Der Γ B₁ B₂ (.sort l₂)) (df : Der Γ f₁ f₂ (.pi l l₂ A₁ B₁.wk))
      (dh : Der Γ h h (Tm.respTy l l₂ A₁ r₁ B₁ f₁)) (dq : Der Γ q₁ q₂ (.quot l A₁ r₁)) :
      Der Γ (.quotLift l l₂ A₁ r₁ B₁ f₁ h q₁) (.quotLift l l₂ A₂ r₂ B₂ f₂ h q₂) B₁
  | quotIndDF {n : Nat} {Γ : Ctx n} (l : Nat) {A r h q : Tm n} {β : Tm (n + 1)}
      (dA : Der Γ A A (.sort l)) (dr : Der Γ r r (Tm.relTy l A))
      (dβ : Der (Γ.snoc (.quot l A r)) β β (.sort 0))
      (dh : Der Γ h h (.pi l 0 A (Tm.instMk l A r β))) (dq : Der Γ q q (.quot l A r)) :
      Der Γ (.quotInd l A r β h q) (.quotInd l A r β h q) (β.inst q)
  | quotLiftIota {n : Nat} {Γ : Ctx n} (l l₂ : Nat) {A r B f h a : Tm n}
      (dA : Der Γ A A (.sort l)) (dr : Der Γ r r (Tm.relTy l A)) (dB : Der Γ B B (.sort l₂))
      (df : Der Γ f f (.pi l l₂ A B.wk)) (dh : Der Γ h h (Tm.respTy l l₂ A r B f))
      (da : Der Γ a a A) :
      Der Γ (.quotLift l l₂ A r B f h (.quotMk l A r a)) (.app l l₂ A B.wk f a) B
  | natDF {n : Nat} {Γ : Ctx n} : Der Γ .nat .nat (.sort 1)
  | zeroDF {n : Nat} {Γ : Ctx n} : Der Γ .zero .zero .nat
  | succDF {n : Nat} {Γ : Ctx n} {e₁ e₂ : Tm n} (d : Der Γ e₁ e₂ .nat) :
      Der Γ (.succ e₁) (.succ e₂) .nat
  | recDF {n : Nat} {Γ : Ctx n} (l : Nat) {C₁ C₂ : Tm (n + 1)} {z₁ z₂ e₁ e₂ : Tm n}
      {s₁ s₂ : Tm (n + 2)} (dC : Der (Γ.snoc .nat) C₁ C₂ (.sort l))
      (dz : Der Γ z₁ z₂ (C₁.inst .zero)) (ds : Der ((Γ.snoc .nat).snoc C₁) s₁ s₂ C₁.instSucc)
      (de : Der Γ e₁ e₂ .nat) :
      Der Γ (.natRec l C₁ z₁ s₁ e₁) (.natRec l C₂ z₂ s₂ e₂) (C₁.inst e₁)
  | iotaZero {n : Nat} {Γ : Ctx n} (l : Nat) {C : Tm (n + 1)} {z : Tm n} {s : Tm (n + 2)}
      (dC : Der (Γ.snoc .nat) C C (.sort l)) (dz : Der Γ z z (C.inst .zero))
      (ds : Der ((Γ.snoc .nat).snoc C) s s C.instSucc) :
      Der Γ (.natRec l C z s .zero) z (C.inst .zero)
  | iotaSucc {n : Nat} {Γ : Ctx n} (l : Nat) {C : Tm (n + 1)} {z e : Tm n} {s : Tm (n + 2)}
      (dC : Der (Γ.snoc .nat) C C (.sort l)) (dz : Der Γ z z (C.inst .zero))
      (ds : Der ((Γ.snoc .nat).snoc C) s s C.instSucc) (de : Der Γ e e .nat) :
      Der Γ (.natRec l C z s (.succ e)) (s.inst2 e (.natRec l C z s e)) (C.inst (.succ e))
  /-- The sum of two types of `Sort l`, for `1 ≤ l`: a sum of level `0` would be a proposition, proof
  irrelevance would identify its injections, and the case analysis into the natural numbers would give `0 ≡ 1`
  (`TypeTheory.LevelZero.falseProof`). -/
  | sumDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : 1 ≤ l) {A₁ A₂ B₁ B₂ : Tm n} (dA : Der Γ A₁ A₂ (.sort l))
      (dB : Der Γ B₁ B₂ (.sort l)) : Der Γ (.sum l A₁ B₁) (.sum l A₂ B₂) (.sort l)
  | inlDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : 1 ≤ l) {A₁ A₂ B₁ B₂ a₁ a₂ : Tm n}
      (dA : Der Γ A₁ A₂ (.sort l)) (dB : Der Γ B₁ B₂ (.sort l)) (da : Der Γ a₁ a₂ A₁) :
      Der Γ (.inl l A₁ B₁ a₁) (.inl l A₂ B₂ a₂) (.sum l A₁ B₁)
  | inrDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : 1 ≤ l) {A₁ A₂ B₁ B₂ b₁ b₂ : Tm n}
      (dA : Der Γ A₁ A₂ (.sort l)) (dB : Der Γ B₁ B₂ (.sort l)) (db : Der Γ b₁ b₂ B₁) :
      Der Γ (.inr l A₁ B₁ b₁) (.inr l A₂ B₂ b₂) (.sum l A₁ B₁)
  | sumRecDF {n : Nat} {Γ : Ctx n} (l l' : Nat) (hl : 1 ≤ l) {A B e₁ e₂ : Tm n}
      {C₁ C₂ c₁ c₁' c₂ c₂' : Tm (n + 1)}
      (dA : Der Γ A A (.sort l)) (dB : Der Γ B B (.sort l))
      (dC : Der (Γ.snoc (.sum l A B)) C₁ C₂ (.sort l'))
      (dc₁ : Der (Γ.snoc A) c₁ c₁' (Tm.instInl l A B C₁))
      (dc₂ : Der (Γ.snoc B) c₂ c₂' (Tm.instInr l A B C₁)) (de : Der Γ e₁ e₂ (.sum l A B)) :
      Der Γ (.sumRec l l' A B C₁ c₁ c₂ e₁) (.sumRec l l' A B C₂ c₁' c₂' e₂) (C₁.inst e₁)
  | iotaInl {n : Nat} {Γ : Ctx n} (l l' : Nat) (hl : 1 ≤ l) {A B a : Tm n} {C c₁ c₂ : Tm (n + 1)}
      (dA : Der Γ A A (.sort l)) (dB : Der Γ B B (.sort l))
      (dC : Der (Γ.snoc (.sum l A B)) C C (.sort l'))
      (dc₁ : Der (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
      (dc₂ : Der (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (da : Der Γ a a A) :
      Der Γ (.sumRec l l' A B C c₁ c₂ (.inl l A B a)) (c₁.inst a) (C.inst (.inl l A B a))
  | iotaInr {n : Nat} {Γ : Ctx n} (l l' : Nat) (hl : 1 ≤ l) {A B b : Tm n} {C c₁ c₂ : Tm (n + 1)}
      (dA : Der Γ A A (.sort l)) (dB : Der Γ B B (.sort l))
      (dC : Der (Γ.snoc (.sum l A B)) C C (.sort l'))
      (dc₁ : Der (Γ.snoc A) c₁ c₁ (Tm.instInl l A B C))
      (dc₂ : Der (Γ.snoc B) c₂ c₂ (Tm.instInr l A B C)) (db : Der Γ b b B) :
      Der Γ (.sumRec l l' A B C c₁ c₂ (.inr l A B b)) (c₂.inst b) (C.inst (.inr l A B b))
  /-- The unit type of `Sort l`, for `1 ≤ l` as for the sums. -/
  | unitDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : 1 ≤ l) : Der Γ (.unit l) (.unit l) (.sort l)
  | starDF {n : Nat} {Γ : Ctx n} (l : Nat) (hl : 1 ≤ l) : Der Γ (.star l) (.star l) (.unit l)
  /-- η for the unit type: every element is `star`. -/
  | unitEta {n : Nat} {Γ : Ctx n} (l : Nat) (hl : 1 ≤ l) {e : Tm n} (d : Der Γ e e (.unit l)) :
      Der Γ e (.star l) (.unit l)
  /-- Annotation congruence for application: the domain and the codomain written on an
  application may be replaced by `Der`-equal ones (the codomain under the first domain). -/
  | appAnn {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A A' : Tm n} {B B' : Tm (n + 1)} {f a e t : Tm n}
      (dA : Der Γ A A' (.sort l₁)) (dB : Der (Γ.snoc A) B B' (.sort l₂))
      (d : Der Γ e (.app l₁ l₂ A B f a) t) : Der Γ e (.app l₁ l₂ A' B' f a) t
  /-- Annotation congruence for abstraction: the domain and the codomain written on a `λ` may
  be replaced by `Der`-equal ones (the codomain under the first domain). -/
  | lamAnn {n : Nat} {Γ : Ctx n} (l₁ l₂ : Nat) {A A' : Tm n} {B B' b : Tm (n + 1)} {e t : Tm n}
      (dA : Der Γ A A' (.sort l₁)) (dB : Der (Γ.snoc A) B B' (.sort l₂))
      (d : Der Γ e (.lam l₁ l₂ A B b) t) : Der Γ e (.lam l₁ l₂ A' B' b) t
  /-- Annotation congruence for the case analysis of a sum: the summands written on a `sumRec`
  may be replaced by `Der`-equal ones. -/
  | sumRecAnn {n : Nat} {Γ : Ctx n} (l l' : Nat) {A A' B B' : Tm n} {C c₁ c₂ : Tm (n + 1)}
      {x e t : Tm n} (dA : Der Γ A A' (.sort l)) (dB : Der Γ B B' (.sort l))
      (d : Der Γ x (.sumRec l l' A B C c₁ c₂ e) t) : Der Γ x (.sumRec l l' A' B' C c₁ c₂ e) t
  /-- Coherence of annotations: two pure terms of one type with the same skeleton (they differ
  only in the domains and codomains written on applications, in the codomains written on `λ`s, and in the
  type and the left side written on `Eq.rec`) are equal. -/
  | annCoh {n : Nat} {Γ : Ctx n} {x y t : Tm n} (hx : x.pure = true) (hy : y.pure = true)
      (hs : x.skel = y.skel) (dx : Der Γ x x t) (dy : Der Γ y y t) : Der Γ x y t
  /-- Coherence of annotations for terms with `Σ`: two terms of `Tm.pureSig` (pure terms with
  `Σ`, its pairs and its projections) of one type with the same `Tm.skelSig` are equal. -/
  | annCohSig {n : Nat} {Γ : Ctx n} {x y t : Tm n} (hx : x.pureSig = true)
      (hy : y.pureSig = true) (hs : x.skelSig = y.skelSig) (dx : Der Γ x x t) (dy : Der Γ y y t) :
      Der Γ x y t
  /-- Coherence of annotations for terms with `Σ` and quotients: two terms of `Tm.pureQ` (pure
  terms with `Σ` and the quotient formers) of one type with the same `Tm.skelQ` are equal. -/
  | annCohQ {n : Nat} {Γ : Ctx n} {x y t : Tm n} (hx : x.pureQ = true)
      (hy : y.pureQ = true) (hs : x.skelQ = y.skelQ) (dx : Der Γ x x t) (dy : Der Γ y y t) :
      Der Γ x y t
  /-- Weakening by one variable (a rule of the core). -/
  | wkDF {n : Nat} {Γ : Ctx n} (l : Nat) {A x y t : Tm n} (dA : Der Γ A A (.sort l))
      (d : Der Γ x y t) : Der (Γ.snoc A) x.wk y.wk t.wk
  /-- Instantiation of the innermost variable (a rule of the core). -/
  | instDF {n : Nat} {Γ : Ctx n} {A a : Tm n} {x y t : Tm (n + 1)} (da : Der Γ a a A)
      (d : Der (Γ.snoc A) x y t) : Der Γ (x.inst a) (y.inst a) (t.inst a)
  /-- Conversion of the type of the innermost variable (a rule of the
  core). -/
  | ctxConv {n : Nat} {Γ : Ctx n} (l : Nat) {A₁ A₂ : Tm n} {x y t : Tm (n + 1)}
      (dA : Der Γ A₁ A₂ (.sort l)) (d : Der (Γ.snoc A₁) x y t) : Der (Γ.snoc A₂) x y t
  /-- Simultaneous substitution along a typed substitution (a rule of
  the core). -/
  | substDF {n m : Nat} {Γ : Ctx n} {Δ : Ctx m} (σ : Fin n → Tm m) {x y t : Tm n}
      (dσ : ∀ i, Der Δ (σ i) (σ i) ((Γ.get i).subst σ)) (d : Der Γ x y t) :
      Der Δ (x.subst σ) (y.subst σ) (t.subst σ)

/-- **The levels of a derivation are below `N`**: every level `l` that a rule uses satisfies
`l + 2 < N` (`Sort l` has the type `Sort (l + 1)`). The lower bound `1 ≤ l` on the level of a sum or of a unit type is a
premise of the rules of `Der`. -/
def Der.Bounded (N : Nat) : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} → Der Γ e₁ e₂ t → Prop
  | _, _, _, _, _, .var _ l d => l + 2 < N ∧ d.Bounded N
  | _, _, _, _, _, .symm d => d.Bounded N
  | _, _, _, _, _, .trans d₁ d₂ => d₁.Bounded N ∧ d₂.Bounded N
  | _, _, _, _, _, .sortDF l => l + 2 < N
  | _, _, _, _, _, .piDF l₁ l₂ dA dB₁ dB₂ =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dB₁.Bounded N ∧ dB₂.Bounded N
  | _, _, _, _, _, .lamDF l₁ l₂ dA dB₁ dB₂ db₁ db₂ =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dB₁.Bounded N ∧ dB₂.Bounded N ∧
        db₁.Bounded N ∧ db₂.Bounded N
  | _, _, _, _, _, .appDF l₁ l₂ dA dB df da =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ df.Bounded N ∧ da.Bounded N
  | _, _, _, _, _, .defeqDF l dt d => l + 2 < N ∧ dt.Bounded N ∧ d.Bounded N
  | _, _, _, _, _, .beta l₁ l₂ dA dB db da =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ db.Bounded N ∧ da.Bounded N
  | _, _, _, _, _, .eta l₁ l₂ dA dB df =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ df.Bounded N
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ => 2 < N ∧ dp.Bounded N ∧ d₁.Bounded N ∧ d₂.Bounded N
  | _, _, _, _, _, .zeta l₁ l₂ dA dv dr db =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dv.Bounded N ∧ dr.Bounded N ∧ db.Bounded N
  | _, _, _, _, _, .eqDF l dA da db => l + 2 < N ∧ dA.Bounded N ∧ da.Bounded N ∧ db.Bounded N
  | _, _, _, _, _, .reflDF l dA da => l + 2 < N ∧ dA.Bounded N ∧ da.Bounded N
  | _, _, _, _, _, .eqRecDF l₁ l dA da dC dr db dp =>
      l₁ + 2 < N ∧ l + 2 < N ∧ dA.Bounded N ∧ da.Bounded N ∧ dC.Bounded N ∧ dr.Bounded N ∧
        db.Bounded N ∧ dp.Bounded N
  | _, _, _, _, _, .eqIota l₁ l dA da dC dr =>
      l₁ + 2 < N ∧ l + 2 < N ∧ dA.Bounded N ∧ da.Bounded N ∧ dC.Bounded N ∧ dr.Bounded N
  | _, _, _, _, _, .sigDF l₁ l₂ dA dB₁ dB₂ =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dB₁.Bounded N ∧ dB₂.Bounded N
  | _, _, _, _, _, .pairDF l₁ l₂ dA dB da db =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ da.Bounded N ∧ db.Bounded N
  | _, _, _, _, _, .fstDF l₁ l₂ dA dB dp => l₁ + 2 < N ∧ l₂ + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ dp.Bounded N
  | _, _, _, _, _, .sndDF l₁ l₂ dA dB dp => l₁ + 2 < N ∧ l₂ + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ dp.Bounded N
  | _, _, _, _, _, .fstBeta l₁ l₂ dA dB da db =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ da.Bounded N ∧ db.Bounded N
  | _, _, _, _, _, .sndBeta l₁ l₂ dA dB da db =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ da.Bounded N ∧ db.Bounded N
  | _, _, _, _, _, .sigEta l₁ l₂ dA dB dp => l₁ + 2 < N ∧ l₂ + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ dp.Bounded N
  | _, _, _, _, _, .quotDF l dA dr => l + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dr.Bounded N
  | _, _, _, _, _, .quotMkDF l dA dr da =>
      l + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dr.Bounded N ∧ da.Bounded N
  | _, _, _, _, _, .quotSoundDF l dA dr da db dp =>
      l + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dr.Bounded N ∧ da.Bounded N ∧ db.Bounded N ∧
        dp.Bounded N
  | _, _, _, _, _, .quotLiftDF l l₂ dA dr dB df dh dq =>
      l + 2 < N ∧ 1 + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dr.Bounded N ∧ dB.Bounded N ∧
        df.Bounded N ∧ dh.Bounded N ∧ dq.Bounded N
  | _, _, _, _, _, .quotIndDF l dA dr dβ dh dq =>
      l + 2 < N ∧ 1 + 2 < N ∧ dA.Bounded N ∧ dr.Bounded N ∧ dβ.Bounded N ∧ dh.Bounded N ∧
        dq.Bounded N
  | _, _, _, _, _, .quotLiftIota l l₂ dA dr dB df dh da =>
      l + 2 < N ∧ 1 + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dr.Bounded N ∧ dB.Bounded N ∧
        df.Bounded N ∧ dh.Bounded N ∧ da.Bounded N
  | _, _, _, _, _, .natDF => 1 + 2 < N
  | _, _, _, _, _, .zeroDF => 1 + 2 < N
  | _, _, _, _, _, .succDF d => 1 + 2 < N ∧ d.Bounded N
  | _, _, _, _, _, .recDF l dC dz ds de =>
      1 + 2 < N ∧ l + 2 < N ∧ dC.Bounded N ∧ dz.Bounded N ∧ ds.Bounded N ∧ de.Bounded N
  | _, _, _, _, _, .iotaZero l dC dz ds =>
      1 + 2 < N ∧ l + 2 < N ∧ dC.Bounded N ∧ dz.Bounded N ∧ ds.Bounded N
  | _, _, _, _, _, .iotaSucc l dC dz ds de =>
      1 + 2 < N ∧ l + 2 < N ∧ dC.Bounded N ∧ dz.Bounded N ∧ ds.Bounded N ∧ de.Bounded N
  | _, _, _, _, _, .sumDF l _ dA dB => l + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N
  | _, _, _, _, _, .inlDF l _ dA dB da => l + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ da.Bounded N
  | _, _, _, _, _, .inrDF l _ dA dB db => l + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ db.Bounded N
  | _, _, _, _, _, .sumRecDF l l' _ dA dB dC dc₁ dc₂ de =>
      l + 2 < N ∧ l' + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ dC.Bounded N ∧
        dc₁.Bounded N ∧ dc₂.Bounded N ∧ de.Bounded N
  | _, _, _, _, _, .iotaInl l l' _ dA dB dC dc₁ dc₂ da =>
      l + 2 < N ∧ l' + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ dC.Bounded N ∧
        dc₁.Bounded N ∧ dc₂.Bounded N ∧ da.Bounded N
  | _, _, _, _, _, .iotaInr l l' _ dA dB dC dc₁ dc₂ db =>
      l + 2 < N ∧ l' + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ dC.Bounded N ∧
        dc₁.Bounded N ∧ dc₂.Bounded N ∧ db.Bounded N
  | _, _, _, _, _, .unitDF l _ => l + 2 < N
  | _, _, _, _, _, .starDF l _ => l + 2 < N
  | _, _, _, _, _, .unitEta l _ d => l + 2 < N ∧ d.Bounded N
  | _, _, _, _, _, .appAnn l₁ l₂ dA dB d =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ d.Bounded N
  | _, _, _, _, _, .lamAnn l₁ l₂ dA dB d =>
      l₁ + 2 < N ∧ l₂ + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ d.Bounded N
  | _, _, _, _, _, .sumRecAnn l l' dA dB d =>
      l + 2 < N ∧ l' + 2 < N ∧ dA.Bounded N ∧ dB.Bounded N ∧ d.Bounded N
  | _, _, _, _, _, .annCoh _ _ _ dx dy => dx.Bounded N ∧ dy.Bounded N
  | _, _, _, _, _, .annCohSig _ _ _ dx dy => dx.Bounded N ∧ dy.Bounded N
  | _, _, _, _, _, .annCohQ _ _ _ dx dy => dx.Bounded N ∧ dy.Bounded N
  | _, _, _, _, _, .wkDF l dA d => l + 2 < N ∧ dA.Bounded N ∧ d.Bounded N
  | _, _, _, _, _, .instDF da d => da.Bounded N ∧ d.Bounded N
  | _, _, _, _, _, .ctxConv l dA d => l + 2 < N ∧ dA.Bounded N ∧ d.Bounded N
  | _, _, _, _, _, .substDF _ dσ d => (∀ i, (dσ i).Bounded N) ∧ d.Bounded N

/-- `Der.Bounded` is decidable (a check on the derivation). -/
def Der.decBounded (N : Nat) : {n : Nat} → {Γ : Ctx n} → {e₁ e₂ t : Tm n} →
    (d : Der Γ e₁ e₂ t) → Decidable (d.Bounded N)
  | _, _, _, _, _, .var _ l d => @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (d.decBounded N)
  | _, _, _, _, _, .symm d => d.decBounded N
  | _, _, _, _, _, .trans d₁ d₂ => @instDecidableAnd _ _ (d₁.decBounded N) (d₂.decBounded N)
  | _, _, _, _, _, .sortDF l => Nat.decLt (l + 2) N
  | _, _, _, _, _, .piDF l₁ l₂ dA dB₁ dB₂ =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB₁.decBounded N)
        (dB₂.decBounded N))))
  | _, _, _, _, _, .lamDF l₁ l₂ dA dB₁ dB₂ db₁ db₂ =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB₁.decBounded N)
        (@instDecidableAnd _ _ (dB₂.decBounded N) (@instDecidableAnd _ _ (db₁.decBounded N)
          (db₂.decBounded N))))))
  | _, _, _, _, _, .appDF l₁ l₂ dA dB df da =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (@instDecidableAnd _ _ (df.decBounded N) (da.decBounded N)))))
  | _, _, _, _, _, .defeqDF l dt d =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (dt.decBounded N)
      (d.decBounded N))
  | _, _, _, _, _, .beta l₁ l₂ dA dB db da =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (@instDecidableAnd _ _ (db.decBounded N) (da.decBounded N)))))
  | _, _, _, _, _, .eta l₁ l₂ dA dB df =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (df.decBounded N))))
  | _, _, _, _, _, .proofIrrel dp d₁ d₂ =>
    @instDecidableAnd _ _ (Nat.decLt 2 N) (@instDecidableAnd _ _ (dp.decBounded N)
      (@instDecidableAnd _ _ (d₁.decBounded N) (d₂.decBounded N)))
  | _, _, _, _, _, .zeta l₁ l₂ dA dv dr db =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dv.decBounded N)
        (@instDecidableAnd _ _ (dr.decBounded N) (db.decBounded N)))))
  | _, _, _, _, _, .eqDF l dA da db =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (dA.decBounded N)
      (@instDecidableAnd _ _ (da.decBounded N) (db.decBounded N)))
  | _, _, _, _, _, .reflDF l dA da =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (dA.decBounded N)
      (da.decBounded N))
  | _, _, _, _, _, .eqRecDF l₁ l dA da dC dr db dp =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (da.decBounded N)
        (@instDecidableAnd _ _ (dC.decBounded N) (@instDecidableAnd _ _ (dr.decBounded N)
          (@instDecidableAnd _ _ (db.decBounded N) (dp.decBounded N)))))))
  | _, _, _, _, _, .eqIota l₁ l dA da dC dr =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (da.decBounded N)
        (@instDecidableAnd _ _ (dC.decBounded N) (dr.decBounded N)))))
  | _, _, _, _, _, .sigDF l₁ l₂ dA dB₁ dB₂ =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB₁.decBounded N) (dB₂.decBounded N)))))
  | _, _, _, _, _, .pairDF l₁ l₂ dA dB da db =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N) (@instDecidableAnd _ _ (da.decBounded N) (db.decBounded N))))))
  | _, _, _, _, _, .fstDF l₁ l₂ dA dB dp =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N) (dp.decBounded N)))))
  | _, _, _, _, _, .sndDF l₁ l₂ dA dB dp =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N) (dp.decBounded N)))))
  | _, _, _, _, _, .fstBeta l₁ l₂ dA dB da db =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N) (@instDecidableAnd _ _ (da.decBounded N) (db.decBounded N))))))
  | _, _, _, _, _, .sndBeta l₁ l₂ dA dB da db =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N) (@instDecidableAnd _ _ (da.decBounded N) (db.decBounded N))))))
  | _, _, _, _, _, .sigEta l₁ l₂ dA dB dp =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N) (dp.decBounded N)))))
  | _, _, _, _, _, .quotDF l dA dr =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (dr.decBounded N)))
  | _, _, _, _, _, .quotMkDF l dA dr da =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dr.decBounded N)
        (da.decBounded N))))
  | _, _, _, _, _, .quotSoundDF l dA dr da db dp =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dr.decBounded N)
        (@instDecidableAnd _ _ (da.decBounded N) (@instDecidableAnd _ _ (db.decBounded N)
          (dp.decBounded N))))))
  | _, _, _, _, _, .quotLiftDF l l₂ dA dr dB df dh dq =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dr.decBounded N)
        (@instDecidableAnd _ _ (dB.decBounded N) (@instDecidableAnd _ _ (df.decBounded N)
          (@instDecidableAnd _ _ (dh.decBounded N) (dq.decBounded N))))))))
  | _, _, _, _, _, .quotIndDF l dA dr dβ dh dq =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dr.decBounded N)
        (@instDecidableAnd _ _ (dβ.decBounded N) (@instDecidableAnd _ _ (dh.decBounded N)
          (dq.decBounded N))))))
  | _, _, _, _, _, .quotLiftIota l l₂ dA dr dB df dh da =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (1 + 2) N)
      (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dr.decBounded N)
        (@instDecidableAnd _ _ (dB.decBounded N) (@instDecidableAnd _ _ (df.decBounded N)
          (@instDecidableAnd _ _ (dh.decBounded N) (da.decBounded N))))))))
  | _, _, _, _, _, .natDF => Nat.decLt (1 + 2) N
  | _, _, _, _, _, .zeroDF => Nat.decLt (1 + 2) N
  | _, _, _, _, _, .succDF d => @instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (d.decBounded N)
  | _, _, _, _, _, .recDF l dC dz ds de =>
    @instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dC.decBounded N) (@instDecidableAnd _ _ (dz.decBounded N)
        (@instDecidableAnd _ _ (ds.decBounded N) (de.decBounded N)))))
  | _, _, _, _, _, .iotaZero l dC dz ds =>
    @instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dC.decBounded N) (@instDecidableAnd _ _ (dz.decBounded N)
        (ds.decBounded N))))
  | _, _, _, _, _, .iotaSucc l dC dz ds de =>
    @instDecidableAnd _ _ (Nat.decLt (1 + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dC.decBounded N) (@instDecidableAnd _ _ (dz.decBounded N)
        (@instDecidableAnd _ _ (ds.decBounded N) (de.decBounded N)))))
  | _, _, _, _, _, .sumDF l _ dA dB =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (dB.decBounded N))
  | _, _, _, _, _, .inlDF l _ dA dB da =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (da.decBounded N)))
  | _, _, _, _, _, .inrDF l _ dA dB db =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (db.decBounded N)))
  | _, _, _, _, _, .sumRecDF l l' _ dA dB dC dc₁ dc₂ de =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l' + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (@instDecidableAnd _ _ (dC.decBounded N) (@instDecidableAnd _ _ (dc₁.decBounded N)
          (@instDecidableAnd _ _ (dc₂.decBounded N) (de.decBounded N)))))))
  | _, _, _, _, _, .iotaInl l l' _ dA dB dC dc₁ dc₂ da =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l' + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (@instDecidableAnd _ _ (dC.decBounded N) (@instDecidableAnd _ _ (dc₁.decBounded N)
          (@instDecidableAnd _ _ (dc₂.decBounded N) (da.decBounded N)))))))
  | _, _, _, _, _, .iotaInr l l' _ dA dB dC dc₁ dc₂ db =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l' + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (@instDecidableAnd _ _ (dC.decBounded N) (@instDecidableAnd _ _ (dc₁.decBounded N)
          (@instDecidableAnd _ _ (dc₂.decBounded N) (db.decBounded N)))))))
  | _, _, _, _, _, .unitDF l _ => Nat.decLt (l + 2) N
  | _, _, _, _, _, .starDF l _ => Nat.decLt (l + 2) N
  | _, _, _, _, _, .unitEta l _ d => @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (d.decBounded N)
  | _, _, _, _, _, .appAnn l₁ l₂ dA dB d =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (d.decBounded N))))
  | _, _, _, _, _, .lamAnn l₁ l₂ dA dB d =>
    @instDecidableAnd _ _ (Nat.decLt (l₁ + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l₂ + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (d.decBounded N))))
  | _, _, _, _, _, .sumRecAnn l l' dA dB d =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N) (@instDecidableAnd _ _ (Nat.decLt (l' + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (@instDecidableAnd _ _ (dB.decBounded N)
        (d.decBounded N))))
  | _, _, _, _, _, .annCoh _ _ _ dx dy =>
    @instDecidableAnd _ _ (dx.decBounded N) (dy.decBounded N)
  | _, _, _, _, _, .annCohSig _ _ _ dx dy =>
    @instDecidableAnd _ _ (dx.decBounded N) (dy.decBounded N)
  | _, _, _, _, _, .annCohQ _ _ _ dx dy =>
    @instDecidableAnd _ _ (dx.decBounded N) (dy.decBounded N)
  | _, _, _, _, _, .wkDF l dA d =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (d.decBounded N))
  | _, _, _, _, _, .instDF da d => @instDecidableAnd _ _ (da.decBounded N) (d.decBounded N)
  | _, _, _, _, _, .ctxConv l dA d =>
    @instDecidableAnd _ _ (Nat.decLt (l + 2) N)
      (@instDecidableAnd _ _ (dA.decBounded N) (d.decBounded N))
  | _, _, _, _, _, .substDF _ dσ d =>
    @instDecidableAnd _ _ (@Nat.decidableForallFin _ _ (fun i => (dσ i).decBounded N))
      (d.decBounded N)

instance {N n : Nat} {Γ : Ctx n} {e₁ e₂ t : Tm n} (d : Der Γ e₁ e₂ t) :
    Decidable (d.Bounded N) :=
  d.decBounded N


/-- The numeral `k` of the core. -/
def numeral {n : Nat} : Nat → Tm n
  | 0 => .zero
  | k + 1 => .succ (numeral k)

/-- `propext`, in the form `∀ a b : Prop, (a → b) → (b → a) → a = b`. -/
def propextTy : Tm 0 :=
  .pi 1 0 (.sort 0) (.pi 1 0 (.sort 0)
    (.pi 0 0 (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ fz)))
      (.pi 0 0 (.pi 0 0 (.var (Fin.succ fz)) (.var (Fin.succ (Fin.succ (Fin.succ fz)))))
        (.eq 1 (.sort 0) (.var (Fin.succ (Fin.succ (Fin.succ fz))))
          (.var (Fin.succ (Fin.succ fz)))))))

end TypeTheory
