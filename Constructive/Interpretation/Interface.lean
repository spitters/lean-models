/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Majorant.Bounds
import Constructive.TypeTheory.Shape

/-!
# The interface of the interpretation with majorants, and the interpretation over it

`GFrame S B` is what the soundness proof uses of the constructible hierarchy up to the ordinal `Θ`
(`Constructive.Bound.Next`) over a modality (`[Truth]`): the carrier `S`, the bounds
`B` with the stages of `Base` (`Constructive.Majorant.Bounds`), truth
values, `Type` as the union of the stages, `ω`, recursion on `ω`, functions, the definable terms, pairs, sums,
quotients, and least elements. No field mentions a regular ordinal, and no field asks for the supremum of a family of
bounds that is not given by a function. The instance is in `Constructive.Model.Instance`.

* `den`: the value of a term of the core, by recursion on the term. The value of `Π` at level `2` depends on the
  shape of the term (`rsh`): its members are the functions that a code majorizes (`GFrame.pi_P`).
* `den_ren`; `den_subst`: substitution, **for substituents of the shape `small`**.
* `Valid`, `EnvBd`, `Maj`, `Sem`: validity of a judgement: equal values, membership, definability of the value in
  its parameters, and **the majorant**: a code, of the shape of
  the type in the shapes of the context, whose denotation bounds the value at every valuation whose variables
  are bounded by the environment.

The rules are treated in the other files of `Constructive.Interpretation`.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth TypeTheory.Shape
open TypeTheory

universe v u

variable [Truth]

/-! ## Shapes of terms -/

/-- The shape of `Constructive.TypeTheory.Shape` as a refined shape of `Constructive.Majorant.Bounds`. -/
def toR : Sh → RSh
  | .small => .small
  | .ty => .ty
  | .arr a b => .arr (toR a) (toR b)
  | .prod a b => .prod (toR a) (toR b)
  | .sum a b => .sum (toR a) (toR b)
  | .quot a => .quot (toR a)

/-- **The shape of a term.** -/
def rsh {n : Nat} (e : Tm n) : RSh := toR (sh e)

/-- The shape does not change under renaming, for every term. -/
theorem sh_ren {n : Nat} (e : Tm n) : ∀ {m : Nat} (r : Fin n → Fin m), sh (e.ren r) = sh e := by
  induction e with
  | var i => intro m r; rfl
  | sort l => intro m r; rfl
  | pi l₁ l₂ A B ihA ihB => intro m r; simp only [Tm.ren, sh, ihA, ihB]
  | lam l₁ l₂ A B b _ _ _ => intro m r; rfl
  | app l₁ l₂ A B f a _ _ _ _ => intro m r; rfl
  | nat => intro m r; rfl
  | zero => intro m r; rfl
  | succ e _ => intro m r; rfl
  | natRec l C z s e _ _ _ _ => intro m r; rfl
  | letE A v b _ _ _ => intro m r; rfl
  | eq l A a b _ _ _ => intro m r; rfl
  | refl l A a _ _ => intro m r; rfl
  | eqRec l₁ l A a C x b p _ _ _ _ _ _ => intro m r; rfl
  | sig l₁ l₂ A B ihA ihB => intro m r; simp only [Tm.ren, sh, ihA, ihB]
  | pair l₁ l₂ A B a b _ _ _ _ => intro m r; rfl
  | fst l₁ l₂ A B p _ _ _ => intro m r; rfl
  | snd l₁ l₂ A B p _ _ _ => intro m r; rfl
  | quot l A q ihA _ => intro m r; simp only [Tm.ren, sh, ihA]
  | quotMk l A q a _ _ _ => intro m r; rfl
  | quotSound l A q a b p _ _ _ _ _ => intro m r; rfl
  | quotLift l l₂ A q B f h e _ _ _ _ _ _ => intro m r; rfl
  | quotInd l A q β h e _ _ _ _ _ => intro m r; rfl
  | sum l A B ihA ihB => intro m r; simp only [Tm.ren, sh, ihA, ihB]
  | inl l A B a _ _ _ => intro m r; rfl
  | inr l A B b _ _ _ => intro m r; rfl
  | sumRec l l' A B C c₁ c₂ e _ _ _ _ _ _ => intro m r; rfl
  | unit l => intro m r; rfl
  | star l => intro m r; rfl

theorem sh_liftS {n m : Nat} {σ : Fin n → Tm m} (h : ∀ i, sh (σ i) = .small) :
    ∀ i, sh (Tm.liftS σ i) = .small :=
  fcases rfl fun i => (sh_ren (σ i) Fin.succ).trans (h i)

/-- **The shape does not change under a substitution whose substituents have the shape `small`.** -/
theorem sh_subst {n : Nat} (e : Tm n) : ∀ {m : Nat} (σ : Fin n → Tm m), (∀ i, sh (σ i) = .small) →
    sh (e.subst σ) = sh e := by
  induction e with
  | var i => intro m σ h; exact h i
  | sort l => intro m σ h; rfl
  | pi l₁ l₂ A B ihA ihB => intro m σ h; simp only [Tm.subst, sh, ihA σ h, ihB _ (sh_liftS h)]
  | lam l₁ l₂ A B b _ _ _ => intro m σ h; rfl
  | app l₁ l₂ A B f a _ _ _ _ => intro m σ h; rfl
  | nat => intro m σ h; rfl
  | zero => intro m σ h; rfl
  | succ e _ => intro m σ h; rfl
  | natRec l C z s e _ _ _ _ => intro m σ h; rfl
  | letE A v b _ _ _ => intro m σ h; rfl
  | eq l A a b _ _ _ => intro m σ h; rfl
  | refl l A a _ _ => intro m σ h; rfl
  | eqRec l₁ l A a C x b p _ _ _ _ _ _ => intro m σ h; rfl
  | sig l₁ l₂ A B ihA ihB => intro m σ h; simp only [Tm.subst, sh, ihA σ h, ihB _ (sh_liftS h)]
  | pair l₁ l₂ A B a b _ _ _ _ => intro m σ h; rfl
  | fst l₁ l₂ A B p _ _ _ => intro m σ h; rfl
  | snd l₁ l₂ A B p _ _ _ => intro m σ h; rfl
  | quot l A q ihA _ => intro m σ h; simp only [Tm.subst, sh, ihA σ h]
  | quotMk l A q a _ _ _ => intro m σ h; rfl
  | quotSound l A q a b p _ _ _ _ _ => intro m σ h; rfl
  | quotLift l l₂ A q B f h e _ _ _ _ _ _ => intro m σ h; rfl
  | quotInd l A q β h e _ _ _ _ _ => intro m σ h; rfl
  | sum l A B ihA ihB => intro m σ h; simp only [Tm.subst, sh, ihA σ h, ihB σ h]
  | inl l A B a _ _ _ => intro m σ h; rfl
  | inr l A B b _ _ _ => intro m σ h; rfl
  | sumRec l l' A B C c₁ c₂ e _ _ _ _ _ _ => intro m σ h; rfl
  | unit l => intro m σ h; rfl
  | star l => intro m σ h; rfl

theorem rsh_ren {n m : Nat} (e : Tm n) (r : Fin n → Fin m) : rsh (e.ren r) = rsh e :=
  congrArg toR (sh_ren e r)

theorem rsh_subst {n m : Nat} (e : Tm n) (σ : Fin n → Tm m) (h : ∀ i, sh (σ i) = .small) :
    rsh (e.subst σ) = rsh e := congrArg toR (sh_subst e σ h)

theorem rsh_inst {n : Nat} (e : Tm (n + 1)) (a : Tm n) (h : sh a = .small) : rsh (e.inst a) = rsh e :=
  rsh_subst e _ (fcases h fun _ => rfl)

theorem rsh_inst2 {n : Nat} (e : Tm (n + 2)) (a b : Tm n) (ha : sh a = .small) (hb : sh b = .small) :
    rsh (e.inst2 a b) = rsh e :=
  rsh_subst e _ (fcases hb (fcases ha fun _ => rfl))

theorem rsh_instSucc {n : Nat} (C : Tm (n + 1)) : rsh C.instSucc = rsh C :=
  rsh_subst C _ (fcases rfl fun _ => rfl)

/-! ## The interface -/

section Rel

variable {S : Type v} (mem : S → S → Prop)

/-- The type of the members of `X`. -/
abbrev El (X : S) : Type v := {x : S // mem x X}

/-- The only variable of the environment `El X`: the inclusion of `El X` in `S`. -/
def base (X : S) : (El mem X → S) → Prop := fun t => ∀ e, t e = e.1

/-- The environment `E` extended by a member of `s e`. -/
abbrev Ext {E : Type v} (s : E → S) : Type v := {p : E × S // mem p.2 (s p.1)}

/-- The variables of the extended environment. -/
def extV {E : Type v} (V : (E → S) → Prop) (s : E → S) : (Ext mem s → S) → Prop :=
  fun t => (∀ p, t p = p.1.2) ∨ ∃ t', V t' ∧ ∀ p, t p = t' p.1.1

end Rel

/-- The values of the recursion on the numerals `nu`. -/
def recN {S : Type v} (nu : Nat → S) (z : S) (s : S → S → S) : Nat → S
  | 0 => z
  | k + 1 => s (nu k) (recN nu z s k)

/-- **The interface of the interpretation with majorants.** -/
structure GFrame (S : Type v) (B : Type u) extends Base S B where
  /-- Equality of sets is closed. -/
  eq_cl : ∀ x y : S, Closed (x = y)
  /-- The empty set has no member. -/
  mem_emp : ∀ z, mem z emp → J False
  -- Truth values.
  two : S
  tv : Prop → S
  mem_tv : ∀ (p : Prop) (z : S), mem z (tv p) ↔ z = emp ∧ J p
  tv_mem : ∀ p : Prop, mem (tv p) two
  mem_of_two : ∀ x z, mem x two → mem z x → z = emp
  /-- A bound of the set of truth values. -/
  bt : B
  two_st : inSt bt two
  -- `Type`: the union of the stages of the bounds.
  U1 : S
  st_U1 : ∀ b x, inSt b x → mem x U1
  U1_st : ∀ x, mem x U1 → J (∃ b, inSt b x)
  -- The numbers.
  om : S
  suc : S → S
  bo : B
  om_st : inSt bo om
  nu_mem : ∀ k, mem (itr suc emp k) om
  mem_om : ∀ z, mem z om → J (∃ k, z = itr suc emp k)
  nu_inj : ∀ j k, itr suc emp j = itr suc emp k → J (j = k)
  recV : S → (S → S → S) → S → S
  recV_nu : ∀ z s k, recV z s (itr suc emp k) = recN (itr suc emp) z s k
  /-- The members of the members of a pair are its components. -/
  mem_mem_pr : ∀ a b z w, mem z (pr a b) → mem w z → J (w = a ∨ w = b)
  -- Functions. `piV r l A B`: the functions on `A` into the family `B` that a code majorizes at the shape `r`;
  -- at `l = 0` the truth value of "every `B a` holds".
  piV : RSh → Nat → S → (S → S) → S
  lamV : Nat → S → (S → S) → S
  appV : Nat → S → S → S
  /-- Only the values of the family at the members of the domain matter. -/
  piV_congr : ∀ r l A (B B' : S → S), (∀ a, mem a A → B a = B' a) → piV r l A B = piV r l A B'
  lamV_congr : ∀ l A (b b' : S → S), (∀ a, mem a A → b a = b' a) → lamV l A b = lamV l A b'
  /-- The definable terms: `DT V t` for a family `t` of sets over an environment `E` with the variables `V`. -/
  DT : ∀ {E : Type v}, ((E → S) → Prop) → (E → S) → Prop
  appV_zero : ∀ f a, appV 0 f a = emp
  appV_succ : ∀ l f a, appV (l + 1) f a = app f a
  lamV_zero : ∀ A b, lamV 0 A b = emp
  mem_pi0 : ∀ r A (B : S → S) z, mem z (piV r 0 A B) ↔ z = emp ∧ ∀ a, mem a A → mem emp (B a)
  pi0_mem : ∀ r A (B : S → S), mem (piV r 0 A B) two
  /-- A definable function into the family that a code majorizes is a member of `Π`. -/
  lamV_mem : ∀ r l A (B b : S → S), DT (base mem A) (fun a => B a.1) → DT (base mem A) (fun a => b a.1) →
    (∀ a, mem a A → mem (b a) (B a)) → P toBase r (lamV (l + 1) A b) →
    mem (lamV (l + 1) A b) (piV r (l + 1) A B)
  app_mem : ∀ r l A (B : S → S) f a, mem f (piV r (l + 1) A B) → mem a A → mem (app f a) (B a)
  app_lam : ∀ l A (b : S → S) a, DT (base mem A) (fun a => b a.1) → mem a A → app (lamV (l + 1) A b) a = b a
  lam_app : ∀ r l A (B : S → S) f, mem f (piV r (l + 1) A B) → lamV (l + 1) A (fun a => app f a) = f
  /-- **A member of `Π` at the shape `r` has a majorant that a code denotes.** -/
  pi_P : ∀ r l A (B : S → S) f, mem f (piV r (l + 1) A B) → P toBase r f
  /-- A member of `Π` is a set of pairs of a member of the domain and a member of the family. -/
  pi_sub : ∀ r l A (B : S → S) f p, mem f (piV r (l + 1) A B) → mem p f →
    J (∃ a b, mem a A ∧ mem b (B a) ∧ p = pr a b)
  pi_dom : ∀ r l A (B : S → S) f a, mem f (piV r (l + 1) A B) → mem a A → J (∃ z, mem (pr a z) f)
  lam_dom : ∀ l A (b : S → S) y z, DT (base mem A) (fun a => b a.1) → mem (pr y z) (lamV (l + 1) A b) →
    mem y A
  -- Definable terms.
  dt_const : ∀ {E : Type v} (V : (E → S) → Prop) (c : S), DT V fun _ => c
  dt_congr : ∀ {E : Type v} {V : (E → S) → Prop} {s t : E → S}, DT V t → (∀ e, s e = t e) → DT V s
  dt_wk : ∀ {E : Type v} {V : (E → S) → Prop} {t : E → S}, DT V t → ∀ s : E → S,
    DT (extV mem V s) fun p => t p.1.1
  dt_snd : ∀ {E : Type v} {V : (E → S) → Prop} {s : E → S}, DT V s → DT (extV mem V s) fun p => p.1.2
  dt_base : ∀ X : S, DT (base mem X) Subtype.val
  dt_pi : ∀ (r : RSh) (l : Nat) {E : Type v} {V : (E → S) → Prop} {A : E → S} {B : E → S → S},
    DT V A → DT (extV mem V A) (fun p => B p.1.1 p.1.2) → DT V fun e => piV r l (A e) (B e)
  dt_lam : ∀ (l : Nat) {E : Type v} {V : (E → S) → Prop} {A : E → S} {b : E → S → S},
    DT V A → DT (extV mem V A) (fun p => b p.1.1 p.1.2) → DT V fun e => lamV l (A e) (b e)
  dt_app : ∀ (l : Nat) {E : Type v} {V : (E → S) → Prop} {f a : E → S}, DT V f → DT V a →
    DT V fun e => appV l (f e) (a e)
  dt_suc : ∀ {E : Type v} {V : (E → S) → Prop} {n : E → S}, DT V n → DT V fun e => suc (n e)
  dt_tv_eq : ∀ {E : Type v} {V : (E → S) → Prop} {a b : E → S}, DT V a → DT V b →
    DT V fun e => tv (a e = b e)
  dt_rec : ∀ {E : Type v} {V : (E → S) → Prop} {z n : E → S} {s : E → S → S → S} {C : E → S → S},
    DT V z → DT V n → (∀ e, mem (n e) om) →
    DT (extV mem V fun _ => om) (fun p => C p.1.1 p.1.2) →
    DT (extV mem (extV mem V fun _ => om) fun p => C p.1.1 p.1.2) (fun q => s q.1.1.1.1 q.1.1.1.2 q.1.2) →
    (∀ e, mem (z e) (C e emp)) →
    (∀ e m, mem m om → ∀ v, mem v (C e m) → mem (s e m v) (C e (suc m))) →
    DT V fun e => recV (z e) (s e) (n e)
  -- Pairs and `Σ`. `sgV r A B`: the pairs of a member of `A` and a member of the family that a code majorizes
  -- at the shape `r`.
  fst_pr : ∀ a b, fst (pr a b) = a
  snd_pr : ∀ a b, snd (pr a b) = b
  pr_inj : ∀ a b a' b', pr a b = pr a' b' → a = a' ∧ b = b'
  sgV : RSh → S → (S → S) → S
  sgV_congr : ∀ r A (B B' : S → S), (∀ a, mem a A → B a = B' a) → sgV r A B = sgV r A B'
  sg_sub : ∀ r A (B : S → S) p, mem p (sgV r A B) → J (∃ a b, mem a A ∧ mem b (B a) ∧ p = pr a b)
  pr_mem : ∀ r A (B : S → S) a b, DT (base mem A) (fun a => B a.1) → mem a A → mem b (B a) →
    P toBase r (pr a b) → mem (pr a b) (sgV r A B)
  sg_P : ∀ r A (B : S → S) p, mem p (sgV r A B) → P toBase r p
  dt_sg : ∀ (r : RSh) {E : Type v} {V : (E → S) → Prop} {A : E → S} {B : E → S → S},
    DT V A → DT (extV mem V A) (fun p => B p.1.1 p.1.2) → DT V fun e => sgV r (A e) (B e)
  dt_pr : ∀ {E : Type v} {V : (E → S) → Prop} {a b : E → S}, DT V a → DT V b → DT V fun e => pr (a e) (b e)
  dt_fst : ∀ {E : Type v} {V : (E → S) → Prop} {p : E → S}, DT V p → DT V fun e => fst (p e)
  dt_snd' : ∀ {E : Type v} {V : (E → S) → Prop} {p : E → S}, DT V p → DT V fun e => snd (p e)
  -- `PUnit`: the set `one` with the only member `emp`.
  mem_one : ∀ z, mem z one ↔ z = emp
  one_two : mem one two
  one_ne_emp : one = emp → J False
  -- Sums: the pairs `(emp, a)` and `(one, b)`, majorized at the shape `r`; case analysis.
  sumV : RSh → S → S → S
  sum_sub : ∀ r A B p, mem p (sumV r A B) →
    J ((∃ a, mem a A ∧ p = pr emp a) ∨ ∃ b, mem b B ∧ p = pr one b)
  inl_mem : ∀ r A B a, mem a A → P toBase r (pr emp a) → mem (pr emp a) (sumV r A B)
  inr_mem : ∀ r A B b, mem b B → P toBase r (pr one b) → mem (pr one b) (sumV r A B)
  sum_P : ∀ r A B p, mem p (sumV r A B) → P toBase r p
  caseV : S → S → (S → S) → (S → S) → S → S
  caseV_congr : ∀ A B (c₁ c₁' c₂ c₂' : S → S) e, (∀ a, mem a A → c₁ a = c₁' a) →
    (∀ b, mem b B → c₂ b = c₂' b) → caseV A B c₁ c₂ e = caseV A B c₁' c₂' e
  case_inl : ∀ A B (c₁ c₂ : S → S) a, mem a A → caseV A B c₁ c₂ (pr emp a) = c₁ a
  case_inr : ∀ A B (c₁ c₂ : S → S) b, mem b B → caseV A B c₁ c₂ (pr one b) = c₂ b
  dt_sum : ∀ (r : RSh) {E : Type v} {V : (E → S) → Prop} {A B : E → S}, DT V A → DT V B →
    DT V fun e => sumV r (A e) (B e)
  dt_case : ∀ {E : Type v} {V : (E → S) → Prop} {A B x : E → S} {c₁ c₂ : E → S → S}, DT V A → DT V B →
    DT V x → DT (extV mem V A) (fun p => c₁ p.1.1 p.1.2) → DT (extV mem V B) (fun p => c₂ p.1.1 p.1.2) →
    DT V fun e => caseV (A e) (B e) (c₁ e) (c₂ e) (x e)
  -- Quotients. At level `0` the quotient of a proposition is the proposition. From level `1` on, `mkV l A q a`
  -- is the class of `a` for the least equivalence relation that contains `q`, a subset of `A`.
  quotV : RSh → Nat → S → S → S
  mkV : Nat → S → S → S → S
  liftV : Nat → Nat → S → S → S
  quot_zero : ∀ r A q, quotV r 0 A q = A
  mk_zero : ∀ A q a, mkV 0 A q a = a
  lift_zero : ∀ l₂ f q, liftV 0 l₂ f q = appV l₂ f q
  quot_sub : ∀ r l A q c, mem c (quotV r (l + 1) A q) → J (∃ a, mem a A ∧ c = mkV (l + 1) A q a)
  mk_mem : ∀ r l A q a, mem a A → P toBase r (mkV (l + 1) A q a) →
    mem (mkV (l + 1) A q a) (quotV r (l + 1) A q)
  quot_P : ∀ r l A q c, mem c (quotV r (l + 1) A q) → P toBase r c
  mk_sound : ∀ l A q a b, mem a A → mem b A → mem emp (app (app q a) b) →
    mkV (l + 1) A q a = mkV (l + 1) A q b
  lift_mk : ∀ l l₂ A q f a, (∀ a b, mem a A → mem b A → mem emp (app (app q a) b) →
    appV l₂ f a = appV l₂ f b) → mem a A → liftV (l + 1) l₂ f (mkV (l + 1) A q a) = appV l₂ f a
  mk_self : ∀ l A q a, mem a A → mem a (mkV (l + 1) A q a)
  mk_rep : ∀ l A q a y, mem a A → mem y (mkV (l + 1) A q a) →
    mem y A ∧ mkV (l + 1) A q y = mkV (l + 1) A q a
  dt_quot : ∀ (r : RSh) (l : Nat) {E : Type v} {V : (E → S) → Prop} {A q : E → S}, DT V A → DT V q →
    DT V fun e => quotV r l (A e) (q e)
  dt_mk : ∀ (l : Nat) {E : Type v} {V : (E → S) → Prop} {A q a : E → S}, DT V A → DT V q → DT V a →
    DT V fun e => mkV l (A e) (q e) (a e)
  dt_lift : ∀ (l l₂ : Nat) {E : Type v} {V : (E → S) → Prop} {f q : E → S}, DT V f → DT V q →
    DT V fun e => liftV l l₂ (f e) (q e)
  -- Least elements, for `choice`.
  least : S → S
  least_mem : ∀ α, mem α U1 → J (∃ a, mem a α) → mem (least α) α
  dt_least : ∀ {E : Type v} {V : (E → S) → Prop} {α : E → S}, DT V α → DT V fun e => least (α e)

variable {S : Type v} {B : Type u}

instance (Mb : Base S B) (r : RSh) (x : S) : Closed (P Mb r x) := inferInstanceAs (Closed (J _))

namespace GFrame

variable (M : GFrame S B)

/-- The numerals. -/
def nu (k : Nat) : S := itr M.suc M.emp k

/-- The value of `Sort l`: the truth values, `Type`; no value from `Sort 2` on. -/
def srt : Nat → S
  | 0 => M.two
  | 1 => M.U1
  | _ + 2 => M.emp

theorem emp_mem_tv {p : Prop} : M.mem M.emp (M.tv p) ↔ J p :=
  (M.mem_tv p _).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem two_sub {x : S} (h : M.mem x M.two) : M.mem x M.U1 := M.st_U1 _ _ (M.st_trans _ _ _ M.two_st h)

end GFrame

/-! ## The interpretation -/

/-- Valuations. -/
abbrev Env (S : Type v) (n : Nat) : Type v := Fin n → S

/-- A valuation extended by the value of the innermost variable. -/
def ext {n : Nat} (ρ : Env S n) (a : S) : Env S (n + 1) := fcases (α := fun _ => S) a ρ

@[simp] theorem ext_fz {n : Nat} (ρ : Env S n) (a : S) : ext ρ a fz = a := rfl

@[simp] theorem ext_succ {n : Nat} (ρ : Env S n) (a : S) (i : Fin n) : ext ρ a i.succ = ρ i := rfl

theorem env_eq {n : Nat} {ρ ρ' : Env S (n + 1)} (h : ρ fz = ρ' fz) (h' : ∀ i : Fin n, ρ i.succ = ρ' i.succ) :
    ρ = ρ' := funext (fcases h h')

theorem ext_eta {n : Nat} (ρ : Env S (n + 1)) : ext (fun i => ρ i.succ) (ρ fz) = ρ := env_eq rfl fun _ => rfl

variable (M : GFrame S B)

/-- **The value of a term.** -/
def den : {n : Nat} → Tm n → Env S n → S
  | _, .var i, ρ => ρ i
  | _, .sort l, _ => M.srt l
  | _, .pi l₁ l₂ A B, ρ => M.piV (rsh (.pi l₁ l₂ A B)) l₂ (den A ρ) fun a => den B (ext ρ a)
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
  | _, .sig l₁ l₂ A B, ρ => M.sgV (rsh (.sig l₁ l₂ A B)) (den A ρ) fun a => den B (ext ρ a)
  | _, .pair _ _ _ _ a b, ρ => M.pr (den a ρ) (den b ρ)
  | _, .fst _ _ _ _ p, ρ => M.fst (den p ρ)
  | _, .snd _ _ _ _ p, ρ => M.snd (den p ρ)
  | _, .quot l A r, ρ => M.quotV (rsh (.quot l A r)) l (den A ρ) (den r ρ)
  | _, .quotMk l A r a, ρ => M.mkV l (den A ρ) (den r ρ) (den a ρ)
  | _, .quotSound _ _ _ _ _ _, _ => M.emp
  | _, .quotLift l l₂ _ _ _ f _ q, ρ => M.liftV l l₂ (den f ρ) (den q ρ)
  | _, .quotInd _ _ _ _ _ _, _ => M.emp
  | _, .sum l A B, ρ => M.sumV (rsh (.sum l A B)) (den A ρ) (den B ρ)
  | _, .inl _ _ _ a, ρ => M.pr M.emp (den a ρ)
  | _, .inr _ _ _ b, ρ => M.pr M.one (den b ρ)
  | _, .sumRec _ _ A B _ c₁ c₂ e, ρ => M.caseV (den A ρ) (den B ρ) (fun a => den c₁ (ext ρ a))
      (fun b => den c₂ (ext ρ b)) (den e ρ)
  | _, .unit _, _ => M.one
  | _, .star _, _ => M.emp

theorem ext_liftR {n m : Nat} (r : Fin n → Fin m) (ρ : Env S m) (a : S) :
    (fun i => ext ρ a (Tm.liftR r i)) = ext (fun i => ρ (r i)) a := env_eq rfl fun _ => rfl

/-- **Renaming.** -/
theorem den_ren {n : Nat} (e : Tm n) : ∀ {m : Nat} (r : Fin n → Fin m) (ρ : Env S m),
    den M (e.ren r) ρ = den M e fun i => ρ (r i) := by
  induction e with
  | var i => intro m r ρ; rfl
  | sort l => intro m r ρ; rfl
  | pi l₁ l₂ A B ihA ihB =>
    intro m r ρ
    have h : rsh (Tm.pi l₁ l₂ (A.ren r) (B.ren (Tm.liftR r))) = rsh (Tm.pi l₁ l₂ A B) :=
      rsh_ren (Tm.pi l₁ l₂ A B) r
    simp only [Tm.ren, den, ihA, ihB, ext_liftR, h]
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
  | sig l₁ l₂ A B ihA ihB =>
    intro m r ρ
    have h : rsh (Tm.sig l₁ l₂ (A.ren r) (B.ren (Tm.liftR r))) = rsh (Tm.sig l₁ l₂ A B) :=
      rsh_ren (Tm.sig l₁ l₂ A B) r
    simp only [Tm.ren, den, ihA, ihB, ext_liftR, h]
  | pair l₁ l₂ A B a b _ _ iha ihb => intro m r ρ; simp only [Tm.ren, den, iha, ihb]
  | fst l₁ l₂ A B p _ _ ihp => intro m r ρ; simp only [Tm.ren, den, ihp]
  | snd l₁ l₂ A B p _ _ ihp => intro m r ρ; simp only [Tm.ren, den, ihp]
  | quot l A q ihA ihq =>
    intro m r ρ
    have h : rsh (Tm.quot l (A.ren r) (q.ren r)) = rsh (Tm.quot l A q) := rsh_ren (Tm.quot l A q) r
    simp only [Tm.ren, den, ihA, ihq, h]
  | quotMk l A q a ihA ihq iha => intro m r ρ; simp only [Tm.ren, den, ihA, ihq, iha]
  | quotSound l A q a b p => intro m r ρ; rfl
  | quotLift l l₂ A q B f h e _ _ _ ihf _ ihe => intro m r ρ; simp only [Tm.ren, den, ihf, ihe]
  | quotInd l A q β h e => intro m r ρ; rfl
  | sum l A B ihA ihB =>
    intro m r ρ
    have h : rsh (Tm.sum l (A.ren r) (B.ren r)) = rsh (Tm.sum l A B) := rsh_ren (Tm.sum l A B) r
    simp only [Tm.ren, den, ihA, ihB, h]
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

/-- **Substitution**, for substituents of the shape `small`. -/
theorem den_subst {n : Nat} (e : Tm n) : ∀ {m : Nat} (σ : Fin n → Tm m), (∀ i, sh (σ i) = .small) →
    ∀ ρ : Env S m, den M (e.subst σ) ρ = den M e fun i => den M (σ i) ρ := by
  induction e with
  | var i => intro m σ hσ ρ; rfl
  | sort l => intro m σ hσ ρ; rfl
  | pi l₁ l₂ A B ihA ihB =>
    intro m σ hσ ρ
    have h : rsh (Tm.pi l₁ l₂ (A.subst σ) (B.subst (Tm.liftS σ))) = rsh (Tm.pi l₁ l₂ A B) :=
      rsh_subst (Tm.pi l₁ l₂ A B) σ hσ
    simp only [Tm.subst, den, ihA σ hσ, ihB _ (sh_liftS hσ), ext_liftS, h]
  | lam l₁ l₂ A B b ihA _ ihb =>
    intro m σ hσ ρ; simp only [Tm.subst, den, ihA σ hσ, ihb _ (sh_liftS hσ), ext_liftS]
  | app l₁ l₂ A B f a _ _ ihf iha => intro m σ hσ ρ; simp only [Tm.subst, den, ihf σ hσ, iha σ hσ]
  | nat => intro m σ hσ ρ; rfl
  | zero => intro m σ hσ ρ; rfl
  | succ e ih => intro m σ hσ ρ; simp only [Tm.subst, den, ih σ hσ]
  | natRec l C z s e _ ihz ihs ihe =>
    intro m σ hσ ρ
    simp only [Tm.subst, den, ihz σ hσ, ihs _ (sh_liftS (sh_liftS hσ)), ihe σ hσ, ext_liftS]
  | letE A v b _ ihv ihb =>
    intro m σ hσ ρ; simp only [Tm.subst, den, ihv σ hσ, ihb _ (sh_liftS hσ), ext_liftS]
  | eq l A a b _ iha ihb => intro m σ hσ ρ; simp only [Tm.subst, den, iha σ hσ, ihb σ hσ]
  | refl l A a => intro m σ hσ ρ; rfl
  | eqRec l₁ l A a C x b p _ _ _ ihx => intro m σ hσ ρ; simp only [Tm.subst, den, ihx σ hσ]
  | sig l₁ l₂ A B ihA ihB =>
    intro m σ hσ ρ
    have h : rsh (Tm.sig l₁ l₂ (A.subst σ) (B.subst (Tm.liftS σ))) = rsh (Tm.sig l₁ l₂ A B) :=
      rsh_subst (Tm.sig l₁ l₂ A B) σ hσ
    simp only [Tm.subst, den, ihA σ hσ, ihB _ (sh_liftS hσ), ext_liftS, h]
  | pair l₁ l₂ A B a b _ _ iha ihb => intro m σ hσ ρ; simp only [Tm.subst, den, iha σ hσ, ihb σ hσ]
  | fst l₁ l₂ A B p _ _ ihp => intro m σ hσ ρ; simp only [Tm.subst, den, ihp σ hσ]
  | snd l₁ l₂ A B p _ _ ihp => intro m σ hσ ρ; simp only [Tm.subst, den, ihp σ hσ]
  | quot l A q ihA ihq =>
    intro m σ hσ ρ
    have h : rsh (Tm.quot l (A.subst σ) (q.subst σ)) = rsh (Tm.quot l A q) := rsh_subst (Tm.quot l A q) σ hσ
    simp only [Tm.subst, den, ihA σ hσ, ihq σ hσ, h]
  | quotMk l A q a ihA ihq iha =>
    intro m σ hσ ρ; simp only [Tm.subst, den, ihA σ hσ, ihq σ hσ, iha σ hσ]
  | quotSound l A q a b p => intro m σ hσ ρ; rfl
  | quotLift l l₂ A q B f h e _ _ _ ihf _ ihe =>
    intro m σ hσ ρ; simp only [Tm.subst, den, ihf σ hσ, ihe σ hσ]
  | quotInd l A q β h e => intro m σ hσ ρ; rfl
  | sum l A B ihA ihB =>
    intro m σ hσ ρ
    have h : rsh (Tm.sum l (A.subst σ) (B.subst σ)) = rsh (Tm.sum l A B) := rsh_subst (Tm.sum l A B) σ hσ
    simp only [Tm.subst, den, ihA σ hσ, ihB σ hσ, h]
  | inl l A B a _ _ iha => intro m σ hσ ρ; simp only [Tm.subst, den, iha σ hσ]
  | inr l A B b _ _ ihb => intro m σ hσ ρ; simp only [Tm.subst, den, ihb σ hσ]
  | sumRec l l' A B C c₁ c₂ e ihA ihB _ ih₁ ih₂ ihe =>
    intro m σ hσ ρ
    simp only [Tm.subst, den, ihA σ hσ, ihB σ hσ, ih₁ _ (sh_liftS hσ), ih₂ _ (sh_liftS hσ), ihe σ hσ,
      ext_liftS]
  | unit l => intro m σ hσ ρ; rfl
  | star l => intro m σ hσ ρ; rfl

theorem den_inst {n : Nat} (e : Tm (n + 1)) (a : Tm n) (ha : sh a = .small) (ρ : Env S n) :
    den M (e.inst a) ρ = den M e (ext ρ (den M a ρ)) :=
  (den_subst M e _ (fcases ha fun _ => rfl) ρ).trans (congrArg (den M e) (env_eq rfl fun _ => rfl))

theorem den_inst2 {n : Nat} (e : Tm (n + 2)) (a b : Tm n) (ha : sh a = .small) (hb : sh b = .small)
    (ρ : Env S n) : den M (e.inst2 a b) ρ = den M e (ext (ext ρ (den M a ρ)) (den M b ρ)) :=
  (den_subst M e _ (fcases hb (fcases ha fun _ => rfl)) ρ).trans
    (congrArg (den M e) (env_eq rfl fun i => by revert i; exact fcases rfl fun _ => rfl))

theorem den_instSucc {n : Nat} (C : Tm (n + 1)) (ρ : Env S n) (m x : S) :
    den M C.instSucc (ext (ext ρ m) x) = den M C (ext ρ (M.suc m)) :=
  (den_subst M C _ (fcases rfl fun _ => rfl) _).trans (congrArg (den M C) (env_eq rfl fun _ => rfl))

/-! ## Validity -/

/-- `ρ` is a valuation of the context `Γ`. -/
def Valid {n : Nat} (Γ : Ctx n) (ρ : Env S n) : Prop := ∀ i, M.mem (ρ i) (den M (Γ.get i) ρ)

/-- The shapes of the majorants of the variables of a context, the innermost first. -/
def csh : {n : Nat} → Ctx n → List MSh
  | _, .nil => []
  | _, .snoc Γ A => (rsh A).m :: csh Γ

/-- **The environment `δ` of majorants bounds the valuation `ρ`**: each `δ x` is denoted by a code and bounds the
value of its variable at the shape of the type of the variable. -/
def EnvBd : {n : Nat} → (Γ : Ctx n) → Env S n → DEnv M.toBase (csh Γ) → Prop
  | _, .nil, _, _ => True
  | _, .snoc Γ A, ρ, δ => G M.toBase (rsh A).m (δ _ .z) ∧ Bd M.toBase (rsh A) (δ _ .z) (ρ fz) ∧
      EnvBd Γ (fun i => ρ i.succ) δ.tail

/-- **A majorant of the family `f` of values**: a code of the shape `r` in the shapes `Γs`, whose denotation
bounds `f ρ` whenever `K ρ δ`. -/
def MajG {n : Nat} (Γs : List MSh) (r : RSh) (K : Env S n → DEnv M.toBase Γs → Prop) (f : Env S n → S) : Prop :=
  ∃ c : Sk B Γs r.m, ∀ ρ δ, K ρ δ → Bd M.toBase r (c.den M.toBase δ) (f ρ)

/-- A majorant in a context. -/
def Maj {n : Nat} (Γ : Ctx n) (r : RSh) (f : Env S n → S) : Prop :=
  MajG M (csh Γ) r (fun ρ δ => Valid M Γ ρ ∧ EnvBd M Γ ρ δ) f

/-- **Validity of a judgement.** -/
structure Sem {n : Nat} (Γ : Ctx n) (e₁ e₂ t : Tm n) : Prop where
  /-- The values are equal. -/
  eq : ∀ ρ, Valid M Γ ρ → den M e₁ ρ = den M e₂ ρ
  /-- The value is a member of the value of the type, when the type is not a sort from `Sort 1` on. -/
  mem : ∀ ρ, Valid M Γ ρ → (∀ k, t ≠ .sort (k + 1)) → M.mem (den M e₁ ρ) (den M t ρ)
  /-- The value is definable. -/
  dt : ∀ {E : Type v} {V : (E → S) → Prop} (ρ : E → Env S n), (∀ i, M.DT V fun e => ρ e i) →
    (∀ e, Valid M Γ (ρ e)) → M.DT V fun e => den M e₁ (ρ e)
  /-- **The majorant.** -/
  maj : Maj M Γ (rsh t) (den M e₁)

variable {M}

/-! ## Bounds at the shape `small`, and casts -/

theorem Bd_small {r : RSh} (h : r = .small) (m : Dm M.toBase r.m) (x : S) : Bd M.toBase r m x := by
  subst h
  trivial

theorem P_of_small {r : RSh} (h : r = .small) (x : S) : P M.toBase r x := by
  subst h
  exact P_small _ x

theorem MajG.small {n : Nat} {Γs : List MSh} {r : RSh} {K : Env S n → DEnv M.toBase Γs → Prop}
    {f : Env S n → S} (h : r = .small) : MajG M Γs r K f :=
  ⟨.bot _, fun _ _ _ => Bd_small h _ _⟩

theorem MajG.cast {n : Nat} {Γs : List MSh} {r r' : RSh} {K : Env S n → DEnv M.toBase Γs → Prop}
    {f : Env S n → S} (h : r = r') (m : MajG M Γs r K f) : MajG M Γs r' K f := h ▸ m

theorem MajG.congr {n : Nat} {Γs : List MSh} {r : RSh} {K : Env S n → DEnv M.toBase Γs → Prop}
    {f g : Env S n → S} (m : MajG M Γs r K f) (h : ∀ ρ δ, K ρ δ → g ρ = f ρ) : MajG M Γs r K g := by
  obtain ⟨c, hc⟩ := m
  exact ⟨c, fun ρ δ k => (h ρ δ k) ▸ hc ρ δ k⟩

theorem Maj.small {n : Nat} {Γ : Ctx n} {r : RSh} {f : Env S n → S} (h : r = .small) : Maj M Γ r f :=
  MajG.small h

theorem Maj.cast {n : Nat} {Γ : Ctx n} {r r' : RSh} {f : Env S n → S} (h : r = r') (m : Maj M Γ r f) :
    Maj M Γ r' f := MajG.cast h m

theorem Maj.congr {n : Nat} {Γ : Ctx n} {r : RSh} {f g : Env S n → S} (m : Maj M Γ r f)
    (h : ∀ ρ, Valid M Γ ρ → g ρ = f ρ) : Maj M Γ r g := MajG.congr m fun ρ _ k => h ρ k.1

theorem rsh_sort_ne {n : Nat} {l : Nat} (h : l ≠ 1) : rsh (.sort l : Tm n) = .small := by
  show toR (if l = 1 then Sh.ty else Sh.small) = .small
  split
  · exact absurd ‹l = 1› h
  · rfl

theorem rsh_sort_one {n : Nat} : rsh (.sort 1 : Tm n) = .ty := rfl

/-! ## Valuations and environments -/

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

/-- Every majorant of an environment that bounds a valuation is denoted by a code. -/
theorem envBd_G : ∀ {n : Nat} (Γ : Ctx n) {ρ : Env S n} {δ : DEnv M.toBase (csh Γ)}, EnvBd M Γ ρ δ →
    ∀ τ (x : Var (csh Γ) τ), G M.toBase τ (δ τ x)
  | _, .nil, _, _, _, _, x => nomatch x
  | _, .snoc Γ A, _, δ, h, _, x => by
    cases x with
    | z => exact h.1
    | s x => exact envBd_G Γ h.2.2 _ x

/-- The denotation of a code in an environment that bounds a valuation is denoted by a code. -/
theorem envBd_den {n : Nat} {Γ : Ctx n} {ρ : Env S n} {δ : DEnv M.toBase (csh Γ)} (h : EnvBd M Γ ρ δ)
    {σ : MSh} (c : Sk B (csh Γ) σ) : G M.toBase σ (c.den M.toBase δ) :=
  G_den M.toBase _ c δ (envBd_G Γ h)

theorem envBd_ext {n : Nat} {Γ : Ctx n} {A : Tm n} {ρ : Env S n} {δ : DEnv M.toBase (csh Γ)}
    (h : EnvBd M Γ ρ δ) {a : S} {m : Dm M.toBase (rsh A).m} (hm : G M.toBase _ m)
    (hb : Bd M.toBase (rsh A) m a) : EnvBd M (Γ.snoc A) (ext ρ a) (δ.cons m) := ⟨hm, hb, h⟩

/-- **The members of the value of a type have majorants that codes denote.** -/
theorem den_P {n : Nat} (A : Tm n) (ρ : Env S n) (x : S) (h : M.mem x (den M A ρ)) : P M.toBase (rsh A) x := by
  cases A with
  | var i => exact P_of_small rfl x
  | sort l =>
    cases Nat.decEq l 1 with
    | isFalse h1 => exact P_of_small (rsh_sort_ne h1) x
    | isTrue h1 =>
      subst h1
      have h : M.mem x M.U1 := h
      show J (∃ m, G M.toBase .ty m ∧ Bd M.toBase .ty m x)
      jobtain ⟨b, hb⟩ := M.U1_st x h
      exact P_of_inSt M.toBase hb
  | pi l₁ l₂ A B =>
    cases l₂ with
    | zero => exact P_of_small rfl x
    | succ l₂ => exact M.pi_P _ _ _ _ _ h
  | lam l₁ l₂ A B b => exact P_of_small rfl x
  | app l₁ l₂ A B f a => exact P_of_small rfl x
  | nat => exact P_of_small rfl x
  | zero => exact P_of_small rfl x
  | succ e => exact P_of_small rfl x
  | natRec l C z s e => exact P_of_small rfl x
  | letE A v b => exact P_of_small rfl x
  | eq l A a b => exact P_of_small rfl x
  | refl l A a => exact P_of_small rfl x
  | eqRec l₁ l A a C x b p => exact P_of_small rfl _
  | sig l₁ l₂ A B => exact M.sg_P _ _ _ _ h
  | pair l₁ l₂ A B a b => exact P_of_small rfl x
  | fst l₁ l₂ A B p => exact P_of_small rfl x
  | snd l₁ l₂ A B p => exact P_of_small rfl x
  | quot l A q =>
    cases l with
    | zero => exact P_of_small rfl x
    | succ l => exact M.quot_P _ _ _ _ _ h
  | quotMk l A q a => exact P_of_small rfl x
  | quotSound l A q a b p => exact P_of_small rfl x
  | quotLift l l₂ A q B f h e => exact P_of_small rfl x
  | quotInd l A q β h e => exact P_of_small rfl x
  | sum l A B => exact M.sum_P _ _ _ _ h
  | inl l A B a => exact P_of_small rfl x
  | inr l A B b => exact P_of_small rfl x
  | sumRec l l' A B C c₁ c₂ e => exact P_of_small rfl x
  | unit l => exact P_of_small rfl x
  | star l => exact P_of_small rfl x

/-- **A valuation of a context is bounded by an environment of majorants**, under the modality. -/
theorem valid_env : ∀ {n : Nat} (Γ : Ctx n) (ρ : Env S n), Valid M Γ ρ → J (∃ δ, EnvBd M Γ ρ δ)
  | _, .nil, _, _ => ret ⟨DEnv.nil, trivial⟩
  | _, .snoc Γ A, ρ, h => by
    jobtain ⟨δ, hδ⟩ := valid_env Γ (fun i => ρ i.succ) (valid_tail h)
    have hP : J (∃ m, G M.toBase (rsh A).m m ∧ Bd M.toBase (rsh A) m (ρ fz)) := den_P A _ _ (valid_head h)
    jobtain ⟨m, hm, hb⟩ := hP
    exact ret ⟨δ.cons m, hm, hb, hδ⟩

/-- **The variable of a context as a code.** -/
theorem envBd_var : ∀ {n : Nat} (Γ : Ctx n) (i : Fin n), ∃ x : Var (csh Γ) (rsh (Γ.get i)).m,
    ∀ (ρ : Env S n) (δ : DEnv M.toBase (csh Γ)), EnvBd M Γ ρ δ → Bd M.toBase (rsh (Γ.get i)) (δ _ x) (ρ i)
  | _, .snoc Γ A, ⟨0, _⟩ => by
    show ∃ x : Var ((rsh A).m :: csh Γ) (rsh A.wk).m, ∀ (ρ : Env S _) (δ : DEnv M.toBase ((rsh A).m :: csh Γ)),
      EnvBd M (Γ.snoc A) ρ δ → Bd M.toBase (rsh A.wk) (δ _ x) (ρ fz)
    rw [show rsh A.wk = rsh A from rsh_ren A _]
    exact ⟨.z, fun ρ δ h => h.2.1⟩
  | _, .snoc Γ A, ⟨i + 1, hi⟩ => by
    obtain ⟨x, hx⟩ := envBd_var Γ ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    show ∃ x : Var ((rsh A).m :: csh Γ) (rsh (Γ.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).wk).m,
      ∀ (ρ : Env S _) (δ : DEnv M.toBase ((rsh A).m :: csh Γ)), EnvBd M (Γ.snoc A) ρ δ →
        Bd M.toBase (rsh (Γ.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).wk) (δ _ x) (ρ ⟨i + 1, hi⟩)
    rw [show rsh (Γ.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩).wk = rsh (Γ.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
      from rsh_ren _ _]
    exact ⟨.s x, fun ρ δ h => hx _ _ h.2.2⟩

namespace Sem

variable {n : Nat} {Γ : Ctx n}

/-- The majorant of a judgement, used at a valuation. -/
theorem bd {e₁ e₂ t : Tm n} (s : Sem M Γ e₁ e₂ t) {C : Prop} [Closed C] {ρ : Env S n} (h : Valid M Γ ρ)
    (k : ∀ m, G M.toBase (rsh t).m m → Bd M.toBase (rsh t) m (den M e₁ ρ) → C) : C := by
  obtain ⟨c, hc⟩ := s.maj
  jobtain ⟨δ, hδ⟩ := valid_env Γ ρ h
  exact k _ (envBd_den hδ c) (hc ρ δ ⟨h, hδ⟩)

/-- **The value of a small type is a member of `Type`**: from the majorant. -/
theorem mem_ty {e₁ e₂ : Tm n} (s : Sem M Γ e₁ e₂ (.sort 1)) (ρ : Env S n) (h : Valid M Γ ρ) :
    M.mem (den M e₁ ρ) M.U1 := by
  refine s.bd h fun m hm hb => ?_
  have hm : G M.toBase .ty m := hm
  have hb : m.P (den M e₁ ρ) := hb
  jobtain ⟨b, hb'⟩ := G_small M.toBase hm
  exact M.st_U1 b _ (hb' _ hb)

/-- The value of a type of level `l ≤ 1` is a member of the value of `Sort l`. -/
theorem mem_srt {e₁ e₂ : Tm n} {l : Nat} (s : Sem M Γ e₁ e₂ (.sort l)) (hl : l ≤ 1) (ρ : Env S n)
    (h : Valid M Γ ρ) : M.mem (den M e₁ ρ) (M.srt l) := by
  match l, s, hl with
  | 0, s, _ => exact s.mem ρ h fun k e => by cases e
  | 1, s, _ => exact s.mem_ty ρ h
  | k + 2, _, hl => exact absurd (Nat.le_of_succ_le_succ hl) (Nat.not_succ_le_zero _)

/-- **The value is a member of the value of the type**, when the type is not a sort from `Sort 2` on. -/
theorem mem' {e₁ e₂ t : Tm n} (s : Sem M Γ e₁ e₂ t) (ht : ∀ k, t ≠ .sort (k + 2)) (ρ : Env S n)
    (h : Valid M Γ ρ) : M.mem (den M e₁ ρ) (den M t ρ) := by
  cases t with
  | var i => exact s.mem ρ h fun k e => by cases e
  | sort l =>
    match l, s, ht with
    | 0, s, _ => exact s.mem ρ h fun k e => by cases e
    | 1, s, _ => exact s.mem_ty ρ h
    | k + 2, _, ht => exact absurd rfl (ht k)
  | pi l₁ l₂ A B => exact s.mem ρ h fun k e => by cases e
  | lam l₁ l₂ A B b => exact s.mem ρ h fun k e => by cases e
  | app l₁ l₂ A B f a => exact s.mem ρ h fun k e => by cases e
  | nat => exact s.mem ρ h fun k e => by cases e
  | zero => exact s.mem ρ h fun k e => by cases e
  | succ e => exact s.mem ρ h fun k e => by cases e
  | natRec l C z s' e => exact s.mem ρ h fun k e => by cases e
  | letE A v b => exact s.mem ρ h fun k e => by cases e
  | eq l A a b => exact s.mem ρ h fun k e => by cases e
  | refl l A a => exact s.mem ρ h fun k e => by cases e
  | eqRec l₁ l A a C x b p => exact s.mem ρ h fun k e => by cases e
  | sig l₁ l₂ A B => exact s.mem ρ h fun k e => by cases e
  | pair l₁ l₂ A B a b => exact s.mem ρ h fun k e => by cases e
  | fst l₁ l₂ A B p => exact s.mem ρ h fun k e => by cases e
  | snd l₁ l₂ A B p => exact s.mem ρ h fun k e => by cases e
  | quot l A q => exact s.mem ρ h fun k e => by cases e
  | quotMk l A q a => exact s.mem ρ h fun k e => by cases e
  | quotSound l A q a b p => exact s.mem ρ h fun k e => by cases e
  | quotLift l l₂ A q B f h' e => exact s.mem ρ h fun k e => by cases e
  | quotInd l A q β h' e => exact s.mem ρ h fun k e => by cases e
  | sum l A B => exact s.mem ρ h fun k e => by cases e
  | inl l A B a => exact s.mem ρ h fun k e => by cases e
  | inr l A B b => exact s.mem ρ h fun k e => by cases e
  | sumRec l l' A B C c₁ c₂ e => exact s.mem ρ h fun k e => by cases e
  | unit l => exact s.mem ρ h fun k e => by cases e
  | star l => exact s.mem ρ h fun k e => by cases e

theorem mem₂' {e₁ e₂ t : Tm n} (s : Sem M Γ e₁ e₂ t) (ht : ∀ k, t ≠ .sort (k + 2)) (ρ : Env S n)
    (h : Valid M Γ ρ) : M.mem (den M e₂ ρ) (den M t ρ) := s.eq ρ h ▸ s.mem' ht ρ h

/-- The value of a term in the context extended by `A` is definable over the environment extended by a member of the
value of `A`. -/
theorem under {A : Tm n} {b b' B' : Tm (n + 1)} (s : Sem M (Γ.snoc A) b b' B') {E : Type v}
    {V : (E → S) → Prop} {ρ : E → Env S n} (hd : ∀ i, M.DT V fun e => ρ e i) (hv : ∀ e, Valid M Γ (ρ e))
    (hA : M.DT V fun e => den M A (ρ e)) :
    M.DT (extV M.mem V fun e => den M A (ρ e)) fun p => den M b (ext (ρ p.1.1) p.1.2) :=
  s.dt (fun p : Ext M.mem fun e => den M A (ρ e) => ext (ρ p.1.1) p.1.2)
    (fcases (M.dt_snd hA) fun i => M.dt_wk (hd i) _) fun p => valid_ext (hv _) p.2

theorem base {A : Tm n} {b b' B' : Tm (n + 1)} (s : Sem M (Γ.snoc A) b b' B') {ρ : Env S n}
    (hv : Valid M Γ ρ) : M.DT (Constructive.base M.mem (den M A ρ)) fun a => den M b (ext ρ a.1) :=
  s.dt (fun a : El M.mem (den M A ρ) => ext ρ a.1) (fcases (M.dt_base _) fun _ => M.dt_const _ _)
    fun a => valid_ext hv a.2

/-! ## The structural rules -/

theorem var (i : Fin n) : Sem M Γ (.var i) (.var i) (Γ.get i) := by
  obtain ⟨x, hx⟩ := envBd_var (M := M) Γ i
  exact ⟨fun _ _ => rfl, fun _ h _ => h i, fun _ hd _ => hd i, ⟨.var x, fun ρ δ k => hx ρ δ k.2⟩⟩

theorem symm {e₁ e₂ t : Tm n} (s : Sem M Γ e₁ e₂ t) : Sem M Γ e₂ e₁ t :=
  ⟨fun ρ h => (s.eq ρ h).symm, fun ρ h ht => s.eq ρ h ▸ s.mem ρ h ht,
    fun ρ hd hv => M.dt_congr (s.dt ρ hd hv) fun e => (s.eq _ (hv e)).symm,
    s.maj.congr fun ρ h => (s.eq ρ h).symm⟩

theorem trans {e₁ e₂ e₃ t : Tm n} (s : Sem M Γ e₁ e₂ t) (s' : Sem M Γ e₂ e₃ t) : Sem M Γ e₁ e₃ t :=
  ⟨fun ρ h => (s.eq ρ h).trans (s'.eq ρ h), s.mem, s.dt, s.maj⟩

/-- A term with the values of the left side of a valid judgement is equal to that side. -/
theorem of_eq {e₁ e₂ e t : Tm n} (s : Sem M Γ e₁ e₂ t) (h : ∀ ρ, Valid M Γ ρ → den M e ρ = den M e₁ ρ) :
    Sem M Γ e e₁ t :=
  ⟨h, fun ρ hv ht => h ρ hv ▸ s.mem ρ hv ht, fun ρ hd hv => M.dt_congr (s.dt ρ hd hv) fun e => h _ (hv e),
    s.maj.congr h⟩

/-- Conversion of the type, when the values and the shapes of the two types are equal and the first type is not a sort
from `Sort 2` on. -/
theorem conv {e₁ e₂ t₁ t₂ : Tm n} (s : Sem M Γ e₁ e₂ t₁) (ht : ∀ k, t₁ ≠ .sort (k + 2))
    (h : ∀ ρ, Valid M Γ ρ → den M t₁ ρ = den M t₂ ρ) (hs : rsh t₁ = rsh t₂) : Sem M Γ e₁ e₂ t₂ :=
  ⟨s.eq, fun ρ hv _ => h ρ hv ▸ s.mem' ht ρ hv, s.dt, s.maj.cast hs⟩

theorem sort (l : Nat) : Sem M Γ (.sort l) (.sort l) (.sort (l + 1)) := by
  refine ⟨fun _ _ => rfl, fun _ _ ht => absurd rfl (ht l), fun _ _ _ => M.dt_const _ _, ?_⟩
  cases l with
  | zero => exact ⟨.base M.bt, fun _ _ _ => M.two_st⟩
  | succ l => exact Maj.small (rsh_sort_ne fun e => Nat.succ_ne_zero l (Nat.succ.inj e))

/-- Weakening. -/
theorem wk {A x y t : Tm n} (s : Sem M Γ x y t) : Sem M (Γ.snoc A) x.wk y.wk t.wk := by
  refine ⟨fun ρ h => ?_, fun ρ h ht => ?_, fun ρ hd h => ?_, ?_⟩
  · rw [den_ren, den_ren]
    exact s.eq _ (valid_tail h)
  · rw [den_ren, den_ren]
    refine s.mem _ (valid_tail h) fun k e => ht k ?_
    rw [e]
    rfl
  · exact M.dt_congr (s.dt (fun e i => ρ e i.succ) (fun i => hd i.succ) fun e => valid_tail (h e))
      fun e => den_ren M x _ (ρ e)
  · obtain ⟨c, hc⟩ := s.maj
    refine Maj.cast (rsh_ren t _).symm ⟨.wk c, fun ρ δ k => ?_⟩
    have := hc (fun i => ρ i.succ) δ.tail ⟨valid_tail k.1, k.2.2.2⟩
    rw [den_ren]
    exact this

/-- Instantiation by a term of the shape `small`, whose type is not a sort from `Sort 2` on. -/
theorem inst {A a : Tm n} {x y t : Tm (n + 1)} (ha : sh a = .small) (hA : ∀ k, A ≠ .sort (k + 2))
    (sa : Sem M Γ a a A) (s : Sem M (Γ.snoc A) x y t) : Sem M Γ (x.inst a) (y.inst a) (t.inst a) := by
  have hv : ∀ ρ, Valid M Γ ρ → Valid M (Γ.snoc A) (ext ρ (den M a ρ)) := fun ρ h =>
    valid_ext h (sa.mem' hA ρ h)
  refine ⟨fun ρ h => ?_, fun ρ h ht => ?_, fun ρ hd h => ?_, ?_⟩
  · rw [den_inst M _ _ ha, den_inst M _ _ ha]
    exact s.eq _ (hv ρ h)
  · rw [den_inst M _ _ ha, den_inst M _ _ ha]
    refine s.mem _ (hv ρ h) fun k e => ht k ?_
    rw [e]
    rfl
  · exact M.dt_congr (s.dt (fun e => ext (ρ e) (den M a (ρ e))) (fcases (sa.dt ρ hd h) hd)
      fun e => hv _ (h e)) fun e => den_inst M x a ha (ρ e)
  · obtain ⟨c, hc⟩ := s.maj
    obtain ⟨ca, hca⟩ := sa.maj
    refine Maj.cast (rsh_inst t a ha).symm ⟨.app (.lam c) ca, fun ρ δ k => ?_⟩
    have := hc (ext ρ (den M a ρ)) (δ.cons (ca.den M.toBase δ))
      ⟨hv ρ k.1, envBd_ext k.2 (envBd_den k.2 ca) (hca ρ δ k)⟩
    rw [den_inst M _ _ ha]
    exact this

/-- Conversion of the type of the innermost variable, to a type of the same shape. -/
theorem ctxConv {A₁ A₂ : Tm n} {l : Nat} {x y t : Tm (n + 1)} (hs : rsh A₁ = rsh A₂)
    (sA : Sem M Γ A₁ A₂ (.sort l))
    (s : Sem M (Γ.snoc A₁) x y t) : Sem M (Γ.snoc A₂) x y t := by
  have hv : ∀ ρ, Valid M (Γ.snoc A₂) ρ → Valid M (Γ.snoc A₁) ρ := fun ρ h => by
    have h1 := valid_head h
    rw [← sA.eq _ (valid_tail h)] at h1
    have := valid_ext (valid_tail h) h1
    rwa [ext_eta] at this
  refine ⟨fun ρ h => s.eq ρ (hv ρ h), fun ρ h => s.mem ρ (hv ρ h), fun ρ hd h => s.dt ρ hd fun e => hv _ (h e), ?_⟩
  have key : ∀ a₁ a₂ : RSh, a₁ = a₂ →
      MajG M (a₁.m :: csh Γ) (rsh t) (fun ρ δ => Valid M (Γ.snoc A₁) ρ ∧ (G M.toBase a₁.m (δ _ .z) ∧
        Bd M.toBase a₁ (δ _ .z) (ρ fz) ∧ EnvBd M Γ (fun i => ρ i.succ) δ.tail)) (den M x) →
      MajG M (a₂.m :: csh Γ) (rsh t) (fun ρ δ => Valid M (Γ.snoc A₂) ρ ∧ (G M.toBase a₂.m (δ _ .z) ∧
        Bd M.toBase a₂ (δ _ .z) (ρ fz) ∧ EnvBd M Γ (fun i => ρ i.succ) δ.tail)) (den M x) := by
    rintro a _ rfl ⟨c, hc⟩
    exact ⟨c, fun ρ δ k => hc ρ δ ⟨hv ρ k.1, k.2⟩⟩
  exact key _ _ hs s.maj

end Sem

end Constructive
