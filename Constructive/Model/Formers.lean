/-
Copyright (c) 2026 Bas Spitters. All rights reserved.
Released under MIT license.
-/
import Constructive.Model.Sets

/-!
# The formers of `GFrame` over `U o`, and the fields that hold by their definition

* `Rep D g`: the family `g`, indexed by the members of the set `D`, has a graph that is a set.
  `DT V t`: **the definable terms**: `t` maps every family of environments that is indexed by a set and whose
  variables have graphs to a family with a graph. The structural rules `dt_congr`, `dt_wk`, `dt_snd`,
  `dt_base` hold by definition.
* `lamV (l+1) A b`: the graph of `b` on `A` if it is a set, the empty set otherwise (`setOr`).
  `piV r (l+1) A B`: the set of the functional sets of pairs on `A` into `B` that satisfy `P r`, if this class
  is a set; `piV r 0 A B` is a truth value. `sgV`, `sumV`, `quotV` in the same way.
* `mkV (l+1) A q a`: the members of `A` that lie in every set that contains `a` and is closed, in both
  directions, under the relation that `q` gives on `A`. `liftV`: the common value on a class, by `sel`.

The fields proved here are those that eliminate a former (`app_mem`, `lam_app`, `pi_P`, `pi_sub`, `pi_dom`,
`sg_sub`, `sg_P`, `sum_sub`, `sum_P`, `quot_sub`, `quot_P`) and the congruences. They need no existence of a
set: where the class of a former is not a set, the former is empty.
-/

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

namespace Constructive

open Constructible Constructible.Modal
open Truth

universe u w

variable [Truth] [HasUC.{u}] {W : Type u} {o : WO W} {B : Type w} (c : TowerCore o B)

attribute [local instance] uEqCl

abbrev TowerCore.app (f a : U o) : U o := appU o c.unb f a

/-! ## Definable terms -/

/-- **The family `g` on the members of `D` has a graph that is a set.** -/
def TowerCore.Rep (D : U o) (g : El (U.mem o) D → U o) : Prop :=
  ∃ G : U o, ∀ p, U.mem o p G ↔ J (∃ d : El (U.mem o) D, p = c.pr d.1 (g d))

/-- **The definable terms.** -/
def TowerCore.DT {E : Type u} (V : (E → U o) → Prop) (t : E → U o) : Prop :=
  ∀ (D : U o) (ε : El (U.mem o) D → E), (∀ v, V v → c.Rep D fun d => v (ε d)) → c.Rep D fun d => t (ε d)

theorem TowerCore.dt_congr {E : Type u} {V : (E → U o) → Prop} {s t : E → U o} (h : c.DT V t)
    (e : ∀ x, s x = t x) : c.DT V s := by
  have : s = t := funext e
  rw [this]
  exact h

theorem TowerCore.dt_wk {E : Type u} {V : (E → U o) → Prop} {t : E → U o} (h : c.DT V t) (s : E → U o) :
    c.DT (extV (U.mem o) V s) fun p => t p.1.1 :=
  fun D ε hv => h D (fun d => (ε d).1.1) fun v hV => hv (fun p => v p.1.1) (Or.inr ⟨v, hV, fun _ => rfl⟩)

theorem TowerCore.dt_snd {E : Type u} {V : (E → U o) → Prop} (s : E → U o) :
    c.DT (extV (U.mem o) V s) fun p => p.1.2 :=
  fun _ _ hv => hv (fun p => p.1.2) (Or.inl fun _ => rfl)

theorem TowerCore.dt_base (X : U o) : c.DT (Constructive.base (U.mem o) X) Subtype.val :=
  fun _ _ hv => hv Subtype.val fun _ => rfl

/-! ## Functions -/

def TowerCore.appV : Nat → U o → U o → U o
  | 0, _, _ => c.emp
  | _ + 1, f, a => c.app f a

/-- **The graph of `b` on `A`**, if it is a set. -/
def TowerCore.lamV : Nat → U o → (U o → U o) → U o
  | 0, _, _ => c.emp
  | _ + 1, A, b => setOr o (fun p => J (∃ a, U.mem o a A ∧ p = c.pr a (b a))) c.emp

theorem TowerCore.lamV_congr (l : Nat) (A : U o) (b b' : U o → U o) (h : ∀ a, U.mem o a A → b a = b' a) :
    c.lamV l A b = c.lamV l A b' := by
  cases l with
  | zero => rfl
  | succ l =>
    exact setOr_congr o _ fun p => J_congr
      ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, by rw [← h a ha]; exact e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, by rw [h a ha]; exact e⟩⟩

/-- `f` is a function on `A` into the family `Bf` that satisfies `P r`. -/
def TowerCore.PiOK (r : RSh) (A : U o) (Bf : U o → U o) (f : U o) : Prop :=
  P c.base r f ∧ (∀ p, U.mem o p f → J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b)) ∧
    (∀ a, U.mem o a A → J (∃ z, U.mem o (c.pr a z) f)) ∧
    ∀ a z z', U.mem o (c.pr a z) f → U.mem o (c.pr a z') f → z = z'

instance (r : RSh) (A : U o) (Bf : U o → U o) (f : U o) : Closed (c.PiOK r A Bf f) :=
  inferInstanceAs (Closed (P c.base r f ∧
    (∀ p, U.mem o p f → J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b)) ∧
    (∀ a, U.mem o a A → J (∃ z, U.mem o (c.pr a z) f)) ∧
    ∀ a z z', U.mem o (c.pr a z) f → U.mem o (c.pr a z') f → z = z'))

theorem TowerCore.PiOK_congr (r : RSh) (A : U o) (Bf Bf' : U o → U o) (h : ∀ a, U.mem o a A → Bf a = Bf' a)
    (f : U o) (hf : c.PiOK r A Bf f) : c.PiOK r A Bf' f :=
  ⟨hf.1, fun p hp => map (fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, ha, h a ha ▸ hb, e⟩) (hf.2.1 p hp), hf.2.2⟩

/-- **`Π`, cut by `P r`.** -/
def TowerCore.piV : RSh → Nat → U o → (U o → U o) → U o
  | _, 0, A, Bf => c.tv (∀ a, U.mem o a A → U.mem o c.emp (Bf a))
  | r, _ + 1, A, Bf => setOr o (c.PiOK r A Bf) c.emp

theorem TowerCore.piV_congr (r : RSh) (l : Nat) (A : U o) (Bf Bf' : U o → U o)
    (h : ∀ a, U.mem o a A → Bf a = Bf' a) : c.piV r l A Bf = c.piV r l A Bf' := by
  cases l with
  | zero =>
    exact congrArg c.tv (propext ⟨fun H a ha => h a ha ▸ H a ha, fun H a ha => (h a ha).symm ▸ H a ha⟩)
  | succ l =>
    exact setOr_congr o _ fun f =>
      ⟨c.PiOK_congr r A Bf Bf' h f, c.PiOK_congr r A Bf' Bf (fun a ha => (h a ha).symm) f⟩

theorem TowerCore.mem_pi {r : RSh} {l : Nat} {A : U o} {Bf : U o → U o} {f : U o}
    (hf : U.mem o f (c.piV r (l + 1) A Bf)) : c.PiOK r A Bf f :=
  setOr_sub o c.mem_emp f hf

/-- The value of a functional set of pairs. -/
theorem TowerCore.app_of_fun {f a z : U o} (hfun : ∀ z', U.mem o (c.pr a z') f → z' = z)
    (hz : U.mem o (c.pr a z) f) : c.app f a = z :=
  appU_fun o c.unb ⟨(val_iff o c.unb f a z).2 hz, fun z' hz' => hfun z' ((val_iff o c.unb f a z').1 hz')⟩

theorem TowerCore.app_mem (r : RSh) (l : Nat) (A : U o) (Bf : U o → U o) (f a : U o)
    (hf : U.mem o f (c.piV r (l + 1) A Bf)) (ha : U.mem o a A) : U.mem o (c.app f a) (Bf a) := by
  obtain ⟨_, hp, ht, hfun⟩ := c.mem_pi hf
  jobtain ⟨z, hz⟩ := ht a ha
  jobtain ⟨a', b', _, hb', e⟩ := hp _ hz
  obtain ⟨rfl, rfl⟩ := prU_inj o c.unb e
  rw [c.app_of_fun (fun z' hz' => hfun a z' z hz' hz) hz]
  exact hb'

theorem TowerCore.lam_app (r : RSh) (l : Nat) (A : U o) (Bf : U o → U o) (f : U o)
    (hf : U.mem o f (c.piV r (l + 1) A Bf)) : c.lamV (l + 1) A (fun a => c.app f a) = f := by
  obtain ⟨_, hp, ht, hfun⟩ := c.mem_pi hf
  have key : ∀ p, U.mem o p f ↔ J (∃ a, U.mem o a A ∧ p = c.pr a (c.app f a)) := fun p =>
    ⟨fun h => by
      jobtain ⟨a, b, ha, _, e⟩ := hp p h
      subst e
      exact ret ⟨a, ha, by rw [c.app_of_fun (fun z' hz' => hfun a z' b hz' h) h]⟩,
     fun h => by
      jobtain ⟨a, ha, e⟩ := h
      subst e
      jobtain ⟨z, hz⟩ := ht a ha
      rw [c.app_of_fun (fun z' hz' => hfun a z' z hz' hz) hz]
      exact hz⟩
  exact U.ext o _ _ fun p => (mem_setOr o (ret ⟨f, key⟩) p).trans (key p).symm

/-! ## `Σ` and sums -/

/-- **`Σ`, cut by `P r`.** -/
def TowerCore.sgV (r : RSh) (A : U o) (Bf : U o → U o) : U o :=
  setOr o (fun p => P c.base r p ∧ J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b)) c.emp

theorem TowerCore.sgV_congr (r : RSh) (A : U o) (Bf Bf' : U o → U o) (h : ∀ a, U.mem o a A → Bf a = Bf' a) :
    c.sgV r A Bf = c.sgV r A Bf' :=
  setOr_congr o _ fun _ => and_congr Iff.rfl (J_congr
    ⟨fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, ha, h a ha ▸ hb, e⟩, fun ⟨a, b, ha, hb, e⟩ => ⟨a, b, ha, (h a ha).symm ▸ hb, e⟩⟩)

theorem TowerCore.mem_sg {r : RSh} {A : U o} {Bf : U o → U o} {p : U o} (hp : U.mem o p (c.sgV r A Bf)) :
    P c.base r p ∧ J (∃ a b, U.mem o a A ∧ U.mem o b (Bf a) ∧ p = c.pr a b) :=
  setOr_sub o c.mem_emp p hp

/-- **Sums, cut by `P r`.** -/
def TowerCore.sumV (r : RSh) (A B' : U o) : U o :=
  setOr o (fun p => P c.base r p ∧
    J ((∃ a, U.mem o a A ∧ p = c.pr c.emp a) ∨ ∃ b, U.mem o b B' ∧ p = c.pr c.one b)) c.emp

theorem TowerCore.mem_sum {r : RSh} {A B' p : U o} (hp : U.mem o p (c.sumV r A B')) :
    P c.base r p ∧ J ((∃ a, U.mem o a A ∧ p = c.pr c.emp a) ∨ ∃ b, U.mem o b B' ∧ p = c.pr c.one b) :=
  setOr_sub o c.mem_emp p hp

/-! ## Quotients -/

/-- The relation that the set `q` gives. -/
def TowerCore.RelQ (q x y : U o) : Prop := U.mem o c.emp (c.app (c.app q x) y)

/-- `Z` is closed, in both directions, under the relation of `q` on `A`. -/
def TowerCore.ClQ (A q Z : U o) : Prop :=
  ∀ x y, U.mem o x A → U.mem o y A → c.RelQ q x y → (U.mem o x Z ↔ U.mem o y Z)

/-- `y` is in the class of `a`. -/
def TowerCore.InCls (A q a y : U o) : Prop := U.mem o y A ∧ ∀ Z, c.ClQ A q Z → U.mem o a Z → U.mem o y Z

instance (A q a y : U o) : Closed (c.InCls A q a y) :=
  inferInstanceAs (Closed (U.mem o y A ∧ ∀ Z, c.ClQ A q Z → U.mem o a Z → U.mem o y Z))

/-- **The class of `a`.** -/
def TowerCore.mkV : Nat → U o → U o → U o → U o
  | 0, _, _, a => a
  | _ + 1, A, q, a => setOr o (c.InCls A q a) c.emp

/-- **The quotient, cut by `P r`.** -/
def TowerCore.quotV : RSh → Nat → U o → U o → U o
  | _, 0, A, _ => A
  | r, l + 1, A, q =>
    setOr o (fun x => P c.base r x ∧ J (∃ a, U.mem o a A ∧ x = c.mkV (l + 1) A q a)) c.emp

theorem TowerCore.mem_quot {r : RSh} {l : Nat} {A q x : U o} (hx : U.mem o x (c.quotV r (l + 1) A q)) :
    P c.base r x ∧ J (∃ a, U.mem o a A ∧ x = c.mkV (l + 1) A q a) :=
  setOr_sub o c.mem_emp x hx

/-- **The lift of a function to the classes**: the common value on the members of the class. -/
def TowerCore.liftV : Nat → Nat → U o → U o → U o
  | 0, l₂, f, x => c.appV l₂ f x
  | _ + 1, l₂, f, x => sel o (fun y => ∃ a, U.mem o a x ∧ y = c.appV l₂ f a) c.emp

end Constructive
